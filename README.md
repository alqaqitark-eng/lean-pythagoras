# The Pythagorean theorem in Lean 4, explained for humans

A machine-checked proof of the Pythagorean theorem, in three forms, with a plain-English
walkthrough, a beginner's guide to how Lean works, and a short tour of where Lean is used.

## Versions and how to check

| Item | Value |
|---|---|
| Lean | 4.36.0 (`leanprover/lean4:v4.36.0`, see `lean-toolchain`) |
| Mathlib | tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pinned in `lake-manifest.json`) |
| Check command | `lake build` |

```bash
git clone https://github.com/alqaqitark-eng/lean-pythagoras
cd lean-pythagoras
lake exe cache get   # optional, downloads prebuilt Mathlib files
lake build           # must finish with "Build completed successfully"
```

The build also prints the axioms each theorem depends on (see `Pythagoras/Axioms.lean`):

```
'Pythagoras.pythagoras_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pythagoras.pythagoras_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pythagoras.pythagoras_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Those three are the standard axioms every Mathlib proof uses. There are no new axioms and no
`sorry` (which would show up as `sorryAx`). The captured output of a clean build is in
`BUILD_OUTPUT.txt`. A script, `verify.sh`, runs the build and also greps for `sorry`.

The proofs are in `Pythagoras/Basic.lean`. None of them is an alias of a Mathlib theorem
such as `norm_add_sq_real`; each one is proved by explicit steps from basic facts.

## 1. What is proved

**Version 1, coordinates (`pythagoras_coords`).** Take three points `A`, `B`, `C` in the plane
with real coordinates. If the two legs `CA` and `CB` are perpendicular, meaning their dot product
`(A.x - C.x)(B.x - C.x) + (A.y - C.y)(B.y - C.y)` is `0`, then

`sqDist A B = sqDist A C + sqDist C B`, i.e. `|AB|^2 = |AC|^2 + |CB|^2`.

**Version 2, vectors (`pythagoras_inner`).** In any real inner product space (the plane, 3D space,
or infinitely many dimensions), if `⟪x, y⟫ = 0` then `‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`.

**Version 3, triangles (`pythagoras_triangle`).** For points `A B C` in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`, if the angle at `C` is a right angle (`∠ A C B = π / 2`), then
`dist A B ^ 2 = dist A C ^ 2 + dist C B ^ 2`. This is the textbook statement: the square of the
hypotenuse `AB` equals the sum of the squares of the legs `AC` and `CB`.

## 2. Walkthrough, step by step, mapped to the code

You need high-school geometry only. The key idea is the same in all three versions:
**the side opposite the right angle is the difference of the two legs, and squaring a difference
creates a cross term that vanishes when the legs are perpendicular.**

### Version 1 (coordinates)

Write `u = A - C` and `v = B - C` for the two legs, so that `A - B = u - v`.

```lean
theorem pythagoras_coords (A B C : ℝ × ℝ) (h : legDot A B C = 0) :
    sqDist A B = sqDist A C + sqDist C B := by
  unfold legDot at h
  unfold sqDist
  linear_combination (-2 : ℝ) * h
```

* `h : legDot A B C = 0` is the assumption "the legs are perpendicular". The dot product of `u`
  and `v` is zero.
* `unfold legDot at h` replaces the name `legDot` by its definition, so `h` now literally says
  `(A.1 - C.1) * (B.1 - C.1) + (A.2 - C.2) * (B.2 - C.2) = 0`. `unfold sqDist` does the same for
  the goal, so the goal becomes a statement about plain real numbers.
* Algebra gives `|u - v|^2 = |u|^2 - 2 (u . v) + |v|^2`. So
  `|AB|^2 - |AC|^2 - |CB|^2 = -2 (u . v)`. This identity is true for all numbers.
* `linear_combination (-2) * h` tells Lean: "the goal is `-2` times the hypothesis `h`, up to
  ring algebra". Lean moves everything to one side and the `ring` normalizer checks that the leftover
  is exactly zero. Since `h` says the dot product is `0`, the cross term disappears and the goal
  holds.

### Version 2 (vectors), a chain of equalities

```lean
theorem pythagoras_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) (h : ⟪x, y⟫ = 0) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hyx : ⟪y, x⟫ = 0 := by
    rw [real_inner_comm]
    exact h
  calc ‖x + y‖ ^ 2
      = ⟪x + y, x + y⟫ := by rw [real_inner_self_eq_norm_sq]
    _ = ⟪x, x⟫ + ⟪x, y⟫ + (⟪y, x⟫ + ⟪y, y⟫) := by
        rw [inner_add_left, inner_add_right, inner_add_right]
    _ = ⟪x, x⟫ + 0 + (0 + ⟪y, y⟫) := by rw [h, hyx]
    _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
```

* `{V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]` says: for any vector space `V` with
  a length and a dot product. The plane is one example. Lean proves all of them at once.
* `hyx` says the dot product is symmetric: if `x . y = 0` then `y . x = 0`. `rw [real_inner_comm]`
  swaps the two arguments, and `exact h` finishes.
* The `calc` block is a chain of equalities. Read it like a school proof:
  1. **Length squared is a dot product with itself:** `‖x+y‖^2 = ⟪x+y, x+y⟫`.
  2. **Expand it like (a+b)(a+b):** the dot product is linear in each slot, so
     `⟪x+y, x+y⟫ = ⟪x,x⟫ + ⟪x,y⟫ + ⟪y,x⟫ + ⟪y,y⟫`. The `rw [inner_add_left, inner_add_right, ...]`
     applies this distributive law.
  3. **Kill the cross terms:** `⟪x,y⟫` and `⟪y,x⟫` are both `0` by hypothesis (`rw [h, hyx]`).
  4. **Turn the dot products back into lengths squared:** `⟪x,x⟫ = ‖x‖^2` and `⟪y,y⟫ = ‖y‖^2`.
     `ring` tidies `a + 0 + (0 + b) = a + b`.

### Version 3 (a triangle), assembling the pieces

```lean
theorem pythagoras_triangle (A B C : EuclideanSpace ℝ (Fin 2))
    (h : ∠ A C B = Real.pi / 2) :
    dist A B ^ 2 = dist A C ^ 2 + dist C B ^ 2 := by
  have horth : ⟪A -ᵥ C, B -ᵥ C⟫ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr h
  have horth' : ⟪A -ᵥ C, C -ᵥ B⟫ = 0 := by
    have : C -ᵥ B = -(B -ᵥ C) := by simp
    rw [this, inner_neg_right, horth, neg_zero]
  have key := pythagoras_inner (A -ᵥ C) (C -ᵥ B) horth'
  have e : (A -ᵥ C) + (C -ᵥ B) = A -ᵥ B := by simp
  rw [e] at key
  simpa [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), dist_comm C B] using key
```

* The hypothesis `h` says the angle at `C` is `π/2`, a right angle. `horth` converts "angle is
  90 degrees" into "dot product of the leg vectors `A - C` and `B - C` is zero" (this uses the
  fact that the cosine of the angle is the dot product divided by the lengths).
* `horth'` flips the sign of the second leg: `C - B = -(B - C)`, and the dot product with a
  negative is the negative of the dot product, `-0 = 0`.
* `key` is Version 2 applied to the vectors `x = A - C` and `y = C - B`.
* Their sum is the hypotenuse: `(A - C) + (C - B) = A - B` (the `C`s cancel), which is `e`.
* The last line translates "length of a vector" into "distance between points" and finishes.
  `simpa ... using key` simplifies `key` and checks that it matches the goal.

## 3. How Lean works, for beginners

**A proof assistant** is a program that checks mathematical arguments completely mechanically.
You write a statement and a proof in a precise language; the program either accepts it or tells
you exactly where it fails. Nothing is accepted on trust, so a checked proof is a proof.

**Types and propositions.** Lean is built on type theory. Everything has a type: `3 : ℕ` is a
natural number, `x : ℝ` is a real number. A statement is also a type, a *proposition* such as
`‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`. A *proof* of a proposition is a value of that type, just like
`3` is a value of `ℕ`. So "prove this theorem" means "build a value of this type". An
implication `P → Q` is a function: give it a proof of `P` and it returns a proof of `Q`. That is
why hypotheses such as `(h : ⟪x, y⟫ = 0)` appear as function arguments in the theorems above.

**Tactics.** Writing the proof term directly is hard, so Lean offers *tactics*: short commands
that build the proof for you while you look at the current goal.
`unfold` expands a definition, `rw` rewrites using an equation, `have` states and proves an
intermediate fact, `calc` chains equalities, `ring` proves identities of commutative rings,
`linear_combination` proves an equation that follows linearly from hypotheses, `simp` simplifies,
`exact` gives the finished proof of the goal. After `by`, Lean shows the open goal after each
step, like a running whiteboard.

**The kernel.** Tactics are just helpers that produce a proof term. The final term is re-checked
by a tiny, carefully audited program called the **kernel**. If a clever tactic had a bug, the
kernel would still reject the bad proof. So you only need to trust the small kernel, not the
tactics, the automation or Mathlib's authors. `#print axioms` lists the foundational
assumptions a proof relies on; seeing only `propext`, `Classical.choice` and `Quot.sound` means
nothing unusual was assumed. A `sorry` (a placeholder for a missing proof) would show as `sorryAx`.

**Mathlib** is the community-built library of formalized mathematics for Lean: algebra, analysis,
topology, geometry, number theory and more, with hundreds of thousands of theorems and the
automation (`ring`, `simp`, `linear_combination`) used here. `import Mathlib` makes all of it
available, which is why this project depends on it. Lake is Lean's build tool, and
`lake build` compiles and checks every file.

## 4. Where Lean is used beyond this

* **Research mathematics.** Large formalization projects such as the Liquid Tensor Experiment,
  the formalization of the Polynomial Freiman-Ruzsa conjecture proof, and the ongoing work on
  Fermat's Last Theorem check deep research results line by line.
* **Verifying software and hardware.** Lean can state and prove that a program meets its
  specification. Amazon Web Services uses Lean to formalize and verify properties of its Cedar
  authorization language, and researchers use Lean for verified compilers and hardware designs.
* **Cryptography.** Security proofs and correctness of cryptographic algorithms and protocols can
  be formalized so that subtle mistakes are caught before deployment.
* **AI theorem proving.** Because Lean gives a fast, unambiguous yes or no, it is a training and
  evaluation ground for AI systems that generate proofs. Models can propose Lean proofs and the
  kernel verifies them, which removes the risk of confident but wrong answers.
* **Teaching.** Interactive games such as the Natural Number Game, and university courses, use
  Lean to teach proof-writing with instant feedback.

## Files

* `Pythagoras/Basic.lean`: all definitions and the three theorems.
* `Pythagoras/Axioms.lean`: prints the axioms used by each theorem.
* `Pythagoras.lean`: the library root.
* `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: the pinned build setup.
* `verify.sh`: builds and checks for `sorry`.
* `BUILD_OUTPUT.txt`: output of a clean `lake build` on the author's machine.
