import Mathlib

/-!
# The Pythagorean theorem in Lean 4

Three versions, each proved with real steps (no alias of a Mathlib theorem):

1. `pythagoras_coords`: a right triangle given by coordinates in the plane.
2. `pythagoras_inner`: vectors in any real inner product space.
3. `pythagoras_triangle`: a triangle in the Euclidean plane with a right angle at `C`.
-/

open RealInnerProductSpace

namespace Pythagoras

/-! ## Version 1: coordinates -/

/-- Squared distance between two points of the plane, written with coordinates. -/
def sqDist (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- The dot product of the two legs `A - C` and `B - C`, written with coordinates. -/
def legDot (A B C : ℝ × ℝ) : ℝ := (A.1 - C.1) * (B.1 - C.1) + (A.2 - C.2) * (B.2 - C.2)

/-- **Pythagoras with coordinates.** If the legs `CA` and `CB` are perpendicular (their dot
product is zero), then `sqDist A B = sqDist A C + sqDist C B`. -/
theorem pythagoras_coords (A B C : ℝ × ℝ) (h : legDot A B C = 0) :
    sqDist A B = sqDist A C + sqDist C B := by
  unfold legDot at h
  unfold sqDist
  -- Expand both sides; the difference is exactly -2 times the dot product, which is 0.
  linear_combination (-2 : ℝ) * h

/-! ## Version 2: vectors in an inner product space -/

/-- **Pythagoras for vectors.** If `x` and `y` are orthogonal then
`‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`. We unfold norms into inner products and expand. -/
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

/-! ## Version 3: a right triangle in the Euclidean plane -/

open EuclideanGeometry in
/-- **Pythagoras for a triangle.** In the Euclidean plane, if the angle at `C` of triangle
`A C B` is a right angle, then `dist A B ^ 2 = dist A C ^ 2 + dist C B ^ 2`. -/
theorem pythagoras_triangle (A B C : EuclideanSpace ℝ (Fin 2))
    (h : ∠ A C B = Real.pi / 2) :
    dist A B ^ 2 = dist A C ^ 2 + dist C B ^ 2 := by
  -- The right angle means the leg vectors are orthogonal.
  have horth : ⟪A -ᵥ C, B -ᵥ C⟫ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr h
  have horth' : ⟪A -ᵥ C, C -ᵥ B⟫ = 0 := by
    have : C -ᵥ B = -(B -ᵥ C) := by simp
    rw [this, inner_neg_right, horth, neg_zero]
  -- Apply the vector version to the two legs.
  have key := pythagoras_inner (A -ᵥ C) (C -ᵥ B) horth'
  have e : (A -ᵥ C) + (C -ᵥ B) = A -ᵥ B := by simp
  rw [e] at key
  simpa [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), dist_comm C B] using key

end Pythagoras
