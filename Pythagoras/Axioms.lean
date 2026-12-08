import Pythagoras.Basic

/-! Prints the axioms each theorem depends on. Expected: only
`propext`, `Classical.choice`, `Quot.sound` (the standard three, no new axioms, no `sorryAx`). -/

#print axioms Pythagoras.pythagoras_coords
#print axioms Pythagoras.pythagoras_inner
#print axioms Pythagoras.pythagoras_triangle
