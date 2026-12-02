module

public import SubcubicHuckelNullity.Defs

@[expose] public section

namespace SubcubicHuckelNullity

/-- The minimum span for two end-rung ladders with the same cycle counts and
different Hückel nullities is 13 rail edges (28 vertices).
At the threshold both matching deficiencies vanish and both square packing numbers are three. -/
def SubcubicHuckelNullityTarget : Prop :=
  (∃ P Q : Ladder 13,
    IsConnectedSubcubicKekulean P.graph ∧ IsConnectedSubcubicKekulean Q.graph ∧
    SameCycleCounts P.graph Q.graph ∧
    IsGreatest {k | PacksSquares P.graph k} 3 ∧ IsGreatest {k | PacksSquares Q.graph k} 3 ∧
    huckelNullity P.graph = 0 ∧ huckelNullity Q.graph = 2) ∧
  (∀ span : ℕ, span < 13 → ∀ P Q : Ladder span,
    SameCycleCounts P.graph Q.graph → huckelNullity P.graph = huckelNullity Q.graph)

end SubcubicHuckelNullity
