module

public import DeepDiveExpansionFollowup6.Defs

@[expose] public section

namespace DeepDiveExpansionFollowup6

open SubcubicHuckelNullity (huckelNullity)

/-- In an even ring of seven-site theta graphs, all orientations have the same
labelled binary cycle space and the same number of perfect matchings. The number
of agreements gives the unweighted adjacency nullity. The binomial count is
over labelled orientations with a fixed first cell and direction of traversal. -/
def DeepDiveExpansionFollowup6Target : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n →
    (∀ w : Orientation n,
      Function.Injective (bond w) ∧ (ringGraph w).edgeSet = Set.range (bond w) ∧
      (ringGraph w).IsBipartite ∧ (ringGraph w).IsHamiltonian ∧
      (ringGraph w).maxDegree = 3 ∧ kekuleCount (ringGraph w) = 2 ^ (n + 1) ∧
      huckelNullity (ringGraph w) = agreements w) ∧
    (∀ (w w' : Orientation n) (S : Finset (BondLabel n)),
      InCycleSpace w S ↔ InCycleSpace w' S) ∧
    (∀ j : ℕ, population n j = if Even j then 2 * n.choose j else 0)

end DeepDiveExpansionFollowup6
