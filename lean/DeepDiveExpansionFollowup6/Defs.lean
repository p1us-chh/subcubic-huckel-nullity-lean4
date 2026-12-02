module

public import SubcubicHuckelNullity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

namespace DeepDiveExpansionFollowup6

abbrev Orientation (n : ℕ) := Fin n → Bool
abbrev Site (n : ℕ) := Fin n × Fin 7
abbrev BondLabel (n : ℕ) := Fin n × Fin 9

/-- The two terminals of a cell are sites 0 and 6. Reversal interchanges them. -/
def inPort (reverse : Bool) : Fin 7 := if reverse then 6 else 0

def outPort (reverse : Bool) : Fin 7 := if reverse then 0 else 6

/-- Labels 0–5 follow the spanning path of one cell. Labels 6 and 7
are its chords. Label 8 joins its outgoing terminal to the next incoming one. -/
def bond {n : ℕ} (w : Orientation n) (e : BondLabel n) : Sym2 (Site n) :=
  let i := e.1
  let j := finRotate n i
  let internal (a b : Fin 7) : Sym2 (Site n) := s((i, a), (i, b))
  ![internal 0 1, internal 1 2, internal 2 3, internal 3 4,
    internal 4 5, internal 5 6, internal 0 3, internal 1 6,
    s((i, outPort (w i)), (j, inPort (w j)))] e.2

/-- The spanning subgraph selected by an arbitrary set of bond labels. -/
def bondGraph {n : ℕ} (w : Orientation n) (S : Finset (BondLabel n)) :
    SimpleGraph (Site n) :=
  SimpleGraph.fromEdgeSet (↑(S.image (bond w)) : Set (Sym2 (Site n)))

instance {n : ℕ} (w : Orientation n) (S : Finset (BondLabel n)) :
    DecidableRel (bondGraph w S).Adj := by
  unfold bondGraph
  infer_instance

abbrev ringGraph {n : ℕ} (w : Orientation n) := bondGraph w Finset.univ

/-- Supports of the binary cycle space are exactly the even-degree edge subsets. -/
def InCycleSpace {n : ℕ} (w : Orientation n) (S : Finset (BondLabel n)) : Prop :=
  ∀ v, Even ((bondGraph w S).degree v)

/-- The number of distinct spanning perfect matchings of the actual graph. -/
noncomputable def kekuleCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {M : G.Subgraph // M.IsPerfectMatching}

/-- Count equal consecutive orientation bits, including the closing bond. -/
def agreements {n : ℕ} (w : Orientation n) : ℕ :=
  (Finset.univ.filter fun i => w i = w (finRotate n i)).card

/-- Count labelled orientations with a specified rational adjacency nullity. -/
noncomputable def population (n j : ℕ) : ℕ :=
  Nat.card {w : Orientation n // SubcubicHuckelNullity.huckelNullity (ringGraph w) = j}

end DeepDiveExpansionFollowup6
