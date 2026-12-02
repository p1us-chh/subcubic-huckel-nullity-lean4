module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Nat.Dist
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace SubcubicHuckelNullity

/-- Two path rails with `span` edges each. The end rungs are present and every
interior column can independently carry a rung. At span zero the two ends coincide. -/
structure Ladder (span : ℕ) where
  rungs : Finset (Fin (span + 1))
  left_mem : 0 ∈ rungs
  right_mem : Fin.last span ∈ rungs

abbrev Vertex (span : ℕ) := Bool × Fin (span + 1)

/-- The unweighted molecular graph. The rail coordinate is an ordinary path coordinate. -/
def Ladder.graph {span : ℕ} (L : Ladder span) : SimpleGraph (Vertex span) where
  Adj u v :=
    (u.1 = v.1 ∧ Nat.dist u.2.val v.2.val = 1) ∨
    (u.2 = v.2 ∧ u.1 ≠ v.1 ∧ u.2 ∈ L.rungs)
  symm := ⟨by
    intro u v h
    rcases h with ⟨hs, hd⟩ | ⟨hc, hs, hr⟩
    · exact Or.inl ⟨hs.symm, (Nat.dist_comm _ _).trans hd⟩
    · exact Or.inr ⟨hc.symm, Ne.symm hs, hc ▸ hr⟩⟩
  loopless := ⟨by intro u; simp⟩

instance {span : ℕ} (L : Ladder span) : DecidableRel L.graph.Adj := by
  unfold Ladder.graph
  infer_instance

/-- The number of nonbonding orbitals in the unweighted Hückel model. -/
noncomputable def huckelNullity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  Fintype.card V - (G.adjMatrix ℚ).rank

/-- A connected subcubic skeleton with a Kekulé structure (a spanning perfect matching). -/
def IsConnectedSubcubicKekulean {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ G.maxDegree ≤ 3 ∧ ∃ M : G.Subgraph, M.IsPerfectMatching

/-- Equal numbers of unoriented simple cycles of each length, including cycles with chords. -/
def SameCycleCounts {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ k : ℕ, 3 ≤ k → G.copyCount (SimpleGraph.cycleGraph k) = H.copyCount (SimpleGraph.cycleGraph k)

/-- A packing of `k` four-cycles has pairwise disjoint vertex sets. -/
def PacksSquares {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ C : Fin k → G.Subgraph,
    (∀ i, Nonempty (SimpleGraph.cycleGraph 4 ≃g (C i).coe)) ∧
    Pairwise (fun i j => Disjoint (C i).verts (C j).verts)

end SubcubicHuckelNullity
