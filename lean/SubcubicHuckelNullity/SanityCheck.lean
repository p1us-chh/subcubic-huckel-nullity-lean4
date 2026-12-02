module

import SubcubicHuckelNullity.Defs
import Mathlib.Tactic

namespace SubcubicHuckelNullity.Sanity

private def square : Ladder 1 := ⟨Finset.univ, by decide, by decide⟩
private def hexagon : Ladder 2 := ⟨{0, 2}, by decide, by decide⟩
private def twoSquares : Ladder 2 := ⟨Finset.univ, by decide, by decide⟩

example : ¬hexagon.graph.Adj (false, 1) (true, 1) ∧
    ¬hexagon.graph.Adj (false, 0) (false, 2) ∧
    twoSquares.graph.degree (false, 1) = 3 := by decide

private def perimeter : Fin 4 → Vertex 1 := ![(false, 0), (false, 1), (true, 1), (true, 0)]

private def squareCopy : (SimpleGraph.cycleGraph 4).Copy square.graph where
  toHom := ⟨perimeter, by decide⟩
  injective' := by decide

example : 0 < square.graph.copyCount (SimpleGraph.cycleGraph 4) :=
  SimpleGraph.copyCount_pos.mpr ⟨squareCopy⟩

example : PacksSquares square.graph 1 := by
  refine ⟨fun _ => squareCopy.toSubgraph, fun _ => ⟨squareCopy.isoToSubgraph⟩, ?_⟩
  intro i j hij
  exact (hij (Subsingleton.elim i j)).elim

private def squareMatching : square.graph.Subgraph where
  verts := Set.univ
  Adj u v := u.1 ≠ v.1 ∧ u.2 = v.2
  adj_sub := fun ⟨hs, hc⟩ => Or.inr ⟨hc, hs, Finset.mem_univ _⟩
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun _ _ ⟨hs, hc⟩ => ⟨Ne.symm hs, hc.symm⟩⟩

example : IsConnectedSubcubicKekulean square.graph := by
  refine ⟨?_, by decide, squareMatching, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr ?_⟩
  · exact (SimpleGraph.connected_cycleGraph_add_one (n := 3)).map squareCopy.toHom (by decide)
  · rintro ⟨s, i⟩
    have hs : s ≠ !s := by cases s <;> decide
    refine ⟨(!s, i), ⟨hs, rfl⟩, ?_⟩
    rintro ⟨t, j⟩ ⟨hne, hij⟩
    cases s <;> cases t <;> simp_all

-- The two bipartition classes give a rank-two factorization. The end rung gives a rank-two minor.
private def color (v : Vertex 1) : Bool := xor v.1 (v.2 == 1)

example : huckelNullity square.graph = 2 := by
  let A := square.graph.adjMatrix ℚ
  have hrows : (1 : Matrix Bool Bool ℚ).submatrix color (fun v => !(color v)) = A := by
    ext u v
    fin_cases u <;> fin_cases v <;> rfl
  have hminor : A.submatrix (fun s : Bool => (s, 0)) (fun t : Bool => (!t, 0)) = 1 := by
    ext s t
    cases s <;> cases t <;> rfl
  have upper := (1 : Matrix Bool Bool ℚ).rank_submatrix_le color (fun v => !(color v))
  have lower := A.rank_submatrix_le (fun s : Bool => (s, 0)) (fun t : Bool => (!t, 0))
  rw [hrows, Matrix.rank_one, Fintype.card_bool] at upper
  rw [hminor, Matrix.rank_one, Fintype.card_bool] at lower
  have hr : A.rank = 2 := le_antisymm upper lower
  change Fintype.card (Vertex 1) - A.rank = 2
  rw [hr]
  decide

-- In a six-cycle the inverse has entries 1/2 on neighbors and -1/2 on antipodes.
private def hexagonInverse : Matrix (Vertex 2) (Vertex 2) ℚ := fun u v =>
  if hexagon.graph.Adj u v then 1 / 2
  else if u.1 ≠ v.1 ∧ u.2.val + v.2.val = 2 then -1 / 2 else 0

example : huckelNullity hexagon.graph = 0 := by
  let A := hexagon.graph.adjMatrix ℚ
  have hinv : A * hexagonInverse = 1 := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases u <;> fin_cases v <;>
      norm_num [A, hexagonInverse, Ladder.graph, hexagon, Nat.dist, Matrix.one_apply]
  have lower := A.rank_mul_le_left hexagonInverse
  rw [hinv, Matrix.rank_one] at lower
  exact Nat.sub_eq_zero_of_le lower

end SubcubicHuckelNullity.Sanity
