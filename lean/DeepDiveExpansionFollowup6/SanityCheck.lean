module

import DeepDiveExpansionFollowup6.Defs
import Mathlib.Tactic

namespace DeepDiveExpansionFollowup6.Sanity

open Matrix
open SubcubicHuckelNullity (huckelNullity)

private def uniform : Orientation 2 := ![false, false]
private def mixed : Orientation 2 := ![true, false]

example : agreements uniform = 2 ∧ agreements mixed = 0 ∧
    agreements (![true, false, false, false] : Orientation 4) = 2 := by decide

example : (Finset.univ.image (bond mixed)).card = 18 ∧
    (ringGraph mixed).Adj (0, 0) (1, 0) ∧ ¬(ringGraph uniform).Adj (0, 0) (1, 0) := by
  decide

-- A cycle through both cells uses both connectors, in either orientation.
private def hexagon : Finset (BondLabel 2) := {(0,0), (0,7), (0,8), (1,0), (1,7), (1,8)}

example : InCycleSpace uniform hexagon ∧ InCycleSpace mixed hexagon ∧
    ¬InCycleSpace mixed {(0,8)} := by
  unfold InCycleSpace
  decide

-- These seven bonds cover all fourteen vertices exactly once.
private def matching : Finset (BondLabel 2) := {(0,0), (0,2), (0,4), (0,8), (1,1), (1,3), (1,5)}

example : ∀ v, (bondGraph uniform matching).degree v = 1 := by decide

private def neighbors (likePorts : Bool) (v : Site 2) : Finset (Site 2) :=
  let i := v.1
  let j := finRotate 2 i
  ![{(i,1), (i,3), (j, if likePorts then 0 else 6)}, {(i,0), (i,2), (i,6)}, {(i,1), (i,3)},
    {(i,0), (i,2), (i,4)}, {(i,3), (i,5)}, {(i,4), (i,6)},
    {(i,1), (i,5), (j, if likePorts then 6 else 0)}] v.2

private theorem uniform_neighbors : ∀ v, (ringGraph uniform).neighborFinset v = neighbors false v := by
  decide

private theorem mixed_neighbors : ∀ v, (ringGraph mixed).neighborFinset v = neighbors true v := by
  decide

private theorem rotate0 : finRotate 2 0 = 1 := by decide
private theorem rotate1 : finRotate 2 1 = 0 := by decide

private def mode (v : Site 2) : ℚ :=
  (![![0, 1, 0, -1, 0, 1, 0], ![-2, 0, 2, 0, 0, 0, 0]] : Fin 2 → Fin 7 → ℚ) v.1 v.2

example : mode ≠ 0 ∧ (ringGraph uniform).adjMatrix ℚ *ᵥ mode = 0 := by
  constructor
  · intro h
    have he := congrFun h ((0, 1) : Site 2)
    norm_num [mode] at he
  · funext ⟨i, a⟩
    rw [SimpleGraph.adjMatrix_mulVec_apply, uniform_neighbors]
    fin_cases i <;> fin_cases a <;> norm_num [neighbors, mode, rotate0, rotate1]

-- Eliminate directly from the actual neighbor sets of the alternating ring.
private theorem alternating_injective : Function.Injective ((ringGraph mixed).adjMatrix ℚ).mulVec := by
  change Function.Injective ((ringGraph mixed).adjMatrix ℚ).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro x hx
  have rows : ∀ (i : Fin 2) (a : Fin 7), ∑ v ∈ neighbors true (i, a), x v = 0 := by
    intro i a
    rw [← mixed_neighbors, ← SimpleGraph.adjMatrix_mulVec_apply]
    exact congrFun hx (i, a)
  norm_num [Fin.forall_fin_succ, neighbors, rotate0, rotate1] at rows
  obtain ⟨⟨_, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩ := rows
  funext ⟨i, a⟩
  fin_cases i <;> fin_cases a <;> dsimp <;> linarith

example : huckelNullity (ringGraph mixed) = 0 := by
  unfold huckelNullity
  rw [Matrix.rank_of_isUnit _ (Matrix.mulVec_injective_iff_isUnit.mp alternating_injective),
    Nat.sub_self]

end DeepDiveExpansionFollowup6.Sanity
