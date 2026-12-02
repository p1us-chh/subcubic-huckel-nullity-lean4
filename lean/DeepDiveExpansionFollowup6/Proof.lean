module

public import DeepDiveExpansionFollowup6.Target
import Mathlib.Tactic

@[expose] public section

namespace DeepDiveExpansionFollowup6

open Finset Matrix
open SubcubicHuckelNullity (huckelNullity)

variable {n : ℕ}

private abbrev nextCell (i : Fin n) := finRotate n i
private abbrev prevCell (i : Fin n) := (finRotate n).symm i

private theorem next_ne (hn : 2 ≤ n) (i : Fin n) : nextCell i ≠ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : (1 : Fin (2 + m)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  simpa [nextCell, finRotate_apply] using h1

private theorem ports_ne (b : Bool) : inPort b ≠ outPort b := by cases b <;> decide

private def lo : Fin 8 → Fin 7 := ![0,1,2,3,4,5,0,1]
private def hi : Fin 8 → Fin 7 := ![1,2,3,4,5,6,3,6]

private theorem bond_internal (w : Orientation n) (i : Fin n) (k : Fin 8) :
    bond w (i, k.castSucc) = s((i, lo k), (i, hi k)) := by fin_cases k <;> rfl

private theorem bond_connector (w : Orientation n) (i : Fin n) :
    bond w (i, Fin.last 8) =
      s((i, outPort (w i)), (nextCell i, inPort (w (nextCell i)))) := rfl

private theorem internal_ne : ∀ k, lo k ≠ hi k := by decide

private theorem internal_inj : ∀ k l, s(lo k, hi k) = s(lo l, hi l) → k = l := by decide

private theorem bonds_injective (hn : 2 ≤ n) (w : Orientation n) : Function.Injective (bond w) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  cases k using Fin.lastCases <;> cases l using Fin.lastCases
  · rw [bond_connector, bond_connector, Sym2.eq_iff] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact Prod.ext (Prod.mk.inj h).1 rfl
    · obtain ⟨rfl, hp⟩ := Prod.mk.inj h
      exact (ports_ne _ hp.symm).elim
  · rw [bond_connector, bond_internal, Sym2.eq_iff] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      exact (next_ne hn i ((congrArg Prod.fst h').trans (congrArg Prod.fst h).symm)).elim
  · rw [bond_internal, bond_connector, Sym2.eq_iff] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      exact (next_ne hn j (by grind [Prod.mk.injEq])).elim
  · rename_i k l
    rw [bond_internal, bond_internal] at h
    have hc : i = j := by rcases Sym2.eq_iff.mp h with ⟨h,-⟩ | ⟨h,-⟩ <;> exact congrArg Prod.fst h
    have hk := internal_inj k l (congrArg (Sym2.map Prod.snd) h)
    cases hc; cases hk; rfl

private theorem bonds_nondiag (hn : 2 ≤ n) (w : Orientation n) :
    ∀ e, ¬(bond w e).IsDiag := by
  rintro ⟨i,k⟩
  cases k using Fin.lastCases with
  | last => simpa only [bond_connector, Sym2.mk_isDiag_iff, Prod.mk.injEq] using
              (fun h => next_ne hn i h.1.symm : ¬(i = nextCell i ∧ _))
  | cast k => simp [bond_internal, internal_ne k]

private theorem edges_selected (hn : 2 ≤ n) (w : Orientation n) (S : Finset (BondLabel n)) :
    (bondGraph w S).edgeSet = (↑(S.image (bond w)) : Set _) := by
  rw [bondGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext x
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx, ?_⟩
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    exact bonds_nondiag hn w e

private theorem edges_ring (hn : 2 ≤ n) (w : Orientation n) :
    (ringGraph w).edgeSet = Set.range (bond w) := by simp [ringGraph, edges_selected hn]

private theorem ring_adj_bond (hn : 2 ≤ n) (w : Orientation n) (u v : Site n) :
    (ringGraph w).Adj u v ↔ ∃ e, bond w e = s(u,v) := by
  change s(u,v) ∈ (ringGraph w).edgeSet ↔ _
  rw [edges_ring hn]; rfl

private def innerNeighbors (s : Finset (Fin 8)) (a : Fin 7) : Finset (Fin 7) :=
  univ.filter fun b => ∃ k ∈ s, s(lo k, hi k) = s(a,b)

private def localEdges (S : Finset (BondLabel n)) (i : Fin n) : Finset (Fin 8) :=
  univ.filter fun k => (i, k.castSucc) ∈ S

private def connector (S : Finset (BondLabel n)) (i : Fin n) : Bool :=
  decide ((i, Fin.last 8) ∈ S)

private def incoming (w : Orientation n) (i : Fin n) : Site n := (i, inPort (w i))
private def outgoing (w : Orientation n) (i : Fin n) : Site n := (i, outPort (w i))
private def atCell (i : Fin n) : Fin 7 ↪ Site n := ⟨(i, ·), fun _ _ h => congrArg Prod.snd h⟩

private def optional {α : Type*} (p : Prop) [Decidable p] (v : α) : Finset α :=
  if p then {v} else ∅

private theorem mem_optional {α : Type*} [DecidableEq α] (p : Prop) [Decidable p] (v x : α) :
    x ∈ optional p v ↔ p ∧ x = v := by by_cases h : p <;> simp [optional, h]

private theorem neighbors (hn : 2 ≤ n) (w : Orientation n) (S : Finset (BondLabel n))
    (i : Fin n) (a : Fin 7) :
    (bondGraph w S).neighborFinset (i,a) =
      ((innerNeighbors (localEdges S i) a).map (atCell i) ∪
        optional (a = inPort (w i) ∧ connector S (prevCell i)) (outgoing w (prevCell i))) ∪
        optional (a = outPort (w i) ∧ connector S i) (incoming w (nextCell i)) := by
  ext ⟨j,b⟩
  rw [SimpleGraph.mem_neighborFinset, ← SimpleGraph.mem_edgeSet, edges_selected hn]
  simp only [Finset.mem_coe, mem_image, mem_union, mem_map, mem_optional, innerNeighbors,
    localEdges, mem_filter, mem_univ, true_and, connector, decide_eq_true_eq, atCell,
    Prod.mk.injEq, outgoing, incoming]
  constructor
  · rintro ⟨⟨t,k⟩, hs, he⟩
    cases k using Fin.lastCases with
    | last =>
      rw [bond_connector, Sym2.eq_iff] at he
      rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₂
        exact Or.inr ⟨⟨rfl,hs⟩,rfl,rfl⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₂
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
        apply Or.inl; apply Or.inr
        rw [show prevCell (nextCell t) = t from (finRotate n).symm_apply_apply t]
        exact ⟨⟨rfl,hs⟩,rfl,rfl⟩
    | cast k =>
      rw [bond_internal] at he
      have h := congrArg (Sym2.map Prod.snd) he
      rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
        have hi := congrArg Prod.fst h₁ <;> have hj := congrArg Prod.fst h₂ <;>
        dsimp at hi hj <;> subst_vars <;> exact Or.inl (Or.inl ⟨_,⟨_,hs,h⟩,rfl⟩)
  · rintro ((⟨c,⟨k,hk,h⟩,hc⟩ | ⟨⟨rfl,hs⟩,rfl,rfl⟩) | ⟨⟨rfl,hs⟩,rfl,rfl⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc
      exact ⟨(_,k.castSucc), hk, (bond_internal ..).trans (congrArg (Sym2.map (i, ·)) h)⟩
    · refine ⟨(prevCell i, Fin.last 8), hs, ?_⟩
      rw [bond_connector, Sym2.eq_swap, show nextCell (prevCell i) = i from (finRotate n).apply_symm_apply i]
    · exact ⟨_,hs,bond_connector ..⟩

private theorem sum_neighbors {K : Type*} [AddCommMonoid K] (hn : 2 ≤ n)
    (w : Orientation n) (S : Finset (BondLabel n)) (x : Site n → K) (i : Fin n) (a : Fin 7) :
    ∑ v ∈ (bondGraph w S).neighborFinset (i,a), x v =
      (∑ b ∈ innerNeighbors (localEdges S i) a, x (i,b)) +
      (if a = inPort (w i) ∧ connector S (prevCell i) then x (outgoing w (prevCell i)) else 0) +
      (if a = outPort (w i) ∧ connector S i then x (incoming w (nextCell i)) else 0) := by
  rw [neighbors hn]
  let A := (innerNeighbors (localEdges S i) a).map (atCell i)
  have outside (j : Fin n) (b : Fin 7) (h : j ≠ i) : (j,b) ∉ A := by
    intro hv
    obtain ⟨c, _, hc⟩ := mem_map.mp hv
    exact h (Prod.mk.inj hc).1.symm
  have hp : prevCell i ≠ i := by
    intro he
    exact next_ne hn i (by rw [← he, show nextCell (prevCell i) = i from (finRotate n).apply_symm_apply i, he])
  have addOutside (v : Site n) (hv : v ∉ A) :
      (∑ z ∈ A ∪ {v}, x z) = (∑ b ∈ innerNeighbors (localEdges S i) a, x (i,b)) + x v := by
    rw [sum_union (disjoint_singleton_right.mpr hv), sum_singleton]
    simp only [A, sum_map]
    rfl
  have h₁ := addOutside (outgoing w (prevCell i)) (outside _ _ hp)
  have h₂ := addOutside (incoming w (nextCell i)) (outside _ _ (next_ne hn i))
  change ∑ v ∈ A ∪ _ ∪ _, x v = _
  by_cases l : a = inPort (w i) ∧ connector S (prevCell i) <;>
    by_cases r : a = outPort (w i) ∧ connector S i
  · exact (ports_ne _ (l.1.symm.trans r.1)).elim
  all_goals
    simp only [optional]
    first | rw [ite_eq_left l, ite_eq_right r, ite_eq_left l, ite_eq_right r]
          | rw [ite_eq_right l, ite_eq_left r, ite_eq_right l, ite_eq_left r]
          | rw [ite_eq_right l, ite_eq_right r, ite_eq_right l, ite_eq_right r]
    simp only [union_empty, add_zero]
    first | exact h₁ | exact h₂ | exact sum_map _ _ x


private def cellDegree (s : Finset (Fin 8)) (b l r : Bool) (a : Fin 7) : ℕ :=
  (innerNeighbors s a).card + (if a = inPort b ∧ l then 1 else 0) +
    (if a = outPort b ∧ r then 1 else 0)

private theorem degree_formula (hn : 2 ≤ n) (w : Orientation n) (S : Finset (BondLabel n))
    (i : Fin n) (a : Fin 7) :
    (bondGraph w S).degree (i,a) =
      cellDegree (localEdges S i) (w i) (connector S (prevCell i)) (connector S i) a := by
  simpa [cellDegree] using sum_neighbors hn w S (fun _ => (1 : ℕ)) i a

@[simp] private theorem local_univ (i : Fin n) : localEdges univ i = univ := by simp [localEdges]
@[simp] private theorem connector_univ (i : Fin n) : connector univ i = true := by simp [connector]

private theorem max_degree (hn : 2 ≤ n) (w : Orientation n) : (ringGraph w).maxDegree = 3 := by
  have bound : ∀ b a, cellDegree univ b true true a ≤ 3 := by decide
  have attains : ∀ b, cellDegree univ b true true 1 = 3 := by decide
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro ⟨i,a⟩
    simpa only [ringGraph, degree_formula hn, local_univ, connector_univ] using bound (w i) a
  · let i : Fin n := ⟨0, by omega⟩
    simpa only [ringGraph, degree_formula hn, local_univ, connector_univ, attains] using
      (ringGraph w).degree_le_maxDegree (i,1)

-- The two connector bits at a cell have equal parity in an even edge set.
-- These local truth tables involve only the eight internal bonds of a single cell.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cycle_cell : ∀ (s : Finset (Fin 8)) (b l r : Bool),
    (∀ a, Even (cellDegree s b l r a)) ↔ (∀ a, Even (cellDegree s false l r a)) := by
  decide

private theorem cycle_space (hn : 2 ≤ n) (w w' : Orientation n) (S : Finset (BondLabel n)) :
    InCycleSpace w S ↔ InCycleSpace w' S := by
  simp only [InCycleSpace, Prod.forall, degree_formula hn]
  exact forall_congr' fun i => (cycle_cell _ (w i) _ _).trans (cycle_cell _ (w' i) _ _).symm

private def pattern (zeroCovered choice : Bool) : Finset (Fin 8) :=
  if zeroCovered then (if choice then {1,3,5} else {2,4,7})
  else (if choice then {1,4,6} else {0,2,4})

private theorem pattern_bit : ∀ p t, decide (1 ∈ pattern p t) = t := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem matching_cell : ∀ (s : Finset (Fin 8)) (b l r : Bool),
    (∀ a, cellDegree s b l r a = 1) ↔
    l = !r ∧ s = pattern (if b then r else l) (decide (1 ∈ s)) := by
  decide

private def origin (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

private theorem next_val (i : Fin n) :
    (nextCell i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [nextCell, coe_finRotate]
    have h : i = Fin.last m ↔ i.val + 1 = m+1 := by simp [Fin.ext_iff]
    simp only [h]

private theorem next_induction (hn : 2 ≤ n) (P : Fin n → Prop) (h₀ : P (origin hn))
    (step : ∀ i, P i → P (nextCell i)) : ∀ i, P i := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ m =>
    intro i
    induction i using Fin.induction with
    | zero => exact h₀
    | succ k ih =>
      have h : nextCell k.castSucc = k.succ := finRotate_of_lt k.isLt
      exact h ▸ step k.castSucc ih

private def agreeSet (w : Orientation n) : Finset (Fin n) :=
  univ.filter fun i => w i = w (nextCell i)

@[simp] private theorem mem_agree (w : Orientation n) (i : Fin n) :
    i ∈ agreeSet w ↔ w i = w (nextCell i) := by simp [agreeSet]

-- Integrate a prescribed set of bit changes along the indexed cells.
private def scan (s : Finset (Fin n)) (b : Bool) (k : ℕ) : Bool :=
  if Even ((s.filter fun i => i.val < k).card) then b else !b

@[simp] private theorem scan_zero (s : Finset (Fin n)) (b : Bool) : scan s b 0 = b := by simp [scan]
private theorem scan_end (s : Finset (Fin n)) (b : Bool) :
    scan s b n = if Even s.card then b else !b := by
  rw [scan, Finset.filter_true_of_mem (fun (i : Fin n) _ => i.isLt)]

private theorem scan_step (s : Finset (Fin n)) (b : Bool) (i : Fin n) :
    scan s b (i.val + 1) = if i ∈ s then !scan s b i.val else scan s b i.val := by
  by_cases hi : i ∈ s
  · have he : (s.filter fun j => j.val < i.val + 1) =
        insert i (s.filter fun j => j.val < i.val) := by
      ext j
      simp only [mem_filter, mem_insert, Fin.ext_iff]
      by_cases h : j.val = i.val
      · have := Fin.ext h; subst j; simp [hi]
      · simp [h, show j.val < i.val + 1 ↔ j.val < i.val by omega]
    have hnot : i ∉ s.filter (fun j => j.val < i.val) := by simp
    simp only [scan, he, card_insert_of_notMem hnot, hi, ite_true, Nat.even_add_one]
    split_ifs <;> simp_all
  · have he : (s.filter fun j => j.val < i.val + 1) = s.filter (fun j => j.val < i.val) := by
      ext j
      simp only [mem_filter]
      by_cases h : j.val = i.val
      · have := Fin.ext h; subst j; simp [hi]
      · rw [show j.val < i.val + 1 ↔ j.val < i.val by omega]
    simp only [scan, he, ite_eq_right hi]

private theorem step_changes (w : Orientation n) (i : Fin n) :
    (if i ∈ (agreeSet w)ᶜ then !w i else w i) = w (nextCell i) := by
  simp only [mem_compl, mem_agree]
  cases w i <;> cases w (nextCell i) <;> decide

private theorem scan_recovers (hn : 2 ≤ n) (w : Orientation n) (i : Fin n) :
    scan (agreeSet w)ᶜ (w (origin hn)) i.val = w i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    induction i using Fin.induction with
    | zero => exact scan_zero _ _
    | succ k ih =>
      have h := scan_step (agreeSet w)ᶜ (w (origin hn)) k.castSucc
      rw [ih, step_changes] at h
      rw [show nextCell k.castSucc = k.succ from finRotate_of_lt k.isLt] at h
      exact h

private theorem even_changes (hn : 2 ≤ n) (w : Orientation n) : Even (agreeSet w)ᶜ.card := by
  let i : Fin n := ⟨n-1, by omega⟩
  have hi : i.val + 1 = n := by dsimp [i]; omega
  have hr : nextCell i = origin hn := Fin.ext (by rw [next_val, ite_eq_left hi]; rfl)
  have h := scan_step (agreeSet w)ᶜ (w (origin hn)) i
  rw [hi, scan_end, scan_recovers hn, step_changes, hr] at h
  by_contra hodd
  simp [hodd] at h

private def readWord (s : Finset (Fin n)) (b : Bool) : Orientation n := fun i => scan sᶜ b i.val

private theorem read_agrees (s : Finset (Fin n)) (b : Bool) (he : Even sᶜ.card) :
    agreeSet (readWord s b) = s := by
  ext i
  have hs := scan_step sᶜ b i
  have h : scan sᶜ b (nextCell i).val = scan sᶜ b (i.val+1) := by
    rw [next_val]
    split_ifs with h
    · rw [h, scan_end, ite_eq_left he, scan_zero]
    · rfl
  simp only [mem_agree, readWord, h, hs, mem_compl]
  by_cases hmem : i ∈ s <;> simp [hmem]

private def alternating (b : Bool) (i : Fin n) : Bool := if Even i.val then b else !b

private theorem alternating_next (he : Even n) (b : Bool) (i : Fin n) :
    alternating b (nextCell i) = !alternating b i := by
  simp only [alternating, next_val]
  split_ifs <;> simp_all [Nat.even_iff] <;> omega

private def selectBonds (u : Fin n → Finset (Fin 8)) (c : Orientation n) : Finset (BondLabel n) :=
  univ.filter fun e => (Fin.lastCases (motive := fun _ => Bool) (c e.1) (fun k => decide (k ∈ u e.1)) e.2) = true

@[simp] private theorem local_select (u : Fin n → Finset (Fin 8)) (c : Orientation n) (i : Fin n) :
    localEdges (selectBonds u c) i = u i := by ext k; simp [localEdges, selectBonds]

@[simp] private theorem connector_select (u : Fin n → Finset (Fin 8)) (c : Orientation n) (i : Fin n) :
    connector (selectBonds u c) i = c i := by
  simp only [connector, selectBonds, mem_filter, mem_univ, true_and, Fin.lastCases_last,
    Bool.decide_eq_true]

private theorem selection_ext {S T : Finset (BondLabel n)} (hu : ∀ i, localEdges S i = localEdges T i)
    (hc : connector S = connector T) : S = T := by
  ext ⟨i,k⟩
  cases k using Fin.lastCases with
  | last => simpa [connector] using congrArg (· = true) (congrFun hc i) |>.to_iff
  | cast k => simpa [localEdges] using (Finset.ext_iff.mp (hu i) k)

private abbrev PerfectSets (w : Orientation n) :=
  {S : Finset (BondLabel n) // ∀ v, (bondGraph w S).degree v = 1}

private theorem degree_one_iff (hn : 2 ≤ n) (w : Orientation n) (S : Finset (BondLabel n)) :
    (∀ v, (bondGraph w S).degree v = 1) ↔ ∀ i,
      connector S (prevCell i) = !connector S i ∧ localEdges S i =
        pattern (if w i then connector S i else connector S (prevCell i)) (decide (1 ∈ localEdges S i)) := by
  simp only [Prod.forall, degree_formula hn, matching_cell]

private def matchingLabels (w : Orientation n) (b : Bool) (t : Orientation n) :=
  selectBonds (fun i => pattern (if w i then alternating b i else alternating b (prevCell i)) (t i))
    (alternating b)

private theorem matchingLabels_valid (hn : 2 ≤ n) (he : Even n) (w : Orientation n) (b : Bool)
    (t : Orientation n) : ∀ v, (bondGraph w (matchingLabels w b t)).degree v = 1 := by
  rw [degree_one_iff hn]
  intro i
  simp only [matchingLabels, local_select, connector_select, pattern_bit, and_true]
  have h := alternating_next he b (prevCell i)
  rw [show nextCell (prevCell i) = i from (finRotate n).apply_symm_apply i] at h
  simp [h]

private def matchingCodes (hn : 2 ≤ n) (he : Even n) (w : Orientation n) :
    (Bool × Orientation n) ≃ PerfectSets w where
  toFun p := ⟨matchingLabels w p.1 p.2, matchingLabels_valid hn he w p.1 p.2⟩
  invFun S := (connector S.1 (origin hn), fun i => decide (1 ∈ localEdges S.1 i))
  left_inv := by rintro ⟨b,t⟩; simp [matchingLabels, origin, alternating, pattern_bit]
  right_inv := by
    intro S
    have hv := (degree_one_iff hn w S.1).mp S.2
    let b := connector S.1 (origin hn)
    have hc : alternating b = connector S.1 := by
      funext i
      apply next_induction hn (fun j => alternating b j = connector S.1 j) _ _ i
      · simp [alternating, origin, b]
      · intro j hj
        have hh := (hv (nextCell j)).1
        rw [show prevCell (nextCell j) = j from (finRotate n).symm_apply_apply j] at hh
        rw [alternating_next he, hj, hh, Bool.not_not]
    apply Subtype.ext
    apply selection_ext
    · intro i
      change localEdges (matchingLabels w b _) i = _
      simpa only [matchingLabels, local_select, hc] using (hv i).2.symm
    · funext i
      change connector (matchingLabels w b _) i = connector S.1 i
      simp only [matchingLabels, connector_select]
      exact congrFun hc i

private noncomputable def labelsOfGraph (w : Orientation n) (G : SimpleGraph (Site n)) :
    Finset (BondLabel n) := by
  classical exact univ.filter fun e => bond w e ∈ G.edgeSet

private theorem graph_of_labels (hn : 2 ≤ n) (w : Orientation n) (G : SimpleGraph (Site n))
    (hle : G ≤ ringGraph w) : bondGraph w (labelsOfGraph w G) = G := by
  classical
  apply SimpleGraph.edgeSet_injective
  rw [edges_selected hn]
  ext x
  simp only [Finset.mem_coe, mem_image, labelsOfGraph, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e,h,rfl⟩; exact h
  · intro hx
    have h := SimpleGraph.edgeSet_mono hle hx
    rw [edges_ring hn] at h
    obtain ⟨e,rfl⟩ := h
    exact ⟨e,hx,rfl⟩

private theorem labels_of_selection (hn : 2 ≤ n) (w : Orientation n) (S : Finset (BondLabel n)) :
    labelsOfGraph w (bondGraph w S) = S := by
  classical
  ext e
  simp [labelsOfGraph, edges_selected hn, (bonds_injective hn w).eq_iff]

private theorem selection_le (w : Orientation n) (S : Finset (BondLabel n)) :
    bondGraph w S ≤ ringGraph w :=
  SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr (Finset.image_mono _ (subset_univ S)))

private noncomputable def matchingSubgraphs (hn : 2 ≤ n) (w : Orientation n) :
    PerfectSets w ≃ {M : (ringGraph w).Subgraph // M.IsPerfectMatching} where
  toFun S := ⟨(ringGraph w).toSubgraph _ (selection_le w S.1), by
    classical
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff_forall_degree]
    simpa only [SimpleGraph.degree_toSubgraph] using S.2⟩
  invFun M := ⟨labelsOfGraph w M.1.spanningCoe, by
    classical
    intro v
    have hg := graph_of_labels hn w M.1.spanningCoe M.1.spanningCoe_le
    have hv := (SimpleGraph.Subgraph.isPerfectMatching_iff_forall_degree.mp M.2) v
    rw [← SimpleGraph.ncard_neighborSet, hg, SimpleGraph.ncard_neighborSet,
      SimpleGraph.Subgraph.degree_spanningCoe]
    exact hv⟩
  left_inv S := Subtype.ext (labels_of_selection hn w S.1)
  right_inv M := by
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · exact M.2.2.verts_eq_univ.symm
    · apply SimpleGraph.Subgraph.spanningCoe_inj.mp
      exact graph_of_labels hn w _ M.1.spanningCoe_le

private theorem match_count (hn : 2 ≤ n) (he : Even n) (w : Orientation n) :
    kekuleCount (ringGraph w) = 2 ^ (n + 1) := by
  unfold kekuleCount
  rw [← Nat.card_congr ((matchingCodes hn he w).trans (matchingSubgraphs hn w))]
  simp [Orientation, Nat.card_eq_fintype_card, pow_succ, Nat.mul_comm]

private def color (v : Site n) : Fin 2 := ⟨(v.1.val + v.2.val) % 2, by omega⟩

private theorem bipartite (hn : 2 ≤ n) (he : Even n) (w : Orientation n) :
    (ringGraph w).IsBipartite := by
  have sep (i : Fin n) (k : Fin 8) : color (i,lo k) ≠ color (i,hi k) := by
    fin_cases k <;> simp [color, lo, hi, Fin.ext_iff] <;> omega
  have cross (i : Fin n) : color (outgoing w i) ≠ color (incoming w (nextCell i)) := by
    have hn₂ := Nat.even_iff.mp he
    change (⟨_,_⟩ : Fin 2) ≠ ⟨_,_⟩
    rw [ne_eq, Fin.ext_iff]
    change (i.val + (outPort (w i)).val) % 2 ≠ ((nextCell i).val + (inPort (w (nextCell i))).val) % 2
    rw [next_val]
    cases w i <;> cases w (nextCell i) <;> simp only [inPort, outPort, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true, Bool.true_eq, reduceCtorEq, Fin.val_zero,
      Fin.reduceFinMk] <;> split_ifs <;> omega
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro u v huv
  obtain ⟨⟨i,k⟩,h⟩ := (ring_adj_bond hn w u v).mp huv
  cases k using Fin.lastCases with
  | last =>
    rw [bond_connector, Sym2.eq_iff] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact cross i
    · exact (cross i).symm
  | cast k =>
    rw [bond_internal, Sym2.eq_iff] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact sep i k
    · exact (sep i k).symm

private def visit (b : Bool) (a : Fin 7) := if b then a.rev else a

private def reverseCells (w : Orientation n) : Site n ≃ Site n where
  toFun v := (v.1, visit (w v.1) v.2)
  invFun v := (v.1, visit (w v.1) v.2)
  left_inv := by rintro ⟨i,a⟩; cases h : w i <;> simp [visit,h]
  right_inv := by rintro ⟨i,a⟩; cases h : w i <;> simp [visit,h]

private def tour (w : Orientation n) : Fin (n * 7) ≃ Site n :=
  finProdFinEquiv.symm.trans (reverseCells w)

private theorem tour_at (w : Orientation n) (i : Fin n) (a : Fin 7) :
    tour w (finProdFinEquiv (i,a)) = (i, visit (w i) a) := by
  simp [tour, reverseCells]

private theorem flatten_next (i : Fin n) (a : Fin 7) :
    nextCell (finProdFinEquiv (i,a)) =
      if a = 6 then finProdFinEquiv (nextCell i, (0 : Fin 7))
      else finProdFinEquiv (i, nextCell a) := by
  apply Fin.ext
  have ha := a.isLt
  have hi := i.isLt
  by_cases h : a = 6
  · rw [ite_eq_left h, next_val]
    subst a
    change (if 6 + 7 * i.val + 1 = n * 7 then 0 else 6 + 7 * i.val + 1) =
      0 + 7 * (nextCell i).val
    rw [next_val]; split_ifs <;> omega
  · rw [ite_eq_right h, next_val]
    change (if a.val + 7 * i.val + 1 = n * 7 then 0 else a.val + 7 * i.val + 1) =
      (nextCell a).val + 7 * i.val
    have h6 : a.val ≠ 6 := fun h₆ => h (Fin.ext h₆)
    rw [next_val]; split_ifs <;> omega

private theorem tour_step (hn : 2 ≤ n) (w : Orientation n) (t : Fin (n*7)) :
    (ringGraph w).Adj (tour w t) (tour w (nextCell t)) := by
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective t
  rw [flatten_next, tour_at]
  by_cases h : a = 6
  · subst a
    rw [ite_eq_left rfl, tour_at, ring_adj_bond hn]
    have first : ∀ b, visit b 0 = inPort b := by decide
    have last : ∀ b, visit b 6 = outPort b := by decide
    rw [first, last]
    exact ⟨_, bond_connector ..⟩
  · rw [ite_eq_right h, tour_at, ring_adj_bond hn]
    have path : ∀ (b : Bool) (a : Fin 7), a ≠ 6 → ∃ k : Fin 8,
        s(lo k, hi k) = s(visit b a, visit b (nextCell a)) := by decide
    obtain ⟨k,hk⟩ := path (w i) a h
    exact ⟨(i,k.castSucc), (bond_internal ..).trans (congrArg (Sym2.map (i, ·)) hk)⟩

private theorem cycle_step {m : ℕ} (hm : 2 ≤ m) {u v : Fin m} (h : (SimpleGraph.cycleGraph m).Adj u v) :
    u = nextCell v ∨ v = nextCell u := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k + 2 := ⟨m-2, by omega⟩
  simpa only [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', nextCell, finRotate_apply] using h

private theorem hamiltonian (hn : 2 ≤ n) (w : Orientation n) : (ringGraph w).IsHamiltonian := by
  have hc : Fintype.card (Site n) = n*7 := by simp [Site]
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by rw [hc]; omega), hc]
  refine ⟨⟨⟨tour w, ?_⟩, (tour w).injective⟩⟩
  intro u v huv
  rcases cycle_step (by omega) huv with rfl | rfl
  · exact (tour_step hn w _).symm
  · exact tour_step hn w _

private theorem prev_next (i : Fin n) : prevCell (nextCell i) = i := (finRotate n).symm_apply_apply i
private theorem next_prev (i : Fin n) : nextCell (prevCell i) = i := (finRotate n).apply_symm_apply i

-- External neighbors of the two terminals of a cell.
private def zeroMate (w : Orientation n) (i : Fin n) : Site n :=
  if w i then incoming w (nextCell i) else outgoing w (prevCell i)

private def sixMate (w : Orientation n) (i : Fin n) : Site n :=
  if w i then outgoing w (prevCell i) else incoming w (nextCell i)

private def tileNeighbors : Fin 7 → Finset (Fin 7) :=
  ![{1,3},{0,2,6},{1,3},{0,2,4},{3,5},{4,6},{1,5}]

private theorem tile_full : ∀ a, innerNeighbors univ a = tileNeighbors a := by decide

private def tileRows (y : Fin 7 → ℚ) (u v : ℚ) : Fin 7 → ℚ :=
  ![y 1 + y 3 + u, y 0 + y 2 + y 6, y 1 + y 3, y 0 + y 2 + y 4,
    y 3 + y 5, y 4 + y 6, y 1 + y 5 + v]

private theorem matrix_row (hn : 2 ≤ n) (w : Orientation n) (x : Site n → ℚ) (i : Fin n) (a : Fin 7) :
    ((ringGraph w).adjMatrix ℚ *ᵥ x) (i,a) =
      tileRows (fun k => x (i,k)) (x (zeroMate w i)) (x (sixMate w i)) a := by
  rw [SimpleGraph.adjMatrix_mulVec_apply, sum_neighbors hn, local_univ, connector_univ,
    connector_univ, tile_full]
  cases h : w i <;> fin_cases a <;>
    norm_num [h, tileNeighbors, tileRows, zeroMate, sixMate, inPort, outPort] <;> ring

-- The minority-site equations leave one majority amplitude. The remaining
-- three coordinates are fixed by the external amplitude at terminal six.
private def shape (t v : ℚ) : Fin 7 → ℚ :=
  ![t, -v/2, -t, v/2, 0, -v/2, 0]

private theorem tile_kernel (y : Fin 7 → ℚ) (u v : ℚ) :
    (∀ a, tileRows y u v a = 0) ↔ u = 0 ∧ y = shape (y 0) v := by
  constructor
  · intro h
    have h₀ := h 0; have h₁ := h 1; have h₂ := h 2; have h₃ := h 3
    have h₄ := h 4; have h₅ := h 5; have h₆ := h 6
    norm_num [tileRows] at h₀ h₁ h₂ h₃ h₄ h₅ h₆
    constructor
    · linarith
    · funext a; fin_cases a <;> norm_num [shape] <;> linarith
  · rintro ⟨rfl,hy⟩ a
    rw [hy]
    fin_cases a <;> norm_num [shape, tileRows] <;> ring

private abbrev Null (w : Orientation n) := LinearMap.ker ((ringGraph w).adjMatrix ℚ).mulVecLin

private theorem null_iff (hn : 2 ≤ n) (w : Orientation n) (x : Site n → ℚ) :
    x ∈ Null w ↔ ∀ i, x (zeroMate w i) = 0 ∧
      (fun a => x (i,a)) = shape (x (i,0)) (x (sixMate w i)) := by
  change (ringGraph w).adjMatrix ℚ *ᵥ x = 0 ↔ _
  constructor
  · intro hx i
    apply (tile_kernel ..).mp
    intro a
    rw [← matrix_row hn, hx, Pi.zero_apply]
  · intro h
    funext ⟨i,a⟩
    rw [matrix_row hn]
    exact (tile_kernel ..).mpr (h i) a

private def freeCells (w : Orientation n) : Finset (Fin n) :=
  univ.filter fun i => (zeroMate w i).2 ≠ 0

private theorem free_iff (w : Orientation n) (i : Fin n) :
    i ∈ freeCells w ↔ if w i then w (nextCell i) = true else w (prevCell i) = false := by
  simp only [freeCells, mem_filter, mem_univ, true_and]
  cases h : w i <;> cases hp : w (prevCell i) <;> cases hq : w (nextCell i) <;>
    simp [freeCells,zeroMate,incoming,outgoing,inPort,outPort,h,hp,hq,
      -finRotate_apply,-finRotate_symm_apply]

private def owner (w : Orientation n) (i : Fin n) := if w i then i else prevCell i
private def zeroEnd (w : Orientation n) (i : Fin n) := if w i then i else nextCell i

private def freeEquiv (w : Orientation n) : ↥(freeCells w) ≃ ↥(agreeSet w) where
  toFun i := ⟨owner w i.1, by
    have h := (free_iff w i.1).mp i.2
    rw [mem_agree]
    cases hw : w i.1 <;> simp [owner,hw,next_prev,-finRotate_apply,-finRotate_symm_apply] at h ⊢
    all_goals exact h⟩
  invFun i := ⟨zeroEnd w i.1, by
    have h := (mem_agree w i.1).mp i.2
    rw [free_iff]
    cases hw : w i.1 <;> simp [zeroEnd,hw,← h,prev_next,-finRotate_apply,-finRotate_symm_apply]⟩
  left_inv := by
    intro i
    have h := (free_iff w i.1).mp i.2
    apply Subtype.ext
    change zeroEnd w (owner w i.1) = i.1
    cases hw : w i.1 <;> simp [hw,-finRotate_apply,-finRotate_symm_apply] at h <;>
      simp [zeroEnd,owner,hw,h,next_prev,-finRotate_apply,-finRotate_symm_apply]
  right_inv := by
    intro i
    have h := (mem_agree w i.1).mp i.2
    apply Subtype.ext
    change owner w (zeroEnd w i.1) = i.1
    cases hw : w i.1 <;>
      simp [owner,zeroEnd,hw,← h,prev_next,-finRotate_apply,-finRotate_symm_apply]

private theorem zero_back (w : Orientation n) (i : Fin n) (h : (zeroMate w i).2 = 0) :
    zeroMate w (zeroMate w i).1 = (i,0) := by
  cases hw : w i <;> cases hp : w (prevCell i) <;> cases hq : w (nextCell i) <;>
    simp [zeroMate,hw,hp,hq,incoming,outgoing,inPort,outPort,next_prev,prev_next,
      -finRotate_apply,-finRotate_symm_apply] at h ⊢

private theorem six_terminal (w : Orientation n) (i : Fin n) :
    (sixMate w i).2 = 0 ∨ (sixMate w i).2 = 6 := by
  cases hw : w i <;> cases hp : w (prevCell i) <;> cases hq : w (nextCell i) <;>
    simp [sixMate, hw,hp,hq,incoming,outgoing,inPort,outPort,-finRotate_apply,-finRotate_symm_apply]

private theorem zero_terminal (w : Orientation n) (i : Fin n) :
    (zeroMate w i).2 = 0 ∨ (zeroMate w i).2 = 6 := by
  cases hw : w i <;> cases hp : w (prevCell i) <;> cases hq : w (nextCell i) <;>
    simp [zeroMate, hw,hp,hq,incoming,outgoing,inPort,outPort,-finRotate_apply,-finRotate_symm_apply]

private theorem forced_zero (hn : 2 ≤ n) (w : Orientation n) (x : Null w) (i : Fin n)
    (h : i ∉ freeCells w) : x.val (i,0) = 0 := by
  have hz : (zeroMate w i).2 = 0 := by simpa [freeCells] using h
  have hc := ((null_iff hn w x.val).mp x.property (zeroMate w i).1).1
  rwa [zero_back w i hz] at hc

private def restrictModes (w : Orientation n) : Null w →ₗ[ℚ] (↥(freeCells w) → ℚ) where
  toFun x i := x.val (i.1,0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def portValue (t : Fin n → ℚ) (p : Site n) : ℚ := if p.2 = 0 then t p.1 else 0

private theorem mode_terminal (hn : 2 ≤ n) (w : Orientation n) (x : Null w) (p : Site n)
    (hp : p.2 = 0 ∨ p.2 = 6) : x.val p = portValue (fun j => x.val (j,0)) p := by
  obtain ⟨i,a⟩ := p
  rcases hp with rfl | rfl
  · rfl
  · exact congrFun (((null_iff hn w _).mp x.property i).2) 6

private theorem restrict_injective (hn : 2 ≤ n) (w : Orientation n) : Function.Injective (restrictModes w) := by
  intro x y h
  have ht : (fun j => x.val (j,0)) = fun j => y.val (j,0) := by
    funext j
    by_cases hj : j ∈ freeCells w
    · exact congrFun h ⟨j,hj⟩
    · rw [forced_zero hn w x j hj, forced_zero hn w y j hj]
  apply Subtype.ext
  funext ⟨i,a⟩
  have hx := congrFun (((null_iff hn w _).mp x.property i).2) a
  have hy := congrFun (((null_iff hn w _).mp y.property i).2) a
  have he : x.val (sixMate w i) = y.val (sixMate w i) := by
    rw [mode_terminal hn w x _ (six_terminal w i), mode_terminal hn w y _ (six_terminal w i), ht]
  exact hx.trans (by rw [congrFun ht i, he]; exact hy.symm)

private def liftMode (w : Orientation n) (t : Fin n → ℚ) (p : Site n) : ℚ :=
  shape (t p.1) (portValue t (sixMate w p.1)) p.2

private theorem lift_terminal (w : Orientation n) (t : Fin n → ℚ) (p : Site n)
    (hp : p.2 = 0 ∨ p.2 = 6) : liftMode w t p = portValue t p := by
  obtain ⟨i,a⟩ := p
  rcases hp with rfl | rfl <;> rfl

private theorem restrict_surjective (hn : 2 ≤ n) (w : Orientation n) : Function.Surjective (restrictModes w) := by
  intro q
  let t (i : Fin n) : ℚ := if h : i ∈ freeCells w then q ⟨i,h⟩ else 0
  have mem : liftMode w t ∈ Null w := by
    apply (null_iff hn ..).mpr
    intro i
    constructor
    · rw [lift_terminal w t _ (zero_terminal w i)]
      unfold portValue
      split_ifs with hz
      · have h : (zeroMate w i).1 ∉ freeCells w := by
          simp only [freeCells, mem_filter, mem_univ, true_and, zero_back w i hz, not_not]
        simp [t,h]
      · rfl
    · rw [lift_terminal w t _ (six_terminal w i)]
      rfl
  refine ⟨⟨liftMode w t,mem⟩, ?_⟩
  funext i
  change t i.1 = q i
  simp [t,i.property]

private theorem nullity (hn : 2 ≤ n) (w : Orientation n) :
    huckelNullity (ringGraph w) = agreements w := by
  have rn := ((ringGraph w).adjMatrix ℚ).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at rn
  have hk : huckelNullity (ringGraph w) = Module.finrank ℚ (Null w) := by
    change Fintype.card (Site n) - Module.finrank ℚ (LinearMap.range _) = _
    rw [← rn, Nat.add_sub_cancel_left]
  rw [hk, (LinearEquiv.ofBijective _ ⟨restrict_injective hn w, restrict_surjective hn w⟩).finrank_eq,
    Module.finrank_pi, Fintype.card_congr (freeEquiv w)]
  exact Fintype.card_coe (agreeSet w)

private theorem even_compl_iff (he : Even n) (s : Finset (Fin n)) : Even sᶜ.card ↔ Even s.card := by
  have hle : s.card ≤ n := by simpa only [Fintype.card_fin] using s.card_le_univ
  rw [Finset.card_compl, Fintype.card_fin, Nat.even_sub hle]
  simp [he]

private abbrev FixedSets (n j : ℕ) := ↥((univ : Finset (Fin n)).powersetCard j)

private def populationCodes (hn : 2 ≤ n) (he : Even n) (j : ℕ) (hj : Even j) :
    (Bool × FixedSets n j) ≃ {w : Orientation n // agreements w = j} where
  toFun p := ⟨readWord p.2.1 p.1, by
    have hc := (mem_powersetCard.mp p.2.property).2
    change (agreeSet _).card = j
    rw [read_agrees _ _ ((even_compl_iff he _).mpr (hc.symm ▸ hj)), hc]⟩
  invFun w := (w.1 (origin hn), ⟨agreeSet w.1, mem_powersetCard.mpr ⟨subset_univ _, w.property⟩⟩)
  left_inv := by
    rintro ⟨b,s⟩
    apply Prod.ext
    · exact scan_zero ..
    · apply Subtype.ext
      have hc := (mem_powersetCard.mp s.property).2
      exact read_agrees _ _ ((even_compl_iff he _).mpr (hc.symm ▸ hj))
  right_inv w := by
    apply Subtype.ext
    funext i
    exact scan_recovers hn w.1 i

private theorem population_count (hn : 2 ≤ n) (he : Even n) (j : ℕ) :
    population n j = if Even j then 2 * n.choose j else 0 := by
  simp only [population, nullity hn]
  split_ifs with hj
  · rw [← Nat.card_congr (populationCodes hn he j hj)]
    simp [Nat.card_eq_fintype_card, FixedSets, Finset.card_powersetCard]
  · apply Nat.card_eq_zero.mpr
    left
    refine ⟨fun w => hj ?_⟩
    rw [← w.property]
    exact (even_compl_iff he _).mp (even_changes hn w.1)

theorem solution : DeepDiveExpansionFollowup6Target := by
  intro n hn he
  exact ⟨fun w => ⟨bonds_injective hn w, edges_ring hn w, bipartite hn he w,
    hamiltonian hn w, max_degree hn w, match_count hn he w, nullity hn w⟩,
    cycle_space hn, population_count hn he⟩

end DeepDiveExpansionFollowup6
