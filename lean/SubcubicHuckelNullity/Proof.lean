module

public import SubcubicHuckelNullity.Target
import Mathlib.Tactic

@[expose] public section

namespace SubcubicHuckelNullity

open SimpleGraph

/-! A rectangle is recorded by its two end columns. Its boundary includes only
the two end rungs, even if the ladder has more rungs in the interval. -/

@[ext] private structure Ends (L : Ladder n) where
  left : Fin (n + 1)
  right : Fin (n + 1)
  lt : left < right
  leftRung : left ∈ L.rungs
  rightRung : right ∈ L.rungs
  deriving DecidableEq

private def Ends.width {L : Ladder n} (p : Ends L) : ℕ := p.right.val - p.left.val + 1

private def Ends.boundary {L : Ladder n} (p : Ends L) : L.graph.Subgraph where
  verts := {v | p.left ≤ v.2 ∧ v.2 ≤ p.right}
  Adj u v := (p.left ≤ u.2 ∧ u.2 ≤ p.right) ∧ (p.left ≤ v.2 ∧ v.2 ≤ p.right) ∧
    ((u.1 = v.1 ∧ Nat.dist u.2.val v.2.val = 1) ∨
      (u.2 = v.2 ∧ u.1 ≠ v.1 ∧ (u.2 = p.left ∨ u.2 = p.right)))
  adj_sub := by
    rintro u v ⟨_, _, h | ⟨he, hs, hl | hr⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨he, hs, hl ▸ p.leftRung⟩
    · exact Or.inr ⟨he, hs, hr ▸ p.rightRung⟩
  edge_vert := fun h => h.1
  symm := ⟨by
    rintro u v ⟨hu, hv, h⟩
    refine ⟨hv, hu, ?_⟩
    rcases h with ⟨hs, hd⟩ | ⟨he, hs, hr⟩
    · exact Or.inl ⟨hs.symm, (Nat.dist_comm _ _).trans hd⟩
    · exact Or.inr ⟨he.symm, hs.symm, he ▸ hr⟩⟩

private theorem cyclicExit {m : ℕ} (p : Fin (m+3) → Prop)
    (yes : ∃ i, p i) (no : ∃ i, ¬p i) : ∃ i, p i ∧ ¬p (i + 1) := by
  classical
  by_contra! hc
  obtain ⟨a, ha⟩ := yes
  obtain ⟨b, hb⟩ := no
  have allSteps (t : ℕ) : p (a + Fin.ofNat (m+3) t) := by
    induction t with
    | zero => simpa using ha
    | succ t ih => simpa only [add_assoc, Fin.ofNat_add, Fin.val_one] using hc _ ih
  have h := allSteps (b - a).val
  exact hb (by simpa using h)

private theorem crossCoords {L : Ladder n} {u v : Vertex n} {i j : Fin (n+1)}
    (hij : i.val + 1 = j.val) (huv : L.graph.Adj u v) (hu : u.2 ≤ i) (hv : i < v.2) :
    u = (u.1, i) ∧ v = (u.1, j) := by
  rcases huv with ⟨hs, hd⟩ | ⟨he, _⟩
  · unfold Nat.dist at hd
    exact ⟨Prod.ext rfl (Fin.ext (by change u.2.val = i.val; omega)),
      Prod.ext hs.symm (Fin.ext (by change v.2.val = j.val; omega))⟩
  · rw [he] at hu
    omega

/-- A cyclic tour crosses each intermediate cut in both directions. Its two
crossings use different rails because the tour is injective and has length ≥ 3. -/
private theorem bothRails {L : Ladder n} {C : L.graph.Subgraph} {m : ℕ}
    (e : cycleGraph (m+3) ≃g C.coe) {i j : Fin (n+1)} (hij : i.val+1 = j.val)
    (low : ∃ t, (e t).val.2 ≤ i) (high : ∃ t, i < (e t).val.2) (s : Bool) :
    C.Adj (s,i) (s,j) := by
  let v (t : Fin (m+3)) : Vertex n := (e t).val
  have inj : Function.Injective v := Subtype.val_injective.comp e.injective
  have step (t : Fin (m+3)) : C.Adj (v t) (v (t+1)) := by
    apply e.map_rel_iff.mpr
    rw [cycleGraph_adj]
    exact Or.inr (add_sub_cancel_left t 1)
  obtain ⟨a, ha, ha'⟩ := cyclicExit (fun t => (v t).2 ≤ i) low (by simpa [v] using high)
  obtain ⟨b, hb, hb'⟩ := cyclicExit (fun t => i < (v t).2) high (by simpa [v] using low)
  have ⟨a₀,a₁⟩ := crossCoords hij (C.adj_sub (step a)) ha (lt_of_not_ge ha')
  have ⟨b₀,b₁⟩ := crossCoords hij (C.adj_sub (C.adj_symm (step b))) (le_of_not_gt hb') hb
  have different : (v a).1 ≠ (v (b+1)).1 := by
    intro he
    have h₀ := inj (a₀.trans ((congrArg (fun z => (z,i)) he).trans b₀.symm))
    have h₁ := inj (a₁.trans ((congrArg (fun z => (z,j)) he).trans b₁.symm))
    have bad : (1 + 1 : Fin (m+3)) = 0 := by
      have hh : b + (1+1) = b + 0 := by simpa [← add_assoc, ← h₀] using h₁
      exact add_left_cancel hh
    exact (show (1 + 1 : Fin (m+3)) ≠ 0 from ne_of_beq_false rfl) bad
  have haEdge := step a
  have hbEdge := C.adj_symm (step b)
  rw [a₁, a₀] at haEdge
  rw [b₁, b₀] at hbEdge
  have either : ∀ x y z : Bool, x ≠ y → z = x ∨ z = y := by decide
  rcases either _ _ s different with h | h
  · exact h ▸ haEdge
  · exact h ▸ hbEdge

private theorem twoNeighbors {V : Type*} {G : SimpleGraph V} {C : G.Subgraph} {m : ℕ}
    (e : cycleGraph (m+3) ≃g C.coe) {u} (hu : u ∈ C.verts) :
    ∃ x y, x ≠ y ∧ C.Adj u x ∧ C.Adj u y ∧ ∀ z, C.Adj u z → z = x ∨ z = y := by
  obtain ⟨t, ht⟩ := e.surjective ⟨u, hu⟩
  have neighbors (j : Fin (m+3)) : (cycleGraph (m+3)).Adj t j ↔ j = t-1 ∨ j = t+1 := by
    change j ∈ (cycleGraph _).neighborSet t ↔ _
    simp [cycleGraph_neighborSet]
  have rel (j : Fin (m+3)) : C.Adj u (e j).val ↔ (cycleGraph _).Adj t j := by
    change C.coe.Adj ⟨u,hu⟩ (e j) ↔ _
    rw [← ht, e.map_rel_iff]
  refine ⟨(e (t-1)).val, (e (t+1)).val, ?_, (rel _).2 ((neighbors _).2 (Or.inl rfl)),
    (rel _).2 ((neighbors _).2 (Or.inr rfl)), ?_⟩
  · intro h
    have he := e.injective (Subtype.ext h)
    rw [sub_eq_iff_eq_add, add_assoc, left_eq_add] at he
    exact (show (1 + 1 : Fin (m+3)) ≠ 0 from ne_of_beq_false rfl) he
  · intro z hz
    obtain ⟨j, hj⟩ := e.surjective ⟨z, C.edge_vert (C.adj_symm hz)⟩
    have hval := congrArg Subtype.val hj
    rcases (neighbors j).1 ((rel j).1 (hval.symm ▸ hz)) with h | h
    · exact Or.inl (h ▸ hval.symm)
    · exact Or.inr (h ▸ hval.symm)

private theorem cycleNatAdj {k : ℕ} (hk : 3 ≤ k) (u v : Fin k) :
    (cycleGraph k).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = k) ∨ (v.val = 0 ∧ u.val + 1 = k) := by
  let : NeZero k := ⟨by omega⟩
  rw [cycleGraph_adj']
  rcases lt_trichotomy u v with h | rfl | h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.sub_val_of_le h.le]
    omega
  · simp only [sub_self, Fin.val_zero]
    omega
  · rw [Fin.sub_val_of_le h.le, Fin.coe_sub_iff_lt.mpr h]
    omega

private def Ends.index {L : Ladder n} (p : Ends L) (v : p.boundary.verts) : Fin (2*p.width) :=
  ⟨if v.val.1 then 2*p.width-1-(v.val.2.val-p.left.val) else v.val.2.val-p.left.val, by
    have ⟨hl,hr⟩ := v.prop
    change p.left ≤ v.val.2 at hl
    change v.val.2 ≤ p.right at hr
    split <;> unfold Ends.width <;> omega⟩

private def Ends.tour {L : Ladder n} (p : Ends L) (t : Fin (2*p.width)) : p.boundary.verts :=
  let j := if t.val < p.width then t.val else 2*p.width-1-t.val
  have hj : j < p.width := by dsimp [j]; split <;> omega
  let col : Fin (n+1) := ⟨p.left.val+j, by dsimp [Ends.width] at hj; have := p.lt; omega⟩
  ⟨(decide (p.width ≤ t.val), col), by
    change p.left.val ≤ p.left.val+j ∧ p.left.val+j ≤ p.right.val
    dsimp [Ends.width] at hj
    have := p.lt
    omega⟩

private def Ends.indexEquiv {L : Ladder n} (p : Ends L) : p.boundary.verts ≃ Fin (2*p.width) where
  toFun := p.index
  invFun := p.tour
  left_inv := by
    rintro ⟨⟨s,i⟩, hl, hr⟩
    change p.left ≤ i at hl
    change i ≤ p.right at hr
    apply Subtype.ext
    cases s <;> apply Prod.ext <;> simp [Ends.tour, Ends.index, Ends.width, Fin.ext_iff] <;>
      (try split_ifs) <;> omega
  right_inv := by
    intro t
    apply Fin.ext
    have ht := t.isLt
    simp only [Ends.index, Ends.tour, decide_eq_true_eq]
    split_ifs <;> omega

private def Ends.iso {L : Ladder n} (p : Ends L) : cycleGraph (2*p.width) ≃g p.boundary.coe :=
  RelIso.symm ({ toEquiv := p.indexEquiv
                 map_rel_iff' := by
                   rintro ⟨⟨s,i⟩, hi, hi'⟩ ⟨⟨t,j⟩, hj, hj'⟩
                   change p.left ≤ i at hi
                   change i ≤ p.right at hi'
                   change p.left ≤ j at hj
                   change j ≤ p.right at hj'
                   have hlt := p.lt
                   rw [cycleNatAdj (by unfold Ends.width; omega)]
                   change _ ↔ (p.left ≤ i ∧ i ≤ p.right) ∧ (p.left ≤ j ∧ j ≤ p.right) ∧
                     ((s = t ∧ Nat.dist i.val j.val = 1) ∨
                     (i = j ∧ s ≠ t ∧ (i = p.left ∨ i = p.right)))
                   have hw : p.width = p.right.val - p.left.val + 1 := rfl
                   cases s <;> cases t <;>
                     simp only [Ends.indexEquiv, Equiv.coe_fn_mk, Ends.index, Bool.false_eq_true,
                       ite_true, ite_false, Nat.dist, Fin.ext_iff, Bool.true_eq_false,
                       hi, hi', hj, hj', true_and, and_true, false_and, and_false, or_false,
                       false_or, ne_eq, not_true_eq_false, not_false_eq_true, eq_self] <;> omega } :
    p.boundary.coe ≃g cycleGraph (2*p.width))

private theorem extremeRung {L : Ladder n} {C : L.graph.Subgraph} {m : ℕ}
    (e : cycleGraph (m+3) ≃g C.coe) {a b i : Fin (n+1)}
    (bounds : ∀ v ∈ C.verts, a ≤ v.2 ∧ v.2 ≤ b) (hi : i = a ∨ i = b)
    (hv : (false,i) ∈ C.verts) : C.Adj (false,i) (true,i) := by
  by_contra no
  have horiz {v : Vertex n} (h : C.Adj (false,i) v) :
      false = v.1 ∧ Nat.dist i.val v.2.val = 1 := by
    rcases C.adj_sub h with hrail | ⟨hc, hs, _⟩
    · exact hrail
    · have bval : ∀ s : Bool, false ≠ s → s = true := by decide
      have eq : v = (true,i) := Prod.ext (bval _ hs) hc.symm
      exact (no (eq ▸ h)).elim
  obtain ⟨x,y,ne,hx,hy,_⟩ := twoNeighbors e hv
  obtain ⟨sx,dx⟩ := horiz hx
  obtain ⟨sy,dy⟩ := horiz hy
  obtain ⟨xl,xr⟩ := bounds x (C.edge_vert (C.adj_symm hx))
  obtain ⟨yl,yr⟩ := bounds y (C.edge_vert (C.adj_symm hy))
  apply ne
  apply Prod.ext (sx.symm.trans sy)
  apply Fin.ext
  unfold Nat.dist at dx dy
  rcases hi with rfl | rfl <;> omega

private theorem classify {L : Ladder n} {C : L.graph.Subgraph} {k : ℕ} (hk : 3 ≤ k)
    (e : cycleGraph k ≃g C.coe) : ∃ p : Ends L, C = p.boundary ∧ k = 2*p.width := by
  classical
  obtain ⟨m,rfl⟩ : ∃ m, k = m+3 := ⟨k-3, by omega⟩
  let col (t : Fin (m+3)) := (e t).val.2
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image Finset.univ col Finset.univ_nonempty
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ col Finset.univ_nonempty
  let a := col l
  let b := col r
  have bounds (v) (hv : v ∈ C.verts) : a ≤ v.2 ∧ v.2 ≤ b := by
    obtain ⟨t,ht⟩ := e.surjective ⟨v,hv⟩
    have eq : col t = v.2 := congrArg (fun z : C.verts => z.val.2) ht
    exact ⟨eq ▸ hl t (Finset.mem_univ _), eq ▸ hr t (Finset.mem_univ _)⟩
  have hab : a < b := by
    by_contra h
    have inj : Function.Injective (fun t => (e t).val.1) := by
      intro i j he
      apply e.injective
      apply Subtype.ext
      apply Prod.ext he
      exact le_antisymm ((hr i (by simp)).trans ((le_of_not_gt h).trans (hl j (by simp))))
        ((hr j (by simp)).trans ((le_of_not_gt h).trans (hl i (by simp))))
    have card := Fintype.card_le_of_injective _ inj
    simp at card
  have rail (s : Bool) {i j : Fin (n+1)} (hi : a ≤ i) (hj : j ≤ b)
      (hij : i.val + 1 = j.val) : C.Adj (s,i) (s,j) :=
    bothRails e hij ⟨l, hi⟩ ⟨r, show i < b by omega⟩ s
  have vertex (s : Bool) {i : Fin (n+1)} (hl' : a ≤ i) (hr' : i ≤ b) : (s,i) ∈ C.verts := by
    by_cases hi : i < b
    · let j : Fin (n+1) := ⟨i.val+1, by omega⟩
      exact C.edge_vert (rail s hl' (j := j) (by change i.val+1 ≤ b.val; omega) rfl)
    · let j : Fin (n+1) := ⟨i.val-1, by omega⟩
      exact C.edge_vert (C.adj_symm (rail s (i := j) (by change a.val ≤ i.val-1; omega)
        hr' (by change i.val-1+1 = i.val; omega)))
  have la := extremeRung e bounds (i := a) (Or.inl rfl) (vertex false le_rfl hab.le)
  have rb := extremeRung e bounds (i := b) (Or.inr rfl) (vertex false hab.le le_rfl)
  have rungMem {i : Fin (n+1)} (h : C.Adj (false,i) (true,i)) : i ∈ L.rungs := by
    rcases C.adj_sub h with ⟨he,_⟩ | ⟨_,_,hrung⟩
    · cases he
    · exact hrung
  let p : Ends L := ⟨a,b,hab,rungMem la,rungMem rb⟩
  have vertEq : C.verts = p.boundary.verts := by
    ext v
    exact ⟨bounds v, fun ⟨h₁,h₂⟩ => vertex v.1 h₁ h₂⟩
  have edges {u v} (h : p.boundary.Adj u v) : C.Adj u v := by
    obtain ⟨s,i⟩ := u
    obtain ⟨t,j⟩ := v
    obtain ⟨⟨li,ri⟩, ⟨lj,rj⟩, h⟩ := h
    change a ≤ i at li
    change i ≤ b at ri
    change a ≤ j at lj
    change j ≤ b at rj
    rcases h with ⟨rfl, hd⟩ | ⟨he, hs, hrung⟩
    · change Nat.dist i.val j.val = 1 at hd
      unfold Nat.dist at hd
      by_cases hij : i < j
      · exact rail _ li rj (by omega)
      · exact C.adj_symm (rail _ lj ri (by omega))
    · change i = j at he
      subst j
      change i = a ∨ i = b at hrung
      rcases hrung with rfl | rfl <;> cases s <;> cases t <;> first
        | exact la | exact rb | exact C.adj_symm la | exact C.adj_symm rb | exact (hs rfl).elim
  have hw : 3 ≤ 2*p.width := by change 3 ≤ 2*(b.val-a.val+1); omega
  obtain ⟨d,hd⟩ : ∃ d, 2*p.width = d+3 := ⟨2*p.width-3, by omega⟩
  have pe : cycleGraph (d+3) ≃g p.boundary.coe := hd ▸ p.iso
  have eq : C = p.boundary := by
    apply Subgraph.ext vertEq
    funext u v
    apply propext
    refine ⟨fun h => ?_, edges⟩
    obtain ⟨x,y,hne,hx,hy,_⟩ := twoNeighbors pe (vertEq ▸ C.edge_vert h)
    obtain ⟨i,j,_,_,_,all⟩ := twoNeighbors e (C.edge_vert h)
    have h₁ := all _ (edges hx)
    have h₂ := all _ (edges hy)
    have h₃ := all _ h
    grind
  refine ⟨p, eq, ?_⟩
  have ec := Eq.mp (congrArg (fun D : L.graph.Subgraph => cycleGraph (m+3) ≃g D.coe) eq) e
  simpa using Fintype.card_congr (p.iso.symm.comp ec).toEquiv

private theorem Ends.boundary_injective {L : Ladder n} :
    Function.Injective (Ends.boundary (L := L)) := by
  intro p q h
  have inc {p q : Ends L} (he : p.boundary = q.boundary) {i : Fin (n+1)}
      (hl : p.left ≤ i) (hr : i ≤ p.right) : q.left ≤ i ∧ i ≤ q.right := by
    have hv : (false,i) ∈ p.boundary.verts := ⟨hl,hr⟩
    change (false,i) ∈ q.boundary.verts
    rw [← he]
    exact hv
  apply Ends.ext
  · exact le_antisymm (inc h.symm le_rfl q.lt.le).1 (inc h le_rfl p.lt.le).1
  · exact le_antisymm (inc h p.lt.le le_rfl).2 (inc h.symm q.lt.le le_rfl).2

private def rung (L : Ladder n) (i : ℕ) : Bool :=
  if hi : i < n+1 then decide ((⟨i,hi⟩ : Fin (n+1)) ∈ L.rungs) else false

private theorem rung_fin (L : Ladder n) (i : Fin (n+1)) :
    rung L i.val = true ↔ i ∈ L.rungs := by simp [rung, i.isLt]

private def starts (L : Ladder n) (d : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun i => rung L i && rung L (i+d)

private theorem count_via {V W A : Type*} [Fintype V] [Fintype A]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : A → {C : G.Subgraph // Nonempty (H ≃g C.coe)}) (hf : Function.Bijective f) :
    G.copyCount H = Fintype.card A := by
  classical
  unfold SimpleGraph.copyCount
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.ofBijective f hf).symm

private theorem count_width (L : Ladder n) {d : ℕ} (hd : 0 < d) :
    L.graph.copyCount (cycleGraph (2*(d+1))) = (starts L d).card := by
  classical
  let k := 2*(d+1)
  let S := {C : L.graph.Subgraph // Nonempty (cycleGraph k ≃g C.coe)}
  let endsOf (i : starts L d) : Ends L := by
    obtain ⟨hi,hl,hr⟩ : i.val < n+1 ∧ rung L i.val = true ∧ rung L (i.val+d) = true := by
      simpa [starts] using i.prop
    have hr' : i.val+d < n+1 := by by_contra h; simp [rung,h] at hr
    exact ⟨⟨i.val,hi⟩, ⟨i.val+d,hr'⟩, by change i.val < i.val+d; omega,
      (rung_fin _ _).mp hl, (rung_fin _ _).mp hr⟩
  have width (i : starts L d) : 2*(endsOf i).width = k := by
    change 2*(i.val+d-i.val+1) = 2*(d+1)
    omega
  let pack (i : starts L d) : S :=
    ⟨(endsOf i).boundary, ⟨(width i) ▸ (endsOf i).iso⟩⟩
  have bij : Function.Bijective pack := by
    constructor
    · intro i j h
      have he := Ends.boundary_injective (congrArg Subtype.val h)
      exact Subtype.ext (congrArg (fun p : Ends L => p.left.val) he)
    · rintro ⟨C,⟨e⟩⟩
      obtain ⟨p,hp,hw⟩ := classify (by dsimp [k]; omega) e
      have hlt := p.lt
      have hright : p.left.val+d = p.right.val := by dsimp [k, Ends.width] at hw; omega
      have mem : p.left.val ∈ starts L d := by
        simp [starts, hright, p.left.isLt, rung_fin, p.leftRung, p.rightRung]
      let i : starts L d := ⟨p.left.val,mem⟩
      have he : endsOf i = p := Ends.ext rfl (Fin.ext hright)
      exact ⟨i, Subtype.ext ((congrArg Ends.boundary he).trans hp.symm)⟩
  exact (count_via pack bij).trans (Fintype.card_coe _)

private theorem same_of_distances (P Q : Ladder n)
    (h : ∀ d, 0 < d → (starts P d).card = (starts Q d).card) :
    SameCycleCounts P.graph Q.graph := by
  intro k hk
  by_cases good : ∃ d, 0 < d ∧ k = 2*(d+1)
  · obtain ⟨d,hd,rfl⟩ := good
    simpa only [count_width _ hd] using h d hd
  · have zero (L : Ladder n) : L.graph.copyCount (cycleGraph k) = 0 := by
      apply SimpleGraph.copyCount_eq_zero.mpr
      rintro ⟨f⟩
      obtain ⟨p,_,hwidth⟩ := classify hk f.isoToSubgraph
      apply good
      exact ⟨p.right.val-p.left.val, by have := p.lt; omega, hwidth⟩
    rw [zero P, zero Q]

/-! The zero-energy equation along a rail is a second-order recurrence.
Switching rails at alternate columns separates its two initial coordinates. -/

private def side : ℕ → Bool → Bool
  | 0, s => s
  | k+1, s => !(side k s)

private theorem side_not (k : ℕ) (s : Bool) : side k (!s) = !(side k s) := by
  induction k <;> simp_all [side]

private theorem side_inv (k : ℕ) (s : Bool) : side k (side k s) = s := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [side, side_not, Bool.not_not] using ih

private def transfer (r : ℕ → Bool) : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | j+1 => let z := transfer r j; (z.2, -z.1 - (if r j then z.2 else 0))

private def weight (r : ℕ → Bool) (k : ℕ) := (transfer r k).1

private theorem weight_step (r : ℕ → Bool) (j : ℕ) :
    weight r (j+2) = -weight r j - (if r j then weight r (j+1) else 0) := rfl

private def pad (x : Vertex n → ℚ) (s : Bool) : ℕ → ℚ
  | 0 => 0
  | j+1 => if hj : j < n+1 then x (s,⟨j,hj⟩) else 0

private def point (n : ℕ) (s : Bool) (k : ℕ) (v : Vertex n) : ℚ :=
  if s = v.1 ∧ k = v.2.val+1 then 1 else 0

private theorem point_dot (x : Vertex n → ℚ) (s : Bool) (k : ℕ) :
    dotProduct (point n s k) x = pad x s k := by
  cases k with
  | zero =>
    have h : point n s 0 = 0 := by funext v; simp [point]
    simp [h,pad]
  | succ j =>
    by_cases hj : j < n+1
    · let i : Fin (n+1) := ⟨j,hj⟩
      have he : point n s (j+1) = Pi.single (s,i) 1 := by
        funext v
        simp [point, Pi.single_apply, Prod.ext_iff, Fin.ext_iff, i, eq_comm]
      simp [he,pad,hj,i]
    · have he : point n s (j+1) = 0 := by
        funext v
        have hne : j ≠ v.2.val := by omega
        simp [point,hne]
      simp [he,pad,hj]

private theorem ladderRow (L : Ladder n) (s : Bool) (i : Fin (n+1)) :
    (L.graph.adjMatrix ℚ) (s,i) = point n s i.val +
      (if rung L i.val then point n (!s) (i.val+1) else 0) + point n s (i.val+2) := by
  funext ⟨t,j⟩
  rw [SimpleGraph.adjMatrix_apply]
  change (if ((s = t ∧ Nat.dist i.val j.val = 1) ∨
                  (i = j ∧ s ≠ t ∧ i ∈ L.rungs)) then (1 : ℚ) else 0) = _
  by_cases hr : i ∈ L.rungs <;> cases s <;> cases t <;>
    simp [rung, hr, i.isLt, point, Nat.dist, Fin.ext_iff] <;>
    split_ifs <;> first | omega | norm_num

private def seqAt (x : Vertex n → ℚ) (s : Bool) (k : ℕ) := pad x (side k s) k

private theorem row_eq (L : Ladder n) (x : Vertex n → ℚ) (s : Bool) (i : Fin (n+1)) :
    (L.graph.adjMatrix ℚ).mulVec x (side i.val s,i) =
      seqAt x s i.val + (if rung L i.val then seqAt x s (i.val+1) else 0) +
        seqAt x s (i.val+2) := by
  change dotProduct _ _ = _
  rw [ladderRow, add_dotProduct, add_dotProduct]
  cases hr : rung L i.val <;> simp [point_dot, seqAt, side]

private abbrev NullSpace (L : Ladder n) := LinearMap.ker (L.graph.adjMatrix ℚ).mulVecLin

private theorem kernel_seq (L : Ladder n) (x : NullSpace L) (s : Bool) (k : ℕ)
    (hk : k ≤ n+2) : seqAt x.val s k = (weight (rung L) k : ℚ) * x.val (!s,0) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [seqAt,pad,weight,transfer]
  | one => simp [seqAt,pad,side,weight,transfer]
  | more j h₀ h₁ =>
    let i : Fin (n+1) := ⟨j,by omega⟩
    have eq := row_eq L x.val s i
    have hx : (L.graph.adjMatrix ℚ).mulVec x.val = 0 := x.prop
    rw [hx] at eq
    change 0 = seqAt x.val s j + (if rung L j then seqAt x.val s (j+1) else 0) +
      seqAt x.val s (j+2) at eq
    rw [h₀ (by omega), h₁ (by omega)] at eq
    rw [weight_step]
    cases hv : rung L j <;> simp [hv] at eq ⊢ <;> linarith

private def firstValues (L : Ladder n) : NullSpace L →ₗ[ℚ] (Bool → ℚ) where
  toFun x s := x.val (!s,0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem first_inj (L : Ladder n) : Function.Injective (firstValues L) := by
  intro x y he
  apply Subtype.ext
  funext ⟨s,i⟩
  let t := side (i.val+1) s
  have hx := kernel_seq L x t (i.val+1) (by omega)
  have hy := kernel_seq L y t (i.val+1) (by omega)
  have h₀ : x.val (!t,0) = y.val (!t,0) := congrFun he t
  rw [← h₀] at hy
  have same := hx.trans hy.symm
  simpa only [seqAt, pad, dite_eq_left i.isLt, t, side_inv] using same

private def extend (L : Ladder n) (q : Bool → ℚ) (v : Vertex n) : ℚ :=
  (weight (rung L) (v.2.val+1) : ℚ) * q (side (v.2.val+1) v.1)

private theorem extend_seq (L : Ladder n) (h : weight (rung L) (n+2) = 0)
    (q : Bool → ℚ) (s : Bool) (k : ℕ) (hk : k ≤ n+2) :
    seqAt (extend L q) s k = (weight (rung L) k : ℚ) * q s := by
  cases k with
  | zero => simp [seqAt,pad,weight,transfer]
  | succ j =>
    by_cases hj : j < n+1
    · simp [seqAt,pad,hj,extend,side_inv]
    · have eq : j+1 = n+2 := by omega
      simp [seqAt,pad,hj, eq ▸ h]

private theorem extend_mem (L : Ladder n) (h : weight (rung L) (n+2) = 0)
    (q : Bool → ℚ) : extend L q ∈ NullSpace L := by
  change (L.graph.adjMatrix ℚ).mulVec (extend L q) = 0
  funext ⟨s,i⟩
  let t := side i.val s
  have row := row_eq L (extend L q) t i
  rw [show side i.val t = s from side_inv _ _,
      extend_seq L h q t i.val (by omega), extend_seq L h q t (i.val+1) (by omega),
      extend_seq L h q t (i.val+2) (by omega), weight_step] at row
  change (L.graph.adjMatrix ℚ).mulVec (extend L q) (s,i) = 0
  rw [row]
  cases hr : rung L i.val <;> simp
  ring

private theorem nullity_formula (L : Ladder n) :
    huckelNullity L.graph = if weight (rung L) (n+2) = 0 then 2 else 0 := by
  have rn := (L.graph.adjMatrix ℚ).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at rn
  have hk : huckelNullity L.graph = Module.finrank ℚ (NullSpace L) := by
    change Fintype.card (Vertex n) - Module.finrank ℚ (LinearMap.range _) = _
    rw [← rn, Nat.add_sub_cancel_left]
  rw [hk]
  split_ifs with h
  · have surj : Function.Surjective (firstValues L) := by
      intro q
      refine ⟨⟨extend L q, extend_mem L h q⟩, ?_⟩
      funext s
      simp [firstValues,extend,side,weight,transfer]
    simpa using (LinearEquiv.ofBijective _ ⟨first_inj L,surj⟩).finrank_eq
  · have trivial (x : NullSpace L) : x = 0 := by
      apply first_inj L
      funext s
      have eq := kernel_seq L x s (n+2) le_rfl
      have nz : (weight (rung L) (n+2) : ℚ) ≠ 0 := by exact_mod_cast h
      have hz : (weight (rung L) (n+2) : ℚ) * x.val (!s,0) = 0 := by
        simpa [seqAt,pad] using eq.symm
      exact (mul_eq_zero.mp hz).resolve_left nz
    let : Subsingleton (NullSpace L) := ⟨fun x y => (trivial x).trans (trivial y).symm⟩
    exact Module.finrank_zero_of_subsingleton

private def fullRank : Ladder 13 := ⟨{0,1,3,4,7,8,9,13}, by decide, by decide⟩
private def deficient : Ladder 13 := ⟨{0,1,5,6,7,9,10,13}, by decide, by decide⟩

private theorem starts_large (L : Ladder n) (d : ℕ) (hd : n < d) : starts L d = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i
  have tooFar : ¬ i+d < n+1 := by omega
  have hr : rung L (i+d) = false := dite_eq_right tooFar
  simp [starts,hr]

private theorem witnesses_cycles : SameCycleCounts fullRank.graph deficient.graph := by
  apply same_of_distances
  intro d _
  by_cases hd : d < 14
  · have h : ∀ i : Fin 14, (starts fullRank i).card = (starts deficient i).card := by decide
    exact h ⟨d,hd⟩
  · rw [starts_large _ _ (by omega), starts_large _ _ (by omega)]

private def railMatching (L : Ladder 13) : L.graph.Subgraph where
  verts := Set.univ
  Adj u v := u.1 = v.1 ∧ u.2.val / 2 = v.2.val / 2 ∧ u.2 ≠ v.2
  adj_sub := by
    rintro u v ⟨hs,hp,hn⟩
    have h : ∀ i j : Fin 14, i.val/2 = j.val/2 → i ≠ j → Nat.dist i.val j.val = 1 := by decide
    exact Or.inl ⟨hs,h _ _ hp hn⟩
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun _ _ ⟨hs,hp,hn⟩ => ⟨hs.symm,hp.symm,hn.symm⟩⟩

private theorem kekule (L : Ladder 13) (hd : L.graph.maxDegree ≤ 3) :
    IsConnectedSubcubicKekulean L.graph := by
  refine ⟨?_,hd,railMatching L,Subgraph.isPerfectMatching_iff.mpr ?_⟩
  · let p : Ends L := ⟨0,13,by decide,L.left_mem,L.right_mem⟩
    have e : cycleGraph 28 ≃g p.boundary.coe := p.iso
    apply ((connected_cycleGraph_add_one (n := 27)).map e.toHom e.surjective).map p.boundary.hom
    intro v
    exact ⟨⟨v,show (0 : Fin 14) ≤ v.2 ∧ v.2 ≤ 13 by
      change 0 ≤ v.2.val ∧ v.2.val ≤ 13
      omega⟩,rfl⟩
  · change ∀ u : Vertex 13, ∃! v : Vertex 13,
      u.1 = v.1 ∧ u.2.val/2 = v.2.val/2 ∧ u.2 ≠ v.2
    unfold ExistsUnique
    decide

private theorem packing_three (L : Ladder 13) (a b cover : Fin 3 → Fin 14)
    (valid : ∀ i, a i ∈ L.rungs ∧ b i ∈ L.rungs ∧ (a i).val+1 = (b i).val)
    (sep : ∀ i j, i ≠ j → b i < a j ∨ b j < a i)
    (meets : ∀ u v : Fin 14, u ∈ L.rungs → v ∈ L.rungs → u.val+1 = v.val →
      ∃ i, u ≤ cover i ∧ cover i ≤ v) : IsGreatest {k | PacksSquares L.graph k} 3 := by
  let p (i : Fin 3) : Ends L := ⟨a i,b i,by have := (valid i).2.2; omega,
    (valid i).1,(valid i).2.1⟩
  constructor
  · refine ⟨fun i => (p i).boundary, fun i => ⟨?_⟩, ?_⟩
    · have hw : 2*(p i).width = 4 := by
        change 2*((b i).val-(a i).val+1) = 4
        have := (valid i).2.2
        omega
      exact hw ▸ (p i).iso
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro v ⟨hl,hr⟩ ⟨hl',hr'⟩
      change a i ≤ v.2 at hl
      change v.2 ≤ b i at hr
      change a j ≤ v.2 at hl'
      change v.2 ≤ b j at hr'
      rcases sep i j hij with h | h <;> omega
  · rintro k ⟨C,iso,dis⟩
    have hit (i : Fin k) : ∃ j, (false,cover j) ∈ (C i).verts := by
      obtain ⟨t,he,hw⟩ := classify (by decide : 3 ≤ 4) (iso i).some
      obtain ⟨j,hj⟩ := meets t.left t.right t.leftRung t.rightRung (by
        dsimp [Ends.width] at hw
        have := t.lt
        omega)
      rw [he]
      exact ⟨j,hj⟩
    choose f hf using hit
    have inj : Function.Injective f := by
      intro i j hij
      by_contra ne
      exact Set.disjoint_left.mp (dis ne) (hf i) (hij.symm ▸ hf j)
    simpa using Fintype.card_le_of_injective f inj

private theorem threshold_witness :
    ∃ P Q : Ladder 13, IsConnectedSubcubicKekulean P.graph ∧
      IsConnectedSubcubicKekulean Q.graph ∧ SameCycleCounts P.graph Q.graph ∧
      IsGreatest {k | PacksSquares P.graph k} 3 ∧ IsGreatest {k | PacksSquares Q.graph k} 3 ∧
      huckelNullity P.graph = 0 ∧ huckelNullity Q.graph = 2 := by
  refine ⟨fullRank, deficient, kekule _ (by decide), kekule _ (by decide), witnesses_cycles,
    packing_three _ ![0,3,7] ![1,4,8] ![0,3,8] (by decide) (by decide) (by decide),
    packing_three _ ![0,5,9] ![1,6,10] ![0,6,9] (by decide) (by decide) (by decide), ?_, ?_⟩
  all_goals rw [nullity_formula]; decide

/-! Finite certificate for minimality. Each mask is represented by its end
bits and its interior rungs. The distance fingerprint uses the intersections
of this mask with its shifts, one for each positive rung separation. -/

private def mask (L : Ladder n) :=
  (BitVec.ofBoolListLE ((List.range (n+1)).map (rung L))).toNat

private theorem mask_bit (L : Ladder n) (i : ℕ) : (mask L).testBit i = rung L i := by
  change (BitVec.ofBoolListLE _).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < n+1
  · simp [List.getElem?_range hi]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)]
    simp [rung, hi]

private theorem mask_lt (L : Ladder n) : mask L < 2^(n+1) := by
  simpa [mask] using (BitVec.ofBoolListLE ((List.range (n+1)).map (rung L))).isLt

private def tally (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tally m k + (m.testBit k).toNat

private theorem tally_eq (m k : ℕ) :
    tally m k = ((Finset.range k).filter fun i => m.testBit i).card := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [Finset.range_add_one, tally, ih, Finset.filter_insert]
    cases h : m.testBit k <;> simp [h]

private def multiplicity (n m d : ℕ) := tally (m &&& (m >>> d)) (n+1)

private theorem multiplicity_eq (L : Ladder n) (d : ℕ) :
    multiplicity n (mask L) d = (starts L d).card := by
  simp [multiplicity,tally_eq,starts,mask_bit,Nat.add_comm d]

private def fingerprint (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => 16 * fingerprint n m d + multiplicity n m (d+1)

private theorem fingerprint_eq (P Q : Ladder n) (h : SameCycleCounts P.graph Q.graph) (d : ℕ) :
    fingerprint n (mask P) d = fingerprint n (mask Q) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hc := h (2*(d+1+1)) (by omega)
    simpa only [fingerprint, ih, multiplicity_eq, Nat.add_right_inj] using
      (show (starts P (d+1)).card = (starts Q (d+1)).card by
        simpa only [count_width _ (Nat.succ_pos d)] using hc)

private def record (n m : ℕ) : ℕ × Bool :=
  (fingerprint n m n, decide (weight m.testBit (n+2) = 0))

private def records (n : ℕ) : List (ℕ × Bool) :=
  ((List.range (2^(n+1))).filter fun m => m.testBit 0 && m.testBit n).map (record n)

private theorem record_mem (L : Ladder n) : record n (mask L) ∈ records n := by
  apply List.mem_map.mpr
  refine ⟨mask L, ?_,rfl⟩
  simp only [List.mem_filter,List.mem_range,Bool.and_eq_true,mask_bit]
  exact ⟨mask_lt L,(rung_fin L 0).mpr L.left_mem,(rung_fin L (Fin.last n)).mpr L.right_mem⟩

private def uniform (xs : List (ℕ × Bool)) := xs.all Prod.snd || xs.all (fun a => !a.2)

/-- Split a mixed group on a fingerprint bit. A successful leaf contains
only singular ladders or only nonsingular ladders. -/
private def checkGroups : ℕ → List (ℕ × Bool) → Bool
  | 0, xs => uniform xs
  | j+1, xs => uniform xs ||
      (checkGroups j (xs.filter fun a => a.1.testBit j) &&
       checkGroups j (xs.filter fun a => !(a.1.testBit j)))

private theorem uniform_eq {xs : List (ℕ × Bool)} {a b : ℕ × Bool}
    (hu : uniform xs = true) (ha : a ∈ xs) (hb : b ∈ xs) : a.2 = b.2 := by
  rcases Bool.or_eq_true_iff.mp hu with h | h <;>
    have hx := List.all_eq_true.mp h a ha <;>
    have hy := List.all_eq_true.mp h b hb <;> grind

private theorem consistent {bits : ℕ} {xs : List (ℕ × Bool)} (hs : checkGroups bits xs = true)
    {a b : ℕ × Bool} (ha : a ∈ xs) (hb : b ∈ xs) (he : a.1 = b.1) : a.2 = b.2 := by
  induction bits generalizing xs with
  | zero => exact uniform_eq hs ha hb
  | succ j ih =>
    rcases Bool.or_eq_true_iff.mp hs with hu | both
    · exact uniform_eq hu ha hb
    · obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp both
      cases h : a.1.testBit j
      · apply ih no <;> simp [ha,hb,h,← he]
      · apply ih yes <;> simp [ha,hb,h,← he]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem checked_spans (n : ℕ) (hn : n < 13) : checkGroups (4*n) (records n) = true := by
  interval_cases n <;> decide +kernel

private theorem below_threshold {n : ℕ} (hn : n < 13) (P Q : Ladder n)
    (h : SameCycleCounts P.graph Q.graph) : huckelNullity P.graph = huckelNullity Q.graph := by
  have eq := consistent (checked_spans n hn) (record_mem P) (record_mem Q) (fingerprint_eq P Q h n)
  change decide (weight (mask P).testBit (n+2) = 0) = decide (weight (mask Q).testBit (n+2) = 0) at eq
  rw [funext (mask_bit P), funext (mask_bit Q)] at eq
  simp only [nullity_formula]
  by_cases hp : weight (rung P) (n+2) = 0 <;> simp_all

theorem solution : SubcubicHuckelNullityTarget :=
  ⟨threshold_witness, fun _ hn P Q => below_threshold hn P Q⟩

end SubcubicHuckelNullity
