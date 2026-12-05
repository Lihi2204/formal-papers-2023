module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.LazyWalkMajorization

import PaperLib.Probability.TreeHeatKernel.Boundary

/-!
# Open-Neighborhood Isoperimetry and Half-Quasi-Ball Majorization

Formalizes the isoperimetric, structural, and majorization ingredients of Section 4 of
Angel–Richey–Spinka–Yehudayoff (`arXiv:2302.00760`) for simple (non-lazy) random walks on
locally finite $d$-regular trees ($d \ge 2$):

* `Papers.arxiv_2302_00760.prop_isoSimple`: open-neighborhood isoperimetric inequality
  $|N'(J)| \ge 1 + (d - 1)|J|$ for nonempty finite $J$.
* `Papers.arxiv_2302_00760.isHalfQuasiBall_of_downwardClosed` and
  `Papers.arxiv_2302_00760.obs_half_quasi_ball`: $K'_i(B)$ is a half-quasi-ball of opposite
  parity when $B$ is a half-quasi-ball.
* `Papers.arxiv_2302_00760.sum_card_kPrimeSet_eq`,
  `Papers.arxiv_2302_00760.card_kPrimeSet_halfQuasiBall_one`,
  `Papers.arxiv_2302_00760.card_kPrimeSet_halfQuasiBall_of_ge_two`.
* `Papers.arxiv_2302_00760.kPrimeSet_majorizedBy_halfQuasiBall` and
  `Papers.arxiv_2302_00760.prop_qstar2`: dominance $(|K'_i(B)|) \prec (|K'_i(J)|)$ and
  $\sum_{i=1}^d q^*(|K'_i(J)|) \le \sum_{i=1}^d q^*(|K'_i(B)|)$.

## Source correspondence

* `permuted-RW-20.tex` Section 4:
  * `\label{prop:isoSimple}` (lines 601–613): `prop_isoSimple`.
  * `\label{prop:q*2}` (lines 620–642): `prop_qstar2`, `kPrimeSet_majorizedBy_halfQuasiBall`.
  * `\label{obs:half-quasi-ball}` (lines 645–648): `obs_half_quasi_ball`.

## Formalization Notes

None for the theorem statements. (In `permuted-RW-20.tex` lines 636–639, the proof of
Proposition `prop:q*2` writes $|B'_{n-2}| + a$ instead of $|B'_{n-1}| + a$ and shifts at
$n = 0$; the exact values hold unconditionally with $Q = (|B| - 1) / (d - 1)$ and
$c = (|B| - 1) \bmod (d - 1)$.)
-/

public section

open scoped BigOperators
open Finset SimpleGraph

namespace Papers.arxiv_2302_00760

section HalfQuasiBallHelpers

private lemma fin2_add_one_val (p : Fin 2) : (p + 1).1 = 1 - p.1 := by
  fin_cases p <;> rfl

private lemma dist_mod_two_of_adj {V : Type*} (T : SimpleGraph V) (hTree : T.IsTree)
    (v₀ u v : V) (hadj : T.Adj u v) : T.dist v₀ v % 2 = 1 - T.dist v₀ u % 2 := by
  rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hadj with hc | hp
  · rw [(hTree.isChild_iff_adj_and_dist_eq.mp hc).2]; omega
  · rw [(hTree.isChild_iff_adj_and_dist_eq.mp hp).2]; omega

private lemma cpo_dist_mono' {V : Type*} {T : SimpleGraph V} {hTree : T.IsTree} {v₀ : V}
    {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {i j : ℕ} (hij : i ≤ j) :
    T.dist v₀ (vseq i) ≤ T.dist v₀ (vseq j) :=
  (isChildrenPreservingOrder_def T hTree v₀ vseq).mp hv |>.1 hij

private lemma cpo_child_lt' {V : Type*} {T : SimpleGraph V} {hTree : T.IsTree} {v₀ : V}
    {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {u w cu cw : V}
    (hduw : T.dist v₀ u = T.dist v₀ w) (huw : vseq.symm u < vseq.symm w)
    (hcu : hTree.IsChild v₀ u cu) (hcw : hTree.IsChild v₀ w cw) :
    vseq.symm cu < vseq.symm cw :=
  ((isChildrenPreservingOrder_def T hTree v₀ vseq).mp hv).2 hduw huw hcu hcw

private lemma cpo_symm_lt_of_dist_lt' {V : Type*} {T : SimpleGraph V} {hTree : T.IsTree}
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {u v : V}
    (hlt : T.dist v₀ u < T.dist v₀ v) : vseq.symm u < vseq.symm v := by
  by_contra hle
  push Not at hle
  have h := cpo_dist_mono' hv hle
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  omega

private lemma cpo_children_subset_quasiBall' {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hTree : T.IsTree} {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {s : ℕ} {u v cv : V}
    (huv : vseq.symm u < vseq.symm v) (hcv : hTree.IsChild v₀ v cv)
    (hcvB : cv ∈ quasiBall vseq s) : hTree.childrenFinset v₀ u ⊆ quasiBall vseq s := by
  intro cu hcu
  rw [hTree.mem_childrenFinset_iff] at hcu
  rw [mem_quasiBall_iff] at hcvB ⊢
  have hdist_uv : T.dist v₀ u ≤ T.dist v₀ v := by
    have h := cpo_dist_mono' hv huv.le
    simpa using h
  rcases lt_or_eq_of_le hdist_uv with hlt | heq
  · have h1 := (hTree.isChild_iff_adj_and_dist_eq.mp hcu).2
    have h2 := (hTree.isChild_iff_adj_and_dist_eq.mp hcv).2
    exact (cpo_symm_lt_of_dist_lt' hv (by omega)).trans hcvB
  · exact (cpo_child_lt' hv heq huv hcu hcv).trans hcvB

private lemma card_childrenFinset_of_ne_regular' {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {d : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d)
    {v₀ u : V} (hu : u ≠ v₀) : (hTree.childrenFinset v₀ u).card = d - 1 := by
  classical
  have hdeg := (T.card_neighborFinset_eq_degree u).trans (hReg u)
  have hpar_not : hTree.treeParent v₀ u ∉ hTree.childrenFinset v₀ u := fun hc ↦ by
    have h1 := (hTree.isChild_treeParent hu).vertexLength_eq
    have h2 := (hTree.mem_childrenFinset_iff.mp hc).vertexLength_eq
    omega
  have hunion : T.neighborFinset u =
      insert (hTree.treeParent v₀ u) (hTree.childrenFinset v₀ u) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
    exact ⟨fun hadj ↦ ((hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hadj).elim Or.inr
      fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
      fun h ↦ h.elim (fun h' ↦ h' ▸ (hTree.adj_treeParent hu).symm) IsTree.IsChild.adj⟩
  rw [hunion, Finset.card_insert_of_notMem hpar_not] at hdeg
  omega

private lemma closedNhd_root_eq_quasiBall' {V : Type*} {T : SimpleGraph V} [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (_hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) :
    closedNhd T v₀ = quasiBall vseq (d + 1) := by
  have hb := ballFinset_eq_quasiBall T hTree hv 1
  have h1 : hTree.ballFinset v₀ 1 = closedNhd T v₀ := by
    ext w
    rw [hTree.mem_ballFinset_iff, vertexLength_def, mem_closedNhd_iff]
    exact ⟨fun hle ↦ (Nat.le_one_iff_eq_zero_or_eq_one.mp hle).elim
      (fun h0 ↦ Or.inl (hTree.connected.dist_eq_zero_iff.mp h0).symm)
      (fun h1 ↦ Or.inr (T.dist_eq_one_iff_adj.mp h1)),
      fun h ↦ h.elim (fun hw ↦ hw ▸ by rw [T.dist_self]; omega)
        (fun hadj ↦ (T.dist_eq_one_iff_adj.mpr hadj).le)⟩
  have hcard : (closedNhd T v₀).card = d + 1 := card_closedNhd_of_regular T hReg v₀
  rwa [h1, hcard] at hb

private lemma card_openNhd_inter_eq_of_ne {V : Type*} {T : SimpleGraph V} [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {v₀ u : V} (hu : u ≠ v₀) (B : Finset V) :
    (openNhd T u ∩ B).card =
      (if hTree.treeParent v₀ u ∈ B then 1 else 0) + (hTree.childrenFinset v₀ u ∩ B).card := by
  let p := hTree.treeParent v₀ u
  have hp_child : hTree.IsChild v₀ p u := hTree.isChild_treeParent hu
  have hch_eq : openNhd T u = insert p (hTree.childrenFinset v₀ u) := by
    ext w
    simp only [mem_openNhd_iff, Finset.mem_insert, hTree.mem_childrenFinset_iff]
    exact ⟨fun hadj ↦ ((hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hadj).elim Or.inr
      fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
      fun h ↦ h.elim (fun h' ↦ h' ▸ hp_child.adj.symm) IsTree.IsChild.adj⟩
  have hp_not_mem_ch : p ∉ hTree.childrenFinset v₀ u := fun hmem ↦ by
    have h1 := hp_child.vertexLength_eq
    have h2 := (hTree.mem_childrenFinset_iff.mp hmem).vertexLength_eq
    omega
  by_cases hpB : p ∈ B
  · have hinter : insert p (hTree.childrenFinset v₀ u) ∩ B =
        insert p (hTree.childrenFinset v₀ u ∩ B) := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hw, hwB⟩ ↦ hw.elim Or.inl (fun h ↦ Or.inr ⟨h, hwB⟩),
        fun h ↦ h.elim (fun hw ↦ ⟨Or.inl hw, hw ▸ hpB⟩) (fun h ↦ ⟨Or.inr h.1, h.2⟩)⟩
    rw [hch_eq, hinter,
      Finset.card_insert_of_notMem fun h ↦ hp_not_mem_ch (Finset.mem_inter.mp h).1]
    simp only [show hTree.treeParent v₀ u ∈ B from hpB, ↓reduceIte]; omega
  · have hinter : insert p (hTree.childrenFinset v₀ u) ∩ B =
        hTree.childrenFinset v₀ u ∩ B := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hw, hwB⟩ ↦ ⟨hw.resolve_left (fun h ↦ hpB (h ▸ hwB)), hwB⟩,
        fun ⟨hw, hwB⟩ ↦ ⟨Or.inr hw, hwB⟩⟩
    rw [hch_eq, hinter]
    simp only [show hTree.treeParent v₀ u ∉ B from hpB, ↓reduceIte, zero_add]

/-- A finite subset `B` lying in parity class `V_p` that is downward closed within `V_p` under
`vseq` is a half-quasi-ball of parity `p`. -/
theorem isHalfQuasiBall_of_downwardClosed {V : Type*} (T : SimpleGraph V) (v₀ : V)
    (vseq : ℕ ≃ V) (p : Fin 2) (B : Finset V) (hpar : ∀ v ∈ B, T.dist v₀ v % 2 = p.1)
    (hdown : ∀ {u v : V}, v ∈ B → T.dist v₀ u % 2 = p.1 → vseq.symm u < vseq.symm v → u ∈ B) :
    IsHalfQuasiBall T v₀ vseq p B := by
  classical
  rw [isHalfQuasiBall_iff]
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨0, by simp⟩
  · obtain ⟨vmax, hvmax_B, hvmax_max⟩ := B.exists_max_image vseq.symm hBne
    refine ⟨vseq.symm vmax + 1, ?_⟩
    ext u
    simp only [Finset.mem_filter, mem_quasiBall_iff]
    refine ⟨fun huB ↦ ⟨Nat.lt_succ_of_le (hvmax_max u huB), hpar u huB⟩, fun ⟨hlt, hup⟩ ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
    · exact hdown hvmax_B hup hlt'
    · exact (vseq.symm.injective heq) ▸ hvmax_B

end HalfQuasiBallHelpers

section OpenNhdIsoperimetry

private lemma openNhdSet_card_of_parity {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    (v₀ : V) (p : Fin 2) {A : Finset V} (hA : ∀ v ∈ A, T.dist v₀ v % 2 = p.1) :
    (openNhdSet T A).card = (d - 1) * A.card + compCount2 T A := by
  have hno_adj : ∀ u ∈ A, ∀ v ∈ A, ¬ T.Adj u v := fun u hu v hv hadj ↦ by
    have h1 := hA u hu
    have h2 := hA v hv
    have h3 := dist_mod_two_of_adj T hTree v₀ u v hadj
    omega
  have hdisj : Disjoint A (openNhdSet T A) := Finset.disjoint_right.mpr fun v hv hvA ↦ by
    obtain ⟨u, huA, hadj⟩ := (mem_openNhdSet_iff T).mp hv
    exact hno_adj u huA v hvA hadj
  have hunion : closedNhdSet T A = A ∪ openNhdSet T A := by
    ext w
    simp only [mem_closedNhdSet_iff, mem_closedNhd_iff, Finset.mem_union, mem_openNhdSet_iff]
    exact ⟨fun ⟨u, huA, hw⟩ ↦ hw.elim (fun h ↦ Or.inl (h ▸ huA)) (fun ha ↦ Or.inr ⟨u, huA, ha⟩),
      fun h ↦ h.elim (fun hwA ↦ ⟨w, hwA, Or.inl rfl⟩) fun ⟨u, huA, ha⟩ ↦ ⟨u, huA, Or.inr ha⟩⟩
  have hc1 : compCount1 T A = A.card := by
    rw [compCount1_def]
    let GA := T.induce (A : Set V)
    have hwalk : ∀ {x y : ↥(A : Set V)}, GA.Walk x y → x = y := fun {x y} w ↦ by
      cases w with
      | nil => rfl
      | @cons _ z _ hadj _ => exact absurd hadj (hno_adj x.1 x.2 z.1 z.2)
    let e : ↥(A : Set V) ≃ GA.ConnectedComponent :=
      { toFun := GA.connectedComponentMk
        invFun := ConnectedComponent.lift id fun x y p _ ↦ hwalk p
        left_inv := fun _ ↦ rfl
        right_inv := ConnectedComponent.ind fun _ ↦ rfl }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    exact Fintype.card_coe A
  have hex := prop_iso_exact T hTree hd hReg A
  rw [hunion, Finset.card_union_of_disjoint hdisj, hc1] at hex
  omega

/-- **Open-neighborhood isoperimetric inequality** (`prop:isoSimple`, L601–613):
for every nonempty finite vertex subset `J`, `|N'(J)| ≥ 1 + (d - 1)|J|`. -/
theorem prop_isoSimple {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d) {J : Finset V}
    (hJ : J.Nonempty) :
    1 + (d - 1) * J.card ≤ (openNhdSet T J).card := by
  obtain ⟨v₀, hv₀J⟩ := hJ
  let J₀ : Finset V := J.filter fun v ↦ T.dist v₀ v % 2 = 0
  let J₁ : Finset V := J.filter fun v ↦ T.dist v₀ v % 2 = 1
  have hJ_disj : Disjoint J₀ J₁ := Finset.disjoint_left.mpr fun v hv0 hv1 ↦ by
    simp only [J₀, J₁, Finset.mem_filter] at hv0 hv1; omega
  have hJ_union : J = J₀ ∪ J₁ := by
    ext v; simp only [J₀, J₁, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hv ↦ by
      by_cases h0 : T.dist v₀ v % 2 = 0
      · exact Or.inl ⟨hv, h0⟩
      · exact Or.inr ⟨hv, by omega⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hJ_card : J.card = J₀.card + J₁.card := by
    rw [hJ_union, Finset.card_union_of_disjoint hJ_disj]
  have hN_union : openNhdSet T J = openNhdSet T J₀ ∪ openNhdSet T J₁ := by
    ext w
    simp only [mem_openNhdSet_iff, Finset.mem_union]
    exact ⟨fun ⟨u, huJ, hadj⟩ ↦ by
      rw [hJ_union, Finset.mem_union] at huJ
      exact huJ.elim (fun h0 ↦ Or.inl ⟨u, h0, hadj⟩) (fun h1 ↦ Or.inr ⟨u, h1, hadj⟩),
      fun h ↦ h.elim (fun ⟨u, h0, ha⟩ ↦ ⟨u, hJ_union ▸ Finset.mem_union_left _ h0, ha⟩)
        (fun ⟨u, h1, ha⟩ ↦ ⟨u, hJ_union ▸ Finset.mem_union_right _ h1, ha⟩)⟩
  have hN_disj : Disjoint (openNhdSet T J₀) (openNhdSet T J₁) :=
    Finset.disjoint_left.mpr fun w hw0 hw1 ↦ by
      obtain ⟨u₀, hu₀, ha0⟩ := (mem_openNhdSet_iff T).mp hw0
      obtain ⟨u₁, hu₁, ha1⟩ := (mem_openNhdSet_iff T).mp hw1
      have h0 : T.dist v₀ u₀ % 2 = 0 := (Finset.mem_filter.mp hu₀).2
      have h1 : T.dist v₀ u₁ % 2 = 1 := (Finset.mem_filter.mp hu₁).2
      have hd0 := dist_mod_two_of_adj T hTree v₀ u₀ w ha0
      have hd1 := dist_mod_two_of_adj T hTree v₀ u₁ w ha1
      omega
  have hN_card : (openNhdSet T J).card = (openNhdSet T J₀).card + (openNhdSet T J₁).card := by
    rw [hN_union, Finset.card_union_of_disjoint hN_disj]
  have hbd_par : ∀ (p : Fin 2) (A : Finset V), A.Nonempty → (∀ v ∈ A, T.dist v₀ v % 2 = p.1) →
      1 + (d - 1) * A.card ≤ (openNhdSet T A).card := fun p A hAne hA ↦ by
    have heq := openNhdSet_card_of_parity T hTree hd hReg v₀ p hA
    obtain ⟨a, ha⟩ := hAne
    have hc2 : 1 ≤ compCount2 T A := by
      rw [compCount2_def]
      have hne : Nonempty ((distLeTwoGraph T).induce (A : Set V)).ConnectedComponent :=
        ⟨((distLeTwoGraph T).induce (A : Set V)).connectedComponentMk ⟨a, ha⟩⟩
      have hfin : Finite ((distLeTwoGraph T).induce (A : Set V)).ConnectedComponent := inferInstance
      exact Nat.card_pos
    omega
  rw [hN_card, hJ_card, Nat.mul_add]
  rcases J₀.eq_empty_or_nonempty with h0em | h0ne
  · rcases J₁.eq_empty_or_nonempty with h1em | h1ne
    · exfalso; rw [h0em, h1em, Finset.empty_union] at hJ_union
      rw [hJ_union] at hv₀J; exact Finset.notMem_empty v₀ hv₀J
    · have h1 := hbd_par 1 J₁ h1ne fun v hv ↦ (Finset.mem_filter.mp hv).2
      rw [h0em, Finset.card_empty, Nat.mul_zero, zero_add]; omega
  · rcases J₁.eq_empty_or_nonempty with h1em | h1ne
    · have h0 := hbd_par 0 J₀ h0ne fun v hv ↦ (Finset.mem_filter.mp hv).2
      rw [h1em, Finset.card_empty, Nat.mul_zero, add_zero]; omega
    · have h0 := hbd_par 0 J₀ h0ne fun v hv ↦ (Finset.mem_filter.mp hv).2
      have h1 := hbd_par 1 J₁ h1ne fun v hv ↦ (Finset.mem_filter.mp hv).2
      omega

end OpenNhdIsoperimetry

section HalfQuasiBallKPrimeSets

private lemma antitone_card_openNhd_inter_halfQuasiBall {V : Type*} (T : SimpleGraph V)
    [DecidableEq V] [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) (p : Fin 2) (m : ℕ) {u v : V}
    (hu : T.dist v₀ u % 2 = (p + 1).1) (hvq : T.dist v₀ v % 2 = (p + 1).1)
    (huv : vseq.symm u < vseq.symm v) :
    (openNhd T v ∩ (quasiBall vseq m).filter (fun w ↦ T.dist v₀ w % 2 = p.1)).card ≤
      (openNhd T u ∩ (quasiBall vseq m).filter (fun w ↦ T.dist v₀ w % 2 = p.1)).card := by
  let B : Finset V := (quasiBall vseq m).filter fun w ↦ T.dist v₀ w % 2 = p.1
  have hv₀_eq : vseq 0 = v₀ := isChildrenPreservingOrder_zero T hv
  have hv_ne : v ≠ v₀ := fun h ↦ by
    rw [h, ← hv₀_eq, Equiv.symm_apply_apply] at huv; omega
  by_cases hu0 : u = v₀
  · subst u
    rw [T.dist_self, Nat.zero_mod, fin2_add_one_val] at hu
    have hp1 : p.1 = 1 := by omega
    by_cases hdm : d + 1 ≤ m
    · have hsub : openNhd T v₀ ⊆ B := fun w hw ↦ by
        rw [Finset.mem_filter, mem_quasiBall_iff]
        have hdw : T.dist v₀ w = 1 := T.dist_eq_one_iff_adj.mpr ((mem_openNhd_iff T).mp hw)
        have hcl : w ∈ quasiBall vseq (d + 1) := by
          rw [← closedNhd_root_eq_quasiBall' hTree hd hReg hv]
          exact (mem_closedNhd_iff T).mpr (Or.inr ((mem_openNhd_iff T).mp hw))
        exact ⟨(mem_quasiBall_iff.mp hcl).trans_le hdm, by omega⟩
      rw [Finset.inter_eq_left.mpr hsub, card_openNhd_of_regular T hReg v₀]
      exact (Finset.card_le_card Finset.inter_subset_left).trans_eq
        (card_openNhd_of_regular T hReg v)
    · have hmd : m ≤ d := by omega
      have hsub : B ⊆ openNhd T v₀ := fun w hw ↦ by
        rw [Finset.mem_filter, mem_quasiBall_iff] at hw
        have hcl : w ∈ closedNhd T v₀ := by
          rw [closedNhd_root_eq_quasiBall' hTree hd hReg hv, mem_quasiBall_iff]; omega
        rcases (mem_closedNhd_iff T).mp hcl with rfl | hadj
        · rw [T.dist_self] at hw; omega
        · exact (mem_openNhd_iff T).mpr hadj
      rw [Finset.inter_eq_right.mpr hsub]
      exact Finset.card_le_card Finset.inter_subset_right
  · have hdist_le : T.dist v₀ u ≤ T.dist v₀ v := by
      have h := cpo_dist_mono' hv huv.le; simpa using h
    have hp_le : vseq.symm (hTree.treeParent v₀ u) ≤ vseq.symm (hTree.treeParent v₀ v) := by
      rcases lt_or_eq_of_le hdist_le with hlt | heq
      · have h1 := hTree.vertexLength_treeParent_add_one hu0
        have h2 := hTree.vertexLength_treeParent_add_one hv_ne
        rw [vertexLength_def, vertexLength_def] at h1 h2
        exact (cpo_symm_lt_of_dist_lt' hv (by omega)).le
      · by_contra hgt
        push Not at hgt
        have hp_eq : T.dist v₀ (hTree.treeParent v₀ v) = T.dist v₀ (hTree.treeParent v₀ u) := by
          have h1 := hTree.vertexLength_treeParent_add_one hu0
          have h2 := hTree.vertexLength_treeParent_add_one hv_ne
          rw [vertexLength_def, vertexLength_def] at h1 h2
          omega
        have hlt' := cpo_child_lt' hv hp_eq hgt (hTree.isChild_treeParent hv_ne)
          (hTree.isChild_treeParent hu0)
        omega
    have hpar_le : (if hTree.treeParent v₀ v ∈ B then 1 else 0) ≤
        (if hTree.treeParent v₀ u ∈ B then 1 else 0) := by
      by_cases hpv : hTree.treeParent v₀ v ∈ B
      · have hp_par : T.dist v₀ (hTree.treeParent v₀ u) % 2 = p.1 := by
          have h1 := hTree.vertexLength_treeParent_add_one hu0
          rw [vertexLength_def, vertexLength_def] at h1
          have := fin2_add_one_val p
          have : 0 < T.dist v₀ u := hTree.connected.pos_dist_of_ne (Ne.symm hu0)
          omega
        have hpu : hTree.treeParent v₀ u ∈ B := by
          rw [Finset.mem_filter, mem_quasiBall_iff] at hpv ⊢
          exact ⟨hp_le.trans_lt hpv.1, hp_par⟩
        simp only [hpv, hpu, ↓reduceIte, le_rfl]
      · simp only [hpv, ↓reduceIte, Nat.zero_le]
    have hch_le : (hTree.childrenFinset v₀ v ∩ B).card ≤
        (hTree.childrenFinset v₀ u ∩ B).card := by
      rcases (hTree.childrenFinset v₀ v ∩ B).eq_empty_or_nonempty with hem | ⟨cv, hcv⟩
      · rw [hem, Finset.card_empty]; exact Nat.zero_le _
      · rw [Finset.mem_inter, hTree.mem_childrenFinset_iff, Finset.mem_filter] at hcv
        have hcu_all := cpo_children_subset_quasiBall' hv huv hcv.1 hcv.2.1
        have hcu_B : hTree.childrenFinset v₀ u ⊆ B := fun cu hcu ↦ by
          rw [Finset.mem_filter]
          refine ⟨hcu_all hcu, ?_⟩
          have hc_dist := (hTree.isChild_iff_adj_and_dist_eq.mp
            (hTree.mem_childrenFinset_iff.mp hcu)).2
          have := fin2_add_one_val p
          omega
        rw [Finset.inter_eq_left.mpr hcu_B, card_childrenFinset_of_ne_regular' hTree hReg hu0]
        exact (Finset.card_le_card Finset.inter_subset_left).trans_eq
          (card_childrenFinset_of_ne_regular' hTree hReg hv_ne)
    rw [card_openNhd_inter_eq_of_ne hTree hv_ne B, card_openNhd_inter_eq_of_ne hTree hu0 B]
    exact Nat.add_le_add hpar_le hch_le

/-- **Half-quasi-ball preservation** (`obs:half-quasi-ball`, L645–648):
if `B` is a half-quasi-ball of parity `p` and `1 ≤ i`, then `kPrimeSet T i B` is a
half-quasi-ball of the opposite parity `p + 1`. -/
theorem obs_half_quasi_ball {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d) {v₀ : V}
    {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {p : Fin 2}
    {B : Finset V} (hB : IsHalfQuasiBall T v₀ vseq p B) {i : ℕ} (hi : 1 ≤ i) :
    IsHalfQuasiBall T v₀ vseq (p + 1) (kPrimeSet T i B) := by
  obtain ⟨m, rfl⟩ := (isHalfQuasiBall_iff T).mp hB
  refine isHalfQuasiBall_of_downwardClosed T v₀ vseq (p + 1) _ (fun v hvK ↦ ?_)
    fun {u v} hvK hu_par huv ↦ ?_
  · have hv1 := kPrimeSet_antitone T hi _ hvK
    rw [kPrimeSet_one, mem_openNhdSet_iff] at hv1
    obtain ⟨w, hwB, hadj⟩ := hv1
    have hwp := (Finset.mem_filter.mp hwB).2
    have hmod := dist_mod_two_of_adj T hTree v₀ w v hadj
    have := fin2_add_one_val p
    omega
  · have hv_par : T.dist v₀ v % 2 = (p + 1).1 := by
      have hv1 := kPrimeSet_antitone T hi _ hvK
      rw [kPrimeSet_one, mem_openNhdSet_iff] at hv1
      obtain ⟨w, hwB, hadj⟩ := hv1
      have hwp := (Finset.mem_filter.mp hwB).2
      have hmod := dist_mod_two_of_adj T hTree v₀ w v hadj
      have := fin2_add_one_val p
      omega
    rw [mem_kPrimeSet_iff T hi] at hvK ⊢
    exact hvK.trans (antitone_card_openNhd_inter_halfQuasiBall T hTree hd hReg hv p m
      hu_par hv_par huv)

/-- Double-counting identity for `kPrimeSet`: for every finite `J`,
`∑ i ∈ Icc 1 d, |K'_i(J)| = d * |J|`. -/
theorem sum_card_kPrimeSet_eq {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    {d : ℕ} (hReg : T.IsRegularOfDegree d) (J : Finset V) :
    ∑ i ∈ Finset.Icc 1 d, (kPrimeSet T i J).card = d * J.card := by
  classical
  have hcard_eq : ∀ i ∈ Finset.Icc 1 d,
      (kPrimeSet T i J).card =
        ∑ v ∈ openNhdSet T J, if i ≤ (openNhd T v ∩ J).card then 1 else 0 := by
    intro i _; rw [kPrimeSet_def, Finset.card_filter]
  rw [Finset.sum_congr rfl hcard_eq, Finset.sum_comm]
  have hinner : ∀ v ∈ openNhdSet T J,
      (∑ i ∈ Finset.Icc 1 d, if i ≤ (openNhd T v ∩ J).card then 1 else 0) =
        (openNhd T v ∩ J).card := by
    intro v _
    have hle : (openNhd T v ∩ J).card ≤ d :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_openNhd_of_regular T hReg v)
    rw [← Finset.card_filter]
    have hfilt : (Finset.Icc 1 d).filter (fun i ↦ i ≤ (openNhd T v ∩ J).card) =
        Finset.Icc 1 (openNhd T v ∩ J).card := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc]; omega
  rw [Finset.sum_congr rfl hinner]
  have hinter_eq : ∀ v ∈ openNhdSet T J,
      (openNhd T v ∩ J).card = ∑ u ∈ J, if v ∈ openNhd T u then 1 else 0 := by
    intro v _; rw [← Finset.card_filter]
    congr 1; ext u; simp only [Finset.mem_inter, Finset.mem_filter, mem_openNhd_iff, adj_comm]
    tauto
  rw [Finset.sum_congr rfl hinter_eq, Finset.sum_comm]
  have houter : ∀ u ∈ J, (∑ v ∈ openNhdSet T J, if v ∈ openNhd T u then 1 else 0) = d := by
    intro u hu; rw [← Finset.card_filter]
    have hfilt : (openNhdSet T J).filter (fun v ↦ v ∈ openNhd T u) = openNhd T u := by
      ext v; simp only [Finset.mem_filter, mem_openNhdSet_iff, mem_openNhd_iff,
        and_iff_right_iff_imp]
      exact fun ha ↦ ⟨u, hu, ha⟩
    rw [hfilt, card_openNhd_of_regular T hReg u]
  rw [Finset.sum_congr rfl houter, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma isConnected_distLeTwo_induce_halfQuasiBall {V : Type*} (T : SimpleGraph V)
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {p : Fin 2} {B : Finset V}
    (hB : IsHalfQuasiBall T v₀ vseq p B) (hBne : B.Nonempty) :
    ((distLeTwoGraph T).induce (B : Set V)).Connected := by
  obtain ⟨m, rfl⟩ := (isHalfQuasiBall_iff T).mp hB
  classical
  let B' : Finset V := (quasiBall vseq m).filter fun v ↦ T.dist v₀ v % 2 = p.1
  change ((distLeTwoGraph T).induce (B' : Set V)).Connected
  have hv₀_eq : vseq 0 = v₀ := isChildrenPreservingOrder_zero T hv
  have hm_pos : 1 ≤ m := by
    obtain ⟨w, hw⟩ := hBne
    have hlt := mem_quasiBall_iff.mp (Finset.mem_filter.mp hw).1
    omega
  have hr_exists : ∃ r : V, r ∈ B' ∧
      ∀ v : V, v ∈ B' → (T.dist v₀ v = p.1) → v ≠ r → T.dist r v ≤ 2 := by
    fin_cases p
    · refine ⟨v₀, ?_, fun v _ hdv hne ↦ ?_⟩
      · rw [Finset.mem_filter, mem_quasiBall_iff, ← hv₀_eq, Equiv.symm_apply_apply, T.dist_self]
        exact ⟨hm_pos, rfl⟩
      · exact absurd (hTree.connected.dist_eq_zero_iff.mp hdv).symm hne
    · have hm2 : 2 ≤ m := by
        obtain ⟨w, hw⟩ := hBne
        rw [Finset.mem_filter, mem_quasiBall_iff] at hw
        have hne : w ≠ v₀ := fun h ↦ by rw [h, T.dist_self] at hw; dsimp at hw; omega
        have hws : 1 ≤ vseq.symm w := Nat.pos_of_ne_zero fun h ↦
          hne (by rw [← Equiv.apply_symm_apply vseq w, h, hv₀_eq])
        omega
      have hv1_dist : T.dist v₀ (vseq 1) = 1 := by
        have hcl : vseq 1 ∈ closedNhd T v₀ := by
          rw [closedNhd_root_eq_quasiBall' hTree hd hReg hv, mem_quasiBall_iff,
            Equiv.symm_apply_apply]
          omega
        rcases (mem_closedNhd_iff T).mp hcl with h0 | hadj
        · have : (1 : ℕ) = 0 := vseq.injective (h0.trans hv₀_eq.symm); omega
        · exact T.dist_eq_one_iff_adj.mpr hadj
      refine ⟨vseq 1, ?_, fun v _ hdv _ ↦ ?_⟩
      · rw [Finset.mem_filter, mem_quasiBall_iff, Equiv.symm_apply_apply]
        exact ⟨hm2, by rw [hv1_dist]⟩
      · exact (hTree.connected.dist_triangle (u := vseq 1) (v := v₀) (w := v)).trans
          (by rw [T.dist_comm, hv1_dist, hdv]; dsimp; omega)
  obtain ⟨r, hrB, hr_dist⟩ := hr_exists
  have hreach : ∀ k : ℕ, ∀ v : V, T.dist v₀ v = k → ∀ hvB : v ∈ B',
      ((distLeTwoGraph T).induce (B' : Set V)).Reachable
        ⟨r, Finset.mem_coe.mpr hrB⟩ ⟨v, Finset.mem_coe.mpr hvB⟩ := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hdv hvB
      by_cases hle1 : T.dist v₀ v ≤ 1
      · have hpar_v := (Finset.mem_filter.mp hvB).2
        by_cases hvr : v = r
        · subst hvr; exact Reachable.refl _
        · have hk_eq : T.dist v₀ v = p.1 := by fin_cases p <;> dsimp at hpar_v ⊢ <;> omega
          have hd2 := hr_dist v hvB hk_eq hvr
          exact Adj.reachable ((distLeTwoGraph_adj T).mpr ⟨Ne.symm hvr, hd2⟩)
      · have hv_ne : v ≠ v₀ := fun h ↦ by rw [h, T.dist_self] at hle1; omega
        let pv := hTree.treeParent v₀ v
        have hpv_dist : T.dist v₀ pv = k - 1 := by
          have h1 := hTree.vertexLength_treeParent_add_one hv_ne
          dsimp only [pv]; rw [vertexLength_def, vertexLength_def] at h1; omega
        have hpv_ne : pv ≠ v₀ := fun h ↦ by rw [h, T.dist_self] at hpv_dist; omega
        let gpv := hTree.treeParent v₀ pv
        have hgpv_dist : T.dist v₀ gpv = k - 2 := by
          have h1 := hTree.vertexLength_treeParent_add_one hpv_ne
          dsimp only [gpv]; rw [vertexLength_def, vertexLength_def] at h1; omega
        have hgpv_B : gpv ∈ B' := by
          rw [Finset.mem_filter, mem_quasiBall_iff]
          have hlt := cpo_symm_lt_of_dist_lt' hv (u := gpv) (v := v) (by omega)
          have hv_m := mem_quasiBall_iff.mp (Finset.mem_filter.mp hvB).1
          have hv_p := (Finset.mem_filter.mp hvB).2
          exact ⟨hlt.trans hv_m, by omega⟩
        have hadj1 : T.Adj gpv pv := (hTree.isChild_treeParent hpv_ne).adj
        have hadj2 : T.Adj pv v := (hTree.isChild_treeParent hv_ne).adj
        have hgpv_v_dist : T.dist gpv v ≤ 2 :=
          (hTree.connected.dist_triangle (u := gpv) (v := pv) (w := v)).trans
            (by rw [T.dist_eq_one_iff_adj.mpr hadj1, T.dist_eq_one_iff_adj.mpr hadj2])
        have hgpv_ne_v : gpv ≠ v := fun h ↦ by rw [h] at hgpv_dist; omega
        have hadj_ind : ((distLeTwoGraph T).induce (B' : Set V)).Adj
            ⟨gpv, Finset.mem_coe.mpr hgpv_B⟩ ⟨v, Finset.mem_coe.mpr hvB⟩ :=
          (distLeTwoGraph_adj T).mpr ⟨hgpv_ne_v, hgpv_v_dist⟩
        exact (ih (k - 2) (by omega) gpv hgpv_dist hgpv_B).trans (Adj.reachable hadj_ind)
  exact {
    preconnected := fun a b ↦ (hreach (T.dist v₀ a.1) a.1 rfl a.2).symm.trans
      (hreach (T.dist v₀ b.1) b.1 rfl b.2)
    nonempty := ⟨⟨r, Finset.mem_coe.mpr hrB⟩⟩ }

/-- Exact size of `K'_1(B) = N'(B)` for any nonempty half-quasi-ball `B`:
`|K'_1(B)| = (d - 1)|B| + 1`. -/
theorem card_kPrimeSet_halfQuasiBall_one {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {p : Fin 2}
    {B : Finset V} (hB : IsHalfQuasiBall T v₀ vseq p B) (hBne : B.Nonempty) :
    (kPrimeSet T 1 B).card = (d - 1) * B.card + 1 := by
  obtain ⟨m, hm⟩ := (isHalfQuasiBall_iff T).mp hB
  have hpar : ∀ v ∈ B, T.dist v₀ v % 2 = p.1 := fun v hvB ↦ by
    rw [hm, Finset.mem_filter] at hvB; exact hvB.2
  have hconn := isConnected_distLeTwo_induce_halfQuasiBall T hTree hd hReg hv hB hBne
  have hc2 : compCount2 T B = 1 := by
    rw [compCount2_def, card_connectedComponent_eq_one_iff]; exact hconn
  rw [kPrimeSet_one, openNhdSet_card_of_parity T hTree hd hReg v₀ p hpar, hc2]

private lemma card_kPrimeSet_two_le_last_add_one {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {p : Fin 2}
    {B : Finset V} (hB : IsHalfQuasiBall T v₀ vseq p B) :
    (kPrimeSet T 2 B).card ≤ (kPrimeSet T d B).card + 1 := by
  obtain ⟨m, rfl⟩ := (isHalfQuasiBall_iff T).mp hB
  let B' : Finset V := (quasiBall vseq m).filter fun v ↦ T.dist v₀ v % 2 = p.1
  change (kPrimeSet T 2 B').card ≤ (kPrimeSet T d B').card + 1
  rcases (kPrimeSet T 2 B').eq_empty_or_nonempty with hem | hne
  · rw [hem, Finset.card_empty]; exact Nat.zero_le _
  · obtain ⟨vmax, hvmax_mem, hvmax_max⟩ := (kPrimeSet T 2 B').exists_max_image vseq.symm hne
    have hv₀_eq : vseq 0 = v₀ := isChildrenPreservingOrder_zero T hv
    have hpar_K2 : ∀ w ∈ kPrimeSet T 2 B', T.dist v₀ w % 2 = (p + 1).1 := fun w hw ↦ by
      have hw1 := kPrimeSet_antitone T (by omega : 1 ≤ 2) B' hw
      rw [kPrimeSet_one, mem_openNhdSet_iff] at hw1
      obtain ⟨x, hxB, hadj⟩ := hw1
      have hxp := (Finset.mem_filter.mp hxB).2
      have hmod := dist_mod_two_of_adj T hTree v₀ x w hadj
      have := fin2_add_one_val p
      omega
    have hsub : (kPrimeSet T 2 B').erase vmax ⊆ kPrimeSet T d B' := fun u hu ↦ by
      obtain ⟨hu_ne, hu2⟩ := Finset.mem_erase.mp hu
      have huv : vseq.symm u < vseq.symm vmax :=
        lt_of_le_of_ne (hvmax_max u hu2) fun heq ↦ hu_ne (vseq.symm.injective heq)
      have hvmax_ne : vmax ≠ v₀ := fun h ↦ by
        rw [h, ← hv₀_eq, Equiv.symm_apply_apply] at huv; omega
      have hvmax2 : 2 ≤ (openNhd T vmax ∩ B').card := (mem_kPrimeSet_iff T (by omega)).mp hvmax_mem
      rw [card_openNhd_inter_eq_of_ne hTree hvmax_ne] at hvmax2
      have hch_pos : 0 < (hTree.childrenFinset v₀ vmax ∩ B').card := by
        split_ifs at hvmax2 <;> omega
      obtain ⟨cv, hcv⟩ := Finset.card_pos.mp hch_pos
      rw [Finset.mem_inter, hTree.mem_childrenFinset_iff, Finset.mem_filter] at hcv
      have hu_par := hpar_K2 u hu2
      have hcv_dist := (hTree.isChild_iff_adj_and_dist_eq.mp hcv.1).2
      rw [mem_kPrimeSet_iff T (by omega : 1 ≤ d)]
      by_cases hu0 : u = v₀
      · subst u
        rw [T.dist_self, Nat.zero_mod, fin2_add_one_val] at hu_par
        have hp1 : p.1 = 1 := by omega
        have hvmax_par := hpar_K2 vmax hvmax_mem
        rw [fin2_add_one_val] at hvmax_par
        have hvmax_dist_pos : 2 ≤ T.dist v₀ vmax := by
          have := hTree.connected.pos_dist_of_ne hvmax_ne.symm; omega
        have hm_ge : d + 1 ≤ m := by
          have hcv_m : vseq.symm cv < m := mem_quasiBall_iff.mp hcv.2.1
          have h1 : quasiBall vseq (d + 1) = closedNhd T v₀ :=
            (closedNhd_root_eq_quasiBall' hTree hd hReg hv).symm
          by_contra hlt; push Not at hlt
          have hcv_in : cv ∈ closedNhd T v₀ := by
            rw [← h1, mem_quasiBall_iff]; omega
          rcases (mem_closedNhd_iff T).mp hcv_in with rfl | hadj
          · rw [T.dist_self] at hcv_dist; omega
          · rw [T.dist_eq_one_iff_adj.mpr hadj] at hcv_dist; omega
        have hopen_sub : openNhd T v₀ ⊆ B' := fun w hw ↦ by
          rw [Finset.mem_filter, mem_quasiBall_iff]
          have hcl : w ∈ quasiBall vseq (d + 1) := by
            rw [← closedNhd_root_eq_quasiBall' hTree hd hReg hv]
            exact (mem_closedNhd_iff T).mpr (Or.inr ((mem_openNhd_iff T).mp hw))
          exact ⟨(mem_quasiBall_iff.mp hcl).trans_le hm_ge,
            by rw [T.dist_eq_one_iff_adj.mpr ((mem_openNhd_iff T).mp hw)]; omega⟩
        rw [Finset.inter_eq_left.mpr hopen_sub, card_openNhd_of_regular T hReg v₀]
      · have hcu_all := cpo_children_subset_quasiBall' hv huv hcv.1 hcv.2.1
        have hcu_B : hTree.childrenFinset v₀ u ⊆ B' := fun cu hcu ↦ by
          rw [Finset.mem_filter]
          refine ⟨hcu_all hcu, ?_⟩
          have hc_dist := (hTree.isChild_iff_adj_and_dist_eq.mp
            (hTree.mem_childrenFinset_iff.mp hcu)).2
          have := fin2_add_one_val p
          omega
        have hch_ne : (hTree.childrenFinset v₀ u).Nonempty := by
          rw [← Finset.card_pos, card_childrenFinset_of_ne_regular' hTree hReg hu0]; omega
        obtain ⟨cu₀, hcu₀⟩ := hch_ne
        have hcu₀B := hcu_B hcu₀
        rw [Finset.mem_filter, mem_quasiBall_iff] at hcu₀B
        have hcu₀_dist := (hTree.isChild_iff_adj_and_dist_eq.mp
          (hTree.mem_childrenFinset_iff.mp hcu₀)).2
        have hpar_dist : T.dist v₀ (hTree.treeParent v₀ u) + 1 = T.dist v₀ u := by
          have h1 := hTree.vertexLength_treeParent_add_one hu0
          rw [vertexLength_def, vertexLength_def] at h1; exact h1
        have hpu_B : hTree.treeParent v₀ u ∈ B' := by
          rw [Finset.mem_filter, mem_quasiBall_iff]
          have hlt := cpo_symm_lt_of_dist_lt' hv (u := hTree.treeParent v₀ u) (v := cu₀) (by omega)
          have := fin2_add_one_val p
          have : 0 < T.dist v₀ u := hTree.connected.pos_dist_of_ne (Ne.symm hu0)
          exact ⟨hlt.trans hcu₀B.1, by omega⟩
        have hopen_sub : openNhd T u ⊆ B' := fun w hw ↦ by
          rw [mem_openNhd_iff] at hw
          rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp hw with hc | hp
          · exact hcu_B (hTree.mem_childrenFinset_iff.mpr hc)
          · rwa [← hTree.isAncestor_treeParent_of_isChild hp]
        rw [Finset.inter_eq_left.mpr hopen_sub, card_openNhd_of_regular T hReg u]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvmax_mem] at hcard
    omega

/-- Exact size of `K'_i(B)` (`2 ≤ i ≤ d`) for any nonempty half-quasi-ball `B`:
setting `Q = (|B| - 1) / (d - 1)` and `c = (|B| - 1) % (d - 1)`,
`|K'_i(B)| = Q + 1` for `2 ≤ i ≤ c + 1` and `|K'_i(B)| = Q` for `c + 2 ≤ i ≤ d`. -/
theorem card_kPrimeSet_halfQuasiBall_of_ge_two {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {p : Fin 2}
    {B : Finset V} (hB : IsHalfQuasiBall T v₀ vseq p B) (hBne : B.Nonempty)
    {i : ℕ} (hi2 : 2 ≤ i) (hid : i ≤ d) :
    (kPrimeSet T i B).card =
      if i ≤ (B.card - 1) % (d - 1) + 1 then (B.card - 1) / (d - 1) + 1
      else (B.card - 1) / (d - 1) := by
  let m : ℕ → ℕ := fun j ↦ (kPrimeSet T j B).card
  let Q := (B.card - 1) / (d - 1)
  let c := (B.card - 1) % (d - 1)
  have hsum_all := sum_card_kPrimeSet_eq T hReg B
  have hIcc_split : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp)] at hsum_all
  have hm1 := card_kPrimeSet_halfQuasiBall_one T hTree hd hReg hv hB hBne
  have hsum2 : ∑ j ∈ Finset.Icc 2 d, m j = B.card - 1 := by
    have hmul : d * B.card = (d - 1) * B.card + B.card := by
      calc d * B.card = ((d - 1) + 1) * B.card := by congr 1; omega
        _ = (d - 1) * B.card + B.card := by rw [Nat.add_mul, Nat.one_mul]
    have hBpos : 1 ≤ B.card := hBne.card_pos
    rw [hm1, hmul] at hsum_all
    dsimp only [m]; omega
  have hm_anti : ∀ {a b : ℕ}, a ≤ b → m b ≤ m a := fun hab ↦
    Finset.card_le_card (kPrimeSet_antitone T hab B)
  have hm2_le := card_kPrimeSet_two_le_last_add_one T hTree hd hReg hv hB
  let S : Finset ℕ := (Finset.Icc 2 d).filter fun j ↦ m j = m d + 1
  have hsum_S : ∑ j ∈ Finset.Icc 2 d, m j = (d - 1) * m d + S.card := by
    have hcongr : ∀ j ∈ Finset.Icc 2 d, m j = m d + (if j ∈ S then 1 else 0) := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      have hlo : m d ≤ m j := hm_anti hj.2
      have hhi : m j ≤ m d + 1 := (hm_anti hj.1).trans hm2_le
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : m j < m d + 2)) with h1 | h1
      · have hnS : j ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_Icc]; omega
        simp only [hnS, ↓reduceIte, add_zero]; omega
      · have hS : j ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_Icc]; exact ⟨hj, h1⟩
        simp only [hS, ↓reduceIte, h1]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Nat.card_Icc, show d + 1 - 2 = d - 1 by omega, ← Finset.card_filter]
    have hfilt : (Finset.Icc 2 d).filter (fun j ↦ j ∈ S) = S := by
      ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hj ↦ (Finset.mem_filter.mp hj).1
    rw [hfilt]
  have hS_lt : S.card < d - 1 := by
    have hss : S ⊂ Finset.Icc 2 d := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun h ↦ by
        have hd_mem : d ∈ Finset.Icc 2 d := Finset.mem_Icc.mpr ⟨hd, le_rfl⟩
        rw [← h, Finset.mem_filter] at hd_mem; omega⟩
    have hlt := Finset.card_lt_card hss; rw [Nat.card_Icc] at hlt; omega
  have hdiv_mod : (d - 1) * Q + c = B.card - 1 := Nat.div_add_mod (B.card - 1) (d - 1)
  have hc_lt : c < d - 1 := Nat.mod_lt (B.card - 1) (by omega)
  have heq_sum : (d - 1) * m d + S.card = (d - 1) * Q + c := by rw [← hsum_S, hsum2, hdiv_mod]
  have hm_last_eq : m d = Q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (d - 1) * m d + S.card < (d - 1) * (m d + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : (d - 1) * (m d + 1) ≤ (d - 1) * Q := Nat.mul_le_mul_left (d - 1) hlt
      omega
    · have h1 : (d - 1) * Q + c < (d - 1) * (Q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : (d - 1) * (Q + 1) ≤ (d - 1) * m d := Nat.mul_le_mul_left (d - 1) hgt
      omega
  have hS_card : S.card = c := by rw [hm_last_eq] at heq_sum; omega
  have hS_eq : S = Finset.Icc 2 (c + 1) := by
    have hsub : S ⊆ Finset.Icc 2 (c + 1) := fun j hj ↦ by
      rw [Finset.mem_Icc]; have hj_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      refine ⟨hj_Icc.1, ?_⟩
      by_contra hgt
      have hIcc_sub : Finset.Icc 2 j ⊆ S := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; simp only [S, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hk.1, hk.2.trans hj_Icc.2⟩,
          le_antisymm ((hm_anti hk.1).trans hm2_le) ((Finset.mem_filter.mp hj).2 ▸ hm_anti hk.2)⟩
      have hle := Finset.card_le_card hIcc_sub; rw [Nat.card_Icc, hS_card] at hle; omega
    refine Finset.eq_of_subset_of_card_le hsub ?_; rw [Nat.card_Icc, hS_card]; omega
  change m i = if i ≤ c + 1 then Q + 1 else Q
  have hi_mem : i ∈ Finset.Icc 2 d := Finset.mem_Icc.mpr ⟨hi2, hid⟩
  by_cases hic : i ≤ c + 1
  · have hiS : i ∈ S := by rw [hS_eq, Finset.mem_Icc]; exact ⟨hi2, hic⟩
    simp only [hic, ↓reduceIte, ← hm_last_eq]; exact (Finset.mem_filter.mp hiS).2
  · have hnS : i ∉ S := by rw [hS_eq, Finset.mem_Icc]; omega
    simp only [hic, ↓reduceIte, ← hm_last_eq]
    have hlo : m d ≤ m i := hm_anti hid
    have hhi : m i ≤ m d + 1 := (hm_anti hi2).trans hm2_le
    simp only [S, Finset.mem_filter, hi_mem, true_and] at hnS; omega

end HalfQuasiBallKPrimeSets

section SimpleWalkMajorization

/-- **Majorization of open-neighborhood multiplicity level-set sizes by a half-quasi-ball**
(`prop:q*2` core, L625–642): for any finite `J` and any half-quasi-ball `B` with `|B| = |J|`,
`(|K'_1(B)|, ..., |K'_d(B)|) ≺ (|K'_1(J)|, ..., |K'_d(J)|)`. -/
theorem kPrimeSet_majorizedBy_halfQuasiBall {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {p : Fin 2} {J B : Finset V}
    (hB : IsHalfQuasiBall T v₀ vseq p B) (hcard : B.card = J.card) :
    TauCeti.MajorizedBy
      (fun i : Fin d ↦ ((kPrimeSet T (i.1 + 1) B).card : ℝ))
      (fun i : Fin d ↦ ((kPrimeSet T (i.1 + 1) J).card : ℝ)) := by
  let m : Fin d → ℝ := fun i ↦ ((kPrimeSet T (i.1 + 1) B).card : ℝ)
  let k : Fin d → ℝ := fun i ↦ ((kPrimeSet T (i.1 + 1) J).card : ℝ)
  have hanti_m : Antitone m := fun i j hij ↦
    Nat.cast_le.mpr (Finset.card_le_card (kPrimeSet_antitone T (Nat.add_le_add_right hij 1) B))
  have hanti_k : Antitone k := fun i j hij ↦
    Nat.cast_le.mpr (Finset.card_le_card (kPrimeSet_antitone T (Nat.add_le_add_right hij 1) J))
  have hsum_nat : ∀ X : Finset V,
      ∑ i : Fin d, (kPrimeSet T (i.1 + 1) X).card = d * X.card := fun X ↦ by
    have hbij : ∑ i : Fin d, (kPrimeSet T (i.1 + 1) X).card =
        ∑ j ∈ Finset.Icc 1 d, (kPrimeSet T j X).card :=
      Finset.sum_bij (fun i _ ↦ i.1 + 1)
        (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
        (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩,
          Finset.mem_univ _, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, sum_card_kPrimeSet_eq T hReg X]
  have hsum_real : ∑ i : Fin d, m i = ∑ i : Fin d, k i := by
    simp only [m, k]; norm_cast; rw [hsum_nat B, hsum_nat J, hcard]
  have hpart_nat : ∀ r : ℕ, 1 ≤ r → r ≤ d →
      ∑ i ∈ Finset.Icc 1 r, (kPrimeSet T i B).card ≤
        ∑ i ∈ Finset.Icc 1 r, (kPrimeSet T i J).card := by
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · have hBem : B = ∅ := Finset.card_eq_zero.mp hcard
      subst hBem; exact fun _ _ _ ↦ le_rfl
    · have hBne : B.Nonempty := Finset.card_pos.mp (hcard ▸ hJne.card_pos)
      have hr1 : (kPrimeSet T 1 B).card ≤ (kPrimeSet T 1 J).card := by
        rw [card_kPrimeSet_halfQuasiBall_one T hTree hd hReg hv hB hBne, kPrimeSet_one, hcard,
          add_comm]
        exact prop_isoSimple T hTree hd hReg hJne
      intro r
      induction r with
      | zero => intro h; omega
      | succ r ih =>
        intro hr1_le hrd
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · simpa using hr1
        · have hih := ih hr_pos (by omega)
          rcases Nat.eq_or_lt_of_le hrd with heq | hr_lt_d
          · rw [heq, sum_card_kPrimeSet_eq T hReg B, sum_card_kPrimeSet_eq T hReg J, hcard]
          · have hr_le_d : r + 1 ≤ d := hrd
            let Sk := ∑ i ∈ Finset.Icc 1 r, (kPrimeSet T i J).card
            let Sm := ∑ i ∈ Finset.Icc 1 r, (kPrimeSet T i B).card
            let w := d - r
            have hw_pos : 0 < w := by omega
            have hIcc_r : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hIcc_all : Finset.Icc 1 d = Finset.Icc 1 r ∪ Finset.Icc (r + 1) d := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hdisj_r : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) d) := by
              rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2; omega
            have htail_k : ∑ i ∈ Finset.Icc (r + 1) d, (kPrimeSet T i J).card ≤
                w * (kPrimeSet T (r + 1) J).card := by
              have hle : ∑ i ∈ Finset.Icc (r + 1) d, (kPrimeSet T i J).card ≤
                  ∑ _i ∈ Finset.Icc (r + 1) d, (kPrimeSet T (r + 1) J).card :=
                Finset.sum_le_sum fun i hi ↦
                  Finset.card_le_card (kPrimeSet_antitone T (Finset.mem_Icc.mp hi).1 J)
              rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hle
              simpa [w, show d + 1 - (r + 1) = w by omega] using hle
            have hsum_k_all := sum_card_kPrimeSet_eq T hReg J
            have hsum_m_all := sum_card_kPrimeSet_eq T hReg B
            rw [hIcc_all, Finset.sum_union hdisj_r] at hsum_k_all hsum_m_all
            rw [hcard] at hsum_m_all
            have hw1 : w - 1 + 1 = w := by omega
            have hmul_split : w * Sk + w * (kPrimeSet T (r + 1) J).card =
                (w - 1) * Sk + (Sk + w * (kPrimeSet T (r + 1) J).card) := by
              have := Nat.add_one_mul (w - 1) Sk; rw [hw1] at this; omega
            have hmul_m : w * Sm + ∑ i ∈ Finset.Icc (r + 1) d, (kPrimeSet T i B).card =
                (w - 1) * Sm + d * J.card := by
              have := Nat.add_one_mul (w - 1) Sm; rw [hw1] at this; omega
            have hmul_le_sub : (w - 1) * Sm ≤ (w - 1) * Sk := Nat.mul_le_mul_left (w - 1) hih
            have hSk_step : w * Sm + ∑ i ∈ Finset.Icc (r + 1) d, (kPrimeSet T i B).card ≤
                w * (Sk + (kPrimeSet T (r + 1) J).card) := by
              rw [hmul_m, Nat.mul_add, hmul_split]; omega
            let Q := (B.card - 1) / (d - 1)
            let c := (B.card - 1) % (d - 1)
            have hc_lt : c < d - 1 := Nat.mod_lt (B.card - 1) (by omega)
            have hm_r1 := card_kPrimeSet_halfQuasiBall_of_ge_two T hTree hd hReg hv hB hBne
              (by omega : 2 ≤ r + 1) hr_le_d
            have htail_m : ∑ i ∈ Finset.Icc (r + 1) d, (kPrimeSet T i B).card =
                w * Q + (if r + 1 ≤ c + 1 then c + 1 - r else 0) := by
              have hcongr : ∀ i ∈ Finset.Icc (r + 1) d,
                  (kPrimeSet T i B).card = Q + (if i ≤ c + 1 then 1 else 0) := fun i hi ↦ by
                rw [card_kPrimeSet_halfQuasiBall_of_ge_two T hTree hd hReg hv hB hBne
                  (le_trans (by omega : 2 ≤ r + 1) (Finset.mem_Icc.mp hi).1)
                  (Finset.mem_Icc.mp hi).2]
                split_ifs <;> rfl
              rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const,
                Nat.card_Icc, smul_eq_mul, show d + 1 - (r + 1) = w by omega, ← Finset.card_filter]
              have hfilt : (Finset.Icc (r + 1) d).filter (fun i ↦ i ≤ c + 1) =
                  if r + 1 ≤ c + 1 then Finset.Icc (r + 1) (c + 1) else ∅ := by
                split_ifs with hrc
                · ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
                  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (by omega)⟩, h.2⟩⟩
                · rw [Finset.filter_eq_empty_iff]; intro i hi; rw [Finset.mem_Icc] at hi; omega
              rw [hfilt]; split_ifs with hrc
              · rw [Nat.card_Icc]; omega
              · rw [Finset.card_empty]
            simp only [hIcc_r, Finset.sum_insert (show r + 1 ∉ Finset.Icc 1 r by simp)]
            change (kPrimeSet T (r + 1) B).card + Sm ≤ (kPrimeSet T (r + 1) J).card + Sk
            rw [hm_r1]
            change (if r + 1 ≤ c + 1 then Q + 1 else Q) + Sm ≤ (kPrimeSet T (r + 1) J).card + Sk
            rw [htail_m] at hSk_step
            by_cases hrc : r + 1 ≤ c + 1
            · simp only [hrc, ↓reduceIte] at hSk_step ⊢
              have hstrict : w * (Sm + Q) < w * (Sk + (kPrimeSet T (r + 1) J).card) := by
                rw [Nat.mul_add]; exact lt_of_lt_of_le (by omega) hSk_step
              have hlt_cancel := Nat.lt_of_mul_lt_mul_left hstrict; omega
            · simp only [hrc, ↓reduceIte, add_zero] at hSk_step ⊢
              rw [← Nat.mul_add] at hSk_step
              have hle_cancel := Nat.le_of_mul_le_mul_left hSk_step hw_pos; omega
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff_forall_fin,
    TauCeti.decSort_eq_self_of_antitone hanti_m,
    TauCeti.decSort_eq_self_of_antitone hanti_k]
  refine ⟨fun r ↦ ?_, hsum_real⟩
  have hIic : ∀ X : Finset V,
      ∑ i ∈ Finset.Iic r, ((kPrimeSet T (i.1 + 1) X).card : ℝ) =
        ((∑ j ∈ Finset.Icc 1 (r.1 + 1), (kPrimeSet T j X).card : ℕ) : ℝ) := by
    intro X; norm_cast
    refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.add_le_add_right
        (Fin.le_def.mp (Finset.mem_Iic.mp hi)) 1⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩,
        Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp; have := Finset.mem_Icc.mp hj; omega)),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
      (fun _ _ ↦ rfl)
  rw [hIic B, hIic J]
  exact Nat.cast_le.mpr
    (hpart_nat (r.1 + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt r.2))

/-- **Proposition 4.2** (`prop:q*2`, L620–642): for every finite subset `J`, half-quasi-ball `B`
with `|B| = |J|`, and distribution `q : PMF V`,
`∑ i ∈ Icc 1 d, q^*(|K'_i(J)|) ≤ ∑ i ∈ Icc 1 d, q^*(|K'_i(B)|)`. -/
theorem prop_qstar2 {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {p : Fin 2}
    {J B : Finset V} (hB : IsHalfQuasiBall T v₀ vseq p B) (hcard : B.card = J.card) (q : PMF V) :
    ∑ i ∈ Finset.Icc 1 d, topMass q (kPrimeSet T i J).card ≤
      ∑ i ∈ Finset.Icc 1 d, topMass q (kPrimeSet T i B).card := by
  have : Infinite V := Infinite.of_injective vseq vseq.injective
  have hmaj := kPrimeSet_majorizedBy_halfQuasiBall T hTree hd hReg hv hB hcard
  have hfin := topMass_majorized_sum_le q hmaj
  have hIcc : ∀ X : Finset V,
      ∑ i : Fin d, topMass q (kPrimeSet T (i.1 + 1) X).card =
        ∑ j ∈ Finset.Icc 1 d, topMass q (kPrimeSet T j X).card := fun X ↦
    Finset.sum_bij (fun i _ ↦ i.1 + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩,
        Finset.mem_univ _, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
      (fun _ _ ↦ rfl)
  rw [← hIcc J, ← hIcc B]
  exact hfin

end SimpleWalkMajorization

end Papers.arxiv_2302_00760
