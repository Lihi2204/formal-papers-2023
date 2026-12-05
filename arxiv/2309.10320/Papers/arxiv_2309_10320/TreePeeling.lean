module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh Jana, "Inverse Formulae for
   $q$-analogues of Bipartite Distance Matrix", arXiv:2309.10320,
   https://arxiv.org/abs/2309.10320. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2309_10320.Defs

import PaperLib.Combinatorics.SimpleGraph.PendantPruning
import PaperLib.Combinatorics.SimpleGraph.TreeMatchingRank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# $P_2$-Peeling, Attachment Calculus, and Determinant of the $q$-Bipartite Laplacian

This module establishes the $P_2$-peeling induction infrastructure and Section 3 main results
from Jana (arXiv:2309.10320):

1. Base case `p = 1` (`isoPathGraphTwo`, `p_eq_one_props`) and $P_2$-peeling of finite trees
   admitting a standard bipartition (`exists_p2_peel_avoiding`, `exists_p2_peel`).
2. Distances, neighborhood cardinalities, alternating paths, and `diffVal` under `attachP2` and
   `attachP2Bipartition`.
3. Block structure of `qBipartiteLaplacian` under attaching a $P_2$ at `B.l k` or `B.r k`
   (`qBipartiteLaplacian_attachP2_l`, `qBipartiteLaplacian_attachP2_r`, Lemma `lem: add at l`).
4. Entry sum of `qSignedDegVec` (`sum_qSignedDegVec`, `sum_signedDegVec`, Lemma `lem: sum of mu`).
5. Determinant invariance `(qBipartiteLaplacian T B q).det = 1 - q ^ 2` (`det_qBipartiteLaplacian`)
   and its `q = 1` specialization `det_bipartiteLaplacian`.
-/

public section

namespace Papers.arxiv_2309_10320

open SimpleGraph Matrix

/-! ### 1. Base Case `p = 1` and $P_2$-Peeling -/

section BaseAndPeeling

private lemma eq_l_or_r_of_one {V : Type*} {T : SimpleGraph V} (B : StandardBipartition T 1)
    (v : V) : v = B.l 0 ∨ v = B.r 0 := by
  obtain ⟨i | i, rfl⟩ := B.bij.surjective v <;> simp [Fin.eq_zero i]

/-- A graph admitting a standard bipartition of size `1` is isomorphic to `pathGraph 2`. -/
noncomputable def isoPathGraphTwo {V : Type*} {T : SimpleGraph V}
    (B : StandardBipartition T 1) : T ≃g pathGraph 2 where
  toEquiv := B.equiv.symm.trans finSumFinEquiv
  map_rel_iff' := by
    intro a b
    rcases eq_l_or_r_of_one B a with rfl | rfl <;> rcases eq_l_or_r_of_one B b with rfl | rfl
    · simp [StandardBipartition.equiv_symm_l]
    · simp only [Fin.isValue, Equiv.trans_apply, StandardBipartition.equiv_symm_l,
        StandardBipartition.equiv_symm_r]
      rw [pathGraph_adj]
      exact ⟨fun _ ↦ B.adj_diag 0, fun _ ↦ by decide⟩
    · simp only [Fin.isValue, Equiv.trans_apply, StandardBipartition.equiv_symm_r,
        StandardBipartition.equiv_symm_l]
      rw [pathGraph_adj]
      exact ⟨fun _ ↦ (B.adj_diag 0).symm, fun _ ↦ by decide⟩
    · simp [StandardBipartition.equiv_symm_r]

theorem exists_iso_pathGraph_two {V : Type*} {T : SimpleGraph V}
    (B : StandardBipartition T 1) : Nonempty (T ≃g pathGraph 2) := ⟨isoPathGraphTwo B⟩

theorem ncard_neighborSet_l_of_one {V : Type*} {T : SimpleGraph V}
    (B : StandardBipartition T 1) : (T.neighborSet (B.l 0)).ncard = 1 := by
  have hs : T.neighborSet (B.l 0) = {B.r 0} := by
    ext w; rcases eq_l_or_r_of_one B w with rfl | rfl
    exacts [by simp [B.l_ne_r 0 0], by simp [B.adj_diag 0]]
  rw [hs, Set.ncard_singleton]

theorem ncard_neighborSet_r_of_one {V : Type*} {T : SimpleGraph V}
    (B : StandardBipartition T 1) : (T.neighborSet (B.r 0)).ncard = 1 := by
  simpa using ncard_neighborSet_l_of_one B.swap

theorem diffVal_l_of_one {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (B : StandardBipartition T 1) : diffVal T B.matching (B.l 0) = -1 := by
  classical
  rw [isAcyclic_diffVal_eq_sum hT.isAcyclic]
  have h1 : IsOddAltPath T B.matching (B.l 0) (B.r 0) :=
    isOddAltPath_of_matching_adj ((B.matching_adj_l_r 0 0).mpr rfl)
  have h2 : ¬IsEvenAltPath T B.matching (B.l 0) (B.r 0) :=
    fun h ↦ isTree_not_isEvenAltPath_and_isOddAltPath hT B.matching _ _ ⟨h, h1⟩
  have hsum : ∀ x : V, (if IsEvenAltPath T B.matching (B.l 0) x then (1 : ℤ)
      else if IsOddAltPath T B.matching (B.l 0) x then -1 else 0) =
      if x = B.r 0 then -1 else 0 := fun x ↦ by
    rcases eq_l_or_r_of_one B x with rfl | rfl <;> [simp [B.l_ne_r 0 0]; simp [h1, h2]]
  simp_rw [hsum]; simp

theorem diffVal_r_of_one {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (B : StandardBipartition T 1) : diffVal T B.matching (B.r 0) = -1 := by
  simpa using diffVal_l_of_one hT B.swap

theorem qBipartiteLaplacian_of_one {V R : Type*} [CommRing R] {T : SimpleGraph V}
    (B : StandardBipartition T 1) (q : R) : qBipartiteLaplacian T B q 0 0 = 1 - q ^ 2 := by
  simp [ncard_neighborSet_l_of_one B, ncard_neighborSet_r_of_one B]

theorem qSignedDegVec_l_of_one {V R : Type*} [CommRing R] {T : SimpleGraph V}
    (B : StandardBipartition T 1) (q : R) : qSignedDegVec T B q (B.l 0) 0 = 1 := by
  have hodd : IsOddAltPath T B.matching (B.l 0) (B.r 0) :=
    isOddAltPath_of_matching_adj ((B.matching_adj_l_r 0 0).mpr rfl)
  rw [qSignedDegVec_apply_of_mem_l_odd T B q (B.l_mem_range_l 0) hodd,
    ncard_neighborSet_r_of_one B, qDeg_of_one]

theorem qSignedDegVec_r_of_one {V R : Type*} [CommRing R] {T : SimpleGraph V}
    (B : StandardBipartition T 1) (q : R) : qSignedDegVec T B q (B.r 0) 0 = 1 := by
  simpa using qSignedDegVec_l_of_one B.swap q

/-- Summary of neighborhood, alternating-path difference, Laplacian, and signed-degree identities
for `p = 1`. -/
theorem p_eq_one_props {V R : Type*} [Fintype V] [CommRing R] {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T 1) (q : R) :
    (T.neighborSet (B.l 0)).ncard = 1 ∧ (T.neighborSet (B.r 0)).ncard = 1 ∧
      diffVal T B.matching (B.l 0) = -1 ∧ diffVal T B.matching (B.r 0) = -1 ∧
      qBipartiteLaplacian T B q 0 0 = 1 - q ^ 2 ∧
      qSignedDegVec T B q (B.l 0) 0 = 1 ∧ qSignedDegVec T B q (B.r 0) 0 = 1 :=
  ⟨ncard_neighborSet_l_of_one B, ncard_neighborSet_r_of_one B, diffVal_l_of_one hT B,
    diffVal_r_of_one hT B, qBipartiteLaplacian_of_one B q, qSignedDegVec_l_of_one B q,
    qSignedDegVec_r_of_one B q⟩

private lemma exists_longest_path_ge_three {V : Type*} {T : SimpleGraph V} {p : ℕ}
    (hT : T.IsTree) (B : StandardBipartition T (p + 1)) (hp : 1 ≤ p) :
    ∃ a b : V, ∃ q : T.Walk a b, q.IsPath ∧ 3 ≤ q.length ∧
      ∀ c d (w : T.Walk c d), w.IsPath → w.length ≤ q.length := by
  have := Fintype.ofEquiv _ B.equiv
  classical
  let s : Finset ℕ := (Finset.range (Fintype.card V)).filter
    fun n ↦ ∃ a b : V, ∃ w : T.Walk a b, w.IsPath ∧ w.length = n
  have hs0 : 0 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Fintype.card_pos_iff.mpr hT.connected.nonempty), B.l 0, B.l 0, .nil, .nil, rfl⟩
  have hm_mem := Finset.mem_filter.mp (Finset.max'_mem s ⟨0, hs0⟩)
  obtain ⟨a, b, q, hq, hqlen⟩ := hm_mem.2
  have hmax : ∀ c d (w : T.Walk c d), w.IsPath → w.length ≤ q.length := fun c d w hw ↦
    hqlen ▸ Finset.le_max' s w.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hw.length_lt, c, d, w, hw, rfl⟩)
  have h2 : 2 ≤ q.length := by
    let idx1 : Fin (p + 1) := ⟨1, by omega⟩
    let w := hT.uniquePath (B.l 0) (B.l idx1)
    have hle := hmax _ _ w (hT.uniquePath_isPath _ _)
    have hne0 : w.length ≠ 0 := fun h0 ↦ by
      have : (0 : ℕ) = 1 := congrArg Fin.val (B.l_injective (Walk.eq_of_length_eq_zero h0))
      omega
    have hne1 : w.length ≠ 1 := fun h1 ↦ B.not_adj_l_l 0 idx1 (Walk.adj_of_length_eq_one h1)
    omega
  have h3 : 3 ≤ q.length := by
    by_contra hlt; have hq2 : q.length = 2 := by omega
    obtain ⟨hdeg0, hdegL, hdeg1, _⟩ :=
      hT.degree_longest_path_of_isPerfectMatching B.matching_isPerfectMatching hq hmax h2
    let v₀ := q.getVert 0; let v₁ := q.getVert 1; let v₂ := q.getVert 2
    have hv₀₁ : T.Adj v₀ v₁ := q.adj_getVert_succ (by omega : 0 < q.length)
    have hv₁₂ : T.Adj v₁ v₂ := q.adj_getVert_succ (by omega : 1 < q.length)
    have hv₀₂ : v₀ ≠ v₂ := fun h ↦ by
      have := hq.getVert_injOn (by simp) (by simp [hq2]) h; omega
    have hnf₁ : T.neighborFinset v₁ = {v₀, v₂} := (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;>
          [exact (mem_neighborFinset _ _ _).mpr hv₀₁.symm;
           exact (mem_neighborFinset _ _ _).mpr hv₁₂])
      (by rw [Finset.card_pair hv₀₂, card_neighborFinset_eq_degree, hdeg1])).symm
    have hclosed : ∀ x ∈ ({v₀, v₁, v₂} : Finset V), ∀ y : V, T.Adj x y →
        y ∈ ({v₀, v₁, v₂} : Finset V) := fun x hx y hxy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl ((degree_eq_one_iff_existsUnique_adj.mp hdeg0).unique hxy hv₀₁))
      · have hy : y ∈ T.neighborFinset v₁ := (mem_neighborFinset _ _ _).mpr hxy
        rw [hnf₁, Finset.mem_insert, Finset.mem_singleton] at hy; tauto
      · have hd2 : T.degree v₂ = 1 := by
          have hv2 : q.getVert q.length = v₂ := congrArg q.getVert hq2
          simp only [← card_neighborFinset_eq_degree] at hdegL ⊢
          rwa [← hv2]
        exact Or.inr (Or.inl ((degree_eq_one_iff_existsUnique_adj.mp hd2).unique hxy hv₁₂.symm))
    have hcard : ({v₀, v₁, v₂} : Finset V).card < Fintype.card V := by
      have hc1 : ({v₀, v₁, v₂} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (by simp)))
      have hc2 := B.card_eq_two_mul; omega
    obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hr_closed : ∀ {a' b' : V} (w : T.Walk a' b'), a' ∈ ({v₀, v₁, v₂} : Finset V) →
        ∀ u ∈ w.support, u ∈ ({v₀, v₁, v₂} : Finset V) := by
      intro a' b' w ha' u hu
      induction w with
      | nil => simp only [Walk.support_nil, List.mem_singleton] at hu; exact hu ▸ ha'
      | @cons x y z' hxy _ ih =>
        simp only [Walk.support_cons, List.mem_cons] at hu
        exact hu.elim (· ▸ ha') (ih (hclosed x ha' y hxy))
    exact hz.2 (hr_closed (hT.uniquePath v₀ z) (by simp) z (hT.uniquePath v₀ z).end_mem_support)
  exact ⟨a, b, q, hq, h3, hmax⟩

private lemma internal_adj_of_mem_support {V : Type*} {T : SimpleGraph V} {a b x : V}
    (w : T.Walk a b) (hw : x ∈ w.support) (hxa : x ≠ a) (hxb : x ≠ b) :
    ∃ i, i ≠ 0 ∧ i < w.length ∧ w.getVert i = x ∧
      T.Adj x (w.getVert (i - 1)) ∧ T.Adj x (w.getVert (i + 1)) := by
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hi0 : i ≠ 0 := by rintro rfl; rw [Walk.getVert_zero] at hi_eq; exact hxa hi_eq.symm
  have hiL : i ≠ w.length := by rintro rfl; rw [Walk.getVert_length] at hi_eq; exact hxb hi_eq.symm
  have hi_lt : i < w.length := by omega
  have h1 : T.Adj x (w.getVert (i - 1)) := by
    rw [← hi_eq]; exact ((show i - 1 + 1 = i by omega) ▸ w.adj_getVert_succ (by omega)).symm
  exact ⟨i, hi0, hi_lt, hi_eq, h1, hi_eq ▸ w.adj_getVert_succ hi_lt⟩

private lemma connected_induce_compl_pendant_pair {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x₀ x₁ x₂ : V} (hx₀ : ∀ w : V, T.Adj x₀ w ↔ w = x₁)
    (hx₁ : ∀ w : V, T.Adj x₁ w ↔ w = x₀ ∨ w = x₂) (hx₂S : x₂ ∈ ({x₀, x₁}ᶜ : Set V)) :
    (T.induce ({x₀, x₁}ᶜ : Set V)).Connected := by
  let S : Set V := ({x₀, x₁}ᶜ : Set V)
  have : Nonempty S := ⟨⟨x₂, hx₂S⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  let w := hT.uniquePath a.1 b.1; have hw_path : w.IsPath := hT.uniquePath_isPath a.1 b.1
  have hx0_not : x₀ ∉ w.support := fun hmem ↦ by
    obtain ⟨i, hi0, hiL, _, h1, h2⟩ := internal_adj_of_mem_support w hmem
      (fun h ↦ a.2 (Or.inl h.symm)) (fun h ↦ b.2 (Or.inl h.symm))
    have := hw_path.getVert_injOn (by simp; omega) (by simp; omega)
      (((hx₀ _).mp h1).trans ((hx₀ _).mp h2).symm)
    omega
  have hx1_not : x₁ ∉ w.support := fun hmem ↦ by
    obtain ⟨i, hi0, hiL, _, h1, h2⟩ := internal_adj_of_mem_support w hmem
      (fun h ↦ a.2 (Or.inr h.symm)) (fun h ↦ b.2 (Or.inr h.symm))
    have hne : w.getVert (i - 1) ≠ w.getVert (i + 1) := fun h ↦ by
      have := hw_path.getVert_injOn (by simp; omega) (by simp; omega) h; omega
    rcases (hx₁ _).mp h1 with ha | ha
    · exact hx0_not (by simpa [ha] using w.getVert_mem_support (i - 1))
    · rcases (hx₁ _).mp h2 with hb | hb
      · exact hx0_not (by simpa [hb] using w.getVert_mem_support (i + 1))
      · exact hne (ha.trans hb.symm)
  exact ⟨w.induce S fun z hz hzx ↦ hzx.elim (fun h ↦ hx0_not (h ▸ hz))
    (fun h ↦ hx1_not (h ▸ hz))⟩

private noncomputable def attachP2InduceIso {V : Type*} (T : SimpleGraph V) (x₀ x₁ x₂ : V)
    (hx₀₁ : T.Adj x₀ x₁) (hx₀ : ∀ w : V, T.Adj x₀ w ↔ w = x₁)
    (hx₁ : ∀ w : V, T.Adj x₁ w ↔ w = x₀ ∨ w = x₂)
    (hx₂S : x₂ ∈ ({x₀, x₁}ᶜ : Set V)) :
    attachP2 (T.induce ({x₀, x₁}ᶜ : Set V)) ⟨x₂, hx₂S⟩ ≃g T := by
  classical
  have hx₀_ne_x₁ : x₀ ≠ x₁ := hx₀₁.ne
  refine
    { toFun := fun | .inl s => s.1 | .inr i => if i = 0 then x₁ else x₀
      invFun := fun w ↦ if hw1 : w = x₁ then .inr 0
        else if hw0 : w = x₀ then .inr 1 else .inl ⟨w, fun h ↦ h.elim hw0 hw1⟩
      left_inv := by
        rintro (s | i)
        · have hs0 : s.1 ≠ x₀ := fun h ↦ s.2 (Or.inl h)
          have hs1 : s.1 ≠ x₁ := fun h ↦ s.2 (Or.inr h)
          simp [hs0, hs1]
        · fin_cases i <;> simp [hx₀_ne_x₁]
      right_inv := fun w ↦ by
        by_cases hw1 : w = x₁
        · simp [hw1]
        · by_cases hw0 : w = x₀ <;> simp [hw1, hw0, hx₀_ne_x₁]
      map_rel_iff' := by
        rintro (a | i) (b | j)
        · simp
        · fin_cases j
          · have ha0 : a.1 ≠ x₀ := fun h ↦ a.2 (Or.inl h)
            simp only [Fin.isValue, Equiv.coe_fn_mk, Fin.zero_eta, ↓reduceIte,
              attachP2_adj_inl_inr, and_true]
            rw [T.adj_comm, Subtype.ext_iff]
            exact ⟨fun h ↦ ((hx₁ a.1).mp h).resolve_left ha0, fun h ↦ (hx₁ a.1).mpr (Or.inr h)⟩
          · have ha1 : a.1 ≠ x₁ := fun h ↦ a.2 (Or.inr h)
            simp only [Fin.isValue, Equiv.coe_fn_mk, Fin.mk_one, one_ne_zero, ↓reduceIte,
              attachP2_adj_inl_inr, and_false, iff_false]
            rw [T.adj_comm]; exact fun h ↦ ha1 ((hx₀ a.1).mp h)
        · fin_cases i
          · have hb0 : b.1 ≠ x₀ := fun h ↦ b.2 (Or.inl h)
            simp only [Fin.isValue, Fin.zero_eta, Equiv.coe_fn_mk, ↓reduceIte,
              attachP2_adj_inr_inl, true_and]
            rw [Subtype.ext_iff]
            exact ⟨fun h ↦ ((hx₁ b.1).mp h).resolve_left hb0, fun h ↦ (hx₁ b.1).mpr (Or.inr h)⟩
          · have hb1 : b.1 ≠ x₁ := fun h ↦ b.2 (Or.inr h)
            simp only [Fin.isValue, Fin.mk_one, Equiv.coe_fn_mk, one_ne_zero, ↓reduceIte,
              attachP2_adj_inr_inl, false_and, iff_false]
            exact fun h ↦ hb1 ((hx₀ b.1).mp h)
        · fin_cases i <;> fin_cases j <;> simp [hx₀₁, hx₀₁.symm] }

private lemma peel_of_l_r {V : Type*} {p : ℕ} {T : SimpleGraph V} (hT : T.IsTree)
    (B : StandardBipartition T (p + 1)) {x₀ x₁ x₂ u : V} (j : Fin (p + 1))
    (hx₀_eq : x₀ = B.l j) (hx₁_eq : x₁ = B.r j) (hx₀₁ : T.Adj x₀ x₁) (hx₁₂ : T.Adj x₁ x₂)
    (hx₂₀ : x₂ ≠ x₀) (hx₀_uniq : ∀ w : V, T.Adj x₀ w ↔ w = x₁)
    (hx₁_uniq : ∀ w : V, T.Adj x₁ w ↔ w = x₀ ∨ w = x₂) (hux₀ : u ≠ x₀) (hux₁ : u ≠ x₁) :
    ∃ (S : Set V) (B' : StandardBipartition (T.induce S) p) (v' : S)
      (e : attachP2 (T.induce S) v' ≃g T) (σ : Fin (p + 1) ≃ Fin (p + 1)),
      (T.induce S).IsTree ∧ B.reindex σ = (attachP2Bipartition B' v').isoMap e ∧
        ∃ u' : S, e (.inl u') = u := by
  let S : Set V := ({x₀, x₁}ᶜ : Set V)
  have hx₂S : x₂ ∈ S := by rintro (rfl | rfl); exacts [hx₂₀ rfl, hx₁₂.ne rfl]
  have hT' : (T.induce S).IsTree :=
    ⟨connected_induce_compl_pendant_pair hT hx₀_uniq hx₁_uniq hx₂S, hT.isAcyclic.induce S⟩
  let v' : S := ⟨x₂, hx₂S⟩; let σ : Fin (p + 1) ≃ Fin (p + 1) := Equiv.swap j (Fin.last p)
  have hσ_cast : ∀ i : Fin p, σ i.castSucc ≠ j := fun i h ↦
    Fin.castSucc_ne_last i (σ.injective (h.trans (Equiv.swap_apply_right j (Fin.last p)).symm))
  have hj_mem : ∀ k : Fin (p + 1), k ≠ j → B.l k ∈ S ∧ B.r k ∈ S := fun k hk ↦ by
    refine ⟨?_, ?_⟩ <;> rintro (h | h)
    exacts [hk (B.l_injective (h.trans hx₀_eq)), B.l_ne_r k j (h.trans hx₁_eq),
      B.r_ne_l k j (h.trans hx₀_eq), hk (B.r_injective (h.trans hx₁_eq))]
  let l' : Fin p → S := fun i ↦ ⟨B.l (σ i.castSucc), (hj_mem _ (hσ_cast i)).1⟩
  let r' : Fin p → S := fun i ↦ ⟨B.r (σ i.castSucc), (hj_mem _ (hσ_cast i)).2⟩
  have cast_idx : ∀ z : S, ∀ {k : Fin (p + 1)}, B.l k = z.1 → k ≠ j → ∃ i : Fin p, l' i = z :=
    fun z k hk hne ↦ by
      have hkl : σ.symm k ≠ Fin.last p := fun h ↦ hne (by simpa [σ] using congrArg σ h)
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hkl
      exact ⟨i, Subtype.ext (by simp [l', hi, hk])⟩
  have cast_idx_r : ∀ z : S, ∀ {k : Fin (p + 1)}, B.r k = z.1 → k ≠ j → ∃ i : Fin p, r' i = z :=
    fun z k hk hne ↦ by
      have hkl : σ.symm k ≠ Fin.last p := fun h ↦ hne (by simpa [σ] using congrArg σ h)
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hkl
      exact ⟨i, Subtype.ext (by simp [r', hi, hk])⟩
  have hbij' : Function.Bijective (Sum.elim l' r') := ⟨by
    rintro (i | i) (k | k) hik <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.ext_iff] at hik
    · exact congrArg Sum.inl (Fin.castSucc_inj.mp (σ.injective (B.l_injective hik)))
    · exact (B.l_ne_r _ _ hik).elim
    · exact (B.r_ne_l _ _ hik).elim
    · exact congrArg Sum.inr (Fin.castSucc_inj.mp (σ.injective (B.r_injective hik))),
    fun s ↦ by
      obtain ⟨k | k, hk⟩ := B.bij.surjective s.1
      · obtain ⟨i, hi⟩ := cast_idx s hk (fun hne ↦ s.2 (Or.inl (hk.symm.trans (hne ▸ hx₀_eq.symm))))
        exact ⟨.inl i, hi⟩
      · obtain ⟨i, hi⟩ :=
          cast_idx_r s hk (fun hne ↦ s.2 (Or.inr (hk.symm.trans (hne ▸ hx₁_eq.symm))))
        exact ⟨.inr i, hi⟩⟩
  have hbip' : (T.induce S).IsBipartiteWith (Set.range l') (Set.range r') :=
    ⟨Set.disjoint_left.mpr fun s ⟨i, hi⟩ ⟨k, hk⟩ ↦
      B.l_ne_r _ _ ((congrArg Subtype.val hi).trans (congrArg Subtype.val hk.symm)),
    fun a b hab ↦ by
      have ml : ∀ z : S, z.1 ∈ Set.range B.l → z ∈ Set.range l' := fun z ⟨k, hk⟩ ↦
        cast_idx z hk (fun hne ↦ z.2 (Or.inl (hk.symm.trans (hne ▸ hx₀_eq.symm))))
      have mr : ∀ z : S, z.1 ∈ Set.range B.r → z ∈ Set.range r' := fun z ⟨k, hk⟩ ↦
        cast_idx_r z hk (fun hne ↦ z.2 (Or.inr (hk.symm.trans (hne ▸ hx₁_eq.symm))))
      rcases B.isBipartiteWith.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      exacts [Or.inl ⟨ml a ha, mr b hb⟩, Or.inr ⟨mr a ha, ml b hb⟩]⟩
  let B' : StandardBipartition (T.induce S) p :=
    ⟨l', r', hbij', hbip', fun i ↦ B.adj_diag (σ i.castSucc)⟩
  let e := attachP2InduceIso T x₀ x₁ x₂ hx₀₁ hx₀_uniq hx₁_uniq hx₂S
  have hv'L : v' ∈ Set.range B'.l := by
    obtain ⟨k, hk⟩ := B.isBipartiteWith.mem_of_mem_adj' (hx₁_eq ▸ B.r_mem_range_r j) hx₁₂.symm
    exact cast_idx v' hk (fun hne ↦ hx₂₀ (hk.symm.trans (hne ▸ hx₀_eq.symm)))
  have hiso : B.reindex σ = (attachP2Bipartition B' v').isoMap e := by
    ext i
    · induction i using Fin.lastCases with
      | cast k => simp [B', l', e, attachP2InduceIso]
      | last =>
        simp [σ, hx₀_eq, attachP2Bipartition_l_last_of_mem_l B' hv'L, e, attachP2InduceIso]
    · induction i using Fin.lastCases with
      | cast k => simp [B', r', e, attachP2InduceIso]
      | last =>
        simp [σ, hx₁_eq, attachP2Bipartition_r_last_of_mem_l B' hv'L, e, attachP2InduceIso]
  exact ⟨S, B', v', e, σ, hT', hiso, ⟨⟨u, fun h ↦ h.elim hux₀ hux₁⟩, rfl⟩⟩

/-- **Peeling Lemma (avoiding a chosen vertex `u`)**: every finite tree `T` with a standard
bipartition of size `p + 1` (`1 ≤ p`) is isomorphic to `attachP2 (T.induce S) v'` via an
isomorphism matching a reindexing of `B` with `attachP2Bipartition B' v'` and keeping `u` in `S`. -/
theorem exists_p2_peel_avoiding {V : Type*} {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T (p + 1)) (hp : 1 ≤ p) (u : V) :
    ∃ (S : Set V) (B' : StandardBipartition (T.induce S) p) (v' : S)
      (e : attachP2 (T.induce S) v' ≃g T) (σ : Fin (p + 1) ≃ Fin (p + 1)),
      (T.induce S).IsTree ∧ B.reindex σ = (attachP2Bipartition B' v').isoMap e ∧
        ∃ u' : S, e (.inl u') = u := by
  have := Fintype.ofEquiv _ B.equiv; classical
  obtain ⟨a, b, q, hq, hq3, hmax⟩ := exists_longest_path_ge_three hT B hp
  obtain ⟨hdeg0, hdegL, hdeg1, hdegLm1⟩ :=
    hT.degree_longest_path_of_isPerfectMatching B.matching_isPerfectMatching hq hmax (by omega)
  have hdisj : ({q.getVert 0, q.getVert 1} : Set V) ∩
      {q.getVert q.length, q.getVert (q.length - 1)} = ∅ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, h2 | h2⟩ <;>
      [have := hq.getVert_injOn (by simp) (by simp) h2;
       have := hq.getVert_injOn (by simp) (by simp) h2;
       have := hq.getVert_injOn (by simp [show 1 ≤ q.length by omega]) (by simp) h2;
       have := hq.getVert_injOn (by simp [show 1 ≤ q.length by omega]) (by simp) h2] <;> omega
  have hpair : ∃ x₀ x₁ : V, T.degree x₀ = 1 ∧ T.degree x₁ = 2 ∧ T.Adj x₀ x₁ ∧
      u ≠ x₀ ∧ u ≠ x₁ := by
    by_cases hu : u = q.getVert 0 ∨ u = q.getVert 1
    · refine ⟨q.getVert q.length, q.getVert (q.length - 1), hdegL, hdegLm1, ?_, ?_, ?_⟩
      · have hstep := q.adj_getVert_succ (by omega : q.length - 1 < q.length)
        rw [show q.length - 1 + 1 = q.length by omega] at hstep; exact hstep.symm
      · intro h; subst h; exact Set.eq_empty_iff_forall_notMem.mp hdisj _ ⟨hu, Or.inl rfl⟩
      · intro h; subst h; exact Set.eq_empty_iff_forall_notMem.mp hdisj _ ⟨hu, Or.inr rfl⟩
    · push Not at hu
      exact ⟨q.getVert 0, q.getVert 1, hdeg0, hdeg1, q.adj_getVert_succ (by omega), hu.1, hu.2⟩
  obtain ⟨x₀, x₁, hx₀_deg, hx₁_deg, hx₀₁, hux₀, hux₁⟩ := hpair
  have hx₀_uniq : ∀ w : V, T.Adj x₀ w ↔ w = x₁ := fun w ↦
    ⟨fun h ↦ (degree_eq_one_iff_existsUnique_adj.mp hx₀_deg).unique h hx₀₁, fun h ↦ h ▸ hx₀₁⟩
  obtain ⟨x₂, hx₁₂, hx₂₀⟩ : ∃ x₂ : V, T.Adj x₁ x₂ ∧ x₂ ≠ x₀ := by
    have hcard : 1 < (T.neighborFinset x₁).card := by rw [card_neighborFinset_eq_degree]; omega
    obtain ⟨x₂, hx₂_mem, hx₂_ne⟩ := Finset.exists_mem_ne hcard x₀
    exact ⟨x₂, (mem_neighborFinset _ _ _).mp hx₂_mem, hx₂_ne⟩
  have hx₁_uniq : ∀ w : V, T.Adj x₁ w ↔ w = x₀ ∨ w = x₂ := by
    have hnf : T.neighborFinset x₁ = {x₀, x₂} := (Finset.eq_of_subset_of_card_le
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;>
          [exact (mem_neighborFinset _ _ _).mpr hx₀₁.symm;
           exact (mem_neighborFinset _ _ _).mpr hx₁₂])
      (by rw [Finset.card_pair hx₂₀.symm, card_neighborFinset_eq_degree, hx₁_deg])).symm
    intro w; rw [← mem_neighborFinset, hnf, Finset.mem_insert, Finset.mem_singleton]
  have hx₀M : B.matching.Adj x₀ x₁ := by
    obtain ⟨m, hm, _⟩ := B.matching_isPerfectMatching.1 (B.matching_isPerfectMatching.2 x₀)
    exact ((hx₀_uniq m).mp (B.matching.adj_sub hm)) ▸ hm
  obtain ⟨j, ⟨hx₀, hx₁⟩ | ⟨hx₀, hx₁⟩⟩ := (B.matching_adj_iff x₀ x₁).mp hx₀M
  · exact peel_of_l_r hT B j hx₀ hx₁ hx₀₁ hx₁₂ hx₂₀ hx₀_uniq hx₁_uniq hux₀ hux₁
  · obtain ⟨S, B'_s, v', e, σ, hT', hiso_s, hu'⟩ :=
      peel_of_l_r hT B.swap j (hx₀.trans (B.swap_l j).symm) (hx₁.trans (B.swap_r j).symm)
        hx₀₁ hx₁₂ hx₂₀ hx₀_uniq hx₁_uniq hux₀ hux₁
    have hiso : B.reindex σ = (attachP2Bipartition B'_s.swap v').isoMap e := by
      have hs := congrArg StandardBipartition.swap hiso_s
      rw [B.swap.reindex_swap σ, B.swap_swap] at hs
      rw [hs, ← attachP2Bipartition_swap]
      ext i <;> simp only [StandardBipartition.isoMap_l, StandardBipartition.isoMap_r,
        StandardBipartition.swap_l, StandardBipartition.swap_r]
    exact ⟨S, B'_s.swap, v', e, σ, hT', hiso, hu'⟩

/-- **Peeling Lemma**: every finite tree `T` with a standard bipartition of size `p + 1`
(`1 ≤ p`) is isomorphic to `attachP2 (T.induce S) v'` matching `B.reindex σ` with
`attachP2Bipartition B' v'`. -/
theorem exists_p2_peel {V : Type*} {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T (p + 1)) (hp : 1 ≤ p) :
    ∃ (S : Set V) (B' : StandardBipartition (T.induce S) p) (v' : S)
      (e : attachP2 (T.induce S) v' ≃g T) (σ : Fin (p + 1) ≃ Fin (p + 1)),
      (T.induce S).IsTree ∧ B.reindex σ = (attachP2Bipartition B' v').isoMap e := by
  obtain ⟨S, B', v', e, σ, hT', hiso, _⟩ :=
    exists_p2_peel_avoiding hT B hp hT.connected.nonempty.some
  exact ⟨S, B', v', e, σ, hT', hiso⟩

end BaseAndPeeling

/-! ### 2. Distances, Degrees, Alternating Paths, and `diffVal` under `attachP2` -/

section AttachP2Calculus

private abbrev attachP2InlHom {V : Type*} (T : SimpleGraph V) (v : V) : T →g attachP2 T v :=
  ⟨Sum.inl, fun hadj ↦ (attachP2_adj_inl_inl T v _ _).mpr hadj⟩

private lemma attachP2_dist_eq_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v : V)
    {x y : V ⊕ Fin 2} (p : (attachP2 T v).Walk x y) (hp : p.IsPath) :
    (attachP2 T v).dist x y = p.length := by
  have hT_hat := attachP2_isTree hT v
  obtain ⟨q, hq, hqlen⟩ := hT_hat.connected.exists_path_of_dist x y
  rw [← hqlen]
  exact congrArg (fun r ↦ r.val.length) ((hT_hat.isAcyclic.subsingleton_path x y).elim
    (⟨q, hq⟩ : (attachP2 T v).Path x y) ⟨p, hp⟩)

section Distances
variable {V : Type*} {T : SimpleGraph V}

theorem attachP2_dist_inl_inl (hT : T.IsTree) (v a b : V) :
    (attachP2 T v).dist (.inl a) (.inl b) = T.dist a b := by
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist a b
  simpa [hplen] using attachP2_dist_eq_of_isPath hT v (p.map (attachP2InlHom T v))
    (hp.map Sum.inl_injective)

theorem attachP2_dist_inl_inr_zero (hT : T.IsTree) (v a : V) :
    (attachP2 T v).dist (.inl a) (.inr 0) = T.dist a v + 1 := by
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist a v
  let p_hat := (p.map (attachP2InlHom T v)).concat
    ((attachP2_adj_inl_inr T v v 0).mpr ⟨rfl, rfl⟩)
  have hnot : (.inr 0 : V ⊕ Fin 2) ∉ (p.map (attachP2InlHom T v)).support := by
    simp [Walk.support_map]
  simpa [p_hat, hplen] using attachP2_dist_eq_of_isPath hT v p_hat
    ((Walk.isPath_concat _).mpr ⟨hp.map Sum.inl_injective, hnot⟩)

theorem attachP2_dist_inl_inr_one (hT : T.IsTree) (v a : V) :
    (attachP2 T v).dist (.inl a) (.inr 1) = T.dist a v + 2 := by
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist a v
  let p1 := (p.map (attachP2InlHom T v)).concat ((attachP2_adj_inl_inr T v v 0).mpr ⟨rfl, rfl⟩)
  have hnot1 : (.inr 0 : V ⊕ Fin 2) ∉ (p.map (attachP2InlHom T v)).support := by
    simp [Walk.support_map]
  have hp1 : p1.IsPath := (Walk.isPath_concat _).mpr ⟨hp.map Sum.inl_injective, hnot1⟩
  let p2 := p1.concat ((attachP2_adj_inr_inr T v 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
  have hnot2 : (.inr 1 : V ⊕ Fin 2) ∉ p1.support := by
    simp [p1, Walk.support_concat, Walk.support_map]
  simpa [p2, p1, hplen] using attachP2_dist_eq_of_isPath hT v p2
    ((Walk.isPath_concat _).mpr ⟨hp1, hnot2⟩)

theorem attachP2_dist_inr_zero_inr_one (T : SimpleGraph V) (v : V) :
    (attachP2 T v).dist (.inr 0) (.inr 1) = 1 := dist_eq_one_iff_adj.mpr (by simp)

end Distances

section NeighborCards
variable {V : Type*} (T : SimpleGraph V) (v : V)

theorem attachP2_neighborSet_inl_of_ne {w : V} (hw : w ≠ v) :
    (attachP2 T v).neighborSet (.inl w) = Sum.inl '' T.neighborSet w := by
  ext (a | i) <;> simp [hw]

theorem ncard_attachP2_neighborSet_inl_of_ne {w : V} (hw : w ≠ v) :
    ((attachP2 T v).neighborSet (.inl w)).ncard = (T.neighborSet w).ncard := by
  rw [attachP2_neighborSet_inl_of_ne T v hw, Set.ncard_image_of_injective _ Sum.inl_injective]

theorem attachP2_neighborSet_inl_self :
    (attachP2 T v).neighborSet (.inl v) = insert (.inr 0) (Sum.inl '' T.neighborSet v) := by
  ext (a | i)
  · simp
  · fin_cases i <;> simp

theorem ncard_attachP2_neighborSet_inl_self [Finite V] :
    ((attachP2 T v).neighborSet (.inl v)).ncard = (T.neighborSet v).ncard + 1 := by
  rw [attachP2_neighborSet_inl_self, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective]

theorem attachP2_neighborSet_inr_zero :
    (attachP2 T v).neighborSet (.inr 0) = {.inl v, .inr 1} := by
  ext (a | i)
  · simp [eq_comm]
  · fin_cases i <;> simp

theorem ncard_attachP2_neighborSet_inr_zero :
    ((attachP2 T v).neighborSet (.inr 0)).ncard = 2 := by
  rw [attachP2_neighborSet_inr_zero, Set.ncard_pair (by simp)]

theorem attachP2_neighborSet_inr_one :
    (attachP2 T v).neighborSet (.inr 1) = {.inr 0} := by
  ext (a | i)
  · simp
  · fin_cases i <;> simp

theorem ncard_attachP2_neighborSet_inr_one :
    ((attachP2 T v).neighborSet (.inr 1)).ncard = 1 := by
  rw [attachP2_neighborSet_inr_one, Set.ncard_singleton]

end NeighborCards

section AlternatingAttachP2
variable {V : Type*} {p : ℕ} {T : SimpleGraph V}

private lemma walk_map_inl_getVert {v a b : V} (q : T.Walk a b) (i : ℕ) :
    (q.map (attachP2InlHom T v)).getVert i = .inl (q.getVert i) := by
  induction q generalizing i with | nil => simp | cons _ _ ih => cases i <;> simp [ih]

private lemma attachP2_liftWalk_of_all_inl (v : V) {x y : V ⊕ Fin 2}
    (w : (attachP2 T v).Walk x y) (hw : ∀ z ∈ w.support, z ∈ Set.range Sum.inl)
    {a b : V} (ha : x = .inl a) (hb : y = .inl b) :
    ∃ q : T.Walk a b, q.map (attachP2InlHom T v) = w.copy ha hb := by
  induction w generalizing a with
  | nil => subst ha; cases Sum.inl.inj hb; exact ⟨.nil, rfl⟩
  | @cons _ y₁ _ hadj w ih =>
    subst ha; rcases y₁ with c | j
    · obtain ⟨q, hq⟩ :=
        ih (fun u hu ↦ hw u (Walk.support_cons hadj w ▸ List.mem_cons_of_mem _ hu)) rfl hb
      subst hb
      exact ⟨.cons ((attachP2_adj_inl_inl T v _ _).mp hadj) q, congrArg (Walk.cons hadj) hq⟩
    · exfalso; have hj := hw (.inr j)
        (Walk.support_cons hadj w ▸ List.mem_cons_of_mem _ w.start_mem_support); simp at hj

private lemma attachP2_isPath_inl_inl_mem_range {v a b : V}
    {q : (attachP2 T v).Walk (.inl a) (.inl b)} (hq : q.IsPath) :
    ∀ z ∈ q.support, z ∈ Set.range Sum.inl := by
  have h1 : (.inr 1 : V ⊕ Fin 2) ∉ q.support := fun hm ↦ by
    obtain ⟨i, hi0, hiL, _, hadj1, hadj2⟩ := internal_adj_of_mem_support q hm (by simp) (by simp)
    have hnb : ∀ z : V ⊕ Fin 2, (attachP2 T v).Adj (.inr 1) z → z = .inr 0 := by
      rintro (c | k) h <;> [simp at h; (fin_cases k <;> simp_all)]
    have := hq.getVert_injOn (by simp; omega) (by simp; omega)
      ((hnb _ hadj1).trans (hnb _ hadj2).symm); omega
  have h0 : (.inr 0 : V ⊕ Fin 2) ∉ q.support := fun hm ↦ by
    obtain ⟨i, hi0, hiL, _, hadj1, hadj2⟩ := internal_adj_of_mem_support q hm (by simp) (by simp)
    have hnb : ∀ z ∈ q.support, (attachP2 T v).Adj (.inr 0) z → z = .inl v := by
      rintro (c | k) hz h
      · simp only [attachP2_adj_inr_inl, true_and] at h; rw [h]
      · fin_cases k <;> [simp at h; exact (h1 hz).elim]
    have := hq.getVert_injOn (by simp; omega) (by simp; omega)
      ((hnb _ (q.getVert_mem_support (i - 1)) hadj1).trans
        (hnb _ (q.getVert_mem_support (i + 1)) hadj2).symm); omega
  rintro (c | k) hm <;> [exact ⟨c, rfl⟩; (fin_cases k <;> [exact (h0 hm).elim; exact (h1 hm).elim])]

private lemma isPath_of_map_inl {v a b : V} {q : (attachP2 T v).Walk (.inl a) (.inl b)}
    (hq : q.IsPath) {r : T.Walk a b} (hr : r.map (attachP2InlHom T v) = q) : r.IsPath := by
  have hnd : (r.map (attachP2InlHom T v)).support.Nodup := hr ▸ hq.support_nodup
  rw [Walk.support_map] at hnd
  exact ⟨(hr ▸ hq.isTrail).of_map, List.Nodup.of_map _ hnd⟩

private lemma attachP2_altWalk_inl_inl_iff (B : StandardBipartition T p) (v a b : V)
    (P : ℕ → Prop) :
    (∃ q : (attachP2 T v).Walk (.inl a) (.inl b), q.IsPath ∧ ¬q.Nil ∧ Odd q.length ∧
      (∀ i < q.length, (attachP2Bipartition B v).matching.Adj (q.getVert i) (q.getVert (i + 1)) ↔
        Even i) ∧ P q.length) ↔
      (∃ r : T.Walk a b, r.IsPath ∧ ¬r.Nil ∧ Odd r.length ∧
        (∀ i < r.length, B.matching.Adj (r.getVert i) (r.getVert (i + 1)) ↔ Even i) ∧
        P r.length) := by
  constructor
  · rintro ⟨q, hq, hnil, hodd, halt, hP⟩
    obtain ⟨r, hr⟩ :=
      attachP2_liftWalk_of_all_inl v q (attachP2_isPath_inl_inl_mem_range hq) rfl rfl
    have hlen : r.length = q.length := by simpa using congrArg Walk.length hr
    refine ⟨r, isPath_of_map_inl (by simpa using hq) hr,
      fun hn ↦ hnil (Walk.length_eq_zero_iff.mp (by rw [← hlen]; simp [hn])),
      hlen ▸ hodd, fun i hi ↦ ?_, hlen ▸ hP⟩
    have hstep := halt i (hlen ▸ hi)
    have hget : ∀ k, q.getVert k = .inl (r.getVert k) := fun k ↦ by
      have hk : q.getVert k = (r.map (attachP2InlHom T v)).getVert k := by rw [hr]; rfl
      rw [hk, walk_map_inl_getVert]
    rwa [hget i, hget (i + 1), attachP2Bipartition_matching_adj_inl_inl] at hstep
  · rintro ⟨r, hr, hnil, hodd, halt, hP⟩
    refine ⟨r.map (attachP2InlHom T v), hr.map Sum.inl_injective,
      fun hn ↦ hnil (Walk.length_eq_zero_iff.mp (by simpa using Walk.length_eq_zero_iff.mpr hn)),
      by simpa using hodd, fun i hi ↦ ?_, by simpa using hP⟩
    simp only [Walk.length_map] at hi
    rw [walk_map_inl_getVert, walk_map_inl_getVert, attachP2Bipartition_matching_adj_inl_inl]
    exact halt i hi

theorem attachP2_isAltPath_inl_inl_iff (B : StandardBipartition T p) (v a b : V) :
    IsAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inl a) (.inl b) ↔
      IsAltPath T B.matching a b := by
  rw [isAltPath_def, isAltPath_def]; simpa using attachP2_altWalk_inl_inl_iff B v a b (fun _ ↦ True)

theorem attachP2_isEvenAltPath_inl_inl_iff (B : StandardBipartition T p) (v a b : V) :
    IsEvenAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inl a) (.inl b) ↔
      IsEvenAltPath T B.matching a b := by
  rw [isEvenAltPath_def, isEvenAltPath_def]
  exact attachP2_altWalk_inl_inl_iff B v a b (fun n ↦ Even ((n + 1) / 2))

theorem attachP2_isOddAltPath_inl_inl_iff (B : StandardBipartition T p) (v a b : V) :
    IsOddAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inl a) (.inl b) ↔
      IsOddAltPath T B.matching a b := by
  rw [isOddAltPath_def, isOddAltPath_def]
  exact attachP2_altWalk_inl_inl_iff B v a b (fun n ↦ Odd ((n + 1) / 2))

private lemma attachP2_altWalk_inr_zero_eq (B : StandardBipartition T p) (v : V)
    {z : V ⊕ Fin 2} {q : (attachP2 T v).Walk (.inr 0) z} (hq : q.IsPath) (hnil : ¬q.Nil)
    (halt : ∀ i < q.length,
      (attachP2Bipartition B v).matching.Adj (q.getVert i) (q.getVert (i + 1)) ↔ Even i) :
    q.length = 1 ∧ z = .inr 1 := by
  have hlen_pos : 0 < q.length := Walk.not_nil_iff_lt_length.mp hnil
  have h0M : (attachP2Bipartition B v).matching.Adj (.inr 0) (q.getVert 1) := by
    simpa using (halt 0 hlen_pos).mpr Even.zero
  have hq1 : q.getVert 1 = .inr 1 := by
    rcases h1 : q.getVert 1 with c | k
    · rw [h1] at h0M; exact (not_attachP2Bipartition_matching_adj_inr_inl B v 0 c h0M).elim
    · fin_cases k
      · rw [h1] at h0M; exact ((attachP2 T v).loopless.irrefl _
          ((attachP2Bipartition B v).matching.adj_sub h0M)).elim
      · rfl
  have hlen1 : q.length = 1 := by
    by_contra hne1; have hlen_ge : 2 ≤ q.length := by omega
    have hadj12 : (attachP2 T v).Adj (.inr 1) (q.getVert 2) := by
      rw [← hq1]; exact q.adj_getVert_succ (by omega : 1 < q.length)
    have hq2 : q.getVert 2 = .inr 0 := by
      rcases h2 : q.getVert 2 with c | k
      · rw [h2] at hadj12; simp at hadj12
      · fin_cases k <;> [rfl; (rw [h2] at hadj12; simp at hadj12)]
    have h02 := hq.getVert_injOn (x₁ := 0) (x₂ := 2) (by simp) hlen_ge (by simp [hq2])
    omega
  have hz : q.getVert 1 = z := by have h := Walk.getVert_length q; rwa [hlen1] at h
  exact ⟨hlen1, hz.symm.trans hq1⟩

theorem attachP2_isOddAltPath_inr_zero_iff (B : StandardBipartition T p) (v : V)
    (z : V ⊕ Fin 2) :
    IsOddAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inr 0) z ↔ z = .inr 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isOddAltPath_of_matching_adj
    (attachP2Bipartition_matching_adj_inr_zero_one B v)⟩
  rw [isOddAltPath_def] at h; obtain ⟨q, hq, hnil, _, halt, _⟩ := h
  exact (attachP2_altWalk_inr_zero_eq B v hq hnil halt).2

theorem not_attachP2_isEvenAltPath_inr_zero (B : StandardBipartition T p) (v : V)
    (z : V ⊕ Fin 2) :
    ¬IsEvenAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inr 0) z := by
  rw [isEvenAltPath_def]; rintro ⟨q, hq, hnil, _, halt, heven⟩
  rw [(attachP2_altWalk_inr_zero_eq B v hq hnil halt).1] at heven; simp at heven

theorem attachP2_isAltPath_inr_zero_iff (B : StandardBipartition T p) (v : V)
    (z : V ⊕ Fin 2) :
    IsAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inr 0) z ↔ z = .inr 1 := by
  rw [isAltPath_iff_isEvenAltPath_or_isOddAltPath, attachP2_isOddAltPath_inr_zero_iff]
  simp [not_attachP2_isEvenAltPath_inr_zero]

private lemma attachP2_altWalk_inr_one_inl_iff (B : StandardBipartition T p) (v a : V)
    (P : ℕ → Prop) :
    (∃ q : (attachP2 T v).Walk (.inr 1) (.inl a), q.IsPath ∧ ¬q.Nil ∧ Odd q.length ∧
      (∀ i < q.length, (attachP2Bipartition B v).matching.Adj (q.getVert i) (q.getVert (i + 1)) ↔
        Even i) ∧ P q.length) ↔
      (∃ r : T.Walk v a, r.IsPath ∧ ¬r.Nil ∧ Odd r.length ∧
        (∀ i < r.length, B.matching.Adj (r.getVert i) (r.getVert (i + 1)) ↔ Even i) ∧
        P (r.length + 2)) := by
  constructor
  · rintro ⟨q, hq, _, hodd, halt, hP⟩
    cases q with
    | @cons _ y₁ _ h01 q₁ =>
      have hy1 : y₁ = .inr 0 := by
        rcases y₁ with c | k
        · simp at h01
        · fin_cases k <;> [rfl; simp at h01]
      subst hy1
      cases q₁ with
      | @cons _ y₂ _ h12 q₂ =>
        have hy2 : y₂ = .inl v := by
          rcases y₂ with c | k
          · simp only [attachP2_adj_inr_inl, true_and] at h12; rw [h12]
          · fin_cases k <;> [simp at h12; (have hnod := hq.support_nodup; simp at hnod)]
        subst hy2
        have hq₂ : q₂.IsPath := hq.of_cons.of_cons
        obtain ⟨r, hr⟩ :=
          attachP2_liftWalk_of_all_inl v q₂ (attachP2_isPath_inl_inl_mem_range hq₂) rfl rfl
        have hlen_q₂ : r.length = q₂.length := by simpa using congrArg Walk.length hr
        have hlen_q : (Walk.cons h01 (Walk.cons h12 q₂)).length = r.length + 2 := by
          simp [hlen_q₂]
        have hodd_r : Odd r.length := by rw [hlen_q] at hodd; simpa [Nat.odd_add] using hodd
        have hnil_r : ¬r.Nil := fun h ↦ by
          rw [Walk.length_eq_zero_iff.mpr h] at hodd_r; simp at hodd_r
        refine ⟨r, isPath_of_map_inl (by simpa using hq₂) hr, hnil_r, hodd_r, fun i hi ↦ ?_,
          hlen_q ▸ hP⟩
        have hstep := halt (i + 2) (by rw [hlen_q]; omega)
        have hget : ∀ k, q₂.getVert k = .inl (r.getVert k) := fun k ↦ by
          have hk : q₂.getVert k = (r.map (attachP2InlHom T v)).getVert k := by rw [hr]; rfl
          rw [hk, walk_map_inl_getVert]
        have hc : ∀ k, (Walk.cons h01 (Walk.cons h12 q₂)).getVert (k + 2) = q₂.getVert k :=
          fun _ ↦ rfl
        rw [hc i, show i + 2 + 1 = i + 1 + 2 by omega, hc (i + 1), hget i, hget (i + 1),
          attachP2Bipartition_matching_adj_inl_inl] at hstep
        simpa [Nat.even_add] using hstep
  · rintro ⟨r, hr, hnil, hodd, halt, hP⟩
    let q₂ := r.map (attachP2InlHom T v)
    have hnot0 : (.inr 0 : V ⊕ Fin 2) ∉ q₂.support := by simp [q₂, Walk.support_map]
    let q₁ : (attachP2 T v).Walk (.inr 0) (.inl a) :=
      Walk.cons ((attachP2_adj_inr_inl T v 0 v).mpr ⟨rfl, rfl⟩) q₂
    have hq₁ : q₁.IsPath := (Walk.cons_isPath_iff _ q₂).mpr ⟨hr.map Sum.inl_injective, hnot0⟩
    have hnot1 : (.inr 1 : V ⊕ Fin 2) ∉ q₁.support := by simp [q₁, q₂, Walk.support_map]
    let q : (attachP2 T v).Walk (.inr 1) (.inl a) :=
      Walk.cons ((attachP2_adj_inr_inr T v 1 0).mpr (Or.inr ⟨rfl, rfl⟩)) q₁
    have hlen_q : q.length = r.length + 2 := by simp [q, q₁, q₂]
    refine ⟨q, (Walk.cons_isPath_iff _ q₁).mpr ⟨hq₁, hnot1⟩, Walk.not_nil_cons,
      hlen_q ▸ by simpa [Nat.odd_add] using hodd, fun i hi ↦ ?_, hlen_q ▸ hP⟩
    rcases i with _ | _ | k
    · simp [q]
    · simp [q, q₁, q₂]
    · simp only [q, q₁, q₂, Walk.length_cons, Walk.length_map] at hi
      have hk : k < r.length := by omega
      change (attachP2Bipartition B v).matching.Adj (q₂.getVert k) (q₂.getVert (k + 1)) ↔
        Even (k + 2)
      simp only [q₂, walk_map_inl_getVert, attachP2Bipartition_matching_adj_inl_inl, Nat.even_add,
        even_two, iff_true]
      exact halt k hk

theorem attachP2_isAltPath_inr_one_inl_iff (B : StandardBipartition T p) (v a : V) :
    IsAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inr 1) (.inl a) ↔
      IsAltPath T B.matching v a := by
  rw [isAltPath_def, isAltPath_def]
  simpa using attachP2_altWalk_inr_one_inl_iff B v a (fun _ ↦ True)

theorem attachP2_isOddAltPath_inr_one_inl_iff (B : StandardBipartition T p) (v a : V) :
    IsOddAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inr 1) (.inl a) ↔
      IsEvenAltPath T B.matching v a := by
  rw [isOddAltPath_def, isEvenAltPath_def]
  simpa [show ∀ m, (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by intro m; omega, Nat.odd_add] using
    attachP2_altWalk_inr_one_inl_iff B v a (fun n ↦ Odd ((n + 1) / 2))

theorem attachP2_isEvenAltPath_inr_one_inl_iff (B : StandardBipartition T p) (v a : V) :
    IsEvenAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inr 1) (.inl a) ↔
      IsOddAltPath T B.matching v a := by
  rw [isEvenAltPath_def, isOddAltPath_def]
  simpa [show ∀ m, (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by intro m; omega, Nat.even_add] using
    attachP2_altWalk_inr_one_inl_iff B v a (fun n ↦ Even ((n + 1) / 2))

end AlternatingAttachP2

section DiffValAttachP2
variable {V : Type*} [Fintype V] {p : ℕ} {T : SimpleGraph V}

theorem diffVal_attachP2_inr_zero (hT : T.IsTree) (B : StandardBipartition T p) (v : V) :
    diffVal (attachP2 T v) (attachP2Bipartition B v).matching (.inr 0) = -1 := by
  classical
  have hT_hat := attachP2_isTree hT v
  rw [isAcyclic_diffVal_eq_sum hT_hat.isAcyclic, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [not_attachP2_isEvenAltPath_inr_zero, attachP2_isOddAltPath_inr_zero_iff]

theorem diffVal_attachP2_inr_one (hT : T.IsTree) (B : StandardBipartition T p) (v : V) :
    diffVal (attachP2 T v) (attachP2Bipartition B v).matching (.inr 1) =
      -(1 + diffVal T B.matching v) := by
  classical
  have hT_hat := attachP2_isTree hT v
  rw [isAcyclic_diffVal_eq_sum hT_hat.isAcyclic, isAcyclic_diffVal_eq_sum hT.isAcyclic,
    Fintype.sum_sum_type, Fin.sum_univ_two]
  have ho : IsOddAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inr 1) (.inr 0) :=
    isOddAltPath_of_matching_adj (attachP2Bipartition_matching_adj_inr_one_zero B v)
  have he : ¬IsEvenAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inr 1) (.inr 0) :=
    fun h ↦ isTree_not_isEvenAltPath_and_isOddAltPath hT_hat _ _ _ ⟨h, ho⟩
  have hsum : (∑ a : V, if IsEvenAltPath (attachP2 T v) (attachP2Bipartition B v).matching
      (.inr 1) (.inl a) then (1 : ℤ) else if IsOddAltPath (attachP2 T v)
      (attachP2Bipartition B v).matching (.inr 1) (.inl a) then -1 else 0) =
      -(∑ a : V, if IsEvenAltPath T B.matching v a then (1 : ℤ)
        else if IsOddAltPath T B.matching v a then -1 else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [attachP2_isEvenAltPath_inr_one_inl_iff, attachP2_isOddAltPath_inr_one_inl_iff]
    by_cases h1 : IsEvenAltPath T B.matching v a <;> by_cases h2 : IsOddAltPath T B.matching v a
    · exact (isTree_not_isEvenAltPath_and_isOddAltPath hT B.matching v a ⟨h1, h2⟩).elim
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp only [ho, he, ↓reduceIte, not_isEvenAltPath_self, not_isOddAltPath_self, hsum]
  ring

theorem diffVal_attachP2_inl (hT : T.IsTree) (B : StandardBipartition T p) (v a : V)
    [Decidable (IsOddAltPath T B.matching v a)] [Decidable (IsEvenAltPath T B.matching v a)] :
    diffVal (attachP2 T v) (attachP2Bipartition B v).matching (.inl a) =
      diffVal T B.matching a +
        (if IsOddAltPath T B.matching v a then 1
         else if IsEvenAltPath T B.matching v a then -1 else 0) := by
  classical
  have hT_hat := attachP2_isTree hT v
  rw [isAcyclic_diffVal_eq_sum hT_hat.isAcyclic, isAcyclic_diffVal_eq_sum hT.isAcyclic,
    Fintype.sum_sum_type, Fin.sum_univ_two]
  have hsum : (∑ b : V, if IsEvenAltPath (attachP2 T v) (attachP2Bipartition B v).matching
      (.inl a) (.inl b) then (1 : ℤ) else if IsOddAltPath (attachP2 T v)
      (attachP2Bipartition B v).matching (.inl a) (.inl b) then -1 else 0) =
      ∑ b : V, if IsEvenAltPath T B.matching a b then (1 : ℤ)
        else if IsOddAltPath T B.matching a b then -1 else 0 :=
    Finset.sum_congr rfl fun b _ ↦ by
      simp [attachP2_isEvenAltPath_inl_inl_iff, attachP2_isOddAltPath_inl_inl_iff]
  have h0 : (if IsEvenAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inl a) (.inr 0)
      then (1 : ℤ) else if IsOddAltPath (attachP2 T v) (attachP2Bipartition B v).matching
      (.inl a) (.inr 0) then -1 else 0) = 0 := by
    rw [isEvenAltPath_comm, isOddAltPath_comm]
    simp [not_attachP2_isEvenAltPath_inr_zero, attachP2_isOddAltPath_inr_zero_iff]
  have h1 : (if IsEvenAltPath (attachP2 T v) (attachP2Bipartition B v).matching (.inl a) (.inr 1)
      then (1 : ℤ) else if IsOddAltPath (attachP2 T v) (attachP2Bipartition B v).matching
      (.inl a) (.inr 1) then -1 else 0) =
      if IsOddAltPath T B.matching v a then 1
      else if IsEvenAltPath T B.matching v a then -1 else 0 := by
    rw [isEvenAltPath_comm, isOddAltPath_comm,
      attachP2_isEvenAltPath_inr_one_inl_iff, attachP2_isOddAltPath_inr_one_inl_iff]
    by_cases ho : IsOddAltPath T B.matching v a <;>
      by_cases he : IsEvenAltPath T B.matching v a <;> simp [ho, he]
  rw [hsum, h0, h1, zero_add]

end DiffValAttachP2

end AttachP2Calculus

/-! ### 3. Block Structure of `qBipartiteLaplacian` under `attachP2` (`lem: add at l`) -/

section AddAtL

private lemma replicateCol_mul_replicateRow {R : Type*} [CommRing R] {m n : ℕ}
    (u : Fin m → R) (v : Fin n → R) :
    Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) v = Matrix.vecMulVec u v := by
  ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec]

theorem qBipartiteLaplacian_attachP2_l_cast_cast {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k i j : Fin p) :
    qBipartiteLaplacian (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q
      i.castSucc j.castSucc =
      qBipartiteLaplacian T B q i j +
        q ^ 2 * (qSignedDegVec T B q (B.l k) i * (Pi.single k (1 : R) : Fin p → R) j) := by
  have := Finite.of_equiv _ B.equiv
  let T_hat := attachP2 T (B.l k); let B_hat := attachP2Bipartition B (B.l k)
  have hT_hat := attachP2_isTree hT (B.l k)
  have hri : (T_hat.neighborSet (B_hat.r i.castSucc)).ncard = (T.neighborSet (B.r i)).ncard := by
    rw [attachP2Bipartition_r_castSucc]
    exact ncard_attachP2_neighborSet_inl_of_ne T (B.l k) (B.r_ne_l i k)
  have hlj : qDeg q (T_hat.neighborSet (B_hat.l j.castSucc)).ncard =
      qDeg q (T.neighborSet (B.l j)).ncard + if j = k then q ^ 2 else 0 := by
    by_cases hjk : j = k
    · subst hjk; simp [T_hat, B_hat, ncard_attachP2_neighborSet_inl_self, qDeg_succ]
    · simp [T_hat, B_hat, hjk, ncard_attachP2_neighborSet_inl_of_ne T (B.l k)
        (fun h ↦ hjk (B.l_injective h))]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      have hodd : IsOddAltPath T B.matching (B.l i) (B.r i) :=
        isOddAltPath_of_matching_adj ((B.matching_adj_l_r i i).mpr rfl)
      rw [qBipartiteLaplacian_apply_diag, qBipartiteLaplacian_apply_diag, hri, hlj,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        qSignedDegVec_apply_of_mem_l_odd T B q (B.l_mem_range_l i) hodd,
        Pi.single_eq_same]; ring
    · rw [qBipartiteLaplacian_apply_diag, qBipartiteLaplacian_apply_diag, hri, hlj,
        ite_eq_right_iff.mpr (fun h ↦ (hik h).elim), add_zero, Pi.single_eq_of_ne hik,
        mul_zero, mul_zero, add_zero]
  · have hij_cast : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_inj.mp h)
    have hodd_iff : IsOddAltPath T_hat B_hat.matching (B_hat.r i.castSucc) (B_hat.l j.castSucc) ↔
        IsOddAltPath T B.matching (B.r i) (B.l j) := by
      rw [attachP2Bipartition_r_castSucc, attachP2Bipartition_l_castSucc,
        attachP2_isOddAltPath_inl_inl_iff]
    have hev_iff : IsEvenAltPath T_hat B_hat.matching (B_hat.r i.castSucc) (B_hat.l j.castSucc) ↔
        IsEvenAltPath T B.matching (B.r i) (B.l j) := by
      rw [attachP2Bipartition_r_castSucc, attachP2Bipartition_l_castSucc,
        attachP2_isEvenAltPath_inl_inl_iff]
    by_cases ho : IsOddAltPath T B.matching (B.r i) (B.l j)
    · rw [qBipartiteLaplacian_apply_of_odd T_hat B_hat q hij_cast (hodd_iff.mpr ho),
        qBipartiteLaplacian_apply_of_odd T B q hij ho, hri, hlj]
      by_cases hjk : j = k
      · subst hjk
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Pi.single_eq_same, mul_one,
          qSignedDegVec_apply_of_mem_l_odd T B q (B.l_mem_range_l j)
            ((isOddAltPath_comm T B.matching _ _).mp ho)]
        ring
      · simp [hjk]
    · by_cases he : IsEvenAltPath T B.matching (B.r i) (B.l j)
      · rw [isAcyclic_qBipartiteLaplacian_apply_of_even hT_hat.isAcyclic B_hat q hij_cast
            (hev_iff.mpr he), isAcyclic_qBipartiteLaplacian_apply_of_even hT.isAcyclic B q hij he,
          hri, hlj]
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Pi.single_eq_same, mul_one,
            isAcyclic_qSignedDegVec_apply_of_mem_l_even hT.isAcyclic B q (B.l_mem_range_l j)
              ((isEvenAltPath_comm T B.matching _ _).mp he)]
          ring
        · simp [hjk]
      · have hnalt : ¬IsAltPath T B.matching (B.r i) (B.l j) := fun h ↦
          (isEvenAltPath_or_isOddAltPath_of_isAltPath h).elim he ho
        have hnalt_hat :
            ¬IsAltPath T_hat B_hat.matching (B_hat.r i.castSucc) (B_hat.l j.castSucc) :=
          fun h ↦ by
            rw [attachP2Bipartition_r_castSucc, attachP2Bipartition_l_castSucc,
              attachP2_isAltPath_inl_inl_iff] at h
            exact hnalt h
        have hzero :
            q ^ 2 * (qSignedDegVec T B q (B.l k) i * (Pi.single k (1 : R) : Fin p → R) j) = 0 := by
          by_cases hjk : j = k
          · subst hjk
            rw [qSignedDegVec_apply_of_mem_l_not_alt T B q (B.l_mem_range_l j)
              (fun h ↦ hnalt h.symm), zero_mul, mul_zero]
          · simp [hjk]
        rw [hzero, add_zero]
        by_cases hadj : T.Adj (B.r i) (B.l j)
        · exact (qBipartiteLaplacian_apply_of_adj_ne T_hat B_hat q hij_cast hnalt_hat
            (by simpa [T_hat, B_hat] using hadj)).trans
            (qBipartiteLaplacian_apply_of_adj_ne T B q hij hnalt hadj).symm
        · exact (qBipartiteLaplacian_apply_of_else T_hat B_hat q hij_cast hnalt_hat
            (by simpa [T_hat, B_hat] using hadj)).trans
            (qBipartiteLaplacian_apply_of_else T B q hij hnalt hadj).symm

theorem qBipartiteLaplacian_attachP2_l_cast_last {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k i : Fin p) :
    qBipartiteLaplacian (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q
      i.castSucc (Fin.last p) = -qSignedDegVec T B q (B.l k) i := by
  let T_hat := attachP2 T (B.l k); let B_hat := attachP2Bipartition B (B.l k)
  have hT_hat := attachP2_isTree hT (B.l k)
  have hne : i.castSucc ≠ Fin.last p := Fin.castSucc_ne_last i
  have hri : (T_hat.neighborSet (B_hat.r i.castSucc)).ncard = (T.neighborSet (B.r i)).ncard := by
    rw [attachP2Bipartition_r_castSucc]
    exact ncard_attachP2_neighborSet_inl_of_ne T (B.l k) (B.r_ne_l i k)
  have hll : (T_hat.neighborSet (B_hat.l (Fin.last p))).ncard = 1 := by
    rw [attachP2Bipartition_l_last_of_mem_l B (B.l_mem_range_l k)]
    exact ncard_attachP2_neighborSet_inr_one T (B.l k)
  have hodd_iff : IsOddAltPath T_hat B_hat.matching (B_hat.r i.castSucc) (B_hat.l (Fin.last p)) ↔
      IsEvenAltPath T B.matching (B.l k) (B.r i) := by
    rw [attachP2Bipartition_r_castSucc, attachP2Bipartition_l_last_of_mem_l B (B.l_mem_range_l k),
      isOddAltPath_comm, attachP2_isOddAltPath_inr_one_inl_iff]
  have hev_iff : IsEvenAltPath T_hat B_hat.matching (B_hat.r i.castSucc) (B_hat.l (Fin.last p)) ↔
      IsOddAltPath T B.matching (B.l k) (B.r i) := by
    rw [attachP2Bipartition_r_castSucc, attachP2Bipartition_l_last_of_mem_l B (B.l_mem_range_l k),
      isEvenAltPath_comm, attachP2_isEvenAltPath_inr_one_inl_iff]
  by_cases ho : IsOddAltPath T B.matching (B.l k) (B.r i)
  · rw [isAcyclic_qBipartiteLaplacian_apply_of_even hT_hat.isAcyclic B_hat q hne (hev_iff.mpr ho),
      hri, hll, qDeg_of_one, mul_one,
      qSignedDegVec_apply_of_mem_l_odd T B q (B.l_mem_range_l k) ho]
  · by_cases he : IsEvenAltPath T B.matching (B.l k) (B.r i)
    · rw [qBipartiteLaplacian_apply_of_odd T_hat B_hat q hne (hodd_iff.mpr he), hri, hll,
        qDeg_of_one, mul_one,
        isAcyclic_qSignedDegVec_apply_of_mem_l_even hT.isAcyclic B q (B.l_mem_range_l k) he,
        neg_neg]
    · have hnalt : ¬IsAltPath T B.matching (B.l k) (B.r i) := fun h ↦
        (isEvenAltPath_or_isOddAltPath_of_isAltPath h).elim he ho
      have hnalt_hat : ¬IsAltPath T_hat B_hat.matching (B_hat.r i.castSucc)
          (B_hat.l (Fin.last p)) := fun h ↦ by
        rw [attachP2Bipartition_r_castSucc,
          attachP2Bipartition_l_last_of_mem_l B (B.l_mem_range_l k),
          isAltPath_comm, attachP2_isAltPath_inr_one_inl_iff] at h
        exact hnalt h
      have hnadj_hat : ¬T_hat.Adj (B_hat.r i.castSucc) (B_hat.l (Fin.last p)) := by
        rw [attachP2Bipartition_r_castSucc,
          attachP2Bipartition_l_last_of_mem_l B (B.l_mem_range_l k)]
        simp [T_hat]
      rw [qBipartiteLaplacian_apply_of_else T_hat B_hat q hne hnalt_hat hnadj_hat,
        qSignedDegVec_apply_of_mem_l_not_alt T B q (B.l_mem_range_l k) hnalt, neg_zero]

theorem qBipartiteLaplacian_attachP2_l_last_cast {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (B : StandardBipartition T p) (q : R) (k j : Fin p) :
    qBipartiteLaplacian (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q
      (Fin.last p) j.castSucc = -q ^ 2 * (Pi.single k (1 : R) : Fin p → R) j := by
  let T_hat := attachP2 T (B.l k); let B_hat := attachP2Bipartition B (B.l k)
  have hne : Fin.last p ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  have hnalt : ¬IsAltPath T_hat B_hat.matching (B_hat.r (Fin.last p)) (B_hat.l j.castSucc) := by
    rw [attachP2Bipartition_r_last_of_mem_l B (B.l_mem_range_l k),
      attachP2Bipartition_l_castSucc, attachP2_isAltPath_inr_zero_iff]
    simp
  by_cases hjk : j = k
  · subst hjk
    have hadj : T_hat.Adj (B_hat.r (Fin.last p)) (B_hat.l j.castSucc) := by
      rw [attachP2Bipartition_r_last_of_mem_l B (B.l_mem_range_l j),
        attachP2Bipartition_l_castSucc]; simp [T_hat]
    rw [qBipartiteLaplacian_apply_of_adj_ne T_hat B_hat q hne hnalt hadj,
      Pi.single_eq_same, mul_one]
  · have hnadj : ¬T_hat.Adj (B_hat.r (Fin.last p)) (B_hat.l j.castSucc) := by
      rw [attachP2Bipartition_r_last_of_mem_l B (B.l_mem_range_l k),
        attachP2Bipartition_l_castSucc]; simp [T_hat, B.l_inj, hjk]
    rw [qBipartiteLaplacian_apply_of_else T_hat B_hat q hne hnalt hnadj,
      Pi.single_eq_of_ne hjk, mul_zero]

theorem qBipartiteLaplacian_attachP2_l_last_last {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (B : StandardBipartition T p) (q : R) (k : Fin p) :
    qBipartiteLaplacian (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q
      (Fin.last p) (Fin.last p) = 1 := by
  rw [qBipartiteLaplacian_apply_diag,
    attachP2Bipartition_r_last_of_mem_l B (B.l_mem_range_l k),
    attachP2Bipartition_l_last_of_mem_l B (B.l_mem_range_l k),
    ncard_attachP2_neighborSet_inr_zero, ncard_attachP2_neighborSet_inr_one, qDeg_def, qDeg_of_one]
  ring

/-- **Block structure (`lem: add at l` (a))**: attaching a $P_2$ at `B.l k` produces the
rank-one bordered update of `qBipartiteLaplacian T B q`. -/
theorem qBipartiteLaplacian_attachP2_l {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    (qBipartiteLaplacian (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q).submatrix
        finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (qBipartiteLaplacian T B q +
          q ^ 2 • Matrix.vecMulVec (qSignedDegVec T B q (B.l k)) (Pi.single k 1))
        (Matrix.replicateCol (Fin 1) (-qSignedDegVec T B q (B.l k)))
        (Matrix.replicateRow (Fin 1) (-q ^ 2 • Pi.single k 1))
        1 := by
  ext (i | i) (j | j)
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁,
      Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact qBipartiteLaplacian_attachP2_l_cast_cast hT B q k i j
  · fin_cases j
    simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply, Pi.neg_apply]
    change qBipartiteLaplacian _ _ q i.castSucc (Fin.last p) = _
    exact qBipartiteLaplacian_attachP2_l_cast_last hT B q k i
  · fin_cases i
    simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul]
    change qBipartiteLaplacian _ _ q (Fin.last p) j.castSucc = _
    exact qBipartiteLaplacian_attachP2_l_last_cast B q k j
  · fin_cases i; fin_cases j
    simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply_eq]
    change qBipartiteLaplacian _ _ q (Fin.last p) (Fin.last p) = 1
    exact qBipartiteLaplacian_attachP2_l_last_last B q k

/-- **Block structure (`lem: add at l` (b))**: attaching a $P_2$ at `B.r k` produces the
transposed rank-one bordered update of `qBipartiteLaplacian T B q`. -/
theorem qBipartiteLaplacian_attachP2_r {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    (qBipartiteLaplacian (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)) q).submatrix
        finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (qBipartiteLaplacian T B q +
          q ^ 2 • Matrix.vecMulVec (Pi.single k 1) (qSignedDegVec T B q (B.r k)))
        (Matrix.replicateCol (Fin 1) (-q ^ 2 • Pi.single k 1))
        (Matrix.replicateRow (Fin 1) (-qSignedDegVec T B q (B.r k)))
        1 := by
  have h := congrArg Matrix.transpose (qBipartiteLaplacian_attachP2_l hT B.swap q k)
  rw [Matrix.transpose_submatrix, ← qBipartiteLaplacian_swap, attachP2Bipartition_swap,
    StandardBipartition.swap_swap, StandardBipartition.swap_l,
    Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_smul,
    qBipartiteLaplacian_swap, Matrix.transpose_transpose] at h
  have h0 : (Matrix.vecMulVec (qSignedDegVec T B.swap q (B.r k)) (Pi.single k (1 : R)))ᵀ =
      Matrix.vecMulVec (Pi.single k (1 : R)) (qSignedDegVec T B q (B.r k)) := by
    ext i j; simp [Matrix.vecMulVec, mul_comm]
  have h1 : (Matrix.replicateCol (Fin 1) (-qSignedDegVec T B.swap q (B.r k)))ᵀ =
      Matrix.replicateRow (Fin 1) (-qSignedDegVec T B q (B.r k)) := by ext i j; simp
  have h2 : (Matrix.replicateRow (Fin 1) (-q ^ 2 • (Pi.single k (1 : R) : Fin p → R)))ᵀ =
      Matrix.replicateCol (Fin 1) (-q ^ 2 • (Pi.single k (1 : R) : Fin p → R)) := by ext i j; simp
  have h3 : (1 : Matrix (Fin 1) (Fin 1) R)ᵀ = 1 := Matrix.transpose_one
  rwa [h0, h1, h2, h3] at h

end AddAtL

/-! ### 4. Sum of `qSignedDegVec` (`lem: sum of mu`) -/

section SumOfMu

private theorem sum_qSignedDegVec_attachP2_inl_of_mem_l {V R : Type*} [CommRing R]
    {p : ℕ} {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R)
    (v : V) {u : V} (hu : u ∈ Set.range B.l)
    [Decidable (IsOddAltPath T B.matching v u)] [Decidable (IsEvenAltPath T B.matching v u)] :
    ∑ i : Fin (p + 1), qSignedDegVec (attachP2 T v) (attachP2Bipartition B v) q (.inl u) i =
      (∑ i : Fin p, qSignedDegVec T B q u i) +
        (if IsOddAltPath T B.matching v u then (q ^ 2 - 1 : R)
         else if IsEvenAltPath T B.matching v u then (1 - q ^ 2 : R) else 0) := by
  have := Finite.of_equiv _ B.equiv
  classical
  let T_hat := attachP2 T v; let B_hat := attachP2Bipartition B v
  have hu_hat : (.inl u : V ⊕ Fin 2) ∈ Set.range B_hat.l := by
    obtain ⟨k, rfl⟩ := hu; exact ⟨k.castSucc, by simp [B_hat]⟩
  rw [Fin.sum_univ_castSucc]
  rcases B.mem_or_mem v with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hcast : ∀ i : Fin p, qSignedDegVec T_hat B_hat q (.inl u) i.castSucc =
        qSignedDegVec T B q u i := fun i ↦ by
      rw [qSignedDegVec_apply_of_mem_l T_hat B_hat q hu_hat i.castSucc,
        qSignedDegVec_apply_of_mem_l T B q hu i, attachP2Bipartition_r_castSucc,
        ncard_attachP2_neighborSet_inl_of_ne T (B.l k) (B.r_ne_l i k),
        attachP2_isOddAltPath_inl_inl_iff, attachP2_isEvenAltPath_inl_inl_iff]
    have hlast : qSignedDegVec T_hat B_hat q (.inl u) (Fin.last p) = 0 := by
      refine qSignedDegVec_apply_of_mem_l_not_alt T_hat B_hat q hu_hat ?_
      rw [attachP2Bipartition_r_last_of_mem_l B (B.l_mem_range_l k), isAltPath_comm,
        attachP2_isAltPath_inr_zero_iff]; simp
    obtain ⟨m, rfl⟩ := hu
    have hno : ¬IsOddAltPath T B.matching (B.l k) (B.l m) :=
      fun h ↦ B.not_isAltPath_l_l k m h.isAltPath
    have hne : ¬IsEvenAltPath T B.matching (B.l k) (B.l m) :=
      fun h ↦ B.not_isAltPath_l_l k m h.isAltPath
    dsimp only [T_hat, B_hat] at hcast hlast
    simp [hcast, hlast, hno, hne]
  · have hlast : qSignedDegVec T_hat B_hat q (.inl u) (Fin.last p) =
        if IsEvenAltPath T B.matching (B.r k) u then (1 : R)
        else if IsOddAltPath T B.matching (B.r k) u then -1 else 0 := by
      rw [qSignedDegVec_apply_of_mem_l T_hat B_hat q hu_hat (Fin.last p),
        attachP2Bipartition_r_last_of_mem_r B (B.r_mem_range_r k),
        ncard_attachP2_neighborSet_inr_one, qDeg_of_one, isOddAltPath_comm, isEvenAltPath_comm,
        attachP2_isOddAltPath_inr_one_inl_iff, attachP2_isEvenAltPath_inr_one_inl_iff]
      by_cases ho : IsOddAltPath T B.matching (B.r k) u <;>
        by_cases he : IsEvenAltPath T B.matching (B.r k) u <;> simp [ho, he]
    have hcast_ne : ∀ i : Fin p, i ≠ k →
        qSignedDegVec T_hat B_hat q (.inl u) i.castSucc = qSignedDegVec T B q u i := fun i hik ↦ by
      rw [qSignedDegVec_apply_of_mem_l T_hat B_hat q hu_hat i.castSucc,
        qSignedDegVec_apply_of_mem_l T B q hu i, attachP2Bipartition_r_castSucc,
        ncard_attachP2_neighborSet_inl_of_ne T (B.r k) (fun h ↦ hik (B.r_injective h)),
        attachP2_isOddAltPath_inl_inl_iff, attachP2_isEvenAltPath_inl_inl_iff]
    have hcast_eq : qSignedDegVec T_hat B_hat q (.inl u) k.castSucc =
        qSignedDegVec T B q u k +
          (if IsOddAltPath T B.matching (B.r k) u then q ^ 2
           else if IsEvenAltPath T B.matching (B.r k) u then -q ^ 2 else 0) := by
      rw [qSignedDegVec_apply_of_mem_l T_hat B_hat q hu_hat k.castSucc,
        qSignedDegVec_apply_of_mem_l T B q hu k, attachP2Bipartition_r_castSucc,
        ncard_attachP2_neighborSet_inl_self, qDeg_succ, attachP2_isOddAltPath_inl_inl_iff,
        attachP2_isEvenAltPath_inl_inl_iff, isOddAltPath_comm T B.matching u (B.r k),
        isEvenAltPath_comm T B.matching u (B.r k)]
      split_ifs <;> ring
    have hsum_cast : (∑ i : Fin p, qSignedDegVec T_hat B_hat q (.inl u) i.castSucc) =
        (∑ i : Fin p, qSignedDegVec T B q u i) +
          (if IsOddAltPath T B.matching (B.r k) u then q ^ 2
           else if IsEvenAltPath T B.matching (B.r k) u then -q ^ 2 else 0) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
        ← Finset.sum_erase_add Finset.univ (fun i ↦ qSignedDegVec T B q u i) (Finset.mem_univ k),
        Finset.sum_congr rfl (fun i hi ↦ hcast_ne i (Finset.ne_of_mem_erase hi)),
        hcast_eq, add_assoc]
    dsimp only [T_hat, B_hat] at hsum_cast hlast
    rw [hsum_cast, hlast, add_assoc]; congr 1
    by_cases ho : IsOddAltPath T B.matching (B.r k) u
    · have he : ¬IsEvenAltPath T B.matching (B.r k) u :=
        fun h ↦ isTree_not_isEvenAltPath_and_isOddAltPath hT B.matching _ _ ⟨h, ho⟩
      simp [ho, he]; ring
    · by_cases he : IsEvenAltPath T B.matching (B.r k) u
      · simp [ho, he]; ring
      · simp [ho, he]

theorem sum_qSignedDegVec_attachP2_inl {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (v u : V)
    [Decidable (IsOddAltPath T B.matching v u)] [Decidable (IsEvenAltPath T B.matching v u)] :
    ∑ i : Fin (p + 1), qSignedDegVec (attachP2 T v) (attachP2Bipartition B v) q (.inl u) i =
      (∑ i : Fin p, qSignedDegVec T B q u i) +
        (if IsOddAltPath T B.matching v u then (q ^ 2 - 1 : R)
         else if IsEvenAltPath T B.matching v u then (1 - q ^ 2 : R) else 0) := by
  rcases B.mem_or_mem u with hu | hu
  · exact sum_qSignedDegVec_attachP2_inl_of_mem_l hT B q v hu
  · classical
    have hu_swap : u ∈ Set.range B.swap.l := by simpa using hu
    have h := sum_qSignedDegVec_attachP2_inl_of_mem_l hT B.swap q v hu_swap
    simp only [← attachP2Bipartition_swap, qSignedDegVec_swap,
      StandardBipartition.swap_matching] at h
    convert h using 2

/-- **Signed degree vector sum (`lem: sum of mu`)**: for any vertex `u` of a finite tree `T`
with a standard bipartition `B`, the sum of entries of `qSignedDegVec T B q u` equals
`(diffVal T B.matching u + 1) * q ^ 2 - diffVal T B.matching u`. -/
theorem sum_qSignedDegVec {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (u : V) :
    ∑ i : Fin p, qSignedDegVec T B q u i =
      ((diffVal T B.matching u : R) + 1) * q ^ 2 - (diffVal T B.matching u : R) := by
  classical
  induction p generalizing V with
  | zero => exact absurd (B.pos_of_isTree hT) (by omega)
  | succ m ih =>
    cases m with
    | zero =>
      rcases eq_l_or_r_of_one B u with rfl | rfl <;>
        simp [qSignedDegVec_l_of_one, qSignedDegVec_r_of_one,
          diffVal_l_of_one, diffVal_r_of_one, hT]
    | succ n =>
      obtain ⟨S, B', v', e, σ, hT', hiso, u', rfl⟩ :=
        exists_p2_peel_avoiding hT B (by omega : 1 ≤ n + 1) u
      have : Fintype S := Fintype.ofEquiv _ B'.equiv
      let T_hat := attachP2 (T.induce S) v'; let B_hat := attachP2Bipartition B' v'
      have hsum_eq : (∑ i : Fin (n + 2), qSignedDegVec T B q (e (.inl u')) i) =
          ∑ i : Fin (n + 2), qSignedDegVec T_hat B_hat q (.inl u') i := by
        calc
          ∑ i : Fin (n + 2), qSignedDegVec T B q (e (.inl u')) i
              = ∑ i : Fin (n + 2), qSignedDegVec T (B.reindex σ) q (e (.inl u')) i := by
                rw [qSignedDegVec_reindex]
                exact (Equiv.sum_comp σ (fun i ↦ qSignedDegVec T B q (e (.inl u')) i)).symm
          _ = ∑ i : Fin (n + 2), qSignedDegVec T (B_hat.isoMap e) q (e (.inl u')) i := by rw [hiso]
          _ = ∑ i : Fin (n + 2), qSignedDegVec T_hat B_hat q (.inl u') i := by
                dsimp only [T_hat, B_hat]; simp_rw [qSignedDegVec_isoMap]
      have hdiff_eq : diffVal T B.matching (e (.inl u')) =
          diffVal T_hat B_hat.matching (.inl u') := by
        rw [← B.reindex_matching σ, hiso, StandardBipartition.isoMap_matching, diffVal_isoMap]
      rw [hsum_eq, hdiff_eq, sum_qSignedDegVec_attachP2_inl hT' B' q v' u', ih hT' B' u',
        diffVal_attachP2_inl hT' B' v' u']
      by_cases ho : IsOddAltPath (T.induce S) B'.matching v' u'
      · have he : ¬IsEvenAltPath (T.induce S) B'.matching v' u' :=
          fun h ↦ isTree_not_isEvenAltPath_and_isOddAltPath hT' B'.matching _ _ ⟨h, ho⟩
        simp [ho]; ring
      · by_cases he : IsEvenAltPath (T.induce S) B'.matching v' u' <;> simp [ho, he]; ring

/-- At `q = 1`, the entries of `signedDegVec T B R u` always sum to `1`. -/
theorem sum_signedDegVec {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (u : V) :
    ∑ i : Fin p, signedDegVec T B R u i = 1 := by
  have := Fintype.ofEquiv _ B.equiv
  simp only [← qSignedDegVec_one]; rw [sum_qSignedDegVec hT B (1 : R) u]; ring

end SumOfMu

/-! ### 5. Determinant of `qBipartiteLaplacian` -/

section Determinant

/-- **Determinant of the $q$-bipartite Laplacian**: for every finite tree `T` with a standard
bipartition `B`, `(qBipartiteLaplacian T B q).det = 1 - q ^ 2`. -/
theorem det_qBipartiteLaplacian {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) :
    (qBipartiteLaplacian T B q).det = 1 - q ^ 2 := by
  induction p generalizing V with
  | zero => exact absurd (B.pos_of_isTree hT) (by omega)
  | succ m ih =>
    cases m with
    | zero =>
      rw [Matrix.det_eq_elem_of_card_eq_one (Fintype.card_fin 1) 0, qBipartiteLaplacian_of_one B q]
    | succ n =>
      obtain ⟨S, B', v', e, σ, hT', hiso⟩ := exists_p2_peel hT B (by omega : 1 ≤ n + 1)
      let T_hat := attachP2 (T.induce S) v'; let B_hat := attachP2Bipartition B' v'
      have hdet_eq : (qBipartiteLaplacian T B q).det =
          (qBipartiteLaplacian T_hat B_hat q).det := by
        calc
          (qBipartiteLaplacian T B q).det
              = ((qBipartiteLaplacian T B q).reindex σ.symm σ.symm).det :=
                (Matrix.det_reindex_self σ.symm _).symm
          _ = (qBipartiteLaplacian T (B.reindex σ) q).det := by rw [qBipartiteLaplacian_reindex]
          _ = (qBipartiteLaplacian T (B_hat.isoMap e) q).det := by rw [hiso]
          _ = (qBipartiteLaplacian T_hat B_hat q).det := by
                dsimp only [T_hat, B_hat]; rw [qBipartiteLaplacian_isoMap]
      rw [hdet_eq, ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
      dsimp only [T_hat, B_hat]
      rcases B'.mem_or_mem v' with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [qBipartiteLaplacian_attachP2_l hT' B' q k, Matrix.det_fromBlocks_one₂₂,
          replicateCol_mul_replicateRow]
        have hmul : Matrix.vecMulVec (-qSignedDegVec (T.induce S) B' q (B'.l k))
            (-q ^ 2 • Pi.single k (1 : R)) =
            q ^ 2 • Matrix.vecMulVec (qSignedDegVec (T.induce S) B' q (B'.l k))
              (Pi.single k 1) := by ext i j; simp [Matrix.vecMulVec]; ring
        rw [hmul, add_sub_cancel_right]; exact ih hT' B'
      · rw [qBipartiteLaplacian_attachP2_r hT' B' q k, Matrix.det_fromBlocks_one₂₂,
          replicateCol_mul_replicateRow]
        have hmul : Matrix.vecMulVec (-q ^ 2 • Pi.single k (1 : R))
            (-qSignedDegVec (T.induce S) B' q (B'.r k)) =
            q ^ 2 • Matrix.vecMulVec (Pi.single k 1)
              (qSignedDegVec (T.induce S) B' q (B'.r k)) := by
          ext i j; simp [Matrix.vecMulVec]; ring
        rw [hmul, add_sub_cancel_right]; exact ih hT' B'

/-- At `q = 1`, the bipartite Laplacian of any finite tree with a standard bipartition is
singular (`det = 0`). -/
theorem det_bipartiteLaplacian {V R : Type*} [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) :
    (bipartiteLaplacian T B R).det = 0 := by
  rw [bipartiteLaplacian_def, det_qBipartiteLaplacian hT B (1 : R)]; ring

end Determinant

end Papers.arxiv_2309_10320
