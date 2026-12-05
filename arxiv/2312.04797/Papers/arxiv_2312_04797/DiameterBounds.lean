module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Distribution of
   signless Laplacian eigenvalues and graph invariants", arXiv:2312.04797,
   https://arxiv.org/abs/2312.04797, DOI: https://doi.org/10.1016/j.laa.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2312_04797.DiameterExtremal

import PaperLib.LinearAlgebra.Matrix.EquitablePartition
import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Distribution of Signless Laplacian Eigenvalues and Graph Diameter

This module formalizes Section 3.2 of `arXiv:2312.04797` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_04797.longestPathLength_div_two_le_signlessLapEigenvalueCount`,
  `Papers.arxiv_2312_04797.diam_div_two_le_signlessLapEigenvalueCount`:
  lower bounds on $m_G(2, 2n - 2]$ in terms of the longest path length and diameter.
* `Papers.arxiv_2312_04797.signlessLapEigenvalues_le_card_sub_three_of_minDegree`:
  elementary proof of the cited minimum-degree upper bound $q_i(G) \le n - 3$ for
  `G.minDegree + 1 ≤ i < Fintype.card V - 1` (`[Theorem 4]{GH}`).
* `Papers.arxiv_2312_04797.diametralPath_large_external_neighbors_bound`:
  external-neighbor overlap claim along a diametral path.
* `Papers.arxiv_2312_04797.diam_sub_one_le_signlessLapEigenvalueCount`,
  `Papers.arxiv_2312_04797.signlessLapEigenvalueCount_diam_piecewise_ge`:
  lower bounds $m_G[0, n - 2) \ge d - 1$ and the piecewise bound on $m_G[0, n - d + 1)$
  for `3 ≤ G.diam ≤ Fintype.card V - 3`.
  (Tightness, counterexamples, and non-vacuity witnesses live in `DiameterSharpness`.)

## Source correspondence

* `main.tex` lines 485–705 (Section 3.2).
-/

public section

namespace Papers.arxiv_2312_04797

open SimpleGraph Matrix
open scoped Matrix Polynomial Finset

/-! ### 1. Longest Path and Diameter Upper-Interval Bounds -/

/-- For any nonempty finite graph `G`, `longestPathLength G / 2 ≤ m_G(2, 2n - 2]`. -/
theorem longestPathLength_div_two_le_signlessLapEigenvalueCount {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} :
    longestPathLength G / 2 ≤
      G.signlessLapEigenvalueCount (Set.Ioc 2 (2 * (Fintype.card V : ℝ) - 2)) := by
  obtain ⟨u, v, p, hp, hlen⟩ := exists_isPath_length_eq_longestPathLength G
  obtain ⟨H, hHG, ⟨e⟩⟩ := exists_spanning_pathGraph_sum_bot_of_isPath hp
  have h1 : p.length / 2 ≤ (SimpleGraph.pathGraph (p.length + 1)).signlessLapEigenvalueCount
      (Set.Ioi 2) := by
    rw [SimpleGraph.signlessLapEigenvalueCount_pathGraph_Ioi_two]
  have h2 : (SimpleGraph.pathGraph (p.length + 1)).signlessLapEigenvalueCount (Set.Ioi 2) ≤
      H.signlessLapEigenvalueCount (Set.Ioi 2) := by
    rw [e.signlessLapEigenvalueCount_eq, signlessLapEigenvalueCount_sum]
    exact Nat.le_add_right _ _
  have h3 := signlessLapEigenvalueCount_Ioi_mono hHG 2
  rw [G.signlessLapEigenvalueCount_Ioc_two_eq_Ioi_two, ← hlen]
  exact h1.trans (h2.trans h3)

/-- For any connected finite graph `G`, `G.diam / 2 ≤ m_G(2, 2n - 2]`. -/
theorem diam_div_two_le_signlessLapEigenvalueCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.diam / 2 ≤ G.signlessLapEigenvalueCount (Set.Ioc 2 (2 * (Fintype.card V : ℝ) - 2)) := by
  have : Nonempty V := hconn.nonempty
  exact (Nat.div_le_div_right (diam_le_longestPathLength hconn)).trans
    longestPathLength_div_two_le_signlessLapEigenvalueCount

/-! ### 2. Private Spectral, Matrix, and Graph-Embedding Helpers -/

private lemma eig_lt_of_le_count_Ico_zero {V : Type*} [Fintype V] (G : SimpleGraph V) {c : ℝ}
    {m : ℕ} (hm : m < Fintype.card V)
    (hcnt : Fintype.card V - m ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c)) :
    G.signlessLapEigenvalues ⟨m, hm⟩ < c := by
  rw [G.le_signlessLapEigenvalueCount_Ico_zero_iff (by omega)] at hcnt
  convert hcnt.2 using 2; ext; dsimp; omega

private lemma le_count_Ico_zero_of_eig_lt {V : Type*} [Fintype V] (G : SimpleGraph V) {c : ℝ}
    {m k : ℕ} (hm : m < Fintype.card V) (hk : k ≤ Fintype.card V - m)
    (hlt : G.signlessLapEigenvalues ⟨m, hm⟩ < c) :
    k ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c) := by
  have hk' : Fintype.card V - m ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c) := by
    rw [G.le_signlessLapEigenvalueCount_Ico_zero_iff (by omega)]
    exact ⟨Nat.sub_le _ _, by convert hlt using 2; ext; dsimp; omega⟩
  exact hk.trans hk'

private lemma eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card ι)) : hA.eigenvalues₀ k = hB.eigenvalues₀ k := by subst h; rfl

private lemma eigenvalues₀_le_of_countP_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ} {j : ℕ} (hj : j < Fintype.card ι)
    (hcnt : Multiset.countP (fun μ : ℝ ↦ c < μ) A.charpoly.roots ≤ j) :
    hA.eigenvalues₀ ⟨j, hj⟩ ≤ c := by
  classical
  by_contra! hgt
  have hroots : Multiset.countP (fun μ : ℝ ↦ c < μ) A.charpoly.roots =
      #{k : Fin (Fintype.card ι) | c < hA.eigenvalues₀ k} := by
    rw [hA.roots_charpoly_eq_eigenvalues₀, Multiset.countP_map, Finset.card_def,
      Finset.filter_val]; rfl
  have hsub : Finset.image
      (fun k : Fin (j + 1) ↦ (⟨k.val, by omega⟩ : Fin (Fintype.card ι))) Finset.univ ⊆
      Finset.univ.filter (fun k ↦ c < hA.eigenvalues₀ k) := fun k hk ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hgt.trans_le (hA.eigenvalues₀_antitone (by simp [Fin.le_def]; omega))⟩
  have hinj : Function.Injective
      (fun k : Fin (j + 1) ↦ (⟨k.val, by omega⟩ : Fin (Fintype.card ι))) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, ← hroots] at hle
  omega

private lemma countP_gt_replicate_le {m : ℕ} (x c : ℝ) (hx : x ≤ c) :
    Multiset.countP (fun μ : ℝ ↦ c < μ) (Multiset.replicate m x) = 0 := by
  rw [Multiset.countP_eq_zero]; intro y hy; rw [Multiset.mem_replicate] at hy; linarith [hy.2]

private lemma induce_congr_iso {V : Type*} {G : SimpleGraph V} {S T : Set V} (h : S = T) :
    Nonempty (G.induce S ≃g G.induce T) :=
  ⟨{ toEquiv := ⟨fun x ↦ ⟨x.1, h ▸ x.2⟩, fun x ↦ ⟨x.1, h.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
     map_rel_iff' := Iff.rfl }⟩

private lemma induce_union_le_graphGndra {V : Type*}
    {G : SimpleGraph V} {r : ℕ} {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v)
    {A D : Finset V} (hAv : Disjoint A (Finset.univ.map v))
    (hDv : Disjoint D (Finset.univ.map v)) (hAD : Disjoint A D)
    (hA : ∀ x ∈ A, ∀ i : Fin (G.diam + 1), G.Adj x (v i) → r ≤ i.val + 2 ∧ i.val ≤ r)
    (hD : ∀ y ∈ D, ∀ i : Fin (G.diam + 1), G.Adj y (v i) → r ≤ i.val + 1 ∧ i.val ≤ r + 1) :
    let m := G.diam + 1 + A.card + D.card
    let S : Set V := Set.range v ∪ ((A : Set V) ∪ (D : Set V))
    ∃ H : SimpleGraph (Fin m), Nonempty (G.induce S ≃g H) ∧ H ≤ graphGndra m G.diam r A.card := by
  classical
  intro m S; let d := G.diam
  let eA : Fin A.card ≃ {x : V // x ∈ A} := (A.equivFinOfCardEq rfl).symm
  let eD : Fin D.card ≃ {y : V // y ∈ D} := (D.equivFinOfCardEq rfl).symm
  let f : Fin m → V := fun k ↦
    if hk : k.val ≤ d then v ⟨k.val, by omega⟩
    else if hka : k.val < d + 1 + A.card then (eA ⟨k.val - (d + 1), by omega⟩).val
    else (eD ⟨k.val - (d + 1 + A.card), by omega⟩).val
  have hf_mem : ∀ k : Fin m, f k ∈ S := fun k ↦ by
    dsimp only [f, S]; split_ifs
    exacts [Or.inl ⟨⟨k.val, by omega⟩, rfl⟩, Or.inr (Or.inl (eA _).property),
      Or.inr (Or.inr (eD _).property)]
  have hnot_PA : ∀ x ∈ A, ∀ i : Fin (d + 1), v i ≠ x := fun x hx i h ↦
    Finset.disjoint_left.mp hAv hx (h ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hnot_PD : ∀ y ∈ D, ∀ i : Fin (d + 1), v i ≠ y := fun y hy i h ↦
    Finset.disjoint_left.mp hDv hy (h ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hnot_AD : ∀ x ∈ A, ∀ y ∈ D, x ≠ y := fun x hx y hy h ↦
    Finset.disjoint_left.mp hAD hx (h ▸ hy)
  have hf_inj : Function.Injective f := fun p q hpq ↦ by
    by_cases hp : p.val ≤ d <;> by_cases hq : q.val ≤ d
    · simp only [f, hp, hq, ↓reduceDIte] at hpq
      exact Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) (v.injective hpq))
    · by_cases hqa : q.val < d + 1 + A.card <;> simp only [f, hp, hq, hqa, ↓reduceDIte] at hpq
      · exact (hnot_PA _ (eA _).property _ hpq).elim
      · exact (hnot_PD _ (eD _).property _ hpq).elim
    · by_cases hpa : p.val < d + 1 + A.card <;> simp only [f, hp, hpa, hq, ↓reduceDIte] at hpq
      · exact (hnot_PA _ (eA _).property _ hpq.symm).elim
      · exact (hnot_PD _ (eD _).property _ hpq.symm).elim
    · by_cases hpa : p.val < d + 1 + A.card <;> by_cases hqa : q.val < d + 1 + A.card <;>
        simp only [f, hp, hpa, hq, hqa, ↓reduceDIte] at hpq
      · have hs := congrArg Fin.val (eA.injective (Subtype.ext hpq))
        exact Fin.ext (by dsimp at hs; omega)
      · exact (hnot_AD _ (eA _).property _ (eD _).property hpq).elim
      · exact (hnot_AD _ (eA _).property _ (eD _).property hpq.symm).elim
      · have hs := congrArg Fin.val (eD.injective (Subtype.ext hpq))
        exact Fin.ext (by dsimp at hs; omega)
  let _ : Fintype S := Fintype.ofFinset (Finset.univ.map v ∪ A ∪ D) fun x ↦ by simp [S]
  have hcardS : Fintype.card S = m := by
    rw [Fintype.card_of_subtype (Finset.univ.map v ∪ A ∪ D) (fun x ↦ by simp [S]),
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    · exact hAv.symm
    · exact Finset.disjoint_union_left.mpr ⟨hDv.symm, hAD⟩
  let e : Fin m ≃ S := Equiv.ofBijective (fun k ↦ ⟨f k, hf_mem k⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), by rw [Fintype.card_fin, hcardS]⟩)
  let H : SimpleGraph (Fin m) := (G.induce S).map e.symm.toEmbedding
  refine ⟨H, ⟨SimpleGraph.Iso.map e.symm (G.induce S)⟩, fun p q hpq ↦ ?_⟩
  have hgpq : G.Adj (f p) (f q) := by
    rw [SimpleGraph.map_adj] at hpq; obtain ⟨⟨x, _⟩, ⟨y, _⟩, hxy, hxp, hyq⟩ := hpq
    have hxp' : x = f p := congrArg Subtype.val (e.symm_apply_eq.mp hxp)
    have hyq' : y = f q := congrArg Subtype.val (e.symm_apply_eq.mp hyq)
    exact hxp' ▸ hyq' ▸ hxy
  have hcross : ∀ {a b : Fin m}, a.val ≤ d → d + 1 ≤ b.val →
      G.Adj (f a) (f b) → (graphGndra m d r A.card).Adj a b := by
    intro a b ha hb hab
    rw [show f a = v ⟨a.val, by omega⟩ by simp [f, ha]] at hab
    rw [graphGndra_adj_of_le_gt ha hb]
    by_cases hba : b.val < d + 1 + A.card
    · rw [show f b = (eA ⟨b.val - (d + 1), by omega⟩).val by
        simp [f, show ¬b.val ≤ d by omega, hba]] at hab
      obtain ⟨h1, h2⟩ := hA _ (eA _).property _ hab.symm; exact .inl ⟨hba, h1, h2⟩
    · rw [show f b = (eD ⟨b.val - (d + 1 + A.card), by omega⟩).val by
        simp [f, show ¬b.val ≤ d by omega, hba]] at hab
      obtain ⟨h1, h2⟩ := hD _ (eD _).property _ hab.symm; exact .inr ⟨by omega, h1, h2⟩
  by_cases hp : p.val ≤ d <;> by_cases hq : q.val ≤ d
  · have hfp : f p = v ⟨p.val, by omega⟩ := by simp [f, hp]
    have hfq : f q = v ⟨q.val, by omega⟩ := by simp [f, hq]
    rw [hfp, hfq, hv.adj_iff] at hgpq
    exact (graphGndra_adj_of_le_le hp hq).mpr (by dsimp at hgpq; omega)
  · exact hcross hp (by omega) hgpq
  · exact (hcross hq (by omega) hgpq.symm).symm
  · exact (graphGndra_adj_of_gt_gt (by omega) (by omega)).mpr hpq.ne

private lemma induce_union_le_graphGndt {V : Type*}
    {G : SimpleGraph V} {t : ℕ} {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v)
    {C : Finset V} (hCv : Disjoint C (Finset.univ.map v))
    (hC : ∀ x ∈ C, ∀ i : Fin (G.diam + 1), G.Adj x (v i) → t ≤ i.val + 2 ∧ i.val ≤ t) :
    let m := G.diam + 1 + C.card
    let S : Set V := Set.range v ∪ (C : Set V)
    ∃ H : SimpleGraph (Fin m), Nonempty (G.induce S ≃g H) ∧ H ≤ graphGndt m G.diam t := by
  intro m S
  obtain ⟨H₀, ⟨eH₀⟩, hle₀⟩ := induce_union_le_graphGndra hv hCv (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_right _) hC (fun _ hy ↦ (Finset.notMem_empty _ hy).elim)
  let eCast : Fin (G.diam + 1 + C.card + (∅ : Finset V).card) ≃ Fin m := finCongr (by simp [m])
  obtain ⟨eS⟩ := induce_congr_iso (G := G)
    (show S = Set.range v ∪ ((C : Set V) ∪ ((∅ : Finset V) : Set V)) by simp [S])
  let H : SimpleGraph (Fin m) := H₀.map eCast.toEmbedding
  refine ⟨H, ⟨eS.trans (eH₀.trans (SimpleGraph.Iso.map eCast H₀))⟩, fun {u w} huw ↦ ?_⟩
  rw [SimpleGraph.map_adj] at huw; obtain ⟨a, b, hab, rfl, rfl⟩ := huw
  have h1 := hle₀ hab; rw [graphGndt_adj]; rw [graphGndra_adj] at h1
  rcases h1 with h | h | ⟨h1, h2, _, h3, h4⟩ | ⟨h1, h2, _, h3, h4⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩
  · exact .inl h
  · exact .inr (.inl ⟨fun heq ↦ h.1 (eCast.injective heq), h.2.1, h.2.2⟩)
  · exact .inr (.inr (.inl ⟨h1, h2, h3, h4⟩))
  · exact .inr (.inr (.inr ⟨h1, h2, h3, h4⟩))
  · simp at h1; omega
  · simp at h1; omega

private lemma diametralPath_del_gndt_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v)
    {C : Finset V} (hCv : Disjoint C (Finset.univ.map v))
    {t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ G.diam) (hC2 : 2 ≤ C.card)
    (hC : ∀ x ∈ C, ∀ i : Fin (G.diam + 1), G.Adj x (v i) → t ≤ i.val + 2 ∧ i.val ≤ t)
    {j k : ℕ} (hk : G.diam + 1 + C.card + k = Fintype.card V)
    (hj : C.card + 1 ≤ j) (hjm : j < G.diam + 1 + C.card) :
    G.signlessLapEigenvalues ⟨j + k, by omega⟩ < (C.card : ℝ) + 2 + (k : ℝ) := by
  classical
  set m := G.diam + 1 + C.card
  let S : Set V := Set.range v ∪ (C : Set V)
  obtain ⟨H, ⟨eH⟩, hle⟩ := induce_union_le_graphGndt hv hCv hC
  have hcardS : Fintype.card S = m := by rw [Fintype.card_congr eH.toEquiv, Fintype.card_fin]
  have hdel := G.signlessLapEigenvalues_add_le_induce_add S (i := j) (k := k)
    (by rw [hcardS]; exact hk) (by omega)
  have hcnt := signlessLapEigenvalueCount_graphGndt_ge (n := m) (d := G.diam) (t := t)
    ht1 ht2 (by omega)
  have hsub : Fintype.card (Fin m) - (C.card + 1) = G.diam := by simp [m]; omega
  have hce : (m : ℝ) - (G.diam : ℝ) + 1 = (C.card : ℝ) + 2 := by dsimp [m]; push_cast; ring
  have hlt_c := eig_lt_of_le_count_Ico_zero (graphGndt m G.diam t) (c := (C.card : ℝ) + 2)
    (m := C.card + 1) (by simp [m]; omega) (by rw [hsub, ← hce]; exact hcnt)
  have hanti := (graphGndt m G.diam t).signlessLapEigenvalues_antitone
    (show (⟨C.card + 1, by simp [m]; omega⟩ : Fin (Fintype.card (Fin m))) ≤
      ⟨j, by simp [m]; omega⟩ from Fin.mk_le_mk.mpr hj)
  have hmono := SimpleGraph.signlessLapEigenvalues_mono hle ⟨j, by simpa using hjm⟩
  have heq : (G.induce S).signlessLapEigenvalues ⟨j, by omega⟩ = H.signlessLapEigenvalues
      ⟨j, by simpa using hjm⟩ := by rw [eH.signlessLapEigenvalues_eq]; congr 1
  dsimp only [m] at hanti hlt_c
  linarith [hdel, heq, hmono, hanti, hlt_c]

private lemma diametralPath_del_gndt_sub_two_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hd : G.diam ≤ Fintype.card V - 5) (hd3 : 3 ≤ G.diam)
    {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v)
    {C : Finset V} (hCv : Disjoint C (Finset.univ.map v))
    (hCcard : C.card = Fintype.card V - G.diam - 3) {t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ G.diam)
    (hC : ∀ x ∈ C, ∀ i : Fin (G.diam + 1), G.Adj x (v i) → t ≤ i.val + 2 ∧ i.val ≤ t) :
    G.signlessLapEigenvalues ⟨Fintype.card V - G.diam, by omega⟩ <
      (Fintype.card V : ℝ) - (G.diam : ℝ) + 1 := by
  have hlt := diametralPath_del_gndt_lt hv hCv ht1 ht2 (by rw [hCcard]; omega) hC
    (j := Fintype.card V - G.diam - 2) (k := 2) (by rw [hCcard]; omega)
    (by rw [hCcard]; omega) (by rw [hCcard]; omega)
  have hidx : (⟨Fintype.card V - G.diam, by omega⟩ : Fin (Fintype.card V)) =
      ⟨Fintype.card V - G.diam - 2 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
  have hce : (C.card : ℝ) + 2 + ((2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - (G.diam : ℝ) + 1 := by
    rw [hCcard, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hidx, ← hce]; exact hlt

private lemma diametralPath_del_gndra_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v)
    {A D : Finset V} (hAv : Disjoint A (Finset.univ.map v))
    (hDv : Disjoint D (Finset.univ.map v)) (hAD : Disjoint A D) {r : ℕ}
    (hA : ∀ x ∈ A, ∀ i : Fin (G.diam + 1), G.Adj x (v i) → r ≤ i.val + 2 ∧ i.val ≤ r)
    (hD : ∀ y ∈ D, ∀ i : Fin (G.diam + 1), G.Adj y (v i) → r ≤ i.val + 1 ∧ i.val ≤ r + 1)
    {j k : ℕ} (hk : G.diam + 1 + A.card + D.card + k = Fintype.card V)
    (hjm : j < G.diam + 1 + A.card + D.card) :
    G.signlessLapEigenvalues ⟨j + k, by omega⟩ ≤
      (graphGndra (G.diam + 1 + A.card + D.card) G.diam r A.card).signlessLapEigenvalues
        ⟨j, by simpa using hjm⟩ + (k : ℝ) := by
  classical
  set m := G.diam + 1 + A.card + D.card
  let S : Set V := Set.range v ∪ ((A : Set V) ∪ (D : Set V))
  obtain ⟨H, ⟨eH⟩, hle⟩ := induce_union_le_graphGndra hv hAv hDv hAD hA hD
  have hcardS : Fintype.card S = m := by rw [Fintype.card_congr eH.toEquiv, Fintype.card_fin]
  have hdel := G.signlessLapEigenvalues_add_le_induce_add S (i := j) (k := k)
    (by rw [hcardS]; exact hk) (by omega)
  have hmono := SimpleGraph.signlessLapEigenvalues_mono hle ⟨j, by simpa using hjm⟩
  have heq : (G.induce S).signlessLapEigenvalues ⟨j, by omega⟩ = H.signlessLapEigenvalues
      ⟨j, by simpa using hjm⟩ := by rw [eH.signlessLapEigenvalues_eq]; congr 1
  linarith [hdel, heq, hmono]

private lemma diametralPath_del_gndra_sub_three_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v)
    {a₁ a₂ : V} (ha1_v : a₁ ∉ Set.range v) (ha2_v : a₂ ∉ Set.range v) (ha12 : a₁ ≠ a₂)
    {r k : ℕ} (hd3 : 3 ≤ G.diam) (hr1 : 2 ≤ r) (hr2 : r ≤ G.diam + 3)
    (hk : G.diam + 3 + k = Fintype.card V)
    (ha1 : ∀ i : Fin (G.diam + 1), G.Adj a₁ (v i) → r ≤ i.val + 2 ∧ i.val ≤ r)
    (ha2 : ∀ i : Fin (G.diam + 1), G.Adj a₂ (v i) → r ≤ i.val + 1 ∧ i.val ≤ r + 1) :
    G.signlessLapEigenvalues ⟨4 + k, by omega⟩ < 4 + (k : ℝ) := by
  classical
  have hA_v : Disjoint ({a₁} : Finset V) (Finset.univ.map v) :=
    Finset.disjoint_singleton_left.mpr fun hm ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm; exact ha1_v ⟨i, hi⟩
  have hD_v : Disjoint ({a₂} : Finset V) (Finset.univ.map v) :=
    Finset.disjoint_singleton_left.mpr fun hm ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm; exact ha2_v ⟨i, hi⟩
  have hle := diametralPath_del_gndra_le hv hA_v hD_v (Finset.disjoint_singleton.mpr ha12)
    (fun _ hx i h ↦ ha1 i ((Finset.mem_singleton.mp hx) ▸ h))
    (fun _ hy i h ↦ ha2 i ((Finset.mem_singleton.mp hy) ▸ h))
    (j := 4) (k := k) (by simp; omega) (by simp; omega)
  have hlt := signlessLapEigenvalue_four_graphGndra_lt_four (n := G.diam + 3) (t := r)
    (by omega) hr1 hr2
  have hm_eq : G.diam + 1 + ({a₁} : Finset V).card + ({a₂} : Finset V).card = G.diam + 3 := by simp
  have hd_eq : G.diam = G.diam + 3 - 3 := by omega
  let iso : graphGndra (G.diam + 1 + ({a₁} : Finset V).card + ({a₂} : Finset V).card)
      G.diam r ({a₁} : Finset V).card ≃g graphGndra (G.diam + 3) (G.diam + 3 - 3) r 1 :=
    { toEquiv := finCongr hm_eq
      map_rel_iff' := fun {x y} ↦ by simp [graphGndra_adj, ← hd_eq] }
  have heq : (graphGndra (G.diam + 1 + ({a₁} : Finset V).card + ({a₂} : Finset V).card)
      G.diam r ({a₁} : Finset V).card).signlessLapEigenvalues ⟨4, by simp; omega⟩ =
      (graphGndra (G.diam + 3) (G.diam + 3 - 3) r 1).signlessLapEigenvalues
        ⟨4, by simp; omega⟩ := by rw [iso.signlessLapEigenvalues_eq]; congr 1
  linarith [hle, heq, hlt]

private lemma diametralPath_del_gndra_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v)
    {A D : Finset V} (hAv : Disjoint A (Finset.univ.map v))
    (hDv : Disjoint D (Finset.univ.map v)) (hAD : Disjoint A D)
    {r : ℕ} (hr1 : 2 ≤ r) (hr2 : r ≤ G.diam - 1) (ha1 : 1 ≤ A.card) (hd1 : 1 ≤ D.card)
    (hk : G.diam + 1 + A.card + D.card + 2 = Fintype.card V)
    (hA : ∀ x ∈ A, ∀ i : Fin (G.diam + 1), G.Adj x (v i) → r ≤ i.val + 2 ∧ i.val ≤ r)
    (hD : ∀ y ∈ D, ∀ i : Fin (G.diam + 1), G.Adj y (v i) → r ≤ i.val + 1 ∧ i.val ≤ r + 1) :
    G.signlessLapEigenvalues ⟨A.card + D.card + 3, by omega⟩ <
      ((A.card + D.card : ℕ) : ℝ) + 4 := by
  set m := G.diam + 1 + A.card + D.card
  have hle := diametralPath_del_gndra_le hv hAv hDv hAD hA hD
    (j := A.card + D.card + 1) (k := 2) hk (by omega)
  have hcnt := signlessLapEigenvalueCount_graphGndra_ge (n := m) (d := G.diam) (t := r)
    (a := A.card) hr1 hr2 (by dsimp [m]; omega) ha1 (by dsimp [m]; omega)
  have hsub : Fintype.card (Fin m) - (A.card + D.card + 1) = G.diam := by simp [m]; omega
  have hce : (m : ℝ) - (G.diam : ℝ) + 1 = ((A.card + D.card : ℕ) : ℝ) + 2 := by
    dsimp [m]; push_cast; ring
  have hlt := eig_lt_of_le_count_Ico_zero (graphGndra m G.diam r A.card)
    (c := ((A.card + D.card : ℕ) : ℝ) + 2) (m := A.card + D.card + 1) (by simp [m]; omega)
    (by rw [hsub, ← hce]; exact hcnt)
  rw [show (⟨A.card + D.card + 3, by omega⟩ : Fin (Fintype.card V)) =
    ⟨A.card + D.card + 1 + 2, by omega⟩ from Fin.ext rfl]
  dsimp only [m] at hlt; simp only [Nat.cast_ofNat] at hle; push_cast at hlt ⊢
  linarith [hle, hlt]

private lemma diag_submatrix_eq_induce_add_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (v : Fin (d + 1) ↪ V) :
    let S : Set V := Set.range v
    let f : S ↪ V := Function.Embedding.subtype _
    let D : Matrix S S ℝ :=
      Matrix.diagonal fun x : S ↦ ((G.neighborFinset x.1 \ Finset.univ.map v).card : ℝ)
    (G.signlessLapMatrix ℝ).submatrix f f = (G.induce S).signlessLapMatrix ℝ + D := by
  intro S f D; ext x y; by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.submatrix_apply, f, Function.Embedding.coe_subtype,
      signlessLapMatrix_apply_eq, Matrix.add_apply, D, Matrix.diagonal_apply_eq]
    have hin : (G.induce S).degree x = (G.neighborFinset x.1 ∩ Finset.univ.map v).card := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro u hu; simp only [mem_neighborFinset, induce_adj, Finset.mem_inter, Finset.mem_map,
          Finset.mem_univ, true_and] at hu ⊢; exact ⟨hu, u.2⟩
      · intro z hz; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_map,
          Finset.mem_univ, true_and] at hz
        obtain ⟨hadj, i, rfl⟩ := hz; exact ⟨⟨v i, ⟨i, rfl⟩⟩, by simp [hadj], rfl⟩
    have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset x.1) (Finset.univ.map v)
    rw [G.card_neighborFinset_eq_degree, ← hin] at hsplit; exact_mod_cast hsplit.symm
  · simp only [Matrix.submatrix_apply, f, Function.Embedding.coe_subtype, Matrix.add_apply, D,
      Matrix.diagonal_apply_ne _ hxy, add_zero]
    rw [signlessLapMatrix_apply_ne G ℝ (fun h ↦ hxy (Subtype.ext h)),
      signlessLapMatrix_apply_ne (G.induce S) ℝ hxy]; rfl

private lemma diametralPath_weyl_upper_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : Fin (G.diam + 1) ↪ V}
    (hv : IsDiametralPath G v) {j : ℕ} (hj : j < G.diam + 1) {c : ℝ}
    (hW : (Finset.univ.filter fun i : Fin (G.diam + 1) ↦
      c < ((G.neighborFinset (v i) \ Finset.univ.map v).card : ℝ)).card ≤ j) :
    G.signlessLapEigenvalues ⟨Fintype.card V - (G.diam + 1) + j, by
      have : G.diam + 1 ≤ Fintype.card V := by simpa using Fintype.card_le_of_embedding v
      omega⟩ < 4 + c := by
  let S : Set V := Set.range v; let _ : Fintype S := inferInstance
  let f : S ↪ V := Function.Embedding.subtype _
  let eS : Fin (G.diam + 1) ≃ S := Equiv.ofInjective v v.injective
  have hcardS : Fintype.card S = G.diam + 1 := by
    rw [← Fintype.card_fin (G.diam + 1)]; exact Fintype.card_congr eS.symm
  have hle_n : Fintype.card S ≤ Fintype.card V := Fintype.card_le_of_embedding f
  let m : S → ℝ := fun x ↦ ((G.neighborFinset x.1 \ Finset.univ.map v).card : ℝ)
  let D : Matrix S S ℝ := Matrix.diagonal m
  have hQ := G.isHermitian_signlessLapMatrix ℝ
  have hQP := (G.induce S).isHermitian_signlessLapMatrix ℝ
  have hD : D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal m)
  have hsub := diag_submatrix_eq_induce_add_diag G v
  have hjS : j < Fintype.card S := by rw [hcardS]; exact hj
  have h0S : 0 < Fintype.card S := by rw [hcardS]; omega
  have hcauchy := (cauchy_interlacing hQ f ⟨j, hjS⟩).1
  have hcast : (⟨Fintype.card V - Fintype.card S + j, by omega⟩ : Fin (Fintype.card V)) =
      ⟨Fintype.card V - (G.diam + 1) + j, by omega⟩ := Fin.ext (by simp [hcardS])
  rw [hcast, ← G.signlessLapEigenvalues_apply] at hcauchy
  have hweyl := weyl_inequality hQP hD
    (i := (⟨0, h0S⟩ : Fin (Fintype.card S))) (j := ⟨j, hjS⟩) (k := ⟨j, hjS⟩) (zero_add j)
  have hcongr := eigenvalues₀_congr hsub (hQ.submatrix f) (hQP.add hD) ⟨j, hjS⟩
  have hP0 : hQP.eigenvalues₀ ⟨0, h0S⟩ < 4 := by
    rw [← (G.induce S).signlessLapEigenvalues_apply,
      (diametralPathInduceIso hv).symm.signlessLapEigenvalues_eq]
    exact signlessLapEigenvalues_pathGraph_lt_four _
  have hDc : Multiset.countP (fun μ : ℝ ↦ c < μ) D.charpoly.roots ≤ j := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.countP_map,
      ← Finset.card_def, ← Finset.filter_val]
    have hcard_eq : #{x : S | c < m x} = (Finset.univ.filter fun i : Fin (G.diam + 1) ↦
        c < ((G.neighborFinset (v i) \ Finset.univ.map v).card : ℝ)).card := by
      refine Finset.card_bij (fun x _ ↦ eS.symm x) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ eS.symm.injective h) (fun i hi ↦ ?_)
      · rw [Finset.mem_filter] at hx ⊢
        have hxe : v (eS.symm x) = x.1 := congrArg Subtype.val (eS.apply_symm_apply x)
        refine ⟨Finset.mem_univ _, ?_⟩; dsimp only [m] at hx; rw [hxe]; exact hx.2
      · rw [Finset.mem_filter] at hi
        refine ⟨eS i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, eS.symm_apply_apply i⟩
    omega
  have hDj := eigenvalues₀_le_of_countP_roots hD (j := j) hjS hDc
  linarith [hcauchy, hcongr, hweyl, hP0, hDj]

/-! ### 3. Minimum-Degree Bound `[Theorem 4]{GH}` and External-Neighbor Claim -/

/-- Minimum-degree upper bound on signless Laplacian eigenvalues (`[Theorem 4]{GH}`):
for `G.minDegree + 1 ≤ i` and `i + 1 < Fintype.card V`, `q_i(G) ≤ Fintype.card V - 3`. -/
theorem signlessLapEigenvalues_le_card_sub_three_of_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {i : ℕ}
    (hδ : G.minDegree + 1 ≤ i) (hi : i + 1 < Fintype.card V) :
    G.signlessLapEigenvalues ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ (Fintype.card V : ℝ) - 3 := by
  let _ : DecidableEq V := Classical.decEq V
  set n := Fintype.card V; set δ := G.minDegree
  have hδn : δ + 3 ≤ n := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  let S : Finset V := (insert v (G.neighborFinset v))ᶜ
  have hv_not : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  have hScard : S.card = n - 1 - δ := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hv_not,
      G.card_neighborFinset_eq_degree, ← hv]; omega
  set m := n - 1 - δ; have hm2 : 2 ≤ m := by omega
  let G' : SimpleGraph V :=
    { Adj := fun x y ↦ x ≠ y ∧ ¬((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let _ : DecidableRel G'.Adj := Classical.decRel _
  have hGG' : G ≤ G' := fun x y hxy ↦ by
    refine ⟨G.ne_of_adj hxy, ?_⟩; rintro (⟨rfl, hyS⟩ | ⟨rfl, hxS⟩)
    · exact Finset.mem_compl.mp hyS (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hxy))
    · exact Finset.mem_compl.mp hxS
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hxy.symm))
  have hvS : v ∉ S := fun h ↦ Finset.mem_compl.mp h (Finset.mem_insert_self v _)
  have hdeg_v : G'.degree v = δ := by
    rw [show δ = G.minDegree from rfl, ← G'.card_neighborFinset_eq_degree, hv,
      ← G.card_neighborFinset_eq_degree]
    congr 1; ext y
    simp only [mem_neighborFinset]
    refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun hy ↦ ⟨G.ne_of_adj hy, ?_⟩⟩
    · by_contra hna
      apply h; left; refine ⟨rfl, Finset.mem_compl.mpr ?_⟩
      simp only [Finset.mem_insert, mem_neighborFinset, not_or]
      exact ⟨hne.symm, hna⟩
    · rintro (⟨_, hyS⟩ | ⟨_, hvS'⟩)
      · exact Finset.mem_compl.mp hyS
          (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hy))
      · exact hvS hvS'
  have hdeg_S : ∀ x ∈ S, G'.degree x = n - 2 := fun x hx ↦ by
    have hxv : x ≠ v := fun h ↦ hvS (h ▸ hx)
    have hns : G'.neighborFinset x = (Finset.univ.erase x).erase v := by
      ext y; simp only [mem_neighborFinset, G', Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨hxy, h⟩ ↦ ⟨fun hy ↦ h (Or.inr ⟨hy, hx⟩), hxy.symm⟩,
        fun ⟨hyv, hyx⟩ ↦ ⟨hyx.symm, by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exacts [hxv rfl, hyv rfl]⟩⟩
    rw [← G'.card_neighborFinset_eq_degree, hns,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    change Fintype.card V - 1 - 1 = Fintype.card V - 2; omega
  let p : Fin 2 → ℕ := ![1, m]; let d : Fin 2 → ℝ := ![(δ : ℝ), (n : ℝ) - 2]
  let c : Fin 2 → ℝ := ![0, 1]
  let eS : Fin m ≃ {x : V // x ∈ S} := (S.equivFinOfCardEq hScard).symm
  let T : Set V := {x : V | x = v ∨ x ∈ S}; let _ : Fintype T := inferInstance
  have hTcard : Fintype.card T = 1 + m := by
    rw [Fintype.card_of_subtype (insert v S) (fun x ↦ by simp [T]),
      Finset.card_insert_of_notMem hvS, hScard, Nat.add_comm]
  let g : (Σ k : Fin 2, Fin (p k)) → T := fun
    | ⟨0, _⟩ => ⟨v, Or.inl rfl⟩
    | ⟨1, j⟩ => ⟨(eS j).val, Or.inr (eS j).property⟩
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    rcases a with ⟨i₁, x⟩; rcases b with ⟨i₂, y⟩
    fin_cases i₁ <;> fin_cases i₂ <;> simp only [g, Subtype.mk.injEq] at hab
    · have hx0 := x.isLt; have hy0 := y.isLt; simp [p] at hx0 hy0
      exact congrArg (Sigma.mk 0) (Fin.ext (by omega))
    · exact (hvS (hab ▸ (eS y).property)).elim
    · exact (hvS (hab.symm ▸ (eS x).property)).elim
    · exact congrArg (Sigma.mk 1) (eS.injective (Subtype.ext hab))
  have hcard_p : Fintype.card (Σ k : Fin 2, Fin (p k)) = 1 + m := by
    simp [Fintype.card_sigma, Fin.sum_univ_two, p]
  let eT : (Σ k : Fin 2, Fin (p k)) ≃ T := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [hcard_p, hTcard]⟩)
  let f : (Σ k : Fin 2, Fin (p k)) ↪ V := eT.toEmbedding.trans (Function.Embedding.subtype _)
  have hf0 : ∀ x : Fin (p 0), f ⟨0, x⟩ = v := fun _ ↦ rfl
  have hf1 : ∀ x : Fin (p 1), f ⟨1, x⟩ = (eS x).val := fun _ ↦ rfl
  let M := shiftedBlockEquitableMatrix p d c 0
  have hsub : (G'.signlessLapMatrix ℝ).submatrix f f = M := by
    ext u w; by_cases huw : u = w
    · subst huw
      simp only [Matrix.submatrix_apply, signlessLapMatrix_apply_eq, M,
        shiftedBlockEquitableMatrix_apply, ↓reduceIte]
      rcases u with ⟨k, j⟩; fin_cases k
      · change (G'.degree (f ⟨0, j⟩) : ℝ) = d 0; rw [hf0, hdeg_v]; rfl
      · change (G'.degree (f ⟨1, j⟩) : ℝ) = d 1
        rw [hf1, hdeg_S _ (eS j).property, Nat.cast_sub (by omega : 2 ≤ n)]; rfl
    · have hne : f u ≠ f w := fun h ↦ huw (f.injective h)
      simp only [Matrix.submatrix_apply, signlessLapMatrix_apply_ne G' ℝ hne, M,
        shiftedBlockEquitableMatrix_apply, huw, ↓reduceIte]
      rcases u with ⟨k₁, x⟩; rcases w with ⟨k₂, y⟩; fin_cases k₁ <;> fin_cases k₂
      · exfalso; apply huw; have hx0 := x.isLt; have hy0 := y.isLt; simp [p] at hx0 hy0
        exact congrArg (Sigma.mk 0) (Fin.ext (by omega))
      · have hyS : f ⟨1, y⟩ ∈ S := (eS y).property
        change (if G'.Adj (f ⟨0, x⟩) (f ⟨1, y⟩) then (1 : ℝ) else 0) = 0; rw [hf0]; simp [G', hyS]
      · have hxS : f ⟨1, x⟩ ∈ S := (eS x).property
        change (if G'.Adj (f ⟨1, x⟩) (f ⟨0, y⟩) then (1 : ℝ) else 0) = 0; rw [hf0]; simp [G', hxS]
      · have hxv : f ⟨1, x⟩ ≠ v := fun h ↦ hvS (h ▸ (eS x).property)
        have hyv : f ⟨1, y⟩ ≠ v := fun h ↦ hvS (h ▸ (eS y).property)
        have hxy : x ≠ y := fun h ↦ huw (by subst h; rfl)
        change (if G'.Adj (f ⟨1, x⟩) (f ⟨1, y⟩) then (1 : ℝ) else 0) = c 1
        simp [G', hxy, hxv, hyv, c]
  have hM : M.IsHermitian := isHermitian_shiftedBlockEquitableMatrix p d c
    (by simp : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm)
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 - (δ : ℝ) := by
    rw [show m = n - 1 - δ by rfl, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hQ_eq : shiftedBlockEquitableQuotient p d c 0 =
      Matrix.diagonal ![(δ : ℝ), 2 * (n : ℝ) - 4 - (δ : ℝ)] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [shiftedBlockEquitableQuotient_apply, p, d, c, Nat.cast_sub (by omega : 1 ≤ m),
        hm_cast]
    ring
  have hM_roots : M.charpoly.roots =
      {(δ : ℝ), 2 * (n : ℝ) - 4 - (δ : ℝ)} + Multiset.replicate (m - 1) ((n : ℝ) - 3) := by
    rw [roots_charpoly_shiftedBlockEquitableMatrix p (fun k ↦ by fin_cases k <;> simp [p]; omega)
      d c 0, Fin.sum_univ_two, hQ_eq, Matrix.charpoly_diagonal, Fin.prod_univ_two,
      Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [p, d, c]; ring_nf
  have hcnt_M : Multiset.countP (fun μ : ℝ ↦ (n : ℝ) - 3 < μ) M.charpoly.roots ≤ 1 := by
    rw [hM_roots, Multiset.countP_add, countP_gt_replicate_le _ _ le_rfl, add_zero,
      show ({(δ : ℝ), 2 * (n : ℝ) - 4 - (δ : ℝ)} : Multiset ℝ) =
        (δ : ℝ) ::ₘ (2 * (n : ℝ) - 4 - (δ : ℝ)) ::ₘ 0 from rfl,
      Multiset.countP_cons_of_neg _ (by
        have : (δ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hδn
        linarith),
      Multiset.countP_cons, Multiset.countP_zero]
    split_ifs <;> omega
  have hM1 : hM.eigenvalues₀ ⟨1, by rw [hcard_p]; omega⟩ ≤ (n : ℝ) - 3 :=
    eigenvalues₀_le_of_countP_roots hM (j := 1) (by rw [hcard_p]; omega) hcnt_M
  have hcauchy := (cauchy_interlacing (G'.isHermitian_signlessLapMatrix ℝ) f
    ⟨1, by rw [hcard_p]; omega⟩).1
  have hcard_f : Fintype.card (Σ k : Fin 2, Fin (p k)) = n - δ := by rw [hcard_p]; omega
  have hcast : (⟨n - Fintype.card (Σ k : Fin 2, Fin (p k)) + 1, by
      have := Fintype.card_le_of_embedding f; omega⟩ : Fin n) =
      ⟨δ + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hcast, ← G'.signlessLapEigenvalues_apply] at hcauchy
  have hcongr := eigenvalues₀_congr hsub ((G'.isHermitian_signlessLapMatrix ℝ).submatrix f) hM
    ⟨1, by rw [hcard_p]; omega⟩
  have hanti : G.signlessLapEigenvalues ⟨i, Nat.lt_of_succ_lt hi⟩ ≤
      G.signlessLapEigenvalues ⟨δ + 1, by omega⟩ :=
    G.signlessLapEigenvalues_antitone (Fin.mk_le_mk.mpr hδ)
  have hmono := SimpleGraph.signlessLapEigenvalues_mono hGG' ⟨δ + 1, by omega⟩
  exact hanti.trans (hmono.trans (hcauchy.trans (hcongr ▸ hM1)))

/-- Claim in `\label{diameter-x}` (`L585–587`): on a diametral path `v` with `G.diam + 4 ≤ |V|`,
if at least two path vertices have `≥ |V| - G.diam - 2` external neighbors, then the extremal such
path indices `α = W.min' _` and `β = W.max' _` satisfy `β.val - α.val ≤ 2` and share at least
`|V| - G.diam - 3` external neighbors. -/
theorem diametralPath_large_external_neighbors_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v) (hdn : G.diam + 4 ≤ Fintype.card V)
    (hW : 2 ≤ (Finset.univ.filter fun i : Fin (G.diam + 1) ↦
      Fintype.card V - G.diam - 2 ≤ (G.neighborFinset (v i) \ Finset.univ.map v).card).card) :
    let W := Finset.univ.filter fun i : Fin (G.diam + 1) ↦
      Fintype.card V - G.diam - 2 ≤ (G.neighborFinset (v i) \ Finset.univ.map v).card
    ∃ (hWne : W.Nonempty),
      W.min' hWne < W.max' hWne ∧
      (W.max' hWne).val - (W.min' hWne).val ≤ 2 ∧
      Fintype.card V - G.diam - 3 ≤
        ((G.neighborFinset (v (W.min' hWne)) \ Finset.univ.map v) ∩
          (G.neighborFinset (v (W.max' hWne)) \ Finset.univ.map v)).card := by
  intro W; change 2 ≤ W.card at hW
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hWne, ?_, ?_⟩
  · refine lt_of_le_of_ne (W.min'_le _ (W.max'_mem hWne)) fun heq ↦ ?_
    have hsub : W ⊆ {W.min' hWne} := fun x hx ↦ Finset.mem_singleton.mpr
      (le_antisymm (heq ▸ W.le_max' x hx) (W.min'_le x hx))
    have hcard1 := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le; omega
  · have hα := (Finset.mem_filter.mp (W.min'_mem hWne)).2
    have hβ := (Finset.mem_filter.mp (W.max'_mem hWne)).2
    obtain ⟨_, hinter⟩ := hv.external_neighbors_inter_bound hconn hdn hα hβ
    have hle : (W.min' hWne).val ≤ (W.max' hWne).val := W.min'_le _ (W.max'_mem hWne)
    exact ⟨by omega, hinter⟩

/-! ### 4. Main Diameter Theorem `\label{diameter-x}` -/

/-- First part of Theorem `\label{diameter-x}`: for every connected finite graph `G`,
`G.diam - 1 ≤ G.signlessLapEigenvalueCount (Set.Ico 0 (Fintype.card V - 2))`. -/
theorem diam_sub_one_le_signlessLapEigenvalueCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.diam - 1 ≤ G.signlessLapEigenvalueCount (Set.Ico 0 ((Fintype.card V : ℝ) - 2)) := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel _
  have : Nonempty V := hconn.nonempty
  by_cases hd1 : G.diam ≤ 1
  · simp [Nat.sub_eq_zero_of_le hd1]
  · by_cases hd2 : G.diam = 2
    · obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := G)
      rw [hd2] at huv
      have hne : u ≠ v := fun h ↦ by subst h; simp at huv
      have hnoadj : ¬G.Adj u v := fun h ↦ by rw [G.dist_eq_one_iff_adj.mpr h] at huv; omega
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
      rw [huv] at hp
      have hn3 : 3 ≤ Fintype.card V := by
        cases p with
        | nil => simp at hp
        | cons ha p1 =>
          cases p1 with
          | nil => simp at hp
          | cons hb p2 =>
            cases p2 with
            | cons _ _ => simp at hp
            | nil =>
              rename_i a
              have hwa : u ≠ a := G.ne_of_adj ha; have hab : a ≠ v := G.ne_of_adj hb
              have hsub : ({u, a, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
              have hca : ({u, a, v} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rintro (rfl | rfl); exacts [hwa rfl, hne rfl]
              omega
      have hle : G ≤ (⊤ : SimpleGraph V).deleteEdges {s(u, v)} := fun x y hxy ↦ by
        simp only [deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨G.ne_of_adj hxy, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [hnoadj hxy, hnoadj hxy.symm]
      have hanti := signlessLapEigenvalueCount_Ico_zero_anti hle ((Fintype.card V : ℝ) - 2)
      rw [SimpleGraph.signlessLapEigenvalueCount_top_deleteEdges_singleton_Ico_zero_card_sub_two
        hne hn3] at hanti
      omega
    · have hd3 : 3 ≤ G.diam := by omega
      obtain ⟨v, _, _, hmin, hdeg, _⟩ := exists_diametral_path hconn
      have hdv : G.diam + 1 ≤ Fintype.card V := by simpa using Fintype.card_le_of_embedding v
      have hGH := signlessLapEigenvalues_le_card_sub_three_of_minDegree (G := G)
        (i := Fintype.card V - G.diam + 1) (Nat.succ_le_succ (hmin.trans hdeg)) (by omega)
      have hlt : G.signlessLapEigenvalues ⟨Fintype.card V - (G.diam - 1), by omega⟩ <
          (Fintype.card V : ℝ) - 2 := by
        rw [show (⟨Fintype.card V - (G.diam - 1), by omega⟩ : Fin (Fintype.card V)) =
          ⟨Fintype.card V - G.diam + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        linarith [hGH]
      exact (G.le_signlessLapEigenvalueCount_Ico_zero_iff (by omega)).mpr ⟨by omega, hlt⟩

private lemma case_one_diam_sub_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hd : G.diam = Fintype.card V - 3) (hd3 : 3 ≤ G.diam) :
    G.signlessLapEigenvalues ⟨4, by omega⟩ < 4 := by
  classical
  set n := Fintype.card V; have hn6 : 6 ≤ n := by omega
  obtain ⟨v, hv⟩ := exists_isDiametralPath hconn
  have hcomp_card : (Finset.univ.map v)ᶜ.card = 2 := by simp [Finset.card_compl]; omega
  obtain ⟨u, z, huz, hext⟩ := Finset.card_eq_two.mp hcomp_card
  have hext_disj : Disjoint ({u, z} : Finset V) (Finset.univ.map v) := by
    rw [← hext]; exact disjoint_compl_left
  have hnotP : ∀ x ∈ ({u, z} : Finset V), x ∉ Set.range v := fun x hx ⟨i, hi⟩ ↦
    Finset.disjoint_left.mp hext_disj hx (hi ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have h_via_gndt : ∀ t : ℕ, 2 ≤ t → t ≤ G.diam →
      (∀ x ∈ ({u, z} : Finset V), ∀ i : Fin (G.diam + 1),
        G.Adj x (v i) → t ≤ i.val + 2 ∧ i.val ≤ t) →
      G.signlessLapEigenvalues ⟨4, by omega⟩ < 4 := fun t ht1 ht2 hC ↦ by
    have hlt := diametralPath_del_gndt_lt hv hext_disj ht1 ht2
      (by rw [Finset.card_pair huz]) hC (j := 4) (k := 0)
      (by rw [Finset.card_pair huz]; omega) (by rw [Finset.card_pair huz]; omega)
      (by rw [Finset.card_pair huz]; omega)
    have hc : (({u, z} : Finset V).card : ℝ) = 2 := by exact_mod_cast Finset.card_pair huz
    rw [show (⟨4, by omega⟩ : Fin (Fintype.card V)) = ⟨4 + 0, by omega⟩ from rfl]
    simp only [Nat.cast_zero] at hlt; linarith [hlt, hc]
  have h_via_gndra : ∀ (a₁ a₂ : V) (r : ℕ), a₁ ≠ a₂ → ({a₁, a₂} : Finset V) = {u, z} →
      2 ≤ r → r ≤ G.diam + 3 →
      (∀ i : Fin (G.diam + 1), G.Adj a₁ (v i) → r ≤ i.val + 2 ∧ i.val ≤ r) →
      (∀ i : Fin (G.diam + 1), G.Adj a₂ (v i) → r ≤ i.val + 1 ∧ i.val ≤ r + 1) →
      G.signlessLapEigenvalues ⟨4, by omega⟩ < 4 := by
    intro a₁ a₂ r ha12 hset hr1 hr2 ha1 ha2
    have hlt := diametralPath_del_gndra_sub_three_lt hv
      (hnotP a₁ (hset ▸ by simp)) (hnotP a₂ (hset ▸ by simp)) ha12 hd3 hr1 hr2 (k := 0)
      (by omega) ha1 ha2
    rw [show (⟨4, by omega⟩ : Fin (Fintype.card V)) = ⟨4 + 0, by omega⟩ from rfl]
    simp only [Nat.cast_zero] at hlt; linarith [hlt]
  by_cases hadj : G.Adj u z
  · let Su := Finset.univ.filter fun i : Fin (G.diam + 1) ↦ G.Adj u (v i)
    let Sz := Finset.univ.filter fun i : Fin (G.diam + 1) ↦ G.Adj z (v i)
    by_cases hSu : Su.Nonempty
    · by_cases hSz : Sz.Nonempty
      · have hwlog : ∀ (a b : V) (hab : a ≠ b) (hset : ({a, b} : Finset V) = {u, z}),
            G.Adj a b →
            let Sa := Finset.univ.filter fun i : Fin (G.diam + 1) ↦ G.Adj a (v i)
            let Sb := Finset.univ.filter fun i : Fin (G.diam + 1) ↦ G.Adj b (v i)
            ∀ (hSa : Sa.Nonempty) (hSb : Sb.Nonempty),
            (Sa.min' hSa).val ≤ (Sb.min' hSb).val →
            G.signlessLapEigenvalues ⟨4, by omega⟩ < 4 := by
          intro a b hab hset hadj_ab Sa Sb hSa hSb hmin_le
          set m₁ := (Sa.min' hSa).val; set M₁ := (Sa.max' hSa).val
          set m₂ := (Sb.min' hSb).val; set M₂ := (Sb.max' hSb).val
          have hm1_adj : G.Adj a (v (Sa.min' hSa)) := (Finset.mem_filter.mp (Sa.min'_mem hSa)).2
          have hM1_adj : G.Adj a (v (Sa.max' hSa)) := (Finset.mem_filter.mp (Sa.max'_mem hSa)).2
          have hm2_adj : G.Adj b (v (Sb.min' hSb)) := (Finset.mem_filter.mp (Sb.min'_mem hSb)).2
          have hM2_adj : G.Adj b (v (Sb.max' hSb)) := (Finset.mem_filter.mp (Sb.max'_mem hSb)).2
          have hM1_le : M₁ ≤ m₁ + 2 := by
            have hd_a := hv.natAbs_sub_le_two_of_adj hconn hm1_adj hM1_adj
            have : m₁ ≤ M₁ := Sa.min'_le _ (Sa.max'_mem hSa); omega
          have hM2_le : M₂ ≤ m₂ + 2 := by
            have hd_b := hv.natAbs_sub_le_two_of_adj hconn hm2_adj hM2_adj
            have : m₂ ≤ M₂ := Sb.min'_le _ (Sb.max'_mem hSb); omega
          have hM2_m1 : M₂ ≤ m₁ + 3 := by
            have htri1 := hconn.dist_triangle
              (u := v (Sa.min' hSa)) (v := a) (w := v (Sb.max' hSb))
            have htri2 := hconn.dist_triangle (u := a) (v := b) (w := v (Sb.max' hSb))
            rw [(isDiametralPath_iff G v).mp hv (Sa.min' hSa) (Sb.max' hSb),
              SimpleGraph.dist_eq_one_iff_adj.mpr hm1_adj.symm] at htri1
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj_ab,
              SimpleGraph.dist_eq_one_iff_adj.mpr hM2_adj] at htri2
            omega
          by_cases hM2_2 : M₂ ≤ m₁ + 2
          · refine h_via_gndt (min G.diam (max 2 (m₁ + 2))) (by omega) (Nat.min_le_left _ _)
              fun x hx i hxi ↦ ?_
            rw [← hset, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · have := Sa.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
              have := Sa.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩); omega
            · have := Sb.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
              have := Sb.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩); omega
          · have hr2 : m₁ + 2 ≤ G.diam + 3 := by have := (Sb.max' hSb).isLt; omega
            refine h_via_gndra a b (m₁ + 2) hab hset (by omega) hr2 (fun i hi ↦ ?_) (fun i hi ↦ ?_)
            · have := Sa.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
              have := Sa.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩); omega
            · have := Sb.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
              have := Sb.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩); omega
        by_cases hm_le : (Su.min' hSu).val ≤ (Sz.min' hSz).val
        · exact hwlog u z huz rfl hadj hSu hSz hm_le
        · dsimp only [Su, Sz] at hm_le
          exact hwlog z u huz.symm (Finset.pair_comm z u) hadj.symm hSz hSu (by omega)
      · obtain ⟨r, hr1, hr2, hrw⟩ := hv.exists_neighbor_window hconn (by omega) u
        refine h_via_gndt r hr1 hr2 fun x hx i hxi ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hrw i hxi
        · exact (hSz ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩).elim
    · obtain ⟨s, hs1, hs2, hsw⟩ := hv.exists_neighbor_window hconn (by omega) z
      refine h_via_gndt s hs1 hs2 fun x hx i hxi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hSu ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩).elim
      · exact hsw i hxi
  · obtain ⟨ru, hru1, hru2, hru⟩ := hv.exists_neighbor_window hconn (by omega) u
    obtain ⟨rz, hrz1, hrz2, hrz⟩ := hv.exists_neighbor_window hconn (by omega) z
    have h_noadj : ∀ (a b : V) (r s : ℕ), a ≠ b → ({a, b} : Finset V) = {u, z} →
        ¬G.Adj a b → 2 ≤ r → r ≤ G.diam → 2 ≤ s → s ≤ G.diam → r ≤ s →
        (∀ i : Fin (G.diam + 1), G.Adj a (v i) → r ≤ i.val + 2 ∧ i.val ≤ r) →
        (∀ i : Fin (G.diam + 1), G.Adj b (v i) → s ≤ i.val + 2 ∧ i.val ≤ s) →
        G.signlessLapEigenvalues ⟨4, by omega⟩ < 4 := by
      intro a b r s hab hset hnab hr1 hr2 hs1 hs2 hrs ha hb
      by_cases hsr : s = r
      · subst s
        refine h_via_gndt r hr1 hr2 fun x hx i hxi ↦ ?_
        rw [← hset, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact ha i hxi; exact hb i hxi]
      · by_cases hsr1 : s = r + 1
        · subst hsr1
          exact h_via_gndra a b r hab hset hr1 (by omega) ha
            (fun i hi ↦ by obtain ⟨h1, h2⟩ := hb i hi; omega)
        · have hrs2 : r + 2 ≤ s := by omega
          let idx (k : Fin n) : ℕ :=
            if k.val < r - 1 then k.val else if k.val ≤ s then k.val - 1 else k.val - 2
          let π : Fin n → V := fun k ↦
            if k.val = r - 1 then a else if k.val = s + 1 then b else
              v ⟨idx k, by dsimp [idx]; split_ifs <;> omega⟩
          have hπ1 {k : Fin n} (h : k.val = r - 1) : π k = a := by
            dsimp only [π]; simp only [h, ↓reduceIte]
          have hπ3 {k : Fin n} (h : k.val = s + 1) : π k = b := by
            have hne : s + 1 ≠ r - 1 := by omega
            dsimp only [π]; simp only [hne, h, ↓reduceIte]
          have hπv {k : Fin n} (h1 : k.val ≠ r - 1) (h2 : k.val ≠ s + 1) :
              π k = v ⟨idx k, by dsimp [idx]; split_ifs <;> omega⟩ := by
            dsimp only [π]; simp only [h1, h2, ↓reduceIte]
          have hna : ∀ i : Fin (G.diam + 1), v i ≠ a := fun i h ↦
            hnotP a (hset ▸ by simp) ⟨i, h⟩
          have hnb : ∀ i : Fin (G.diam + 1), v i ≠ b := fun i h ↦
            hnotP b (hset ▸ by simp) ⟨i, h⟩
          have hπ_inj : Function.Injective π := fun x y hxy ↦ by
            wlog hlt : x.val ≤ y.val generalizing x y
            · exact (this y x hxy.symm (by omega)).symm
            by_cases hx1 : x.val = r - 1
            · rw [hπ1 hx1] at hxy
              by_cases hy1 : y.val = r - 1
              · exact Fin.ext (by omega)
              · by_cases hy3 : y.val = s + 1
                · rw [hπ3 hy3] at hxy; exact (hab hxy).elim
                · rw [hπv hy1 hy3] at hxy; exact (hna _ hxy.symm).elim
            · by_cases hx3 : x.val = s + 1
              · rw [hπ3 hx3] at hxy
                by_cases hy3 : y.val = s + 1
                · exact Fin.ext (by omega)
                · rw [hπv (by omega) hy3] at hxy; exact (hnb _ hxy.symm).elim
              · rw [hπv hx1 hx3] at hxy
                by_cases hy1 : y.val = r - 1
                · rw [hπ1 hy1] at hxy; exact (hna _ hxy).elim
                · by_cases hy3 : y.val = s + 1
                  · rw [hπ3 hy3] at hxy; exact (hnb _ hxy).elim
                  · rw [hπv hy1 hy3] at hxy
                    have hidx := congrArg Fin.val (v.injective hxy)
                    dsimp only [idx] at hidx; split_ifs at hidx <;> exact Fin.ext (by omega)
          let eπ : Fin n ≃ V := Equiv.ofBijective π
            ((Fintype.bijective_iff_injective_and_card π).mpr ⟨hπ_inj, Fintype.card_fin n⟩)
          let G' : SimpleGraph (Fin n) := G.comap eπ
          have heG' : G ≃g G' := { toEquiv := eπ.symm, map_rel_iff' := by simp [G'] }
          let c₁ : Fin n := ⟨r - 2, by omega⟩; let c₂ : Fin n := ⟨r, by omega⟩
          let c₃ : Fin n := ⟨r - 1, by omega⟩; let c₄ : Fin n := ⟨r + 1, by omega⟩
          let c₅ : Fin n := ⟨s - 1, by omega⟩; let c₆ : Fin n := ⟨s + 1, by omega⟩
          let c₇ : Fin n := ⟨s, by omega⟩; let c₈ : Fin n := ⟨s + 2, by omega⟩
          let S_ch : Finset (Sym2 (Fin n)) := {s(c₁, c₂), s(c₃, c₄), s(c₅, c₆), s(c₇, c₈)}
          have hScard : S_ch.card ≤ 4 :=
            (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
            (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
            (Finset.card_insert_le _ _).trans <| by simp
          have hadj_a {i : ℕ} (hi : i < G.diam + 1) (h : G.Adj a (v ⟨i, hi⟩)) :
              r ≤ i + 2 ∧ i ≤ r := by simpa using ha ⟨i, hi⟩ h
          have hadj_b {i : ℕ} (hi : i < G.diam + 1) (h : G.Adj b (v ⟨i, hi⟩)) :
              s ≤ i + 2 ∧ i ≤ s := by simpa using hb ⟨i, hi⟩ h
          have hadj_v {i j : ℕ} (hi : i < G.diam + 1) (hj : j < G.diam + 1)
              (h : G.Adj (v ⟨i, hi⟩) (v ⟨j, hj⟩)) : Int.natAbs ((i : ℤ) - j) = 1 := by
            simpa [hv.adj_iff] using h
          have hG'_del : G'.deleteEdges (S_ch : Set (Sym2 (Fin n))) ≤ SimpleGraph.pathGraph n := by
            intro x y hxy; rw [SimpleGraph.deleteEdges_adj] at hxy
            obtain ⟨hadj_xy, hnot⟩ := hxy; change G.Adj (π x) (π y) at hadj_xy
            have hlt_impl : ∀ {p q : Fin n}, p.val < q.val → G.Adj (π p) (π q) →
                s(p, q) ∉ (S_ch : Set (Sym2 (Fin n))) → p.val + 1 = q.val := by
              intro p q hpq hpq_adj hpq_not
              have hne_pair (u₁ u₂ : ℕ) (hu1 : u₁ < n) (hu2 : u₂ < n)
                  (hm : s(⟨u₁, hu1⟩, ⟨u₂, hu2⟩) ∈ S_ch) : ¬(p.val = u₁ ∧ q.val = u₂) :=
                fun ⟨h1, h2⟩ ↦ hpq_not (by
                  rw [show p = ⟨u₁, hu1⟩ from Fin.ext h1, show q = ⟨u₂, hu2⟩ from Fin.ext h2]
                  exact hm)
              have hne12 := hne_pair (r - 2) r (by omega) (by omega) (by simp [S_ch, c₁, c₂])
              have hne34 := hne_pair (r - 1) (r + 1) (by omega) (by omega) (by simp [S_ch, c₃, c₄])
              have hne56 := hne_pair (s - 1) (s + 1) (by omega) (by omega) (by simp [S_ch, c₅, c₆])
              have hne78 := hne_pair s (s + 2) (by omega) (by omega) (by simp [S_ch, c₇, c₈])
              by_cases hp1 : p.val = r - 1
              · by_cases hq3 : q.val = s + 1
                · rw [hπ1 hp1, hπ3 hq3] at hpq_adj; exact (hnab hpq_adj).elim
                · rw [hπ1 hp1, hπv (by omega) hq3] at hpq_adj
                  have := hadj_a _ hpq_adj; dsimp only [idx] at this; split_ifs at this <;> omega
              · by_cases hp3 : p.val = s + 1
                · rw [hπ3 hp3, hπv (by omega) (by omega)] at hpq_adj
                  have := hadj_b _ hpq_adj; dsimp only [idx] at this; split_ifs at this <;> omega
                · by_cases hq1 : q.val = r - 1
                  · rw [hπv hp1 hp3, hπ1 hq1] at hpq_adj
                    have := hadj_a _ hpq_adj.symm; dsimp only [idx] at this
                    split_ifs at this <;> omega
                  · by_cases hq3 : q.val = s + 1
                    · rw [hπv hp1 hp3, hπ3 hq3] at hpq_adj
                      have := hadj_b _ hpq_adj.symm; dsimp only [idx] at this
                      split_ifs at this <;> omega
                    · rw [hπv hp1 hp3, hπv hq1 hq3] at hpq_adj
                      have := hadj_v _ _ hpq_adj; dsimp only [idx] at this
                      split_ifs at this <;> omega
            rw [SimpleGraph.pathGraph_adj]
            rcases lt_trichotomy x.val y.val with hxy_lt | hxy_eq | hyx_lt
            · exact Or.inl (hlt_impl hxy_lt hadj_xy hnot)
            · exact (hadj_xy.ne (congrArg π (Fin.ext hxy_eq))).elim
            · exact Or.inr (hlt_impl hyx_lt hadj_xy.symm (by rwa [Sym2.eq_swap]))
          rw [heG'.signlessLapEigenvalues_eq]
          have hdel := G'.signlessLapEigenvalues_add_le_deleteEdges S_ch (i := 4 - S_ch.card)
            (by simp only [Fintype.card_fin]; omega)
          have hidx : (⟨4, by simp; omega⟩ : Fin (Fintype.card (Fin n))) =
              ⟨(4 - S_ch.card) + S_ch.card, by simp; omega⟩ := Fin.ext (by dsimp; omega)
          have hmono := SimpleGraph.signlessLapEigenvalues_mono hG'_del
            ⟨4 - S_ch.card, by simp; omega⟩
          have hpath := signlessLapEigenvalues_pathGraph_lt_four (n := n)
            ⟨4 - S_ch.card, by simp; omega⟩
          rw [show Fin.cast (Fintype.card_congr heG'.toEquiv) ⟨4, by omega⟩ =
            ⟨4, by simp; omega⟩ from Fin.ext rfl, hidx]
          exact hdel.trans_lt (hmono.trans_lt hpath)
    by_cases hru_le : ru ≤ rz
    · exact h_noadj u z ru rz huz rfl hadj hru1 hru2 hrz1 hrz2 hru_le hru hrz
    · exact h_noadj z u rz ru huz.symm (Finset.pair_comm z u)
        (fun h ↦ hadj h.symm) hrz1 hrz2 hru1 hru2 (by omega) hrz hru

private lemma case_two_one_diam_sub_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hd : G.diam = Fintype.card V - 4) (hd3 : 3 ≤ G.diam) :
    G.signlessLapEigenvalues ⟨5, by omega⟩ < 5 := by
  classical
  set n := Fintype.card V; have hn7 : 7 ≤ n := by omega
  obtain ⟨v, hv⟩ := exists_isDiametralPath hconn
  let W := Finset.univ.filter fun i : Fin (G.diam + 1) ↦
    n - G.diam - 2 ≤ (G.neighborFinset (v i) \ Finset.univ.map v).card
  by_cases hW : W.card ≤ 2
  · have hW' : (Finset.univ.filter fun i : Fin (G.diam + 1) ↦
        (1 : ℝ) < ((G.neighborFinset (v i) \ Finset.univ.map v).card : ℝ)).card ≤ 2 := by
      refine (Finset.card_le_card fun i hi ↦ ?_).trans hW
      rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : 1 < (G.neighborFinset (v i) \ Finset.univ.map v).card := by exact_mod_cast hi.2
      omega
    have hw := diametralPath_weyl_upper_bound hv (j := 2) (by omega) (c := 1) hW'
    rw [show (⟨5, by omega⟩ : Fin (Fintype.card V)) =
      ⟨Fintype.card V - (G.diam + 1) + 2, by omega⟩ from Fin.ext (by dsimp [n] at *; omega)]
    linarith [hw]
  · have hW2 : 2 ≤ (Finset.univ.filter fun i : Fin (G.diam + 1) ↦
        Fintype.card V - G.diam - 2 ≤ (G.neighborFinset (v i) \ Finset.univ.map v).card).card := by
      change 2 ≤ W.card; omega
    obtain ⟨hWne, hαβ_lt, hαβ_diff, hinter⟩ :=
      diametralPath_large_external_neighbors_bound hconn hv (by omega) hW2
    set α := W.min' hWne; set β := W.max' hWne
    have hαβ_eq : β.val = α.val + 2 := by
      by_contra hne
      have hsub : W ⊆ {α, β} := fun k hk ↦ by
        have h1 := W.min'_le k hk; have h2 := W.le_max' k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      have hle2 := (Finset.card_le_card hsub).trans (Finset.card_pair (ne_of_lt hαβ_lt)).le; omega
    let γ : Fin (G.diam + 1) := ⟨α.val + 1, by have := β.isLt; omega⟩
    have hγW : γ ∈ W := by
      have hsub : (W.erase α).erase β ⊆ {γ} := fun k hk ↦ by
        have hneβ : k ≠ β := (Finset.mem_erase.mp hk).1
        have hneα : k ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkW : k ∈ W := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
        have h1 := W.min'_le k hkW; have h2 := W.le_max' k hkW
        exact Finset.mem_singleton.mpr (Fin.ext (by dsimp [γ]; omega))
      have hpos : 0 < ((W.erase α).erase β).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt hαβ_lt, W.max'_mem hWne⟩),
          Finset.card_erase_of_mem (W.min'_mem hWne)]
        omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      have hkW : k ∈ W := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
      rwa [Finset.mem_singleton.mp (hsub hk)] at hkW
    let Nα := G.neighborFinset (v α) \ Finset.univ.map v
    let Nβ := G.neighborFinset (v β) \ Finset.univ.map v
    let Nγ := G.neighborFinset (v γ) \ Finset.univ.map v
    have hNα_card : 2 ≤ Nα.card := by
      have h := (Finset.mem_filter.mp (W.min'_mem hWne)).2
      change Fintype.card V - G.diam - 2 ≤ Nα.card at h; omega
    have hNβ_card : 2 ≤ Nβ.card := by
      have h := (Finset.mem_filter.mp (W.max'_mem hWne)).2
      change Fintype.card V - G.diam - 2 ≤ Nβ.card at h; omega
    have hNγ_card : 2 ≤ Nγ.card := by
      have h := (Finset.mem_filter.mp hγW).2
      change Fintype.card V - G.diam - 2 ≤ Nγ.card at h; omega
    have hz_bound : ∀ z ∈ Nα ∩ Nβ, ∀ i : Fin (G.diam + 1),
        G.Adj z (v i) → α.val ≤ i.val ∧ i.val ≤ α.val + 2 := fun z hz i hzi ↦ by
      have hzα : G.Adj z (v α) :=
        ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).1).symm
      have hzβ : G.Adj z (v β) :=
        ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1).symm
      have h1 := hv.natAbs_sub_le_two_of_adj hconn hzα hzi
      have h2 := hv.natAbs_sub_le_two_of_adj hconn hzβ hzi; omega
    have h5eq : (⟨5, by omega⟩ : Fin (Fintype.card V)) = ⟨4 + 1, by omega⟩ := rfl
    by_cases h_inter2 : 2 ≤ (Nα ∩ Nβ).card
    · obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq h_inter2
      have hCv : Disjoint C (Finset.univ.map v) := Finset.disjoint_left.mpr fun x hx ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hCsub hx)).1).2
      have hCadj : ∀ x ∈ C, ∀ i : Fin (G.diam + 1), G.Adj x (v i) →
          α.val + 2 ≤ i.val + 2 ∧ i.val ≤ α.val + 2 := fun x hx i hxi ↦ by
        obtain ⟨h1, h2⟩ := hz_bound x (hCsub hx) i hxi; omega
      have hlt := diametralPath_del_gndt_lt hv hCv (t := α.val + 2) (by omega)
        (by have := β.isLt; omega) (by omega) hCadj (j := 4) (k := 1)
        (by rw [hCcard]; omega) (by rw [hCcard]; omega) (by rw [hCcard]; omega)
      have hc : (C.card : ℝ) = 2 := by exact_mod_cast hCcard
      rw [h5eq]; simp only [Nat.cast_one] at hlt; linarith [hlt, hc]
    · have hinter' : Fintype.card V - G.diam - 3 ≤ (Nα ∩ Nβ).card := hinter
      have h_inter1 : (Nα ∩ Nβ).card = 1 := by omega
      obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp h_inter1
      have hz₀_mem : z₀ ∈ Nα ∩ Nβ := by rw [hz₀_eq]; simp
      have hz₀_notP : z₀ ∉ Set.range v := fun ⟨i, hi⟩ ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz₀_mem).1).2
          (hi ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      have hExt_card : ((Finset.univ.map v)ᶜ).card = 3 := by simp [Finset.card_compl]; omega
      have hNγ_sub : Nγ ⊆ (Finset.univ.map v)ᶜ := fun x hx ↦
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      obtain ⟨u, huNγ, huz0⟩ : ∃ u ∈ Nγ, u ≠ z₀ := by
        by_contra hnone; push Not at hnone
        have hle1 := (Finset.card_le_card (show Nγ ⊆ {z₀} from fun x hx ↦
          Finset.mem_singleton.mpr (hnone x hx))).trans (Finset.card_singleton z₀).le; omega
      have hu_notP : u ∉ Set.range v := fun ⟨i, hi⟩ ↦
        (Finset.mem_sdiff.mp huNγ).2 (hi ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      have huγ_adj : G.Adj u (v γ) :=
        ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp huNγ).1).symm
      have hnot_both : ¬(u ∈ Nα ∧ u ∈ Nβ) := fun ⟨h1, h2⟩ ↦
        huz0 (Finset.mem_singleton.mp (hz₀_eq ▸ Finset.mem_inter.mpr ⟨h1, h2⟩))
      have hcard_u : 3 ≤ (Nα ∪ Nβ).card := by
        have hsum := Finset.card_union_add_card_inter Nα Nβ; omega
      have hExt_eq : (Finset.univ.map v)ᶜ = Nα ∪ Nβ :=
        (Finset.eq_of_subset_of_card_le (Finset.union_subset
          (fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)
          (fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2))
          (hExt_card.le.trans hcard_u)).symm
      have hu_union : u ∈ Nα ∪ Nβ := hExt_eq ▸ Finset.mem_compl.mpr (Finset.mem_sdiff.mp huNγ).2
      rcases Finset.mem_union.mp hu_union with huα | huβ
      · have hu_notβ : u ∉ Nβ := fun h ↦ hnot_both ⟨huα, h⟩
        have huα_adj : G.Adj u (v α) :=
          ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp huα).1).symm
        have hu_win : ∀ i : Fin (G.diam + 1), G.Adj u (v i) →
            α.val + 1 ≤ i.val + 2 ∧ i.val ≤ α.val + 1 := fun i hi ↦ by
          have h1 := hv.natAbs_sub_le_two_of_adj hconn huα_adj hi
          have h2 := hv.natAbs_sub_le_two_of_adj hconn huγ_adj hi; dsimp only [γ] at h2
          have hneβ : i ≠ β := fun heq ↦ hu_notβ <| Finset.mem_sdiff.mpr
            ⟨(G.mem_neighborFinset _ _).mpr (heq ▸ hi.symm),
              fun hm ↦ hu_notP <| by obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm; exact ⟨j, hj⟩⟩
          have hival : i.val ≠ α.val + 2 := fun heq ↦ hneβ (Fin.ext (by omega)); omega
        by_cases hα0 : α.val = 0
        · have hCv : Disjoint ({u, z₀} : Finset V) (Finset.univ.map v) :=
            Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp
              (disjoint_compl_left (a := Finset.univ.map v)) (hNγ_sub huNγ),
              Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp
                (Finset.mem_inter.mp hz₀_mem).1).2⟩
          have hCadj : ∀ x ∈ ({u, z₀} : Finset V), ∀ i : Fin (G.diam + 1), G.Adj x (v i) →
              2 ≤ i.val + 2 ∧ i.val ≤ 2 := fun x hx i hxi ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · have := hu_win i hxi; omega
            · rw [Finset.mem_singleton.mp hx'] at hxi
              have := hz_bound z₀ hz₀_mem i hxi; omega
          have hlt := diametralPath_del_gndt_lt hv hCv (t := 2) le_rfl (by omega)
            (by rw [Finset.card_pair huz0]) hCadj (j := 4) (k := 1)
            (by rw [Finset.card_pair huz0]; omega) (by rw [Finset.card_pair huz0]; omega)
            (by rw [Finset.card_pair huz0]; omega)
          have hc : (({u, z₀} : Finset V).card : ℝ) = 2 := by exact_mod_cast Finset.card_pair huz0
          rw [h5eq]; simp only [Nat.cast_one] at hlt; linarith [hlt, hc]
        · have hlt := diametralPath_del_gndra_sub_three_lt hv hu_notP hz₀_notP huz0
            hd3 (r := α.val + 1) (by omega) (by have := β.isLt; omega) (k := 1) (by omega)
            hu_win (fun i hxi ↦ by have := hz_bound z₀ hz₀_mem i hxi; omega)
          rw [h5eq]; simp only [Nat.cast_one] at hlt; linarith [hlt]
      · have hu_notα : u ∉ Nα := fun h ↦ hnot_both ⟨h, huβ⟩
        have huβ_adj : G.Adj u (v β) :=
          ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp huβ).1).symm
        have hu_win : ∀ i : Fin (G.diam + 1), G.Adj u (v i) →
            α.val + 2 ≤ i.val + 1 ∧ i.val ≤ α.val + 3 := fun i hi ↦ by
          have h1 := hv.natAbs_sub_le_two_of_adj hconn huβ_adj hi
          have h2 := hv.natAbs_sub_le_two_of_adj hconn huγ_adj hi; dsimp only [γ] at h2
          have hneα : i ≠ α := fun heq ↦ hu_notα <| Finset.mem_sdiff.mpr
            ⟨(G.mem_neighborFinset _ _).mpr (heq ▸ hi.symm),
              fun hm ↦ hu_notP <| by obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm; exact ⟨j, hj⟩⟩
          have hival : i.val ≠ α.val := fun heq ↦ hneα (Fin.ext heq); omega
        have hlt := diametralPath_del_gndra_sub_three_lt hv hz₀_notP hu_notP huz0.symm
          hd3 (r := α.val + 2) (by omega) (by have := β.isLt; omega) (k := 1) (by omega)
          (fun i hxi ↦ by have := hz_bound z₀ hz₀_mem i hxi; omega) hu_win
        rw [h5eq]; simp only [Nat.cast_one] at hlt; linarith [hlt]

private lemma case_two_two_adj_window_A {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hd : G.diam ≤ Fintype.card V - 5) (hd3 : 3 ≤ G.diam)
    {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v)
    {α β : Fin (G.diam + 1)} (hβα : β.val = α.val + 1)
    {I : Finset V} (hIv : Disjoint I (Finset.univ.map v))
    (hIcard : Fintype.card V - G.diam - 3 ≤ I.card)
    (hIadj : ∀ x ∈ I, G.Adj x (v α) ∧ G.Adj x (v β))
    (hAne : ∃ x ∈ I, ∃ i : Fin (G.diam + 1), i.val + 1 = α.val ∧ G.Adj x (v i)) :
    G.signlessLapEigenvalues ⟨Fintype.card V - G.diam, by omega⟩ <
      (Fintype.card V : ℝ) - (G.diam : ℝ) + 1 := by
  classical
  set n := Fintype.card V
  let A := I.filter fun x ↦ ∃ i : Fin (G.diam + 1), i.val + 1 = α.val ∧ G.Adj x (v i)
  obtain ⟨x₀, hx₀I, i₀, hi₀, hx₀adj⟩ := hAne
  have hx₀A : x₀ ∈ A := Finset.mem_filter.mpr ⟨hx₀I, i₀, hi₀, hx₀adj⟩
  have hα1 : 1 ≤ α.val := by omega
  have hα_le : α.val ≤ G.diam - 1 := by have := β.isLt; omega
  have hI_win : ∀ x ∈ I, ∀ i : Fin (G.diam + 1), G.Adj x (v i) →
      α.val ≤ i.val + 1 ∧ i.val ≤ α.val + 2 := fun x hx i hxi ↦ by
    obtain ⟨hxα, hxβ⟩ := hIadj x hx
    have h1 := hv.natAbs_sub_le_two_of_adj hconn hxα hxi
    have h2 := hv.natAbs_sub_le_two_of_adj hconn hxβ hxi; omega
  by_cases hα_end : α.val = G.diam - 1
  · obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hIcard
    refine diametralPath_del_gndt_sub_two_lt hd hd3 hv (Finset.disjoint_of_subset_left hCsub hIv)
      hCcard (t := G.diam) (by omega) le_rfl fun x hx i hxi ↦ ?_
    have h1 := hv.natAbs_sub_le_two_of_adj hconn (hIadj x (hCsub hx)).2 hxi
    have := i.isLt; omega
  · have hα_mid : α.val ≤ G.diam - 2 := by omega
    have hA_win : ∀ x ∈ A, ∀ i : Fin (G.diam + 1), G.Adj x (v i) →
        α.val + 1 ≤ i.val + 2 ∧ i.val ≤ α.val + 1 := fun x hx i hxi ↦ by
      obtain ⟨hxI, j, hj, hxj⟩ := Finset.mem_filter.mp hx
      have h1 := hv.natAbs_sub_le_two_of_adj hconn hxj hxi
      have h2 := hv.natAbs_sub_le_two_of_adj hconn (hIadj x hxI).2 hxi; omega
    by_cases hA_big : n - G.diam - 3 ≤ A.card
    · obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hA_big
      exact diametralPath_del_gndt_sub_two_lt hd hd3 hv
        (Finset.disjoint_of_subset_left (hCsub.trans (Finset.filter_subset _ _)) hIv)
        hCcard (t := α.val + 1) (by omega) (by omega) (fun x hx ↦ hA_win x (hCsub hx))
    · have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x₀, hx₀A⟩
      have hD_avail : n - G.diam - 3 - A.card ≤ (I \ A).card := by
        have hAs : A ⊆ I := Finset.filter_subset _ _
        rw [Finset.card_sdiff_of_subset hAs]; dsimp only [n] at *; omega
      obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hD_avail
      have hAv : Disjoint A (Finset.univ.map v) :=
        Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hIv
      have hDv : Disjoint D (Finset.univ.map v) :=
        Finset.disjoint_of_subset_left (hDsub.trans Finset.sdiff_subset) hIv
      have hAD : Disjoint A D := Finset.disjoint_of_subset_right hDsub disjoint_sdiff_self_right
      have hD_win : ∀ y ∈ D, ∀ i : Fin (G.diam + 1), G.Adj y (v i) →
          α.val + 1 ≤ i.val + 1 ∧ i.val ≤ α.val + 1 + 1 := fun y hy i hyi ↦ by
        obtain ⟨hyI, hy_notA⟩ := Finset.mem_sdiff.mp (hDsub hy)
        obtain ⟨h1, h2⟩ := hI_win y hyI i hyi
        have hne : i.val + 1 ≠ α.val := fun heq ↦ hy_notA (Finset.mem_filter.mpr ⟨hyI, i, heq, hyi⟩)
        omega
      have hAD_sum : A.card + D.card = Fintype.card V - G.diam - 3 := by
        dsimp only [n] at hDcard; omega
      have hlt := diametralPath_del_gndra_lt hv hAv hDv hAD (r := α.val + 1) (by omega) (by omega)
        hA_pos (by omega) (by omega) hA_win hD_win
      have hidx2 : (⟨Fintype.card V - G.diam, by omega⟩ : Fin (Fintype.card V)) =
          ⟨A.card + D.card + 3, by omega⟩ := Fin.ext (by dsimp; omega)
      have hce : ((A.card + D.card : ℕ) : ℝ) + 4 = (Fintype.card V : ℝ) - (G.diam : ℝ) + 1 := by
        rw [hAD_sum, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hidx2, ← hce]; exact hlt

private lemma case_two_two_diam_le_sub_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hd : G.diam ≤ Fintype.card V - 5) (hd3 : 3 ≤ G.diam) :
    G.signlessLapEigenvalues ⟨Fintype.card V - G.diam, by
      have := hconn.nonempty
      have : G.diam < Fintype.card V := by
        obtain ⟨v, _⟩ := exists_isDiametralPath hconn
        have := Fintype.card_le_of_embedding v; simp at this; omega
      omega⟩ < (Fintype.card V : ℝ) - (G.diam : ℝ) + 1 := by
  classical
  set n := Fintype.card V; obtain ⟨v, hv⟩ := exists_isDiametralPath hconn
  have hdn : G.diam + 5 ≤ n := by have := Fintype.card_le_of_embedding v; simp at this; omega
  let W := Finset.univ.filter fun i : Fin (G.diam + 1) ↦
    n - G.diam - 2 ≤ (G.neighborFinset (v i) \ Finset.univ.map v).card
  by_cases hW : W.card ≤ 1
  · have hW' : (Finset.univ.filter fun i : Fin (G.diam + 1) ↦
        ((n - G.diam - 3 : ℕ) : ℝ) <
          ((G.neighborFinset (v i) \ Finset.univ.map v).card : ℝ)).card ≤ 1 := by
      refine (Finset.card_le_card fun i hi ↦ ?_).trans hW
      rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : n - G.diam - 3 < (G.neighborFinset (v i) \ Finset.univ.map v).card := by
        exact_mod_cast hi.2
      omega
    have hw := diametralPath_weyl_upper_bound hv (j := 1) (by omega)
      (c := ((n - G.diam - 3 : ℕ) : ℝ)) hW'
    have hidx : (⟨Fintype.card V - G.diam, by omega⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - (G.diam + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hce : (4 : ℝ) + ((n - G.diam - 3 : ℕ) : ℝ) = (Fintype.card V : ℝ) - (G.diam : ℝ) + 1 := by
      dsimp [n]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hidx, ← hce]; exact hw
  · have hW2 : 2 ≤ (Finset.univ.filter fun i : Fin (G.diam + 1) ↦
        Fintype.card V - G.diam - 2 ≤ (G.neighborFinset (v i) \ Finset.univ.map v).card).card := by
      change 2 ≤ W.card; omega
    obtain ⟨hWne, hαβ_lt, hαβ_diff, hinter⟩ :=
      diametralPath_large_external_neighbors_bound hconn hv (by omega) hW2
    set α := W.min' hWne; set β := W.max' hWne
    let Nα := G.neighborFinset (v α) \ Finset.univ.map v
    let Nβ := G.neighborFinset (v β) \ Finset.univ.map v
    let I := Nα ∩ Nβ
    have hIv : Disjoint I (Finset.univ.map v) := Finset.disjoint_left.mpr fun x hx ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2
    have hIcard : Fintype.card V - G.diam - 3 ≤ I.card := hinter
    have hIadj : ∀ x ∈ I, G.Adj x (v α) ∧ G.Adj x (v β) := fun x hx ↦
      ⟨((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1).symm,
       ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1).symm⟩
    by_cases hβα2 : β.val = α.val + 2
    · obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hIcard
      refine diametralPath_del_gndt_sub_two_lt hd hd3 hv (Finset.disjoint_of_subset_left hCsub hIv)
        hCcard (t := α.val + 2) (by omega) (by have := β.isLt; omega) fun x hx i hxi ↦ ?_
      obtain ⟨hxα, hxβ⟩ := hIadj x (hCsub hx)
      have h1 := hv.natAbs_sub_le_two_of_adj hconn hxα hxi
      have h2 := hv.natAbs_sub_le_two_of_adj hconn hxβ hxi; omega
    · have hβα1 : β.val = α.val + 1 := by have := hαβ_lt; omega
      by_cases hAne : ∃ x ∈ I, ∃ i : Fin (G.diam + 1), i.val + 1 = α.val ∧ G.Adj x (v i)
      · exact case_two_two_adj_window_A hconn hd hd3 hv hβα1 hIv hIcard hIadj hAne
      · by_cases hBne : ∃ x ∈ I, ∃ i : Fin (G.diam + 1), i.val = α.val + 2 ∧ G.Adj x (v i)
        · let vRev : Fin (G.diam + 1) ↪ V :=
            ⟨fun i ↦ v ⟨G.diam - i.val, by omega⟩, fun a b hab ↦ by
              have h := v.injective hab; simp [Fin.ext_iff] at h; exact Fin.ext (by omega)⟩
          have hvRev : IsDiametralPath G vRev := (isDiametralPath_iff G vRev).mpr fun i j ↦ by
            have h := (isDiametralPath_iff G v).mp hv
              ⟨G.diam - i.val, by omega⟩ ⟨G.diam - j.val, by omega⟩
            change G.dist (v ⟨G.diam - i.val, _⟩) (v ⟨G.diam - j.val, _⟩) = _
            rw [h]; dsimp; omega
          let α' : Fin (G.diam + 1) := ⟨G.diam - β.val, by omega⟩
          let β' : Fin (G.diam + 1) := ⟨G.diam - α.val, by omega⟩
          have hmap_rev : Finset.univ.map vRev = Finset.univ.map v := by
            ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact ⟨⟨G.diam - i.val, by omega⟩, rfl⟩
            · rintro ⟨i, rfl⟩
              exact ⟨⟨G.diam - i.val, by omega⟩, congrArg v (Fin.ext (by dsimp; omega))⟩
          have hvRevα : vRev α' = v β := congrArg v (Fin.ext (by dsimp [vRev, α']; omega))
          have hvRevβ : vRev β' = v α := congrArg v (Fin.ext (by dsimp [vRev, β']; omega))
          have hBne' : ∃ x ∈ I, ∃ i : Fin (G.diam + 1),
              i.val + 1 = α'.val ∧ G.Adj x (vRev i) := by
            obtain ⟨x, hxI, i, hi, hxi⟩ := hBne
            refine ⟨x, hxI, ⟨G.diam - i.val, by omega⟩, by dsimp [α']; omega, ?_⟩
            change G.Adj x (v ⟨G.diam - (G.diam - i.val), _⟩)
            rwa [show (⟨G.diam - (G.diam - i.val), by omega⟩ : Fin (G.diam + 1)) = i from
              Fin.ext (by dsimp; omega)]
          exact case_two_two_adj_window_A hconn hd hd3 hvRev (α := α') (β := β')
            (by dsimp [α', β']; omega) (hmap_rev ▸ hIv) hIcard
            (fun x hx ↦ by rw [hvRevα, hvRevβ]; exact (hIadj x hx).symm) hBne'
        · obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hIcard
          refine diametralPath_del_gndt_sub_two_lt hd hd3 hv
            (Finset.disjoint_of_subset_left hCsub hIv) hCcard (t := max 2 (α.val + 1))
            (le_max_left _ _) (max_le (by omega) (by have := β.isLt; omega))
            fun x hx i hxi ↦ ?_
          have hxI := hCsub hx; obtain ⟨hxα, hxβ⟩ := hIadj x hxI
          have h1 := hv.natAbs_sub_le_two_of_adj hconn hxα hxi
          have h2 := hv.natAbs_sub_le_two_of_adj hconn hxβ hxi
          have hneA : i.val + 1 ≠ α.val := fun heq ↦ hAne ⟨x, hxI, i, heq, hxi⟩
          have hneB : i.val ≠ α.val + 2 := fun heq ↦ hBne ⟨x, hxI, i, heq, hxi⟩
          omega

/-- Second part of Theorem `\label{diameter-x}`: for every connected finite graph `G` with
`3 ≤ G.diam ≤ Fintype.card V - 3`, `m_G[0, |V| - d + 1)` is at least `d` when `d ≤ |V| - 5`
and at least `d - 1` otherwise. -/
theorem signlessLapEigenvalueCount_diam_piecewise_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hd1 : 3 ≤ G.diam) (hd2 : G.diam ≤ Fintype.card V - 3) :
    (if G.diam ≤ Fintype.card V - 5 then G.diam else G.diam - 1) ≤
      G.signlessLapEigenvalueCount (Set.Ico 0 ((Fintype.card V : ℝ) - (G.diam : ℝ) + 1)) := by
  have hd_lt : G.diam < Fintype.card V := by
    have := hconn.nonempty
    obtain ⟨v, _⟩ := exists_isDiametralPath hconn
    have := Fintype.card_le_of_embedding v; simp at this; omega
  split_ifs with hd5
  · rw [G.le_signlessLapEigenvalueCount_Ico_zero_iff (by omega)]
    exact ⟨hd_lt.le, case_two_two_diam_le_sub_five hconn hd5 hd1⟩
  · rw [G.le_signlessLapEigenvalueCount_Ico_zero_iff (by omega)]
    refine ⟨by omega, ?_⟩
    by_cases hd3 : G.diam = Fintype.card V - 3
    · have h4 := case_one_diam_sub_three hconn hd3 hd1
      have hce : (4 : ℝ) = (Fintype.card V : ℝ) - (G.diam : ℝ) + 1 := by
        have : (G.diam : ℝ) + 3 = (Fintype.card V : ℝ) := by
          exact_mod_cast (by omega : G.diam + 3 = Fintype.card V)
        linarith
      rw [show (⟨Fintype.card V - (G.diam - 1), by omega⟩ : Fin (Fintype.card V)) =
        ⟨4, by omega⟩ from Fin.ext (by dsimp; omega), ← hce]
      exact h4
    · have hd4 : G.diam = Fintype.card V - 4 := by omega
      have h5 := case_two_one_diam_sub_four hconn hd4 hd1
      have hce : (5 : ℝ) = (Fintype.card V : ℝ) - (G.diam : ℝ) + 1 := by
        have : (G.diam : ℝ) + 4 = (Fintype.card V : ℝ) := by
          exact_mod_cast (by omega : G.diam + 4 = Fintype.card V)
        linarith
      rw [show (⟨Fintype.card V - (G.diam - 1), by omega⟩ : Fin (Fintype.card V)) =
        ⟨5, by omega⟩ from Fin.ext (by dsimp; omega), ← hce]
      exact h5

end Papers.arxiv_2312_04797
