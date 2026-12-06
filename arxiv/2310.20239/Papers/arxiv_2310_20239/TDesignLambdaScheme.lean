module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minquan Cheng, Kai Wan, Petros Elia,
   Giuseppe Caire, "Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design",
   arXiv:2310.20239, https://arxiv.org/abs/2310.20239, DOI:
   https://doi.org/10.1109/tit.2025.3567008. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2310_20239.TDesignArrays
public import Papers.arxiv_2310_20239.TDesignScheme

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Index `t`-Design Schemes, Grouping Comparison, and Concrete Designs (`arXiv:2310.20239`)

General-index `t-(Γ, L, λ)`-design placement delivery arrays and Vandermonde MDS-compressed
multiaccess coded caching schemes, user-grouping comparison between index-`1` and index-`λ`
schemes, and concrete realizations on the Fano `2-(7, 3, 1)` plane, `AG(2, 3)` `2-(9, 3, 1)`, and
the complement `2-(7, 4, 2)` biplane under standard Lean axioms, for Cheng--Wan--Elia--Caire,
*Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design*
(`GMACC-10-10.tex`).

## Main declarations

- `Papers.arxiv_2310_20239.occRank`, `occRank_lt_lam`, `tDesignLambdaCandidatePDA`,
  `tDesignLambdaCandidatePDA_c1`, `tDesignLambdaCandidatePDA_c3`, `proposition_one_lambda`,
  `card_usedLabels_tDesignLambdaCandidatePDA_le`, `tDesignLambda_exists_isPDA`,
  `TDesignLambdaValidMsg`, `tDesignLambdaLoad`, `tDesignLambda_macc_mds_achievable`,
  `completeTwoTenSevenBlocks`, `isTDesign_completeTwoTenSevenBlocks`,
  `tDesignLambdaLoad_completeTwoTenSeven_neg`, `not_isMACCAchievable_unrepaired_lambda_eq46`.
- `Papers.arxiv_2310_20239.tDesignLoad_lambda_eq_mul`, `tDesignLambdaLoad_of_isTDesign_eq_mul`,
  `replicateUsersMACCScheme`, `replicateUsersMACCScheme_realizes`,
  `replicated_tDesign_macc_achievable`, `not_exists_isTDesign_two_seven_four_one`.
- `Papers.arxiv_2310_20239.fanoBlocks`, `isTDesign_fanoBlocks`,
  `not_isMACCAchievable_fano_zero_zero`, `not_isMACCAchievable_unrepaired_fano_convexHull`,
  `ag23Blocks`, `isTDesign_ag23Blocks`, `fano_sketch1_exists_isPDA`,
  `fano_sketch1_sharedLink_achievable`, `fano_sketch1_codedGain_eq`,
  `fano_sketch1_macc_achievable`, `fanoComplBlocks`, `isTDesign_fanoComplBlocks`,
  `fanoCompl_inter_le_two`, `fanoCompl_exists_isPDA`, `fanoCompl_sharedLink_achievable`,
  `fanoCompl_macc_achievable`.

## Source correspondence

- Section VII general `λ ≥ 1` `t`-design PDA and MDS load reduction, Eqs. (43)--(46)
  (lines 1756--1930): `occRank`, `tDesignLambdaCandidatePDA`, `tDesignLambda_exists_isPDA`,
  `tDesignLambda_macc_mds_achievable`, `not_isMACCAchievable_unrepaired_lambda_eq46`.
- Section VII Remark 2 comparing `λ = 1` and `λ > 1` (lines 1932--1936):
  `tDesignLoad_lambda_eq_mul`, `tDesignLambdaLoad_of_isTDesign_eq_mul`, `replicateUsersMACCScheme`,
  `replicated_tDesign_macc_achievable`, `not_exists_isTDesign_two_seven_four_one`.
- Section III.A Example 2 (lines 530--545), Section IV.C Sketch 1 (lines 1102--1276), and
  Section VII biplane example (lines 1766--1878): `fanoBlocks`, `ag23Blocks`,
  `fano_sketch1_exists_isPDA`, `fano_sketch1_sharedLink_achievable`, `fano_sketch1_codedGain_eq`,
  `fano_sketch1_macc_achievable`, `fanoComplBlocks`, `fanoCompl_exists_isPDA`,
  `fanoCompl_sharedLink_achievable`, `fanoCompl_macc_achievable`.

## Formalization Notes

- On `fanoBlocks`, `(M, R) = (0, 0)` is unachievable (`not_isMACCAchievable_fano_zero_zero`),
  refuting the un-repaired `μ = 0` endpoint of Theorem 1, Eq. (13) (lines 872--883) on an
  explicit `L > t` design (`not_isMACCAchievable_unrepaired_fano_convexHull`).
- In Section VII, Eq. (46) (lines 1921--1930), counting all `S'`
  subsets `S` with `t + 1 ≤ |S ∩ B| < t + g` as valid MDS-eliminated labels holds
  unconditionally when `g = 1` (`Ico 1 1 = ∅`), and for `g ≥ 2` requires `L < t + g` or pairwise
  `|B₁ ∩ B₂| ≤ t` (`tDesignLambda_macc_mds_achievable`). Without this condition, Eq. (46) evaluates
  to `-1 / 15 < 0` on the simple `2-(10, 7, 56)` design `completeTwoTenSevenBlocks` at `g = 3`
  (`tDesignLambdaLoad_completeTwoTenSeven_neg`, `not_isMACCAchievable_unrepaired_lambda_eq46`).
-/

public section

namespace Papers.arxiv_2310_20239

open Finset

/-! ### 1. General-index `t-(Γ, L, λ)`-design PDA and MDS compression -/

/-- Occurrence rank counting blocks `B' ∈ B_set` strictly preceding `B` under `eB` that contain `R`
and are disjoint from `D`. -/
@[nolint defsWithUnderscore]
noncomputable def occRank {X : Type*} [DecidableEq X] (B_set : Finset (Finset X))
    (eB : B_set ≃ Fin #B_set) (D R : Finset X) (B : B_set) : ℕ :=
  #(Finset.univ.filter fun B' : B_set ↦ eB B' < eB B ∧ R ⊆ B'.1 ∧ Disjoint D B'.1)

/-- In a `t-(Γ, L, lam)`-design, `occRank B_set eB D R B < lam` whenever `#R = t` and `R ⊆ B.1`. -/
theorem occRank_lt_lam {X : Type*} [Fintype X] [DecidableEq X] {t Γ L lam : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) (eB : B_set ≃ Fin #B_set)
    (D R : Finset X) (hR : #R = t) (B : B_set) (hRB : R ⊆ B.1) :
    occRank B_set eB D R B < lam := by
  have hlt : #(Finset.univ.filter fun B' : B_set ↦
      eB B' < eB B ∧ R ⊆ B'.1 ∧ Disjoint D B'.1) < #(B_set.filter fun B' ↦ R ⊆ B') := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩)
    · intro B₀ hB₀; rcases Finset.mem_map.mp hB₀ with ⟨B', hB', rfl⟩
      exact Finset.mem_filter.mpr ⟨B'.2, (Finset.mem_filter.mp hB').2.2.1⟩
    · have hmem : B.1 ∈ B_set.filter (R ⊆ ·) := Finset.mem_filter.mpr ⟨B.2, hRB⟩
      rw [← heq] at hmem; rcases Finset.mem_map.mp hmem with ⟨B', hB', hB'eq⟩
      have hlt_e := (Finset.mem_filter.mp hB').2.1
      rw [Subtype.ext hB'eq] at hlt_e; exact Nat.lt_irrefl _ hlt_e
  exact hlt.trans_eq (hB.card_filter_subset_eq hR)

/-- Candidate user-delivery array `Q` for a general-index `t-(Γ, L, lam)`-design, pairing each
disjoint union `D ∪ B(T)` with its occurrence rank in `Fin lam`. -/
@[nolint defsWithUnderscore]
noncomputable def tDesignLambdaCandidatePDA {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L lam : ℕ} (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) :
    Matrix (TDesignRow X g L t) B_set (PDAEntry ({S : Finset X // #S = t + g} × Fin lam)) :=
  let eB : B_set ≃ Fin #B_set := Fintype.equivFinOfCardEq (Fintype.card_coe B_set)
  Matrix.of fun j B ↦ if hd : Disjoint j.1.1 B.1 then
      .msg (⟨j.1.1 ∪ blockSubset hB B j.2, by
          rw [Finset.card_union_of_disjoint (hd.mono_right (blockSubset_subset hB B j.2)),
            j.1.2, card_blockSubset, Nat.add_comm]⟩,
        ⟨occRank B_set eB j.1.1 (blockSubset hB B j.2) B,
          occRank_lt_lam hB eB j.1.1 (blockSubset hB B j.2)
            (card_blockSubset hB B j.2) B (blockSubset_subset hB B j.2)⟩)
    else .star

/-- Definitional unfolding of `tDesignLambdaCandidatePDA`. -/
theorem tDesignLambdaCandidatePDA_def {X : Type*} [Fintype X] [DecidableEq X] {t Γ L lam : ℕ}
    (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam)
    (j : TDesignRow X g L t) (B : B_set) :
    tDesignLambdaCandidatePDA g hB j B =
      let eB : B_set ≃ Fin #B_set := Fintype.equivFinOfCardEq (Fintype.card_coe B_set)
      if hd : Disjoint j.1.1 B.1 then
        .msg (⟨j.1.1 ∪ blockSubset hB B j.2, by
            rw [Finset.card_union_of_disjoint (hd.mono_right (blockSubset_subset hB B j.2)),
              j.1.2, card_blockSubset, Nat.add_comm]⟩,
          ⟨occRank B_set eB j.1.1 (blockSubset hB B j.2) B,
            occRank_lt_lam hB eB j.1.1 (blockSubset hB B j.2)
              (card_blockSubset hB B j.2) B (blockSubset_subset hB B j.2)⟩)
      else .star := by rfl

@[simp] theorem tDesignLambdaCandidatePDA_eq_star_iff {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L lam : ℕ} (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam)
    (j : TDesignRow X g L t) (B : B_set) :
    tDesignLambdaCandidatePDA g hB j B = .star ↔ ¬ Disjoint j.1.1 B.1 := by
  by_cases hd : Disjoint j.1.1 B.1 <;> simp [tDesignLambdaCandidatePDA_def, hd]

/-- Entry `(j, B)` of `tDesignLambdaCandidatePDA` is `.star` iff user `B` retrieves row `j` from
its accessible cache-nodes. -/
theorem tDesignLambdaCandidatePDA_eq_star_iff_retrieve {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L lam : ℕ} (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam)
    (j : TDesignRow X g L t) (B : B_set) :
    tDesignLambdaCandidatePDA g hB j B = .star ↔
      inducedRetrieveArray (tDesignNodePlacement X g L t) Subtype.val j B = true := by
  rw [tDesignLambdaCandidatePDA_eq_star_iff, ← tDesignUserRetrieve_eq_inducedRetrieveArray,
    tDesignUserRetrieve_apply, Finset.not_disjoint_iff]
  exact ⟨fun ⟨x, hxD, hxB⟩ ↦ ⟨x, Finset.mem_inter.mpr ⟨hxB, hxD⟩⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩⟩

/-- Uniform per-column star count for `tDesignLambdaCandidatePDA`: each column has
`(Γ.choose g - (Γ - L).choose g) * L.choose t` star entries. -/
theorem tDesignLambdaCandidatePDA_c1 {X : Type*} [Fintype X] [DecidableEq X] {t Γ L lam : ℕ}
    (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) (B : B_set) :
    #(Finset.univ.filter fun j : TDesignRow X g L t ↦ tDesignLambdaCandidatePDA g hB j B = .star) =
      (Γ.choose g - (Γ - L).choose g) * L.choose t := by
  simp_rw [tDesignLambdaCandidatePDA_eq_star_iff]
  exact card_disjoint_rows hB.card_ground (hB.card_block B.2)

private lemma occRank_strictMono {X : Type*} [DecidableEq X] (B_set : Finset (Finset X))
    (eB : B_set ≃ Fin #B_set) (D R : Finset X) {B₁ B₂ : B_set}
    (h1 : R ⊆ B₁.1 ∧ Disjoint D B₁.1) (hlt : eB B₁ < eB B₂) :
    occRank B_set eB D R B₁ < occRank B_set eB D R B₂ := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun B' hB' ↦ ?_, fun heq ↦ ?_⟩)
  · rw [Finset.mem_filter] at hB' ⊢; exact ⟨Finset.mem_univ _, hB'.2.1.trans hlt, hB'.2.2⟩
  · have hmem : B₁ ∈ Finset.univ.filter fun B' : B_set ↦ eB B' < eB B₂ ∧ R ⊆ B'.1 ∧
        Disjoint D B'.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h1⟩
    rw [← heq, Finset.mem_filter] at hmem; exact Nat.lt_irrefl _ hmem.2.1

private lemma exists_mem_notMem_of_card_eq_ne {X : Type*} {D₁ D₂ : Finset X}
    (hcard : #D₁ = #D₂) (hne : D₁ ≠ D₂) : ∃ x ∈ D₁, x ∉ D₂ := by
  by_contra h; push Not at h; exact hne (Finset.eq_of_subset_of_card_le h hcard.ge)

/-- Latin-star condition for `tDesignLambdaCandidatePDA`: any two distinct entries carrying the same
pair `m = (S, r)` lie in distinct rows and columns and have `.star` at both off-diagonal corners. -/
theorem tDesignLambdaCandidatePDA_c3 {X : Type*} [Fintype X] [DecidableEq X] {t Γ L lam : ℕ}
    (g : ℕ) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam)
    (j₁ j₂ : TDesignRow X g L t) (B₁ B₂ : B_set) (m : {S : Finset X // #S = t + g} × Fin lam)
    (hne : (j₁, B₁) ≠ (j₂, B₂)) (h1 : tDesignLambdaCandidatePDA g hB j₁ B₁ = .msg m)
    (h2 : tDesignLambdaCandidatePDA g hB j₂ B₂ = .msg m) :
    j₁ ≠ j₂ ∧ B₁ ≠ B₂ ∧ tDesignLambdaCandidatePDA g hB j₁ B₂ = .star ∧
      tDesignLambdaCandidatePDA g hB j₂ B₁ = .star := by
  rw [tDesignLambdaCandidatePDA_def] at h1 h2
  by_cases hd1 : Disjoint j₁.1.1 B₁.1; swap; · simp [hd1] at h1
  by_cases hd2 : Disjoint j₂.1.1 B₂.1; swap; · simp [hd2] at h2
  simp only [hd1, hd2, ↓reduceDIte, PDAEntry.msg.injEq] at h1 h2
  have hs1 : j₁.1.1 ∪ blockSubset hB B₁ j₁.2 = m.1.1 := congrArg (fun p ↦ p.1.1) h1
  have hs2 : j₂.1.1 ∪ blockSubset hB B₂ j₂.2 = m.1.1 := congrArg (fun p ↦ p.1.1) h2
  let eB := Fintype.equivFinOfCardEq (Fintype.card_coe B_set)
  have hocc1 : occRank B_set eB j₁.1.1 (blockSubset hB B₁ j₁.2) B₁ = m.2.1 :=
    congrArg (fun p ↦ p.2.1) h1
  have hocc2 : occRank B_set eB j₂.1.1 (blockSubset hB B₂ j₂.2) B₂ = m.2.1 :=
    congrArg (fun p ↦ p.2.1) h2
  have hD_ne : j₁.1.1 ≠ j₂.1.1 := fun hDeq ↦ by
    have hu : j₁.1.1 ∪ blockSubset hB B₁ j₁.2 = j₁.1.1 ∪ blockSubset hB B₂ j₂.2 := by
      rw [hs1, ← hs2, hDeq]
    have hReq : blockSubset hB B₁ j₁.2 = blockSubset hB B₂ j₂.2 := by
      have := congrArg (· \ j₁.1.1) hu
      rwa [Finset.union_sdiff_cancel_left (hd1.mono_right (blockSubset_subset hB B₁ j₁.2)),
        Finset.union_sdiff_cancel_left (hDeq ▸ hd2.mono_right (blockSubset_subset hB B₂ j₂.2))]
        at this
    have hBeq : B₁ = B₂ := by
      rcases lt_trichotomy (eB B₁) (eB B₂) with hlt | heq | hgt
      · have hlt_occ := occRank_strictMono B_set eB j₁.1.1 (blockSubset hB B₁ j₁.2)
          ⟨blockSubset_subset hB B₁ j₁.2, hd1⟩ hlt
        rw [hocc1, hDeq, hReq, hocc2] at hlt_occ; exact False.elim (Nat.lt_irrefl _ hlt_occ)
      · exact eB.injective heq
      · have hlt_occ := occRank_strictMono B_set eB j₂.1.1 (blockSubset hB B₂ j₂.2)
          ⟨blockSubset_subset hB B₂ j₂.2, hd2⟩ hgt
        rw [hocc2, ← hDeq, ← hReq, hocc1] at hlt_occ; exact False.elim (Nat.lt_irrefl _ hlt_occ)
    subst hBeq
    exact hne (Prod.ext (Prod.ext (Subtype.ext hDeq) (blockSubset_injective hB B₁ hReq)) rfl)
  obtain ⟨x, hx1, hx2⟩ := exists_mem_notMem_of_card_eq_ne (j₁.1.2.trans j₂.1.2.symm) hD_ne
  obtain ⟨y, hy2, hy1⟩ := exists_mem_notMem_of_card_eq_ne (j₂.1.2.trans j₁.1.2.symm) hD_ne.symm
  have hnd12 : ¬ Disjoint j₁.1.1 B₂.1 := Finset.not_disjoint_iff.mpr ⟨x, hx1, blockSubset_subset
    hB B₂ j₂.2 ((Finset.mem_union.mp (hs2.symm ▸ hs1 ▸ Finset.mem_union_left _ hx1)).resolve_left
      hx2)⟩
  have hnd21 : ¬ Disjoint j₂.1.1 B₁.1 := Finset.not_disjoint_iff.mpr ⟨y, hy2, blockSubset_subset
    hB B₁ j₁.2 ((Finset.mem_union.mp (hs1.symm ▸ hs2 ▸ Finset.mem_union_left _ hy2)).resolve_left
      hy1)⟩
  exact ⟨fun hj ↦ hD_ne (congrArg (fun p ↦ p.1.1) hj), fun hBeq ↦ hnd12 (hBeq ▸ hd1),
    (tDesignLambdaCandidatePDA_eq_star_iff g hB j₁ B₂).mpr hnd12,
    (tDesignLambdaCandidatePDA_eq_star_iff g hB j₂ B₁).mpr hnd21⟩

/-- Local multicast retrievability property for general-index `t-(Γ, L, lam)`-designs: whenever
`t + 1 ≤ #(m.1.1 ∩ B.1)`, `tDesignLambdaCandidatePDA g hB j B' = .msg m` forces `.star` at `B`. -/
theorem proposition_one_lambda {X : Type*} [Fintype X] [DecidableEq X] {t Γ L lam g : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) (B B' : B_set)
    (j : TDesignRow X g L t) (m : {S : Finset X // #S = t + g} × Fin lam)
    (hinter : t + 1 ≤ #(m.1.1 ∩ B.1)) (hmsg : tDesignLambdaCandidatePDA g hB j B' = .msg m) :
    tDesignLambdaCandidatePDA g hB j B = .star := by
  rw [tDesignLambdaCandidatePDA_def] at hmsg
  by_cases hd' : Disjoint j.1.1 B'.1; swap; · simp [hd'] at hmsg
  simp only [hd', ↓reduceDIte, PDAEntry.msg.injEq] at hmsg
  have hs : j.1.1 ∪ blockSubset hB B' j.2 = m.1.1 := congrArg (fun p ↦ p.1.1) hmsg
  rw [tDesignLambdaCandidatePDA_eq_star_iff]; intro hdisj
  have hsub : m.1.1 ∩ B.1 ⊆ blockSubset hB B' j.2 := fun x hx ↦
    (Finset.mem_union.mp (hs ▸ (Finset.mem_inter.mp hx).1)).resolve_left fun hxD ↦
      Finset.disjoint_left.mp hdisj hxD (Finset.mem_inter.mp hx).2
  have hle := (Finset.card_le_card hsub).trans_eq (card_blockSubset hB B' j.2)
  omega

private lemma card_excluded_of_mem_blocks {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L lam g : ℕ} (hg : 1 ≤ g) {B_set : Finset (Finset X)}
    (hB : B_set.IsTDesign t Γ L lam) (S : {S : Finset X // #S = t + g}) :
    let k := #(B_set.filter (S.1 ⊆ ·))
    k ≤ lam ∧ ∀ r : Fin lam, lam - k ≤ r.1 →
      (S, r) ∉ usedLabels (tDesignLambdaCandidatePDA g hB) := by
  intro k
  obtain ⟨T₀, hT₀, hT₀card⟩ := Finset.exists_subset_card_eq (S.2.symm ▸ Nat.le_add_right t g)
  have hk_le : k ≤ lam := by
    rw [← hB.card_filter_subset_eq hT₀card]
    exact Finset.card_le_card fun B' hB' ↦ by
      rw [Finset.mem_filter] at hB' ⊢; exact ⟨hB'.1, hT₀.trans hB'.2⟩
  refine ⟨hk_le, fun r hr hmem ↦ ?_⟩
  rcases mem_usedLabels.mp hmem with ⟨j, B, hmsg⟩
  rw [tDesignLambdaCandidatePDA_def] at hmsg
  by_cases hd : Disjoint j.1.1 B.1; swap; · simp [hd] at hmsg
  simp only [hd, ↓reduceDIte, PDAEntry.msg.injEq] at hmsg
  have hs : j.1.1 ∪ blockSubset hB B j.2 = S.1 := congrArg (fun p ↦ p.1.1) hmsg
  have hocc : occRank B_set (Fintype.equivFinOfCardEq (Fintype.card_coe B_set))
      j.1.1 (blockSubset hB B j.2) B = r.1 := congrArg (fun p ↦ p.2.1) hmsg
  let eB := Fintype.equivFinOfCardEq (Fintype.card_coe B_set)
  let filt := Finset.univ.filter fun B' : B_set ↦
    eB B' < eB B ∧ blockSubset hB B j.2 ⊆ B'.1 ∧ Disjoint j.1.1 B'.1
  let goodBlocks : Finset (Finset X) := insert B.1 (filt.map (Function.Embedding.subtype _))
  let badBlocks : Finset (Finset X) := B_set.filter (S.1 ⊆ ·)
  have hsub_all : goodBlocks ∪ badBlocks ⊆ B_set.filter (blockSubset hB B j.2 ⊆ ·) := fun C hC ↦ by
    rcases Finset.mem_union.mp hC with hC1 | hC2
    · rcases Finset.mem_insert.mp hC1 with rfl | hC1'
      · exact Finset.mem_filter.mpr ⟨B.2, blockSubset_subset hB B j.2⟩
      · rcases Finset.mem_map.mp hC1' with ⟨B', hB', rfl⟩
        exact Finset.mem_filter.mpr ⟨B'.2, (Finset.mem_filter.mp hB').2.2.1⟩
    · rcases Finset.mem_filter.mp hC2 with ⟨hCB, hSC⟩
      exact Finset.mem_filter.mpr ⟨hCB, (Finset.subset_union_right.trans hs.le).trans hSC⟩
  have hdisj_gb : Disjoint goodBlocks badBlocks := Finset.disjoint_left.mpr fun C hC1 hC2 ↦ by
    obtain ⟨x, hxD⟩ := Finset.card_pos.mp (j.1.2 ▸ hg)
    have hxC : x ∈ C := (Finset.mem_filter.mp hC2).2 (hs ▸ Finset.mem_union_left _ hxD)
    rcases Finset.mem_insert.mp hC1 with rfl | hC1'
    · exact Finset.disjoint_left.mp hd hxD hxC
    · rcases Finset.mem_map.mp hC1' with ⟨B', hB', rfl⟩
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hB').2.2.2 hxD hxC
  have hB_not : B.1 ∉ filt.map (Function.Embedding.subtype _) := fun hmem ↦ by
    rcases Finset.mem_map.mp hmem with ⟨B', hB', hB'eq⟩
    have hlt := (Finset.mem_filter.mp hB').2.1
    rw [Subtype.ext hB'eq] at hlt; exact Nat.lt_irrefl _ hlt
  have hcard_le := Finset.card_le_card hsub_all
  rw [Finset.card_union_of_disjoint hdisj_gb, Finset.card_insert_of_notMem hB_not,
    Finset.card_map, hB.card_filter_subset_eq (card_blockSubset hB B j.2)] at hcard_le
  have hocc_eq : #filt = r.1 := hocc
  have hbad_eq : #badBlocks = k := rfl
  rw [hocc_eq, hbad_eq] at hcard_le; omega

/-- When `S.1 ⊆ B₀` for some block `B₀ ∈ B_set` and `1 ≤ g`, the top-rank pair `(S, lam - 1)` does
not occur in `tDesignLambdaCandidatePDA`. -/
theorem not_mem_usedLabels_tDesignLambdaCandidatePDA_of_subset {X : Type*} [Fintype X]
    [DecidableEq X] {t Γ L lam g : ℕ} (hg : 1 ≤ g) {B_set : Finset (Finset X)}
    (hB : B_set.IsTDesign t Γ L lam) {S : {S : Finset X // #S = t + g}}
    {B₀ : Finset X} (hB₀ : B₀ ∈ B_set) (hsub : S.1 ⊆ B₀) :
    (S, ⟨lam - 1, Nat.sub_lt hB.pos Nat.one_pos⟩) ∉
      usedLabels (tDesignLambdaCandidatePDA g hB) := by
  have hk : 1 ≤ #(B_set.filter (S.1 ⊆ ·)) :=
    Finset.card_pos.mpr ⟨B₀, Finset.mem_filter.mpr ⟨hB₀, hsub⟩⟩
  exact (card_excluded_of_mem_blocks hg hB S).2 ⟨lam - 1, Nat.sub_lt hB.pos Nat.one_pos⟩
    (by dsimp only; omega)

private lemma card_bad_pairs_eq {X : Type*} [Fintype X] [DecidableEq X] {t Γ L lam g : ℕ}
    (hg : 1 ≤ g) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) :
    #(Finset.univ.filter fun m : {S : Finset X // #S = t + g} × Fin lam ↦
        lam - #(B_set.filter (m.1.1 ⊆ ·)) ≤ m.2.1) = #B_set * L.choose (t + g) := by
  let k (S : {S : Finset X // #S = t + g}) : ℕ := #(B_set.filter (S.1 ⊆ ·))
  let fib (S : {S : Finset X // #S = t + g}) : Finset ({S : Finset X // #S = t + g} × Fin lam) :=
    (Finset.univ.filter fun r : Fin lam ↦ lam - k S ≤ r.1).map
      ⟨fun r ↦ (S, r), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  have hsplit : (Finset.univ.filter fun m : {S : Finset X // #S = t + g} × Fin lam ↦
      lam - k m.1 ≤ m.2.1) = (Finset.univ : Finset {S : Finset X // #S = t + g}).biUnion fib := by
    ext ⟨S, r⟩
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map]
    exact ⟨fun h ↦ ⟨S, ⟨r, h, rfl⟩⟩, by rintro ⟨S', r', h, heq⟩; cases heq; exact h⟩
  have hdisj_b : ((Finset.univ : Finset {S : Finset X // #S = t + g}) : Set _).PairwiseDisjoint
      fib := fun S₁ _ S₂ _ hne ↦ Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
    rcases Finset.mem_map.mp hm1 with ⟨r₁, _, rfl⟩
    rcases Finset.mem_map.mp hm2 with ⟨r₂, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm
  rw [hsplit, Finset.card_biUnion hdisj_b]
  have hterm : ∑ S : {S : Finset X // #S = t + g}, #(fib S) =
      ∑ S : {S : Finset X // #S = t + g}, k S := Finset.sum_congr rfl fun S _ ↦ by
    dsimp [fib]; rw [Finset.card_map]
    have hk_le : k S ≤ lam := (card_excluded_of_mem_blocks hg hB S).1
    refine (Finset.card_bij (fun r _ ↦ r.1 - (lam - k S))
      (fun r hr ↦ by rw [Finset.mem_filter] at hr; exact Finset.mem_range.mpr (by omega))
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by rw [Finset.mem_filter] at hr₁ hr₂; exact Fin.ext (by omega))
      fun i hi ↦ ?_).trans (Finset.card_range (k S))
    rw [Finset.mem_range] at hi
    exact ⟨⟨(lam - k S) + i, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp only; omega⟩, by simp⟩
  rw [hterm]
  calc
    ∑ S : {S : Finset X // #S = t + g}, #(B_set.filter (S.1 ⊆ ·))
        = ∑ S : {S : Finset X // #S = t + g}, ∑ B' ∈ B_set, if S.1 ⊆ B' then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
    _ = ∑ B' ∈ B_set, ∑ S : {S : Finset X // #S = t + g}, if S.1 ⊆ B' then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ B' ∈ B_set, #(Finset.univ.filter fun S : {S : Finset X // #S = t + g} ↦ S.1 ⊆ B') :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    _ = ∑ B' ∈ B_set, L.choose (t + g) := Finset.sum_congr rfl fun B' hB' ↦ by
          have hbij : #(Finset.univ.filter fun S : {S : Finset X // #S = t + g} ↦ S.1 ⊆ B') =
              #(B'.powersetCard (t + g)) :=
            Finset.card_bij (fun S _ ↦ S.1) (fun S hS ↦ Finset.mem_powersetCard.mpr
              ⟨(Finset.mem_filter.mp hS).2, S.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun S₀ hS₀ ↦ ⟨⟨S₀, (Finset.mem_powersetCard.mp hS₀).2⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hS₀).1⟩, rfl⟩)
          rw [hbij, Finset.card_powersetCard, hB.card_block hB']
    _ = #B_set * L.choose (t + g) := by simp

/-- Upper bound on the number of distinct message pairs appearing in `tDesignLambdaCandidatePDA`:
for `1 ≤ g`, at most `lam * Γ.choose (t + g) - #B_set * L.choose (t + g)` pairs occur. -/
theorem card_usedLabels_tDesignLambdaCandidatePDA_le {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L lam g : ℕ} (hg : 1 ≤ g) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) :
    #(usedLabels (tDesignLambdaCandidatePDA g hB)) ≤
      lam * Γ.choose (t + g) - #B_set * L.choose (t + g) := by
  let bad : Finset ({S : Finset X // #S = t + g} × Fin lam) :=
    Finset.univ.filter fun m ↦ lam - #(B_set.filter (m.1.1 ⊆ ·)) ≤ m.2.1
  have hdisj : Disjoint (usedLabels (tDesignLambdaCandidatePDA g hB)) bad :=
    Finset.disjoint_left.mpr fun m hm hbm ↦
      (card_excluded_of_mem_blocks hg hB m.1).2 m.2 (Finset.mem_filter.mp hbm).2 hm
  have hcard_univ : Fintype.card ({S : Finset X // #S = t + g} × Fin lam) =
      lam * Γ.choose (t + g) := by
    rw [Fintype.card_prod, card_subtype_finset_card, Fintype.card_fin, hB.card_ground, mul_comm]
  have hsum : #(usedLabels (tDesignLambdaCandidatePDA g hB)) + #bad ≤ lam * Γ.choose (t + g) := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hcard_univ, ← Finset.card_univ]
    exact Finset.card_le_univ _
  rw [card_bad_pairs_eq hg hB] at hsum; omega

/-- Compressing `tDesignLambdaCandidatePDA` yields a `(K, F, Z, S)` placement delivery array for
any `t-(Γ, L, lam)`-design with `1 ≤ t ≤ L` and `1 ≤ g ≤ Γ - L`. -/
theorem tDesignLambda_exists_isPDA {X : Type*} [Fintype X] {t Γ L lam g : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) (ht : 1 ≤ t) (htL : t ≤ L)
    (hg : 1 ≤ g) (hgL : g ≤ Γ - L) :
    ∃ (S : ℕ) (P : Matrix (TDesignRow X g L t) B_set (PDAEntry (Fin S))),
      0 < S ∧ S ≤ lam * Γ.choose (t + g) - #B_set * L.choose (t + g) ∧
      IsPDA #B_set (Γ.choose g * L.choose t)
        ((Γ.choose g - (Γ - L).choose g) * L.choose t) S P := by
  classical
  have hK : 0 < #B_set := Finset.card_pos.mpr (hB.nonempty (htL.trans (by omega)))
  have hZF := tDesign_Z_lt_F ht htL hg hgL
  have hZ := tDesign_pos_Z ht htL hg hgL
  exact ⟨#(usedLabels (tDesignLambdaCandidatePDA g hB)),
    compressPDA (tDesignLambdaCandidatePDA g hB),
    card_usedLabels_pos hK (Fintype.card_coe B_set) (by rw [card_tDesignRow, hB.card_ground])
      (tDesignLambdaCandidatePDA_c1 g hB) hZF,
    card_usedLabels_tDesignLambdaCandidatePDA_le hg hB,
    isPDA_compressPDA hK (hZ.trans hZF) hZ (Fintype.card_coe B_set)
      (by rw [card_tDesignRow, hB.card_ground]) (tDesignLambdaCandidatePDA_c1 g hB) hZF
      (tDesignLambdaCandidatePDA_c3 g hB)⟩

/-- Subtype of valid `(S, r)` message pairs for general-index `t`-design MDS compression,
satisfying `r < lam - #(B_set.filter (S ⊆ ·))`. -/
@[nolint defsWithUnderscore]
abbrev TDesignLambdaValidMsg {X : Type*} [DecidableEq X] (B_set : Finset (Finset X))
    (t g lam : ℕ) : Type _ :=
  {m : {S : Finset X // #S = t + g} × Fin lam // m.2.1 < lam - #(B_set.filter (m.1.1 ⊆ ·))}

private theorem card_tDesignLambdaValidMsg {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L lam g : ℕ} (hg : 1 ≤ g) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) :
    #B_set * L.choose (t + g) ≤ lam * Γ.choose (t + g) ∧
      Fintype.card (TDesignLambdaValidMsg B_set t g lam) =
        lam * Γ.choose (t + g) - #B_set * L.choose (t + g) := by
  let k (S : {S : Finset X // #S = t + g}) : ℕ := #(B_set.filter (S.1 ⊆ ·))
  let valid : Finset ({S : Finset X // #S = t + g} × Fin lam) :=
    Finset.univ.filter fun m ↦ m.2.1 < lam - k m.1
  have heq_card : Fintype.card (TDesignLambdaValidMsg B_set t g lam) = #valid :=
    Fintype.card_subtype _
  have hpart : #valid + #(Finset.univ.filter fun m : {S : Finset X // #S = t + g} × Fin lam ↦
      lam - k m.1 ≤ m.2.1) = lam * Γ.choose (t + g) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ({S : Finset X // #S = t + g} × Fin lam)))
      (p := fun m ↦ m.2.1 < lam - k m.1)
    simp only [not_lt] at h
    rwa [Finset.card_univ, Fintype.card_prod, card_subtype_finset_card, Fintype.card_fin,
      hB.card_ground, mul_comm] at h
  rw [card_bad_pairs_eq hg hB] at hpart; exact ⟨by omega, by omega⟩

/-- Normalized transmission load formula for a general-index `t-(Γ, L, lam)`-design MACC scheme
with `K` users and node-replication parameter `g`. -/
@[nolint defsWithUnderscore]
noncomputable def tDesignLambdaLoad (Γ L t lam K g : ℕ) : ℝ :=
  ((lam : ℝ) * (Γ.choose (t + g) : ℝ) -
    (lam : ℝ) * ∑ i ∈ Finset.Ico 1 g, (L.choose (t + i) : ℝ) * ((Γ - L).choose (g - i) : ℝ) -
    (K : ℝ) * (L.choose (t + g) : ℝ)) / ((Γ.choose g : ℝ) * (L.choose t : ℝ))

/-- Definitional unfolding of `tDesignLambdaLoad`. -/
theorem tDesignLambdaLoad_def (Γ L t lam K g : ℕ) :
    tDesignLambdaLoad Γ L t lam K g =
      ((lam : ℝ) * (Γ.choose (t + g) : ℝ) -
        (lam : ℝ) * ∑ i ∈ Finset.Ico 1 g, (L.choose (t + i) : ℝ) * ((Γ - L).choose (g - i) : ℝ) -
        (K : ℝ) * (L.choose (t + g) : ℝ)) / ((Γ.choose g : ℝ) * (L.choose t : ℝ)) := by rfl

private noncomputable def tDesignLambdaValidCandidatePDA {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L lam g : ℕ} (hg : 1 ≤ g) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) :
    Matrix (TDesignRow X g L t) B_set (PDAEntry (TDesignLambdaValidMsg B_set t g lam)) :=
  Matrix.of fun j B ↦ match h : tDesignLambdaCandidatePDA g hB j B with
    | .star => .star
    | .msg m => .msg ⟨m, by
        by_contra hge; push Not at hge
        exact (card_excluded_of_mem_blocks hg hB m.1).2 m.2 hge (mem_usedLabels.mpr ⟨j, B, h⟩)⟩

/-- Exact Vandermonde MDS-compressed MACC achievability for a general-index `t-(Γ, L, lam)`-design
`B_set` with `1 ≤ t ≤ L`, `1 ≤ g ≤ Γ - L`, `0 < N`, and either `g = 1`, `L < t + g`, or pairwise
block intersections at most `t`. -/
theorem tDesignLambda_macc_mds_achievable {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L lam N g : ℕ} {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam)
    (ht : 1 ≤ t) (htL : t ≤ L) (hg : 1 ≤ g) (hgL : g ≤ Γ - L) (hN : 0 < N)
    (hcond : g = 1 ∨ L < t + g ∨ ∀ B₁ ∈ B_set, ∀ B₂ ∈ B_set, B₁ ≠ B₂ → #(B₁ ∩ B₂) ≤ t) :
    IsExactMACCAchievable L #B_set Γ N (Subtype.val : B_set → Finset X)
      ((g : ℝ) / (Γ : ℝ) * (N : ℝ)) (tDesignLambdaLoad Γ L t lam #B_set g) := by
  classical
  have htΓ : t ≤ Γ := htL.trans (by omega)
  have hgΓ : g ≤ Γ := by omega
  obtain ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes (lam * 2 ^ Γ + 1)
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have _ : NeZero p := ⟨Nat.Prime.ne_zero hp_prime⟩
  have hI_le_p : Fintype.card (TDesignLambdaValidMsg B_set t g lam) ≤ p := by
    have h1 : Fintype.card (TDesignLambdaValidMsg B_set t g lam) ≤
        Fintype.card ({S : Finset X // #S = t + g} × Fin lam) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hsub : Fintype.card {S : Finset X // #S = t + g} ≤ Fintype.card (Finset X) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [Fintype.card_finset, hB.card_ground] at hsub
    have h2 : Fintype.card ({S : Finset X // #S = t + g} × Fin lam) ≤ lam * 2 ^ Γ := by
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm]; exact Nat.mul_le_mul_left lam hsub
    exact h1.trans (h2.trans (by omega))
  obtain ⟨α, hα⟩ := injective_into_zmod (I := TDesignLambdaValidMsg B_set t g lam) (p := p) hI_le_p
  let Qv := tDesignLambdaValidCandidatePDA hg hB
  let s'_base := ∑ i ∈ Finset.Ico 1 g, L.choose (t + i) * (Γ - L).choose (g - i)
  let s' := lam * s'_base
  let knownSet : B_set → Finset (TDesignLambdaValidMsg B_set t g lam) := fun B ↦
    Finset.univ.filter fun m ↦ t + 1 ≤ #(m.1.1.1 ∩ B.1) ∧ #(m.1.1.1 ∩ B.1) < t + g
  have hQstar : ∀ j B, Qv j B = .star ↔
      ∃ x ∈ B.1, tDesignNodePlacement X g L t j x = true := fun j B ↦ by
    rw [← inducedRetrieveArray_apply, ← tDesignLambdaCandidatePDA_eq_star_iff_retrieve g hB j B]
    dsimp [Qv, tDesignLambdaValidCandidatePDA]; split <;> simp_all
  have hC3 : ∀ (j₁ j₂ : TDesignRow X g L t) (B₁ B₂ : B_set)
      (m : TDesignLambdaValidMsg B_set t g lam),
      (j₁, B₁) ≠ (j₂, B₂) → Qv j₁ B₁ = .msg m → Qv j₂ B₂ = .msg m →
      j₁ ≠ j₂ ∧ B₁ ≠ B₂ ∧ Qv j₁ B₂ = .star ∧ Qv j₂ B₁ = .star := by
    intro j₁ j₂ B₁ B₂ m hne h1 h2; dsimp [Qv, tDesignLambdaValidCandidatePDA] at h1 h2
    split at h1; · simp at h1
    next m₁ hm1 =>
      split at h2; · simp at h2
      next m₂ hm2 =>
        obtain ⟨hj, hk, hs1, hs2⟩ := tDesignLambdaCandidatePDA_c3 g hB j₁ j₂ B₁ B₂ m.1 hne
          (congrArg Subtype.val (PDAEntry.msg.inj h1) ▸ hm1)
          (congrArg Subtype.val (PDAEntry.msg.inj h2) ▸ hm2)
        exact ⟨hj, hk, (hQstar j₁ B₂).mpr ((inducedRetrieveArray_apply _ _ _ _).mp
            ((tDesignLambdaCandidatePDA_eq_star_iff_retrieve g hB j₁ B₂).mp hs1)),
          (hQstar j₂ B₁).mpr ((inducedRetrieveArray_apply _ _ _ _).mp
            ((tDesignLambdaCandidatePDA_eq_star_iff_retrieve g hB j₂ B₁).mp hs2))⟩
  have hknown_card : ∀ B : B_set, #(knownSet B) = s' := fun B ↦ by
    let S_good : Finset (Finset X) := ((Finset.univ : Finset X).powersetCard (t + g)).filter
      fun S ↦ t + 1 ≤ #(S ∩ B.1) ∧ #(S ∩ B.1) < t + g
    have hbij : #(knownSet B) = #(S_good ×ˢ (Finset.univ : Finset (Fin lam))) := by
      refine Finset.card_bij (fun m _ ↦ (m.1.1.1, m.1.2))
        (fun m hm ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, m.1.1.2⟩, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _⟩)
        (fun m₁ _ m₂ _ heq ↦ Subtype.ext (Prod.ext (Subtype.ext (Prod.ext_iff.mp heq).1)
          (Prod.ext_iff.mp heq).2)) fun p hp ↦ ?_
      rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hp1', hlo, hhi⟩
      have hScard := (Finset.mem_powersetCard.mp hp1').2
      have hnot : ∀ B' ∈ B_set, ¬ p.1 ⊆ B' := by
        rcases hcond with rfl | h_or
        · omega
        · exact not_subset_block_of_inter_bounds_general (fun B' hB' ↦ hB.card_block hB') h_or
            B.2 hScard hlo hhi
      have hfilt_zero : #(B_set.filter (p.1 ⊆ ·)) = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hnot)
      exact ⟨⟨(⟨p.1, hScard⟩, p.2), by rw [hfilt_zero, Nat.sub_zero]; exact p.2.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩, rfl⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      card_inter_range_powersetCard hB.card_ground (hB.card_block B.2), mul_comm]
  have hknown_star : ∀ B, ∀ m ∈ knownSet B, ∀ j B', Qv j B' = .msg m → Qv j B = .star := by
    intro B m hm j B' hmsg; dsimp [Qv, tDesignLambdaValidCandidatePDA] at hmsg
    split at hmsg; · simp at hmsg
    next m' hm' =>
      have hstar := proposition_one_lambda hB B B' j m.1 (Finset.mem_filter.mp hm).2.1
        (congrArg Subtype.val (PDAEntry.msg.inj hmsg) ▸ hm')
      exact (hQstar j B).mpr ((inducedRetrieveArray_apply _ _ _ _).mp
        ((tDesignLambdaCandidatePDA_eq_star_iff_retrieve g hB j B).mp hstar))
  have hK_pos : 0 < #B_set := Finset.card_pos.mpr (hB.nonempty htΓ)
  have hF_pos : 0 < Γ.choose g * L.choose t := Nat.mul_pos (Nat.choose_pos hgΓ) (Nat.choose_pos htL)
  let Sch := maccSchemeOfCandidatePDAMDS (tDesignNodePlacement X g L t) Qv hB.card_ground
    (Fintype.card_coe B_set) (by rw [card_tDesignRow, hB.card_ground]) hK_pos hN hF_pos
    (fun B ↦ hB.card_block B.2) α hα hQstar hC3 knownSet (fun B ↦ (hknown_card B).ge) hknown_star
  have hreal := maccSchemeOfCandidatePDAMDS_realizes
    (Z_node := (Γ - 1).choose (g - 1) * L.choose t) (tDesignNodePlacement X g L t) Qv
    hB.card_ground (Fintype.card_coe B_set) (by rw [card_tDesignRow, hB.card_ground])
    hK_pos hN hF_pos (fun B ↦ hB.card_block B.2)
    (fun x ↦ (tDesignNodePlacement_card_col hB.card_ground hg x).le) α hα hQstar hC3
    knownSet (fun B ↦ (hknown_card B).ge) hknown_star
  obtain ⟨hle_bad, hcard_I⟩ := card_tDesignLambdaValidMsg hg hB
  have hs'_le : s' ≤ Fintype.card (TDesignLambdaValidMsg B_set t g lam) := by
    obtain ⟨B₀, hB₀⟩ := hB.nonempty htΓ
    exact (hknown_card ⟨B₀, hB₀⟩).symm.trans_le (Finset.card_le_univ _)
  have hR : (((Fintype.card (TDesignLambdaValidMsg B_set t g lam) - s' : ℕ) : ℝ) /
      ((Γ.choose g * L.choose t : ℕ) : ℝ)) = tDesignLambdaLoad Γ L t lam #B_set g := by
    rw [Nat.cast_sub hs'_le, hcard_I, Nat.cast_sub hle_bad]
    simp only [s', s'_base, tDesignLambdaLoad_def, Nat.cast_mul, Nat.cast_sum]; ring
  exact IsExactMACCAchievable.of_scheme Sch (hreal.mono (node_mem_ratio_eq htL hg hgΓ).le hR.le)

/-- Simple `2-(10, 7, 56)` design (`K = 120` blocks) on `Fin 10`, witnessing negative `R` in
un-repaired Eq. (46) at `g = 3`. -/
@[nolint defsWithUnderscore]
def completeTwoTenSevenBlocks : Finset (Finset (Fin 10)) :=
  (Finset.univ : Finset (Fin 10)).powersetCard 7

/-- `completeTwoTenSevenBlocks` is a `2-(10, 7, 56)` design of `120` blocks. -/
theorem isTDesign_completeTwoTenSevenBlocks :
    completeTwoTenSevenBlocks.IsTDesign 2 10 7 56 ∧ #completeTwoTenSevenBlocks = 120 := by
  have hB : completeTwoTenSevenBlocks.IsTDesign 2 10 7 (Nat.choose (10 - 2) (7 - 2)) := by
    simpa [completeTwoTenSevenBlocks] using
      Finset.isTDesign_powersetCard_univ (V := Fin 10) (t := 2) (k := 7) (by decide) (by decide)
  rw [show Nat.choose (10 - 2) (7 - 2) = 56 by decide] at hB
  have hcard : #completeTwoTenSevenBlocks = 120 := by
    rw [completeTwoTenSevenBlocks, Finset.card_powersetCard, Finset.card_fin]; decide
  exact ⟨hB, hcard⟩

/-- On `completeTwoTenSevenBlocks` at `g = 3`, `tDesignLambdaLoad 10 7 2 56 120 3 = -1 / 15 < 0`.
-/
theorem tDesignLambdaLoad_completeTwoTenSeven_neg :
    tDesignLambdaLoad 10 7 2 56 #completeTwoTenSevenBlocks 3 = -(1 : ℝ) / 15 ∧
      tDesignLambdaLoad 10 7 2 56 #completeTwoTenSevenBlocks 3 < 0 := by
  have hcard := isTDesign_completeTwoTenSevenBlocks.2
  have hsum : ∑ i ∈ Finset.Ico 1 3, (Nat.choose 7 (2 + i) : ℝ) *
      ((Nat.choose (10 - 7) (3 - i) : ℝ)) = 210 := by
    have hico : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hico, Finset.sum_pair (by decide), show Nat.choose 7 (2 + 1) = 35 by decide,
      show Nat.choose (10 - 7) (3 - 1) = 3 by decide, show Nat.choose 7 (2 + 2) = 35 by decide,
      show Nat.choose (10 - 7) (3 - 2) = 3 by decide]
    norm_num
  have hval : tDesignLambdaLoad 10 7 2 56 #completeTwoTenSevenBlocks 3 = -(1 : ℝ) / 15 := by
    rw [tDesignLambdaLoad_def, hcard, hsum, show Nat.choose 10 (2 + 3) = 252 by decide,
      show Nat.choose 7 (2 + 3) = 21 by decide, show Nat.choose 10 3 = 120 by decide,
      show Nat.choose 7 2 = 21 by decide]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

private lemma not_isMACCAchievable_of_load_neg {L K Γ N : ℕ} {X usr : Type*} [Fintype X]
    [Fintype usr] (B : usr → Finset X) (M R : ℝ) (hR : R < 0) :
    ¬ IsMACCAchievable L K Γ N B M R := by
  rw [isMACCAchievable_iff]; rintro ⟨_, hε⟩
  have hex := hε ((-R) / 2) (by linarith)
  obtain ⟨F, A, _, _, S, hReal⟩ := (isExactMACCAchievable_iff _ _ _ _ _ _ _).mp hex
  obtain ⟨_, _, hload⟩ := (MACCScheme.realizes_iff S M (R + (-R) / 2)).mp hReal
  have h0 : (0 : ℝ) ≤ S.worstCaseLoad := S.worstCaseLoad_nonneg
  linarith

/-- Closed genuine-carrier counterexample refuting the un-repaired Section VII Eq. (46) statement
without `hcond`: for `completeTwoTenSevenBlocks` (`2-(10, 7, 56)` design, `λ = 56 > 1`, `g = 3`),
`tDesignLambdaLoad` is `-1 / 15 < 0` and unachievable for every `N > 0`. -/
theorem not_isMACCAchievable_unrepaired_lambda_eq46 (N : ℕ) :
    ¬ IsMACCAchievable 7 #completeTwoTenSevenBlocks 10 N
        (Subtype.val : completeTwoTenSevenBlocks → Finset (Fin 10))
        ((3 : ℝ) / 10 * (N : ℝ))
        (tDesignLambdaLoad 10 7 2 56 #completeTwoTenSevenBlocks 3) :=
  not_isMACCAchievable_of_load_neg _ _ _ tDesignLambdaLoad_completeTwoTenSeven_neg.2

/-! ### 2. Index-`1` vs. index-`λ` load scaling and user-grouping replication -/

/-- Scaling identity: for `K = lam * K₁`, `tDesignLambdaLoad Γ L t lam (lam * K₁) g` equals `lam`
times `tDesignLoad Γ L t K₁ g`. -/
theorem tDesignLoad_lambda_eq_mul (Γ L t lam K₁ g : ℕ) :
    tDesignLambdaLoad Γ L t lam (lam * K₁) g = (lam : ℝ) * tDesignLoad Γ L t K₁ g := by
  simp only [tDesignLambdaLoad_def, tDesignLoad_def, Nat.cast_mul]; ring

/-- Given both a `t-(Γ, L, 1)`-design `B₁` and a `t-(Γ, L, lam)`-design `B_lam` with `t ≤ L`,
`#B_lam = lam * #B₁` and `tDesignLambdaLoad Γ L t lam #B_lam g = lam * tDesignLoad Γ L t #B₁ g`. -/
theorem tDesignLambdaLoad_of_isTDesign_eq_mul {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    {t Γ L lam : ℕ} {B₁ : Finset (Finset X₁)} {B_lam : Finset (Finset X₂)}
    (hB₁ : B₁.IsTDesign t Γ L 1) (hB_lam : B_lam.IsTDesign t Γ L lam) (htL : t ≤ L) (g : ℕ) :
    #B_lam = lam * #B₁ ∧
      tDesignLambdaLoad Γ L t lam #B_lam g = (lam : ℝ) * tDesignLoad Γ L t #B₁ g := by
  have h1 := hB₁.card_mul_choose_eq; rw [one_mul] at h1
  have hcard : #B_lam = lam * #B₁ := Nat.eq_of_mul_eq_mul_right (Nat.choose_pos htL)
    (by rw [hB_lam.card_mul_choose_eq, ← h1, mul_assoc])
  exact ⟨hcard, hcard ▸ tDesignLoad_lambda_eq_mul Γ L t lam #B₁ g⟩

private def replicateDeliverAux {L K Γ N F : ℕ} {X usr A : Type*} [Fintype X] [Fintype usr]
    {B : usr → Finset X} (a₀ : A) (S : MACCScheme L K Γ N F B A) {lam m : ℕ}
    (d : Fin lam × usr → Fin N) (W : Fin N → Fin F → A) (p : Fin lam × Fin m) : A :=
  if h : p.2.1 < S.broadcastLen (fun u ↦ d (p.1, u)) then
    S.deliver (fun u ↦ d (p.1, u)) W ⟨p.2.1, h⟩ else a₀

/-- User-replicated `(L, lam * K, Γ, N, F)` MACC scheme obtained by grouping `lam` copies of `S`
on the replicated access topology `fun p : Fin lam × usr ↦ B p.2`, keeping node placement unchanged
and delivering the `lam` user groups sequentially. -/
@[nolint defsWithUnderscore]
noncomputable def replicateUsersMACCScheme {L K Γ N F lam : ℕ} {X usr A : Type*}
    [Fintype X] [Fintype usr] {B : usr → Finset X} (hlam : 0 < lam) (a₀ : A)
    (S : MACCScheme L K Γ N F B A) :
    MACCScheme L (lam * K) Γ N F (fun p : Fin lam × usr ↦ B p.2) A :=
  let mLen (d : Fin lam × usr → Fin N) : ℕ :=
    (Finset.univ : Finset (Fin lam)).sup fun r ↦ S.broadcastLen (fun u ↦ d (r, u))
  { card_nodes := S.card_nodes
    card_users := by rw [Fintype.card_prod, Fintype.card_fin, S.card_users]
    pos_K := Nat.mul_pos hlam S.pos_K, pos_N := S.pos_N, pos_F := S.pos_F
    card_access := fun p ↦ S.card_access p.2
    nodeCacheSize := S.nodeCacheSize, placeNode := S.placeNode
    broadcastLen := fun d ↦ lam * mLen d
    deliver := fun d W idx ↦ replicateDeliverAux a₀ S d W (finProdFinEquiv.symm idx)
    decode := fun p d z b ↦
      have hle : S.broadcastLen (fun u ↦ d (p.1, u)) ≤ mLen d :=
        Finset.le_sup (f := fun r : Fin lam ↦ S.broadcastLen (fun u ↦ d (r, u)))
          (Finset.mem_univ p.1)
      S.decode p.2 (fun u ↦ d (p.1, u)) z fun i ↦ b (finProdFinEquiv (p.1, Fin.castLE hle i))
    decode_correct := fun W d ⟨r, u₀⟩ ↦ by
      dsimp only; rw [← S.decode_correct W (fun u ↦ d (r, u)) u₀]
      congr 1; ext i; rw [Equiv.symm_apply_apply]; simp [replicateDeliverAux, i.isLt] }

/-- If `S` realizes `(M, R)`, then `replicateUsersMACCScheme hlam a₀ S` realizes `(M, lam * R)`. -/
theorem replicateUsersMACCScheme_realizes {L K Γ N F lam : ℕ} {X usr A : Type*}
    [Fintype X] [Fintype usr] {B : usr → Finset X} (hlam : 0 < lam) (a₀ : A)
    {S : MACCScheme L K Γ N F B A} {M R : ℝ} (hS : S.Realizes M R) :
    (replicateUsersMACCScheme hlam a₀ S).Realizes M ((lam : ℝ) * R) := by
  obtain ⟨hM0, hcache, hload⟩ := (MACCScheme.realizes_iff S M R).mp hS
  rw [MACCScheme.realizes_iff]
  refine ⟨hM0, hcache, MACCScheme.worstCaseLoad_le_of_forall_le _ fun d ↦ ?_⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hlam⟩, Finset.mem_univ _⟩
    fun r : Fin lam ↦ S.broadcastLen (fun u ↦ d (r, u))
  change (((lam * (Finset.univ : Finset (Fin lam)).sup
      fun r ↦ S.broadcastLen (fun u ↦ d (r, u)) : ℕ) : ℝ) / (F : ℝ)) ≤ (lam : ℝ) * R
  rw [hr₀, Nat.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((S.broadcastLen_div_le_worstCaseLoad (fun u ↦ d (r₀, u))).trans hload) (Nat.cast_nonneg lam)

/-- Replicating the blocks of a `t-(Γ, L, 1)`-design `B_set` `lam` times (`0 < lam`) yields an
indexed family of `lam * #B_set` blocks in which every `t`-subset of `X` occurs `lam` times, and
grouping `lam` copies of the index-`1` MDS MACC scheme achieves memory `(g / Γ) * N` and load
`tDesignLambdaLoad Γ L t lam (lam * #B_set) g = lam * tDesignLoad Γ L t #B_set g`. -/
theorem replicated_tDesign_macc_achievable {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L lam N g : ℕ} {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    (ht : 1 ≤ t) (htL : t ≤ L) (hg : 1 ≤ g) (hgL : g ≤ Γ - L) (hN : 0 < N) (hlam : 0 < lam) :
    (∀ T : Finset X, #T = t →
      #(Finset.univ.filter fun p : Fin lam × B_set ↦ T ⊆ p.2.1) = lam) ∧
    IsExactMACCAchievable L (lam * #B_set) Γ N (fun p : Fin lam × B_set ↦ p.2.1)
      ((g : ℝ) / (Γ : ℝ) * (N : ℝ)) (tDesignLambdaLoad Γ L t lam (lam * #B_set) g) := by
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · have hprod : (Finset.univ.filter fun p : Fin lam × B_set ↦ T ⊆ p.2.1) =
        (Finset.univ : Finset (Fin lam)) ×ˢ (Finset.univ.filter fun B : B_set ↦ T ⊆ B.1) := by
      ext ⟨r, B⟩; simp
    have hcard_B : #(Finset.univ.filter fun B : B_set ↦ T ⊆ B.1) = 1 := by
      rw [← Finset.card_map (Function.Embedding.subtype _), show (Finset.univ.filter fun B : B_set ↦
        T ⊆ B.1).map (Function.Embedding.subtype _) = B_set.filter (T ⊆ ·) by
          ext B₀; simp [and_comm]]
      exact hB.card_filter_subset_eq hT
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, hcard_B, mul_one]
  · obtain ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes (2 ^ Γ + 1)
    let _ : Fact p.Prime := ⟨hp_prime⟩
    have hp_lt : 2 ^ Γ < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 ^ Γ)) hp_le
    have hrep := replicateUsersMACCScheme_realizes hlam (0 : ZMod p)
      (tDesignMDSMACCScheme_realizes hB ht htL hg hgL hN hp_lt)
    rw [← tDesignLoad_lambda_eq_mul Γ L t lam #B_set g] at hrep
    exact IsExactMACCAchievable.of_scheme
      (replicateUsersMACCScheme hlam (0 : ZMod p) (tDesignMDSMACCScheme hB ht htL hg hgL hN hp_lt))
      hrep

/-! ### 3. Concrete designs: Fano `2-(7, 3, 1)`, `AG(2, 3)` `2-(9, 3, 1)`, and `2-(7, 4, 2)` -/

private lemma card_blocks_eq_of_filter_empty {V : Type*} {B_set : Finset (Finset V)} {k : ℕ}
    (h : B_set.filter (fun β ↦ #β ≠ k) = ∅) : ∀ β ∈ B_set, #β = k := fun β hβ ↦ by
  by_contra hne; exact Finset.notMem_empty β (h ▸ Finset.mem_filter.mpr ⟨hβ, hne⟩)

/-- Fano plane `2-(7, 3, 1)` block design on `Fin 7` (zero-indexed from `{1..7}` as `0..6`):
`{{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}}`. -/
@[nolint defsWithUnderscore]
def fanoBlocks : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}}

theorem fanoBlocks_def : fanoBlocks =
    {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}} := by rfl

@[simp] theorem card_fanoBlocks : #fanoBlocks = 7 := by decide

/-- `fanoBlocks` is a `2-(7, 3, 1)`-design on `Fin 7`. -/
theorem isTDesign_fanoBlocks : fanoBlocks.IsTDesign 2 7 3 1 := by
  rw [Finset.isTDesign_iff]
  refine ⟨Fintype.card_fin 7, by decide, card_blocks_eq_of_filter_empty (by decide), fun T hT ↦ ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT
  exact (by decide : ∀ x ∈ (Finset.univ : Finset (Fin 7)), ∀ y ∈ (Finset.univ : Finset (Fin 7)),
    x ≠ y → #(fanoBlocks.filter ({x, y} ⊆ ·)) = 1) a (Finset.mem_univ a) b (Finset.mem_univ b) hab

/-- Unachievability of `(M, R) = (0, 0)` on the Fano `2-(7, 3, 1)` multiaccess topology. -/
theorem not_isMACCAchievable_fano_zero_zero (N : ℕ) :
    ¬ IsMACCAchievable 3 7 7 N (Subtype.val : fanoBlocks → Finset (Fin 7)) 0 0 :=
  not_isMACCAchievable_zero_zero (Subtype.val : fanoBlocks → Finset (Fin 7))

/-- Closed genuine-carrier counterexample on `fanoBlocks` (`t = 2, Γ = 7, L = 3, K = 7, N = 7`)
showing that the un-repaired convex hull including `g = 0` fails to be MACC achievable. -/
theorem not_isMACCAchievable_unrepaired_fano_convexHull :
    ¬ ∀ M R : ℝ, (M, R) ∈ convexHull ℝ (Set.range fun g : Fin (7 - 3 + 1) ↦
        ((g.1 : ℝ) / (7 : ℝ) * (7 : ℝ), tDesignLoad 7 3 2 #fanoBlocks g.1)) →
      IsMACCAchievable 3 #fanoBlocks 7 7 (Subtype.val : fanoBlocks → Finset (Fin 7)) M R :=
  not_isMACCAchievable_unrepaired_tDesign_convexHull isTDesign_fanoBlocks

/-- Affine plane `AG(2, 3)` `2-(9, 3, 1)` block design on `Fin 9` (zero-indexed from `{1..9}`). -/
@[nolint defsWithUnderscore]
def ag23Blocks : Finset (Finset (Fin 9)) :=
  {{0, 3, 6}, {1, 4, 7}, {2, 5, 8}, {0, 1, 2}, {3, 4, 5}, {6, 7, 8},
   {0, 5, 7}, {1, 3, 8}, {2, 4, 6}, {0, 4, 8}, {1, 5, 6}, {2, 3, 7}}

theorem ag23Blocks_def : ag23Blocks =
    {{0, 3, 6}, {1, 4, 7}, {2, 5, 8}, {0, 1, 2}, {3, 4, 5}, {6, 7, 8},
     {0, 5, 7}, {1, 3, 8}, {2, 4, 6}, {0, 4, 8}, {1, 5, 6}, {2, 3, 7}} := by rfl

@[simp] theorem card_ag23Blocks : #ag23Blocks = 12 := by decide

/-- `ag23Blocks` is a `2-(9, 3, 1)`-design on `Fin 9`. -/
theorem isTDesign_ag23Blocks : ag23Blocks.IsTDesign 2 9 3 1 := by
  rw [Finset.isTDesign_iff]
  refine ⟨Fintype.card_fin 9, by decide, card_blocks_eq_of_filter_empty (by decide), fun T hT ↦ ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT
  exact (by decide : ∀ x ∈ (Finset.univ : Finset (Fin 9)), ∀ y ∈ (Finset.univ : Finset (Fin 9)),
    x ≠ y → #(ag23Blocks.filter ({x, y} ⊆ ·)) = 1) a (Finset.mem_univ a) b (Finset.mem_univ b) hab

private lemma card_fiber_tDesignLambdaCandidatePDA_at_one {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L lam : ℕ} {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam)
    (m : {S : Finset X // #S = t + 1} × Fin lam) :
    #(Finset.univ.filter fun jb : TDesignRow X 1 L t × B_set ↦
        tDesignLambdaCandidatePDA 1 hB jb.1 jb.2 = .msg m) ≤ t + 1 := by
  let eB := Fintype.equivFinOfCardEq (Fintype.card_coe B_set)
  have hsub : Finset.univ.image (fun jb : TDesignRow X 1 L t × B_set ↦ jb.1.1.1) ⊆
      (Finset.univ : Finset (Finset X)) := Finset.subset_univ _
  let fib := Finset.univ.filter fun jb : TDesignRow X 1 L t × B_set ↦
    tDesignLambdaCandidatePDA 1 hB jb.1 jb.2 = .msg m
  have hinj : ∀ jb₁ ∈ fib, ∀ jb₂ ∈ fib,
      jb₁.1.1.1 = jb₂.1.1.1 → jb₁ = jb₂ := fun ⟨j₁, B₁⟩ h₁ ⟨j₂, B₂⟩ h₂ hDeq ↦ by
    by_contra hne
    have hc3 := tDesignLambdaCandidatePDA_c3 1 hB j₁ j₂ B₁ B₂ m hne
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
    have hm1 := (Finset.mem_filter.mp h₁).2
    have hm2 := (Finset.mem_filter.mp h₂).2
    rw [tDesignLambdaCandidatePDA_def] at hm1 hm2
    by_cases hd1 : Disjoint j₁.1.1 B₁.1; swap; · simp [hd1] at hm1
    by_cases hd2 : Disjoint j₂.1.1 B₂.1; swap; · simp [hd2] at hm2
    simp only [hd1, hd2, ↓reduceDIte, PDAEntry.msg.injEq] at hm1 hm2
    have hs1 : j₁.1.1 ∪ blockSubset hB B₁ j₁.2 = m.1.1 := congrArg (fun p ↦ p.1.1) hm1
    have hs2 : j₂.1.1 ∪ blockSubset hB B₂ j₂.2 = m.1.1 := congrArg (fun p ↦ p.1.1) hm2
    have hocc1 : occRank B_set eB j₁.1.1 (blockSubset hB B₁ j₁.2) B₁ = m.2.1 :=
      congrArg (fun p ↦ p.2.1) hm1
    have hocc2 : occRank B_set eB j₂.1.1 (blockSubset hB B₂ j₂.2) B₂ = m.2.1 :=
      congrArg (fun p ↦ p.2.1) hm2
    have hReq : blockSubset hB B₁ j₁.2 = blockSubset hB B₂ j₂.2 := by
      have hu : j₁.1.1 ∪ blockSubset hB B₁ j₁.2 = j₁.1.1 ∪ blockSubset hB B₂ j₂.2 := by
        rw [hs1, ← hs2, hDeq]
      have hdiff := congrArg (· \ j₁.1.1) hu
      rwa [Finset.union_sdiff_cancel_left (hd1.mono_right (blockSubset_subset hB B₁ j₁.2)),
        Finset.union_sdiff_cancel_left (hDeq ▸ hd2.mono_right (blockSubset_subset hB B₂ j₂.2))]
        at hdiff
    have hBeq : B₁ = B₂ := by
      rcases lt_trichotomy (eB B₁) (eB B₂) with hlt | heq | hgt
      · have hlo := occRank_strictMono B_set eB j₁.1.1 (blockSubset hB B₁ j₁.2)
          ⟨blockSubset_subset hB B₁ j₁.2, hd1⟩ hlt
        rw [hocc1, hDeq, hReq, hocc2] at hlo; exact False.elim (Nat.lt_irrefl _ hlo)
      · exact eB.injective heq
      · have hlo := occRank_strictMono B_set eB j₂.1.1 (blockSubset hB B₂ j₂.2)
          ⟨blockSubset_subset hB B₂ j₂.2, hd2⟩ hgt
        rw [hocc2, ← hDeq, ← hReq, hocc1] at hlo; exact False.elim (Nat.lt_irrefl _ hlo)
    subst hBeq
    exact hne (Prod.ext (Prod.ext (Subtype.ext hDeq) (blockSubset_injective hB B₁ hReq)) rfl)
  have himg_sub : fib.image (fun jb ↦ jb.1.1.1) ⊆ m.1.1.powersetCard 1 := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨⟨j, B⟩, hjb, rfl⟩
    have hm := (Finset.mem_filter.mp hjb).2
    rw [tDesignLambdaCandidatePDA_def] at hm
    by_cases hd : Disjoint j.1.1 B.1; swap; · simp [hd] at hm
    simp only [hd, ↓reduceDIte, PDAEntry.msg.injEq] at hm
    have hs : j.1.1 ∪ blockSubset hB B j.2 = m.1.1 := congrArg (fun p ↦ p.1.1) hm
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left.trans hs.le, j.1.2⟩
  calc #fib = #(fib.image fun jb ↦ jb.1.1.1) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(m.1.1.powersetCard 1) := Finset.card_le_card himg_sub
    _ = t + 1 := by rw [Finset.card_powersetCard, m.1.2, Nat.choose_one_right]

private lemma card_usedLabels_at_one_ge {X : Type*} [Fintype X] [DecidableEq X]
    {t Γ L lam : ℕ} {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L lam) :
    #B_set * (Γ.choose 1 * L.choose t - (Γ.choose 1 - (Γ - L).choose 1) * L.choose t) ≤
      (t + 1) * #(usedLabels (tDesignLambdaCandidatePDA 1 hB)) := by
  let Q := tDesignLambdaCandidatePDA 1 hB
  let nonstar : Finset (TDesignRow X 1 L t × B_set) :=
    Finset.univ.filter fun jb ↦ Q jb.1 jb.2 ≠ .star
  have hnonstar_eq : #nonstar =
      #B_set * (Γ.choose 1 * L.choose t - (Γ.choose 1 - (Γ - L).choose 1) * L.choose t) := by
    have hsplit : nonstar = Finset.univ.biUnion fun B : B_set ↦
        (Finset.univ.filter fun j : TDesignRow X 1 L t ↦ Q j B ≠ .star).map
          ⟨fun j ↦ (j, B), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
      ext ⟨j, B⟩
      simp only [nonstar, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      exact ⟨fun h ↦ ⟨B, j, h, rfl⟩, fun ⟨B', j', h', heq⟩ ↦ by cases heq; exact h'⟩
    have hdisj : ((Finset.univ : Finset B_set) : Set _).PairwiseDisjoint fun B : B_set ↦
        (Finset.univ.filter fun j : TDesignRow X 1 L t ↦ Q j B ≠ .star).map
          ⟨fun j ↦ (j, B), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
      intro B₁ _ B₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro jb h1 h2
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, h2e⟩
      exact hne (congrArg Prod.snd h2e).symm
    rw [hsplit, Finset.card_biUnion hdisj]
    have hcol : ∀ B : B_set,
        #(Finset.univ.filter fun j : TDesignRow X 1 L t ↦ Q j B ≠ .star) =
          Γ.choose 1 * L.choose t - (Γ.choose 1 - (Γ - L).choose 1) * L.choose t := fun B ↦ by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (TDesignRow X 1 L t))) (p := fun j ↦ Q j B = .star)
      rw [tDesignLambdaCandidatePDA_c1 1 hB B, Finset.card_univ, card_tDesignRow,
        hB.card_ground] at hpart
      have hle_c : (Γ.choose 1 - (Γ - L).choose 1) * L.choose t ≤ Γ.choose 1 * L.choose t :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      exact Nat.eq_sub_of_add_eq' (hpart.symm ▸ rfl)
    simp_rw [Finset.card_map, hcol]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  have hbi : nonstar = (usedLabels Q).biUnion fun m ↦
      Finset.univ.filter fun jb : TDesignRow X 1 L t × B_set ↦ Q jb.1 jb.2 = .msg m := by
    ext ⟨j, B⟩; simp only [nonstar, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, mem_usedLabels]
    constructor
    · intro hne
      cases hq : Q j B with
      | star => exact False.elim (hne hq)
      | msg m => exact ⟨m, ⟨j, B, hq⟩, rfl⟩
    · rintro ⟨m, _, hm⟩; simp [hm]
  have hcalc : #nonstar ≤ ∑ _ ∈ usedLabels Q, (t + 1) := by
    rw [hbi]
    exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun m _ ↦ card_fiber_tDesignLambdaCandidatePDA_at_one hB m)
  rw [Finset.sum_const, smul_eq_mul, mul_comm, hnonstar_eq] at hcalc
  exact hcalc

/-- At `g = 1`, `fanoBlocks` yields an exact `(7, 21, 9, 28)` placement delivery array. -/
theorem fano_sketch1_exists_isPDA :
    ∃ P : Matrix (Fin 21) (Fin 7) (PDAEntry (Fin 28)), IsPDA 7 21 9 28 P := by
  have hge := card_usedLabels_at_one_ge isTDesign_fanoBlocks
  have hle := card_usedLabels_tDesignLambdaCandidatePDA_le (g := 1) (by decide) isTDesign_fanoBlocks
  rw [card_fanoBlocks] at hge hle
  have h71 : Nat.choose 7 1 = 7 := by decide
  have h32 : Nat.choose 3 2 = 3 := by decide
  have h41 : Nat.choose (7 - 3) 1 = 4 := by decide
  have hS : #(usedLabels (tDesignLambdaCandidatePDA 1 isTDesign_fanoBlocks)) = 28 := by
    rw [h71, h32, h41] at hge
    rw [show Nat.choose 7 (2 + 1) = 35 by decide, show Nat.choose 3 (2 + 1) = 1 by decide] at hle
    omega
  have hPDA₁ := tDesign_isPDA_compressPDA isTDesign_fanoBlocks (g := 1)
    (by decide) (by decide) (by decide) (by decide)
  have hrow : Nat.choose 7 1 * Nat.choose 3 2 = 21 := by decide
  have hcol : #fanoBlocks = 7 := card_fanoBlocks
  have hS' : #(usedLabels (tDesignCandidatePDA 1 isTDesign_fanoBlocks)) = 28 := by
    have h1 : #(usedLabels (tDesignCandidatePDA 1 isTDesign_fanoBlocks)) =
        #(usedLabels (tDesignLambdaCandidatePDA 1 isTDesign_fanoBlocks)) := by
      refine Finset.card_bij (fun S _ ↦ (S, ⟨0, Nat.one_pos⟩))
        (fun S hS ↦ by
          rcases mem_usedLabels.mp hS with ⟨j, B, hm⟩
          refine mem_usedLabels.mpr ⟨j, B, ?_⟩
          rw [tDesignCandidatePDA_def] at hm; rw [tDesignLambdaCandidatePDA_def]
          by_cases hd : Disjoint j.1.1 B.1; swap; · simp [hd] at hm
          simp only [hd, ↓reduceDIte, PDAEntry.msg.injEq] at hm ⊢
          exact Prod.ext (Subtype.ext (congrArg Subtype.val hm)) (Fin.ext (by
            have hlt := occRank_lt_lam isTDesign_fanoBlocks
              (Fintype.equivFinOfCardEq (Fintype.card_coe fanoBlocks))
              j.1.1 (blockSubset isTDesign_fanoBlocks B j.2)
              (card_blockSubset isTDesign_fanoBlocks B j.2) B
              (blockSubset_subset isTDesign_fanoBlocks B j.2)
            omega)))
        (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)
        (fun m hm ↦ by
          rcases mem_usedLabels.mp hm with ⟨j, B, hm'⟩
          refine ⟨m.1, mem_usedLabels.mpr ⟨j, B, ?_⟩, Prod.ext rfl (Fin.ext ?_)⟩
          · rw [tDesignLambdaCandidatePDA_def] at hm'; rw [tDesignCandidatePDA_def]
            by_cases hd : Disjoint j.1.1 B.1; swap; · simp [hd] at hm'
            simp only [hd, ↓reduceDIte, PDAEntry.msg.injEq] at hm' ⊢
            exact Subtype.ext (congrArg (fun p ↦ p.1.1) hm')
          · exact (Nat.lt_one_iff.mp m.2.isLt).symm)
    omega
  let eRow : TDesignRow (Fin 7) 1 3 2 ≃ Fin 21 :=
    Fintype.equivFinOfCardEq (by rw [card_tDesignRow, Fintype.card_fin, hrow])
  let eCol : fanoBlocks ≃ Fin 7 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcol])
  have hcast : ∀ {S' : ℕ} (hS'' : S' = 28) {P : Matrix (Fin 21) (Fin 7) (PDAEntry (Fin S'))},
      IsPDA #fanoBlocks (7 * 3) ((7 - 4) * 3) S' P →
      ∃ P' : Matrix (Fin 21) (Fin 7) (PDAEntry (Fin 28)), IsPDA 7 21 9 28 P' := by
    rintro S' rfl P hP
    exact ⟨P, by simpa only [hcol] using hP⟩
  exact hcast hS' (by simpa only [h71, h32, h41] using hPDA₁.reindex eRow eCol)

/-- At `g = 1`, Sketch 1 realizes a `(7, M', N)` shared-link scheme with `M'/N = 3 / 7` (`M =
(3 / 7) * N`) and load `4 / 3`. -/
theorem fano_sketch1_sharedLink_achievable {N : ℕ} (hN : 0 < N) :
    IsExactSharedLinkAchievable 7 N ((3 : ℝ) / 7 * (N : ℝ)) ((4 : ℝ) / 3) := by
  obtain ⟨P, hPDA⟩ := fano_sketch1_exists_isPDA
  have hach := IsExactSharedLinkAchievable.of_isPDA hPDA hN
  rwa [show ((9 : ℕ) : ℝ) / ((21 : ℕ) : ℝ) = (3 : ℝ) / 7 by norm_num,
    show ((28 : ℕ) : ℝ) / ((21 : ℕ) : ℝ) = (4 : ℝ) / 3 by norm_num] at hach

/-- The coded caching gain `K * (F - Z) / S` of Sketch 1's `(7, 21, 9, 28)` PDA equals `3`. -/
theorem fano_sketch1_codedGain_eq : 7 * (21 - 9) / 28 = 3 := by decide

/-- At `g = 1` and `N = 7`, `fanoBlocks` achieves `(M, R) = (1, 4 / 3)`. -/
theorem fano_sketch1_macc_achievable :
    IsExactMACCAchievable 3 7 7 7 (Subtype.val : fanoBlocks → Finset (Fin 7)) 1 ((4 : ℝ) / 3) := by
  have h := theorem_tDesign_macc_point isTDesign_fanoBlocks (g := 1) (N := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht : tDesignLoad 7 3 2 #fanoBlocks 1 = (4 : ℝ) / 3 := by
    rw [tDesignLoad_def, card_fanoBlocks]
    simp only [Nat.reduceAdd, Finset.Ico_self, Finset.sum_empty, sub_zero]
    rw [show Nat.choose 7 3 = 35 by decide, show Nat.choose 3 3 = 1 by decide,
      show Nat.choose 7 1 = 7 by decide, show Nat.choose 3 2 = 3 by decide]; norm_num
  rwa [show ((1 : ℕ) : ℝ) / ((7 : ℕ) : ℝ) * ((7 : ℕ) : ℝ) = 1 by norm_num, ht, card_fanoBlocks] at h

/-- Complement biplane `2-(7, 4, 2)` block design on `Fin 7` (zero-indexed from `{1..7}`). -/
@[nolint defsWithUnderscore]
def fanoComplBlocks : Finset (Finset (Fin 7)) :=
  {{0, 1, 2, 4}, {1, 2, 3, 5}, {2, 3, 4, 6}, {3, 4, 5, 0},
   {4, 5, 6, 1}, {5, 6, 0, 2}, {6, 0, 1, 3}}

theorem fanoComplBlocks_def : fanoComplBlocks =
    {{0, 1, 2, 4}, {1, 2, 3, 5}, {2, 3, 4, 6}, {3, 4, 5, 0},
     {4, 5, 6, 1}, {5, 6, 0, 2}, {6, 0, 1, 3}} := by rfl

@[simp] theorem card_fanoComplBlocks : #fanoComplBlocks = 7 := by decide

/-- `fanoComplBlocks` is a `2-(7, 4, 2)`-design on `Fin 7`. -/
theorem isTDesign_fanoComplBlocks : fanoComplBlocks.IsTDesign 2 7 4 2 := by
  rw [Finset.isTDesign_iff]
  refine ⟨Fintype.card_fin 7, by decide, card_blocks_eq_of_filter_empty (by decide), fun T hT ↦ ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT
  exact (by decide : ∀ x ∈ (Finset.univ : Finset (Fin 7)), ∀ y ∈ (Finset.univ : Finset (Fin 7)),
    x ≠ y → #(fanoComplBlocks.filter ({x, y} ⊆ ·)) = 2) a (Finset.mem_univ a) b
    (Finset.mem_univ b) hab

/-- Although a `2-(7, 4, 2)`-design exists (`isTDesign_fanoComplBlocks`), no `2-(7, 4, 1)`-design
exists on any `7`-point set because `Nat.choose 4 2 = 6` does not divide `Nat.choose 7 2 = 21`. -/
theorem not_exists_isTDesign_two_seven_four_one {X : Type*} [Fintype X] :
    ¬ ∃ B₁ : Finset (Finset X), B₁.IsTDesign 2 7 4 1 := by
  rintro ⟨B₁, hB₁⟩; have hmul := hB₁.card_mul_choose_eq
  rw [show Nat.choose 4 2 = 6 by decide, show 1 * Nat.choose 7 2 = 21 by decide] at hmul; omega

/-- Distinct blocks of the symmetric biplane `fanoComplBlocks` intersect in at most `2` points. -/
theorem fanoCompl_inter_le_two :
    ∀ B₁ ∈ fanoComplBlocks, ∀ B₂ ∈ fanoComplBlocks, B₁ ≠ B₂ → #(B₁ ∩ B₂) ≤ 2 := by
  have hmem : ∀ B : Finset (Fin 7), B ∈ fanoComplBlocks →
      B = {0, 1, 2, 4} ∨ B = {1, 2, 3, 5} ∨ B = {2, 3, 4, 6} ∨ B = {3, 4, 5, 0} ∨
      B = {4, 5, 6, 1} ∨ B = {5, 6, 0, 2} ∨ B = {6, 0, 1, 3} := fun B hB ↦ by
    simpa [fanoComplBlocks_def] using hB
  intro B₁ h1 B₂ h2 hne
  rcases hmem B₁ h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hmem B₂ h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact False.elim (hne rfl) | decide

/-- At `g = 1`, `fanoComplBlocks` yields an exact `(7, 42, 24, 42)` PDA. -/
theorem fanoCompl_exists_isPDA :
    ∃ P : Matrix (TDesignRow (Fin 7) 1 4 2) fanoComplBlocks (PDAEntry (Fin 42)),
      IsPDA 7 42 24 42 P := by
  have hge := card_usedLabels_at_one_ge isTDesign_fanoComplBlocks
  have hle := card_usedLabels_tDesignLambdaCandidatePDA_le (g := 1) (by decide)
    isTDesign_fanoComplBlocks
  rw [card_fanoComplBlocks] at hge hle
  have hS : #(usedLabels (tDesignLambdaCandidatePDA 1 isTDesign_fanoComplBlocks)) = 42 := by
    rw [show Nat.choose 7 1 = 7 by decide, show Nat.choose 4 2 = 6 by decide,
      show Nat.choose (7 - 4) 1 = 3 by decide] at hge
    rw [show Nat.choose 7 (2 + 1) = 35 by decide, show Nat.choose 4 (2 + 1) = 4 by decide] at hle
    omega
  have hPDA : IsPDA #fanoComplBlocks (Nat.choose 7 1 * Nat.choose 4 2)
      ((Nat.choose 7 1 - Nat.choose (7 - 4) 1) * Nat.choose 4 2)
      #(usedLabels (tDesignLambdaCandidatePDA 1 isTDesign_fanoComplBlocks))
      (compressPDA (tDesignLambdaCandidatePDA 1 isTDesign_fanoComplBlocks)) :=
    isPDA_compressPDA (by rw [card_fanoComplBlocks]; decide) (by decide) (by decide)
      (Fintype.card_coe fanoComplBlocks) (by rw [card_tDesignRow, Fintype.card_fin])
      (tDesignLambdaCandidatePDA_c1 1 isTDesign_fanoComplBlocks) (by decide)
      (tDesignLambdaCandidatePDA_c3 1 isTDesign_fanoComplBlocks)
  have hcast : ∀ {S' : ℕ} (hS' : S' = 42)
      {P : Matrix (TDesignRow (Fin 7) 1 4 2) fanoComplBlocks (PDAEntry (Fin S'))},
      IsPDA #fanoComplBlocks (Nat.choose 7 1 * Nat.choose 4 2)
        ((Nat.choose 7 1 - Nat.choose (7 - 4) 1) * Nat.choose 4 2) S' P →
      ∃ P' : Matrix (TDesignRow (Fin 7) 1 4 2) fanoComplBlocks (PDAEntry (Fin 42)),
        IsPDA 7 42 24 42 P' := by
    rintro S' rfl P hP
    have h42 : Nat.choose 7 1 * Nat.choose 4 2 = 42 := by decide
    have h24 : (Nat.choose 7 1 - Nat.choose (7 - 4) 1) * Nat.choose 4 2 = 24 := by decide
    exact ⟨P, by simpa only [card_fanoComplBlocks, h42, h24] using hP⟩
  exact hcast hS hPDA

/-- At `g = 1`, `fanoComplBlocks` realizes a `(7, M', N)` shared-link scheme with `M'/N = 4 / 7`
(`M = (4 / 7) * N`) and load `1`. -/
theorem fanoCompl_sharedLink_achievable {N : ℕ} (hN : 0 < N) :
    IsExactSharedLinkAchievable 7 N ((4 : ℝ) / 7 * (N : ℝ)) 1 := by
  obtain ⟨P, hPDA⟩ := fanoCompl_exists_isPDA
  have hach := IsExactSharedLinkAchievable.of_isPDA hPDA hN
  rwa [show ((24 : ℕ) : ℝ) / ((42 : ℕ) : ℝ) = (4 : ℝ) / 7 by norm_num,
    show ((42 : ℕ) : ℝ) / ((42 : ℕ) : ℝ) = 1 by norm_num] at hach

/-- At `g = 1` and `N = 7`, `fanoComplBlocks` achieves `(M, R) = (1, 1)`. -/
theorem fanoCompl_macc_achievable :
    IsExactMACCAchievable 4 7 7 7 (Subtype.val : fanoComplBlocks → Finset (Fin 7)) 1 1 := by
  have h := tDesignLambda_macc_mds_achievable isTDesign_fanoComplBlocks (g := 1) (N := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
  have ht : tDesignLambdaLoad 7 4 2 2 #fanoComplBlocks 1 = 1 := by
    rw [tDesignLambdaLoad_def, card_fanoComplBlocks]
    simp only [Nat.reduceAdd, Finset.Ico_self, Finset.sum_empty, mul_zero, sub_zero]
    rw [show Nat.choose 7 3 = 35 by decide, show Nat.choose 4 3 = 4 by decide,
      show Nat.choose 7 1 = 7 by decide, show Nat.choose 4 2 = 6 by decide]; norm_num
  rwa [show ((1 : ℕ) : ℝ) / ((7 : ℕ) : ℝ) * ((7 : ℕ) : ℝ) = 1 by norm_num, ht, card_fanoComplBlocks]
    at h

end Papers.arxiv_2310_20239
