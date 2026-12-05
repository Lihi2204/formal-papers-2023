/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josua Illian, Li Li, "Gr\"obner bases for
   bipartite determinantal ideals", arXiv:2305.01724 (v3), https://arxiv.org/abs/2305.01724v3, DOI:
   https://doi.org/10.1080/00927872.2024.2372686. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01724.DefectTransplant

/-!
# Adjacency and Transplant Constructions for Single and Bipartite Minors

This module proves the two transplant propositions showing that adjacency rules out defects (in
a single vertex matrix `A_γ`) and bipartite violations (between a sink matrix `A_{γ₁}` and a
source matrix `A_{γ₂}`):

1. **Single-matrix transplants:** Starting from a maximal defect `(m_j, n_k, n_r, m_s, m_t)`
   and choosing `y₁ = min s w₁ - j`, `y₂ = min r w₂ - k`, replacing the shorter contiguous block
   of diagonal variables produces a minor `P ∈ D_u^L(A_γ)` (`L = lcm(LM(M), LM(N))`) satisfying
   `d(M, P) + d(P, N) = d(M, N)` with `0 < d(M, P)` and `0 < d(P, N)`
   (`exists_divMinor_lt_distance_of_isDefective`). In particular, `A`-adjacent (and even
   `D_u^L(A_γ)`-adjacent) minors are never defective (`not_isDefective_of_isAAdjacent`,
   `not_isDefective_of_isAAdjacentInL`).

2. **Bipartite transplants:** Starting from a violation `(m_j, n_k, m_t = n_{t'})` minimizing `t`
   and `(j, k)` between a sink minor `M ∈ D_u(A_{γ₁})` and a source minor `N ∈ D_v(A_{γ₂})`,
   transplanting the shorter section (`t - j ≤ t' - k` into `M`, or `t' - k < t - j` into `N`)
   yields a minor in `D_u^L(A_{γ₁})` or `D_v^L(A_{γ₂})` strictly closer to the opposite minor
   (`exists_divMinor_lt_distance_of_hasViolation`). Consequently, `(A, B)`-adjacent minors admit
   no violations (`not_hasViolation_of_isABAdjacent`).

## Main declarations

* `Papers.arxiv_2305_01724.exists_divMinor_lt_distance_of_isDefective`
* `Papers.arxiv_2305_01724.not_isDefective_of_isAAdjacentInL`
* `Papers.arxiv_2305_01724.not_isDefective_of_isAAdjacent`
* `Papers.arxiv_2305_01724.exists_divMinor_lt_distance_of_hasViolation`
* `Papers.arxiv_2305_01724.not_hasViolation_of_isABAdjacent`

## Source correspondence

Corresponds to `arXiv:2305.01724v3` (`main.tex`), Sections 2.7
and 2.8:
* Proposition  → `not_isDefective_of_isAAdjacent`,
  `not_isDefective_of_isAAdjacentInL`, `exists_divMinor_lt_distance_of_isDefective`.
* Proposition  → `not_hasViolation_of_isABAdjacent`,
  `exists_divMinor_lt_distance_of_hasViolation`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01724

open MvPolynomial Finset
open scoped MonomialOrder symmDiff

/-! ### Section 1: Single-matrix transplants (`notdefective`) -/

section SingleTransplant

section CoordinateTransplant

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

private theorem coord_transplant_of_maximalDefectTypeI_le {u : ℕ}
    (ptsM ptsN : Fin u → α × β)
    (hM_fst : StrictMono (Prod.fst ∘ ptsM)) (hM_snd : StrictMono (Prod.snd ∘ ptsM))
    (hN_fst : StrictMono (Prod.fst ∘ ptsN)) (hN_snd : StrictMono (Prod.snd ∘ ptsN))
    (j s t k r t' : Fin u) (ht_eq : ptsM t = ptsN t')
    (hmax : IsMaximalDefectTypeI (Finset.univ.image ptsM) (Finset.univ.image ptsN)
      (ptsM j) (ptsN k) (ptsN r) (ptsM s) (ptsM t))
    (w₁ w₂ : Fin u)
    (hw₁_gt : j < w₁) (hw₁_mem : ptsM w₁ ∈ Finset.univ.image ptsN)
    (hw₁_min : ∀ i : Fin u, j < i → ptsM i ∈ Finset.univ.image ptsN → w₁ ≤ i)
    (hw₂_gt : k < w₂) (hw₂_mem : ptsN w₂ ∈ Finset.univ.image ptsM)
    (hw₂_min : ∀ i : Fin u, k < i → ptsN i ∈ Finset.univ.image ptsM → w₂ ≤ i)
    (hle : min s.val w₁.val - j.val ≤ min r.val w₂.val - k.val) :
    ∃ S_P : Finset (α × β),
      S_P ⊆ Finset.univ.image ptsM ∪ Finset.univ.image ptsN ∧ S_P.card = u ∧
      (S_P : Set (α × β)).Pairwise IsNWSEPair ∧
      (Finset.univ.image ptsM ∆ S_P).card + (S_P ∆ Finset.univ.image ptsN).card =
        (Finset.univ.image ptsM ∆ Finset.univ.image ptsN).card ∧
      0 < (Finset.univ.image ptsM ∆ S_P).card ∧ 0 < (S_P ∆ Finset.univ.image ptsN).card := by
  classical
  set S_M := Finset.univ.image ptsM
  set S_N := Finset.univ.image ptsN
  rcases hmax with ⟨⟨hj_sd, hs_sd, hk_sd, hr_sd, ht_mem, hjk_1, hkr_1, hrs_1, hst_1,
    hkj_2, hjs_2, hsr_2, hrt_2⟩, hmax1, hmax2⟩
  have hjs : j < s := hM_snd.lt_iff_lt.mp hjs_2
  have hst : s < t := hM_fst.lt_iff_lt.mp hst_1
  have hkr : k < r := hN_fst.lt_iff_lt.mp hkr_1
  have hrt' : r < t' := hN_snd.lt_iff_lt.mp
    (by change (ptsN r).2 < (ptsN t').2; rw [← ht_eq]; exact hrt_2)
  let y₁ : ℕ := min s.val w₁.val - j.val
  let y₂ : ℕ := min r.val w₂.val - k.val
  have hr_lt_u : r.val < u := r.isLt
  have hs_lt_u : s.val < u := s.isLt
  have hy₁_pos : 0 < y₁ := by have : j.val < s.val := hjs; have : j.val < w₁.val := hw₁_gt; omega
  have hs_ne_w₁ : s ≠ w₁ := fun h ↦ (Finset.mem_sdiff.mp hs_sd).2 (h ▸ hw₁_mem)
  have h_out_N : ∀ i : Fin u, j.val ≤ i.val → i.val < j.val + y₁ → ptsM i ∉ S_N := by
    intro i hi1 hi2 hiN
    rcases eq_or_lt_of_le hi1 with heq | hlt
    · exact (Finset.mem_sdiff.mp hj_sd).2 ((Fin.ext heq.symm : i = j) ▸ hiN)
    · have : w₁.val ≤ i.val := hw₁_min i hlt hiN; omega
  have h_out_M : ∀ l (hl : l < y₁), ptsN ⟨k.val + l, by have := hl; omega⟩ ∉ S_M := by
    intro l hl hiM
    rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hpos
    · exact (Finset.mem_sdiff.mp hk_sd).2 ((Fin.ext (Nat.add_zero _) :
        (⟨k.val + 0, by have := hl; omega⟩ : Fin u) = k) ▸ hiM)
    · have : w₂.val ≤ k.val + l :=
        hw₂_min ⟨k.val + l, by have := hl; omega⟩ (Fin.mk_lt_mk.mpr (by omega)) hiM
      omega
  let idxP : Fin u → α × β := fun i ↦
    if hi : j.val ≤ i.val ∧ i.val < j.val + y₁ then
      ptsN ⟨k.val + (i.val - j.val), by have := hi.2; omega⟩
    else ptsM i
  have h_w_eq_of_lt : w₁ < s → w₂ < r ∧ ptsM w₁ = ptsN w₂ := by
    intro hw₁_s
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.mp hw₁_mem
    have hki' : k < i' := hN_snd.lt_iff_lt.mp
      (by change (ptsN k).2 < (ptsN i').2; rw [hi']; exact lt_of_le_of_lt hkj_2 (hM_snd hw₁_gt))
    have hi'r : i' < r := hN_snd.lt_iff_lt.mp
      (by change (ptsN i').2 < (ptsN r).2; rw [hi']; exact lt_of_lt_of_le (hM_snd hw₁_s) hsr_2)
    have hw₂_le_i' := hw₂_min i' hki'
      (by rw [hi']; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    obtain ⟨i'', -, hi''⟩ := Finset.mem_image.mp hw₂_mem
    have hji'' : j < i'' := hM_fst.lt_iff_lt.mp
      (by change (ptsM j).1 < (ptsM i'').1; rw [hi'']; exact lt_of_le_of_lt hjk_1 (hN_fst hw₂_gt))
    have hw₁_le_i'' := hw₁_min i'' hji''
      (by rw [hi'']; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h_le2 : (ptsM w₁).1 ≤ (ptsM i'').1 := hM_fst.monotone hw₁_le_i''
    rw [hi''] at h_le2
    have hle_i' : (ptsN i').1 ≤ (ptsN w₂).1 := by rw [hi']; exact h_le2
    have hi'_eq := le_antisymm (hN_fst.le_iff_le.mp hle_i') hw₂_le_i'
    exact ⟨lt_of_le_of_lt hw₂_le_i' hi'r, by rw [← hi', hi'_eq]⟩
  have hboundary_left : 0 < j.val →
      (ptsM ⟨j.val - 1, by omega⟩).1 < (ptsN k).1 ∧
        (ptsM ⟨j.val - 1, by omega⟩).2 < (ptsN k).2 := by
    intro _
    let j1 : Fin u := ⟨j.val - 1, by omega⟩
    have hj1_lt : j1 < j := Fin.mk_lt_mk.mpr (by omega)
    have h1 : (ptsM j1).1 < (ptsN k).1 := lt_of_lt_of_le (hM_fst hj1_lt) hjk_1
    refine ⟨h1, by_contra fun hge ↦ ?_⟩
    rw [not_lt] at hge
    have htri : IsSingleViolationTriple (ptsM j1) (ptsN k) (ptsM t) :=
      ⟨fun e ↦ h1.ne (congrArg Prod.fst e),
       fun e ↦ (lt_trans hkr_1 (lt_of_le_of_lt hrs_1 hst_1)).ne (congrArg Prod.fst e),
       fun e ↦ (lt_trans (hM_fst hj1_lt) (lt_of_le_of_lt hjk_1
         (lt_trans hkr_1 (lt_of_le_of_lt hrs_1 hst_1)))).ne (congrArg Prod.fst e),
       h1.le, lt_trans hkr_1 (lt_of_le_of_lt hrs_1 hst_1), hge,
       lt_trans (hM_snd hj1_lt) (lt_trans hjs_2 (lt_of_le_of_lt hsr_2 hrt_2))⟩
    have heq := hmax1 (ptsM j1) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (ptsN k) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hM_fst hj1_lt).le le_rfl htri
    exact (hM_fst hj1_lt).ne (congrArg Prod.fst heq.1)
  have hboundary_right : ∀ (hju : j.val + y₁ < u),
      (ptsN ⟨k.val + y₁ - 1, by omega⟩).1 < (ptsM ⟨j.val + y₁, hju⟩).1 ∧
        (ptsN ⟨k.val + y₁ - 1, by omega⟩).2 < (ptsM ⟨j.val + y₁, hju⟩).2 := by
    intro hju
    let kr1 : Fin u := ⟨k.val + y₁ - 1, by omega⟩
    rcases lt_or_gt_of_ne hs_ne_w₁ with hs_w₁ | hw₁_s
    · have : s.val < w₁.val := hs_w₁
      have hy₁_eq : y₁ = s.val - j.val := by dsimp [y₁]; omega
      rw [(Fin.ext (by dsimp; omega) : (⟨j.val + y₁, hju⟩ : Fin u) = s)]
      have hkr_lt : kr1 < r := Fin.mk_lt_mk.mpr (by omega)
      have h1 : (ptsN kr1).1 < (ptsM s).1 := lt_of_lt_of_le (hN_fst hkr_lt) hrs_1
      refine ⟨h1, by_contra fun hge ↦ ?_⟩
      rw [not_lt] at hge
      have hk_lt_kr : k < kr1 := by
        by_contra hle_k
        have hkr_eq : kr1 = k := Fin.ext (by
          have : ¬ k.val < kr1.val := hle_k; simp [kr1] at this ⊢; omega)
        change (ptsM s).2 ≤ (ptsN kr1).2 at hge; rw [hkr_eq] at hge
        exact (hM_snd hjs).not_ge (le_trans hge hkj_2)
      have hk_sub : (⟨k.val + (y₁ - 1), by omega⟩ : Fin u) = kr1 :=
        Fin.ext (by simp [kr1]; omega)
      have hkr_sd : ptsN kr1 ∈ S_N \ S_M :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun hmem ↦
          h_out_M (y₁ - 1) (by omega) (hk_sub ▸ hmem)⟩
      have heq := hmax2 (ptsN kr1) hkr_sd (ptsM s) hs_sd (hN_fst hk_lt_kr) (hN_fst hkr_lt).le
        (hM_fst hjs) le_rfl ⟨hj_sd, hs_sd, hk_sd, hkr_sd, ht_mem, hjk_1, hN_fst hk_lt_kr,
          h1.le, hst_1, hkj_2, hjs_2, hge, lt_trans (hN_snd hkr_lt) hrt_2⟩
      exact (hN_fst hkr_lt).ne (congrArg Prod.fst heq.1)
    · obtain ⟨hw₂_r, hweq⟩ := h_w_eq_of_lt hw₁_s
      have : w₁.val < s.val := hw₁_s
      have : w₂.val < r.val := hw₂_r
      have hy₁_eq : y₁ = w₁.val - j.val := by dsimp [y₁]; omega
      have hy₂_eq : y₂ = w₂.val - k.val := by dsimp [y₂]; omega
      rw [(Fin.ext (by dsimp; omega) : (⟨j.val + y₁, hju⟩ : Fin u) = w₁), hweq]
      have hkr_lt : kr1 < w₂ := Fin.mk_lt_mk.mpr (by omega)
      exact ⟨hN_fst hkr_lt, hN_snd hkr_lt⟩
  have hP_fst := strictMono_transplant_coord Prod.fst ptsM ptsN hM_fst hN_fst j.val y₁ k.val
    hy₁_pos (by omega) (by omega) idxP (fun _ ↦ rfl) (fun h ↦ (hboundary_left h).1)
    (fun h ↦ (hboundary_right h).1)
  have hP_snd := strictMono_transplant_coord Prod.snd ptsM ptsN hM_snd hN_snd j.val y₁ k.val
    hy₁_pos (by omega) (by omega) idxP (fun _ ↦ rfl) (fun h ↦ (hboundary_left h).2)
    (fun h ↦ (hboundary_right h).2)
  have hP_inj : Function.Injective idxP := fun a b heq ↦ hP_fst.injective (congrArg Prod.fst heq)
  obtain ⟨hsub, hdist_MP, hdist_sum⟩ :=
    transplant_distance_identity ptsM ptsN (fun a b h ↦ hM_fst.injective (congrArg Prod.fst h))
      (fun a b h ↦ hN_fst.injective (congrArg Prod.fst h)) j.val y₁ k.val
      (by omega) (by omega) h_out_N h_out_M idxP (fun _ ↦ rfl) hP_inj
  let S_P := Finset.univ.image idxP
  have hP_nwse : (S_P : Set (α × β)).Pairwise IsNWSEPair := by
    intro x hx y hy hne
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
    rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg idxP h)) with h | h
    · exact Or.inl ⟨hP_fst h, hP_snd h⟩
    · exact Or.inr ⟨hP_fst h, hP_snd h⟩
  have hr_not_P : ptsN r ∉ S_P := by
    intro hx; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
    dsimp [idxP] at hi; split_ifs at hi with hint
    · have : r.val = k.val + (i.val - j.val) :=
        congrArg Fin.val (hN_fst.injective (congrArg Prod.fst hi.symm))
      omega
    · exact (Finset.mem_sdiff.mp hr_sd).2 (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hPN_pos : 0 < (S_P ∆ S_N).card := by
    rw [Finset.card_pos, Finset.symmDiff_nonempty]
    exact fun heq ↦ hr_not_P (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))
  have hMP_pos : 0 < (S_M ∆ S_P).card := by
    change 0 < (Finset.univ.image ptsM ∆ Finset.univ.image idxP).card; rw [hdist_MP]; omega
  have hsum' : (S_M ∆ S_P).card + (S_P ∆ S_N).card = (S_M ∆ S_N).card := by
    change (Finset.univ.image ptsM ∆ Finset.univ.image idxP).card +
      (Finset.univ.image idxP ∆ Finset.univ.image ptsN).card =
      (Finset.univ.image ptsM ∆ Finset.univ.image ptsN).card
    rw [hdist_MP, Nat.add_comm]; exact hdist_sum
  exact ⟨S_P, hsub, by rw [Finset.card_image_of_injective _ hP_inj, Finset.card_fin], hP_nwse,
    hsum', hMP_pos, hPN_pos⟩

private theorem card_image_swap_symmDiff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset (β × α)) (B : Finset (α × β)) :
    (A.image Prod.swap ∆ B).card = (A ∆ B.image Prod.swap).card := by
  have hinv : (A.image Prod.swap).image Prod.swap = A := by
    ext ⟨x₁, x₂⟩
    constructor
    · rintro hy; obtain ⟨y, hy1, hy2⟩ := Finset.mem_image.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy1
      simpa [← hy2] using hz
    · intro hx; exact Finset.mem_image.mpr ⟨(x₂, x₁), Finset.mem_image.mpr ⟨(x₁, x₂), hx, rfl⟩, rfl⟩
  rw [← Finset.card_image_of_injective (A.image Prod.swap ∆ B) Prod.swap_injective,
    Finset.image_symmDiff _ _ Prod.swap_injective, hinv]

private theorem coord_transplant_of_isPointDefective {u : ℕ} (ptsM ptsN : Fin u → α × β)
    (hM_fst : StrictMono (Prod.fst ∘ ptsM)) (hM_snd : StrictMono (Prod.snd ∘ ptsM))
    (hN_fst : StrictMono (Prod.fst ∘ ptsN)) (hN_snd : StrictMono (Prod.snd ∘ ptsN))
    (hdef : IsPointDefective (Finset.univ.image ptsM) (Finset.univ.image ptsN)) :
    ∃ S_P : Finset (α × β),
      S_P ⊆ Finset.univ.image ptsM ∪ Finset.univ.image ptsN ∧ S_P.card = u ∧
      (S_P : Set (α × β)).Pairwise IsNWSEPair ∧
      (Finset.univ.image ptsM ∆ S_P).card + (S_P ∆ Finset.univ.image ptsN).card =
        (Finset.univ.image ptsM ∆ Finset.univ.image ptsN).card ∧
      0 < (Finset.univ.image ptsM ∆ S_P).card ∧ 0 < (S_P ∆ Finset.univ.image ptsN).card := by
  classical
  have auxTypeI : ∀ (f g : Fin u → α × β),
      StrictMono (Prod.fst ∘ f) → StrictMono (Prod.snd ∘ f) →
      StrictMono (Prod.fst ∘ g) → StrictMono (Prod.snd ∘ g) →
      (∃ p_j p_k p_r p_s p_t,
        IsDefectTypeI (Finset.univ.image f) (Finset.univ.image g) p_j p_k p_r p_s p_t) →
      ∃ S_P : Finset (α × β),
        S_P ⊆ Finset.univ.image f ∪ Finset.univ.image g ∧ S_P.card = u ∧
        (S_P : Set (α × β)).Pairwise IsNWSEPair ∧
        (Finset.univ.image f ∆ S_P).card + (S_P ∆ Finset.univ.image g).card =
          (Finset.univ.image f ∆ Finset.univ.image g).card ∧
        0 < (Finset.univ.image f ∆ S_P).card ∧ 0 < (S_P ∆ Finset.univ.image g).card := by
    intro f g hf1 hf2 hg1 hg2 ⟨p_j₀, p_k₀, p_r₀, p_s₀, p_t, hI⟩
    have mk_nwse : ∀ (h : Fin u → α × β), StrictMono (Prod.fst ∘ h) → StrictMono (Prod.snd ∘ h) →
        ((Finset.univ.image h : Finset (α × β)) : Set (α × β)).Pairwise IsNWSEPair := by
      intro h h1 h2 x hx y hy hne
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
      rcases lt_or_gt_of_ne (fun he ↦ hne (congrArg h he)) with c | c
      · exact Or.inl ⟨h1 c, h2 c⟩
      · exact Or.inr ⟨h1 c, h2 c⟩
    have hf_nwse := mk_nwse f hf1 hf2
    have hg_nwse := mk_nwse g hg1 hg2
    obtain ⟨p_j, p_k, p_r, p_s, hmax⟩ := exists_maximalDefectTypeI hf_nwse hg_nwse hI
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hmax.1.1).1
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hmax.1.2.1).1
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hmax.1.2.2.1).1
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hmax.1.2.2.2.1).1
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hmax.1.2.2.2.2.1).1
    obtain ⟨t', -, ht'⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hmax.1.2.2.2.2.1).2
    let incM := Finset.univ.filter fun i : Fin u ↦ j < i ∧ f i ∈ Finset.univ.image g
    let incN := Finset.univ.filter fun i : Fin u ↦ k < i ∧ g i ∈ Finset.univ.image f
    have hjt : j < t := hf1.lt_iff_lt.mp (lt_of_le_of_lt hmax.1.2.2.2.2.2.1
      (lt_trans hmax.1.2.2.2.2.2.2.1 (lt_of_le_of_lt hmax.1.2.2.2.2.2.2.2.1
        hmax.1.2.2.2.2.2.2.2.2.1)))
    have hkt' : k < t' := by
      have hk_ft : (g k).1 < (f t).1 := lt_trans hmax.1.2.2.2.2.2.2.1
        (lt_of_le_of_lt hmax.1.2.2.2.2.2.2.2.1 hmax.1.2.2.2.2.2.2.2.2.1)
      have hk_gt' : (g k).1 < (g t').1 := ht'.symm ▸ hk_ft
      exact hg1.lt_iff_lt.mp hk_gt'
    have hincM : incM.Nonempty := ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hjt, (Finset.mem_inter.mp hmax.1.2.2.2.2.1).2⟩⟩
    have hincN : incN.Nonempty := ⟨t', Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hkt', ht'.symm ▸ (Finset.mem_inter.mp hmax.1.2.2.2.2.1).1⟩⟩
    let w₁ := incM.min' hincM
    let w₂ := incN.min' hincN
    have hw₁_mem := Finset.mem_filter.mp (Finset.min'_mem incM hincM)
    have hw₂_mem := Finset.mem_filter.mp (Finset.min'_mem incN hincN)
    have hw₁_min : ∀ i : Fin u, j < i → f i ∈ Finset.univ.image g → w₁ ≤ i := fun i hij hig ↦
      Finset.min'_le incM i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hig⟩)
    have hw₂_min : ∀ i : Fin u, k < i → g i ∈ Finset.univ.image f → w₂ ≤ i := fun i hik hif ↦
      Finset.min'_le incN i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hif⟩)
    by_cases hle : min s.val w₁.val - j.val ≤ min r.val w₂.val - k.val
    · exact coord_transplant_of_maximalDefectTypeI_le f g hf1 hf2 hg1 hg2 j s t k r t'
        ht'.symm hmax w₁ w₂ hw₁_mem.2.1 hw₁_mem.2.2 hw₁_min hw₂_mem.2.1 hw₂_mem.2.2 hw₂_min hle
    · have hmax' := isMaximalDefectTypeI_swap hf_nwse hg_nwse hmax
      have hf_sw : Finset.univ.image (Prod.swap ∘ f) = (Finset.univ.image f).image Prod.swap := by
        ext x; simp [Finset.mem_image]
      have hg_sw : Finset.univ.image (Prod.swap ∘ g) = (Finset.univ.image g).image Prod.swap := by
        ext x; simp [Finset.mem_image]
      rw [← hf_sw, ← hg_sw, ← ht'] at hmax'
      have hw₂_min' : ∀ i : Fin u, k < i →
          (Prod.swap ∘ g) i ∈ Finset.univ.image (Prod.swap ∘ f) → w₂ ≤ i := fun i hik hi ↦ by
        rw [hf_sw] at hi; obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hi
        exact hw₂_min i hik (Prod.swap_injective hxeq ▸ hx)
      have hw₁_min' : ∀ i : Fin u, j < i →
          (Prod.swap ∘ f) i ∈ Finset.univ.image (Prod.swap ∘ g) → w₁ ≤ i := fun i hij hi ↦ by
        rw [hg_sw] at hi; obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hi
        exact hw₁_min i hij (Prod.swap_injective hxeq ▸ hx)
      obtain ⟨S_P', hsub', hcard', hnwse', hsum', hpos1', hpos2'⟩ :=
        coord_transplant_of_maximalDefectTypeI_le (Prod.swap ∘ g) (Prod.swap ∘ f)
          hg2 hg1 hf2 hf1 k r t' j s t (congrArg Prod.swap ht') hmax' w₂ w₁
          hw₂_mem.2.1 (hf_sw ▸ Finset.mem_image_of_mem _ hw₂_mem.2.2) hw₂_min'
          hw₁_mem.2.1 (hg_sw ▸ Finset.mem_image_of_mem _ hw₁_mem.2.2) hw₁_min' (by omega)
      have h1 : (Finset.univ.image f ∆ S_P'.image Prod.swap).card =
          (S_P' ∆ Finset.univ.image (Prod.swap ∘ f)).card := by
        rw [symmDiff_comm, card_image_swap_symmDiff, ← hf_sw]
      have h2 : (S_P'.image Prod.swap ∆ Finset.univ.image g).card =
          (Finset.univ.image (Prod.swap ∘ g) ∆ S_P').card := by
        rw [card_image_swap_symmDiff, ← hg_sw, symmDiff_comm]
      have h12 : (Finset.univ.image f ∆ Finset.univ.image g).card =
          (Finset.univ.image (Prod.swap ∘ g) ∆ Finset.univ.image (Prod.swap ∘ f)).card := by
        rw [← Finset.card_image_of_injective _ Prod.swap_injective,
          Finset.image_symmDiff _ _ Prod.swap_injective, ← hf_sw, ← hg_sw, symmDiff_comm]
      refine ⟨S_P'.image Prod.swap, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        rcases Finset.mem_union.mp (hsub' hy) with hy1 | hy2
        · rw [hg_sw] at hy1; obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp hy1
          exact Finset.mem_union_right _ (by rw [← hzeq, Prod.swap_swap]; exact hz)
        · rw [hf_sw] at hy2; obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp hy2
          exact Finset.mem_union_left _ (by rw [← hzeq, Prod.swap_swap]; exact hz)
      · rw [Finset.card_image_of_injective _ Prod.swap_injective, hcard']
      · intro x hx y hy hne
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        rcases hnwse' ha hb (fun h ↦ hne (congrArg Prod.swap h)) with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
        · exact Or.inl ⟨ha2, ha1⟩
        · exact Or.inr ⟨ha2, ha1⟩
      · rw [h1, h2, h12]; omega
      · rw [h1]; exact hpos2'
      · rw [h2]; exact hpos1'
  rcases hdef with hI | hII
  · exact auxTypeI ptsM ptsN hM_fst hM_snd hN_fst hN_snd hI
  · obtain ⟨S_P, hsub, hcard, hnwse, hsum, hpos1, hpos2⟩ :=
      auxTypeI ptsN ptsM hN_fst hN_snd hM_fst hM_snd hII
    refine ⟨S_P, hsub.trans (Finset.union_comm _ _).subset, hcard, hnwse, ?_, ?_, ?_⟩
    · rw [symmDiff_comm (Finset.univ.image ptsM) S_P,
        symmDiff_comm S_P (Finset.univ.image ptsN),
        symmDiff_comm (Finset.univ.image ptsM) (Finset.univ.image ptsN)]
      omega
    · rw [symmDiff_comm]; exact hpos2
    · rw [symmDiff_comm]; exact hpos1

end CoordinateTransplant

variable {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*}

private theorem support_sup_eq {α : Type*} [DecidableEq α] (a b : α →₀ ℕ) :
    (a ⊔ b).support = a.support ∪ b.support := by
  ext x; simp only [Finsupp.mem_support_iff, Finset.mem_union, Finsupp.sup_apply]; omega

/-- Stronger contrapositive of the single-matrix non-defectiveness proposition: any defective pair
`(M, N)` in `D_u(A_γ)` admits a transplanted minor `P ∈ D_u^L(A_γ)` (`L = lcm(LM(M), LM(N))`)
satisfying `d(M, P) + d(P, N) = d(M, N)` with `0 < d(M, P)` and `0 < d(P, N)`. -/
theorem exists_divMinor_lt_distance_of_isDefective [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ u) (hN : N ∈ minorSet Q m K γ u)
    (hdef : IsDefective Q m K ord γ M N) :
    ∃ P ∈ divMinorSet Q m K ord γ u ((lexOrder ord).degree M ⊔ (lexOrder ord).degree N),
      minorDistance ord M P + minorDistance ord P N = minorDistance ord M N ∧
        0 < minorDistance ord M P ∧ 0 < minorDistance ord P N := by
  rcases subsingleton_or_nontrivial K with hsub | hnontriv
  · rcases hdef with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;>
    · have hp := (Finset.mem_sdiff.mp h.1).1
      rw [mem_minorCoords_iff, minorVars_def, MonomialOrder.degree_of_subsingleton,
        Finsupp.support_zero] at hp
      exact (Finset.notMem_empty _ hp).elim
  · rcases hM with ⟨rM, cM, hrM, hcM, rfl⟩
    rcases hN with ⟨rN, cN, hrN, hcN, rfl⟩
    let ptsM : Fin u → RowIdx Q m γ × ColIdx Q m γ := fun i ↦ (rM i, cM i)
    let ptsN : Fin u → RowIdx Q m γ × ColIdx Q m γ := fun i ↦ (rN i, cN i)
    have hSM := minorCoords_pseudoMinor (K := K) hord hrM hcM
    have hSN := minorCoords_pseudoMinor (K := K) hord hrN hcN
    have hdef' : IsPointDefective (Finset.univ.image ptsM) (Finset.univ.image ptsN) := by
      rw [← hSM, ← hSN]; exact hdef
    obtain ⟨S_P, hsub, hcard, hnwse, hsum, hpos1, hpos2⟩ :=
      coord_transplant_of_isPointDefective ptsM ptsN hrM hcM hrN hcN hdef'
    have hnwse' : (S_P : Set (RowIdx Q m γ × ColIdx Q m γ)).Pairwise IsNWSE :=
      fun _ ha _ hb hne ↦ hnwse ha hb hne
    obtain ⟨⟨rP, cP⟩, ⟨hrP, hcP, hP_im⟩, -⟩ :=
      existsUnique_strictMono_of_nwse_pairs hcard hnwse'
    let P := pseudoMinor Q m K γ rP cP
    have hSP : minorCoords Q m K ord γ P = S_P := by
      rw [minorCoords_pseudoMinor hord hrP hcP]; exact hP_im
    have hVM : minorVars ord (pseudoMinor Q m K γ rM cM) =
        (Finset.univ.image ptsM).image (phi Q m γ) := by
      rw [← hSM, image_phi_minorCoords hord ⟨rM, cM, hrM, hcM, rfl⟩]
    have hVN : minorVars ord (pseudoMinor Q m K γ rN cN) =
        (Finset.univ.image ptsN).image (phi Q m γ) := by
      rw [← hSN, image_phi_minorCoords hord ⟨rN, cN, hrN, hcN, rfl⟩]
    have hVP : minorVars ord P = S_P.image (phi Q m γ) := by
      rw [← hSP, image_phi_minorCoords hord ⟨rP, cP, hrP, hcP, rfl⟩]
    have hP_div : P ∈ divMinorSet Q m K ord γ u
        ((lexOrder ord).degree (pseudoMinor Q m K γ rM cM) ⊔
          (lexOrder ord).degree (pseudoMinor Q m K γ rN cN)) := by
      rw [mem_divMinorSet_iff_subset hord]
      refine ⟨⟨rP, cP, hrP, hcP, rfl⟩, ?_⟩
      rw [support_sup_eq, ← minorVars_def, ← minorVars_def, hVP, hVM, hVN, ← Finset.image_union]
      exact Finset.image_subset_image hsub
    have hdist_eq : ∀ {A B : Finset (RowIdx Q m γ × ColIdx Q m γ)},
        (A.image (phi Q m γ) ∆ B.image (phi Q m γ)).card = (A ∆ B).card := fun {A B} ↦ by
      rw [← Finset.image_symmDiff _ _ (phi_injective Q m γ),
        Finset.card_image_of_injective _ (phi_injective Q m γ)]
    refine ⟨P, hP_div, ?_, ?_, ?_⟩
    · rw [minorDistance_def, minorDistance_def, minorDistance_def, hVM, hVP, hVN,
        hdist_eq, hdist_eq, hdist_eq]; exact hsum
    · rw [minorDistance_def, hVM, hVP, hdist_eq]; exact hpos1
    · rw [minorDistance_def, hVP, hVN, hdist_eq]; exact hpos2

/-- Restricted `A`-adjacency within `D_u^L(A_γ)` already rules out defects. -/
theorem not_isDefective_of_isAAdjacentInL [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ u) (hN : N ∈ minorSet Q m K γ u)
    (hadj : IsAAdjacentInL Q m K ord γ u M N) :
    ¬ IsDefective Q m K ord γ M N := by
  intro hdef
  obtain ⟨P, hP_div, hsum, hpos1, hpos2⟩ :=
    exists_divMinor_lt_distance_of_isDefective hord hM hN hdef
  exact hadj.2 P hP_div ⟨by omega, by omega⟩

/-- If two strict `u`-minors `M, N ∈ D_u(A_γ)` are `A`-adjacent, then `(M, N)` is not
defective. -/
theorem not_isDefective_of_isAAdjacent [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ u) (hN : N ∈ minorSet Q m K γ u)
    (hadj : IsAAdjacent Q m K ord γ u M N) :
    ¬ IsDefective Q m K ord γ M N :=
  not_isDefective_of_isAAdjacentInL hord hM hN (isAAdjacentInL_of_isAAdjacent ord hadj)

end SingleTransplant

/-! ### Section 2: Bipartite transplants (`noviolation'`) -/

section BipartiteTransplant

variable {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*}

private theorem sink_page_mono {γ : Fin Q.numVertices} (hγ : Q.isSink γ = true) {u : ℕ}
    (rows : Fin u → RowIdx Q m γ) {cols : Fin u → ColIdx Q m γ} (hcols : StrictMono cols) :
    Monotone (fun i : Fin u ↦ (phi Q m γ (rows i, cols i)).page) := by
  intro a b hab
  dsimp only
  rw [page_phiSink hγ, page_phiSink hγ]
  apply (inArrows Q γ).monotone
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hlt_c := (colIdxSinkIso Q m hγ).strictMono (hcols hlt)
    rw [SinkColIdx.lt_iff] at hlt_c
    rcases hlt_c with ha | ⟨ha, _⟩
    · exact ha.le
    · exact ha.le

private theorem source_page_mono {γ : Fin Q.numVertices} (hγ : Q.isSink γ = false) {v : ℕ}
    {rows : Fin v → RowIdx Q m γ} (hrows : StrictMono rows) (cols : Fin v → ColIdx Q m γ) :
    Monotone (fun i : Fin v ↦ (phi Q m γ (rows i, cols i)).page) := by
  intro a b hab
  dsimp only
  rw [page_phiSource hγ, page_phiSource hγ]
  apply (outArrows Q γ).monotone
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hlt_r := (rowIdxSourceIso Q m hγ).strictMono (hrows hlt)
    rw [SourceRowIdx.lt_iff] at hlt_r
    rcases hlt_r with ha | ⟨ha, _⟩
    · exact ha.le
    · exact ha.le

private def liftSinkPoint {γ : Fin Q.numVertices} (hγ : Q.isSink γ = true)
    (a₀ : Fin (inArrowsCard Q γ)) (p : LatticePoint Q m)
    (hp : p.page = inArrows Q γ a₀) : RowIdx Q m γ × ColIdx Q m γ :=
  ((rowIdxSinkIso Q m hγ).symm (p.row.cast (congrArg m (hp ▸ tgt_inArrows Q γ a₀))),
    (colIdxSinkIso Q m hγ).symm ⟨a₀, p.col.cast (congrArg (fun k ↦ m (Q.src k)) hp)⟩)

private theorem phi_liftSinkPoint {γ : Fin Q.numVertices} (hγ : Q.isSink γ = true)
    (a₀ : Fin (inArrowsCard Q γ)) (p : LatticePoint Q m) (hp : p.page = inArrows Q γ a₀) :
    phi Q m γ (liftSinkPoint hγ a₀ p hp) = p := by
  refine LatticePoint.ext_val ?_ ?_ ?_
  · rw [page_phiSink hγ]; simp [liftSinkPoint, hp]
  · rw [row_val_phiSink hγ]; simp [liftSinkPoint]
  · rw [col_val_phiSink hγ]; dsimp only [liftSinkPoint]; rw [OrderIso.apply_symm_apply]; rfl

private def liftSourcePoint {γ : Fin Q.numVertices} (hγ : Q.isSink γ = false)
    (a₀ : Fin (outArrowsCard Q γ)) (p : LatticePoint Q m)
    (hp : p.page = outArrows Q γ a₀) : RowIdx Q m γ × ColIdx Q m γ :=
  ((rowIdxSourceIso Q m hγ).symm ⟨a₀, p.row.cast (congrArg (fun k ↦ m (Q.tgt k)) hp)⟩,
    (colIdxSourceIso Q m hγ).symm (p.col.cast (congrArg m (hp ▸ src_outArrows Q γ a₀))))

private theorem phi_liftSourcePoint {γ : Fin Q.numVertices} (hγ : Q.isSink γ = false)
    (a₀ : Fin (outArrowsCard Q γ)) (p : LatticePoint Q m) (hp : p.page = outArrows Q γ a₀) :
    phi Q m γ (liftSourcePoint hγ a₀ p hp) = p := by
  refine LatticePoint.ext_val ?_ ?_ ?_
  · rw [page_phiSource hγ]; simp [liftSourcePoint, hp]
  · rw [row_val_phiSource hγ]; dsimp only [liftSourcePoint]; rw [OrderIso.apply_symm_apply]; rfl
  · rw [col_val_phiSource hγ]; simp [liftSourcePoint]

private theorem support_sup_eq' {α : Type*} [DecidableEq α] (a b : α →₀ ℕ) :
    (a ⊔ b).support = a.support ∪ b.support := by
  ext x; simp only [Finsupp.mem_support_iff, Finset.mem_union, Finsupp.sup_apply]; omega

private theorem sink_row_strictMono {γ : Fin Q.numVertices} (hγ : Q.isSink γ = true) {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} (hrows : StrictMono rows) (cols : Fin u → ColIdx Q m γ) :
    StrictMono (fun i : Fin u ↦ (phi Q m γ (rows i, cols i)).row.val) := fun _ _ hab ↦ by
  dsimp only
  rw [row_val_phiSink hγ, row_val_phiSink hγ]
  exact (rowIdxSinkIso Q m hγ).strictMono (hrows hab)

private theorem source_col_strictMono {γ : Fin Q.numVertices} (hγ : Q.isSink γ = false) {v : ℕ}
    (rows : Fin v → RowIdx Q m γ) {cols : Fin v → ColIdx Q m γ} (hcols : StrictMono cols) :
    StrictMono (fun i : Fin v ↦ (phi Q m γ (rows i, cols i)).col.val) := fun _ _ hab ↦ by
  dsimp only
  rw [col_val_phiSource hγ, col_val_phiSource hγ]
  exact (colIdxSourceIso Q m hγ).strictMono (hcols hab)

private theorem sink_col_lt_iff_same_page {γ : Fin Q.numVertices} {u : ℕ}
    (rows : Fin u → RowIdx Q m γ) {cols : Fin u → ColIdx Q m γ} (hcols : StrictMono cols)
    {a b : Fin u} (hpg : (phi Q m γ (rows a, cols a)).page = (phi Q m γ (rows b, cols b)).page) :
    a < b ↔ (phi Q m γ (rows a, cols a)).col.val < (phi Q m γ (rows b, cols b)).col.val :=
  (hcols.lt_iff_lt).symm.trans (coord_lt_iff_val_lt_same_page hpg).2

private theorem source_row_lt_iff_same_page {γ : Fin Q.numVertices} {v : ℕ}
    {rows : Fin v → RowIdx Q m γ} (hrows : StrictMono rows) (cols : Fin v → ColIdx Q m γ)
    {a b : Fin v} (hpg : (phi Q m γ (rows a, cols a)).page = (phi Q m γ (rows b, cols b)).page) :
    a < b ↔ (phi Q m γ (rows a, cols a)).row.val < (phi Q m γ (rows b, cols b)).row.val :=
  (hrows.lt_iff_lt).symm.trans (coord_lt_iff_val_lt_same_page hpg).1

private theorem bipartite_splice_sink [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} {γ₁ γ₂ : Fin Q.numVertices}
    (hγ₁ : Q.isSink γ₁ = true) (hγ₂ : Q.isSink γ₂ = false)
    (hord₁ : IsConsistentWith Q m ord γ₁) (hord₂ : IsConsistentWith Q m ord γ₂)
    {u v : ℕ} {rM : Fin u → RowIdx Q m γ₁} {cM : Fin u → ColIdx Q m γ₁}
    (hrM : StrictMono rM) (hcM : StrictMono cM)
    {rN : Fin v → RowIdx Q m γ₂} {cN : Fin v → ColIdx Q m γ₂}
    (hrN : StrictMono rN) (hcN : StrictMono cN)
    {j t : Fin u} {k t' : Fin v}
    (ht' : phi Q m γ₂ (rN t', cN t') = phi Q m γ₁ (rM t, cM t))
    (htri : IsViolationTriple (phi Q m γ₁ (rM j, cM j))
      (phi Q m γ₂ (rN k, cN k)) (phi Q m γ₁ (rM t, cM t)))
    (hj_not_N : phi Q m γ₁ (rM j, cM j) ∉
      Finset.univ.image fun i ↦ phi Q m γ₂ (rN i, cN i))
    (hk_not_M : phi Q m γ₂ (rN k, cN k) ∉
      Finset.univ.image fun i ↦ phi Q m γ₁ (rM i, cM i))
    (hmin_jk : ∀ j₁ : Fin u, j₁ ≤ j → ∀ k₁ : Fin v, k₁ ≤ k →
      IsViolationTriple (phi Q m γ₁ (rM j₁, cM j₁))
        (phi Q m γ₂ (rN k₁, cN k₁)) (phi Q m γ₁ (rM t, cM t)) → j₁ = j ∧ k₁ = k)
    (h_no_inc_M : ∀ i : Fin u, j < i → i < t →
      phi Q m γ₁ (rM i, cM i) ∉ Finset.univ.image fun l ↦ phi Q m γ₂ (rN l, cN l))
    (h_no_inc_N : ∀ i : Fin v, k < i → i < t' →
      phi Q m γ₂ (rN i, cN i) ∉ Finset.univ.image fun l ↦ phi Q m γ₁ (rM l, cM l))
    (hy : t.val - j.val ≤ t'.val - k.val) :
    let M := pseudoMinor Q m K γ₁ rM cM
    let N := pseudoMinor Q m K γ₂ rN cN
    ∃ P ∈ divMinorSet Q m K ord γ₁ u ((lexOrder ord).degree M ⊔ (lexOrder ord).degree N),
      minorDistance ord P N < minorDistance ord M N := by
  let ptsM : Fin u → LatticePoint Q m := fun i ↦ phi Q m γ₁ (rM i, cM i)
  let ptsN : Fin v → LatticePoint Q m := fun i ↦ phi Q m γ₂ (rN i, cN i)
  have hptsM_inj : Function.Injective ptsM :=
    fun _ _ h ↦ hrM.injective (Prod.ext_iff.mp (phi_injective Q m γ₁ h)).1
  have hptsN_inj : Function.Injective ptsN :=
    fun _ _ h ↦ hrN.injective (Prod.ext_iff.mp (phi_injective Q m γ₂ h)).1
  have hN_page := source_page_mono hγ₂ hrN cN
  have hM_row := sink_row_strictMono hγ₁ hrM cM
  have hN_col := source_col_strictMono hγ₂ rN hcN
  have hM_page := sink_page_mono hγ₁ rM hcM
  have hN_row_same : ∀ {a b : Fin v}, (ptsN a).page = (ptsN b).page →
      (a < b ↔ (ptsN a).row.val < (ptsN b).row.val) := source_row_lt_iff_same_page hrN cN
  have ht'_eq : ptsN t' = ptsM t := ht'
  have ht'_pg : (ptsN t').page = (ptsM t).page := congrArg LatticePoint.page ht'
  have hjt : j < t := hM_row.lt_iff_lt.mp (lt_of_le_of_lt htri.2.2.2.2.2.1 htri.2.2.2.2.2.2.1)
  have hkt' : k < t' := hN_col.lt_iff_lt.mp (by
    change (ptsN k).col.val < (ptsN t').col.val
    rw [ht'_eq]; exact lt_of_le_of_lt htri.2.2.2.2.2.2.2.1 htri.2.2.2.2.2.2.2.2)
  let y₁ := t.val - j.val
  have ht_lt_u : t.val < u := t.isLt
  have ht'_lt_v : t'.val < v := t'.isLt
  have hy₁_pos : 0 < y₁ := by have : j.val < t.val := hjt; omega
  let a₀ := (colIdxSinkIso Q m hγ₁ (cM t)).arrowIdx
  have hp₀ : inArrows Q γ₁ a₀ = (ptsM t).page := (page_phiSink hγ₁ (rM t) (cM t)).symm
  have hpg_block : ∀ i : Fin v, k.val ≤ i.val → i.val ≤ t'.val →
      (ptsN i).page = inArrows Q γ₁ a₀ := fun i hi1 hi2 ↦
    le_antisymm ((hN_page (Fin.mk_le_mk.mpr hi2)).trans (ht'_pg.trans hp₀.symm).le)
      ((hp₀.trans htri.2.2.2.2.1.symm).le.trans (hN_page (Fin.mk_le_mk.mpr hi1)))
  let rcP : Fin u → RowIdx Q m γ₁ × ColIdx Q m γ₁ := fun i ↦
    if hi : j.val ≤ i.val ∧ i.val < j.val + y₁ then
      let idxN : Fin v := ⟨k.val + (i.val - j.val), by have := hi.2; omega⟩
      liftSinkPoint hγ₁ a₀ (ptsN idxN) (hpg_block idxN (by dsimp [idxN]; omega)
        (by dsimp [idxN, y₁]; omega))
    else (rM i, cM i)
  have hrcP_phi : ∀ i : Fin u, phi Q m γ₁ (rcP i) =
      if hi : j.val ≤ i.val ∧ i.val < j.val + y₁ then
        ptsN ⟨k.val + (i.val - j.val), by have := hi.2; omega⟩
      else ptsM i := by
    intro i; dsimp [rcP]; split_ifs with hi
    · exact phi_liftSinkPoint hγ₁ a₀ _ _
    · rfl
  have hrcP_mono : ∀ i (hi : i + 1 < u),
      (rcP ⟨i, by omega⟩).1 < (rcP ⟨i + 1, hi⟩).1 ∧
        (rcP ⟨i, by omega⟩).2 < (rcP ⟨i + 1, hi⟩).2 := by
    intro i hi
    by_cases h1 : j.val ≤ i ∧ i < j.val + y₁ <;> by_cases h2 : j.val ≤ i + 1 ∧ i + 1 < j.val + y₁
    · have hp1 := phi_liftSinkPoint hγ₁ a₀ (ptsN ⟨k.val + (i - j.val), by have := h1.2; omega⟩)
        (hpg_block _ (by dsimp; omega) (by dsimp [y₁]; omega))
      have hp2 := phi_liftSinkPoint hγ₁ a₀ (ptsN ⟨k.val + (i + 1 - j.val), by have := h2.2; omega⟩)
        (hpg_block _ (by dsimp; omega) (by dsimp [y₁]; omega))
      have hsame : (phi Q m γ₁ (rcP ⟨i, by omega⟩)).page =
          (phi Q m γ₁ (rcP ⟨i + 1, hi⟩)).page := by
        rw [hrcP_phi, hrcP_phi, dite_eq_left (by dsimp; exact h1),
          dite_eq_left (by dsimp; exact h2)]
        exact (hpg_block _ (by dsimp; omega) (by dsimp [y₁]; omega)).trans
          (hpg_block _ (by dsimp; omega) (by dsimp [y₁]; omega)).symm
      rw [(coord_lt_iff_val_lt_same_page hsame).1, (coord_lt_iff_val_lt_same_page hsame).2,
        hrcP_phi, hrcP_phi, dite_eq_left (by dsimp; exact h1), dite_eq_left (by dsimp; exact h2)]
      have hlt_v : (⟨k.val + (i - j.val), by have := h1.2; omega⟩ : Fin v) <
          ⟨k.val + (i + 1 - j.val), by have := h2.2; omega⟩ :=
        Fin.mk_lt_mk.mpr (by have := h1.1; omega)
      have hsame_N : (ptsN ⟨k.val + (i - j.val), by have := h1.2; omega⟩).page =
          (ptsN ⟨k.val + (i + 1 - j.val), by have := h2.2; omega⟩).page :=
        (hpg_block _ (by dsimp; omega) (by dsimp [y₁]; omega)).trans
          (hpg_block _ (by dsimp; omega) (by dsimp [y₁]; omega)).symm
      exact ⟨(hN_row_same hsame_N).mp hlt_v, hN_col hlt_v⟩
    · have hi_eq : (⟨i + 1, hi⟩ : Fin u) = t := Fin.ext (by dsimp [y₁] at *; omega)
      have hsame : (phi Q m γ₁ (rcP ⟨i, by omega⟩)).page =
          (phi Q m γ₁ (rcP ⟨i + 1, hi⟩)).page := by
        rw [hrcP_phi, hrcP_phi, dite_eq_left (by dsimp; exact h1),
          dite_eq_right (by dsimp; exact h2), hi_eq]
        exact (hpg_block _ (by dsimp; omega) (by dsimp [y₁]; omega)).trans hp₀
      rw [(coord_lt_iff_val_lt_same_page hsame).1, (coord_lt_iff_val_lt_same_page hsame).2,
        hrcP_phi, hrcP_phi, dite_eq_left (by dsimp; exact h1), dite_eq_right (by dsimp; exact h2),
        hi_eq, ← ht'_eq]
      have hlt_v : (⟨k.val + (i - j.val), by have := h1.2; omega⟩ : Fin v) < t' :=
        Fin.mk_lt_mk.mpr (by dsimp [y₁] at *; omega)
      have hsame_N : (ptsN ⟨k.val + (i - j.val), by have := h1.2; omega⟩).page =
          (ptsN t').page :=
        (hpg_block _ (by dsimp; omega) (by dsimp [y₁]; omega)).trans (hp₀.trans ht'_pg.symm)
      exact ⟨(hN_row_same hsame_N).mp hlt_v, hN_col hlt_v⟩
    · have hi_eq : i + 1 = j.val := by omega
      have h_i : (⟨i, by omega⟩ : Fin u) = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      let j1 : Fin u := ⟨j.val - 1, by omega⟩
      have hj1_lt : j1 < j := Fin.mk_lt_mk.mpr (by omega)
      have h1f : ¬ (j.val ≤ (⟨i, by omega⟩ : Fin u).val ∧
          (⟨i, by omega⟩ : Fin u).val < j.val + y₁) := by dsimp; omega
      have h2t : j.val ≤ (⟨i + 1, hi⟩ : Fin u).val ∧
          (⟨i + 1, hi⟩ : Fin u).val < j.val + y₁ := by dsimp; omega
      have hk_eq : (⟨k.val + ((⟨i + 1, hi⟩ : Fin u).val - j.val),
          by have := h2t.2; omega⟩ : Fin v) = k := Fin.ext (by dsimp; omega)
      have hrc1 : rcP ⟨i, by omega⟩ = (rM j1, cM j1) := by
        dsimp [rcP]; rw [dite_eq_right h1f, h_i]
      have hpk_pg : (ptsN k).page = inArrows Q γ₁ a₀ := htri.2.2.2.2.1.trans hp₀.symm
      have hrc2 : rcP ⟨i + 1, hi⟩ = liftSinkPoint hγ₁ a₀ (ptsN k) hpk_pg := by
        dsimp [rcP]; rw [dite_eq_left h2t]
        have h_congr : ∀ (x : Fin v) (hx : (ptsN x).page = inArrows Q γ₁ a₀), x = k →
            liftSinkPoint hγ₁ a₀ (ptsN x) hx = liftSinkPoint hγ₁ a₀ (ptsN k) hpk_pg := by
          rintro x hx rfl; rfl
        exact h_congr _ _ hk_eq
      rw [hrc1, hrc2]
      have hrow_lt : rM j1 < (liftSinkPoint hγ₁ a₀ (ptsN k) hpk_pg).1 := by
        rw [← (rowIdxSinkIso Q m hγ₁).lt_iff_lt, Fin.lt_def]
        have hr1 : (rowIdxSinkIso Q m hγ₁ (rM j1)).val = (ptsM j1).row.val :=
          (row_val_phiSink hγ₁ _ _).symm
        have hr2 : (rowIdxSinkIso Q m hγ₁ (liftSinkPoint hγ₁ a₀ (ptsN k) hpk_pg).1).val =
            (ptsN k).row.val := by simp [liftSinkPoint]
        rw [hr1, hr2]; exact lt_of_lt_of_le (hM_row hj1_lt) htri.2.2.2.2.2.1
      refine ⟨hrow_lt, ?_⟩
      by_cases hpg : (ptsM j1).page = (ptsN k).page
      · have hsame : (phi Q m γ₁ (rM j1, cM j1)).page =
            (phi Q m γ₁ (liftSinkPoint hγ₁ a₀ (ptsN k) hpk_pg)).page := by
          rw [phi_liftSinkPoint hγ₁ a₀]; exact hpg
        rw [(coord_lt_iff_val_lt_same_page hsame).2, phi_liftSinkPoint hγ₁ a₀]
        by_contra hge
        rw [not_lt] at hge
        have hcol_t : (ptsM j1).col.val < (ptsM t).col.val :=
          (coord_lt_iff_val_lt_same_page (hpg.trans htri.2.2.2.2.1)).2.mp
            (hcM (lt_trans hj1_lt hjt))
        have htri1 : IsViolationTriple (ptsM j1) (ptsN k) (ptsM t) :=
          ⟨fun e ↦ (lt_of_lt_of_le (hM_row hj1_lt) htri.2.2.2.2.2.1).ne
              (congrArg (fun p : LatticePoint Q m ↦ p.row.val) e),
           htri.2.1,
           fun e ↦ (hM_row (lt_trans hj1_lt hjt)).ne
              (congrArg (fun p : LatticePoint Q m ↦ p.row.val) e),
           hpg, htri.2.2.2.2.1,
           (lt_of_lt_of_le (hM_row hj1_lt) htri.2.2.2.2.2.1).le,
           htri.2.2.2.2.2.2.1, hge, hcol_t⟩
        exact hj1_lt.ne (hmin_jk j1 hj1_lt.le k le_rfl htri1).1
      · have hpg_le : (ptsM j1).page ≤ (ptsN k).page :=
          htri.2.2.2.2.1 ▸ hM_page (lt_trans hj1_lt hjt).le
        have hpg_lt : (ptsM j1).page < (ptsN k).page := lt_of_le_of_ne hpg_le hpg
        rw [page_phiSink hγ₁, htri.2.2.2.2.1, ← hp₀, (inArrows Q γ₁).lt_iff_lt] at hpg_lt
        rw [← (colIdxSinkIso Q m hγ₁).lt_iff_lt, SinkColIdx.lt_iff]
        have ha_eq :
            (colIdxSinkIso Q m hγ₁ (liftSinkPoint hγ₁ a₀ (ptsN k) hpk_pg).2).arrowIdx = a₀ := by
          simp [liftSinkPoint]
        exact Or.inl (lt_of_lt_of_eq hpg_lt ha_eq.symm)
    · rw [show rcP ⟨i, by omega⟩ = (rM ⟨i, by omega⟩, cM ⟨i, by omega⟩) from by
          dsimp only [rcP]; rw [dite_eq_right h1],
        show rcP ⟨i + 1, hi⟩ = (rM ⟨i + 1, hi⟩, cM ⟨i + 1, hi⟩) from by
          dsimp only [rcP]; rw [dite_eq_right h2]]
      exact ⟨hrM (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)),
        hcM (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))⟩
  let rP := Prod.fst ∘ rcP
  let cP := Prod.snd ∘ rcP
  have hrP : StrictMono rP := strictMono_fin_of_lt_succ fun i hi ↦ (hrcP_mono i hi).1
  have hcP : StrictMono cP := strictMono_fin_of_lt_succ fun i hi ↦ (hrcP_mono i hi).2
  let P := pseudoMinor Q m K γ₁ rP cP
  let idxP : Fin u → LatticePoint Q m := fun i ↦ phi Q m γ₁ (rcP i)
  have hidxP_inj : Function.Injective idxP :=
    fun _ _ h ↦ hrP.injective (Prod.ext_iff.mp (phi_injective Q m γ₁ h)).1
  have h_out_N : ∀ i : Fin u, j.val ≤ i.val → i.val < j.val + y₁ →
      ptsM i ∉ Finset.univ.image ptsN := by
    intro i hi1 hi2
    rcases eq_or_lt_of_le hi1 with heq | hlt
    · exact (Fin.ext heq.symm : i = j) ▸ hj_not_N
    · exact h_no_inc_M i hlt (Fin.mk_lt_mk.mpr (by dsimp [y₁] at hi2; omega))
  have h_out_M : ∀ l (hl : l < y₁),
      ptsN ⟨k.val + l, by have := hl; omega⟩ ∉ Finset.univ.image ptsM := by
    intro l hl
    rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hpos
    · rw [show (⟨k.val + 0, by have := hl; omega⟩ : Fin v) = k from Fin.ext (Nat.add_zero _)]
      exact hk_not_M
    · exact h_no_inc_N _ (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by dsimp [y₁] at hl; omega))
  obtain ⟨hsub, _, hdist_sum⟩ := transplant_distance_identity ptsM ptsN hptsM_inj hptsN_inj
    j.val y₁ k.val (by dsimp [y₁]; omega) (by dsimp [y₁]; omega) h_out_N h_out_M idxP hrcP_phi
    hidxP_inj
  have hP_vars : minorVars ord P = Finset.univ.image idxP := minorVars_pseudoMinor hord₁ hrP hcP
  have hM_vars : minorVars ord (pseudoMinor Q m K γ₁ rM cM) = Finset.univ.image ptsM :=
    minorVars_pseudoMinor hord₁ hrM hcM
  have hN_vars : minorVars ord (pseudoMinor Q m K γ₂ rN cN) = Finset.univ.image ptsN :=
    minorVars_pseudoMinor hord₂ hrN hcN
  refine ⟨P, ?_, ?_⟩
  · rw [mem_divMinorSet_iff_subset hord₁]
    refine ⟨⟨rP, cP, hrP, hcP, rfl⟩, ?_⟩
    rw [support_sup_eq', ← minorVars_def, ← minorVars_def, hP_vars, hM_vars, hN_vars]
    exact hsub
  · rw [minorDistance_def, minorDistance_def, hP_vars, hM_vars, hN_vars]
    omega

private theorem bipartite_splice_source [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} {γ₁ γ₂ : Fin Q.numVertices}
    (hγ₁ : Q.isSink γ₁ = true) (hγ₂ : Q.isSink γ₂ = false)
    (hord₁ : IsConsistentWith Q m ord γ₁) (hord₂ : IsConsistentWith Q m ord γ₂)
    {u v : ℕ} {rM : Fin u → RowIdx Q m γ₁} {cM : Fin u → ColIdx Q m γ₁}
    (hrM : StrictMono rM) (hcM : StrictMono cM)
    {rN : Fin v → RowIdx Q m γ₂} {cN : Fin v → ColIdx Q m γ₂}
    (hrN : StrictMono rN) (hcN : StrictMono cN)
    {j t : Fin u} {k t' : Fin v}
    (ht' : phi Q m γ₂ (rN t', cN t') = phi Q m γ₁ (rM t, cM t))
    (htri : IsViolationTriple (phi Q m γ₁ (rM j, cM j))
      (phi Q m γ₂ (rN k, cN k)) (phi Q m γ₁ (rM t, cM t)))
    (hj_not_N : phi Q m γ₁ (rM j, cM j) ∉
      Finset.univ.image fun i ↦ phi Q m γ₂ (rN i, cN i))
    (hk_not_M : phi Q m γ₂ (rN k, cN k) ∉
      Finset.univ.image fun i ↦ phi Q m γ₁ (rM i, cM i))
    (hmin_jk : ∀ j₁ : Fin u, j₁ ≤ j → ∀ k₁ : Fin v, k₁ ≤ k →
      IsViolationTriple (phi Q m γ₁ (rM j₁, cM j₁))
        (phi Q m γ₂ (rN k₁, cN k₁)) (phi Q m γ₁ (rM t, cM t)) → j₁ = j ∧ k₁ = k)
    (h_no_inc_M : ∀ i : Fin u, j < i → i < t →
      phi Q m γ₁ (rM i, cM i) ∉ Finset.univ.image fun l ↦ phi Q m γ₂ (rN l, cN l))
    (h_no_inc_N : ∀ i : Fin v, k < i → i < t' →
      phi Q m γ₂ (rN i, cN i) ∉ Finset.univ.image fun l ↦ phi Q m γ₁ (rM l, cM l))
    (hy : t'.val - k.val < t.val - j.val) :
    let M := pseudoMinor Q m K γ₁ rM cM
    let N := pseudoMinor Q m K γ₂ rN cN
    ∃ Q' ∈ divMinorSet Q m K ord γ₂ v ((lexOrder ord).degree M ⊔ (lexOrder ord).degree N),
      minorDistance ord M Q' < minorDistance ord M N := by
  let ptsM : Fin u → LatticePoint Q m := fun i ↦ phi Q m γ₁ (rM i, cM i)
  let ptsN : Fin v → LatticePoint Q m := fun i ↦ phi Q m γ₂ (rN i, cN i)
  have hptsM_inj : Function.Injective ptsM :=
    fun _ _ h ↦ hrM.injective (Prod.ext_iff.mp (phi_injective Q m γ₁ h)).1
  have hptsN_inj : Function.Injective ptsN :=
    fun _ _ h ↦ hrN.injective (Prod.ext_iff.mp (phi_injective Q m γ₂ h)).1
  have hM_page := sink_page_mono hγ₁ rM hcM
  have hN_page := source_page_mono hγ₂ hrN cN
  have hM_row := sink_row_strictMono hγ₁ hrM cM
  have hN_col := source_col_strictMono hγ₂ rN hcN
  have hM_col_same : ∀ {a b : Fin u}, (ptsM a).page = (ptsM b).page →
      (a < b ↔ (ptsM a).col.val < (ptsM b).col.val) := sink_col_lt_iff_same_page rM hcM
  have ht'_eq : ptsN t' = ptsM t := ht'
  have ht'_pg : (ptsN t').page = (ptsM t).page := congrArg LatticePoint.page ht'
  have hjt : j < t := hM_row.lt_iff_lt.mp (lt_of_le_of_lt htri.2.2.2.2.2.1 htri.2.2.2.2.2.2.1)
  have hkt' : k < t' := hN_col.lt_iff_lt.mp (by
    change (ptsN k).col.val < (ptsN t').col.val
    rw [ht'_eq]; exact lt_of_le_of_lt htri.2.2.2.2.2.2.2.1 htri.2.2.2.2.2.2.2.2)
  let y₂ := t'.val - k.val
  have ht_lt_u : t.val < u := t.isLt
  have ht'_lt_v : t'.val < v := t'.isLt
  have hy₂_pos : 0 < y₂ := by have : k.val < t'.val := hkt'; omega
  let a₀ := (rowIdxSourceIso Q m hγ₂ (rN t')).arrowIdx
  have hp₀ : outArrows Q γ₂ a₀ = (ptsN t').page := (page_phiSource hγ₂ (rN t') (cN t')).symm
  have hpg_block : ∀ i : Fin u, j.val ≤ i.val → i.val ≤ t.val →
      (ptsM i).page = outArrows Q γ₂ a₀ := fun i hi1 hi2 ↦
    le_antisymm ((hM_page (Fin.mk_le_mk.mpr hi2)).trans (ht'_pg.symm.trans hp₀.symm).le)
      ((hp₀.trans (ht'_pg.trans (htri.2.2.2.2.1.symm.trans htri.2.2.2.1.symm))).le.trans
        (hM_page (Fin.mk_le_mk.mpr hi1)))
  let rcQ' : Fin v → RowIdx Q m γ₂ × ColIdx Q m γ₂ := fun i ↦
    if hi : k.val ≤ i.val ∧ i.val < k.val + y₂ then
      let idxM : Fin u := ⟨j.val + (i.val - k.val), by have := hi.2; omega⟩
      liftSourcePoint hγ₂ a₀ (ptsM idxM) (hpg_block idxM (by dsimp [idxM]; omega)
        (by dsimp [idxM, y₂]; omega))
    else (rN i, cN i)
  have hrcQ'_phi : ∀ i : Fin v, phi Q m γ₂ (rcQ' i) =
      if hi : k.val ≤ i.val ∧ i.val < k.val + y₂ then
        ptsM ⟨j.val + (i.val - k.val), by have := hi.2; omega⟩
      else ptsN i := by
    intro i; dsimp [rcQ']; split_ifs with hi
    · exact phi_liftSourcePoint hγ₂ a₀ _ _
    · rfl
  have hrcQ'_mono : ∀ i (hi : i + 1 < v),
      (rcQ' ⟨i, by omega⟩).1 < (rcQ' ⟨i + 1, hi⟩).1 ∧
        (rcQ' ⟨i, by omega⟩).2 < (rcQ' ⟨i + 1, hi⟩).2 := by
    intro i hi
    by_cases h1 : k.val ≤ i ∧ i < k.val + y₂ <;> by_cases h2 : k.val ≤ i + 1 ∧ i + 1 < k.val + y₂
    · have hsame : (phi Q m γ₂ (rcQ' ⟨i, by omega⟩)).page =
          (phi Q m γ₂ (rcQ' ⟨i + 1, hi⟩)).page := by
        rw [hrcQ'_phi, hrcQ'_phi, dite_eq_left (by dsimp; exact h1),
          dite_eq_left (by dsimp; exact h2)]
        exact (hpg_block _ (by dsimp; omega) (by dsimp [y₂]; omega)).trans
          (hpg_block _ (by dsimp; omega) (by dsimp [y₂]; omega)).symm
      rw [(coord_lt_iff_val_lt_same_page hsame).1, (coord_lt_iff_val_lt_same_page hsame).2,
        hrcQ'_phi, hrcQ'_phi, dite_eq_left (by dsimp; exact h1), dite_eq_left (by dsimp; exact h2)]
      have hlt_u : (⟨j.val + (i - k.val), by have := h1.2; omega⟩ : Fin u) <
          ⟨j.val + (i + 1 - k.val), by have := h2.2; omega⟩ :=
        Fin.mk_lt_mk.mpr (by have := h1.1; omega)
      have hsame_M : (ptsM ⟨j.val + (i - k.val), by have := h1.2; omega⟩).page =
          (ptsM ⟨j.val + (i + 1 - k.val), by have := h2.2; omega⟩).page :=
        (hpg_block _ (by dsimp; omega) (by dsimp [y₂]; omega)).trans
          (hpg_block _ (by dsimp; omega) (by dsimp [y₂]; omega)).symm
      exact ⟨hM_row hlt_u, (hM_col_same hsame_M).mp hlt_u⟩
    · have hi_eq : (⟨i + 1, hi⟩ : Fin v) = t' := Fin.ext (by dsimp [y₂] at *; omega)
      have hsame : (phi Q m γ₂ (rcQ' ⟨i, by omega⟩)).page =
          (phi Q m γ₂ (rcQ' ⟨i + 1, hi⟩)).page := by
        rw [hrcQ'_phi, hrcQ'_phi, dite_eq_left (by dsimp; exact h1),
          dite_eq_right (by dsimp; exact h2), hi_eq]
        exact (hpg_block _ (by dsimp; omega) (by dsimp [y₂]; omega)).trans hp₀
      rw [(coord_lt_iff_val_lt_same_page hsame).1, (coord_lt_iff_val_lt_same_page hsame).2,
        hrcQ'_phi, hrcQ'_phi, dite_eq_left (by dsimp; exact h1), dite_eq_right (by dsimp; exact h2),
        hi_eq, ht'_eq]
      have hlt_u : (⟨j.val + (i - k.val), by have := h1.2; omega⟩ : Fin u) < t :=
        Fin.mk_lt_mk.mpr (by dsimp [y₂] at *; omega)
      have hsame_M : (ptsM ⟨j.val + (i - k.val), by have := h1.2; omega⟩).page =
          (ptsM t).page :=
        (hpg_block _ (by dsimp; omega) (by dsimp [y₂]; omega)).trans (hp₀.trans ht'_pg)
      exact ⟨hM_row hlt_u, (hM_col_same hsame_M).mp hlt_u⟩
    · have hi_eq : i + 1 = k.val := by omega
      have h_i : (⟨i, by omega⟩ : Fin v) = ⟨k.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      let k1 : Fin v := ⟨k.val - 1, by omega⟩
      have hk1_lt : k1 < k := Fin.mk_lt_mk.mpr (by omega)
      have h1f : ¬ (k.val ≤ (⟨i, by omega⟩ : Fin v).val ∧
          (⟨i, by omega⟩ : Fin v).val < k.val + y₂) := by dsimp; omega
      have h2t : k.val ≤ (⟨i + 1, hi⟩ : Fin v).val ∧
          (⟨i + 1, hi⟩ : Fin v).val < k.val + y₂ := by dsimp; omega
      have hj_eq : (⟨j.val + ((⟨i + 1, hi⟩ : Fin v).val - k.val),
          by have := h2t.2; omega⟩ : Fin u) = j := Fin.ext (by dsimp; omega)
      have hrc1 : rcQ' ⟨i, by omega⟩ = (rN k1, cN k1) := by
        dsimp [rcQ']; rw [dite_eq_right h1f, h_i]
      have hpj_pg : (ptsM j).page = outArrows Q γ₂ a₀ :=
        (htri.2.2.2.1.trans htri.2.2.2.2.1).trans (ht'_pg.symm.trans hp₀.symm)
      have hrc2 : rcQ' ⟨i + 1, hi⟩ = liftSourcePoint hγ₂ a₀ (ptsM j) hpj_pg := by
        dsimp [rcQ']; rw [dite_eq_left h2t]
        have h_congr : ∀ (x : Fin u) (hx : (ptsM x).page = outArrows Q γ₂ a₀), x = j →
            liftSourcePoint hγ₂ a₀ (ptsM x) hx = liftSourcePoint hγ₂ a₀ (ptsM j) hpj_pg := by
          rintro x hx rfl; rfl
        exact h_congr _ _ hj_eq
      rw [hrc1, hrc2]
      have hcol_lt : cN k1 < (liftSourcePoint hγ₂ a₀ (ptsM j) hpj_pg).2 := by
        rw [← (colIdxSourceIso Q m hγ₂).lt_iff_lt, Fin.lt_def]
        have hc1 : (colIdxSourceIso Q m hγ₂ (cN k1)).val = (ptsN k1).col.val :=
          (col_val_phiSource hγ₂ _ _).symm
        have hc2 : (colIdxSourceIso Q m hγ₂ (liftSourcePoint hγ₂ a₀ (ptsM j) hpj_pg).2).val =
            (ptsM j).col.val := by simp [liftSourcePoint]
        rw [hc1, hc2]; exact lt_of_lt_of_le (hN_col hk1_lt) htri.2.2.2.2.2.2.2.1
      refine ⟨?_, hcol_lt⟩
      by_cases hpg : (ptsN k1).page = (ptsM j).page
      · have hsame : (phi Q m γ₂ (rN k1, cN k1)).page =
            (phi Q m γ₂ (liftSourcePoint hγ₂ a₀ (ptsM j) hpj_pg)).page := by
          rw [phi_liftSourcePoint hγ₂ a₀]; exact hpg
        rw [(coord_lt_iff_val_lt_same_page hsame).1, phi_liftSourcePoint hγ₂ a₀]
        by_contra hge
        rw [not_lt] at hge
        have hrow_t : (ptsN k1).row.val < (ptsM t).row.val := by
          rw [← ht'_eq]
          exact (coord_lt_iff_val_lt_same_page
            (hpg.trans (htri.2.2.2.1.trans htri.2.2.2.2.1) |>.trans ht'_pg.symm)).1.mp
            (hrN (lt_trans hk1_lt hkt'))
        have htri1 : IsViolationTriple (ptsM j) (ptsN k1) (ptsM t) :=
          ⟨fun e ↦ (lt_of_lt_of_le (hN_col hk1_lt) htri.2.2.2.2.2.2.2.1).ne
              (congrArg (fun p : LatticePoint Q m ↦ p.col.val) e.symm),
           fun e ↦ (lt_trans (hN_col hk1_lt) (lt_of_le_of_lt htri.2.2.2.2.2.2.2.1
             htri.2.2.2.2.2.2.2.2)).ne (congrArg (fun p : LatticePoint Q m ↦ p.col.val) e),
           htri.2.2.1, hpg.symm, hpg.trans (htri.2.2.2.1.trans htri.2.2.2.2.1),
           hge, hrow_t,
           (lt_of_lt_of_le (hN_col hk1_lt) htri.2.2.2.2.2.2.2.1).le,
           htri.2.2.2.2.2.2.2.2⟩
        exact hk1_lt.ne (hmin_jk j le_rfl k1 hk1_lt.le htri1).2
      · have hpg_le : (ptsN k1).page ≤ (ptsM j).page := by
          have := hN_page (lt_trans hk1_lt hkt').le
          dsimp only at this
          rwa [ht', ← htri.2.2.2.2.1, ← htri.2.2.2.1] at this
        have hpg_lt : (ptsN k1).page < (ptsM j).page := lt_of_le_of_ne hpg_le hpg
        rw [page_phiSource hγ₂, hpj_pg, (outArrows Q γ₂).lt_iff_lt] at hpg_lt
        rw [← (rowIdxSourceIso Q m hγ₂).lt_iff_lt, SourceRowIdx.lt_iff]
        have ha_eq :
            (rowIdxSourceIso Q m hγ₂ (liftSourcePoint hγ₂ a₀ (ptsM j) hpj_pg).1).arrowIdx =
              a₀ := by
          simp [liftSourcePoint]
        exact Or.inl (lt_of_lt_of_eq hpg_lt ha_eq.symm)
    · rw [show rcQ' ⟨i, by omega⟩ = (rN ⟨i, by omega⟩, cN ⟨i, by omega⟩) from by
          dsimp only [rcQ']; rw [dite_eq_right h1],
        show rcQ' ⟨i + 1, hi⟩ = (rN ⟨i + 1, hi⟩, cN ⟨i + 1, hi⟩) from by
          dsimp only [rcQ']; rw [dite_eq_right h2]]
      exact ⟨hrN (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)),
        hcN (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))⟩
  let rQ' := Prod.fst ∘ rcQ'
  let cQ' := Prod.snd ∘ rcQ'
  have hrQ' : StrictMono rQ' := strictMono_fin_of_lt_succ fun i hi ↦ (hrcQ'_mono i hi).1
  have hcQ' : StrictMono cQ' := strictMono_fin_of_lt_succ fun i hi ↦ (hrcQ'_mono i hi).2
  let Q' := pseudoMinor Q m K γ₂ rQ' cQ'
  let idxQ' : Fin v → LatticePoint Q m := fun i ↦ phi Q m γ₂ (rcQ' i)
  have hidxQ'_inj : Function.Injective idxQ' :=
    fun _ _ h ↦ hrQ'.injective (Prod.ext_iff.mp (phi_injective Q m γ₂ h)).1
  have h_out_M : ∀ i : Fin v, k.val ≤ i.val → i.val < k.val + y₂ →
      ptsN i ∉ Finset.univ.image ptsM := by
    intro i hi1 hi2
    rcases eq_or_lt_of_le hi1 with heq | hlt
    · exact (Fin.ext heq.symm : i = k) ▸ hk_not_M
    · exact h_no_inc_N i hlt (Fin.mk_lt_mk.mpr (by dsimp [y₂] at hi2; omega))
  have h_out_N : ∀ l (hl : l < y₂),
      ptsM ⟨j.val + l, by have := hl; omega⟩ ∉ Finset.univ.image ptsN := by
    intro l hl
    rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hpos
    · rw [show (⟨j.val + 0, by have := hl; omega⟩ : Fin u) = j from Fin.ext (Nat.add_zero _)]
      exact hj_not_N
    · exact h_no_inc_M _ (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by dsimp [y₂] at hl; omega))
  obtain ⟨hsub, _, hdist_sum⟩ := transplant_distance_identity ptsN ptsM hptsN_inj hptsM_inj
    k.val y₂ j.val (by dsimp [y₂]; omega) (by dsimp [y₂]; omega) h_out_M h_out_N idxQ' hrcQ'_phi
    hidxQ'_inj
  have hQ'_vars : minorVars ord Q' = Finset.univ.image idxQ' :=
    minorVars_pseudoMinor hord₂ hrQ' hcQ'
  have hM_vars : minorVars ord (pseudoMinor Q m K γ₁ rM cM) = Finset.univ.image ptsM :=
    minorVars_pseudoMinor hord₁ hrM hcM
  have hN_vars : minorVars ord (pseudoMinor Q m K γ₂ rN cN) = Finset.univ.image ptsN :=
    minorVars_pseudoMinor hord₂ hrN hcN
  refine ⟨Q', ?_, ?_⟩
  · rw [mem_divMinorSet_iff_subset hord₂]
    refine ⟨⟨rQ', cQ', hrQ', hcQ', rfl⟩, ?_⟩
    rw [support_sup_eq', ← minorVars_def, ← minorVars_def, hQ'_vars, hM_vars, hN_vars,
      Finset.union_comm]
    exact hsub
  · rw [minorDistance_comm, minorDistance_def, minorDistance_def, hQ'_vars, hM_vars, hN_vars,
      symmDiff_comm (Finset.univ.image ptsM) (Finset.univ.image ptsN)]
    omega

/-- Stronger contrapositive of the bipartite non-violation proposition: if `(M, N)` has a
violation for a sink `γ₁` and a source `γ₂`, then either some `P ∈ D_u^L(A_{γ₁})` satisfies
`d(P, N) < d(M, N)` or some `Q' ∈ D_v^L(A_{γ₂})` satisfies `d(M, Q') < d(M, N)`. -/
theorem exists_divMinor_lt_distance_of_hasViolation [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ₁ γ₂ : Fin Q.numVertices}
    (hγ₁ : Q.isSink γ₁ = true) (hγ₂ : Q.isSink γ₂ = false)
    (hord₁ : IsConsistentWith Q m ord γ₁) (hord₂ : IsConsistentWith Q m ord γ₂)
    {u v : ℕ} {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ₁ u) (hN : N ∈ minorSet Q m K γ₂ v)
    (hviol : HasViolation ord M N) :
    let L := (lexOrder ord).degree M ⊔ (lexOrder ord).degree N
    (∃ P ∈ divMinorSet Q m K ord γ₁ u L, minorDistance ord P N < minorDistance ord M N) ∨
      (∃ Q' ∈ divMinorSet Q m K ord γ₂ v L, minorDistance ord M Q' < minorDistance ord M N) := by
  rcases subsingleton_or_nontrivial K with hsub | hnontriv
  · rcases hviol with ⟨p_i, hi, -⟩
    rw [Subsingleton.elim M 0, minorVars_zero] at hi
    exact (Finset.notMem_empty _ hi).elim
  · classical
    rcases hM with ⟨rM, cM, hrM, hcM, rfl⟩
    rcases hN with ⟨rN, cN, hrN, hcN, rfl⟩
    let M := pseudoMinor Q m K γ₁ rM cM
    let N := pseudoMinor Q m K γ₂ rN cN
    let ptsM : Fin u → LatticePoint Q m := fun i ↦ phi Q m γ₁ (rM i, cM i)
    let ptsN : Fin v → LatticePoint Q m := fun i ↦ phi Q m γ₂ (rN i, cN i)
    have hVM : minorVars ord M = Finset.univ.image ptsM := minorVars_pseudoMinor hord₁ hrM hcM
    have hVN : minorVars ord N = Finset.univ.image ptsN := minorVars_pseudoMinor hord₂ hrN hcN
    have hM_nwse : ∀ p ∈ minorVars ord M, ∀ q ∈ minorVars ord M, p ≠ q →
        ∃ a b, phi Q m γ₁ a = p ∧ phi Q m γ₁ b = q ∧ IsNWSE a b := by
      intro p hp q hq hne; rw [hVM] at hp hq
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨(rM a, cM a), (rM b, cM b), rfl, rfl,
        isNWSE_diag hrM hcM (fun h ↦ hne (congrArg ptsM h))⟩
    have hN_nwse : ∀ p ∈ minorVars ord N, ∀ q ∈ minorVars ord N, p ≠ q →
        ∃ a b, phi Q m γ₂ a = p ∧ phi Q m γ₂ b = q ∧ IsNWSE a b := by
      intro p hp q hq hne; rw [hVN] at hp hq
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨(rN a, cN a), (rN b, cN b), rfl, rfl,
        isNWSE_diag hrN hcN (fun h ↦ hne (congrArg ptsN h))⟩
    have hM_page := sink_page_mono hγ₁ rM hcM
    have hN_page := source_page_mono hγ₂ hrN cN
    have hM_row := sink_row_strictMono hγ₁ hrM cM
    have hN_col := source_col_strictMono hγ₂ rN hcN
    have hM_col_same : ∀ {a b : Fin u}, (ptsM a).page = (ptsM b).page →
        (a < b ↔ (ptsM a).col.val < (ptsM b).col.val) := sink_col_lt_iff_same_page rM hcM
    have hN_row_same : ∀ {a b : Fin v}, (ptsN a).page = (ptsN b).page →
        (a < b ↔ (ptsN a).row.val < (ptsN b).row.val) := source_row_lt_iff_same_page hrN cN
    let C_t := Finset.univ.filter fun t₁ : Fin u ↦
      ptsM t₁ ∈ minorVars ord N ∧ ∃ j₁ k₁, IsViolationTriple (ptsM j₁) (ptsN k₁) (ptsM t₁)
    have hCt_ne : C_t.Nonempty := by
      rcases hviol with ⟨p_i, hi, p_j, hj, p_k, hk, htri₀⟩
      rw [hVM] at hi; rw [hVN] at hj
      obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.mp hi; obtain ⟨k₀, -, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_inter.mp hk
      rw [hVM] at hk₁
      obtain ⟨t₀, -, ht₀⟩ := Finset.mem_image.mp hk₁
      exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀ ▸ hk₂, j₀, k₀, ht₀ ▸ htri₀⟩⟩
    let t : Fin u := C_t.min' hCt_ne
    have ht_mem := Finset.mem_filter.mp (Finset.min'_mem C_t hCt_ne)
    have ht_min : ∀ t₁ : Fin u, ptsM t₁ ∈ minorVars ord N →
        (∃ j₁ k₁, IsViolationTriple (ptsM j₁) (ptsN k₁) (ptsM t₁)) → t ≤ t₁ := fun t₁ h1 h2 ↦
      Finset.min'_le C_t t₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
    let C_jk := (Finset.univ ×ˢ Finset.univ : Finset (Fin u × Fin v)).filter
      fun jk ↦ IsViolationTriple (ptsM jk.1) (ptsN jk.2) (ptsM t)
    have hCjk_ne : C_jk.Nonempty := by
      rcases ht_mem.2.2 with ⟨j₁, k₁, htri₁⟩
      exact ⟨(j₁, k₁), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, htri₁⟩⟩
    obtain ⟨⟨j, k⟩, hjk_mem, hjk_min⟩ :=
      Finset.exists_min_image C_jk (fun jk ↦ jk.1.val + jk.2.val) hCjk_ne
    have htri : IsViolationTriple (ptsM j) (ptsN k) (ptsM t) :=
      (Finset.mem_filter.mp hjk_mem).2
    obtain ⟨t', -, ht'⟩ := Finset.mem_image.mp (hVN ▸ ht_mem.2.1)
    have hjt : j < t := hM_row.lt_iff_lt.mp (lt_of_le_of_lt htri.2.2.2.2.2.1 htri.2.2.2.2.2.2.1)
    have h_sd := mem_sdiff_of_isViolationTriple hM_nwse hN_nwse
      (hVM ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (hVN ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) htri
    have hj_not_N : ptsM j ∉ Finset.univ.image ptsN := hVN ▸ (Finset.mem_sdiff.mp h_sd.1).2
    have hk_not_M : ptsN k ∉ Finset.univ.image ptsM := hVM ▸ (Finset.mem_sdiff.mp h_sd.2).2
    have hmin_jk : ∀ j₁ : Fin u, j₁ ≤ j → ∀ k₁ : Fin v, k₁ ≤ k →
        IsViolationTriple (ptsM j₁) (ptsN k₁) (ptsM t) → j₁ = j ∧ k₁ = k := by
      intro j₁ hj₁ k₁ hk₁ htri₁
      have hsum := hjk_min (j₁, k₁) (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, htri₁⟩)
      dsimp at hsum
      have hj_val : j₁.val = j.val := by
        have : j₁.val ≤ j.val := hj₁; have : k₁.val ≤ k.val := hk₁; omega
      have hk_val : k₁.val = k.val := by
        have : j₁.val ≤ j.val := hj₁; have : k₁.val ≤ k.val := hk₁; omega
      exact ⟨Fin.ext hj_val, Fin.ext hk_val⟩
    have h_no_inc_M : ∀ i : Fin u, j < i → i < t → ptsM i ∉ Finset.univ.image ptsN := by
      intro i hij hit hiN
      have hpg : (ptsM i).page = (ptsM t).page :=
        le_antisymm (hM_page hit.le) ((htri.2.2.2.1.trans htri.2.2.2.2.1) ▸ hM_page hij.le)
      have hpg_jk : (ptsM i).page = (ptsN k).page := hpg.trans htri.2.2.2.2.1.symm
      have hcol_gt : (ptsN k).col.val < (ptsM i).col.val :=
        lt_of_le_of_lt htri.2.2.2.2.2.2.2.1
          ((hM_col_same (htri.2.2.2.1.trans htri.2.2.2.2.1 |>.trans hpg.symm)).mp hij)
      have hrow_gt : (ptsN k).row.val < (ptsM i).row.val := by
        have hne : ptsN k ≠ ptsM i := fun h ↦ by rw [h] at hcol_gt; exact lt_irrefl _ hcol_gt
        obtain ⟨a, b, ha, hb, hnwse⟩ := hN_nwse (ptsN k)
          (hVN ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) (ptsM i) (hVN ▸ hiN) hne
        have ha_pg : (phi Q m γ₂ a).page = (phi Q m γ₂ b).page := by rw [ha, hb]; exact hpg_jk.symm
        rcases same_page_nwse_of_isNWSE ha_pg hnwse with ⟨hr, hc⟩ | ⟨hr, hc⟩
        · rw [ha, hb] at hr; exact hr
        · rw [ha, hb] at hc; exact (lt_asymm hcol_gt hc).elim
      have htri_i : IsViolationTriple (ptsM j) (ptsN k) (ptsM i) :=
        ⟨htri.1, fun h ↦ by rw [h] at hcol_gt; exact lt_irrefl _ hcol_gt,
         fun h ↦ (hM_row hij).ne (congrArg (fun p : LatticePoint Q m ↦ p.row.val) h),
         htri.2.2.2.1, hpg_jk.symm, htri.2.2.2.2.2.1, hrow_gt, htri.2.2.2.2.2.2.2.1,
         (hM_col_same (htri.2.2.2.1.trans htri.2.2.2.2.1 |>.trans hpg.symm)).mp hij⟩
      exact (ht_min i (hVN ▸ hiN) ⟨j, k, htri_i⟩).not_gt hit
    have h_no_inc_N : ∀ i : Fin v, k < i → i < t' → ptsN i ∉ Finset.univ.image ptsM := by
      intro i hki hit' hiM
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hiM
      have hpg : (ptsN i).page = (ptsM t).page :=
        le_antisymm (ht' ▸ hN_page hit'.le) (htri.2.2.2.2.1 ▸ hN_page hki.le)
      have hpg_jx : (ptsM j).page = (ptsM x).page :=
        ((htri.2.2.2.1.trans htri.2.2.2.2.1).trans hpg.symm).trans
          (congrArg LatticePoint.page hx.symm)
      have hrow_kx : (ptsN k).row.val < (ptsM x).row.val := by
        rw [hx]
        exact (hN_row_same (htri.2.2.2.2.1.trans hpg.symm)).mp hki
      have hrow_gt : (ptsM j).row.val < (ptsM x).row.val :=
        lt_of_le_of_lt htri.2.2.2.2.2.1 hrow_kx
      have hjx : j < x := hM_row.lt_iff_lt.mp hrow_gt
      have hxt : x < t := hM_row.lt_iff_lt.mp (by
        change (ptsM x).row.val < (ptsM t).row.val
        rw [hx, ← ht']
        exact (hN_row_same (hpg.trans (congrArg LatticePoint.page ht'.symm))).mp hit')
      have hcol_gt : (ptsM j).col.val < (ptsM x).col.val := (hM_col_same hpg_jx).mp hjx
      have htri_x : IsViolationTriple (ptsM j) (ptsN k) (ptsM x) :=
        ⟨htri.1,
         fun h ↦ hrow_kx.ne (congrArg (fun p : LatticePoint Q m ↦ p.row.val) h),
         fun h ↦ hrow_gt.ne (congrArg (fun p : LatticePoint Q m ↦ p.row.val) h),
         htri.2.2.2.1, htri.2.2.2.1.symm.trans hpg_jx,
         htri.2.2.2.2.2.1, hrow_kx, htri.2.2.2.2.2.2.2.1, hcol_gt⟩
      exact (ht_min x (by rw [hVN, hx]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
        ⟨j, k, htri_x⟩).not_gt hxt
    by_cases hy : t.val - j.val ≤ t'.val - k.val
    · exact Or.inl (bipartite_splice_sink hγ₁ hγ₂ hord₁ hord₂ hrM hcM hrN hcN ht' htri
        hj_not_N hk_not_M hmin_jk h_no_inc_M h_no_inc_N hy)
    · exact Or.inr (bipartite_splice_source hγ₁ hγ₂ hord₁ hord₂ hrM hcM hrN hcN ht' htri
        hj_not_N hk_not_M hmin_jk h_no_inc_M h_no_inc_N (Nat.lt_of_not_le hy))

/-- If two minors `M ∈ D_u(A_{γ₁})` (sink `γ₁`) and `N ∈ D_v(A_{γ₂})` (source `γ₂`) are
`(A, B)`-adjacent, then there is no violation of `(M, N)`. -/
theorem not_hasViolation_of_isABAdjacent [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ₁ γ₂ : Fin Q.numVertices}
    (hγ₁ : Q.isSink γ₁ = true) (hγ₂ : Q.isSink γ₂ = false)
    (hord₁ : IsConsistentWith Q m ord γ₁) (hord₂ : IsConsistentWith Q m ord γ₂)
    {u v : ℕ} {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ₁ u) (hN : N ∈ minorSet Q m K γ₂ v)
    (hadj : IsABAdjacent Q m K ord γ₁ γ₂ u v M N) :
    ¬ HasViolation ord M N := by
  intro hviol
  rcases exists_divMinor_lt_distance_of_hasViolation hγ₁ hγ₂ hord₁ hord₂ hM hN hviol with
    ⟨P, hP, hlt⟩ | ⟨Q', hQ', hlt⟩
  · exact hadj.2.1 P hP hlt
  · exact hadj.2.2 Q' hQ' hlt

end BipartiteTransplant

end Papers.arxiv_2305_01724
