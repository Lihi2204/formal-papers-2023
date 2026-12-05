module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minquan Cheng, Kai Wan, Petros Elia,
   Giuseppe Caire, "Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design",
   arXiv:2310.20239, https://arxiv.org/abs/2310.20239, DOI:
   https://doi.org/10.1109/tit.2025.3567008. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_20239/README.md.
-/

public import Papers.arxiv_2310_20239.TDesignArrays

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial `t`-Design Multiaccess and Shared-Link Schemes (`arXiv:2310.20239`)

Vandermonde MDS-compressed multiaccess coded caching (MACC) schemes from `t-(Γ, L, 1)`-designs,
zero-memory unachievability disproof and repaired lower-convex-envelope theorem, combinatorial
`L-(Γ, L, 1)` multiaccess specialization, and shared-link PDA/scheme extensions (including
Maddah-Ali--Niesen, combinatorial-topology, and `2-(Γ, 3, 1)` Steiner triple system
specializations) under standard Lean axioms, for Cheng--Wan--Elia--Caire, *Coded Caching Schemes
for Multiaccess Topologies via Combinatorial Design*
(`GMACC-10-10.tex`).

## Main declarations

- `Papers.arxiv_2310_20239.maccSchemeOfCandidatePDAMDS`, `maccSchemeOfCandidatePDAMDS_realizes`,
  `tDesignValidCandidatePDA`, `tDesignKnownSet`, `tDesignMDSMACCScheme`,
  `tDesignMDSMACCScheme_realizes`.
- `Papers.arxiv_2310_20239.not_isMACCAchievable_zero_zero`,
  `not_isMACCAchievable_unrepaired_tDesign_convexHull`, `completeTwoFourBlocks`,
  `isTDesign_completeTwoFourBlocks`, `not_isMACCAchievable_unrepaired_completeTwoFour`,
  `tDesignMACCAnchor`, `theorem_tDesign_macc_point`, `theorem_tDesign_macc_convexHull`.
- `Papers.arxiv_2310_20239.tDesignLoad_self_eq`, `tDesign_macc_covers_combinatorial`.
- `Papers.arxiv_2310_20239.corollary_design_exists_isPDA`,
  `corollary_design_sharedLink_achievable`, `corollary_design_covers_MN`,
  `corollary_design_covers_combinatorial`, `corollary_design_sts_exists_isPDA`,
  `corollary_design_sts_sharedLink`, `corollary_design_sts_sharedLink_displayed`,
  `corollary_design_sts_sharedLink_at_one`.

## Source correspondence

- Section V.D, Eq. (36) (`\label{sub-perform}`, `GMACC-10-10.tex`, lines
  1569--1600): `maccSchemeOfCandidatePDAMDS`, `maccSchemeOfCandidatePDAMDS_realizes`,
  `tDesignMDSMACCScheme`, `tDesignMDSMACCScheme_realizes`.
- Theorem 1 (`\label{th-PDA-SS}`, Eq. (13) `\label{eq-load}`, lines 872--883):
  `not_isMACCAchievable_zero_zero`, `not_isMACCAchievable_unrepaired_tDesign_convexHull`,
  `not_isMACCAchievable_unrepaired_completeTwoFour`, `tDesignMACCAnchor`,
  `theorem_tDesign_macc_point`, `theorem_tDesign_macc_convexHull`.
- Section IV.A combinatorial access topology `L-(Γ, L, 1)` specialization (line 946):
  `tDesignLoad_self_eq`, `tDesign_macc_covers_combinatorial`.
- Section IV.B Corollary 1 and shared-link comparisons, Eqs. (16) and (18)
  (`\label{sub:extension to shared-link}`, lines 967--980, 1000--1004, 1031--1046):
  `corollary_design_exists_isPDA`, `corollary_design_sharedLink_achievable`,
  `corollary_design_covers_MN`, `corollary_design_covers_combinatorial`,
  `corollary_design_sts_exists_isPDA`, `corollary_design_sts_sharedLink`,
  `corollary_design_sts_sharedLink_displayed`, `corollary_design_sts_sharedLink_at_one`.
  Formalization note on `\label{eq-compar-numberic}` (lines 1035, 1045): for a `2-(Γ, 3, 1)`
  design, `S ≤ Γ.choose (2 + g) - K * Nat.choose 3 (2 + g)` and line 1045's displayed load
  `(Γ - g) * (Γ - g - 1) / (3 * (2 + g) * (1 + g))` is achievable for all `1 ≤ g ≤ Γ - 3`
  (`corollary_design_sts_sharedLink_displayed`), with the subtracted term `- K / (3 * Γ)` at
  `g = 1` yielding the sharper bound in `corollary_design_sts_sharedLink_at_one`.

## Formalization Notes

- In Theorem 1 (`\label{th-PDA-SS}`, Eq. (13) `\label{eq-load}`, lines 872--883), including
  `μ = 0` (`g = 0`) evaluates `R_Th1(0) = 0` (`tDesignLoad_zero_of_isTDesign`), placing
  `(M, R) = (0, 0)` in the claimed convex hull, whereas `(0, 0)` is unachievable
  (`not_isMACCAchievable_zero_zero`, `not_isMACCAchievable_unrepaired_tDesign_convexHull`,
  `not_isMACCAchievable_unrepaired_completeTwoFour`). Repaired in `theorem_tDesign_macc_convexHull`
  by anchoring `g = 0` at `(0, min K N)` via `tDesignMACCAnchor`.
-/

public section

namespace Papers.arxiv_2310_20239

open Finset

/-! ### 1. Vandermonde MDS-compressed multiaccess scheme for `t-(Γ, L, 1)`-designs -/

/-- Any finite index type `I` of cardinality at most `p` admits an injection into `ZMod p`. -/
lemma injective_into_zmod {I : Type*} [Fintype I] {p : ℕ} (hcard : Fintype.card I ≤ p) :
    ∃ α : I → ZMod p, Function.Injective α := by
  by_cases hp : p = 0
  · subst hp; have : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨isEmptyElim, fun i ↦ isEmptyElim i⟩
  · have : NeZero p := ⟨hp⟩
    let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    refine ⟨fun i ↦ ((e i : ℕ) : ZMod p), fun i₁ i₂ h ↦ e.injective (Fin.ext ?_)⟩
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ((e i₁).isLt.trans_le hcard),
      Nat.mod_eq_of_lt ((e i₂).isLt.trans_le hcard)] at hv

/-- Vandermonde MDS-compressed MACC scheme built from a candidate delivery array `Q` over message
labels `I` and per-user locally reconstructible subsets `knownSet u` of size at least `s'`. -/
noncomputable def maccSchemeOfCandidatePDAMDS {L K Γ N F s' : ℕ} {row X usr I Fq : Type*}
    [Fintype row] [Fintype X] [Fintype usr] [Fintype I] [DecidableEq I] [Field Fq]
    {B : usr → Finset X} (C : NodePlacementArray row X) (Q : Matrix row usr (PDAEntry I))
    (hΓ : Fintype.card X = Γ) (hK : Fintype.card usr = K) (hF : Fintype.card row = F)
    (hK_pos : 0 < K) (hN_pos : 0 < N) (hF_pos : 0 < F) (hB : ∀ u : usr, #(B u) = L)
    (α : I → Fq) (hα : Function.Injective α)
    (hQstar : ∀ j u, Q j u = .star ↔ ∃ x ∈ B u, C j x = true)
    (hC3 : ∀ (j₁ j₂ : row) (u₁ u₂ : usr) (i : I),
      (j₁, u₁) ≠ (j₂, u₂) → Q j₁ u₁ = .msg i → Q j₂ u₂ = .msg i →
      j₁ ≠ j₂ ∧ u₁ ≠ u₂ ∧ Q j₁ u₂ = .star ∧ Q j₂ u₁ = .star)
    (knownSet : usr → Finset I) (hk_card : ∀ u, s' ≤ #(knownSet u))
    (hknown_star : ∀ u, ∀ i ∈ knownSet u, ∀ j u', Q j u' = .msg i → Q j u = .star) :
    MACCScheme L K Γ N F B Fq := by
  classical
  let msg : (usr → Fin N) → (Fin N → row → Fq) → (I → Fq) := fun d W i ↦
    ∑ ju ∈ Finset.univ.filter (fun ju : row × usr ↦ Q ju.1 ju.2 = .msg i), W (d ju.2) ju.1
  let recMap : (usr → Fin N) → ∀ u : usr,
      (Fin N → {j : row // ∃ x ∈ B u, C j x = true} → Fq) → (I → Fq) → (row → Fq) :=
    fun d u loc m j ↦ match h : Q j u with
      | .star => loc (d u) ⟨j, (hQstar j u).mp h⟩
      | .msg i => m i -
          ∑ ju ∈ (Finset.univ.filter (fun ju : row × usr ↦ Q ju.1 ju.2 = .msg i)).erase (j, u),
            if h' : Q ju.1 u = .star then loc (d ju.2) ⟨ju.1, (hQstar ju.1 u).mp h'⟩ else 0
  let compMap : ∀ (d : usr → Fin N) (u : usr),
      (Fin N → {j : row // ∃ x ∈ B u, C j x = true} → Fq) → (knownSet u → Fq) :=
    fun d u loc i ↦ ∑ ju ∈ Finset.univ.filter (fun ju : row × usr ↦ Q ju.1 ju.2 = .msg i.1),
      if h' : Q ju.1 u = .star then loc (d ju.2) ⟨ju.1, (hQstar ju.1 u).mp h'⟩ else 0
  refine maccSchemeOfMDSCompression C hΓ hK hF hK_pos hN_pos hF_pos hB α hα msg recMap ?_
    (fun _ u ↦ knownSet u) (fun _ u ↦ hk_card u) compMap ?_
  · intro d u W; ext j; dsimp only [recMap, msg]; split
    · rfl
    · next i h =>
        let filt := Finset.univ.filter (fun ju : row × usr ↦ Q ju.1 ju.2 = .msg i)
        have hmem : (j, u) ∈ filt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        have hsum : ∑ ju ∈ filt.erase (j, u),
            (if h' : Q ju.1 u = .star then W (d ju.2) ju.1 else 0) =
            ∑ ju ∈ filt.erase (j, u), W (d ju.2) ju.1 :=
          Finset.sum_congr rfl fun ju hju ↦ by
            obtain ⟨hne, hju'⟩ := Finset.mem_erase.mp hju
            simp only [(hC3 ju.1 j ju.2 u i hne (Finset.mem_filter.mp hju').2 h).2.2.1, ↓reduceDIte]
        have htot := Finset.add_sum_erase filt (fun ju : row × usr ↦ W (d ju.2) ju.1) hmem
        change (∑ ju ∈ filt, W (d ju.2) ju.1) -
          ∑ ju ∈ filt.erase (j, u), (if h' : Q ju.1 u = .star then W (d ju.2) ju.1 else 0) =
          W (d u) j
        rw [hsum, ← htot, add_sub_cancel_right]
  · intro d u W; ext ⟨i, hi⟩; dsimp only [compMap, msg]
    exact Finset.sum_congr rfl fun ju hju ↦ by
      simp only [hknown_star u i hi ju.1 ju.2 (Finset.mem_filter.mp hju).2, ↓reduceDIte]

/-- Memory-load realization guarantee for `maccSchemeOfCandidatePDAMDS`. -/
theorem maccSchemeOfCandidatePDAMDS_realizes {L K Γ N F Z_node s' : ℕ} {row X usr I Fq : Type*}
    [Fintype row] [Fintype X] [Fintype usr] [Fintype I] [DecidableEq I] [Field Fq]
    {B : usr → Finset X} (C : NodePlacementArray row X) (Q : Matrix row usr (PDAEntry I))
    (hΓ : Fintype.card X = Γ) (hK : Fintype.card usr = K) (hF : Fintype.card row = F)
    (hK_pos : 0 < K) (hN_pos : 0 < N) (hF_pos : 0 < F) (hB : ∀ u : usr, #(B u) = L)
    (hC_col : ∀ x : X, #(Finset.univ.filter fun j : row ↦ C j x = true) ≤ Z_node)
    (α : I → Fq) (hα : Function.Injective α)
    (hQstar : ∀ j u, Q j u = .star ↔ ∃ x ∈ B u, C j x = true)
    (hC3 : ∀ (j₁ j₂ : row) (u₁ u₂ : usr) (i : I),
      (j₁, u₁) ≠ (j₂, u₂) → Q j₁ u₁ = .msg i → Q j₂ u₂ = .msg i →
      j₁ ≠ j₂ ∧ u₁ ≠ u₂ ∧ Q j₁ u₂ = .star ∧ Q j₂ u₁ = .star)
    (knownSet : usr → Finset I) (hk_card : ∀ u, s' ≤ #(knownSet u))
    (hknown_star : ∀ u, ∀ i ∈ knownSet u, ∀ j u', Q j u' = .msg i → Q j u = .star) :
    (maccSchemeOfCandidatePDAMDS C Q hΓ hK hF hK_pos hN_pos hF_pos hB α hα hQstar hC3
      knownSet hk_card hknown_star).Realizes
      ((Z_node : ℝ) / (F : ℝ) * (N : ℝ)) (((Fintype.card I - s' : ℕ) : ℝ) / (F : ℝ)) := by
  classical
  exact maccSchemeOfMDSCompression_realizes C hΓ hK hF hK_pos hN_pos hF_pos hB hC_col α hα _ _ _
    _ _ _ _

/-- Reduces `((Γ - 1).choose (g - 1) * L.choose t) / (Γ.choose g * L.choose t) * N` to
`(g / Γ) * N` when `t ≤ L` and `1 ≤ g ≤ Γ`. -/
lemma node_mem_ratio_eq {Γ L t g N : ℕ} (htL : t ≤ L) (hg : 1 ≤ g) (hgΓ : g ≤ Γ) :
    (((Γ - 1).choose (g - 1) * L.choose t : ℕ) : ℝ) /
      ((Γ.choose g * L.choose t : ℕ) : ℝ) * (N : ℝ) = (g : ℝ) / (Γ : ℝ) * (N : ℝ) := by
  have hΓ_pos : 0 < Γ := by omega
  have hLt_ne : (L.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htL).ne'
  have hΓg_ne : (Γ.choose g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hgΓ).ne'
  have hΓ_ne : (Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΓ_pos.ne'
  have hid := Nat.add_one_mul_choose_eq (Γ - 1) (g - 1)
  rw [Nat.sub_add_cancel hΓ_pos, Nat.sub_add_cancel hg] at hid
  have hidR : ((Γ : ℝ) * ((Γ - 1).choose (g - 1) : ℝ)) = (Γ.choose g : ℝ) * (g : ℝ) := by
    exact_mod_cast hid
  have hfrac : (((Γ - 1).choose (g - 1) * L.choose t : ℕ) : ℝ) /
      ((Γ.choose g * L.choose t : ℕ) : ℝ) = (g : ℝ) / (Γ : ℝ) := by
    push_cast; rw [mul_div_mul_right _ _ hLt_ne, div_eq_div_iff hΓg_ne hΓ_ne]; linarith [hidR]
  rw [hfrac]

/-- User-delivery array for a `t-(Γ, L, 1)`-design restricted to `TDesignValidMsg B_set t g`. -/
noncomputable def tDesignValidCandidatePDA {X : Type*} [Fintype X] [DecidableEq X] {t Γ L g : ℕ}
    (hg : 1 ≤ g) {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) :
    Matrix (TDesignRow X g L t) B_set (PDAEntry (TDesignValidMsg B_set t g)) :=
  Matrix.of fun j B ↦ match h : tDesignCandidatePDA g hB j B with
    | .star => .star
    | .msg S => .msg ⟨S.1, S.2, fun B' hB' hsub ↦
        not_mem_usedLabels_tDesignCandidatePDA_of_subset hg hB (B₀ := B') hB' hsub
          (mem_usedLabels.mpr ⟨j, B, h⟩)⟩

private lemma tDesign_hQstar {X : Type*} [Fintype X] [DecidableEq X] {t Γ L g : ℕ} (hg : 1 ≤ g)
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) (j : TDesignRow X g L t)
    (B : B_set) : tDesignValidCandidatePDA hg hB j B = .star ↔
      ∃ x ∈ B.1, tDesignNodePlacement X g L t j x = true := by
  rw [← inducedRetrieveArray_apply, ← tDesignCandidatePDA_eq_star_iff_retrieve g hB j B]
  dsimp [tDesignValidCandidatePDA]; split <;> simp_all

private lemma tDesign_hC3 {X : Type*} [Fintype X] [DecidableEq X] {t Γ L g : ℕ} (hg : 1 ≤ g)
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) (j₁ j₂ : TDesignRow X g L t)
    (B₁ B₂ : B_set) (S : TDesignValidMsg B_set t g) (hne : (j₁, B₁) ≠ (j₂, B₂))
    (h1 : tDesignValidCandidatePDA hg hB j₁ B₁ = .msg S)
    (h2 : tDesignValidCandidatePDA hg hB j₂ B₂ = .msg S) :
    j₁ ≠ j₂ ∧ B₁ ≠ B₂ ∧ tDesignValidCandidatePDA hg hB j₁ B₂ = .star ∧
      tDesignValidCandidatePDA hg hB j₂ B₁ = .star := by
  dsimp [tDesignValidCandidatePDA] at h1 h2; split at h1; · simp at h1
  next S₁ hm1 =>
    split at h2; · simp at h2
    next S₂ hm2 =>
      have hv1 : S₁.1 = S.1 := congrArg Subtype.val (PDAEntry.msg.inj h1)
      have hv2 : S₂.1 = S.1 := congrArg Subtype.val (PDAEntry.msg.inj h2)
      have he1 : S₁ = ⟨S.1, S.2.1⟩ := Subtype.ext hv1
      have he2 : S₂ = ⟨S.1, S.2.1⟩ := Subtype.ext hv2
      obtain ⟨hj, hk, hs1, hs2⟩ := tDesignCandidatePDA_c3 g hB j₁ j₂ B₁ B₂ ⟨S.1, S.2.1⟩ hne
        (he1 ▸ hm1) (he2 ▸ hm2)
      exact ⟨hj, hk, (tDesign_hQstar hg hB j₁ B₂).mpr ((inducedRetrieveArray_apply _ _ _ _).mp
          ((tDesignCandidatePDA_eq_star_iff_retrieve g hB j₁ B₂).mp hs1)),
        (tDesign_hQstar hg hB j₂ B₁).mpr ((inducedRetrieveArray_apply _ _ _ _).mp
          ((tDesignCandidatePDA_eq_star_iff_retrieve g hB j₂ B₁).mp hs2))⟩

/-- Valid multicast message labels `S` locally reconstructible by user `B` via
`t + 1 ≤ #(S.1 ∩ B.1) < t + g`. -/
noncomputable def tDesignKnownSet {X : Type*} [Fintype X] [DecidableEq X]
    (B_set : Finset (Finset X)) (t g : ℕ) (B : B_set) : Finset (TDesignValidMsg B_set t g) :=
  Finset.univ.filter fun S ↦ t + 1 ≤ #(S.1 ∩ B.1) ∧ #(S.1 ∩ B.1) < t + g

private lemma tDesign_knownSet_card {X : Type*} [Fintype X] [DecidableEq X] {t Γ L g : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) (B : B_set) :
    #(tDesignKnownSet B_set t g B) =
      ∑ i ∈ Finset.Ico 1 g, L.choose (t + i) * (Γ - L).choose (g - i) := by
  rw [← card_inter_range_powersetCard (t := t) (g := g) hB.card_ground (hB.card_block B.2)]
  refine Finset.card_bij (fun S _ ↦ S.1) (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun S₀ hS₀ ↦ ?_
  · rcases Finset.mem_filter.mp hS with ⟨_, hlo, hhi⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.1⟩, hlo, hhi⟩
  · rcases Finset.mem_filter.mp hS₀ with ⟨hp', hlo, hhi⟩
    have hScard := (Finset.mem_powersetCard.mp hp').2
    exact ⟨⟨S₀, hScard, not_subset_block_of_inter_bounds hB B.2 hScard hlo hhi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩, rfl⟩

private lemma tDesign_known_star {X : Type*} [Fintype X] [DecidableEq X] {t Γ L g : ℕ} (hg : 1 ≤ g)
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) (B : B_set)
    (S : TDesignValidMsg B_set t g) (hS : S ∈ tDesignKnownSet B_set t g B)
    (j : TDesignRow X g L t) (B' : B_set)
    (hmsg : tDesignValidCandidatePDA hg hB j B' = .msg S) :
    tDesignValidCandidatePDA hg hB j B = .star := by
  dsimp [tDesignValidCandidatePDA] at hmsg; split at hmsg; · simp at hmsg
  next S' hm =>
    have hv : S'.1 = S.1 := congrArg Subtype.val (PDAEntry.msg.inj hmsg)
    have heq : S' = ⟨S.1, S.2.1⟩ := Subtype.ext hv
    have hstar := proposition_one hB B B' j ⟨S.1, S.2.1⟩ (Finset.mem_filter.mp hS).2.1 (heq ▸ hm)
    exact (tDesign_hQstar hg hB j B).mpr ((inducedRetrieveArray_apply _ _ _ _).mp
      ((tDesignCandidatePDA_eq_star_iff_retrieve g hB j B).mp hstar))

private lemma card_validMsg_le_prime {X : Type*} [Fintype X] [DecidableEq X] {t Γ L g p : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) (hp : 2 ^ Γ < p) :
    Fintype.card (TDesignValidMsg B_set t g) ≤ p := by
  have h1 : Fintype.card (TDesignValidMsg B_set t g) ≤ Fintype.card (Finset X) :=
    Fintype.card_le_of_injective (fun S ↦ S.1) fun _ _ h ↦ Subtype.ext h
  rw [Fintype.card_finset, hB.card_ground] at h1; exact h1.trans hp.le

/-- Explicit `(Γ.choose g * L.choose t)`-division Vandermonde MDS-compressed MACC scheme over
`ZMod p` for any prime `p > 2 ^ Γ`. -/
noncomputable def tDesignMDSMACCScheme {X : Type*} [Fintype X] [DecidableEq X] {t Γ L N g p : ℕ}
    [Fact p.Prime] {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    (ht : 1 ≤ t) (htL : t ≤ L) (hg : 1 ≤ g) (hgL : g ≤ Γ - L) (hN : 0 < N) (hp : 2 ^ Γ < p) :
    MACCScheme L #B_set Γ N (Γ.choose g * L.choose t) (Subtype.val : B_set → Finset X) (ZMod p) :=
  have _ : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  let hα_ex := injective_into_zmod (I := TDesignValidMsg B_set t g) (card_validMsg_le_prime hB hp)
  maccSchemeOfCandidatePDAMDS (tDesignNodePlacement X g L t) (tDesignValidCandidatePDA hg hB)
    hB.card_ground (Fintype.card_coe B_set) (by rw [card_tDesignRow, hB.card_ground])
    (Finset.card_pos.mpr (hB.nonempty (htL.trans (by omega)))) hN
    (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos htL)) (fun B ↦ hB.card_block B.2)
    (Classical.choose hα_ex) (Classical.choose_spec hα_ex) (tDesign_hQstar hg hB)
    (tDesign_hC3 hg hB) (tDesignKnownSet B_set t g) (fun B ↦ (tDesign_knownSet_card hB B).ge)
    (tDesign_known_star hg hB)

/-- `tDesignMDSMACCScheme` realizes node memory `(g / Γ) * N` and load `tDesignLoad Γ L t #B_set g`.
-/
theorem tDesignMDSMACCScheme_realizes {X : Type*} [Fintype X] [DecidableEq X] {t Γ L N g p : ℕ}
    [Fact p.Prime] {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1)
    (ht : 1 ≤ t) (htL : t ≤ L) (hg : 1 ≤ g) (hgL : g ≤ Γ - L) (hN : 0 < N) (hp : 2 ^ Γ < p) :
    (tDesignMDSMACCScheme hB ht htL hg hgL hN hp).Realizes
      ((g : ℝ) / (Γ : ℝ) * (N : ℝ)) (tDesignLoad Γ L t #B_set g) := by
  have htΓ : t ≤ Γ := htL.trans (by omega)
  have hgΓ : g ≤ Γ := by omega
  have _ : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  let hα_ex := injective_into_zmod (I := TDesignValidMsg B_set t g) (card_validMsg_le_prime hB hp)
  have hreal := maccSchemeOfCandidatePDAMDS_realizes
    (Z_node := (Γ - 1).choose (g - 1) * L.choose t) (Fq := ZMod p)
    (s' := ∑ i ∈ Finset.Ico 1 g, L.choose (t + i) * (Γ - L).choose (g - i))
    (tDesignNodePlacement X g L t) (tDesignValidCandidatePDA hg hB)
    hB.card_ground (Fintype.card_coe B_set) (by rw [card_tDesignRow, hB.card_ground])
    (Finset.card_pos.mpr (hB.nonempty htΓ)) hN
    (Nat.mul_pos (Nat.choose_pos hgΓ) (Nat.choose_pos htL)) (fun B ↦ hB.card_block B.2)
    (fun x ↦ (tDesignNodePlacement_card_col hB.card_ground hg x).le)
    (Classical.choose hα_ex) (Classical.choose_spec hα_ex) (tDesign_hQstar hg hB)
    (tDesign_hC3 hg hB) (tDesignKnownSet B_set t g) (fun B ↦ (tDesign_knownSet_card hB B).ge)
    (tDesign_known_star hg hB)
  obtain ⟨hle_bad, hcard_I⟩ := card_tDesignValidMsg g hB
  let s' := ∑ i ∈ Finset.Ico 1 g, L.choose (t + i) * (Γ - L).choose (g - i)
  have hs'_le : s' ≤ Fintype.card (TDesignValidMsg B_set t g) := by
    obtain ⟨B₀, hB₀⟩ := hB.nonempty htΓ
    exact (tDesign_knownSet_card hB ⟨B₀, hB₀⟩).symm.trans_le (Finset.card_le_univ _)
  have hR : (((Fintype.card (TDesignValidMsg B_set t g) - s' : ℕ) : ℝ) /
      ((Γ.choose g * L.choose t : ℕ) : ℝ)) = tDesignLoad Γ L t #B_set g := by
    rw [Nat.cast_sub hs'_le, hcard_I, Nat.cast_sub hle_bad]
    simp only [s', tDesignLoad_def, Nat.cast_mul, Nat.cast_sum]
  exact hreal.mono (node_mem_ratio_eq (N := N) htL hg hgΓ).le hR.le

/-! ### 2. Zero-memory unachievability disproof and repaired lower-convex-envelope theorem -/

/-- The zero-memory, zero-load pair `(0, 0)` is unachievable in every multiaccess coded caching
system (since every `MACCScheme` has `0 < K` and `0 < N`). -/
theorem not_isMACCAchievable_zero_zero {L K Γ N : ℕ} {X usr : Type*} [Fintype X] [Fintype usr]
    (B : usr → Finset X) : ¬ IsMACCAchievable L K Γ N B 0 0 := by
  rw [isMACCAchievable_iff]; rintro ⟨_, hε⟩
  obtain ⟨F, A, hFinA, hNtA, S, hReal⟩ := (isExactMACCAchievable_iff _ _ _ _ _ _ _).mp
    (hε (1 / 2) (by norm_num))
  obtain ⟨_, hcache, hload⟩ := (MACCScheme.realizes_iff S 0 (0 + 1 / 2)).mp hReal
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp (S.card_users ▸ S.pos_K)
  obtain ⟨a₀⟩ := hNtA.to_nonempty
  have hcache_zero : ∀ x : X, S.nodeCacheSize x = 0 := fun x ↦ by
    have hx := hcache x; rw [zero_mul] at hx; exact Nat.eq_zero_of_le_zero (by exact_mod_cast hx)
  let d₀ : usr → Fin N := fun _ ↦ ⟨0, S.pos_N⟩
  have hlen_lt : S.broadcastLen d₀ < F := by
    have hF_pos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr S.pos_F
    have hdiv : (S.broadcastLen d₀ : ℝ) / (F : ℝ) ≤ 1 / 2 :=
      (S.broadcastLen_div_le_worstCaseLoad d₀).trans (by linarith)
    have hlt : (S.broadcastLen d₀ : ℝ) < (F : ℝ) := by rw [div_le_iff₀ hF_pos] at hdiv; linarith
    exact_mod_cast hlt
  let embed : (Fin F → A) → (Fin N → Fin F → A) := fun f n ↦ if n.1 = 0 then f else fun _ ↦ a₀
  have hinj : Function.Injective (fun f : Fin F → A ↦ S.deliver d₀ (embed f)) := fun f₁ f₂ heq ↦ by
    dsimp only at heq
    have hplace : (fun x : B u₀ ↦ S.placeNode x.1 (embed f₁)) =
        (fun x : B u₀ ↦ S.placeNode x.1 (embed f₂)) := by
      ext x i; exact Fin.elim0 (hcache_zero x.1 ▸ i)
    have h1 := S.decode_correct (embed f₁) d₀ u₀; have h2 := S.decode_correct (embed f₂) d₀ u₀
    have hd0 : ∀ f, embed f (d₀ u₀) = f := fun f ↦ by simp [embed, d₀]
    rw [hd0] at h1 h2; rw [← h1, hplace, heq, h2]
  have hcard_le := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin] at hcard_le
  exact absurd hcard_le (not_le_of_gt (Nat.pow_lt_pow_right Fintype.one_lt_card hlen_lt))

/-- For every `t-(Γ, L, 1)`-design, the convex hull of `((g / Γ) * N, tDesignLoad Γ L t #B_set g)`
across `g : Fin (Γ - L + 1)` contains `(0, 0)` at `g = 0` and fails to be MACC achievable. -/
theorem not_isMACCAchievable_unrepaired_tDesign_convexHull {X : Type*} [Fintype X] {t Γ L N : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) :
    ¬ ∀ M R : ℝ, (M, R) ∈ convexHull ℝ (Set.range fun g : Fin (Γ - L + 1) ↦
        ((g.1 : ℝ) / (Γ : ℝ) * (N : ℝ), tDesignLoad Γ L t #B_set g.1)) →
      IsMACCAchievable L #B_set Γ N (Subtype.val : B_set → Finset X) M R := fun hall ↦
  not_isMACCAchievable_zero_zero (Subtype.val : B_set → Finset X) (hall 0 0
    (subset_convexHull ℝ _ ⟨⟨0, Nat.succ_pos _⟩, by simp [tDesignLoad_zero_of_isTDesign hB]⟩))

/-- Complete `2-(4, 2, 1)` block design on `Fin 4`, consisting of all `6` two-element subsets. -/
def completeTwoFourBlocks : Finset (Finset (Fin 4)) :=
  (Finset.univ : Finset (Fin 4)).powersetCard 2

/-- `completeTwoFourBlocks` is a `2-(4, 2, 1)`-design on `Fin 4`. -/
theorem isTDesign_completeTwoFourBlocks : completeTwoFourBlocks.IsTDesign 2 4 2 1 := by
  simpa [completeTwoFourBlocks] using
    Finset.isTDesign_powersetCard_univ (V := Fin 4) (t := 2) (k := 2) le_rfl (by decide)

/-- Closed genuine-carrier counterexample showing that the un-repaired convex hull including the
`g = 0` evaluation of `tDesignLoad` fails on `completeTwoFourBlocks` (`t = 2, Γ = 4, L = 2,
K = 6, N = 6`). -/
theorem not_isMACCAchievable_unrepaired_completeTwoFour :
    ¬ ∀ M R : ℝ, (M, R) ∈ convexHull ℝ (Set.range fun g : Fin (4 - 2 + 1) ↦
        ((g.1 : ℝ) / (4 : ℝ) * (6 : ℝ), tDesignLoad 4 2 2 #completeTwoFourBlocks g.1)) →
      IsMACCAchievable 2 #completeTwoFourBlocks 4 6
        (Subtype.val : completeTwoFourBlocks → Finset (Fin 4)) M R :=
  not_isMACCAchievable_unrepaired_tDesign_convexHull isTDesign_completeTwoFourBlocks

/-- Repaired memory-load anchor sequence for a `t-(Γ, L, 1)`-design MACC system: `(0, min K N)` at
`g = 0` and `((g / Γ) * N, tDesignLoad Γ L t K g)` for `1 ≤ g ≤ Γ - L`. -/
noncomputable def tDesignMACCAnchor (Γ L t K N : ℕ) (g : Fin (Γ - L + 1)) : ℝ × ℝ :=
  if g.1 = 0 then (0, ((min K N : ℕ) : ℝ))
  else ((g.1 : ℝ) / (Γ : ℝ) * (N : ℝ), tDesignLoad Γ L t K g.1)

/-- Definitional unfolding of `tDesignMACCAnchor`. -/
theorem tDesignMACCAnchor_def (Γ L t K N : ℕ) (g : Fin (Γ - L + 1)) :
    tDesignMACCAnchor Γ L t K N g = if g.1 = 0 then (0, ((min K N : ℕ) : ℝ))
      else ((g.1 : ℝ) / (Γ : ℝ) * (N : ℝ), tDesignLoad Γ L t K g.1) := by rfl

@[simp] theorem tDesignMACCAnchor_zero (Γ L t K N : ℕ) :
    tDesignMACCAnchor Γ L t K N 0 = (0, ((min K N : ℕ) : ℝ)) := by rfl

/-- At nonzero node-replication index `g.1 ≠ 0`, `tDesignMACCAnchor` equals
`((g.1 / Γ) * N, tDesignLoad Γ L t K g.1)`. -/
theorem tDesignMACCAnchor_of_ne_zero {Γ L t K N : ℕ} {g : Fin (Γ - L + 1)} (hg : g.1 ≠ 0) :
    tDesignMACCAnchor Γ L t K N g = ((g.1 : ℝ) / (Γ : ℝ) * (N : ℝ), tDesignLoad Γ L t K g.1) := by
  simp [tDesignMACCAnchor_def, hg]

/-- Exact single-point MACC achievability for a `t-(Γ, L, 1)`-design: for `1 ≤ t ≤ L`,
`1 ≤ g ≤ Γ - L`, and `0 < N`, `((g / Γ) * N, tDesignLoad Γ L t #B_set g)` is achievable. -/
theorem theorem_tDesign_macc_point {X : Type*} [Fintype X] {t Γ L N g : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) (ht : 1 ≤ t) (htL : t ≤ L)
    (hg : 1 ≤ g) (hgL : g ≤ Γ - L) (hN : 0 < N) :
    IsExactMACCAchievable L #B_set Γ N (Subtype.val : B_set → Finset X)
      ((g : ℝ) / (Γ : ℝ) * (N : ℝ)) (tDesignLoad Γ L t #B_set g) := by
  classical
  obtain ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes (2 ^ Γ + 1)
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hp_lt : 2 ^ Γ < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 ^ Γ)) hp_le
  exact IsExactMACCAchievable.of_scheme (tDesignMDSMACCScheme hB ht htL hg hgL hN hp_lt)
    (tDesignMDSMACCScheme_realizes hB ht htL hg hgL hN hp_lt)

/-- Lower-convex-envelope MACC achievability for a `t-(Γ, L, 1)`-design: for `1 ≤ t ≤ Γ` and
`0 < N`, every `(M, R)` in the convex hull of `tDesignMACCAnchor Γ L t #B_set N` across
`g : Fin (Γ - L + 1)` is MACC achievable. -/
theorem theorem_tDesign_macc_convexHull {X : Type*} [Fintype X] {t Γ L N : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) (ht : 1 ≤ t) (htΓ : t ≤ Γ)
    (hN : 0 < N) {M R : ℝ}
    (hmem : (M, R) ∈ convexHull ℝ (Set.range (tDesignMACCAnchor Γ L t #B_set N))) :
    IsMACCAchievable L #B_set Γ N (Subtype.val : B_set → Finset X) M R := by
  classical
  obtain ⟨hB_ne, htL, _⟩ := hB.nonempty_and_le htΓ
  obtain ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes (2 ^ Γ + 1)
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hp_lt : 2 ^ Γ < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 ^ Γ)) hp_le
  refine isMACCAchievable_of_mem_convexHull (A := ZMod p) (Nat.succ_pos (Γ - L))
    (fun g ↦ (tDesignMACCAnchor Γ L t #B_set N g).1)
    (fun g ↦ (tDesignMACCAnchor Γ L t #B_set N g).2)
    (fun g ↦ ?_) ⟨⟨0, Nat.succ_pos _⟩, rfl⟩ hmem
  by_cases hg0 : g.1 = 0
  · have h0 := trivialZeroMemMACCScheme_realizes L #B_set Γ N (Subtype.val : B_set → Finset X)
      hB.card_ground (Fintype.card_coe B_set) (Finset.card_pos.mpr hB_ne) hN
      (fun B ↦ hB.card_block B.2) (ZMod p)
    exact ⟨1, _, by simpa [tDesignMACCAnchor_def, hg0] using h0⟩
  · have h1 := tDesignMDSMACCScheme_realizes hB ht htL (Nat.pos_of_ne_zero hg0)
      (Nat.le_of_lt_succ g.isLt) hN hp_lt
    exact ⟨Γ.choose g.1 * L.choose t, _, by simpa [tDesignMACCAnchor_of_ne_zero hg0] using h1⟩

/-! ### 3. Combinatorial access topology `L-(Γ, L, 1)` multiaccess specialization -/

/-- When `t = L` and `1 ≤ g`, `tDesignLoad Γ L L K g = Γ.choose (g + L) / Γ.choose g`. -/
theorem tDesignLoad_self_eq {Γ L K g : ℕ} (hg : 1 ≤ g) :
    tDesignLoad Γ L L K g = (Γ.choose (g + L) : ℝ) / (Γ.choose g : ℝ) := by
  have hsum : ∑ i ∈ Finset.Ico 1 g, (L.choose (L + i) : ℝ) * ((Γ - L).choose (g - i) : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi1 := (Finset.mem_Ico.mp hi).1
      rw [Nat.choose_eq_zero_of_lt (by omega : L < L + i), Nat.cast_zero, zero_mul]
  rw [tDesignLoad_def, Nat.choose_eq_zero_of_lt (by omega : L < L + g), Nat.cast_zero, mul_zero,
    sub_zero, hsum, sub_zero, Nat.choose_self, Nat.cast_one, mul_one, Nat.add_comm L g]

/-- Specialization to the complete `L-(Γ, L, 1)` combinatorial access topology
`(Finset.univ : Finset (Fin Γ)).powersetCard L`: for `1 ≤ L`, `1 ≤ g ≤ Γ - L`, and `0 < N`, the
memory-load pair `((g / Γ) * N, Γ.choose (g + L) / Γ.choose g)` is exactly MACC achievable for
`K = Γ.choose L` users. -/
theorem tDesign_macc_covers_combinatorial {Γ L g N : ℕ}
    (hL : 1 ≤ L) (hg : 1 ≤ g) (hgL : g ≤ Γ - L) (hN : 0 < N) :
    IsExactMACCAchievable L (Γ.choose L) Γ N
      (Subtype.val : ((Finset.univ : Finset (Fin Γ)).powersetCard L : Finset (Finset (Fin Γ))) →
        Finset (Fin Γ))
      ((g : ℝ) / (Γ : ℝ) * (N : ℝ)) ((Γ.choose (g + L) : ℝ) / (Γ.choose g : ℝ)) := by
  let B_set : Finset (Finset (Fin Γ)) := (Finset.univ : Finset (Fin Γ)).powersetCard L
  have hB : B_set.IsTDesign L Γ L 1 := by
    simpa [B_set] using Finset.isTDesign_powersetCard_univ (V := Fin Γ) (t := L) (k := L)
      le_rfl (by simpa using (show L ≤ Γ by omega))
  have hpt := theorem_tDesign_macc_point hB hL le_rfl hg hgL hN
  rwa [tDesignLoad_self_eq hg, show #B_set = Γ.choose L by simp [B_set]] at hpt

/-! ### 4. Shared-link PDA extension and specializations -/

/-- Every `t-(Γ, L, 1)`-design with `1 ≤ t ≤ L` and `1 ≤ g ≤ Γ - L` yields a `(K, F, Z, S)` PDA
with `K = Γ.choose t / L.choose t`, `F = Γ.choose g * L.choose t`,
`Z = (Γ.choose g - (Γ - L).choose g) * L.choose t`, and
`S ≤ Γ.choose (t + g) - K * L.choose (t + g)`. -/
theorem corollary_design_exists_isPDA {X : Type*} [Fintype X] {t Γ L g : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) (ht : 1 ≤ t) (htL : t ≤ L)
    (hg : 1 ≤ g) (hgL : g ≤ Γ - L) :
    ∃ (S : ℕ) (P : Matrix (Fin (Γ.choose g * L.choose t))
        (Fin (Γ.choose t / L.choose t)) (PDAEntry (Fin S))),
      0 < S ∧ S ≤ Γ.choose (t + g) - (Γ.choose t / L.choose t) * L.choose (t + g) ∧
      IsPDA (Γ.choose t / L.choose t) (Γ.choose g * L.choose t)
        ((Γ.choose g - (Γ - L).choose g) * L.choose t) S P := by
  classical
  have hK : #B_set = Γ.choose t / L.choose t := by simpa using hB.card_blocks_eq htL
  let P₀ := compressPDA (tDesignCandidatePDA g hB)
  have hPDA₀ := tDesign_isPDA_compressPDA hB ht htL hg hgL; rw [hK] at hPDA₀
  exact ⟨#(usedLabels (tDesignCandidatePDA g hB)),
    Matrix.reindex (Fintype.equivFinOfCardEq hPDA₀.card_row)
      (Fintype.equivFinOfCardEq hPDA₀.card_col) P₀,
    tDesign_pos_S hB ht htL hg hgL, hK ▸ card_usedLabels_tDesignCandidatePDA_le hg hB,
    hPDA₀.reindex _ _⟩

private lemma choose_add_mul_choose_eq (Γ t g : ℕ) :
    Γ.choose (t + g) * (t + g).choose t = Γ.choose g * (Γ - g).choose t := by
  have h := Nat.choose_mul (n := Γ) (k := t + g) (s := g) (Nat.le_add_left g t)
  rwa [Nat.add_sub_cancel_right t g, ← Nat.choose_symm_add (a := t) (b := g)] at h

private lemma corollary_design_ratios {X : Type*} [Fintype X] {t Γ L g N : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) (htL : t ≤ L) (hgL : g ≤ Γ - L) :
    (((Γ.choose g - (Γ - L).choose g) * L.choose t : ℕ) : ℝ) /
        ((Γ.choose g * L.choose t : ℕ) : ℝ) * (N : ℝ) =
      (N : ℝ) - ((Γ - L).choose g : ℝ) * (N : ℝ) / (Γ.choose g : ℝ) ∧
    ((Γ.choose (t + g) : ℝ) - ((#B_set : ℕ) : ℝ) * (L.choose (t + g) : ℝ)) /
        ((Γ.choose g * L.choose t : ℕ) : ℝ) =
      ((Γ - g).choose t : ℝ) / (((t + g).choose t : ℝ) * (L.choose t : ℝ)) -
        (Γ.choose t : ℝ) * (L.choose (t + g) : ℝ) /
          ((Γ.choose g : ℝ) * (L.choose t : ℝ) ^ 2) := by
  have hgΓ : g ≤ Γ := by omega
  have hLt_ne : (L.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htL).ne'
  have hΓg_ne : (Γ.choose g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hgΓ).ne'
  have htg_ne : ((t + g).choose t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right t g)).ne'
  have hM : (((Γ.choose g - (Γ - L).choose g) * L.choose t : ℕ) : ℝ) /
      ((Γ.choose g * L.choose t : ℕ) : ℝ) * (N : ℝ) =
      (N : ℝ) - ((Γ - L).choose g : ℝ) * (N : ℝ) / (Γ.choose g : ℝ) := by
    push_cast [Nat.cast_sub (Nat.choose_le_choose g (Nat.sub_le Γ L))]; field_simp
  have hK_mul : (#B_set : ℝ) * (L.choose t : ℝ) = (Γ.choose t : ℝ) := by
    exact_mod_cast (by simpa using hB.card_mul_choose_eq)
  have hcomb : (Γ.choose (t + g) : ℝ) * ((t + g).choose t : ℝ) =
      (Γ.choose g : ℝ) * ((Γ - g).choose t : ℝ) := by exact_mod_cast choose_add_mul_choose_eq Γ t g
  refine ⟨hM, ?_⟩
  rw [(eq_div_iff htg_ne).mpr hcomb, (eq_div_iff hLt_ne).mpr hK_mul]; push_cast; field_simp

/-- Given a `t-(Γ, L, 1)`-design with `1 ≤ t ≤ L`, `1 ≤ g ≤ Γ - L`, and `0 < N`, there exists an
explicit `(Γ.choose g * L.choose t)`-division shared-link scheme over `ZMod 2` realizing memory
`N - ((Γ - L).choose g) * N / Γ.choose g` and load
`(Γ - g).choose t / ((t + g).choose t * L.choose t) -
Γ.choose t * L.choose (t + g) / (Γ.choose g * (L.choose t) ^ 2)`. -/
theorem corollary_design_sharedLink_achievable {X : Type*} [Fintype X] {t Γ L g N : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign t Γ L 1) (ht : 1 ≤ t) (htL : t ≤ L)
    (hg : 1 ≤ g) (hgL : g ≤ Γ - L) (hN : 0 < N) :
    ∃ Sch : SharedLinkScheme (Γ.choose t / L.choose t) N (Γ.choose g * L.choose t)
        (Fin (Γ.choose t / L.choose t)) (ZMod 2),
      Sch.Realizes ((N : ℝ) - ((Γ - L).choose g : ℝ) * (N : ℝ) / (Γ.choose g : ℝ))
        (((Γ - g).choose t : ℝ) / (((t + g).choose t : ℝ) * (L.choose t : ℝ)) -
          (Γ.choose t : ℝ) * (L.choose (t + g) : ℝ) /
            ((Γ.choose g : ℝ) * (L.choose t : ℝ) ^ 2)) := by
  classical
  have hK : #B_set = Γ.choose t / L.choose t := by simpa using hB.card_blocks_eq htL
  have hPDA₀ := tDesign_isPDA_compressPDA hB ht htL hg hgL; rw [hK] at hPDA₀
  have hPDA := hPDA₀.reindex (Fintype.equivFinOfCardEq hPDA₀.card_row)
    (Fintype.equivFinOfCardEq hPDA₀.card_col)
  have hS_le' : (#(usedLabels (tDesignCandidatePDA g hB)) : ℝ) ≤
      (Γ.choose (t + g) : ℝ) - (#B_set : ℝ) * (L.choose (t + g) : ℝ) := by
    have h1 : (#(usedLabels (tDesignCandidatePDA g hB)) : ℝ) ≤
        ((Γ.choose (t + g) - #B_set * L.choose (t + g) : ℕ) : ℝ) := by
      exact_mod_cast card_usedLabels_tDesignCandidatePDA_le hg hB
    rwa [Nat.cast_sub (card_tDesignValidMsg g hB).1, Nat.cast_mul] at h1
  obtain ⟨hM, hR⟩ := corollary_design_ratios (N := N) hB htL hgL
  refine ⟨pdaSharedLinkScheme hPDA hN (A := ZMod 2),
    (pdaSharedLinkScheme_realizes hPDA hN (A := ZMod 2)).mono hM.le ?_⟩
  rw [← hR]; exact div_le_div_of_nonneg_right hS_le' (by positivity)

/-- Specializing `t = L` recovers a `(Γ.choose L, Γ.choose g, Γ.choose g - (Γ - L).choose g,
Γ.choose (g + L))` PDA. -/
theorem corollary_design_covers_combinatorial {Γ L g : ℕ}
    (hL : 1 ≤ L) (hg : 1 ≤ g) (hgL : g ≤ Γ - L) :
    ∃ P : Matrix (Fin (Γ.choose g)) (Fin (Γ.choose L)) (PDAEntry (Fin (Γ.choose (g + L)))),
      IsPDA (Γ.choose L) (Γ.choose g) (Γ.choose g - (Γ - L).choose g) (Γ.choose (g + L)) P := by
  classical
  have hLΓ : L ≤ Γ := by omega
  let B_set : Finset (Finset (Fin Γ)) := (Finset.univ : Finset (Fin Γ)).powersetCard L
  have hB : B_set.IsTDesign L Γ L 1 := by
    simpa [B_set] using Finset.isTDesign_powersetCard_univ (V := Fin Γ) (t := L) (k := L)
      le_rfl (by simpa using hLΓ)
  have hPDA₀ := tDesign_isPDA_compressPDA hB hL le_rfl hg hgL
  have hused : usedLabels (tDesignCandidatePDA g hB) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro S
    obtain ⟨B₀, hB₀_sub, hB₀_card⟩ :=
      Finset.exists_subset_card_eq (S.2.symm ▸ Nat.le_add_right L g)
    have hB₀_mem : B₀ ∈ B_set := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB₀_card⟩
    let b : B_set := ⟨B₀, hB₀_mem⟩
    let D : Finset (Fin Γ) := S.1 \ B₀
    have hD_card : #D = g := by
      rw [Finset.card_sdiff_of_subset hB₀_sub, S.2, hB₀_card]; omega
    let T : {T : Finset (Fin L) // #T = L} := ⟨Finset.univ, Finset.card_fin L⟩
    have hblock : blockSubset hB b T = B₀ := Finset.eq_of_subset_of_card_le
      (blockSubset_subset hB b T) (by rw [card_blockSubset, hB₀_card])
    have hdisj : Disjoint D b.1 := Finset.sdiff_disjoint
    refine mem_usedLabels.mpr ⟨(⟨D, hD_card⟩, T), b, ?_⟩
    rw [tDesignCandidatePDA_def]; simp only [hdisj, ↓reduceDIte]
    congr 1; apply Subtype.ext
    change D ∪ blockSubset hB b T = S.1
    rw [hblock]
    exact Finset.sdiff_union_of_subset hB₀_sub
  have hS : #(usedLabels (tDesignCandidatePDA g hB)) = Γ.choose (g + L) := by
    rw [hused, Finset.card_univ, card_subtype_finset_card, Fintype.card_fin, Nat.add_comm]
  have hcol : #B_set = Γ.choose L := by simp [B_set]
  have hrow : Γ.choose g * L.choose L = Γ.choose g := by simp
  let eRow : TDesignRow (Fin Γ) g L L ≃ Fin (Γ.choose g) :=
    Fintype.equivFinOfCardEq (by rw [card_tDesignRow, Fintype.card_fin, hrow])
  let eCol : B_set ≃ Fin (Γ.choose L) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcol])
  have hPDA₁ := hPDA₀.reindex eRow eCol
  let P₁ := Matrix.reindex eRow eCol (compressPDA (tDesignCandidatePDA g hB))
  have hcast : ∀ {S' : ℕ} (hS' : S' = Γ.choose (g + L)) {P : Matrix (Fin (Γ.choose g))
      (Fin (Γ.choose L)) (PDAEntry (Fin S'))},
      IsPDA #B_set (Γ.choose g * L.choose L) ((Γ.choose g - (Γ - L).choose g) * L.choose L) S' P →
      ∃ P' : Matrix (Fin (Γ.choose g)) (Fin (Γ.choose L)) (PDAEntry (Fin (Γ.choose (g + L)))),
        IsPDA (Γ.choose L) (Γ.choose g) (Γ.choose g - (Γ - L).choose g) (Γ.choose (g + L)) P' := by
    rintro S' rfl P hP
    exact ⟨P, by simpa only [hcol, hrow, Nat.choose_self, Nat.mul_one] using hP⟩
  exact hcast hS hPDA₁

/-- Specializing `t = 1, L = 1` recovers a
`(Γ, Γ.choose g, (Γ - 1).choose (g - 1), Γ.choose (g + 1))` MN PDA. -/
theorem corollary_design_covers_MN {Γ g : ℕ} (hg : 1 ≤ g) (hgΓ : g ≤ Γ - 1) :
    ∃ P : Matrix (Fin (Γ.choose g)) (Fin Γ) (PDAEntry (Fin (Γ.choose (g + 1)))),
      IsPDA Γ (Γ.choose g) ((Γ - 1).choose (g - 1)) (Γ.choose (g + 1)) P := by
  have h1Γ : 1 ≤ Γ := by omega
  obtain ⟨P, hPDA⟩ := corollary_design_covers_combinatorial (Γ := Γ) (L := 1) (g := g)
    le_rfl hg hgΓ
  have hid : Γ.choose g - (Γ - 1).choose g = (Γ - 1).choose (g - 1) := by
    have h := Nat.choose_succ_succ (Γ - 1) (g - 1)
    simp only [Nat.succ_eq_add_one] at h; rw [Nat.sub_add_cancel h1Γ, Nat.sub_add_cancel hg] at h
    omega
  have hcol : Γ.choose 1 = Γ := Nat.choose_one_right Γ
  refine ⟨Matrix.reindex (Equiv.refl _) (finCongr hcol) P, ?_⟩
  simpa only [hcol, hid] using hPDA.reindex (Equiv.refl _) (finCongr hcol)

private def castSharedLinkParams {K K' N F F' : ℕ} {usr : Type*} [Fintype usr] {A : Type*}
    (hK : K = K') (hF : F = F') (S : SharedLinkScheme K N F usr A) :
    SharedLinkScheme K' N F' usr A := hK ▸ hF ▸ S

private lemma castSharedLinkParams_realizes {K K' N F F' : ℕ} {usr : Type*} [Fintype usr]
    {A : Type*} (hK : K = K') (hF : F = F') {S : SharedLinkScheme K N F usr A} {M R : ℝ}
    (h : S.Realizes M R) : (castSharedLinkParams hK hF S).Realizes M R := by
  subst hK; subst hF; exact h

private lemma cast_mul_pred_choose {n g : ℕ} (hgn : g < n) :
    (n : ℝ) * ((n - 1).choose g : ℝ) = (n.choose g : ℝ) * ((n : ℝ) - (g : ℝ)) := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (n - g - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ n - g),
    Nat.sub_right_comm n g 1, Nat.choose_symm (by omega : g ≤ n - 1),
    Nat.choose_symm (by omega : g ≤ n)] at h
  have hR : ((n : ℝ) * ((n - 1).choose g : ℝ)) = (n.choose g : ℝ) * ((n - g : ℕ) : ℝ) := by
    exact_mod_cast h
  rwa [Nat.cast_sub hgn.le] at hR

private lemma sts_choose_two_div_three (Γ : ℕ) :
    Γ.choose 2 / Nat.choose 3 2 = Γ * (Γ - 1) / 6 := by
  rw [Nat.choose_two_right, show Nat.choose 3 2 = 3 by decide, Nat.div_div_eq_div_mul]

/-- Steiner triple system (`2-(Γ, 3, 1)`-design) PDA specialization: for `1 ≤ g ≤ Γ - 3`, yields a
`(Γ * (Γ - 1) / 6, 3 * Γ.choose g, 3 * (Γ.choose g - (Γ - 3).choose g), S)` PDA with
`S ≤ Γ.choose (2 + g) - (Γ * (Γ - 1) / 6) * Nat.choose 3 (2 + g)`. -/
theorem corollary_design_sts_exists_isPDA {X : Type*} [Fintype X] {Γ g : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign 2 Γ 3 1) (hg : 1 ≤ g) (hgL : g ≤ Γ - 3) :
    ∃ (S : ℕ) (P : Matrix (Fin (3 * Γ.choose g))
        (Fin (Γ * (Γ - 1) / 6)) (PDAEntry (Fin S))),
      0 < S ∧ S ≤ Γ.choose (2 + g) - (Γ * (Γ - 1) / 6) * Nat.choose 3 (2 + g) ∧
      IsPDA (Γ * (Γ - 1) / 6) (3 * Γ.choose g) (3 * (Γ.choose g - (Γ - 3).choose g)) S P := by
  obtain ⟨S, P, hS_pos, hS_le, hPDA⟩ :=
    corollary_design_exists_isPDA hB (by decide) (by decide) hg hgL
  have hcol : Γ.choose 2 / Nat.choose 3 2 = Γ * (Γ - 1) / 6 := sts_choose_two_div_three Γ
  have hrow : Γ.choose g * Nat.choose 3 2 = 3 * Γ.choose g := by
    rw [show Nat.choose 3 2 = 3 by decide, mul_comm]
  have hZ : (Γ.choose g - (Γ - 3).choose g) * Nat.choose 3 2 =
      3 * (Γ.choose g - (Γ - 3).choose g) := by
    rw [show Nat.choose 3 2 = 3 by decide, mul_comm]
  refine ⟨S, Matrix.reindex (finCongr hrow) (finCongr hcol) P, hS_pos, hcol ▸ hS_le, ?_⟩
  simpa only [hcol, hrow, hZ] using hPDA.reindex (finCongr hrow) (finCongr hcol)

private lemma choose_two_mul_two {m : ℕ} (hm : 1 ≤ m) :
    (m.choose 2 : ℝ) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
  have h := Nat.add_one_mul_choose_eq (m - 1) 1
  rw [Nat.sub_add_cancel hm, Nat.choose_one_right] at h
  have h' : ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) = (m.choose 2 : ℝ) * 2 := by exact_mod_cast h
  rw [Nat.cast_sub hm, Nat.cast_one] at h'; exact h'.symm

private lemma sts_sharedLink_ratios {X : Type*} [Fintype X] {Γ g N : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign 2 Γ 3 1) (hg : 1 ≤ g) (hgL : g ≤ Γ - 3) :
    (N : ℝ) - ((Γ - 3).choose g : ℝ) * (N : ℝ) / (Γ.choose g : ℝ) =
      (1 - (1 - (g : ℝ) / (Γ : ℝ)) * (1 - (g : ℝ) / ((Γ : ℝ) - 1)) *
        (1 - (g : ℝ) / ((Γ : ℝ) - 2))) * (N : ℝ) ∧
    (((Γ - g).choose 2 : ℝ) / (((2 + g).choose 2 : ℝ) * (Nat.choose 3 2 : ℝ)) -
        (Γ.choose 2 : ℝ) * (Nat.choose 3 (2 + g) : ℝ) /
          ((Γ.choose g : ℝ) * (Nat.choose 3 2 : ℝ) ^ 2)) =
      ((Γ : ℝ) - (g : ℝ)) * ((Γ : ℝ) - (g : ℝ) - 1) /
          (3 * (2 + (g : ℝ)) * (1 + (g : ℝ))) -
        ((Γ * (Γ - 1) / 6 : ℕ) : ℝ) * (Nat.choose 3 (2 + g) : ℝ) / (3 * (Γ.choose g : ℝ)) := by
  have hΓ4 : (4 : ℝ) ≤ (Γ : ℝ) := by exact_mod_cast (show 4 ≤ Γ by omega)
  have hgΓ : g ≤ Γ := by omega
  have hΓ_ne : (Γ : ℝ) ≠ 0 := by linarith
  have hΓ1_ne : (Γ : ℝ) - 1 ≠ 0 := by linarith
  have hΓ2_ne : (Γ : ℝ) - 2 ≠ 0 := by linarith
  have hΓg_ne : (Γ.choose g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hgΓ).ne'
  have hm1 := cast_mul_pred_choose (n := Γ) (g := g) (by omega)
  have hm2 := cast_mul_pred_choose (n := Γ - 1) (g := g) (by omega)
  have hm3 := cast_mul_pred_choose (n := Γ - 2) (g := g) (by omega)
  rw [Nat.sub_sub, show 1 + 1 = 2 from rfl, Nat.cast_sub (by omega : 1 ≤ Γ), Nat.cast_one] at hm2
  rw [Nat.sub_sub, show 2 + 1 = 3 from rfl, Nat.cast_sub (by omega : 2 ≤ Γ), Nat.cast_ofNat] at hm3
  have hprod : (Γ : ℝ) * ((Γ : ℝ) - 1) * ((Γ : ℝ) - 2) * ((Γ - 3).choose g : ℝ) =
      (Γ.choose g : ℝ) * ((Γ : ℝ) - (g : ℝ)) * ((Γ : ℝ) - 1 - (g : ℝ)) *
        ((Γ : ℝ) - 2 - (g : ℝ)) := by
    calc (Γ : ℝ) * ((Γ : ℝ) - 1) * ((Γ : ℝ) - 2) * ((Γ - 3).choose g : ℝ)
        = (Γ : ℝ) * ((Γ : ℝ) - 1) * (((Γ : ℝ) - 2) * ((Γ - 3).choose g : ℝ)) := by ring
      _ = (Γ : ℝ) * (((Γ : ℝ) - 1) * ((Γ - 2).choose g : ℝ)) *
            ((Γ : ℝ) - 2 - (g : ℝ)) := by rw [hm3]; ring
      _ = ((Γ : ℝ) * ((Γ - 1).choose g : ℝ)) * ((Γ : ℝ) - 1 - (g : ℝ)) *
            ((Γ : ℝ) - 2 - (g : ℝ)) := by rw [hm2]; ring
      _ = (Γ.choose g : ℝ) * ((Γ : ℝ) - (g : ℝ)) * ((Γ : ℝ) - 1 - (g : ℝ)) *
            ((Γ : ℝ) - 2 - (g : ℝ)) := by rw [hm1]
  have hM : (N : ℝ) - ((Γ - 3).choose g : ℝ) * (N : ℝ) / (Γ.choose g : ℝ) =
      (1 - (1 - (g : ℝ) / (Γ : ℝ)) * (1 - (g : ℝ) / ((Γ : ℝ) - 1)) *
        (1 - (g : ℝ) / ((Γ : ℝ) - 2))) * (N : ℝ) := by
    rw [sub_eq_iff_eq_add]; field_simp; linear_combination -(N : ℝ) * hprod
  have h2g_ne : ((2 + g).choose 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right 2 g)).ne'
  have hc_num : (((Γ - g).choose 2 : ℝ) * 2) =
      ((Γ : ℝ) - (g : ℝ)) * ((Γ : ℝ) - (g : ℝ) - 1) := by
    simpa [Nat.cast_sub hgΓ] using choose_two_mul_two (m := Γ - g) (by omega)
  have hc_den : (((2 + g).choose 2 : ℝ) * 2) = (2 + (g : ℝ)) * (1 + (g : ℝ)) := by
    have h := choose_two_mul_two (m := 2 + g) (by omega)
    push_cast at h; linear_combination h
  have hΓ2_eq : (Γ.choose 2 : ℝ) = ((Γ * (Γ - 1) / 6 : ℕ) : ℝ) * 3 := by
    have hmul := hB.card_mul_choose_eq
    rw [hB.card_blocks_eq (by decide), one_mul, sts_choose_two_div_three,
      show Nat.choose 3 2 = 3 by decide] at hmul
    exact_mod_cast hmul.symm
  refine ⟨hM, ?_⟩
  rw [show (Nat.choose 3 2 : ℝ) = 3 by norm_num, hΓ2_eq, ← hc_num]
  have h1g_ne : (1 + (g : ℝ)) ≠ 0 := by positivity
  have h2g_ne' : (2 + (g : ℝ)) ≠ 0 := by positivity
  field_simp; linear_combination -((Γ - g).choose 2 : ℝ) * (Γ.choose g : ℝ) * hc_den

/-- Steiner triple system (`2-(Γ, 3, 1)`-design) shared-link scheme specialization: for
`1 ≤ g ≤ Γ - 3` and `0 < N`, there exists an explicit `(3 * Γ.choose g)`-division shared-link
scheme for `K = Γ * (Γ - 1) / 6` users over `ZMod 2` realizing memory
`(1 - (1 - g / Γ) * (1 - g / (Γ - 1)) * (1 - g / (Γ - 2))) * N` and load
`(Γ - g) * (Γ - g - 1) / (3 * (2 + g) * (1 + g)) -
(Γ * (Γ - 1) / 6) * Nat.choose 3 (2 + g) / (3 * Γ.choose g)`. -/
theorem corollary_design_sts_sharedLink {X : Type*} [Fintype X] {Γ g N : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign 2 Γ 3 1) (hg : 1 ≤ g) (hgL : g ≤ Γ - 3)
    (hN : 0 < N) :
    ∃ Sch : SharedLinkScheme (Γ * (Γ - 1) / 6) N (3 * Γ.choose g)
        (Fin (Γ * (Γ - 1) / 6)) (ZMod 2),
      Sch.Realizes ((1 - (1 - (g : ℝ) / (Γ : ℝ)) * (1 - (g : ℝ) / ((Γ : ℝ) - 1)) *
          (1 - (g : ℝ) / ((Γ : ℝ) - 2))) * (N : ℝ))
        (((Γ : ℝ) - (g : ℝ)) * ((Γ : ℝ) - (g : ℝ) - 1) /
            (3 * (2 + (g : ℝ)) * (1 + (g : ℝ))) -
          ((Γ * (Γ - 1) / 6 : ℕ) : ℝ) * (Nat.choose 3 (2 + g) : ℝ) / (3 * (Γ.choose g : ℝ))) := by
  obtain ⟨Sch₀, hReal₀⟩ :=
    corollary_design_sharedLink_achievable hB (by decide) (by decide) hg hgL hN
  have hcol : Γ.choose 2 / Nat.choose 3 2 = Γ * (Γ - 1) / 6 := sts_choose_two_div_three Γ
  have hrow : Γ.choose g * Nat.choose 3 2 = 3 * Γ.choose g := by
    rw [show Nat.choose 3 2 = 3 by decide, mul_comm]
  obtain ⟨hM, hR⟩ := sts_sharedLink_ratios (N := N) hB hg hgL
  exact ⟨castSharedLinkParams hcol hrow (Sch₀.reindex (finCongr hcol)),
    castSharedLinkParams_realizes hcol hrow ((hReal₀.mono hM.le hR.le).reindex (finCongr hcol))⟩

/-- For all `1 ≤ g ≤ Γ - 3`, the `2-(Γ, 3, 1)` shared-link scheme realizes the displayed load
`(Γ - g) * (Γ - g - 1) / (3 * (2 + g) * (1 + g))` (by dropping the subtracted nonnegative term
`((Γ * (Γ - 1) / 6 : ℕ) : ℝ) * Nat.choose 3 (2 + g) / (3 * Γ.choose g)`). -/
theorem corollary_design_sts_sharedLink_displayed {X : Type*} [Fintype X] {Γ g N : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign 2 Γ 3 1) (hg : 1 ≤ g) (hgL : g ≤ Γ - 3)
    (hN : 0 < N) :
    ∃ Sch : SharedLinkScheme (Γ * (Γ - 1) / 6) N (3 * Γ.choose g)
        (Fin (Γ * (Γ - 1) / 6)) (ZMod 2),
      Sch.Realizes ((1 - (1 - (g : ℝ) / (Γ : ℝ)) * (1 - (g : ℝ) / ((Γ : ℝ) - 1)) *
          (1 - (g : ℝ) / ((Γ : ℝ) - 2))) * (N : ℝ))
        (((Γ : ℝ) - (g : ℝ)) * ((Γ : ℝ) - (g : ℝ) - 1) /
          (3 * (2 + (g : ℝ)) * (1 + (g : ℝ)))) := by
  obtain ⟨Sch, hReal⟩ := corollary_design_sts_sharedLink hB hg hgL hN
  have hnonneg : 0 ≤ ((Γ * (Γ - 1) / 6 : ℕ) : ℝ) * (Nat.choose 3 (2 + g) : ℝ) /
      (3 * (Γ.choose g : ℝ)) := by positivity
  exact ⟨Sch, hReal.mono le_rfl (sub_le_self _ hnonneg)⟩

/-- At `g = 1` with `4 ≤ Γ`, `Nat.choose 3 3 = 1` and `Γ.choose 1 = Γ`, giving the exact
`2-(Γ, 3, 1)` shared-link load `((Γ - 1) * (Γ - 2)) / 18 - (Γ * (Γ - 1) / 6) / (3 * Γ)`. -/
theorem corollary_design_sts_sharedLink_at_one {X : Type*} [Fintype X] {Γ N : ℕ}
    {B_set : Finset (Finset X)} (hB : B_set.IsTDesign 2 Γ 3 1) (hΓ : 4 ≤ Γ) (hN : 0 < N) :
    ∃ Sch : SharedLinkScheme (Γ * (Γ - 1) / 6) N (3 * Γ)
        (Fin (Γ * (Γ - 1) / 6)) (ZMod 2),
      Sch.Realizes ((1 - (1 - (1 : ℝ) / (Γ : ℝ)) * (1 - (1 : ℝ) / ((Γ : ℝ) - 1)) *
          (1 - (1 : ℝ) / ((Γ : ℝ) - 2))) * (N : ℝ))
        (((Γ : ℝ) - 1) * ((Γ : ℝ) - 2) / 18 - ((Γ * (Γ - 1) / 6 : ℕ) : ℝ) / (3 * (Γ : ℝ))) := by
  obtain ⟨Sch, hReal⟩ := corollary_design_sts_sharedLink hB (g := 1) le_rfl (by omega) hN
  have hF : 3 * Γ.choose 1 = 3 * Γ := by simp
  have hR : (((Γ : ℝ) - ((1 : ℕ) : ℝ)) * ((Γ : ℝ) - ((1 : ℕ) : ℝ) - 1) /
      (3 * (2 + ((1 : ℕ) : ℝ)) * (1 + ((1 : ℕ) : ℝ))) -
      ((Γ * (Γ - 1) / 6 : ℕ) : ℝ) * (Nat.choose 3 (2 + 1) : ℝ) / (3 * (Γ.choose 1 : ℝ))) =
      (((Γ : ℝ) - 1) * ((Γ : ℝ) - 2) / 18 - ((Γ * (Γ - 1) / 6 : ℕ) : ℝ) / (3 * (Γ : ℝ))) := by
    rw [Nat.choose_self, Nat.choose_one_right]; push_cast; ring
  have hReal' := hReal.mono le_rfl hR.le; rw [Nat.cast_one] at hReal'
  exact ⟨castSharedLinkParams rfl hF Sch, castSharedLinkParams_realizes rfl hF hReal'⟩

end Papers.arxiv_2310_20239
