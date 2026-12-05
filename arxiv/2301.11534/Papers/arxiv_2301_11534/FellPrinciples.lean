module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Casas-de la Rosa, "Variations of star selection principles on Hyperspaces",
arXiv:2301.11534 (v1), https://arxiv.org/abs/2301.11534v1. Original paper copyright (c) 2023
Javier Casas-de la Rosa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_11534.FellBridges
public import Papers.arxiv_2301_11534.VietorisBridges

/-!
# Fell Star Selection Characterization Theorems and Corollaries

Section 3 characterization theorems (`isSelStronglyStarMenger_fell_iff`,
`isSelStronglyStarRothberger_fell_iff`, `isAbsStronglyStarMenger_fell_iff`, and
`isAbsStronglyStarRothberger_fell_iff`) and all sixteen corollaries for $\mathrm{CL}(X)$,
$\mathbb{K}(X)$, $\mathbb{CS}(X)$, and $\mathbb{F}(X)$ from Javier Casas-de la Rosa,
"Variations of star selection principles on Hyperspaces" (`arXiv:2301.11534v1`), proved under
standard Lean axioms in `namespace Papers.arxiv_2301_11534`.

## Main declarations

- `Papers.arxiv_2301_11534.isSelStronglyStarMenger_fell_iff`
- `Papers.arxiv_2301_11534.isSelStronglyStarRothberger_fell_iff`
- `Papers.arxiv_2301_11534.isAbsStronglyStarMenger_fell_iff`
- `Papers.arxiv_2301_11534.isAbsStronglyStarRothberger_fell_iff`
- `Papers.arxiv_2301_11534.isSelStronglyStarMenger_fell_all_iff`
- `Papers.arxiv_2301_11534.isSelStronglyStarMenger_fell_compacts_iff`
- `Papers.arxiv_2301_11534.isSelStronglyStarMenger_fell_convSeqs_iff`
- `Papers.arxiv_2301_11534.isSelStronglyStarMenger_fell_finites_iff`
- `Papers.arxiv_2301_11534.isSelStronglyStarRothberger_fell_all_iff`
- `Papers.arxiv_2301_11534.isSelStronglyStarRothberger_fell_compacts_iff`
- `Papers.arxiv_2301_11534.isSelStronglyStarRothberger_fell_convSeqs_iff`
- `Papers.arxiv_2301_11534.isSelStronglyStarRothberger_fell_finites_iff`
- `Papers.arxiv_2301_11534.isAbsStronglyStarMenger_fell_all_iff`
- `Papers.arxiv_2301_11534.isAbsStronglyStarMenger_fell_compacts_iff`
- `Papers.arxiv_2301_11534.isAbsStronglyStarMenger_fell_convSeqs_iff`
- `Papers.arxiv_2301_11534.isAbsStronglyStarMenger_fell_finites_iff`
- `Papers.arxiv_2301_11534.isAbsStronglyStarRothberger_fell_all_iff`
- `Papers.arxiv_2301_11534.isAbsStronglyStarRothberger_fell_compacts_iff`
- `Papers.arxiv_2301_11534.isAbsStronglyStarRothberger_fell_convSeqs_iff`
- `Papers.arxiv_2301_11534.isAbsStronglyStarRothberger_fell_finites_iff`
-/

public section

namespace Papers.arxiv_2301_11534

open Function Set Topology TopologicalSpace TopologicalSpace.NonemptyCloseds

/-! ### Main Fell star selection characterization theorems -/

section FellPrinciples

variable {X : Type*} [TopologicalSpace X]

private lemma fell_menger_selected_iff_star {Δ : Set (NonemptyCloseds X)}
    (J : ℕ → Set (FellTuple X)) (ℱ : ℕ → Set (FellSubspace Δ)) :
    IsPiFNetwork Δ (fellMengerSelected J (fun n ↦ fellSubToCompl (ℱ n))) ↔
      (⋃ n, starOf (ℱ n)
        ((fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) '' J n)) =
          Set.univ := by
  rw [isPiFNetwork_iff_isOpenCover, isOpenCover_iff]
  have hopen : ∀ W ∈ (fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) ''
      fellMengerSelected J (fun n ↦ fellSubToCompl (ℱ n)), IsOpen W := by
    rintro _ ⟨t, -, rfl⟩
    exact FellSubspace.isOpen_basicOpen t.isCompact t.isOpen
  have heq : ⋃₀ ((fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) ''
      fellMengerSelected J (fun n ↦ fellSubToCompl (ℱ n))) =
      ⋃ n, starOf (ℱ n)
        ((fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) '' J n) := by
    ext B
    simp only [mem_sUnion, mem_image, mem_fellMengerSelected_iff, mem_fellSubToCompl_iff,
      mem_iUnion, mem_starOf]
    constructor
    · rintro ⟨_, ⟨t, ⟨n, htJ, W, ⟨A, hAℱ, rfl⟩, hsub, hnot⟩, rfl⟩, hBt⟩
      refine ⟨n, FellSubspace.basicOpen t.compact t.sets, ⟨t, htJ, rfl⟩, ⟨A, ?_, hAℱ⟩, hBt⟩
      exact FellSubspace.mem_basicOpen_iff_compl.mpr ⟨hsub, hnot⟩
    · rintro ⟨n, _, ⟨t, htJ, rfl⟩, ⟨A, hAt, hAℱ⟩, hBt⟩
      obtain ⟨hsub, hnot⟩ := FellSubspace.mem_basicOpen_iff_compl.mp hAt
      exact ⟨FellSubspace.basicOpen t.compact t.sets,
        ⟨t, ⟨n, htJ, (A : Set X)ᶜ, ⟨A, hAℱ, rfl⟩, hsub, hnot⟩, rfl⟩, hBt⟩
  rw [heq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hopen, h⟩⟩

private lemma fell_rothberger_selected_iff_star {Δ : Set (NonemptyCloseds X)}
    (J : ℕ → Set (FellTuple X)) (D : ℕ → FellSubspace Δ) :
    IsPiFNetwork Δ (fellRothbergerSelected J (fun n ↦ (D n : Set X)ᶜ)) ↔
      (⋃ n, starOfPoint (D n)
        ((fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) '' J n)) =
          Set.univ := by
  rw [isPiFNetwork_iff_isOpenCover, isOpenCover_iff]
  have hopen : ∀ W ∈ (fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) ''
      fellRothbergerSelected J (fun n ↦ (D n : Set X)ᶜ), IsOpen W := by
    rintro _ ⟨t, -, rfl⟩
    exact FellSubspace.isOpen_basicOpen t.isCompact t.isOpen
  have heq : ⋃₀ ((fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) ''
      fellRothbergerSelected J (fun n ↦ (D n : Set X)ᶜ)) =
      ⋃ n, starOfPoint (D n)
        ((fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) '' J n) := by
    ext B
    simp only [mem_sUnion, mem_image, mem_fellRothbergerSelected_iff, mem_iUnion,
      mem_starOfPoint]
    constructor
    · rintro ⟨_, ⟨t, ⟨n, htJ, hsub, hnot⟩, rfl⟩, hBt⟩
      exact ⟨n, FellSubspace.basicOpen t.compact t.sets, ⟨t, htJ, rfl⟩,
        FellSubspace.mem_basicOpen_iff_compl.mpr ⟨hsub, hnot⟩, hBt⟩
    · rintro ⟨n, _, ⟨t, htJ, rfl⟩, hDt, hBt⟩
      obtain ⟨hsub, hnot⟩ := FellSubspace.mem_basicOpen_iff_compl.mp hDt
      exact ⟨FellSubspace.basicOpen t.compact t.sets, ⟨t, ⟨n, htJ, hsub, hnot⟩, rfl⟩, hBt⟩
  rw [heq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hopen, h⟩⟩

private lemma basic_cover_eq_image_fellTuple {Δ : Set (NonemptyCloseds X)}
    {𝒱 : Set (Set (FellSubspace Δ))}
    (h𝒱sub : 𝒱 ⊆ FellSubspace.basicOpenBasis Δ) :
    ∃ J : Set (FellTuple X),
      (fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) '' J = 𝒱 := by
  refine ⟨{t : FellTuple X | FellSubspace.basicOpen (Δ := Δ) t.compact t.sets ∈ 𝒱}, ?_⟩
  ext B
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hB
    obtain ⟨K, n, V, hK, hVo, hVK, rfl⟩ := FellSubspace.mem_basicOpenBasis_iff.mp (h𝒱sub hB)
    exact ⟨⟨K, hK, n, V, hVo, hVK⟩, hB, rfl⟩

private lemma fell_piFNetwork_basicCover {Δ : Set (NonemptyCloseds X)}
    {J : Set (FellTuple X)} (hJ : IsPiFNetwork Δ J) :
    ((fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) '' J) ⊆
      FellSubspace.basicOpenBasis Δ ∧
      ⋃₀ ((fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) '' J) =
        Set.univ :=
  ⟨by rintro _ ⟨t, -, rfl⟩
      exact ⟨t.compact, t.len, t.sets, t.isCompact, t.isOpen, t.hit_compl_nonempty, rfl⟩,
    (isPiFNetwork_iff_isOpenCover.mp hJ).sUnion_eq_univ⟩

private lemma fell_basicCover_isPiFNetwork {Δ : Set (NonemptyCloseds X)}
    {𝒱 : Set (Set (FellSubspace Δ))} {J : Set (FellTuple X)}
    (h𝒱 : 𝒱 ⊆ FellSubspace.basicOpenBasis Δ ∧ ⋃₀ 𝒱 = Set.univ)
    (hJeq : (fun t : FellTuple X ↦ FellSubspace.basicOpen (Δ := Δ) t.compact t.sets) '' J = 𝒱) :
    IsPiFNetwork Δ J :=
  isPiFNetwork_iff_isOpenCover.mpr (by
    rw [hJeq, isOpenCover_iff]
    exact ⟨fun _ hB ↦ FellSubspace.isTopologicalBasis_basicOpen.isOpen (h𝒱.1 hB), h𝒱.2⟩)

/-- For any $T_1$ space $X$ and subfamily $\Delta \subseteq \mathrm{CL}(X)$ containing
$\mathbb{F}(X)$, $(\Delta, \mathbf{F})$ is selectively strongly star-Menger (`selSSM`) if and
only if $X$ satisfies $\mathbf{SF}_M(\Pi_F(\Delta), \Pi_F(\Delta))$. -/
theorem isSelStronglyStarMenger_fell_iff [T1Space X] {Δ : Set (NonemptyCloseds X)}
    (hfin : finites X ⊆ Δ) :
    IsSelStronglyStarMenger (FellSubspace Δ) ↔ SatisfiesSFM Δ := by
  rw [isSelStronglyStarMenger_iff_basis FellSubspace.isTopologicalBasis_basicOpen, satisfiesSFM_def]
  constructor
  · intro hsel J hJ 𝒦 h𝒦
    have hD : ∀ n, Dense (fellComplSub Δ (𝒦 n)) := fun n ↦
      (isKFDeltaCover_iff_dense hfin (isKFDeltaCover_iff.mp (h𝒦 n)).1).mp (h𝒦 n)
    obtain ⟨ℱ, hℱ, hcov⟩ := hsel _ (fun n ↦ fell_piFNetwork_basicCover (hJ n)) _ hD
    refine ⟨fun n ↦ fellSubToCompl (ℱ n), fun n ↦ ⟨?_, ?_⟩,
      (fell_menger_selected_iff_star J ℱ).mpr hcov⟩
    · intro U hU
      obtain ⟨A, hAℱ, rfl⟩ := mem_fellSubToCompl_iff.mp hU
      exact mem_fellComplSub_iff.mp ((hℱ n).1 hAℱ)
    · dsimp only
      rw [fellSubToCompl_def]
      exact (hℱ n).2.image _
  · intro hsfm 𝒱 h𝒱 𝒟 h𝒟
    choose J hJeq using fun n ↦ basic_cover_eq_image_fellTuple (h𝒱 n).1
    have hJpi : ∀ n, IsPiFNetwork Δ (J n) := fun n ↦
      fell_basicCover_isPiFNetwork (h𝒱 n) (hJeq n)
    have h𝒦 : ∀ n, IsKFDeltaCover Δ (fellSubToCompl (𝒟 n)) := fun n ↦
      (isKFDeltaCover_iff_dense hfin (fellSubToCompl_subset_complFamily (𝒟 n))).mpr
        (by rw [fellComplSub_fellSubToCompl]; exact h𝒟 n)
    obtain ⟨𝒲, h𝒲, hsel⟩ := hsfm J hJpi _ h𝒦
    let ℱ : ℕ → Set (FellSubspace Δ) := fun n ↦ fellComplSub Δ (𝒲 n)
    have h𝒲sub : ∀ n, 𝒲 n ⊆ complFamily Δ := fun n ↦
      (h𝒲 n).1.trans (fellSubToCompl_subset_complFamily (𝒟 n))
    have h𝒲eq : ∀ n, fellSubToCompl (ℱ n) = 𝒲 n := fun n ↦
      fellSubToCompl_fellComplSub (h𝒲sub n)
    have hℱsub : ∀ n, ℱ n ⊆ 𝒟 n := fun n A hA ↦ by
      have hmem : A ∈ fellComplSub Δ (fellSubToCompl (𝒟 n)) :=
        mem_fellComplSub_iff.mpr ((h𝒲 n).1 (mem_fellComplSub_iff.mp hA))
      rwa [fellComplSub_fellSubToCompl] at hmem
    have hℱfin : ∀ n, (ℱ n).Finite := fun n ↦ by
      dsimp only [ℱ]
      rw [fellComplSub_def]
      refine (h𝒲 n).2.preimage ?_
      intro A _ B _ hEq
      exact FellSubspace.ext (SetLike.coe_injective (compl_injective hEq))
    refine ⟨ℱ, fun n ↦ ⟨hℱsub n, hℱfin n⟩, ?_⟩
    have hcov := (fell_menger_selected_iff_star J ℱ).mp (by simp_rw [h𝒲eq]; exact hsel)
    simpa only [hJeq] using hcov

/-- For any $T_1$ space $X$ and subfamily $\Delta \subseteq \mathrm{CL}(X)$ containing
$\mathbb{F}(X)$, $(\Delta, \mathbf{F})$ is selectively strongly star-Rothberger (`selSSR`) if and
only if $X$ satisfies $\mathbf{SF}_R(\Pi_F(\Delta), \Pi_F(\Delta))$. -/
theorem isSelStronglyStarRothberger_fell_iff [T1Space X] {Δ : Set (NonemptyCloseds X)}
    (hfin : finites X ⊆ Δ) :
    IsSelStronglyStarRothberger (FellSubspace Δ) ↔ SatisfiesSFR Δ := by
  rw [isSelStronglyStarRothberger_iff_basis FellSubspace.isTopologicalBasis_basicOpen,
    satisfiesSFR_def]
  constructor
  · intro hsel J hJ 𝒦 h𝒦
    have hD : ∀ n, Dense (fellComplSub Δ (𝒦 n)) := fun n ↦
      (isKFDeltaCover_iff_dense hfin (isKFDeltaCover_iff.mp (h𝒦 n)).1).mp (h𝒦 n)
    obtain ⟨D, hDmem, hcov⟩ := hsel _ (fun n ↦ fell_piFNetwork_basicCover (hJ n)) _ hD
    exact ⟨fun n ↦ (D n : Set X)ᶜ, fun n ↦ mem_fellComplSub_iff.mp (hDmem n),
      (fell_rothberger_selected_iff_star J D).mpr hcov⟩
  · intro hsfr 𝒱 h𝒱 𝒟 h𝒟
    choose J hJeq using fun n ↦ basic_cover_eq_image_fellTuple (h𝒱 n).1
    have hJpi : ∀ n, IsPiFNetwork Δ (J n) := fun n ↦
      fell_basicCover_isPiFNetwork (h𝒱 n) (hJeq n)
    have h𝒦 : ∀ n, IsKFDeltaCover Δ (fellSubToCompl (𝒟 n)) := fun n ↦
      (isKFDeltaCover_iff_dense hfin (fellSubToCompl_subset_complFamily (𝒟 n))).mpr
        (by rw [fellComplSub_fellSubToCompl]; exact h𝒟 n)
    obtain ⟨K, hKmem, hsel⟩ := hsfr J hJpi _ h𝒦
    have hKmem' : ∀ n, ∃ A ∈ 𝒟 n, (A : Set X)ᶜ = K n := fun n ↦
      mem_fellSubToCompl_iff.mp (hKmem n)
    choose D hD𝒟 hDeq using hKmem'
    refine ⟨D, hD𝒟, ?_⟩
    have hcov := (fell_rothberger_selected_iff_star J D).mp (by simp_rw [hDeq]; exact hsel)
    simpa only [hJeq] using hcov

/-- For any $T_1$ space $X$ and subfamily $\Delta \subseteq \mathrm{CL}(X)$ containing
$\mathbb{F}(X)$, $(\Delta, \mathbf{F})$ is absolutely strongly star-Menger (`aSSM`) if and only
if $X$ satisfies $\mathbf{AF}_M(\Pi_F(\Delta), \Pi_F(\Delta))$. -/
theorem isAbsStronglyStarMenger_fell_iff [T1Space X] {Δ : Set (NonemptyCloseds X)}
    (hfin : finites X ⊆ Δ) :
    IsAbsStronglyStarMenger (FellSubspace Δ) ↔ SatisfiesAFM Δ := by
  rw [isAbsStronglyStarMenger_iff_basis FellSubspace.isTopologicalBasis_basicOpen, satisfiesAFM_def]
  constructor
  · intro habs J hJ 𝒦 h𝒦
    have hD : Dense (fellComplSub Δ 𝒦) :=
      (isKFDeltaCover_iff_dense hfin (isKFDeltaCover_iff.mp h𝒦).1).mp h𝒦
    obtain ⟨ℱ, hℱ, hcov⟩ := habs _ (fun n ↦ fell_piFNetwork_basicCover (hJ n)) _ hD
    refine ⟨fun n ↦ fellSubToCompl (ℱ n), fun n ↦ ⟨?_, ?_⟩,
      (fell_menger_selected_iff_star J ℱ).mpr hcov⟩
    · intro U hU
      obtain ⟨A, hAℱ, rfl⟩ := mem_fellSubToCompl_iff.mp hU
      exact mem_fellComplSub_iff.mp ((hℱ n).1 hAℱ)
    · dsimp only
      rw [fellSubToCompl_def]
      exact (hℱ n).2.image _
  · intro hafm 𝒱 h𝒱 𝒟 h𝒟
    choose J hJeq using fun n ↦ basic_cover_eq_image_fellTuple (h𝒱 n).1
    have hJpi : ∀ n, IsPiFNetwork Δ (J n) := fun n ↦
      fell_basicCover_isPiFNetwork (h𝒱 n) (hJeq n)
    have h𝒦 : IsKFDeltaCover Δ (fellSubToCompl 𝒟) :=
      (isKFDeltaCover_iff_dense hfin (fellSubToCompl_subset_complFamily 𝒟)).mpr
        (by rw [fellComplSub_fellSubToCompl]; exact h𝒟)
    obtain ⟨𝒲, h𝒲, hsel⟩ := hafm J hJpi _ h𝒦
    let ℱ : ℕ → Set (FellSubspace Δ) := fun n ↦ fellComplSub Δ (𝒲 n)
    have h𝒲sub : ∀ n, 𝒲 n ⊆ complFamily Δ := fun n ↦
      (h𝒲 n).1.trans (fellSubToCompl_subset_complFamily 𝒟)
    have h𝒲eq : ∀ n, fellSubToCompl (ℱ n) = 𝒲 n := fun n ↦
      fellSubToCompl_fellComplSub (h𝒲sub n)
    have hℱsub : ∀ n, ℱ n ⊆ 𝒟 := fun n A hA ↦ by
      have hmem : A ∈ fellComplSub Δ (fellSubToCompl 𝒟) :=
        mem_fellComplSub_iff.mpr ((h𝒲 n).1 (mem_fellComplSub_iff.mp hA))
      rwa [fellComplSub_fellSubToCompl] at hmem
    have hℱfin : ∀ n, (ℱ n).Finite := fun n ↦ by
      dsimp only [ℱ]
      rw [fellComplSub_def]
      refine (h𝒲 n).2.preimage ?_
      intro A _ B _ hEq
      exact FellSubspace.ext (SetLike.coe_injective (compl_injective hEq))
    refine ⟨ℱ, fun n ↦ ⟨hℱsub n, hℱfin n⟩, ?_⟩
    have hcov := (fell_menger_selected_iff_star J ℱ).mp (by simp_rw [h𝒲eq]; exact hsel)
    simpa only [hJeq] using hcov

/-- For any $T_1$ space $X$ and subfamily $\Delta \subseteq \mathrm{CL}(X)$ containing
$\mathbb{F}(X)$, $(\Delta, \mathbf{F})$ is absolutely strongly star-Rothberger (`aSSR`) if and
only if $X$ satisfies $\mathbf{AF}_R(\Pi_F(\Delta), \Pi_F(\Delta))$. -/
theorem isAbsStronglyStarRothberger_fell_iff [T1Space X] {Δ : Set (NonemptyCloseds X)}
    (hfin : finites X ⊆ Δ) :
    IsAbsStronglyStarRothberger (FellSubspace Δ) ↔ SatisfiesAFR Δ := by
  rw [isAbsStronglyStarRothberger_iff_basis FellSubspace.isTopologicalBasis_basicOpen,
    satisfiesAFR_def]
  constructor
  · intro habs J hJ 𝒦 h𝒦
    have hD : Dense (fellComplSub Δ 𝒦) :=
      (isKFDeltaCover_iff_dense hfin (isKFDeltaCover_iff.mp h𝒦).1).mp h𝒦
    obtain ⟨D, hDmem, hcov⟩ := habs _ (fun n ↦ fell_piFNetwork_basicCover (hJ n)) _ hD
    exact ⟨fun n ↦ (D n : Set X)ᶜ, fun n ↦ mem_fellComplSub_iff.mp (hDmem n),
      (fell_rothberger_selected_iff_star J D).mpr hcov⟩
  · intro hafr 𝒱 h𝒱 𝒟 h𝒟
    choose J hJeq using fun n ↦ basic_cover_eq_image_fellTuple (h𝒱 n).1
    have hJpi : ∀ n, IsPiFNetwork Δ (J n) := fun n ↦
      fell_basicCover_isPiFNetwork (h𝒱 n) (hJeq n)
    have h𝒦 : IsKFDeltaCover Δ (fellSubToCompl 𝒟) :=
      (isKFDeltaCover_iff_dense hfin (fellSubToCompl_subset_complFamily 𝒟)).mpr
        (by rw [fellComplSub_fellSubToCompl]; exact h𝒟)
    obtain ⟨K, hKmem, hsel⟩ := hafr J hJpi _ h𝒦
    have hKmem' : ∀ n, ∃ A ∈ 𝒟, (A : Set X)ᶜ = K n := fun n ↦
      mem_fellSubToCompl_iff.mp (hKmem n)
    choose D hD𝒟 hDeq using hKmem'
    refine ⟨D, hD𝒟, ?_⟩
    have hcov := (fell_rothberger_selected_iff_star J D).mp (by simp_rw [hDeq]; exact hsel)
    simpa only [hJeq] using hcov

end FellPrinciples

/-! ### Corollaries for `CL(X)`, `𝕂(X)`, `ℂ𝕊(X)`, and `𝔽(X)` with the Fell topology -/

section FellCorollaries

variable (X : Type*) [TopologicalSpace X] [T1Space X]

/-- For any $T_1$ space $X$, $(\mathrm{CL}(X), \mathbf{F})$ is selectively strongly star-Menger
if and only if $X$ satisfies $\mathbf{SF}_M(\Pi_F, \Pi_F)$. -/
theorem isSelStronglyStarMenger_fell_all_iff :
    IsSelStronglyStarMenger (FellSubspace (Set.univ : Set (NonemptyCloseds X))) ↔
      SatisfiesSFM (Set.univ : Set (NonemptyCloseds X)) :=
  isSelStronglyStarMenger_fell_iff (subset_univ _)

/-- For any $T_1$ space $X$, $(\mathbb{K}(X), \mathbf{F})$ is selectively strongly star-Menger
if and only if $X$ satisfies $\mathbf{SF}_M(\Pi_F(\mathbb{K}(X)), \Pi_F(\mathbb{K}(X)))$. -/
theorem isSelStronglyStarMenger_fell_compacts_iff :
    IsSelStronglyStarMenger (FellSubspace (compacts X)) ↔ SatisfiesSFM (compacts X) :=
  isSelStronglyStarMenger_fell_iff (finites_subset_compacts X)

/-- For any $T_1$ space $X$, $(\mathbb{CS}(X), \mathbf{F})$ is selectively strongly star-Menger
if and only if $X$ satisfies $\mathbf{SF}_M(\Pi_F(\mathbb{CS}(X)), \Pi_F(\mathbb{CS}(X)))$. -/
theorem isSelStronglyStarMenger_fell_convSeqs_iff :
    IsSelStronglyStarMenger (FellSubspace (convSeqs X)) ↔ SatisfiesSFM (convSeqs X) :=
  isSelStronglyStarMenger_fell_iff (finites_subset_convSeqs X)

/-- For any $T_1$ space $X$, $(\mathbb{F}(X), \mathbf{F})$ is selectively strongly star-Menger
if and only if $X$ satisfies $\mathbf{SF}_M(\Pi_F(\mathbb{F}(X)), \Pi_F(\mathbb{F}(X)))$. -/
theorem isSelStronglyStarMenger_fell_finites_iff :
    IsSelStronglyStarMenger (FellSubspace (finites X)) ↔ SatisfiesSFM (finites X) :=
  isSelStronglyStarMenger_fell_iff Subset.rfl

/-- For any $T_1$ space $X$, $(\mathrm{CL}(X), \mathbf{F})$ is selectively strongly
star-Rothberger if and only if $X$ satisfies $\mathbf{SF}_R(\Pi_F, \Pi_F)$. -/
theorem isSelStronglyStarRothberger_fell_all_iff :
    IsSelStronglyStarRothberger (FellSubspace (Set.univ : Set (NonemptyCloseds X))) ↔
      SatisfiesSFR (Set.univ : Set (NonemptyCloseds X)) :=
  isSelStronglyStarRothberger_fell_iff (subset_univ _)

/-- For any $T_1$ space $X$, $(\mathbb{K}(X), \mathbf{F})$ is selectively strongly
star-Rothberger if and only if $X$ satisfies
$\mathbf{SF}_R(\Pi_F(\mathbb{K}(X)), \Pi_F(\mathbb{K}(X)))$. -/
theorem isSelStronglyStarRothberger_fell_compacts_iff :
    IsSelStronglyStarRothberger (FellSubspace (compacts X)) ↔ SatisfiesSFR (compacts X) :=
  isSelStronglyStarRothberger_fell_iff (finites_subset_compacts X)

/-- For any $T_1$ space $X$, $(\mathbb{CS}(X), \mathbf{F})$ is selectively strongly
star-Rothberger if and only if $X$ satisfies
$\mathbf{SF}_R(\Pi_F(\mathbb{CS}(X)), \Pi_F(\mathbb{CS}(X)))$. -/
theorem isSelStronglyStarRothberger_fell_convSeqs_iff :
    IsSelStronglyStarRothberger (FellSubspace (convSeqs X)) ↔ SatisfiesSFR (convSeqs X) :=
  isSelStronglyStarRothberger_fell_iff (finites_subset_convSeqs X)

/-- For any $T_1$ space $X$, $(\mathbb{F}(X), \mathbf{F})$ is selectively strongly
star-Rothberger if and only if $X$ satisfies
$\mathbf{SF}_R(\Pi_F(\mathbb{F}(X)), \Pi_F(\mathbb{F}(X)))$. -/
theorem isSelStronglyStarRothberger_fell_finites_iff :
    IsSelStronglyStarRothberger (FellSubspace (finites X)) ↔ SatisfiesSFR (finites X) :=
  isSelStronglyStarRothberger_fell_iff Subset.rfl

/-- For any $T_1$ space $X$, $(\mathrm{CL}(X), \mathbf{F})$ is absolutely strongly star-Menger
if and only if $X$ satisfies $\mathbf{AF}_M(\Pi_F, \Pi_F)$. -/
theorem isAbsStronglyStarMenger_fell_all_iff :
    IsAbsStronglyStarMenger (FellSubspace (Set.univ : Set (NonemptyCloseds X))) ↔
      SatisfiesAFM (Set.univ : Set (NonemptyCloseds X)) :=
  isAbsStronglyStarMenger_fell_iff (subset_univ _)

/-- For any $T_1$ space $X$, $(\mathbb{K}(X), \mathbf{F})$ is absolutely strongly star-Menger
if and only if $X$ satisfies $\mathbf{AF}_M(\Pi_F(\mathbb{K}(X)), \Pi_F(\mathbb{K}(X)))$. -/
theorem isAbsStronglyStarMenger_fell_compacts_iff :
    IsAbsStronglyStarMenger (FellSubspace (compacts X)) ↔ SatisfiesAFM (compacts X) :=
  isAbsStronglyStarMenger_fell_iff (finites_subset_compacts X)

/-- For any $T_1$ space $X$, $(\mathbb{CS}(X), \mathbf{F})$ is absolutely strongly star-Menger
if and only if $X$ satisfies $\mathbf{AF}_M(\Pi_F(\mathbb{CS}(X)), \Pi_F(\mathbb{CS}(X)))$. -/
theorem isAbsStronglyStarMenger_fell_convSeqs_iff :
    IsAbsStronglyStarMenger (FellSubspace (convSeqs X)) ↔ SatisfiesAFM (convSeqs X) :=
  isAbsStronglyStarMenger_fell_iff (finites_subset_convSeqs X)

/-- For any $T_1$ space $X$, $(\mathbb{F}(X), \mathbf{F})$ is absolutely strongly star-Menger
if and only if $X$ satisfies $\mathbf{AF}_M(\Pi_F(\mathbb{F}(X)), \Pi_F(\mathbb{F}(X)))$. -/
theorem isAbsStronglyStarMenger_fell_finites_iff :
    IsAbsStronglyStarMenger (FellSubspace (finites X)) ↔ SatisfiesAFM (finites X) :=
  isAbsStronglyStarMenger_fell_iff Subset.rfl

/-- For any $T_1$ space $X$, $(\mathrm{CL}(X), \mathbf{F})$ is absolutely strongly
star-Rothberger if and only if $X$ satisfies $\mathbf{AF}_R(\Pi_F, \Pi_F)$. -/
theorem isAbsStronglyStarRothberger_fell_all_iff :
    IsAbsStronglyStarRothberger (FellSubspace (Set.univ : Set (NonemptyCloseds X))) ↔
      SatisfiesAFR (Set.univ : Set (NonemptyCloseds X)) :=
  isAbsStronglyStarRothberger_fell_iff (subset_univ _)

/-- For any $T_1$ space $X$, $(\mathbb{K}(X), \mathbf{F})$ is absolutely strongly
star-Rothberger if and only if $X$ satisfies
$\mathbf{AF}_R(\Pi_F(\mathbb{K}(X)), \Pi_F(\mathbb{K}(X)))$. -/
theorem isAbsStronglyStarRothberger_fell_compacts_iff :
    IsAbsStronglyStarRothberger (FellSubspace (compacts X)) ↔ SatisfiesAFR (compacts X) :=
  isAbsStronglyStarRothberger_fell_iff (finites_subset_compacts X)

/-- For any $T_1$ space $X$, $(\mathbb{CS}(X), \mathbf{F})$ is absolutely strongly
star-Rothberger if and only if $X$ satisfies
$\mathbf{AF}_R(\Pi_F(\mathbb{CS}(X)), \Pi_F(\mathbb{CS}(X)))$. -/
theorem isAbsStronglyStarRothberger_fell_convSeqs_iff :
    IsAbsStronglyStarRothberger (FellSubspace (convSeqs X)) ↔ SatisfiesAFR (convSeqs X) :=
  isAbsStronglyStarRothberger_fell_iff (finites_subset_convSeqs X)

/-- For any $T_1$ space $X$, $(\mathbb{F}(X), \mathbf{F})$ is absolutely strongly
star-Rothberger if and only if $X$ satisfies
$\mathbf{AF}_R(\Pi_F(\mathbb{F}(X)), \Pi_F(\mathbb{F}(X)))$. -/
theorem isAbsStronglyStarRothberger_fell_finites_iff :
    IsAbsStronglyStarRothberger (FellSubspace (finites X)) ↔ SatisfiesAFR (finites X) :=
  isAbsStronglyStarRothberger_fell_iff Subset.rfl

end FellCorollaries

end Papers.arxiv_2301_11534
