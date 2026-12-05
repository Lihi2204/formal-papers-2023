module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Casas-de la Rosa, "Variations of star selection principles on Hyperspaces",
arXiv:2301.11534 (v1), https://arxiv.org/abs/2301.11534v1. Original paper copyright (c) 2023
Javier Casas-de la Rosa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_11534.VietorisBridges

/-!
# Vietoris Star Selection Principles

Main Vietoris characterization theorems and corollaries for $\mathrm{CL}(X)$, $\mathbb{K}(X)$,
$\mathbb{CS}(X)$, and $\mathbb{F}(X)$ from Section 2 of
Javier Casas-de la Rosa, "Variations of star selection principles on Hyperspaces"
(`arXiv:2301.11534v1`), proved under standard Lean axioms in `namespace Papers.arxiv_2301_11534`.
-/

public section

namespace Papers.arxiv_2301_11534

open Set Topology TopologicalSpace TopologicalSpace.NonemptyCloseds

/-! ### Main Vietoris star selection characterization theorems -/

section VietorisPrinciples

variable {X : Type*} [TopologicalSpace X]

private lemma vietoris_menger_selected_iff_star {Δ : Set (NonemptyCloseds X)}
    (J : ℕ → Set (OpenTuple X)) (𝒜 : ℕ → Set (VietorisSubspace Δ)) :
    IsPiVNetwork Δ (vietorisMengerSelected J (fun n ↦ vietorisSubToCompl (𝒜 n))) ↔
      (⋃ n, starOf (𝒜 n)
        ((fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) '' J n)) =
          Set.univ := by
  rw [isPiVNetwork_iff_isOpenCover, isOpenCover_iff]
  have hopen : ∀ W ∈ (fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) ''
      vietorisMengerSelected J (fun n ↦ vietorisSubToCompl (𝒜 n)), IsOpen W := by
    rintro _ ⟨v, -, rfl⟩
    exact VietorisSubspace.isOpen_basicOpen v.isOpen
  have heq : ⋃₀ ((fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) ''
      vietorisMengerSelected J (fun n ↦ vietorisSubToCompl (𝒜 n))) =
      ⋃ n, starOf (𝒜 n)
        ((fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) '' J n) := by
    ext B
    simp only [mem_sUnion, mem_image, mem_vietorisMengerSelected_iff, mem_vietorisSubToCompl_iff,
      mem_iUnion, mem_starOf]
    constructor
    · rintro ⟨_, ⟨v, ⟨n, hvJ, U, ⟨A, hA𝒜, rfl⟩, hsub, hnot⟩, rfl⟩, hBv⟩
      refine ⟨n, VietorisSubspace.basicOpen v.sets, ⟨v, hvJ, rfl⟩, ⟨A, ?_, hA𝒜⟩, hBv⟩
      exact VietorisSubspace.mem_basicOpen_iff_compl.mpr ⟨hsub, hnot⟩
    · rintro ⟨n, _, ⟨v, hvJ, rfl⟩, ⟨A, hAv, hA𝒜⟩, hBv⟩
      obtain ⟨hsub, hnot⟩ := VietorisSubspace.mem_basicOpen_iff_compl.mp hAv
      exact ⟨VietorisSubspace.basicOpen v.sets,
        ⟨v, ⟨n, hvJ, (A : Set X)ᶜ, ⟨A, hA𝒜, rfl⟩, hsub, hnot⟩, rfl⟩, hBv⟩
  rw [heq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hopen, h⟩⟩

private lemma vietoris_rothberger_selected_iff_star {Δ : Set (NonemptyCloseds X)}
    (J : ℕ → Set (OpenTuple X)) (D : ℕ → VietorisSubspace Δ) :
    IsPiVNetwork Δ (vietorisRothbergerSelected J (fun n ↦ (D n : Set X)ᶜ)) ↔
      (⋃ n, starOfPoint (D n)
        ((fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) '' J n)) =
          Set.univ := by
  rw [isPiVNetwork_iff_isOpenCover, isOpenCover_iff]
  have hopen : ∀ W ∈ (fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) ''
      vietorisRothbergerSelected J (fun n ↦ (D n : Set X)ᶜ), IsOpen W := by
    rintro _ ⟨v, -, rfl⟩
    exact VietorisSubspace.isOpen_basicOpen v.isOpen
  have heq : ⋃₀ ((fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) ''
      vietorisRothbergerSelected J (fun n ↦ (D n : Set X)ᶜ)) =
      ⋃ n, starOfPoint (D n)
        ((fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) '' J n) := by
    ext B
    simp only [mem_sUnion, mem_image, mem_vietorisRothbergerSelected_iff, mem_iUnion,
      mem_starOfPoint]
    constructor
    · rintro ⟨_, ⟨v, ⟨n, hvJ, hsub, hnot⟩, rfl⟩, hBv⟩
      exact ⟨n, VietorisSubspace.basicOpen v.sets, ⟨v, hvJ, rfl⟩,
        VietorisSubspace.mem_basicOpen_iff_compl.mpr ⟨hsub, hnot⟩, hBv⟩
    · rintro ⟨n, _, ⟨v, hvJ, rfl⟩, hDv, hBv⟩
      obtain ⟨hsub, hnot⟩ := VietorisSubspace.mem_basicOpen_iff_compl.mp hDv
      exact ⟨VietorisSubspace.basicOpen v.sets, ⟨v, ⟨n, hvJ, hsub, hnot⟩, rfl⟩, hBv⟩
  rw [heq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hopen, h⟩⟩

private lemma basic_cover_eq_image_openTuple {Δ : Set (NonemptyCloseds X)}
    {𝒱 : Set (Set (VietorisSubspace Δ))}
    (h𝒱sub : 𝒱 ⊆ VietorisSubspace.basicOpenBasis Δ) :
    ∃ J : Set (OpenTuple X),
      (fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) '' J = 𝒱 := by
  refine ⟨{v : OpenTuple X | VietorisSubspace.basicOpen (Δ := Δ) v.sets ∈ 𝒱}, ?_⟩
  ext B
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hB
    obtain ⟨n, V, hVo, rfl⟩ := VietorisSubspace.mem_basicOpenBasis_iff.mp (h𝒱sub hB)
    exact ⟨⟨n, V, hVo⟩, hB, rfl⟩

private lemma vietoris_piVNetwork_basicCover {Δ : Set (NonemptyCloseds X)}
    {J : Set (OpenTuple X)} (hJ : IsPiVNetwork Δ J) :
    ((fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) '' J) ⊆
      VietorisSubspace.basicOpenBasis Δ ∧
      ⋃₀ ((fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) '' J) =
        Set.univ :=
  ⟨by rintro _ ⟨v, -, rfl⟩; exact ⟨v.len, v.sets, v.isOpen, rfl⟩,
    (isPiVNetwork_iff_isOpenCover.mp hJ).sUnion_eq_univ⟩

private lemma vietoris_basicCover_isPiVNetwork {Δ : Set (NonemptyCloseds X)}
    {𝒱 : Set (Set (VietorisSubspace Δ))} {J : Set (OpenTuple X)}
    (h𝒱 : 𝒱 ⊆ VietorisSubspace.basicOpenBasis Δ ∧ ⋃₀ 𝒱 = Set.univ)
    (hJeq : (fun v : OpenTuple X ↦ VietorisSubspace.basicOpen (Δ := Δ) v.sets) '' J = 𝒱) :
    IsPiVNetwork Δ J :=
  isPiVNetwork_iff_isOpenCover.mpr (by
    rw [hJeq, isOpenCover_iff]
    exact ⟨fun _ hB ↦ VietorisSubspace.isTopologicalBasis_basicOpen.isOpen (h𝒱.1 hB), h𝒱.2⟩)

/-- For any $T_1$ space $X$ and subfamily $\Delta \subseteq \mathrm{CL}(X)$ containing
$\mathbb{F}(X)$, $(\Delta, \mathbf{V})$ is selectively strongly star-Menger (`selSSM`) if and
only if $X$ satisfies $\mathbf{SV}_M(\Pi_V(\Delta), \Pi_V(\Delta))$. -/
theorem isSelStronglyStarMenger_vietoris_iff [T1Space X] {Δ : Set (NonemptyCloseds X)}
    (hfin : finites X ⊆ Δ) :
    IsSelStronglyStarMenger (VietorisSubspace Δ) ↔ SatisfiesSVM Δ := by
  rw [isSelStronglyStarMenger_iff_basis VietorisSubspace.isTopologicalBasis_basicOpen,
    satisfiesSVM_def]
  constructor
  · intro hsel J hJ 𝒞 h𝒞
    have hD : ∀ n, Dense (vietorisComplSub Δ (𝒞 n)) := fun n ↦
      (isCVDeltaCover_iff_dense hfin (isCVDeltaCover_iff.mp (h𝒞 n)).1).mp (h𝒞 n)
    obtain ⟨𝒜, h𝒜, hcov⟩ := hsel _ (fun n ↦ vietoris_piVNetwork_basicCover (hJ n)) _ hD
    refine ⟨fun n ↦ vietorisSubToCompl (𝒜 n), fun n ↦ ⟨?_, ?_⟩,
      (vietoris_menger_selected_iff_star J 𝒜).mpr hcov⟩
    · rintro U hU
      obtain ⟨A, hA𝒜, rfl⟩ := mem_vietorisSubToCompl_iff.mp hU
      exact mem_vietorisComplSub_iff.mp ((h𝒜 n).1 hA𝒜)
    · dsimp only
      rw [vietorisSubToCompl_def]
      exact (h𝒜 n).2.image _
  · intro hsvm 𝒱 h𝒱 𝒟 h𝒟
    choose J hJeq using fun n ↦ basic_cover_eq_image_openTuple (h𝒱 n).1
    have hJpi : ∀ n, IsPiVNetwork Δ (J n) := fun n ↦
      vietoris_basicCover_isPiVNetwork (h𝒱 n) (hJeq n)
    have h𝒞 : ∀ n, IsCVDeltaCover Δ (vietorisSubToCompl (𝒟 n)) := fun n ↦
      (isCVDeltaCover_iff_dense hfin (vietorisSubToCompl_subset_complFamily (𝒟 n))).mpr
        (by rw [vietorisComplSub_vietorisSubToCompl]; exact h𝒟 n)
    obtain ⟨𝒲, h𝒲, hsel⟩ := hsvm J hJpi _ h𝒞
    let 𝒜 : ℕ → Set (VietorisSubspace Δ) := fun n ↦ vietorisComplSub Δ (𝒲 n)
    have h𝒲sub : ∀ n, 𝒲 n ⊆ complFamily Δ := fun n ↦
      (h𝒲 n).1.trans (vietorisSubToCompl_subset_complFamily (𝒟 n))
    have h𝒲eq : ∀ n, vietorisSubToCompl (𝒜 n) = 𝒲 n := fun n ↦
      vietorisSubToCompl_vietorisComplSub (h𝒲sub n)
    have h𝒜sub : ∀ n, 𝒜 n ⊆ 𝒟 n := fun n A hA ↦ by
      have hmem : (A : Set X)ᶜ ∈ vietorisSubToCompl (𝒟 n) :=
        (h𝒲 n).1 (mem_vietorisComplSub_iff.mp hA)
      obtain ⟨B, hB𝒟, hEq⟩ := mem_vietorisSubToCompl_iff.mp hmem
      exact VietorisSubspace.ext (SetLike.coe_injective (compl_injective hEq)) ▸ hB𝒟
    have h𝒜fin : ∀ n, (𝒜 n).Finite := fun n ↦ by
      dsimp only [𝒜]
      rw [vietorisComplSub_def]
      refine (h𝒲 n).2.preimage ?_
      intro A _ B _ hEq
      exact VietorisSubspace.ext (SetLike.coe_injective (compl_injective hEq))
    refine ⟨𝒜, fun n ↦ ⟨h𝒜sub n, h𝒜fin n⟩, ?_⟩
    have hcov := (vietoris_menger_selected_iff_star J 𝒜).mp (by simp_rw [h𝒲eq]; exact hsel)
    simpa only [hJeq] using hcov

/-- For any $T_1$ space $X$ and subfamily $\Delta \subseteq \mathrm{CL}(X)$ containing
$\mathbb{F}(X)$, $(\Delta, \mathbf{V})$ is selectively strongly star-Rothberger (`selSSR`) if and
only if $X$ satisfies $\mathbf{SV}_R(\Pi_V(\Delta), \Pi_V(\Delta))$. -/
theorem isSelStronglyStarRothberger_vietoris_iff [T1Space X] {Δ : Set (NonemptyCloseds X)}
    (hfin : finites X ⊆ Δ) :
    IsSelStronglyStarRothberger (VietorisSubspace Δ) ↔ SatisfiesSVR Δ := by
  rw [isSelStronglyStarRothberger_iff_basis VietorisSubspace.isTopologicalBasis_basicOpen,
    satisfiesSVR_def]
  constructor
  · intro hsel J hJ 𝒞 h𝒞
    have hD : ∀ n, Dense (vietorisComplSub Δ (𝒞 n)) := fun n ↦
      (isCVDeltaCover_iff_dense hfin (isCVDeltaCover_iff.mp (h𝒞 n)).1).mp (h𝒞 n)
    obtain ⟨D, hDmem, hcov⟩ := hsel _ (fun n ↦ vietoris_piVNetwork_basicCover (hJ n)) _ hD
    exact ⟨fun n ↦ (D n : Set X)ᶜ, fun n ↦ mem_vietorisComplSub_iff.mp (hDmem n),
      (vietoris_rothberger_selected_iff_star J D).mpr hcov⟩
  · intro hsvr 𝒱 h𝒱 𝒟 h𝒟
    choose J hJeq using fun n ↦ basic_cover_eq_image_openTuple (h𝒱 n).1
    have hJpi : ∀ n, IsPiVNetwork Δ (J n) := fun n ↦
      vietoris_basicCover_isPiVNetwork (h𝒱 n) (hJeq n)
    have h𝒞 : ∀ n, IsCVDeltaCover Δ (vietorisSubToCompl (𝒟 n)) := fun n ↦
      (isCVDeltaCover_iff_dense hfin (vietorisSubToCompl_subset_complFamily (𝒟 n))).mpr
        (by rw [vietorisComplSub_vietorisSubToCompl]; exact h𝒟 n)
    obtain ⟨C, hCmem, hsel⟩ := hsvr J hJpi _ h𝒞
    have hCmem' : ∀ n, ∃ A ∈ 𝒟 n, (A : Set X)ᶜ = C n := fun n ↦
      mem_vietorisSubToCompl_iff.mp (hCmem n)
    choose D hD𝒟 hDeq using hCmem'
    refine ⟨D, hD𝒟, ?_⟩
    have hcov := (vietoris_rothberger_selected_iff_star J D).mp (by simp_rw [hDeq]; exact hsel)
    simpa only [hJeq] using hcov

/-- For any $T_1$ space $X$ and subfamily $\Delta \subseteq \mathrm{CL}(X)$ containing
$\mathbb{F}(X)$, $(\Delta, \mathbf{V})$ is absolutely strongly star-Menger (`aSSM`) if and only
if $X$ satisfies $\mathbf{AV}_M(\Pi_V(\Delta), \Pi_V(\Delta))$. -/
theorem isAbsStronglyStarMenger_vietoris_iff [T1Space X] {Δ : Set (NonemptyCloseds X)}
    (hfin : finites X ⊆ Δ) :
    IsAbsStronglyStarMenger (VietorisSubspace Δ) ↔ SatisfiesAVM Δ := by
  rw [isAbsStronglyStarMenger_iff_basis VietorisSubspace.isTopologicalBasis_basicOpen,
    satisfiesAVM_def]
  constructor
  · intro habs J hJ 𝒞 h𝒞
    have hD : Dense (vietorisComplSub Δ 𝒞) :=
      (isCVDeltaCover_iff_dense hfin (isCVDeltaCover_iff.mp h𝒞).1).mp h𝒞
    obtain ⟨𝒜, h𝒜, hcov⟩ := habs _ (fun n ↦ vietoris_piVNetwork_basicCover (hJ n)) _ hD
    refine ⟨fun n ↦ vietorisSubToCompl (𝒜 n), fun n ↦ ⟨?_, ?_⟩,
      (vietoris_menger_selected_iff_star J 𝒜).mpr hcov⟩
    · rintro U hU
      obtain ⟨A, hA𝒜, rfl⟩ := mem_vietorisSubToCompl_iff.mp hU
      exact mem_vietorisComplSub_iff.mp ((h𝒜 n).1 hA𝒜)
    · dsimp only
      rw [vietorisSubToCompl_def]
      exact (h𝒜 n).2.image _
  · intro havm 𝒱 h𝒱 𝒟 h𝒟
    choose J hJeq using fun n ↦ basic_cover_eq_image_openTuple (h𝒱 n).1
    have hJpi : ∀ n, IsPiVNetwork Δ (J n) := fun n ↦
      vietoris_basicCover_isPiVNetwork (h𝒱 n) (hJeq n)
    have h𝒞 : IsCVDeltaCover Δ (vietorisSubToCompl 𝒟) :=
      (isCVDeltaCover_iff_dense hfin (vietorisSubToCompl_subset_complFamily 𝒟)).mpr
        (by rw [vietorisComplSub_vietorisSubToCompl]; exact h𝒟)
    obtain ⟨𝒲, h𝒲, hsel⟩ := havm J hJpi _ h𝒞
    let 𝒜 : ℕ → Set (VietorisSubspace Δ) := fun n ↦ vietorisComplSub Δ (𝒲 n)
    have h𝒲sub : ∀ n, 𝒲 n ⊆ complFamily Δ := fun n ↦
      (h𝒲 n).1.trans (vietorisSubToCompl_subset_complFamily 𝒟)
    have h𝒲eq : ∀ n, vietorisSubToCompl (𝒜 n) = 𝒲 n := fun n ↦
      vietorisSubToCompl_vietorisComplSub (h𝒲sub n)
    have h𝒜sub : ∀ n, 𝒜 n ⊆ 𝒟 := fun n A hA ↦ by
      have hmem : (A : Set X)ᶜ ∈ vietorisSubToCompl 𝒟 :=
        (h𝒲 n).1 (mem_vietorisComplSub_iff.mp hA)
      obtain ⟨B, hB𝒟, hEq⟩ := mem_vietorisSubToCompl_iff.mp hmem
      exact VietorisSubspace.ext (SetLike.coe_injective (compl_injective hEq)) ▸ hB𝒟
    have h𝒜fin : ∀ n, (𝒜 n).Finite := fun n ↦ by
      dsimp only [𝒜]
      rw [vietorisComplSub_def]
      refine (h𝒲 n).2.preimage ?_
      intro A _ B _ hEq
      exact VietorisSubspace.ext (SetLike.coe_injective (compl_injective hEq))
    refine ⟨𝒜, fun n ↦ ⟨h𝒜sub n, h𝒜fin n⟩, ?_⟩
    have hcov := (vietoris_menger_selected_iff_star J 𝒜).mp (by simp_rw [h𝒲eq]; exact hsel)
    simpa only [hJeq] using hcov

/-- For any $T_1$ space $X$ and subfamily $\Delta \subseteq \mathrm{CL}(X)$ containing
$\mathbb{F}(X)$, $(\Delta, \mathbf{V})$ is absolutely strongly star-Rothberger (`aSSR`) if and
only if $X$ satisfies $\mathbf{AV}_R(\Pi_V(\Delta), \Pi_V(\Delta))$. -/
theorem isAbsStronglyStarRothberger_vietoris_iff [T1Space X] {Δ : Set (NonemptyCloseds X)}
    (hfin : finites X ⊆ Δ) :
    IsAbsStronglyStarRothberger (VietorisSubspace Δ) ↔ SatisfiesAVR Δ := by
  rw [isAbsStronglyStarRothberger_iff_basis VietorisSubspace.isTopologicalBasis_basicOpen,
    satisfiesAVR_def]
  constructor
  · intro habs J hJ 𝒞 h𝒞
    have hD : Dense (vietorisComplSub Δ 𝒞) :=
      (isCVDeltaCover_iff_dense hfin (isCVDeltaCover_iff.mp h𝒞).1).mp h𝒞
    obtain ⟨D, hDmem, hcov⟩ := habs _ (fun n ↦ vietoris_piVNetwork_basicCover (hJ n)) _ hD
    exact ⟨fun n ↦ (D n : Set X)ᶜ, fun n ↦ mem_vietorisComplSub_iff.mp (hDmem n),
      (vietoris_rothberger_selected_iff_star J D).mpr hcov⟩
  · intro havr 𝒱 h𝒱 𝒟 h𝒟
    choose J hJeq using fun n ↦ basic_cover_eq_image_openTuple (h𝒱 n).1
    have hJpi : ∀ n, IsPiVNetwork Δ (J n) := fun n ↦
      vietoris_basicCover_isPiVNetwork (h𝒱 n) (hJeq n)
    have h𝒞 : IsCVDeltaCover Δ (vietorisSubToCompl 𝒟) :=
      (isCVDeltaCover_iff_dense hfin (vietorisSubToCompl_subset_complFamily 𝒟)).mpr
        (by rw [vietorisComplSub_vietorisSubToCompl]; exact h𝒟)
    obtain ⟨C, hCmem, hsel⟩ := havr J hJpi _ h𝒞
    have hCmem' : ∀ n, ∃ A ∈ 𝒟, (A : Set X)ᶜ = C n := fun n ↦
      mem_vietorisSubToCompl_iff.mp (hCmem n)
    choose D hD𝒟 hDeq using hCmem'
    refine ⟨D, hD𝒟, ?_⟩
    have hcov := (vietoris_rothberger_selected_iff_star J D).mp (by simp_rw [hDeq]; exact hsel)
    simpa only [hJeq] using hcov

end VietorisPrinciples

/-! ### Corollaries for `CL(X)`, `𝕂(X)`, `ℂ𝕊(X)`, and `𝔽(X)` with the Vietoris topology -/

section VietorisCorollaries

variable (X : Type*) [TopologicalSpace X] [T1Space X]

/-- For any $T_1$ space $X$, $(\mathrm{CL}(X), \mathbf{V})$ is selectively strongly star-Menger
if and only if $X$ satisfies $\mathbf{SV}_M(\Pi_V, \Pi_V)$. -/
theorem isSelStronglyStarMenger_vietoris_all_iff :
    IsSelStronglyStarMenger (VietorisSubspace (Set.univ : Set (NonemptyCloseds X))) ↔
      SatisfiesSVM (Set.univ : Set (NonemptyCloseds X)) :=
  isSelStronglyStarMenger_vietoris_iff (subset_univ _)

/-- For any $T_1$ space $X$, $(\mathbb{K}(X), \mathbf{V})$ is selectively strongly star-Menger
if and only if $X$ satisfies $\mathbf{SV}_M(\Pi_V(\mathbb{K}(X)), \Pi_V(\mathbb{K}(X)))$. -/
theorem isSelStronglyStarMenger_vietoris_compacts_iff :
    IsSelStronglyStarMenger (VietorisSubspace (compacts X)) ↔ SatisfiesSVM (compacts X) :=
  isSelStronglyStarMenger_vietoris_iff (finites_subset_compacts X)

/-- For any $T_1$ space $X$, $(\mathbb{CS}(X), \mathbf{V})$ is selectively strongly star-Menger
if and only if $X$ satisfies $\mathbf{SV}_M(\Pi_V(\mathbb{CS}(X)), \Pi_V(\mathbb{CS}(X)))$. -/
theorem isSelStronglyStarMenger_vietoris_convSeqs_iff :
    IsSelStronglyStarMenger (VietorisSubspace (convSeqs X)) ↔ SatisfiesSVM (convSeqs X) :=
  isSelStronglyStarMenger_vietoris_iff (finites_subset_convSeqs X)

/-- For any $T_1$ space $X$, $(\mathbb{F}(X), \mathbf{V})$ is selectively strongly star-Menger
if and only if $X$ satisfies $\mathbf{SV}_M(\Pi_V(\mathbb{F}(X)), \Pi_V(\mathbb{F}(X)))$. -/
theorem isSelStronglyStarMenger_vietoris_finites_iff :
    IsSelStronglyStarMenger (VietorisSubspace (finites X)) ↔ SatisfiesSVM (finites X) :=
  isSelStronglyStarMenger_vietoris_iff Subset.rfl

/-- For any $T_1$ space $X$, $(\mathrm{CL}(X), \mathbf{V})$ is selectively strongly
star-Rothberger if and only if $X$ satisfies $\mathbf{SV}_R(\Pi_V, \Pi_V)$. -/
theorem isSelStronglyStarRothberger_vietoris_all_iff :
    IsSelStronglyStarRothberger (VietorisSubspace (Set.univ : Set (NonemptyCloseds X))) ↔
      SatisfiesSVR (Set.univ : Set (NonemptyCloseds X)) :=
  isSelStronglyStarRothberger_vietoris_iff (subset_univ _)

/-- For any $T_1$ space $X$, $(\mathbb{K}(X), \mathbf{V})$ is selectively strongly
star-Rothberger if and only if $X$ satisfies
$\mathbf{SV}_R(\Pi_V(\mathbb{K}(X)), \Pi_V(\mathbb{K}(X)))$. -/
theorem isSelStronglyStarRothberger_vietoris_compacts_iff :
    IsSelStronglyStarRothberger (VietorisSubspace (compacts X)) ↔ SatisfiesSVR (compacts X) :=
  isSelStronglyStarRothberger_vietoris_iff (finites_subset_compacts X)

/-- For any $T_1$ space $X$, $(\mathbb{CS}(X), \mathbf{V})$ is selectively strongly
star-Rothberger if and only if $X$ satisfies
$\mathbf{SV}_R(\Pi_V(\mathbb{CS}(X)), \Pi_V(\mathbb{CS}(X)))$. -/
theorem isSelStronglyStarRothberger_vietoris_convSeqs_iff :
    IsSelStronglyStarRothberger (VietorisSubspace (convSeqs X)) ↔ SatisfiesSVR (convSeqs X) :=
  isSelStronglyStarRothberger_vietoris_iff (finites_subset_convSeqs X)

/-- For any $T_1$ space $X$, $(\mathbb{F}(X), \mathbf{V})$ is selectively strongly
star-Rothberger if and only if $X$ satisfies
$\mathbf{SV}_R(\Pi_V(\mathbb{F}(X)), \Pi_V(\mathbb{F}(X)))$. -/
theorem isSelStronglyStarRothberger_vietoris_finites_iff :
    IsSelStronglyStarRothberger (VietorisSubspace (finites X)) ↔ SatisfiesSVR (finites X) :=
  isSelStronglyStarRothberger_vietoris_iff Subset.rfl

/-- For any $T_1$ space $X$, $(\mathrm{CL}(X), \mathbf{V})$ is absolutely strongly star-Menger
if and only if $X$ satisfies $\mathbf{AV}_M(\Pi_V, \Pi_V)$. -/
theorem isAbsStronglyStarMenger_vietoris_all_iff :
    IsAbsStronglyStarMenger (VietorisSubspace (Set.univ : Set (NonemptyCloseds X))) ↔
      SatisfiesAVM (Set.univ : Set (NonemptyCloseds X)) :=
  isAbsStronglyStarMenger_vietoris_iff (subset_univ _)

/-- For any $T_1$ space $X$, $(\mathbb{K}(X), \mathbf{V})$ is absolutely strongly star-Menger
if and only if $X$ satisfies $\mathbf{AV}_M(\Pi_V(\mathbb{K}(X)), \Pi_V(\mathbb{K}(X)))$. -/
theorem isAbsStronglyStarMenger_vietoris_compacts_iff :
    IsAbsStronglyStarMenger (VietorisSubspace (compacts X)) ↔ SatisfiesAVM (compacts X) :=
  isAbsStronglyStarMenger_vietoris_iff (finites_subset_compacts X)

/-- For any $T_1$ space $X$, $(\mathbb{CS}(X), \mathbf{V})$ is absolutely strongly star-Menger
if and only if $X$ satisfies $\mathbf{AV}_M(\Pi_V(\mathbb{CS}(X)), \Pi_V(\mathbb{CS}(X)))$. -/
theorem isAbsStronglyStarMenger_vietoris_convSeqs_iff :
    IsAbsStronglyStarMenger (VietorisSubspace (convSeqs X)) ↔ SatisfiesAVM (convSeqs X) :=
  isAbsStronglyStarMenger_vietoris_iff (finites_subset_convSeqs X)

/-- For any $T_1$ space $X$, $(\mathbb{F}(X), \mathbf{V})$ is absolutely strongly star-Menger
if and only if $X$ satisfies $\mathbf{AV}_M(\Pi_V(\mathbb{F}(X)), \Pi_V(\mathbb{F}(X)))$. -/
theorem isAbsStronglyStarMenger_vietoris_finites_iff :
    IsAbsStronglyStarMenger (VietorisSubspace (finites X)) ↔ SatisfiesAVM (finites X) :=
  isAbsStronglyStarMenger_vietoris_iff Subset.rfl

/-- For any $T_1$ space $X$, $(\mathrm{CL}(X), \mathbf{V})$ is absolutely strongly
star-Rothberger if and only if $X$ satisfies $\mathbf{AV}_R(\Pi_V, \Pi_V)$. -/
theorem isAbsStronglyStarRothberger_vietoris_all_iff :
    IsAbsStronglyStarRothberger (VietorisSubspace (Set.univ : Set (NonemptyCloseds X))) ↔
      SatisfiesAVR (Set.univ : Set (NonemptyCloseds X)) :=
  isAbsStronglyStarRothberger_vietoris_iff (subset_univ _)

/-- For any $T_1$ space $X$, $(\mathbb{K}(X), \mathbf{V})$ is absolutely strongly
star-Rothberger if and only if $X$ satisfies
$\mathbf{AV}_R(\Pi_V(\mathbb{K}(X)), \Pi_V(\mathbb{K}(X)))$. -/
theorem isAbsStronglyStarRothberger_vietoris_compacts_iff :
    IsAbsStronglyStarRothberger (VietorisSubspace (compacts X)) ↔ SatisfiesAVR (compacts X) :=
  isAbsStronglyStarRothberger_vietoris_iff (finites_subset_compacts X)

/-- For any $T_1$ space $X$, $(\mathbb{CS}(X), \mathbf{V})$ is absolutely strongly
star-Rothberger if and only if $X$ satisfies
$\mathbf{AV}_R(\Pi_V(\mathbb{CS}(X)), \Pi_V(\mathbb{CS}(X)))$. -/
theorem isAbsStronglyStarRothberger_vietoris_convSeqs_iff :
    IsAbsStronglyStarRothberger (VietorisSubspace (convSeqs X)) ↔ SatisfiesAVR (convSeqs X) :=
  isAbsStronglyStarRothberger_vietoris_iff (finites_subset_convSeqs X)

/-- For any $T_1$ space $X$, $(\mathbb{F}(X), \mathbf{V})$ is absolutely strongly
star-Rothberger if and only if $X$ satisfies
$\mathbf{AV}_R(\Pi_V(\mathbb{F}(X)), \Pi_V(\mathbb{F}(X)))$. -/
theorem isAbsStronglyStarRothberger_vietoris_finites_iff :
    IsAbsStronglyStarRothberger (VietorisSubspace (finites X)) ↔ SatisfiesAVR (finites X) :=
  isAbsStronglyStarRothberger_vietoris_iff Subset.rfl

end VietorisCorollaries

end Papers.arxiv_2301_11534
