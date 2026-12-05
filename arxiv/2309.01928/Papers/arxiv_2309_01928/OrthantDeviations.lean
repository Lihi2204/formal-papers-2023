module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v1),
   https://arxiv.org/abs/2309.01928v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01928.QuantumDeviations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Orthant, Superposition, and Dynamical Deviations (D6)–(D8) (`arXiv:2309.01928v1`)

This module formalizes the remaining three deviations from standard quantum folklore in Section 8
of László E. Szabó, Márton Gömöri, and Zalán Gyenis, *Questionable and Unquestionable in Quantum
Mechanics* (`arXiv:2309.01928v1`):

1. **(D6) (non-ontological rays and proper submanifold of the unit sphere)**:
   Not every ray in the representation Hilbert space $\mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ (and,
   for nontrivial physical state sets $\varPhi \subsetneq \varphi(M, S)$ such as Moving Disk, not
   even every unit ray in the positive orthant $\mathcal{O}$) intersects the orthant state manifold
   $\mathcal{O}_\sigma$ (`not_mem_orthantManifold_of_neg_coord`,
   `ray_disjoint_orthantManifold_of_mixed_sign`, `exists_ray_disjoint_orthantManifold`,
   `unitVec_not_mem_movingDiskOrthantManifold`,
   `ray_choiceBasisVec_disjoint_movingDiskOrthantManifold`).
2. **(D7) (failure of the superposition principle)**:
   There exist distinct operational state vectors $\Psi_1, \Psi_2 \in \mathcal{O}_\sigma$ (in
   `incompatTwoMeasSetup`) such that neither the sum ray $\mathbb{R}(\Psi_1 + \Psi_2)$ nor the
   difference ray $\mathbb{R}(\Psi_1 - \Psi_2)$ intersects $\mathcal{O}_\sigma$
   (`superposition_fails_orthantManifold`).
3. **(D8) (non-linearity and non-unitarity of orthant dynamics $G_t$)**:
   On `movingDiskOrthantManifold`, for every $t \ne 0$, the Moving Disk quantum flow
   `movingDiskOrthantFlow t` preserves the boundary endpoints (`movingDiskOrthantFlow_fixed_H`,
   `movingDiskOrthantFlow_fixed_T`), yet is neither the restriction of any linear operator
   (`movingDiskOrthantFlow_not_linear`), nor inner-product preserving
   (`movingDiskOrthantFlow_not_inner_preserving`), nor isometric / unitary
   (`movingDiskOrthantFlow_not_isometry`, `movingDiskOrthantFlow_not_linearIsometry`).
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

open scoped RealInnerProductSpace

/-! ### Deviation (D6): Non-Ontological Rays on $\mathcal{O}$ and $\mathcal{O}_\sigma$ -/

/-- Any vector in $\mathbb{R}^\Theta$ with a strictly negative coordinate does not lie in the
positive unit-sphere orthant $\mathcal{O}$ nor in any orthant state manifold
$\mathcal{O}_\sigma$. -/
theorem not_mem_orthantManifold_of_neg_coord {Θ ι : Type*} [Fintype Θ] (w : Θ → (ι → ℝ))
    {ψ : EuclideanSpace ℝ Θ} {ϑ : Θ} (hneg : ψ ϑ < 0) :
    ψ ∉ orthantManifold w := by
  intro hmem
  have horth := orthantManifold_subset_positiveUnitOrthant w hmem
  linarith [horth.1 ϑ]

/-- If a vector $\psi \in \mathbb{R}^\Theta$ has both a strictly positive coordinate and a
strictly negative coordinate, then the entire ray $\mathbb{R} \cdot \psi$ is disjoint from the
positive unit-sphere orthant $\mathcal{O}$. -/
theorem ray_disjoint_positiveUnitOrthant_of_mixed_sign {Θ : Type*} [Fintype Θ]
    {ψ : EuclideanSpace ℝ Θ} {ϑ₁ ϑ₂ : Θ} (hpos : 0 < ψ ϑ₁) (hneg : ψ ϑ₂ < 0) :
    (ℝ ∙ ψ : Set (EuclideanSpace ℝ Θ)) ∩ positiveUnitOrthant Θ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨hu_ray, hu_orth⟩
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hu_ray
  rcases hu_ray with ⟨κ, rfl⟩
  have h1 : 0 ≤ κ * ψ ϑ₁ := hu_orth.1 ϑ₁
  have h2 : 0 ≤ κ * ψ ϑ₂ := hu_orth.1 ϑ₂
  have hκ0 : κ = 0 := by
    rcases lt_trichotomy κ 0 with hlt | rfl | hgt
    · have : κ * ψ ϑ₁ < 0 := mul_neg_of_neg_of_pos hlt hpos; linarith
    · rfl
    · nlinarith
  have hsum := hu_orth.2
  simp [hκ0] at hsum

/-- If $\psi \in \mathbb{R}^\Theta$ has coordinates of opposite signs, its ray
$\mathbb{R} \cdot \psi$ is disjoint from every orthant state manifold $\mathcal{O}_\sigma$. -/
theorem ray_disjoint_orthantManifold_of_mixed_sign {Θ ι : Type*} [Fintype Θ]
    (w : Θ → (ι → ℝ)) {ψ : EuclideanSpace ℝ Θ} {ϑ₁ ϑ₂ : Θ} (hpos : 0 < ψ ϑ₁)
    (hneg : ψ ϑ₂ < 0) :
    (ℝ ∙ ψ : Set (EuclideanSpace ℝ Θ)) ∩ orthantManifold w = ∅ := by
  have hdisj := ray_disjoint_positiveUnitOrthant_of_mixed_sign hpos hneg
  rw [Set.eq_empty_iff_forall_notMem] at hdisj ⊢
  intro u ⟨hu_ray, hu_man⟩
  exact hdisj u ⟨hu_ray, orthantManifold_subset_positiveUnitOrthant w hu_man⟩

/-- **(D6) (general form)**: Whenever $\Theta$ has at least two elements, there exists a unit
vector $\psi \in \mathbb{R}^\Theta$ whose entire ray $\mathbb{R} \cdot \psi$ does not intersect
any orthant state manifold $\mathcal{O}_\sigma$. -/
theorem exists_ray_disjoint_orthantManifold {Θ ι : Type*} [Fintype Θ] [Nontrivial Θ]
    (w : Θ → (ι → ℝ)) :
    ∃ ψ : EuclideanSpace ℝ Θ, ‖ψ‖ = 1 ∧
      (ℝ ∙ ψ : Set (EuclideanSpace ℝ Θ)) ∩ orthantManifold w = ∅ := by
  classical
  obtain ⟨ϑ₁, ϑ₂, hne⟩ := exists_pair_ne Θ
  let ψ : EuclideanSpace ℝ Θ := WithLp.toLp 2 (fun ϑ ↦
    if ϑ = ϑ₁ then Real.sqrt (1 / 2) else if ϑ = ϑ₂ then -Real.sqrt (1 / 2) else 0)
  have hsq : ‖ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : (∑ ϑ : Θ, (ψ ϑ) ^ 2) =
        ∑ ϑ : Θ, ((if ϑ = ϑ₁ then (1 / 2 : ℝ) else 0) +
          (if ϑ = ϑ₂ then (1 / 2 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl (fun ϑ _ ↦ ?_)
      by_cases h1 : ϑ = ϑ₁
      · subst h1; simp [ψ, hne]
      · by_cases h2 : ϑ = ϑ₂
        · subst h2; simp [ψ, h1]
        · simp [ψ, h1, h2]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp; norm_num
  have hnorm : ‖ψ‖ = 1 := by nlinarith [norm_nonneg ψ]
  have hpos : 0 < ψ ϑ₁ := by simp [ψ]
  have hneg : ψ ϑ₂ < 0 := by simp [ψ, hne.symm]
  exact ⟨ψ, hnorm, ray_disjoint_orthantManifold_of_mixed_sign w hpos hneg⟩

/-- **(D6) (Moving Disk positive-orthant witness)**: The choice-basis unit vector
`choiceBasisVec biasedCoinSetup coinChoice0` belongs to `positiveUnitOrthant`, yet does not lie
in `movingDiskOrthantManifold`. -/
theorem unitVec_not_mem_movingDiskOrthantManifold :
    let ψ := choiceBasisVec biasedCoinSetup coinChoice0
    ψ ∈ positiveUnitOrthant biasedCoinSetup.ChoiceIdx ∧
    ‖ψ‖ = 1 ∧
    ψ ∉ movingDiskOrthantManifold := by
  intro ψ
  have h_orth : ψ ∈ positiveUnitOrthant biasedCoinSetup.ChoiceIdx := by
    refine mem_positiveUnitOrthant_iff.2 ⟨fun c ↦ ?_, ?_⟩
    · rw [choiceBasisVec_apply]; split_ifs <;> norm_num
    · have hsq := norm_choiceBasisVec biasedCoinSetup coinChoice0
      rw [← EuclideanSpace.real_norm_sq_eq, hsq, one_pow]
  refine ⟨h_orth, norm_choiceBasisVec biasedCoinSetup coinChoice0, fun hmem ↦ ?_⟩
  rcases hmem with ⟨lam, ⟨Z, hZ, rfl⟩, heq⟩
  have hlam : maxEntropySection biasedCoinSetup.binaryVertexOfChoice Z ∈
      probSimplex biasedCoinSetup.ChoiceIdx := by
    apply maxEntropySection_mem_probSimplex
    rw [image_probSimplex_vertexProj_binaryVertexOfChoice_eq_phiPolytope
      biasedCoinSetup biasedCoinSetup_possibleMeas_eq_empty]
    exact continuousCoinStates_subset_phiPolytope hZ
  have hproj : vertexProj biasedCoinSetup.binaryVertexOfChoice
      (maxEntropySection biasedCoinSetup.binaryVertexOfChoice Z) = Z := by
    apply vertexProj_maxEntropySection
    rw [image_probSimplex_vertexProj_binaryVertexOfChoice_eq_phiPolytope
      biasedCoinSetup biasedCoinSetup_possibleMeas_eq_empty]
    exact continuousCoinStates_subset_phiPolytope hZ
  have hinv := congrArg orthantMapInv heq
  rw [orthantMapInv_orthantMap hlam] at hinv
  have hZ_proj : vertexProj biasedCoinSetup.binaryVertexOfChoice (orthantMapInv ψ) = Z := by
    rw [← hinv, hproj]
  have hZ_heads : Z (Sum.inl coinHeadsIdx) = 1 := by
    rw [← hZ_proj, vertexProj_apply, biasedCoinSetup_choice_sum]
    simp [ψ, orthantMapInv_apply, choiceBasisVec_apply, coinChoice0_apply, coinChoice1_apply,
      coinChoice0_ne_coinChoice1.symm, OperationalSetup.binaryVertexOfChoice_inl]
  rcases hZ with ⟨a, b, ha, hb, hab, rfl⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coinStateH_def, coinStateT_def,
    coinVec_heads] at hZ_heads
  linarith

/-- **(D6) (ray witness inside the positive orthant)**: Even the ray generated by the positive
orthant vector `choiceBasisVec biasedCoinSetup coinChoice0` is completely disjoint from
`movingDiskOrthantManifold`. -/
theorem ray_choiceBasisVec_disjoint_movingDiskOrthantManifold :
    (ℝ ∙ choiceBasisVec biasedCoinSetup coinChoice0 :
        Set (EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx)) ∩
      movingDiskOrthantManifold = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro u ⟨hu_ray, hu_man⟩
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hu_ray
  rcases hu_ray with ⟨κ, rfl⟩
  rcases hu_man with ⟨lam, ⟨Z, hZ, rfl⟩, heq⟩
  have hlam_mem : maxEntropySection biasedCoinSetup.binaryVertexOfChoice Z ∈
      probSimplex biasedCoinSetup.ChoiceIdx := by
    apply maxEntropySection_mem_probSimplex
    rw [image_probSimplex_vertexProj_binaryVertexOfChoice_eq_phiPolytope
      biasedCoinSetup biasedCoinSetup_possibleMeas_eq_empty]
    exact continuousCoinStates_subset_phiPolytope hZ
  have horth := orthantMap_mem_positiveUnitOrthant hlam_mem
  rw [heq] at horth
  have hc0_nonneg : 0 ≤ (κ • choiceBasisVec biasedCoinSetup coinChoice0) coinChoice0 :=
    horth.1 coinChoice0
  have hnorm_sq : ∑ c : biasedCoinSetup.ChoiceIdx,
      ((κ • choiceBasisVec biasedCoinSetup coinChoice0) c) ^ 2 = 1 := horth.2
  rw [biasedCoinSetup_choice_sum] at hnorm_sq
  simp only [PiLp.smul_apply, smul_eq_mul, choiceBasisVec_apply, ↓reduceIte, mul_one,
    ite_eq_right coinChoice0_ne_coinChoice1.symm, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at hnorm_sq
  simp only [PiLp.smul_apply, smul_eq_mul, choiceBasisVec_apply, ↓reduceIte, mul_one]
    at hc0_nonneg
  have hκ : κ = 1 := by nlinarith
  subst hκ
  rw [one_smul] at heq
  exact unitVec_not_mem_movingDiskOrthantManifold.2.2 ⟨_, ⟨Z, hZ, rfl⟩, heq⟩

/-! ### Deviation (D7): Failure of the Superposition Principle -/

/-- Deterministic choice `(0, 0)` in `incompatTwoMeasSetup`. -/
def ic00 : incompatTwoMeasSetup.ChoiceIdx := fun _ ↦ 0

/-- Deterministic choice `(0, 1)` in `incompatTwoMeasSetup`. -/
def ic01 : incompatTwoMeasSetup.ChoiceIdx := fun r ↦ if r = 0 then 0 else 1

/-- Deterministic choice `(1, 0)` in `incompatTwoMeasSetup`. -/
def ic10 : incompatTwoMeasSetup.ChoiceIdx := fun r ↦ if r = 0 then 1 else 0

/-- Deterministic choice `(1, 1)` in `incompatTwoMeasSetup`. -/
def ic11 : incompatTwoMeasSetup.ChoiceIdx := fun _ ↦ 1

private lemma ic00_ne_ic01 : ic00 ≠ ic01 := fun h ↦ by
  have : (0 : Fin 2) = 1 := congr_fun h 1; revert this; decide

private lemma ic00_ne_ic10 : ic00 ≠ ic10 := fun h ↦ by
  have : (0 : Fin 2) = 1 := congr_fun h 0; revert this; decide

private lemma ic00_ne_ic11 : ic00 ≠ ic11 := fun h ↦ by
  have : (0 : Fin 2) = 1 := congr_fun h 0; revert this; decide

private lemma ic01_ne_ic10 : ic01 ≠ ic10 := fun h ↦ by
  have : (0 : Fin 2) = 1 := congr_fun h 0; revert this; decide

private lemma ic01_ne_ic11 : ic01 ≠ ic11 := fun h ↦ by
  have : (0 : Fin 2) = 1 := congr_fun h 0; revert this; decide

private lemma ic10_ne_ic11 : ic10 ≠ ic11 := fun h ↦ by
  have : (0 : Fin 2) = 1 := congr_fun h 1; revert this; decide

private lemma incompatTwoMeasSetup_choice_sum (f : incompatTwoMeasSetup.ChoiceIdx → ℝ) :
    ∑ c : incompatTwoMeasSetup.ChoiceIdx, f c = f ic00 + f ic01 + f ic10 + f ic11 := by
  have huniv :
      (Finset.univ : Finset incompatTwoMeasSetup.ChoiceIdx) = {ic00, ic01, ic10, ic11} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h0 : c 0 = 0 ∨ c 0 = 1 := by
      match h : c 0 with
      | ⟨0, _⟩ => left; rfl
      | ⟨1, _⟩ => right; rfl
    have h1 : c 1 = 0 ∨ c 1 = 1 := by
      match h : c 1 with
      | ⟨0, _⟩ => left; rfl
      | ⟨1, _⟩ => right; rfl
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; funext r; fin_cases r <;> assumption
    · right; left; funext r; fin_cases r <;> assumption
    · right; right; left; funext r; fin_cases r <;> assumption
    · right; right; right; funext r; fin_cases r <;> assumption
  rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair ic10_ne_ic11]
  · ring
  · simp [ic01_ne_ic10, ic01_ne_ic11]
  · simp [ic00_ne_ic01, ic00_ne_ic10, ic00_ne_ic11]

/-- Any deterministic choice basis vector `choiceBasisVec S c₀` belongs to
`orthantManifold S.binaryVertexOfChoice`. -/
theorem choiceBasisVec_mem_orthantManifold (S : OperationalSetup) (c₀ : S.ChoiceIdx) :
    choiceBasisVec S c₀ ∈ orthantManifold S.binaryVertexOfChoice := by
  classical
  let lam : S.ChoiceIdx → ℝ := fun c ↦ if c = c₀ then 1 else 0
  have hlam_prob : lam ∈ probSimplex S.ChoiceIdx := by
    refine mem_probSimplex_iff.2 ⟨fun c ↦ ?_, ?_⟩
    · dsimp [lam]; split_ifs <;> norm_num
    · simp [lam]
  have hproj : vertexProj S.binaryVertexOfChoice lam = S.binaryVertexOfChoice c₀ := by
    ext idx
    rw [vertexProj_apply]
    simp [lam]
  have hZ_img : S.binaryVertexOfChoice c₀ ∈
      vertexProj S.binaryVertexOfChoice '' probSimplex S.ChoiceIdx :=
    ⟨lam, hlam_prob, hproj⟩
  have hsec : maxEntropySection S.binaryVertexOfChoice (S.binaryVertexOfChoice c₀) = lam := by
    refine maxEntropySection_eq_of_isMax _ hZ_img ⟨hlam_prob, hproj⟩ (fun μ hμ ↦ ?_)
    have hμ_prob := mem_probSimplex_iff.1 hμ.1
    have hμ_eq : μ = lam := by
      have hc₀ : μ c₀ = 1 := by
        by_contra hne
        have hlt : μ c₀ < 1 := lt_of_le_of_ne (probSimplex_le_one hμ.1 c₀) hne
        have hex : ∃ c ≠ c₀, 0 < μ c := by
          by_contra! hall
          have hsum : ∑ c : S.ChoiceIdx, μ c = μ c₀ := by
            refine Finset.sum_eq_single c₀ (fun c _ hc ↦ ?_) (fun hnot ↦
              (hnot (Finset.mem_univ c₀)).elim)
            exact le_antisymm (hall c hc) (hμ_prob.1 c)
          linarith [hμ_prob.2]
        rcases hex with ⟨c, hne_c, hc_pos⟩
        have hdiff : ∃ r : Fin S.numMeas, c r ≠ c₀ r := by
          by_contra! hall
          exact hne_c (funext hall)
        rcases hdiff with ⟨r, hr⟩
        have hsum_r := congr_fun hμ.2 (Sum.inl ⟨r, c₀ r⟩)
        rw [vertexProj_apply, OperationalSetup.binaryVertexOfChoice_inl, ite_eq_left rfl]
          at hsum_r
        have hterm0 : μ c * S.binaryVertexOfChoice c (Sum.inl ⟨r, c₀ r⟩) = 0 := by
          rw [OperationalSetup.binaryVertexOfChoice_inl, ite_eq_right hr.symm, mul_zero]
        have hle_sum : ∑ d : S.ChoiceIdx, μ d * S.binaryVertexOfChoice d (Sum.inl ⟨r, c₀ r⟩) ≤
            ∑ d ∈ Finset.univ.erase c, μ d := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c), hterm0, zero_add]
          refine Finset.sum_le_sum (fun d _ ↦ ?_)
          rw [OperationalSetup.binaryVertexOfChoice_inl]
          split_ifs
          · rw [mul_one]
          · rw [mul_zero]; exact hμ_prob.1 d
        have hsum_erase : ∑ d ∈ Finset.univ.erase c, μ d = 1 - μ c := by
          linarith [Finset.add_sum_erase Finset.univ μ (Finset.mem_univ c), hμ_prob.2]
        linarith
      ext c
      by_cases hc : c = c₀
      · subst hc; simp [lam, hc₀]
      · have hnonneg := hμ_prob.1 c
        have hle : μ c₀ + μ c ≤ 1 := by
          have := Finset.add_le_sum (fun d _ ↦ hμ_prob.1 d) (Finset.mem_univ c₀)
            (Finset.mem_univ c) (Ne.symm hc)
          linarith [hμ_prob.2]
        have h0 : μ c = 0 := by linarith
        simp [lam, hc, h0]
    rw [hμ_eq]
  have hlam_man : lam ∈ liftedStateManifold S.binaryVertexOfChoice :=
    ⟨S.binaryVertexOfChoice c₀, hZ_img, hsec⟩
  have horth_eq : orthantMap lam = choiceBasisVec S c₀ := by
    ext c
    simp only [orthantMap_apply, choiceBasisVec_apply, lam]
    split_ifs <;> simp
  rw [← horth_eq]
  exact ⟨lam, hlam_man, rfl⟩

/-- **(D7) (failure of the superposition principle)**: On `incompatTwoMeasSetup`, the two
orthogonal choice-basis states $\Psi_1 = e_{00}$ and $\Psi_2 = e_{11}$ belong to
$\mathcal{O}_\sigma$, yet neither the ray $\mathbb{R}(\Psi_1 + \Psi_2)$ nor the ray
$\mathbb{R}(\Psi_1 - \Psi_2)$ intersects $\mathcal{O}_\sigma$. -/
theorem superposition_fails_orthantManifold :
    let w := incompatTwoMeasSetup.binaryVertexOfChoice
    let Ψ₁ := choiceBasisVec incompatTwoMeasSetup ic00
    let Ψ₂ := choiceBasisVec incompatTwoMeasSetup ic11
    Ψ₁ ∈ orthantManifold w ∧
    Ψ₂ ∈ orthantManifold w ∧
    Ψ₁ ≠ Ψ₂ ∧
    (ℝ ∙ (Ψ₁ + Ψ₂) : Set (EuclideanSpace ℝ incompatTwoMeasSetup.ChoiceIdx)) ∩
      orthantManifold w = ∅ ∧
    (ℝ ∙ (Ψ₁ - Ψ₂) : Set (EuclideanSpace ℝ incompatTwoMeasSetup.ChoiceIdx)) ∩
      orthantManifold w = ∅ := by
  intro w Ψ₁ Ψ₂
  refine ⟨choiceBasisVec_mem_orthantManifold incompatTwoMeasSetup ic00,
    choiceBasisVec_mem_orthantManifold incompatTwoMeasSetup ic11, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congr($heq ic00)
    simp [Ψ₁, Ψ₂, choiceBasisVec_apply, ic00_ne_ic11] at h0
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro u ⟨hu_ray, hu_man⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hu_ray
    rcases hu_ray with ⟨κ, rfl⟩
    have horth := orthantManifold_subset_positiveUnitOrthant w hu_man
    have hu00 : (κ • (Ψ₁ + Ψ₂)) ic00 = κ := by
      simp [Ψ₁, Ψ₂, choiceBasisVec_apply, ic00_ne_ic11]
    have hu01 : (κ • (Ψ₁ + Ψ₂)) ic01 = 0 := by
      simp [Ψ₁, Ψ₂, choiceBasisVec_apply, ic00_ne_ic01.symm, ic01_ne_ic11]
    have hu10 : (κ • (Ψ₁ + Ψ₂)) ic10 = 0 := by
      simp [Ψ₁, Ψ₂, choiceBasisVec_apply, ic00_ne_ic10.symm, ic10_ne_ic11]
    have hu11 : (κ • (Ψ₁ + Ψ₂)) ic11 = κ := by
      simp [Ψ₁, Ψ₂, choiceBasisVec_apply, ic00_ne_ic11.symm]
    have hsum := horth.2
    rw [incompatTwoMeasSetup_choice_sum] at hsum
    rw [hu00, hu01, hu10, hu11] at hsum
    have hκsq : κ ^ 2 = 1 / 2 := by linarith
    let lam := orthantMapInv (κ • (Ψ₁ + Ψ₂))
    have hlam_man : lam ∈ liftedStateManifold w :=
      orthantMapInv_mem_liftedStateManifold hu_man
    have hlam_prob : lam ∈ probSimplex incompatTwoMeasSetup.ChoiceIdx :=
      liftedStateManifold_subset_probSimplex w hlam_man
    have hl00 : lam ic00 = 1 / 2 := by
      dsimp only [lam]; rw [orthantMapInv_apply, hu00, hκsq]
    have hl01 : lam ic01 = 0 := by
      dsimp only [lam]; rw [orthantMapInv_apply, hu01]; norm_num
    have hl10 : lam ic10 = 0 := by
      dsimp only [lam]; rw [orthantMapInv_apply, hu10]; norm_num
    have hl11 : lam ic11 = 1 / 2 := by
      dsimp only [lam]; rw [orthantMapInv_apply, hu11, hκsq]
    let lamAlt : incompatTwoMeasSetup.ChoiceIdx → ℝ :=
      fun c ↦ if c = ic01 ∨ c = ic10 then (1 / 2 : ℝ) else 0
    have hla00 : lamAlt ic00 = 0 := by
      simp [lamAlt, ic00_ne_ic01, ic00_ne_ic10]
    have hla01 : lamAlt ic01 = 1 / 2 := by simp [lamAlt]
    have hla10 : lamAlt ic10 = 1 / 2 := by simp [lamAlt]
    have hla11 : lamAlt ic11 = 0 := by
      simp [lamAlt, ic01_ne_ic11.symm, ic10_ne_ic11.symm]
    have hla_prob : lamAlt ∈ probSimplex incompatTwoMeasSetup.ChoiceIdx := by
      refine mem_probSimplex_iff.2 ⟨fun c ↦ ?_, ?_⟩
      · dsimp [lamAlt]; split_ifs <;> norm_num
      · rw [incompatTwoMeasSetup_choice_sum, hla00, hla01, hla10, hla11]; norm_num
    have hproj_eq : vertexProj w lamAlt = vertexProj w lam := by
      ext (⟨r, i⟩ | s)
      · rw [vertexProj_apply, vertexProj_apply,
          incompatTwoMeasSetup_choice_sum, incompatTwoMeasSetup_choice_sum,
          hl00, hl01, hl10, hl11, hla00, hla01, hla10, hla11]
        dsimp only [w]
        rw [incompatTwoMeasSetup.binaryVertexOfChoice_inl ic01 r i,
          incompatTwoMeasSetup.binaryVertexOfChoice_inl ic10 r i,
          incompatTwoMeasSetup.binaryVertexOfChoice_inl ic00 r i,
          incompatTwoMeasSetup.binaryVertexOfChoice_inl ic11 r i]
        fin_cases r <;> fin_cases i <;> simp [ic00, ic01, ic10, ic11]
      · have hconf := incompatTwoMeasSetup.mem_conflictConj_of_possibleMeas_empty
          incompatTwoMeasSetup_possibleMeas_eq_empty s
        have hw0 : ∀ c, w c (Sum.inr s) = 0 := fun c ↦
          (OperationalSetup.mem_phiPolytope_iff.1
            (OperationalSetup.mem_binaryVertices_iff.1
              (incompatTwoMeasSetup.binaryVertexOfChoice_mem_binaryVertices c)).1).2.2.2 s hconf
        simp [vertexProj_apply, hw0]
    have hZ_img : vertexProj w lam ∈
        vertexProj w '' probSimplex incompatTwoMeasSetup.ChoiceIdx :=
      ⟨lam, hlam_prob, rfl⟩
    have hlam_max : lam = maxEntropySection w (vertexProj w lam) :=
      (maxEntropySection_vertexProj_of_mem_liftedStateManifold w hlam_man).symm
    have hla_fib : lamAlt ∈ vertexFiber w (vertexProj w lam) := ⟨hla_prob, hproj_eq⟩
    have hlam_fib : lam ∈ vertexFiber w (vertexProj w lam) := ⟨hlam_prob, rfl⟩
    let lamMid : incompatTwoMeasSetup.ChoiceIdx → ℝ := (1 / 2 : ℝ) • lam + (1 / 2 : ℝ) • lamAlt
    have hmid_fib : lamMid ∈ vertexFiber w (vertexProj w lam) :=
      convex_vertexFiber w (vertexProj w lam) hlam_fib hla_fib (by norm_num) (by norm_num)
        (by norm_num)
    have hmid_le : shannonEntropy lamMid ≤ shannonEntropy lam := by
      have := le_shannonEntropy_maxEntropySection w hZ_img hmid_fib
      rwa [← hlam_max] at this
    have hent_eq : shannonEntropy lamAlt = shannonEntropy lam := by
      rw [shannonEntropy_def, shannonEntropy_def,
        incompatTwoMeasSetup_choice_sum, incompatTwoMeasSetup_choice_sum,
        hl00, hl01, hl10, hl11, hla00, hla01, hla10, hla11]
      ring
    have hne_lam : lam ≠ lamAlt := fun h ↦ by
      have := congr_fun h ic00; rw [hl00, hla00] at this; norm_num at this
    have hstrict := (strictConcaveOn_shannonEntropy incompatTwoMeasSetup.ChoiceIdx).2
      (fun c ↦ (mem_probSimplex_iff.1 hlam_prob).1 c)
      (fun c ↦ (mem_probSimplex_iff.1 hla_prob).1 c)
      hne_lam (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    change (1 / 2 : ℝ) * shannonEntropy lam + (1 / 2 : ℝ) * shannonEntropy lamAlt <
        shannonEntropy lamMid at hstrict
    linarith
  · have hpos : 0 < (Ψ₁ - Ψ₂) ic00 := by
      simp [Ψ₁, Ψ₂, choiceBasisVec_apply, ic00_ne_ic11]
    have hneg : (Ψ₁ - Ψ₂) ic11 < 0 := by
      simp [Ψ₁, Ψ₂, choiceBasisVec_apply, ic00_ne_ic11.symm]
    exact ray_disjoint_orthantManifold_of_mixed_sign w hpos hneg

/-! ### Deviation (D8): Non-Linearity and Non-Unitarity of Orthant Dynamics -/

/-- The Moving Disk orthant flow fixes the Heads-biased endpoint state
$\Psi_H = O(\lambda_{4/5})$. -/
theorem movingDiskOrthantFlow_fixed_H (t : ℝ) :
    movingDiskOrthantFlow t (orthantMap (coinLam (4 / 5))) = orthantMap (coinLam (4 / 5)) := by
  rw [movingDiskOrthantFlow_coinLam t (by norm_num)]
  congr 1
  simp [movingDiskHeadFlow_def]

/-- The Moving Disk orthant flow fixes the Tails-biased endpoint state
$\Psi_T = O(\lambda_{1/5})$. -/
theorem movingDiskOrthantFlow_fixed_T (t : ℝ) :
    movingDiskOrthantFlow t (orthantMap (coinLam (1 / 5))) = orthantMap (coinLam (1 / 5)) := by
  rw [movingDiskOrthantFlow_coinLam t (by norm_num)]
  congr 1
  rw [movingDiskHeadFlow_def]
  norm_num

private lemma movingDiskHeadFlow_half_ne_half {t : ℝ} (ht : t ≠ 0) :
    movingDiskHeadFlow t (1 / 2) ≠ 1 / 2 := by
  intro heq
  rw [movingDiskHeadFlow_def] at heq
  have hd_pos : 0 < ((4 / 5 - (1 / 2 : ℝ)) / (3 / 5)) +
      (1 - (4 / 5 - (1 / 2 : ℝ)) / (3 / 5)) * Real.exp (-t) := by
    have := Real.exp_pos (-t); linarith
  have hexp : Real.exp (-t) = 1 := by
    field_simp [hd_pos.ne'] at heq
    linarith
  rw [Real.exp_eq_one_iff] at hexp
  exact ht (by linarith)

/-- **(D8), part 1 (non-linearity)**: For every $t \ne 0$, the Moving Disk orthant transformation
$G_t = O \circ \sigma \circ F_t \circ D \circ O^{-1}$ on `movingDiskOrthantManifold` does not
agree with any linear operator on $\mathbb{R}^{\mathrm{ChoiceIdx}(\mathrm{coin})}$. -/
theorem movingDiskOrthantFlow_not_linear {t : ℝ} (ht : t ≠ 0) :
    ¬ ∃ L : EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx →ₗ[ℝ]
        EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx,
      ∀ ψ ∈ movingDiskOrthantManifold, movingDiskOrthantFlow t ψ = L ψ := by
  rintro ⟨L, hL⟩
  let ψ₁ := orthantMap (coinLam (4 / 5))
  let ψ₂ := orthantMap (coinLam (1 / 5))
  let ψ₃ := orthantMap (coinLam (1 / 2))
  have h1_mem : ψ₁ ∈ movingDiskOrthantManifold :=
    orthantMap_coinLam_mem_movingDiskOrthantManifold (by norm_num)
  have h2_mem : ψ₂ ∈ movingDiskOrthantManifold :=
    orthantMap_coinLam_mem_movingDiskOrthantManifold (by norm_num)
  have h3_mem : ψ₃ ∈ movingDiskOrthantManifold :=
    orthantMap_coinLam_mem_movingDiskOrthantManifold (by norm_num)
  let s : ℝ := Real.sqrt (4 / 5) + Real.sqrt (1 / 5)
  have hs_pos : 0 < s := add_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 (by norm_num))
  let κ : ℝ := Real.sqrt (1 / 2) / s
  have hψ₃_eq : ψ₃ = κ • (ψ₁ + ψ₂) := by
    ext c
    have hc : c 0 = 0 ∨ c 0 = 1 := by
      match hc0 : c 0 with
      | ⟨0, _⟩ => left; rfl
      | ⟨1, _⟩ => right; rfl
    rcases hc with h0 | h1
    · simp only [ψ₃, ψ₁, ψ₂, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, orthantMap_apply,
        coinLam_apply, h0, ↓reduceIte, κ, s]
      field_simp [hs_pos.ne']
    · simp only [ψ₃, ψ₁, ψ₂, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, orthantMap_apply,
        coinLam_apply, h1, κ, s]
      norm_num
      field_simp [hs_pos.ne']
      ring
  have hfixed3 : movingDiskOrthantFlow t ψ₃ = ψ₃ := by
    calc
      movingDiskOrthantFlow t ψ₃ = L ψ₃ := hL ψ₃ h3_mem
      _ = κ • (L ψ₁ + L ψ₂) := by rw [hψ₃_eq, map_smul, map_add]
      _ = κ • (movingDiskOrthantFlow t ψ₁ + movingDiskOrthantFlow t ψ₂) := by
        rw [← hL ψ₁ h1_mem, ← hL ψ₂ h2_mem]
      _ = κ • (ψ₁ + ψ₂) := by
        rw [movingDiskOrthantFlow_fixed_H, movingDiskOrthantFlow_fixed_T]
      _ = ψ₃ := hψ₃_eq.symm
  rw [movingDiskOrthantFlow_coinLam t (by norm_num)] at hfixed3
  have hinv := congrArg orthantMapInv hfixed3
  rw [orthantMapInv_orthantMap (coinLam_mem_probSimplex (by
      have := movingDiskHeadFlow_mapsTo t (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 5) (4 / 5) by norm_num)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩)),
    orthantMapInv_orthantMap (coinLam_mem_probSimplex (by norm_num))] at hinv
  have hcoord := congr_fun hinv coinChoice0
  simp only [coinLam_apply, coinChoice0_apply, ↓reduceIte] at hcoord
  exact movingDiskHeadFlow_half_ne_half ht hcoord

private lemma inner_coinFourFifths_sq (z : ℝ) (hz : z ∈ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) :
    ⟪orthantMap (coinLam (4 / 5)), orthantMap (coinLam z)⟫ ^ 2 =
      1 - (Real.sqrt (1 / 5) * Real.sqrt z - Real.sqrt (4 / 5) * Real.sqrt (1 - z)) ^ 2 := by
  have hin : ⟪orthantMap (coinLam (4 / 5)), orthantMap (coinLam z)⟫ =
      Real.sqrt (4 / 5) * Real.sqrt z + Real.sqrt (1 / 5) * Real.sqrt (1 - z) := by
    rw [euclidean_inner_eq, biasedCoinSetup_choice_sum]
    have hc0 : coinChoice0 0 = 0 := rfl
    have hc1 : coinChoice1 0 ≠ 0 := by decide
    simp only [orthantMap_apply, coinLam_apply, hc0, ↓reduceIte, ite_eq_right hc1]
    norm_num
  rw [hin]
  have hz0 : 0 ≤ z := by linarith [hz.1]
  have hz1 : 0 ≤ 1 - z := by linarith [hz.2]
  have h45 : Real.sqrt (4 / 5) ^ 2 = 4 / 5 := Real.sq_sqrt (by norm_num)
  have h15 : Real.sqrt (1 / 5) ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  have hsz : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz0
  have hs1z : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt hz1
  have halg : (Real.sqrt (4 / 5) * Real.sqrt z + Real.sqrt (1 / 5) * Real.sqrt (1 - z)) ^ 2 +
      (Real.sqrt (1 / 5) * Real.sqrt z - Real.sqrt (4 / 5) * Real.sqrt (1 - z)) ^ 2 = 1 := by
    calc
      _ = (Real.sqrt (4 / 5) ^ 2 + Real.sqrt (1 / 5) ^ 2) * Real.sqrt z ^ 2 +
          (Real.sqrt (1 / 5) ^ 2 + Real.sqrt (4 / 5) ^ 2) * Real.sqrt (1 - z) ^ 2 := by ring
      _ = (4 / 5 + 1 / 5) * z + (1 / 5 + 4 / 5) * (1 - z) := by rw [h45, h15, hsz, hs1z]
      _ = 1 := by ring
  linarith

private lemma inner_coinFourFifths_strictMono :
    StrictMonoOn (fun z : ℝ ↦ ⟪orthantMap (coinLam (4 / 5)), orthantMap (coinLam z)⟫)
      (Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  let g : ℝ → ℝ := fun z ↦ Real.sqrt (1 / 5) * Real.sqrt z - Real.sqrt (4 / 5) * Real.sqrt (1 - z)
  have hg_lt : g z₁ < g z₂ := by
    have hsz : Real.sqrt z₁ < Real.sqrt z₂ :=
      Real.sqrt_lt_sqrt (by linarith [hz₁.1]) hlt
    have hs1z : Real.sqrt (1 - z₂) < Real.sqrt (1 - z₁) :=
      Real.sqrt_lt_sqrt (by linarith [hz₂.2]) (by linarith)
    have h45 : 0 < Real.sqrt (4 / 5) := Real.sqrt_pos.2 (by norm_num)
    have h15 : 0 < Real.sqrt (1 / 5) := Real.sqrt_pos.2 (by norm_num)
    dsimp [g]; nlinarith
  have hg2_nonpos : g z₂ ≤ 0 := by
    have hz₂_le : z₂ / 5 ≤ (4 / 5) * (1 - z₂) := by linarith [hz₂.2]
    have hsq1 : (Real.sqrt (1 / 5) * Real.sqrt z₂) ^ 2 = z₂ / 5 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith [hz₂.1])]; ring
    have hsq2 : (Real.sqrt (4 / 5) * Real.sqrt (1 - z₂)) ^ 2 = (4 / 5) * (1 - z₂) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith [hz₂.2])]
    have hprod_nonneg : 0 ≤ Real.sqrt (1 / 5) * Real.sqrt z₂ := by positivity
    have hprod2_nonneg : 0 ≤ Real.sqrt (4 / 5) * Real.sqrt (1 - z₂) := by positivity
    nlinarith
  have hsq_gt : g z₂ ^ 2 < g z₁ ^ 2 := by
    have hg1_neg : g z₁ < 0 := lt_of_lt_of_le hg_lt hg2_nonpos
    nlinarith
  have hsq_in :
      ⟪orthantMap (coinLam (4 / 5)), orthantMap (coinLam z₁)⟫ ^ 2 <
        ⟪orthantMap (coinLam (4 / 5)), orthantMap (coinLam z₂)⟫ ^ 2 := by
    rw [inner_coinFourFifths_sq z₁ hz₁, inner_coinFourFifths_sq z₂ hz₂]
    linarith
  have hin1_nonneg : 0 ≤ ⟪orthantMap (coinLam (4 / 5)), orthantMap (coinLam z₁)⟫ := by
    rw [euclidean_inner_eq]
    exact Finset.sum_nonneg (fun c _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hin2_nonneg : 0 ≤ ⟪orthantMap (coinLam (4 / 5)), orthantMap (coinLam z₂)⟫ := by
    rw [euclidean_inner_eq]
    exact Finset.sum_nonneg (fun c _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  nlinarith

private lemma movingDiskOrthantManifold_subset_positiveUnitOrthant :
    movingDiskOrthantManifold ⊆ positiveUnitOrthant biasedCoinSetup.ChoiceIdx := by
  rintro _ ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
  apply orthantMap_mem_positiveUnitOrthant
  apply maxEntropySection_mem_probSimplex
  rw [image_probSimplex_vertexProj_binaryVertexOfChoice_eq_phiPolytope
    biasedCoinSetup biasedCoinSetup_possibleMeas_eq_empty]
  exact continuousCoinStates_subset_phiPolytope hZ

/-- **(D8), part 2 (non-preservation of inner products)**: For every $t \ne 0$, the Moving Disk
orthant transformation $G_t$ does not preserve inner products on `movingDiskOrthantManifold`. -/
theorem movingDiskOrthantFlow_not_inner_preserving {t : ℝ} (ht : t ≠ 0) :
    ¬ ∀ ψ₁ ∈ movingDiskOrthantManifold, ∀ ψ₂ ∈ movingDiskOrthantManifold,
      ⟪movingDiskOrthantFlow t ψ₁, movingDiskOrthantFlow t ψ₂⟫ = ⟪ψ₁, ψ₂⟫ := by
  intro hpres
  let ψ₁ := orthantMap (coinLam (4 / 5))
  let ψ₃ := orthantMap (coinLam (1 / 2))
  have h1_mem : ψ₁ ∈ movingDiskOrthantManifold :=
    orthantMap_coinLam_mem_movingDiskOrthantManifold (by norm_num)
  have h3_mem : ψ₃ ∈ movingDiskOrthantManifold :=
    orthantMap_coinLam_mem_movingDiskOrthantManifold (by norm_num)
  have heq := hpres ψ₁ h1_mem ψ₃ h3_mem
  rw [movingDiskOrthantFlow_fixed_H, movingDiskOrthantFlow_coinLam t (by norm_num)] at heq
  have hmaps := movingDiskHeadFlow_mapsTo t
    (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 5) (4 / 5) by norm_num)
  rcases lt_or_gt_of_ne (movingDiskHeadFlow_half_ne_half ht) with hlt | hgt
  · have := inner_coinFourFifths_strictMono hmaps (by norm_num) hlt
    linarith
  · have := inner_coinFourFifths_strictMono (by norm_num) hmaps hgt
    linarith

/-- **(D8), part 3 (non-isometry and non-unitarity)**: For every $t \ne 0$, the Moving Disk
orthant flow `movingDiskOrthantFlow t` does not preserve distances on `movingDiskOrthantManifold`,
and consequently cannot agree on `movingDiskOrthantManifold` with any linear isometry (unitary /
orthogonal operator). -/
theorem movingDiskOrthantFlow_not_isometry {t : ℝ} (ht : t ≠ 0) :
    ¬ ∀ ψ₁ ∈ movingDiskOrthantManifold, ∀ ψ₂ ∈ movingDiskOrthantManifold,
      dist (movingDiskOrthantFlow t ψ₁) (movingDiskOrthantFlow t ψ₂) = dist ψ₁ ψ₂ := by
  intro hdist
  apply movingDiskOrthantFlow_not_inner_preserving ht
  intro ψ₁ h₁ ψ₂ h₂
  have hd := hdist ψ₁ h₁ ψ₂ h₂
  have h1_orth := movingDiskOrthantManifold_subset_positiveUnitOrthant h₁
  have h2_orth := movingDiskOrthantManifold_subset_positiveUnitOrthant h₂
  have hg1_orth := movingDiskOrthantManifold_subset_positiveUnitOrthant
    (movingDiskOrthantOneParamGroup.mapsTo t h₁)
  have hg2_orth := movingDiskOrthantManifold_subset_positiveUnitOrthant
    (movingDiskOrthantOneParamGroup.mapsTo t h₂)
  have hnorm1 : ‖ψ₁‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; exact h1_orth.2
  have hnorm2 : ‖ψ₂‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; exact h2_orth.2
  have hnorm_g1 : ‖movingDiskOrthantFlow t ψ₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact hg1_orth.2
  have hnorm_g2 : ‖movingDiskOrthantFlow t ψ₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact hg2_orth.2
  have hsq : dist (movingDiskOrthantFlow t ψ₁) (movingDiskOrthantFlow t ψ₂) ^ 2 =
      dist ψ₁ ψ₂ ^ 2 := by rw [hd]
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, hnorm1, hnorm2, hnorm_g1,
    hnorm_g2] at hsq
  linarith

/-- **(D8), part 4 (non-unitarity)**: For every $t \ne 0$, no linear isometry (orthogonal / unitary
operator) on $\mathbb{R}^{\mathrm{ChoiceIdx}(\mathrm{coin})}$ agrees with
`movingDiskOrthantFlow t` on `movingDiskOrthantManifold`. -/
theorem movingDiskOrthantFlow_not_linearIsometry {t : ℝ} (ht : t ≠ 0) :
    ¬ ∃ U : EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx →ₗᵢ[ℝ]
        EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx,
      ∀ ψ ∈ movingDiskOrthantManifold, movingDiskOrthantFlow t ψ = U ψ := by
  rintro ⟨U, hU⟩
  exact movingDiskOrthantFlow_not_linear ht ⟨U.toLinearMap, hU⟩

end Papers.arxiv_2309_01928
