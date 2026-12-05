module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatjana Petek, Valery G. Romanovski,
   "Computation of Normal Forms for Systems with Many Parameters", arXiv:2305.01739,
   https://arxiv.org/abs/2305.01739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01739.AlgorithmB

/-!
# Divisor-Closure Theorem and Parallel Dependency Set for Algorithm B

This module formalizes the divisor-ideal truncation `gvfTruncLe κ` in `𝒜`, its compatibility
with Lie brackets, homological operators, and repaired Algorithm B (`algBRun`), the finite
divisor-predecessor dependency set `divisorPredSet κ`, and the divisor-closure theorem
(`pro_Pr2`).

## Main declarations

- `Papers.arxiv_2305_01739.gvfTruncLe`, `Papers.arxiv_2305_01739.gvfTruncLe_lie`,
  `Papers.arxiv_2305_01739.gvfTruncLe_algBRun`: divisor-ideal truncation keeping `μ ≤ κ` and its
  commutation with Lie brackets and `algBRun`.
- `Papers.arxiv_2305_01739.divisorPredSet`,
  `Papers.arxiv_2305_01739.coeffVec_algBRun_eq_of_agreeOn_divisorPredSet`,
  `Papers.arxiv_2305_01739.pro_Pr2`,
  `Papers.arxiv_2305_01739.coeffVec_algBRun_eq_algBRunAux_pred_of_resonant`: the
  divisor-predecessor set `\tau_\kappa`, divisor-locality theorem `pro_Pr2`, and resonant
  step-reduction theorem.
- `Papers.arxiv_2305_01739.errata_tau_kappa_index_typo_witness`: explicit witness showing how
  the `\tau_\kappa` loop index typo (`\mu_i - i ≥ 0`) omits `single 0 1` and zeroes the
  `κ`-coefficient on `LtildeEx`.

## Source correspondence

- `main.tex` (`arXiv:2305.01739v1`, Section 4):
  - Proposition `\ref{Pr2}` and divisor truncation: `gvfTruncLe`, `gvfTruncLe_lie`,
    `gvfTruncLe_algBRun`, `coeffVec_algBRun_eq_of_agreeOn_divisorPredSet`, `pro_Pr2`,
    `coeffVec_algBRun_eq_algBRunAux_pred_of_resonant`.
  - Predecessor set `\tau_\kappa`: `divisorPredSet`, `mem_divisorPredSet_iff`.

## Formalization Notes

- The dependency loop for `\tau_\kappa` (`main.tex` lines 1312--1313) contains index typos
  (`\mu_i - i ≥ 0`, `\tau_\kappa(k)`), witnessed by `errata_tau_kappa_index_typo_witness`; the
  full dependency set for the `κ`-coefficient is `{0} ∪ divisorPredSet κ ∪ {κ}` (`μ ≤ κ`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_01739

open PaperLib

/-! ### 1. Divisor-ideal truncation and Lie-algebra compatibility -/

section TruncBasics

variable {F : Type*} [Semiring F] {ℓ n : ℕ} {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}

/-- Divisor-ideal truncation of `θ : GeneralizedVectorField Ltilde F` keeping only multi-indices
`μ ≤ κ`. -/
def gvfTruncLe (κ : Fin ℓ →₀ ℕ) (θ : GeneralizedVectorField Ltilde F) :
    GeneralizedVectorField Ltilde F :=
  ⟨fun j μ ↦ @ite F (μ ≤ κ) (Classical.propDecidable _) (coeffVec θ μ j) 0⟩

@[simp] theorem coeffVec_gvfTruncLe (κ : Fin ℓ →₀ ℕ) (θ : GeneralizedVectorField Ltilde F)
    (μ : Fin ℓ →₀ ℕ) :
    coeffVec (gvfTruncLe κ θ) μ =
      @ite (Fin n → F) (μ ≤ κ) (Classical.propDecidable _) (coeffVec θ μ) 0 := by
  ext j
  change @ite F (μ ≤ κ) (Classical.propDecidable _) (coeffVec θ μ j) 0 = _
  by_cases h : μ ≤ κ
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, Pi.zero_apply]

theorem gvfTruncLe_eq_iff (κ : Fin ℓ →₀ ℕ) (θ φ : GeneralizedVectorField Ltilde F) :
    gvfTruncLe κ θ = gvfTruncLe κ φ ↔ ∀ μ ≤ κ, coeffVec θ μ = coeffVec φ μ := by
  rw [ext_coeffVec_iff]
  refine ⟨fun h μ hμ ↦ ?_, fun h μ ↦ ?_⟩
  · have hμ' := h μ
    rwa [coeffVec_gvfTruncLe, coeffVec_gvfTruncLe, ite_eq_left hμ, ite_eq_left hμ] at hμ'
  · rw [coeffVec_gvfTruncLe, coeffVec_gvfTruncLe]
    by_cases hμ : μ ≤ κ
    · rw [ite_eq_left hμ, ite_eq_left hμ, h μ hμ]
    · rw [ite_eq_right hμ, ite_eq_right hμ]

@[simp] theorem gvfTruncLe_idem (κ : Fin ℓ →₀ ℕ) (θ : GeneralizedVectorField Ltilde F) :
    gvfTruncLe κ (gvfTruncLe κ θ) = gvfTruncLe κ θ :=
  (gvfTruncLe_eq_iff κ _ _).mpr fun μ hμ ↦ by rw [coeffVec_gvfTruncLe, ite_eq_left hμ]

@[simp] theorem gvfTruncLe_zero (κ : Fin ℓ →₀ ℕ) :
    gvfTruncLe κ (0 : GeneralizedVectorField Ltilde F) = 0 := by
  refine ext_coeffVec fun μ ↦ ?_
  rw [coeffVec_gvfTruncLe, coeffVec_zero]
  split_ifs <;> rfl

theorem gvfTruncLe_add (κ : Fin ℓ →₀ ℕ) (θ φ : GeneralizedVectorField Ltilde F) :
    gvfTruncLe κ (θ + φ) = gvfTruncLe κ θ + gvfTruncLe κ φ := by
  refine ext_coeffVec fun μ ↦ ?_
  rw [coeffVec_gvfTruncLe, coeffVec_add, coeffVec_add, coeffVec_gvfTruncLe, coeffVec_gvfTruncLe]
  by_cases h : μ ≤ κ
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]

theorem gvfTruncLe_smul (κ : Fin ℓ →₀ ℕ) (c : F) (θ : GeneralizedVectorField Ltilde F) :
    gvfTruncLe κ (c • θ) = c • gvfTruncLe κ θ := by
  refine ext_coeffVec fun μ ↦ ?_
  rw [coeffVec_gvfTruncLe, coeffVec_smul, coeffVec_smul, coeffVec_gvfTruncLe]
  by_cases h : μ ≤ κ
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, smul_zero]

end TruncBasics

section TruncRing

variable {F : Type*} [CommRing F] {ℓ n : ℕ} {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}

theorem gvfTruncLe_sub (κ : Fin ℓ →₀ ℕ) (θ φ : GeneralizedVectorField Ltilde F) :
    gvfTruncLe κ (θ - φ) = gvfTruncLe κ θ - gvfTruncLe κ φ := by
  refine ext_coeffVec fun μ ↦ ?_
  rw [coeffVec_gvfTruncLe, coeffVec_sub, coeffVec_sub, coeffVec_gvfTruncLe, coeffVec_gvfTruncLe]
  by_cases h : μ ≤ κ
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_zero]

theorem gvfTruncLe_sum {ι : Type*} (κ : Fin ℓ →₀ ℕ) (s : Finset ι)
    (f : ι → GeneralizedVectorField Ltilde F) :
    gvfTruncLe κ (∑ i ∈ s, f i) = ∑ i ∈ s, gvfTruncLe κ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gvfTruncLe_add, ih]

/-- Divisor-closure of the Lie bracket in `𝒜`: for every `μ ≤ κ`, `⁅gvfTruncLe κ θ, gvfTruncLe κ φ⁆`
has the exact same `μ`-coefficient as `⁅θ, φ⁆`. -/
theorem gvfTruncLe_lie (κ : Fin ℓ →₀ ℕ) (θ φ : GeneralizedVectorField Ltilde F)
    {μ : Fin ℓ →₀ ℕ} (hμ : μ ≤ κ) :
    coeffVec ⁅gvfTruncLe κ θ, gvfTruncLe κ φ⁆ μ = coeffVec ⁅θ, φ⁆ μ := by
  rw [coeffVec_lie, coeffVec_lie]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hab
  have ha : ab.1 ≤ κ := le_trans (by rw [← hsum]; exact le_self_add) hμ
  have hb : ab.2 ≤ κ := le_trans (by rw [← hsum]; exact le_add_self) hμ
  rw [coeffVec_gvfTruncLe, coeffVec_gvfTruncLe, ite_eq_left ha, ite_eq_left hb]

theorem gvfTruncLe_lie_eq (κ : Fin ℓ →₀ ℕ) (θ φ : GeneralizedVectorField Ltilde F) :
    gvfTruncLe κ ⁅gvfTruncLe κ θ, gvfTruncLe κ φ⁆ = gvfTruncLe κ ⁅θ, φ⁆ :=
  (gvfTruncLe_eq_iff κ _ _).mpr fun _ hμ ↦ gvfTruncLe_lie κ θ φ hμ

theorem gvfTruncLe_lie_congr {κ : Fin ℓ →₀ ℕ} {θ₁ θ₂ φ₁ φ₂ : GeneralizedVectorField Ltilde F}
    (hθ : gvfTruncLe κ θ₁ = gvfTruncLe κ θ₂) (hφ : gvfTruncLe κ φ₁ = gvfTruncLe κ φ₂) :
    gvfTruncLe κ ⁅θ₁, φ₁⁆ = gvfTruncLe κ ⁅θ₂, φ₂⁆ := by
  rw [← gvfTruncLe_lie_eq κ θ₁ φ₁, hθ, hφ, gvfTruncLe_lie_eq κ θ₂ φ₂]

theorem gvfTruncLe_iterate_ad_congr {κ : Fin ℓ →₀ ℕ}
    {b₁ b₂ f₁ f₂ : GeneralizedVectorField Ltilde F}
    (hb : gvfTruncLe κ b₁ = gvfTruncLe κ b₂) (hf : gvfTruncLe κ f₁ = gvfTruncLe κ f₂) (i : ℕ) :
    gvfTruncLe κ (((LieAlgebra.ad F (GeneralizedVectorField Ltilde F) b₁)^[i]) f₁) =
      gvfTruncLe κ (((LieAlgebra.ad F (GeneralizedVectorField Ltilde F) b₂)^[i]) f₂) := by
  induction i with
  | zero => simpa using hf
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', LieAlgebra.ad_apply,
      LieAlgebra.ad_apply]
    exact gvfTruncLe_lie_congr hb ih

theorem gvfTruncLe_gvfLevelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) (κ : Fin ℓ →₀ ℕ)
    (θ : GeneralizedVectorField Ltilde F) :
    gvfTruncLe κ (gvfLevelProj Ltilde s θ) = gvfLevelProj Ltilde s (gvfTruncLe κ θ) := by
  refine ext_coeffVec fun μ ↦ ?_
  rw [coeffVec_gvfTruncLe, coeffVec_gvfLevelProj, coeffVec_gvfLevelProj, coeffVec_gvfTruncLe]
  by_cases h1 : μ ≤ κ <;> by_cases h2 : μ.degree = s
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h2, ite_eq_left h1]
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1]
  · rw [ite_eq_right h1, ite_eq_right h2]

end TruncRing

/-! ### 2. Compatibility with homological steps and Algorithm B -/

section TruncField

variable {K : Type*} [Field K] {ℓ n : ℕ}

theorem gvfTruncLe_gvfHomolStepGen (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ)
    (κ : Fin ℓ →₀ ℕ) (α : GeneralizedVectorField Ltilde K) :
    gvfTruncLe κ (gvfHomolStepGen Ltilde lam s (gvfTruncLe κ α)) =
      gvfTruncLe κ (gvfHomolStepGen Ltilde lam s α) := by
  refine (gvfTruncLe_eq_iff κ _ _).mpr fun μ hμ ↦ ?_
  rw [coeffVec_gvfHomolStepGen, coeffVec_gvfHomolStepGen]
  by_cases hc : μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ
  · rw [ite_eq_left hc, ite_eq_left hc, coeffVec_gvfTruncLe, ite_eq_left hμ]
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem gvfTruncLe_gvfHomolStepRes (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ)
    (κ : Fin ℓ →₀ ℕ) (α : GeneralizedVectorField Ltilde K) :
    gvfTruncLe κ (gvfHomolStepRes Ltilde lam s (gvfTruncLe κ α)) =
      gvfTruncLe κ (gvfHomolStepRes Ltilde lam s α) := by
  refine (gvfTruncLe_eq_iff κ _ _).mpr fun μ hμ ↦ ?_
  rw [coeffVec_gvfHomolStepRes, coeffVec_gvfHomolStepRes]
  by_cases hc : μ.degree = s ∧ IsParamResonant Ltilde lam μ
  · rw [ite_eq_left hc, ite_eq_left hc, coeffVec_gvfTruncLe, ite_eq_left hμ]
  · rw [ite_eq_right hc, ite_eq_right hc]

end TruncField

section TruncAlgB

variable {K : Type*} [Field K] [CharZero K] {ℓ n : ℕ}

omit [CharZero K] in
private lemma gvfTruncLe_gvfHomolStepGen_congr (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (s : ℕ) {κ : Fin ℓ →₀ ℕ} {α β : GeneralizedVectorField Ltilde K}
    (h : gvfTruncLe κ α = gvfTruncLe κ β) :
    gvfTruncLe κ (gvfHomolStepGen Ltilde lam s α) =
      gvfTruncLe κ (gvfHomolStepGen Ltilde lam s β) := by
  rw [← gvfTruncLe_gvfHomolStepGen Ltilde lam s κ α, h,
    gvfTruncLe_gvfHomolStepGen Ltilde lam s κ β]

omit [CharZero K] in
private lemma gvfTruncLe_gvfLevelProj_congr (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ)
    {κ : Fin ℓ →₀ ℕ} {α β : GeneralizedVectorField Ltilde K}
    (h : gvfTruncLe κ α = gvfTruncLe κ β) :
    gvfTruncLe κ (gvfLevelProj Ltilde s α) = gvfTruncLe κ (gvfLevelProj Ltilde s β) := by
  rw [gvfTruncLe_gvfLevelProj, h, ← gvfTruncLe_gvfLevelProj]

theorem gvfTruncLe_algBLevelTerm_congr (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s r : ℕ) {κ : Fin ℓ →₀ ℕ} {α β : GeneralizedVectorField Ltilde K}
    (h : gvfTruncLe κ α = gvfTruncLe κ β) :
    gvfTruncLe κ (algBLevelTerm Ltilde lam s α r) =
      gvfTruncLe κ (algBLevelTerm Ltilde lam s β r) := by
  rw [algBLevelTerm_def, algBLevelTerm_def, gvfTruncLe_sum, gvfTruncLe_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gvfTruncLe_sum, gvfTruncLe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [gvfTruncLe_smul, gvfTruncLe_smul]
    congr 1
    exact gvfTruncLe_iterate_ad_congr (gvfTruncLe_gvfHomolStepGen_congr Ltilde lam s h)
      (gvfTruncLe_gvfLevelProj_congr Ltilde k h) i
  · rfl

theorem gvfTruncLe_algBLevelTerm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s r : ℕ) (κ : Fin ℓ →₀ ℕ) (α : GeneralizedVectorField Ltilde K) :
    gvfTruncLe κ (algBLevelTerm Ltilde lam s (gvfTruncLe κ α) r) =
      gvfTruncLe κ (algBLevelTerm Ltilde lam s α r) :=
  gvfTruncLe_algBLevelTerm_congr Ltilde lam s r (gvfTruncLe_idem κ α)

theorem gvfTruncLe_algBStep_congr (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m s : ℕ) {κ : Fin ℓ →₀ ℕ} {α β : GeneralizedVectorField Ltilde K}
    (h : gvfTruncLe κ α = gvfTruncLe κ β) :
    gvfTruncLe κ (algBStep Ltilde lam m s α) = gvfTruncLe κ (algBStep Ltilde lam m s β) := by
  rw [algBStep_def, algBStep_def, gvfTruncLe_sum, gvfTruncLe_sum]
  exact Finset.sum_congr rfl fun r _ ↦ gvfTruncLe_algBLevelTerm_congr Ltilde lam s r h

theorem gvfTruncLe_algBStep (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m s : ℕ) (κ : Fin ℓ →₀ ℕ) (α : GeneralizedVectorField Ltilde K) :
    gvfTruncLe κ (algBStep Ltilde lam m s (gvfTruncLe κ α)) =
      gvfTruncLe κ (algBStep Ltilde lam m s α) :=
  gvfTruncLe_algBStep_congr Ltilde lam m s (gvfTruncLe_idem κ α)

theorem gvfTruncLe_algBRunAux_congr (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m k : ℕ) {κ : Fin ℓ →₀ ℕ} {α β : GeneralizedVectorField Ltilde K}
    (h : gvfTruncLe κ α = gvfTruncLe κ β) :
    gvfTruncLe κ (algBRunAux Ltilde lam m k α) = gvfTruncLe κ (algBRunAux Ltilde lam m k β) := by
  induction k with
  | zero =>
    rw [algBRunAux_zero, algBRunAux_zero, gvfTruncLe_sum, gvfTruncLe_sum]
    exact Finset.sum_congr rfl fun r _ ↦ gvfTruncLe_gvfLevelProj_congr Ltilde r h
  | succ k ih =>
    rw [algBRunAux_succ, algBRunAux_succ]
    exact gvfTruncLe_algBStep_congr Ltilde lam m (k + 1) ih

theorem gvfTruncLe_algBRun_congr (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m : ℕ) {κ : Fin ℓ →₀ ℕ} {α β : GeneralizedVectorField Ltilde K}
    (h : gvfTruncLe κ α = gvfTruncLe κ β) :
    gvfTruncLe κ (algBRun Ltilde lam m α) = gvfTruncLe κ (algBRun Ltilde lam m β) := by
  rw [algBRun_def, algBRun_def]
  exact gvfTruncLe_algBRunAux_congr Ltilde lam m m h

theorem gvfTruncLe_algBRun (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m : ℕ) (κ : Fin ℓ →₀ ℕ) (α : GeneralizedVectorField Ltilde K) :
    gvfTruncLe κ (algBRun Ltilde lam m (gvfTruncLe κ α)) =
      gvfTruncLe κ (algBRun Ltilde lam m α) :=
  gvfTruncLe_algBRun_congr Ltilde lam m (gvfTruncLe_idem κ α)

theorem coeffVec_algBRun_gvfTruncLe (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m : ℕ) (κ : Fin ℓ →₀ ℕ) (α : GeneralizedVectorField Ltilde K)
    {μ : Fin ℓ →₀ ℕ} (hμ : μ ≤ κ) :
    coeffVec (algBRun Ltilde lam m (gvfTruncLe κ α)) μ =
      coeffVec (algBRun Ltilde lam m α) μ :=
  (gvfTruncLe_eq_iff κ _ _).mp (gvfTruncLe_algBRun Ltilde lam m κ α) μ hμ

theorem coeffVec_algBRun_kappa_gvfTruncLe (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m : ℕ) (κ : Fin ℓ →₀ ℕ) (α : GeneralizedVectorField Ltilde K) :
    coeffVec (algBRun Ltilde lam m (gvfTruncLe κ α)) κ =
      coeffVec (algBRun Ltilde lam m α) κ :=
  coeffVec_algBRun_gvfTruncLe Ltilde lam m κ α le_rfl

end TruncAlgB

/-! ### 3. Divisor-predecessor dependency set and `pro_Pr2` -/

section DivisorPredSet

variable {ℓ n : ℕ}

/-- The parallelizable divisor-predecessor set `\tau_\kappa = \{\mu \le \kappa \mid 1 \le |\mu| <
|\kappa|\}` of parameter multi-indices strictly between `0` and `κ` in `≤`. -/
def divisorPredSet (κ : Fin ℓ →₀ ℕ) : Finset (Fin ℓ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := Fin ℓ) κ.degree).toFinset.filter
    (fun μ ↦ μ ≤ κ ∧ 1 ≤ μ.degree ∧ μ.degree < κ.degree)

private lemma degree_le_of_le {μ κ : Fin ℓ →₀ ℕ} (h : μ ≤ κ) : μ.degree ≤ κ.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  exact Finset.sum_le_sum fun q _ ↦ (Finsupp.le_def).mp h q

private lemma eq_of_le_of_degree_eq {μ κ : Fin ℓ →₀ ℕ} (h : μ ≤ κ) (hdeg : μ.degree = κ.degree) :
    μ = κ := by
  have hle : ∀ q : Fin ℓ, μ q ≤ κ q := (Finsupp.le_def).mp h
  have hsum : ∑ q : Fin ℓ, (κ q - μ q) = 0 := by
    have hadd : ∑ q : Fin ℓ, μ q + ∑ q : Fin ℓ, (κ q - μ q) = ∑ q : Fin ℓ, κ q := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ Nat.add_sub_cancel' (hle q)
    rw [← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum, hdeg] at hadd
    omega
  rw [Finset.sum_eq_zero_iff] at hsum
  exact Finsupp.ext fun q ↦ Nat.le_antisymm (hle q) (by have := hsum q (Finset.mem_univ q); omega)

@[simp, grind =] theorem mem_divisorPredSet_iff {κ μ : Fin ℓ →₀ ℕ} :
    μ ∈ divisorPredSet κ ↔ μ ≤ κ ∧ 1 ≤ μ.degree ∧ μ.degree < κ.degree := by
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun ⟨hle, h1, hlt⟩ ↦ Finset.mem_filter.mpr ?_⟩
  exact ⟨(Finsupp.finite_of_degree_le (σ := Fin ℓ) κ.degree).mem_toFinset.mpr
    (le_of_lt hlt), hle, h1, hlt⟩

theorem gvfTruncLe_eq_of_agreeOn_divisorPredSet {F : Type*} [Semiring F]
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {κ : Fin ℓ →₀ ℕ}
    {α β : GeneralizedVectorField Ltilde F}
    (h0 : coeffVec α 0 = coeffVec β 0)
    (hτ : ∀ μ ∈ divisorPredSet κ, coeffVec α μ = coeffVec β μ)
    (hκ : coeffVec α κ = coeffVec β κ) :
    gvfTruncLe κ α = gvfTruncLe κ β := by
  rw [gvfTruncLe_eq_iff]
  intro μ hμ
  have hle := degree_le_of_le hμ
  rcases Nat.eq_zero_or_pos μ.degree with hdeg0 | hdeg1
  · rw [(Finsupp.degree_eq_zero_iff μ).mp hdeg0]; exact h0
  · rcases lt_or_eq_of_le hle with hlt | heq
    · exact hτ μ (mem_divisorPredSet_iff.mpr ⟨hμ, hdeg1, hlt⟩)
    · rw [eq_of_le_of_degree_eq hμ heq]; exact hκ

/-- Divisor-closure theorem for repaired Algorithm B: if `α` and `β` agree at `0`, on
`divisorPredSet κ`, and at `κ`, then `algBRun Ltilde lam m α` and `algBRun Ltilde lam m β` have
identical `κ`-coefficients (and identical `μ`-coefficients for all `μ ≤ κ`). -/
theorem coeffVec_algBRun_eq_of_agreeOn_divisorPredSet {K : Type*} [Field K] [CharZero K]
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m : ℕ) (κ : Fin ℓ →₀ ℕ)
    {α β : GeneralizedVectorField Ltilde K}
    (h0 : coeffVec α 0 = coeffVec β 0)
    (hτ : ∀ μ ∈ divisorPredSet κ, coeffVec α μ = coeffVec β μ)
    (hκ : coeffVec α κ = coeffVec β κ) :
    coeffVec (algBRun Ltilde lam m α) κ = coeffVec (algBRun Ltilde lam m β) κ :=
  (gvfTruncLe_eq_iff κ _ _).mp
    (gvfTruncLe_algBRun_congr Ltilde lam m (gvfTruncLe_eq_of_agreeOn_divisorPredSet h0 hτ hκ))
    κ le_rfl

/-- Divisor-locality theorem (`\ref{Pr2}` generalized to arbitrary `κ`): the `κ`-coefficient
of `algBRun Ltilde lam m α` depends only on the coefficients `coeffVec α μ` for divisor
multi-indices `μ ≤ κ`. -/
theorem pro_Pr2 {K : Type*} [Field K] [CharZero K] (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (m : ℕ) (κ : Fin ℓ →₀ ℕ) {α β : GeneralizedVectorField Ltilde K}
    (h : ∀ μ ≤ κ, coeffVec α μ = coeffVec β μ) :
    coeffVec (algBRun Ltilde lam m α) κ = coeffVec (algBRun Ltilde lam m β) κ :=
  (gvfTruncLe_eq_iff κ _ _).mp
    (gvfTruncLe_algBRun_congr Ltilde lam m ((gvfTruncLe_eq_iff κ α β).mpr h)) κ le_rfl

private lemma gvfLevelProj_algBStep_of_lt {K : Type*} [Field K] [CharZero K]
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) {m r s : ℕ}
    (hrm : r ≤ m) (hrs : r < s) (θ : GeneralizedVectorField Ltilde K) :
    gvfLevelProj Ltilde r (algBStep Ltilde lam m s θ) = gvfLevelProj Ltilde r θ := by
  have hs1 : 1 ≤ s := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le r) hrs)
  have hb1 : gvfHomolStepGen Ltilde lam s θ ∈ gvfLevelGeSubmodule (F := K) Ltilde 1 :=
    gvfLevelGeSubmodule_antitone Ltilde hs1
      (gvfLevelSubmodule_le_gvfLevelGeSubmodule Ltilde s
        (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam s θ))
  rw [gvfLevelProj_algBStep_of_le Ltilde lam hrm s θ]
  have hexp : algBLevelTerm Ltilde lam s θ r =
      gvfLevelProj Ltilde r (gvfExpAd (gvfHomolStepGen Ltilde lam s θ) θ hb1) := by
    rw [gvfLevelProj_gvfExpAd Ltilde _ θ hb1
      (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam s θ) r]
    rfl
  rw [hexp]
  exact gvfLevelProj_gvfExpAd_of_lt Ltilde _ θ hb1
    (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam s θ) hrs

private lemma coeffVec_algBStep_of_resonant {K : Type*} [Field K] [CharZero K]
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) {m : ℕ} {κ : Fin ℓ →₀ ℕ}
    (hres : IsParamResonant Ltilde lam κ) (h1 : 1 ≤ κ.degree) (hm : κ.degree ≤ m)
    (θ : GeneralizedVectorField Ltilde K) :
    coeffVec (algBStep Ltilde lam m κ.degree θ) κ = coeffVec θ κ := by
  set s := κ.degree
  have hb1 : gvfHomolStepGen Ltilde lam s θ ∈ gvfLevelGeSubmodule (F := K) Ltilde 1 :=
    gvfLevelGeSubmodule_antitone Ltilde h1
      (gvfLevelSubmodule_le_gvfLevelGeSubmodule Ltilde s
        (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam s θ))
  have hproj : gvfLevelProj Ltilde s (algBStep Ltilde lam m s θ) =
      gvfLevelProj Ltilde s θ + ⁅gvfHomolStepGen Ltilde lam s θ, gvfLevelProj Ltilde 0 θ⁆ := by
    rw [gvfLevelProj_algBStep_of_le Ltilde lam hm s θ]
    have hexp : algBLevelTerm Ltilde lam s θ s =
        gvfLevelProj Ltilde s (gvfExpAd (gvfHomolStepGen Ltilde lam s θ) θ hb1) := by
      rw [gvfLevelProj_gvfExpAd Ltilde _ θ hb1
        (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam s θ) s]
      rfl
    rw [hexp]
    exact gvfLevelProj_gvfExpAd_self Ltilde h1 _ θ hb1
      (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam s θ)
  have hlie : coeffVec ⁅gvfHomolStepGen Ltilde lam s θ, gvfLevelProj Ltilde 0 θ⁆ κ = 0 := by
    rw [coeffVec_lie]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    by_cases hb0 : ab.2 = 0
    · have haκ : ab.1 = κ := by simpa [hb0] using hsum
      rw [haκ, coeffVec_gvfHomolStepGen, ite_eq_right fun h ↦ h.2 hres,
        bracketCoeffVec_zero_left]
    · have hbdeg : ab.2.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff ab.2).mp hb0
      rw [coeffVec_gvfLevelProj, ite_eq_right hbdeg, bracketCoeffVec_zero_right]
  have hc := congrArg (fun w : GeneralizedVectorField Ltilde K ↦ coeffVec w κ) hproj
  rw [coeffVec_gvfLevelProj, ite_eq_left rfl, coeffVec_add, coeffVec_gvfLevelProj,
    ite_eq_left rfl, hlie, add_zero] at hc
  exact hc

/-- For a resonant multi-index `κ` with `1 ≤ κ.degree ≤ m`, the `κ`-coefficient of
`algBRun Ltilde lam m α` is already determined after step `κ.degree - 1` on the
divisor-truncated field `gvfTruncLe κ α`, because step `κ.degree` preserves resonant
`κ`-coefficients and later steps `s > κ.degree` preserve levels `< s`. -/
theorem coeffVec_algBRun_eq_algBRunAux_pred_of_resonant
    {K : Type*} [Field K] [CharZero K] (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (m : ℕ) (κ : Fin ℓ →₀ ℕ) (α : GeneralizedVectorField Ltilde K)
    (hres : IsParamResonant Ltilde lam κ) (h1 : 1 ≤ κ.degree) (hm : κ.degree ≤ m) :
    coeffVec (algBRun Ltilde lam m α) κ =
      coeffVec (algBRunAux Ltilde lam m (κ.degree - 1) (gvfTruncLe κ α)) κ := by
  have htail : ∀ d : ℕ,
      coeffVec (algBRunAux Ltilde lam m ((κ.degree - 1) + d) (gvfTruncLe κ α)) κ =
        coeffVec (algBRunAux Ltilde lam m (κ.degree - 1) (gvfTruncLe κ α)) κ := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← add_assoc, algBRunAux_succ]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [add_zero, Nat.sub_add_cancel h1]
        exact (coeffVec_algBStep_of_resonant Ltilde lam hres h1 hm _).trans ih
      · have hlt : κ.degree < (κ.degree - 1) + d + 1 := by omega
        have hc := congrArg (fun w : GeneralizedVectorField Ltilde K ↦ coeffVec w κ)
          (gvfLevelProj_algBStep_of_lt Ltilde lam hm hlt
            (algBRunAux Ltilde lam m ((κ.degree - 1) + d) (gvfTruncLe κ α)))
        rw [coeffVec_gvfLevelProj, coeffVec_gvfLevelProj, ite_eq_left rfl,
          ite_eq_left rfl] at hc
        exact hc.trans ih
  have hm_eq : (κ.degree - 1) + (m - (κ.degree - 1)) = m := by omega
  rw [← coeffVec_algBRun_kappa_gvfTruncLe, algBRun_def]
  have hstep := htail (m - (κ.degree - 1))
  rwa [hm_eq] at hstep

private lemma iterate_ad_zero_coord_of_zero_coord {K : Type*} [CommRing K]
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (q : Fin ℓ) {b f : GeneralizedVectorField Ltilde K}
    (hb : ∀ μ : Fin ℓ →₀ ℕ, μ q ≠ 0 → coeffVec b μ = 0)
    (hf : ∀ μ : Fin ℓ →₀ ℕ, μ q ≠ 0 → coeffVec f μ = 0) (i : ℕ) :
    ∀ μ : Fin ℓ →₀ ℕ, μ q ≠ 0 →
      coeffVec (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) f) μ = 0 := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    intro μ hμ
    rw [Function.iterate_succ_apply', LieAlgebra.ad_apply, coeffVec_lie]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum := congrArg (fun g : Fin ℓ →₀ ℕ ↦ g q) (Finset.mem_antidiagonal.mp hab)
    rw [Finsupp.add_apply] at hsum
    by_cases ha : ab.1 q = 0
    · have hbq : ab.2 q ≠ 0 := by omega
      rw [ih ab.2 hbq, bracketCoeffVec_zero_right]
    · rw [hb ab.1 ha, bracketCoeffVec_zero_left]

private lemma algBRun_zero_coord_of_zero_coord {K : Type*} [Field K] [CharZero K]
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (lam : Fin n → K) (m : ℕ) (q : Fin ℓ)
    {α : GeneralizedVectorField Ltilde K} (hα : ∀ μ : Fin ℓ →₀ ℕ, μ q ≠ 0 → coeffVec α μ = 0) :
    ∀ μ : Fin ℓ →₀ ℕ, μ q ≠ 0 → coeffVec (algBRun Ltilde lam m α) μ = 0 := by
  have hstep : ∀ (s : ℕ) {θ : GeneralizedVectorField Ltilde K},
      (∀ μ : Fin ℓ →₀ ℕ, μ q ≠ 0 → coeffVec θ μ = 0) →
      ∀ μ : Fin ℓ →₀ ℕ, μ q ≠ 0 → coeffVec (algBStep Ltilde lam m s θ) μ = 0 := by
    intro s θ hθ μ hμ
    have hproj : ∀ k (ν : Fin ℓ →₀ ℕ), ν q ≠ 0 → coeffVec (gvfLevelProj Ltilde k θ) ν = 0 := by
      intro k ν hν; rw [coeffVec_gvfLevelProj]; split_ifs <;> [exact hθ ν hν; rfl]
    have hgen : ∀ ν : Fin ℓ →₀ ℕ, ν q ≠ 0 → coeffVec (gvfHomolStepGen Ltilde lam s θ) ν = 0 := by
      intro ν hν; rw [coeffVec_gvfHomolStepGen]; split_ifs <;> [simp [hθ ν hν]; rfl]
    rw [algBStep_def, coeffVec_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [algBLevelTerm_def, coeffVec_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [coeffVec_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs
    · rw [coeffVec_smul, iterate_ad_zero_coord_of_zero_coord q hgen (hproj k) i μ hμ, smul_zero]
    · exact coeffVec_zero μ
  have haux : ∀ k (μ : Fin ℓ →₀ ℕ), μ q ≠ 0 →
      coeffVec (algBRunAux Ltilde lam m k α) μ = 0 := by
    intro k
    induction k with
    | zero =>
      intro μ hμ
      rw [algBRunAux_zero, coeffVec_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [coeffVec_gvfLevelProj]; split_ifs <;> [exact hα μ hμ; rfl]
    | succ k ih => exact hstep (k + 1) ih
  rw [algBRun_def]
  exact haux m

/-- Errata witness for the `\tau_\kappa` predecessor-loop index typo (`main.tex` lines
1312--1313): on `LtildeEx`, `lamEx = ![1, -1]`, and `κ = single 0 1 + single 1 1`, the true
predecessor `single 0 1` lies in `divisorPredSet κ`, is missed by the printed test
`μ_i - i ≥ 0` (`i.1 + 1 ≤ κ i`) because `1 + 1 > κ 1 = 1`, and omitting `single 0 1` from
`αEx` changes `coeffVec (algBRun LtildeEx lamEx 2 ·) κ` from `![-1, 0]` to `0`. -/
theorem errata_tau_kappa_index_typo_witness :
    let lamEx : Fin 2 → ℚ := ![1, -1]
    let αEx := gvfParamSystem (F := ℚ) eqIdxEx LtildeEx lamEx
    let κ : Fin 6 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let e0 : Fin 6 →₀ ℕ := Finsupp.single 0 1
    let αOmit := αEx - monomial e0 (coeffVec αEx e0)
    e0 ∈ divisorPredSet κ ∧
      (¬ ∃ i : Fin 6, i.1 + 1 ≤ κ i ∧ κ - Finsupp.single i 1 = e0) ∧
      coeffVec (algBRun LtildeEx lamEx 2 αOmit) κ = 0 ∧
      coeffVec (algBRun LtildeEx lamEx 2 αOmit) κ ≠
        coeffVec (algBRun LtildeEx lamEx 2 αEx) κ := by
  intro lamEx αEx κ e0 αOmit
  have he0_mem : e0 ∈ divisorPredSet κ := by
    rw [mem_divisorPredSet_iff]
    refine ⟨le_self_add, by simp [e0], by simp [e0, κ]⟩
  have hnot_idx : ¬ ∃ i : Fin 6, i.1 + 1 ≤ κ i ∧ κ - Finsupp.single i 1 = e0 := by
    rintro ⟨i, hi_le, hi_eq⟩
    have h1 := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 1) hi_eq
    have hκ1 : κ 1 = 1 := by simp [κ]
    have he01 : e0 1 = 0 := by simp [e0]
    rw [Finsupp.tsub_apply, hκ1, he01] at h1
    have hi1 : i = 1 := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at h1
      simp at h1
    subst hi1
    simp [κ] at hi_le
  have htrunc_zero : ∀ μ : Fin 6 →₀ ℕ, μ 0 ≠ 0 → coeffVec (gvfTruncLe κ αOmit) μ = 0 := by
    intro μ hμ0
    rw [coeffVec_gvfTruncLe]
    split_ifs with hle
    · have hle_0 : μ 0 ≤ 1 := by simpa [κ] using (Finsupp.le_def.mp hle) 0
      have hle_1 : μ 1 ≤ 1 := by simpa [κ] using (Finsupp.le_def.mp hle) 1
      have hμ0_eq : μ 0 = 1 := by omega
      have hq_ge : ∀ q : Fin 6, q ≠ 0 → q ≠ 1 → μ q = 0 := fun q hq0 hq1 ↦ by
        have h : μ q ≤ κ q := (Finsupp.le_def.mp hle) q
        have hκq : κ q = 0 := by simp [κ, hq0, hq1]
        omega
      rcases Nat.eq_zero_or_pos (μ 1) with hμ1 | hμ1
      · have hμe0 : μ = e0 := Finsupp.ext fun q ↦ by
          by_cases h0 : q = 0
          · subst h0; simp [e0, hμ0_eq]
          · by_cases h1 : q = 1
            · subst h1; simp [e0, hμ1]
            · rw [hq_ge q h0 h1]
              simp [e0, Ne.symm h0]
        subst hμe0
        simp [αOmit]
      · have hμ1_eq : μ 1 = 1 := by omega
        have hμκ : μ = κ := Finsupp.ext fun q ↦ by
          by_cases h0 : q = 0
          · subst h0; simp [κ, hμ0_eq]
          · by_cases h1 : q = 1
            · subst h1; simp [κ, hμ1_eq]
            · rw [hq_ge q h0 h1]
              simp [κ, Ne.symm h0, Ne.symm h1]
        subst hμκ
        have hdeg2 : κ.degree = 2 := by simp [κ]
        have hc_α : coeffVec αEx κ = 0 := by
          have hproj := congrArg (fun w : GeneralizedVectorField LtildeEx ℚ ↦ coeffVec w κ)
            (gvfLevelProj_gvfParamSystem_of_two_le eqIdxEx LtildeEx lamEx (by decide : 2 ≤ 2))
          rwa [coeffVec_gvfLevelProj, ite_eq_left hdeg2, coeffVec_zero] at hproj
        have hne : κ ≠ e0 := fun h ↦ by
          have := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 1) h; simp [κ, e0] at this
        simp [αOmit, hc_α, hne]
    · rfl
  have hκ_zero : coeffVec (algBRun LtildeEx lamEx 2 αOmit) κ = 0 := by
    rw [← coeffVec_algBRun_kappa_gvfTruncLe]
    exact algBRun_zero_coord_of_zero_coord lamEx 2 0 htrunc_zero κ (by simp [κ])
  have hκ_ex : coeffVec (algBRun LtildeEx lamEx 2 αEx) κ = ![-1, 0] :=
    errata_algB_printed_step_counterexample.2.1
  refine ⟨he0_mem, hnot_idx, hκ_zero, fun h ↦ ?_⟩
  rw [hκ_zero, hκ_ex] at h
  exact absurd (congrFun h 0) (by decide)

end DivisorPredSet

end Papers.arxiv_2305_01739
