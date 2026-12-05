/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05470.ContractionMatrix
public import Papers.arxiv_2312_05470.Counterexamples
public import Papers.arxiv_2312_05470.OptimalTime
public import Papers.arxiv_2312_05470.OptimalTimeOptimality
public import Papers.arxiv_2312_05470.RateConstantMatrix
public import Papers.arxiv_2312_05470.SimplexProjection
public import Papers.arxiv_2312_05470.WeightedNorms
public import Papers.arxiv_2312_05470.WeightedSpace
public import Papers.arxiv_2312_05470.WeightedSpectrum

/-!
# Error Analysis of the Rate Constant Matrix Contraction Method

Formalizes Section 4 of Iwata, Oki, Sakaue (`arXiv:2312.05470`):
the relative `π`-weighted error `Err_{S,t}(p)` and uniform vertex expectation (`def:err`),
the uniform error bound (`lem:error-uniform-bound`), eigenbasis error expansions
(`lem:error-expand`), eigenvector difference bounds (`lem:bound-on-V-minus-exp-u`), fast/slow
eigenvector norm bounds for Types A and B (`lem:bound-on-Vu`, `lem:bound-u-v-delta`, commutator
estimates, and repaired Laplacian quadratic form `lem:laplacian-quadratic`), the main error
theorem (`thm:error-main`), and the optimal reference time corollary (`eq:minimize-error-problem`,
`def:t`).

## Main declarations

* **Error metric and uniform vertex expectation (`§4.1`, `def:err`)**: `rcmcError`,
  `rcmcError_typeA_eq`, `rcmcError_le_unprojected`, `uniformVertexExpectation`.
* **Uniform bound, eigenbasis expansion, and eigenpair bounds (`§4.1`–`§4.2`)**:
  `piOpNorm_rcmcMatrix_sub_exp_le_one`, `lem_error_uniform_bound`, `lem_error_expand_pointwise`,
  `lem_error_expand_expectation`, `exp_smul_mulVec_of_mulVec_eq_smul`,
  `lem_bound_on_V_minus_exp_u`, `one_sub_rcmcMatrix_mulVec_eq_zero_of_mulVec_eq_zero`.
* **Fast/slow eigenvector and commutator bounds (`§4.3`, `lem:bound-on-Vu`)**:
  `schurComplement_mulVec_eq_smul_rcmcOmega`, `lem_bound_on_Vu_both_homog`, `lem_bound_on_Vu_both`,
  `lem_bound_one_sub_V_typeB_homog`, `lem_bound_one_sub_V_typeB`, `rcmcCommutator`,
  `lem_bound_one_sub_V_typeA_commutator_homog`, `lem_bound_one_sub_V_typeA_commutator`,
  `lem_laplacian_quadratic`, `lem_bound_commutator_homog`, `lem_bound_commutator`,
  `lem_bound_on_Vu_typeA`, `lem_bound_on_Vu_typeB`, `lem_bound_on_Vu`.
* **Main theorem and optimal time corollary (`§4.1`, `thm:error-main`, `def:t`)**:
  `rcmcAlpha`, `rcmcBeta`, `thm_error_main_pointwise`, `thm_error_main_expectation`,
  `thm_error_main_pointwise₀`, `thm_error_main_expectation₀`,
  `cor_typeB_expectation_le_optimalErrorObj`, `cor_typeB_optimalTime`,
  `errorAnalysis_pos_witness_fin_three`.

## Source correspondence & formalization notes

* `main.tex:679, 685, 855` (`lem:bound-on-Vu`, `§4.3`): `‖V u‖_π ≤ ρ(D) / |λ|` requires `λ ≠ 0`
  (witnessed by `counterexample_vu_bound_zero_eigenvalue`), whereas at `λ = 0` one has
  `(1 - V) *ᵥ u = 0` and `(V - exp(t • K)) *ᵥ u = 0` directly (`rcmcBeta = 0`), so `thm:error-main`
  holds unconditionally across all eigenmodes including `λ_k = 0`.
* `main.tex:956, 1087` (`§4.3`): the inhomogeneous bounds on `(I_n - V) u` (at `λ ≠ 0`) and on
  `Δ = K diag(u / π) - diag(u / π) K` require `piNorm π u = 1` (witnessed by
  `counterexample_commutator_unnormalized_eigenvector`); both homogeneous and unit-norm versions
  are proved here.
* `main.tex:1071, 1099, 1107-1109` (`lem:laplacian-quadratic`, `§4.3`): `L = -K Π` has off-diagonal
  entries `L_{ij} ≤ 0`, so `⟨a, K a⟩_π = (1/2) ∑_{i ≠ j} L_{ij} (a_i / π_i - a_j / π_j)^2 ≤ 0`
  (without the leading minus sign in `main.tex:1071`, witnessed by
  `counterexample_laplacian_quadratic_signs`), and `∑_{i ≠ j} (L_{ij}^2 / (π_i π_j)) (...)^2 ≤
  ‖Π⁻¹ K‖_{∞,off} ∑_{i ≠ j} (-L_{ij}) (...)^2 = -2 ‖Π⁻¹ K‖_{∞,off} ⟨u, K u⟩_π`.
-/

public section
noncomputable section
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2312_05470

/-! ### 1. Error Metric and Uniform Vertex Expectation (`§4.1`, `def:err`) -/

/-- Every standard basis vertex `e_i = Pi.single i 1` belongs to `Δ_n`. -/
theorem single_one_mem_stdSimplex {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι) :
    (Pi.single i (1 : ℝ) : ι → ℝ) ∈
      Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) := by
  cases nonempty_fintype ι
  exact Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun j ↦ by by_cases hij : j = i <;> simp [hij], by simp⟩

private lemma piNorm_sum_le {ι κ : Type*} [Fintype ι] {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (s : Finset κ) (f : κ → ι → ℝ) : piNorm π (∑ k ∈ s, f k) ≤ ∑ k ∈ s, piNorm π (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (piNorm_add_le hπ _ _).trans (add_le_add_right ih _)

/-- Every real eigenvalue `lam` with a nonzero eigenvector `K *ᵥ u = lam • u` of a rate constant
matrix satisfies `lam ≤ 0`. -/
theorem eigenvalue_nonpos_of_mulVec_eq_smul {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {lam : ℝ} {u : ι → ℝ} (hu_ne : u ≠ 0)
    (hu : K *ᵥ u = lam • u) : lam ≤ 0 := by
  have hpos : 0 < piInner π u u := piInner_self_pos hK.pi_pos hu_ne
  have hle : piInner π u (K *ᵥ u) ≤ 0 := by
    have h0 := ((isPiNegSemidef_def π K).mp hK.isPiNegSemidef).piInner_nonneg u
    rw [Matrix.neg_mulVec, piInner_neg_right] at h0; linarith
  rw [hu, piInner_smul_right] at hle
  exact nonpos_of_mul_nonpos_left hle hpos

/-- Repaired weighted Laplacian quadratic form (, `main.tex:1071`;
see `counterexample_laplacian_quadratic_signs`):
`⟨a, K a⟩_π = (1 / 2) ∑_{i ≠ j} L_{ij} (a_i / π_i - a_j / π_j)^2`. -/
theorem lem_laplacian_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    {π : ι → ℝ} (hK : IsRateConstantMatrix K π) (a : ι → ℝ) :
    piInner π a (K *ᵥ a) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        graphLaplacian K π i j * (a i / π i - a j / π j) ^ 2 := by
  rw [hK.piInner_mulVec_eq_half_sum_graphLaplacian a]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, zero_pow two_ne_zero, mul_zero,
    zero_add]

section ErrorAndLemmas
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma piOpNorm_le_one_of_psd_of_le_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j) {A : Matrix κ κ ℝ} (hpsd : IsPiPosSemidef σ A)
    (hle : piLoewnerLe σ A 1) : piOpNorm σ σ A ≤ 1 := by
  have hlo : piLoewnerLe σ (-((1 : ℝ) • (1 : Matrix κ κ ℝ))) A := by
    rw [piLoewnerLe_def, one_smul, sub_neg_eq_add]
    exact hpsd.add (IsPiPosSemidef.one fun j ↦ (hσ j).le)
  exact piOpNorm_le_of_smul_one_piLoewnerLe hσ zero_le_one hlo (by simpa using hle)

private lemma piOpNorm_le_one_of_piAdjoint_mul {μ κ : Type*} [Fintype μ] [Fintype κ]
    [DecidableEq κ] {α : μ → ℝ} (hα : ∀ i, 0 < α i) {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j)
    (B : Matrix μ κ ℝ) (hpsd : IsPiPosSemidef σ (piAdjoint α σ B * B))
    (hle : piLoewnerLe σ (piAdjoint α σ B * B) 1) : piOpNorm α σ B ≤ 1 := by
  have hsq : piOpNorm α σ B ^ 2 ≤ 1 := by
    rw [← piOpNorm_piAdjoint_mul_self hα hσ B]
    exact piOpNorm_le_one_of_psd_of_le_one hσ hpsd hle
  nlinarith [piOpNorm_nonneg α σ B]

private lemma piOpNorm_le_one_of_mul_piAdjoint {μ κ : Type*} [Fintype μ] [Fintype κ]
    [DecidableEq μ] {α : μ → ℝ} (hα : ∀ i, 0 < α i) {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j)
    (B : Matrix μ κ ℝ) (hpsd : IsPiPosSemidef α (B * piAdjoint α σ B))
    (hle : piLoewnerLe α (B * piAdjoint α σ B) 1) : piOpNorm α σ B ≤ 1 := by
  have hsq : piOpNorm α σ B ^ 2 ≤ 1 := by
    rw [← piOpNorm_mul_piAdjoint_self hα hσ B]
    exact piOpNorm_le_one_of_psd_of_le_one hα hpsd hle
  nlinarith [piOpNorm_nonneg α σ B]

omit [DecidableEq ι] in
private lemma piNorm_piAdjoint_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j)
    {P : Matrix κ ι ℝ} {M : Matrix κ κ ℝ} (hM_psd : IsPiPosSemidef σ M)
    (hPM : P * piAdjoint σ π P = M) (y : κ → ℝ) :
    piNorm π (piAdjoint σ π P *ᵥ y) = piNorm σ (piSqrt σ M *ᵥ y) := by
  have hπ_ne : ∀ i, π i ≠ 0 := fun i ↦ (hπ i).ne'
  have hσ_ne : ∀ j, σ j ≠ 0 := fun j ↦ (hσ j).ne'
  have hR_adj :=
    (isPiSelfAdjoint_iff_piAdjoint hσ_ne _).mp (isPiPosSemidef_piSqrt hσ M).isPiSelfAdjoint
  have hsq : piNorm π (piAdjoint σ π P *ᵥ y) ^ 2 = piNorm σ (piSqrt σ M *ᵥ y) ^ 2 := by
    rw [piNorm_sq (fun i ↦ (hπ i).le), piInner_mulVec_left π hσ_ne, piAdjoint_piAdjoint hσ_ne hπ_ne,
      Matrix.mulVec_mulVec, hPM]
    conv_lhs => rw [← piSqrt_mul_piSqrt hσ hM_psd, ← Matrix.mulVec_mulVec]
    rw [piNorm_sq (fun j ↦ (hσ j).le), piInner_mulVec_left σ hσ_ne (piSqrt σ M), hR_adj]
  rw [← Real.sqrt_sq (piNorm_nonneg _ _), hsq, Real.sqrt_sq (piNorm_nonneg _ _)]

/-- Relative `π`-weighted RCMC approximation error
`Err_{S,t}(p) = ‖proj(V p) - exp(t K) p‖_π / ‖p‖_π` (, `main.tex:600`). -/
def rcmcError (ty : RCMCType) [Nonempty ι] (K : Matrix ι ι ℝ) (π : ι → ℝ)
    (hπ : ∀ i, 0 < π i) (S : Finset ι) (t : ℝ) (p : ι → ℝ) : ℝ :=
  piNorm π (piSimplexProj π hπ (rcmcMatrix ty K S *ᵥ p) - NormedSpace.exp (t • K) *ᵥ p) /
    piNorm π p

/-- Definitional expansion of `rcmcError`. -/
theorem rcmcError_def (ty : RCMCType) [Nonempty ι] (K : Matrix ι ι ℝ) (π : ι → ℝ)
    (hπ : ∀ i, 0 < π i) (S : Finset ι) (t : ℝ) (p : ι → ℝ) :
    rcmcError ty K π hπ S t p =
      piNorm π (piSimplexProj π hπ (rcmcMatrix ty K S *ᵥ p) - NormedSpace.exp (t • K) *ᵥ p) /
        piNorm π p := by rfl

/-- `rcmcError` is nonnegative for every input vector `p`. -/
theorem rcmcError_nonneg (ty : RCMCType) [Nonempty ι] (K : Matrix ι ι ℝ) (π : ι → ℝ)
    (hπ : ∀ i, 0 < π i) (S : Finset ι) (t : ℝ) (p : ι → ℝ) :
    0 ≤ rcmcError ty K π hπ S t p :=
  div_nonneg (piNorm_nonneg _ _) (piNorm_nonneg _ _)

/-- For Type A on `p ∈ Δ_n`, `proj` can be omitted (`main.tex:603`) via `prop_Vp_mem_stdSimplex`. -/
theorem rcmcError_typeA_eq [Nonempty ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) (t : ℝ) {p : ι → ℝ}
    (hp : p ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))) :
    rcmcError .typeA K π hK.pi_pos S t p =
      piNorm π ((rcmcMatrix .typeA K S - NormedSpace.exp (t • K)) *ᵥ p) / piNorm π p := by
  rw [rcmcError_def, piSimplexProj_eq_self hK.pi_pos (prop_Vp_mem_stdSimplex hK hS hp),
    Matrix.sub_mulVec]

/-- By `prop:pythagorean` (`piNorm_piSimplexProj_sub_le`) and `exp_smul_mulVec_mem_stdSimplex`,
`Err_{S,t}(p) ≤ ‖(V - exp(t K)) p‖_π / ‖p‖_π` for `p ∈ Δ_n` and `0 ≤ t` (`main.tex:613-627`). -/
theorem rcmcError_le_unprojected (ty : RCMCType) [Nonempty ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (S : Finset ι) {t : ℝ} (ht : 0 ≤ t) {p : ι → ℝ}
    (hp : p ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))) :
    rcmcError ty K π hK.pi_pos S t p ≤
      piNorm π ((rcmcMatrix ty K S - NormedSpace.exp (t • K)) *ᵥ p) / piNorm π p := by
  rw [rcmcError_def, Matrix.sub_mulVec]
  exact div_le_div_of_nonneg_right
    (piNorm_piSimplexProj_sub_le hK.pi_pos (hK.exp_smul_mulVec_mem_stdSimplex hp ht) _)
    (piNorm_nonneg _ _)

/-- Uniform expectation `𝔼_p[F(p)] = n⁻¹ ∑_{i=1}^n F(e_i)` over the vertices `e_i = Pi.single i 1`
of `Δ_n` (`main.tex:608, 820-825`). -/
def uniformVertexExpectation (F : (ι → ℝ) → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, F (Pi.single i 1)

/-- Definitional expansion of `uniformVertexExpectation`. -/
theorem uniformVertexExpectation_def (F : (ι → ℝ) → ℝ) :
    uniformVertexExpectation F = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, F (Pi.single i 1) := by rfl

/-- Standard basis vertex `e_i = Pi.single i 1` has `‖e_i‖_π^2 = (π i)⁻¹` and `‖e_i‖_π > 0`. -/
theorem piNorm_sq_single_one {π : ι → ℝ} (hπ : ∀ j, 0 < π j) (i : ι) :
    piNorm π (Pi.single i (1 : ℝ)) ^ 2 = (π i)⁻¹ ∧ 0 < piNorm π (Pi.single i (1 : ℝ)) := by
  have hne : (Pi.single i (1 : ℝ) : ι → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h i
  refine ⟨?_, by rw [piNorm_def]; exact Real.sqrt_pos.mpr (piInner_self_pos hπ hne)⟩
  rw [piNorm_sq (fun j ↦ (hπ j).le), piInner_single_left, Pi.single_eq_same, mul_one, one_div]

/-- Monotonicity of `uniformVertexExpectation` across vertices of `Δ_n`. -/
theorem uniformVertexExpectation_mono {F G : (ι → ℝ) → ℝ}
    (hFG : ∀ p ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)), F p ≤ G p) :
    uniformVertexExpectation F ≤ uniformVertexExpectation G := by
  rw [uniformVertexExpectation_def, uniformVertexExpectation_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ hFG _ (single_one_mem_stdSimplex i)) (by positivity)

/-! ### 2. Lemmas 4.2, 4.3, and 4.4 (`§4.1`–`§4.2`) -/

/-- Operator-norm bound `‖V - exp(t K)‖_π ≤ 1` (`main.tex:773-776`): follows from
`0 ⪯_π V ⪯_π I` and `0 ⪯_π exp(t K) ⪯_π I`, hence `-I ⪯_π V - exp(t K) ⪯_π I`. -/
theorem piOpNorm_rcmcMatrix_sub_exp_le_one (ty : RCMCType) {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {t : ℝ} (ht : 0 ≤ t) :
    piOpNorm π π (rcmcMatrix ty K S - NormedSpace.exp (t • K)) ≤ 1 := by
  obtain ⟨hV0, hV1, _⟩ := prop_v_positive_semi_definite hK ty hS
  obtain ⟨hE0, hE1⟩ := hK.exp_smul_piLoewnerLe_one ht
  have h0V : piLoewnerLe π 0 (rcmcMatrix ty K S) := by simpa [piLoewnerLe_def] using hV0
  have h0E : piLoewnerLe π 0 (NormedSpace.exp (t • K)) := by simpa [piLoewnerLe_def] using hE0
  have hlo : piLoewnerLe π (-((1 : ℝ) • (1 : Matrix ι ι ℝ)))
      (rcmcMatrix ty K S - NormedSpace.exp (t • K)) := by
    simpa [sub_eq_add_neg] using piLoewnerLe_add h0V (piLoewnerLe_neg_iff.mpr hE1)
  have hhi : piLoewnerLe π (rcmcMatrix ty K S - NormedSpace.exp (t • K))
      ((1 : ℝ) • (1 : Matrix ι ι ℝ)) := by
    simpa [sub_eq_add_neg] using piLoewnerLe_add hV1 (piLoewnerLe_neg_iff.mpr h0E)
  exact piOpNorm_le_of_smul_one_piLoewnerLe hK.pi_pos zero_le_one hlo hhi

/-- **`lem:error-uniform-bound` (`main.tex:630-632, 772-777`)**: for any `p ∈ Δ_n` and `0 ≤ t`,
`Err_{S,t}(p) ≤ 1`. -/
theorem lem_error_uniform_bound (ty : RCMCType) [Nonempty ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {t : ℝ} (ht : 0 ≤ t)
    {p : ι → ℝ} (hp : p ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))) :
    rcmcError ty K π hK.pi_pos S t p ≤ 1 := by
  refine (rcmcError_le_unprojected ty hK S ht hp).trans ?_
  have hle : piNorm π ((rcmcMatrix ty K S - NormedSpace.exp (t • K)) *ᵥ p) ≤ 1 * piNorm π p :=
    (piNorm_mulVec_le hK.pi_pos hK.pi_pos _ p).trans
      (mul_le_mul_of_nonneg_right (piOpNorm_rcmcMatrix_sub_exp_le_one ty hK hS ht)
        (piNorm_nonneg _ _))
  by_cases hp0 : piNorm π p = 0
  · rw [hp0, div_zero]; exact zero_le_one
  · exact (div_le_one (lt_of_le_of_ne (piNorm_nonneg _ _) (Ne.symm hp0))).mpr (by simpa using hle)

/-- **`lem:error-expand` pointwise bound (, `main.tex:644-647, 780-796`)**:
for any complete `π`-orthonormal basis `u : κ → ι → ℝ` (`Fintype.card κ = Fintype.card ι`),
`‖(V - exp(t K)) p‖_π / ‖p‖_π ≤ ∑_k (|⟨u_k, p⟩_π| / ‖p‖_π) ‖(V - exp(t K)) u_k‖_π`. -/
theorem lem_error_expand_pointwise {κ : Type*} [Fintype κ] [DecidableEq κ] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) {u : κ → ι → ℝ} (hu : IsPiOrthonormal π u)
    (hcard : Fintype.card κ = Fintype.card ι) (V K : Matrix ι ι ℝ) (t : ℝ) (p : ι → ℝ) :
    piNorm π ((V - NormedSpace.exp (t • K)) *ᵥ p) / piNorm π p ≤
      ∑ k : κ, (|piInner π (u k) p| / piNorm π p) *
        piNorm π ((V - NormedSpace.exp (t • K)) *ᵥ u k) := by
  let E := V - NormedSpace.exp (t • K)
  have hexp : E *ᵥ p = ∑ k : κ, piInner π (u k) p • (E *ᵥ u k) := by
    conv_lhs => rw [← sum_piInner_smul_eq_of_isPiOrthonormal hπ hu hcard p]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Matrix.mulVec_smul E (piInner π (u k) p) (u k)
  calc piNorm π (E *ᵥ p) / piNorm π p
      ≤ (∑ k : κ, piNorm π (piInner π (u k) p • (E *ᵥ u k))) / piNorm π p := by
        rw [hexp]; exact div_le_div_of_nonneg_right (piNorm_sum_le (fun i ↦ (hπ i).le) _ _)
          (piNorm_nonneg _ _)
    _ = ∑ k : κ, (|piInner π (u k) p| / piNorm π p) * piNorm π (E *ᵥ u k) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [piNorm_smul, div_mul_eq_mul_div]

/-- Exact vertex-sum identity (`main.tex:824-829`):
`∑_{i=1}^n ⟨u, e_i⟩_π ⟨w, e_i⟩_π / ‖e_i‖_π^2 = ⟨u, w⟩_π`. -/
theorem sum_piInner_single_div_piNorm_sq {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (u w : ι → ℝ) :
    (∑ i : ι, (piInner π u (Pi.single i 1) * piInner π w (Pi.single i 1)) /
      piNorm π (Pi.single i 1) ^ 2) = piInner π u w := by
  rw [piInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(piNorm_sq_single_one hπ i).1, piInner_single_right, piInner_single_right]
  field_simp [(hπ i).ne']

/-- **`lem:error-expand` expectation bound (, `main.tex:648-650,
798-841`)**: for any complete `π`-orthonormal basis `u : κ → ι → ℝ`,
`𝔼_p[‖(V - exp(t K)) p‖_π / ‖p‖_π] ≤ √(n⁻¹ ∑_k ‖(V - exp(t K)) u_k‖_π^2)`. -/
theorem lem_error_expand_expectation [Nonempty ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {u : κ → ι → ℝ} (hu : IsPiOrthonormal π u)
    (hcard : Fintype.card κ = Fintype.card ι) (V K : Matrix ι ι ℝ) (t : ℝ) :
    uniformVertexExpectation
        (fun p ↦ piNorm π ((V - NormedSpace.exp (t • K)) *ᵥ p) / piNorm π p) ≤
      Real.sqrt ((Fintype.card ι : ℝ)⁻¹ *
        ∑ k : κ, piNorm π ((V - NormedSpace.exp (t • K)) *ᵥ u k) ^ 2) := by
  let E := V - NormedSpace.exp (t • K)
  let f : ι → ℝ := fun i ↦ piNorm π (E *ᵥ Pi.single i 1) / piNorm π (Pi.single i 1)
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcauchy : (∑ i : ι, f i * 1) ^ 2 ≤ (∑ i : ι, f i ^ 2) * ∑ _i : ι, (1 : ℝ) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f fun _ ↦ 1
  have hjensen : (uniformVertexExpectation
      (fun p ↦ piNorm π (E *ᵥ p) / piNorm π p)) ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i ^ 2 := by
    rw [uniformVertexExpectation_def, mul_pow]
    have hmul : (∑ i : ι, f i) ^ 2 ≤ (∑ i : ι, f i ^ 2) * Fintype.card ι := by
      simpa using hcauchy
    calc ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (∑ i : ι, f i) ^ 2
        ≤ ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ((∑ i : ι, f i ^ 2) * Fintype.card ι) :=
          mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
      _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i ^ 2 := by field_simp [hn_pos.ne']
  have hquad (p : ι → ℝ) : piNorm π (E *ᵥ p) ^ 2 =
      ∑ k : κ, ∑ l : κ, piInner π (u k) p * piInner π (u l) p *
        piInner π (E *ᵥ u k) (E *ᵥ u l) := by
    have hexp : E *ᵥ p = ∑ k : κ, piInner π (u k) p • (E *ᵥ u k) := by
      conv_lhs => rw [← sum_piInner_smul_eq_of_isPiOrthonormal hπ hu hcard p]
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Matrix.mulVec_smul E _ _
    rw [piNorm_sq (fun i ↦ (hπ i).le), hexp, piInner_sum_left]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [piInner_sum_right]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [piInner_smul_left, piInner_smul_right]; ring
  have hsum_sq : (∑ i : ι, f i ^ 2) = ∑ k : κ, piNorm π (E *ᵥ u k) ^ 2 := by
    have hstep : (∑ i : ι, f i ^ 2) =
        ∑ i : ι, ∑ k : κ, ∑ l : κ, ((piInner π (u k) (Pi.single i 1) *
          piInner π (u l) (Pi.single i 1)) / piNorm π (Pi.single i 1) ^ 2) *
          piInner π (E *ᵥ u k) (E *ᵥ u l) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f]
      rw [div_pow, hquad (Pi.single i 1), Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : (∑ l : κ, ∑ i : ι, ((piInner π (u k) (Pi.single i 1) *
          piInner π (u l) (Pi.single i 1)) / piNorm π (Pi.single i 1) ^ 2) *
          piInner π (E *ᵥ u k) (E *ᵥ u l)) =
        ∑ l : κ, piInner π (u k) (u l) * piInner π (E *ᵥ u k) (E *ᵥ u l) :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [← Finset.sum_mul, sum_piInner_single_div_piNorm_sq hπ]
    rw [hinner, Finset.sum_eq_single k]
    · simp [(isPiOrthonormal_def π u).mp hu k k, piNorm_sq (fun i ↦ (hπ i).le)]
    · intro l _ hlk; simp [(isPiOrthonormal_def π u).mp hu k l, Ne.symm hlk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hnonneg : 0 ≤ uniformVertexExpectation (fun p ↦ piNorm π (E *ᵥ p) / piNorm π p) := by
    rw [uniformVertexExpectation_def]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (piNorm_nonneg _ _) (piNorm_nonneg _ _))
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt (hsum_sq ▸ hjensen)

/-- Action of the matrix exponential `exp(t • K)` on any eigenvector `K *ᵥ u = lam • u`. -/
theorem exp_smul_mulVec_of_mulVec_eq_smul (K : Matrix ι ι ℝ) (t lam : ℝ) {u : ι → ℝ}
    (hu : K *ᵥ u = lam • u) : NormedSpace.exp (t • K) *ᵥ u = Real.exp (t * lam) • u := by
  have hpow (n : ℕ) : ((t • K) ^ n) *ᵥ u = ((t * lam) ^ n) • u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec, hu,
        smul_smul, smul_smul, pow_succ']; congr 1; ring
  let mulU : Matrix ι ι ℝ →+ (ι → ℝ) :=
    ⟨⟨fun A ↦ A *ᵥ u, Matrix.zero_mulVec u⟩, fun A B ↦ Matrix.add_mulVec A B u⟩
  have hcont : Continuous mulU := continuous_pi fun i ↦
    continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const
  have hlhs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (t * lam) ^ n) • u)
      (NormedSpace.exp (t • K) *ᵥ u) := by
    open scoped Matrix.Norms.Operator in
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • K)).map mulU hcont).congr_fun
      fun n ↦ ?_
    simp only [Function.comp_apply, mulU, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Matrix.smul_mulVec, hpow n, smul_smul]
  have hrhs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (t * lam) ^ n) • u)
      (Real.exp (t * lam) • u) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * lam)).smul_const u
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.congr_fun fun n ↦ by simp only [smul_eq_mul]
  exact hlhs.unique hrhs

/-- **`lem:bound-on-V-minus-exp-u` (`main.tex:655-665, 843-849`)**: for an eigenpair `(lam, u)` of
`K` with `‖u‖_π = 1` and `0 ≤ t`,
`‖(V - exp(t K)) u‖_π ≤ min {1, ‖V u‖_π + exp(t λ), ‖(1 - V) u‖_π + 1 - exp(t λ)}`. -/
theorem lem_bound_on_V_minus_exp_u (ty : RCMCType) {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {t lam : ℝ}
    (ht : 0 ≤ t) {u : ι → ℝ} (hu : K *ᵥ u = lam • u) (hnorm : piNorm π u = 1) :
    piNorm π ((rcmcMatrix ty K S - NormedSpace.exp (t • K)) *ᵥ u) ≤
      min 1 (min (piNorm π (rcmcMatrix ty K S *ᵥ u) + Real.exp (t * lam))
        (piNorm π ((1 - rcmcMatrix ty K S) *ᵥ u) + 1 - Real.exp (t * lam))) := by
  let V := rcmcMatrix ty K S
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hexp_le : Real.exp (t * lam) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht
      (eigenvalue_nonpos_of_mulVec_eq_smul hK hu_ne hu))
  have hexp_u : NormedSpace.exp (t • K) *ᵥ u = Real.exp (t * lam) • u :=
    exp_smul_mulVec_of_mulVec_eq_smul K t lam hu
  have hb1 : piNorm π ((V - NormedSpace.exp (t • K)) *ᵥ u) ≤ 1 := by
    calc piNorm π ((V - NormedSpace.exp (t • K)) *ᵥ u)
        ≤ piOpNorm π π (V - NormedSpace.exp (t • K)) * piNorm π u :=
          piNorm_mulVec_le hK.pi_pos hK.pi_pos _ u
      _ ≤ 1 * 1 := mul_le_mul (piOpNorm_rcmcMatrix_sub_exp_le_one ty hK hS ht) hnorm.le
          (piNorm_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  have hb2 : piNorm π ((V - NormedSpace.exp (t • K)) *ᵥ u) ≤
      piNorm π (V *ᵥ u) + Real.exp (t * lam) := by
    rw [Matrix.sub_mulVec, hexp_u]
    refine (piNorm_sub_le hK.pi_nonneg _ _).trans ?_
    rw [piNorm_smul, hnorm, mul_one, abs_of_pos (Real.exp_pos _)]
  have hb3 : piNorm π ((V - NormedSpace.exp (t • K)) *ᵥ u) ≤
      piNorm π ((1 - V) *ᵥ u) + 1 - Real.exp (t * lam) := by
    have heq : (V - NormedSpace.exp (t • K)) *ᵥ u =
        (1 - Real.exp (t * lam)) • u - (1 - V) *ᵥ u := by
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hexp_u, sub_smul, one_smul]; abel
    rw [heq, ← piNorm_neg, show -((1 - Real.exp (t * lam)) • u - (1 - V) *ᵥ u) =
        (1 - V) *ᵥ u + (-(1 - Real.exp (t * lam))) • u by rw [neg_smul]; abel]
    refine (piNorm_add_le hK.pi_nonneg _ _).trans ?_
    rw [piNorm_smul, hnorm, mul_one, abs_neg, abs_of_nonneg (sub_nonneg.mpr hexp_le), add_sub_assoc]
  exact le_min hb1 (le_min hb2 hb3)

/-! ### 3. Fast/Slow Eigenvector and Commutator Bounds (`§4.3`, `lem:bound-on-Vu`) -/

private lemma mulVec_eq_block_add {α : Type*} (S : Finset ι) (P : Matrix α ι ℝ) (p : ι → ℝ) :
    P *ᵥ p = P.submatrix id (Subtype.val : S → ι) *ᵥ (fun j : S ↦ p j.1) +
      P.submatrix id (Subtype.val : (Sᶜ : Finset ι) → ι) *ᵥ (fun j : (Sᶜ : Finset ι) ↦ p j.1) := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.submatrix_apply, id_eq]
  rw [← Equiv.sum_comp (Matrix.finsetComplEquiv S), Fintype.sum_sum_type]; rfl

private def padFast (S : Finset ι) (w : S → ℝ) (i : ι) : ℝ :=
  if hi : i ∈ S then w ⟨i, hi⟩ else 0

private lemma piNorm_padFast_eq (π : ι → ℝ) (S : Finset ι) (w : S → ℝ) :
    piNorm π (padFast S w) = piNorm (π ∘ Subtype.val) w := by
  rw [piNorm_def, piNorm_def, piInner_submatrix_add_compl π S]
  rw [show (fun i : S ↦ padFast S w i.1) = w from funext fun i ↦ by simp [padFast, i.2],
    show (fun j : (Sᶜ : Finset ι) ↦ padFast S w j.1) = 0 from
      funext fun j ↦ by simp [padFast, Finset.mem_compl.mp j.2],
    piInner_zero_left, add_zero]

private lemma eigenpair_blocks {K : Matrix ι ι ℝ} {lam : ℝ} {u : ι → ℝ} (S : Finset ι)
    (hu : K *ᵥ u = lam • u) :
    K⟦S, S⟧ *ᵥ (fun i : S ↦ u i.1) + K⟦S, Sᶜ⟧ *ᵥ (fun j : (Sᶜ : Finset ι) ↦ u j.1) =
        lam • (fun i : S ↦ u i.1) ∧
      K⟦Sᶜ, S⟧ *ᵥ (fun i : S ↦ u i.1) + K⟦Sᶜ, Sᶜ⟧ *ᵥ (fun j : (Sᶜ : Finset ι) ↦ u j.1) =
        lam • (fun j : (Sᶜ : Finset ι) ↦ u j.1) := by
  refine ⟨?_, ?_⟩
  · ext i; have hi := congrFun hu i.1; rw [mulVec_eq_block_add S] at hi
    simpa [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct] using hi
  · ext j; have hj := congrFun hu j.1; rw [mulVec_eq_block_add S] at hj
    simpa [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct] using hj

/-- Schur-complement eigenmode identity `D u_T = λ Ω u` (`main.tex:870`). -/
theorem schurComplement_mulVec_eq_smul_rcmcOmega {K : Matrix ι ι ℝ} {S : Finset ι}
    (hS : IsUnit K⟦S, S⟧) {lam : ℝ} {u : ι → ℝ} (hu : K *ᵥ u = lam • u) :
    schurComplement K S *ᵥ (fun j : (Sᶜ : Finset ι) ↦ u j.1) =
      lam • (rcmcOmega K S *ᵥ u) := by
  obtain ⟨huS, huT⟩ := eigenpair_blocks S hu
  have hdet := (Matrix.isUnit_iff_isUnit_det K⟦S, S⟧).mp hS
  have hinvS : K⟦S, S⟧⁻¹ *ᵥ (K⟦S, Sᶜ⟧ *ᵥ (fun j : (Sᶜ : Finset ι) ↦ u j.1)) =
      lam • (K⟦S, S⟧⁻¹ *ᵥ (fun i : S ↦ u i.1)) - (fun i : S ↦ u i.1) := by
    have h := congrArg (K⟦S, S⟧⁻¹ *ᵥ ·) huS
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec, Matrix.mulVec_smul] at h
    exact eq_sub_of_add_eq' h
  rw [schurComplement_def, Matrix.finsetSchurComplement_def, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinvS, Matrix.mulVec_sub, Matrix.mulVec_smul,
    sub_sub_eq_add_sub, add_comm (K⟦Sᶜ, Sᶜ⟧ *ᵥ _), huT, rcmcOmega_mulVec, smul_add, smul_neg,
    Matrix.mulVec_mulVec]
  abel

/-- Homogeneous fast-mode bound (`§4.3`, `main.tex:854-882`): for `lam ≠ 0`,
`‖V u‖_π ≤ (ρ(D) / |lam|) ‖u‖_π` on both Types A and B. -/
theorem lem_bound_on_Vu_both_homog (ty : RCMCType) {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {lam : ℝ}
    (hlam : lam ≠ 0) {u : ι → ℝ} (hu : K *ᵥ u = lam • u) :
    piNorm π (rcmcMatrix ty K S *ᵥ u) ≤
      (schurComplement K S).perronRoot / |lam| * piNorm π u := by
  let πT : (Sᶜ : Finset ι) → ℝ := π ∘ Subtype.val
  have hπT : ∀ j : (Sᶜ : Finset ι), 0 < πT j := fun j ↦ hK.pi_pos j.1
  have hπT_ne : ∀ j : (Sᶜ : Finset ι), πT j ≠ 0 := fun j ↦ (hπT j).ne'
  let VTT := rcmcVTT ty K S; let M := rcmcM K S
  let R := piSqrt πT VTT; let RM := piSqrt πT M; let D := schurComplement K S
  let uT : (Sᶜ : Finset ι) → ℝ := fun j ↦ u j.1
  have hVTT_psd : IsPiPosSemidef πT VTT := (rcmcVTT_isPiPosDef hK ty hS).isPiPosSemidef
  have hM_psd : IsPiPosSemidef πT M :=
    (rcmcM_isPiPosDef hK.pi_pos hK.isPiSelfAdjoint S).isPiPosSemidef
  have hRR : R * R = VTT := piSqrt_mul_piSqrt hπT hVTT_psd
  have hRMRM : RM * RM = M := piSqrt_mul_piSqrt hπT hM_psd
  have hRadj := (isPiSelfAdjoint_iff_piAdjoint hπT_ne R).mp
    (isPiPosSemidef_piSqrt hπT VTT).isPiSelfAdjoint
  have hRMadj := (isPiSelfAdjoint_iff_piAdjoint hπT_ne RM).mp
    (isPiPosSemidef_piSqrt hπT M).isPiSelfAdjoint
  have hRMR_psd : IsPiPosSemidef πT (R * M * R) := by
    simpa only [hRadj] using hM_psd.piAdjoint_mul_mul hπT hπT R
  obtain ⟨_, hRMR1, hVTT1⟩ := lem_order_M_VTT_rephrase hK ty hS
  have hnorm_RMR : piOpNorm πT πT (RM * R) ≤ 1 := by
    refine piOpNorm_le_one_of_piAdjoint_mul hπT hπT (RM * R) ?_ ?_
    all_goals
      rw [piAdjoint_mul πT hπT_ne πT, hRadj, hRMadj,
        show R * RM * (RM * R) = R * (RM * RM) * R by simp only [Matrix.mul_assoc], hRMRM]
    exacts [hRMR_psd, hRMR1]
  have hnorm_R : piOpNorm πT πT R ≤ 1 := by
    refine piOpNorm_le_one_of_piAdjoint_mul hπT hπT R ?_ ?_
    all_goals rw [hRadj, hRR]
    exacts [hVTT_psd, hVTT1]
  have hnorm_D : piOpNorm πT πT D = D.perronRoot :=
    piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hπT (hK.schurComplement_isPiSelfAdjoint S)
  have hV_eq : rcmcMatrix ty K S *ᵥ u =
      piAdjoint πT π (rcmcOmega K S) *ᵥ (VTT *ᵥ (rcmcOmega K S *ᵥ u)) := by
    rw [rcmcMatrix_eq_piAdjoint_rcmcOmega_mul hK.pi_ne_zero hK.isPiSelfAdjoint ty S,
      Matrix.mul_assoc]
    simp only [Matrix.mulVec_mulVec]; rfl
  have hOmega : rcmcOmega K S *ᵥ u = lam⁻¹ • (D *ᵥ uT) := by
    rw [schurComplement_mulVec_eq_smul_rcmcOmega hS hu, inv_smul_smul₀ hlam]
  have hnorm_eq : piNorm π (rcmcMatrix ty K S *ᵥ u) =
      |lam|⁻¹ * piNorm πT ((RM * R) *ᵥ (R *ᵥ (D *ᵥ uT))) := by
    rw [hV_eq, piNorm_piAdjoint_mulVec hK.pi_pos hπT hM_psd
      (rcmcM_eq_rcmcOmega_mul_piAdjoint hK.pi_ne_zero hK.isPiSelfAdjoint S).symm,
      hOmega, Matrix.mulVec_smul, Matrix.mulVec_smul, piNorm_smul, abs_inv]
    congr 2; rw [← hRR]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; rfl
  calc piNorm π (rcmcMatrix ty K S *ᵥ u)
      = |lam|⁻¹ * piNorm πT ((RM * R) *ᵥ (R *ᵥ (D *ᵥ uT))) := hnorm_eq
    _ ≤ |lam|⁻¹ * (piOpNorm πT πT (RM * R) * (piOpNorm πT πT R * (piOpNorm πT πT D *
          piNorm πT uT))) := by
        refine mul_le_mul_of_nonneg_left ((piNorm_mulVec_le hπT hπT _ _).trans ?_)
          (inv_nonneg.mpr (abs_nonneg _))
        exact mul_le_mul_of_nonneg_left ((piNorm_mulVec_le hπT hπT _ _).trans
          (mul_le_mul_of_nonneg_left (piNorm_mulVec_le hπT hπT _ _) (piOpNorm_nonneg _ _ _)))
          (piOpNorm_nonneg _ _ _)
    _ ≤ |lam|⁻¹ * (1 * (1 * (D.perronRoot * piNorm π u))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hnorm_RMR (mul_le_mul hnorm_R ?_
          (mul_nonneg (piOpNorm_nonneg _ _ _) (piNorm_nonneg _ _)) zero_le_one)
          (mul_nonneg (piOpNorm_nonneg _ _ _) (mul_nonneg (piOpNorm_nonneg _ _ _)
            (piNorm_nonneg _ _))) zero_le_one) (inv_nonneg.mpr (abs_nonneg _))
        rw [hnorm_D]
        exact mul_le_mul_of_nonneg_left (piNorm_submatrix_le hK.pi_nonneg Sᶜ u)
          (Matrix.perronRoot_nonneg D)
    _ = D.perronRoot / |lam| * piNorm π u := by ring

/-- **`§4.3` unnumbered lemma (`main.tex:854-882`, with required `lam ≠ 0`)**: for an eigenpair
`(lam, u)` of `K` with `‖u‖_π = 1` and `lam ≠ 0`, `‖V u‖_π ≤ ρ(D) / |lam|` on both types. -/
theorem lem_bound_on_Vu_both (ty : RCMCType) {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {lam : ℝ}
    (hlam : lam ≠ 0) {u : ι → ℝ} (hu : K *ᵥ u = lam • u) (hnorm : piNorm π u = 1) :
    piNorm π (rcmcMatrix ty K S *ᵥ u) ≤ (schurComplement K S).perronRoot / |lam| := by
  simpa [hnorm] using lem_bound_on_Vu_both_homog ty hK hS hlam hu

/-- Homogeneous Type B slow-mode bound (, `main.tex:915-951`):
`‖(1 - V_B) u‖_π ≤ (|lam| / σ(K_{SS})) ‖u‖_π`. -/
theorem lem_bound_one_sub_V_typeB_homog {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {lam : ℝ} {u : ι → ℝ}
    (hu : K *ᵥ u = lam • u) :
    piNorm π ((1 - rcmcMatrix .typeB K S) *ᵥ u) ≤
      |lam| / minAbsEig K⟦S, S⟧ * piNorm π u := by
  let πS : S → ℝ := π ∘ Subtype.val
  have hπS : ∀ i : S, 0 < πS i := fun i ↦ hK.pi_pos i.1
  have hπS_ne : ∀ i : S, πS i ≠ 0 := fun i ↦ (hπS i).ne'
  obtain ⟨huS, _⟩ := eigenpair_blocks S hu
  have hdet := (Matrix.isUnit_iff_isUnit_det K⟦S, S⟧).mp hS
  have hPsi_u : rcmcPsi K S *ᵥ u = lam • (K⟦S, S⟧⁻¹ *ᵥ (fun i : S ↦ u i.1)) := by
    rw [rcmcPsi_mulVec]
    have h := congrArg (K⟦S, S⟧⁻¹ *ᵥ ·) huS
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec, Matrix.mulVec_smul] at h
    simpa only [Matrix.mulVec_mulVec] using h
  let N := rcmcN K S; let RN := piSqrt πS N
  have hN_pd := rcmcN_isPiPosDef hK.pi_pos hK.isPiSelfAdjoint S
  have hN_det := (Matrix.isUnit_iff_isUnit_det N).mp (rcmcN_isUnit hK.pi_pos hK.isPiSelfAdjoint S)
  have hRN_adj := (isPiSelfAdjoint_iff_piAdjoint hπS_ne RN).mp
    (isPiPosSemidef_piSqrt hπS N).isPiSelfAdjoint
  have hNinv_adj := (isPiSelfAdjoint_iff_piAdjoint hπS_ne N⁻¹).mp
    (hN_pd.isPiSelfAdjoint.inv hπS_ne)
  have hprod : piAdjoint πS πS (RN * N⁻¹) * (RN * N⁻¹) = N⁻¹ := by
    rw [piAdjoint_mul πS hπS_ne πS, hRN_adj, hNinv_adj,
      show N⁻¹ * RN * (RN * N⁻¹) = N⁻¹ * (RN * RN) * N⁻¹ by simp only [Matrix.mul_assoc],
      piSqrt_mul_piSqrt hπS hN_pd.isPiPosSemidef, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv N hN_det, Matrix.mul_one]
  have hnorm_RN : piOpNorm πS πS (RN * N⁻¹) ≤ 1 := by
    refine piOpNorm_le_one_of_piAdjoint_mul hπS hπS (RN * N⁻¹) ?_ ?_
    · exact isPiPosSemidef_piAdjoint_mul_self hπS hπS _
    · rw [hprod]; exact rcmcN_inv_piLoewnerLe_one hK.pi_pos hK.isPiSelfAdjoint S
  have hnorm_eq : piNorm π ((1 - rcmcMatrix .typeB K S) *ᵥ u) =
      |lam| * piNorm πS ((RN * N⁻¹) *ᵥ (K⟦S, S⟧⁻¹ *ᵥ (fun i : S ↦ u i.1))) := by
    rw [one_sub_rcmcMatrix_typeB_eq hK.pi_pos hK.isPiSelfAdjoint S,
      show (piAdjoint (π ∘ Subtype.val) π (rcmcPsi K S) * N⁻¹ * rcmcPsi K S) *ᵥ u =
        piAdjoint πS π (rcmcPsi K S) *ᵥ (N⁻¹ *ᵥ (rcmcPsi K S *ᵥ u)) by
        rw [Matrix.mul_assoc]; simp only [Matrix.mulVec_mulVec]; rfl,
      piNorm_piAdjoint_mulVec hK.pi_pos hπS hN_pd.isPiPosSemidef
        (rcmcPsi_mul_piAdjoint hK.pi_ne_zero hK.isPiSelfAdjoint S),
      hPsi_u, Matrix.mulVec_smul, Matrix.mulVec_smul, piNorm_smul]
    dsimp only [RN, N]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hnorm_eq, div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc piNorm πS ((RN * N⁻¹) *ᵥ (K⟦S, S⟧⁻¹ *ᵥ (fun i : S ↦ u i.1)))
      ≤ piOpNorm πS πS (RN * N⁻¹) * (piOpNorm πS πS K⟦S, S⟧⁻¹ * piNorm πS (fun i : S ↦ u i.1)) :=
        (piNorm_mulVec_le hπS hπS _ _).trans (mul_le_mul_of_nonneg_left
          (piNorm_mulVec_le hπS hπS _ _) (piOpNorm_nonneg _ _ _))
    _ ≤ 1 * ((minAbsEig K⟦S, S⟧)⁻¹ * piNorm π u) := by
        rw [← piOpNorm_inv_eq_inv_minAbsEig hπS (hK.isPiSelfAdjoint.submatrix Subtype.val)]
        exact mul_le_mul hnorm_RN (mul_le_mul_of_nonneg_left
          (piNorm_submatrix_le hK.pi_nonneg S u) (piOpNorm_nonneg _ _ _))
          (mul_nonneg (piOpNorm_nonneg _ _ _) (piNorm_nonneg _ _)) zero_le_one
    _ = (minAbsEig K⟦S, S⟧)⁻¹ * piNorm π u := one_mul _

/-- **`lem:bound-u-v-delta` (`main.tex:915-951`)**: for an eigenpair `(lam, u)` of `K` with
`‖u‖_π = 1`, `‖(1 - V_B) u‖_π ≤ |lam| / σ(K_{SS})`. -/
theorem lem_bound_one_sub_V_typeB {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {lam : ℝ} {u : ι → ℝ}
    (hu : K *ᵥ u = lam • u) (hnorm : piNorm π u = 1) :
    piNorm π ((1 - rcmcMatrix .typeB K S) *ᵥ u) ≤ |lam| / minAbsEig K⟦S, S⟧ := by
  simpa [hnorm] using lem_bound_one_sub_V_typeB_homog hK hS hu

/-- Commutator matrix `Δ = K diag(u / π) - diag(u / π) K` (`main.tex:957, 1088`). -/
def rcmcCommutator (K : Matrix ι ι ℝ) (π u : ι → ℝ) : Matrix ι ι ℝ :=
  K * Matrix.diagonal (u / π) - Matrix.diagonal (u / π) * K

/-- Definitional expansion of `rcmcCommutator`. -/
theorem rcmcCommutator_def (K : Matrix ι ι ℝ) (π u : ι → ℝ) :
    rcmcCommutator K π u = K * Matrix.diagonal (u / π) - Matrix.diagonal (u / π) * K := by rfl

/-- Entrywise formula `Δ_{ij} = K_{ij} (u_j / π_j - u_i / π_i)` (`main.tex:1097-1098`). -/
@[simp, grind =]
theorem rcmcCommutator_apply (K : Matrix ι ι ℝ) (π u : ι → ℝ) (i j : ι) :
    rcmcCommutator K π u i j = K i j * (u j / π j - u i / π i) := by
  rw [rcmcCommutator_def, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Pi.div_apply]; ring

/-- `rcmcCommutator K π u` is `π`-skew-adjoint: `Δ^* = -Δ` (`main.tex:1093`). -/
theorem piAdjoint_rcmcCommutator {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    (u : ι → ℝ) : piAdjoint π π (rcmcCommutator K π u) = -rcmcCommutator K π u := by
  ext i j
  rw [piAdjoint_apply, Matrix.neg_apply, rcmcCommutator_apply, rcmcCommutator_apply]
  have h1 : π i * (K j i * (u i / π i - u j / π j)) * (π j)⁻¹ =
      (K j i * π i) * (u i / π i - u j / π j) / π j := by ring
  rw [h1, hK.detailedBalance j i]; field_simp [hK.pi_ne_zero i, hK.pi_ne_zero j]; ring

private lemma commutator_mulVec_padFast {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) (u : ι → ℝ) :
    let wS : S → ℝ := K⟦S, S⟧⁻¹ *ᵥ (π ∘ Subtype.val)
    let vS : S → ℝ := fun r ↦ (u r.1 / π r.1) * wS r
    (fun i : S ↦ (rcmcCommutator K π u *ᵥ padFast S wS) i.1) = K⟦S, S⟧ *ᵥ vS - (fun i : S ↦ u i.1) ∧
      (fun j : (Sᶜ : Finset ι) ↦ (rcmcCommutator K π u *ᵥ padFast S wS) j.1) =
        K⟦Sᶜ, S⟧ *ᵥ vS - fun j : (Sᶜ : Finset ι) ↦ (u j.1 / π j.1) * (K⟦Sᶜ, S⟧ *ᵥ wS) j := by
  intro wS vS
  have hdet := (Matrix.isUnit_iff_isUnit_det K⟦S, S⟧).mp hS
  have hentry (i : ι) : (rcmcCommutator K π u *ᵥ padFast S wS) i =
      ∑ r : S, K i r.1 * vS r - (u i / π i) * ∑ r : S, K i r.1 * wS r := by
    rw [mulVec_eq_block_add S]
    have h1 : (fun r : S ↦ padFast S wS r.1) = wS := funext fun r ↦ by simp [padFast, r.2]
    have h2 : (fun r : (Sᶜ : Finset ι) ↦ padFast S wS r.1) = 0 :=
      funext fun r ↦ by simp [padFast, Finset.mem_compl.mp r.2]
    rw [h1, h2, Matrix.mulVec_zero, add_zero]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, rcmcCommutator_apply,
      mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, vS]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hKwS : K⟦S, S⟧ *ᵥ wS = π ∘ Subtype.val := by
    dsimp only [wS]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · rw [hentry i.1]
    have hi := congrFun hKwS i
    change ∑ r : S, K i.1 r.1 * vS r - (u i.1 / π i.1) * ∑ r : S, K i.1 r.1 * wS r = _
    rw [show (∑ r : S, K i.1 r.1 * wS r) = (K⟦S, S⟧ *ᵥ wS) i from rfl, hi,
      Function.comp_apply, div_mul_cancel₀ _ (hπ i.1)]; rfl
  · rw [hentry j.1]; rfl

private lemma sub_vT_eq_rcmcVTT_mulVec_commutator {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) (u : ι → ℝ) :
    let uT : (Sᶜ : Finset ι) → ℝ := fun j ↦ u j.1
    let vT : (Sᶜ : Finset ι) → ℝ := fun j ↦ (rcmcMatrix .typeA K S *ᵥ u) j.1
    uT - vT = rcmcVTT .typeA K S *ᵥ
      (rcmcOmega K S *ᵥ (rcmcCommutator K π u *ᵥ
        padFast S (K⟦S, S⟧⁻¹ *ᵥ (π ∘ Subtype.val)))) := by
  intro uT vT
  let πS : S → ℝ := π ∘ Subtype.val; let πT : (Sᶜ : Finset ι) → ℝ := π ∘ Subtype.val
  have hπS_ne : ∀ r : S, πS r ≠ 0 := fun r ↦ hK.pi_ne_zero r.1
  have hdet := (Matrix.isUnit_iff_isUnit_det K⟦S, S⟧).mp hS
  have hVdet := (Matrix.isUnit_iff_isUnit_det (rcmcVTT .typeA K S)).mp (rcmcVTT_isUnit hK .typeA hS)
  obtain ⟨_, hadjT⟩ := piAdjoint_rcmcOmega hK.pi_ne_zero hK.isPiSelfAdjoint S
  have hvT : vT = rcmcVTT .typeA K S *ᵥ (rcmcOmega K S *ᵥ u) := by
    ext j
    have hj := congrFun (congrArg (· *ᵥ (rcmcVTT .typeA K S *ᵥ (rcmcOmega K S *ᵥ u))) hadjT) j
    rw [Matrix.one_mulVec] at hj
    dsimp only [vT]
    rw [rcmcMatrix_eq_piAdjoint_rcmcOmega_mul hK.pi_ne_zero hK.isPiSelfAdjoint .typeA S,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change ((piAdjoint (π ∘ Subtype.val) π (rcmcOmega K S)).submatrix Subtype.val id *ᵥ
      (rcmcVTT .typeA K S *ᵥ (rcmcOmega K S *ᵥ u))) j = _
    exact hj
  have hcol_diag (j : (Sᶜ : Finset ι)) :
      (∑ r : (Sᶜ : Finset ι), rcmcM K S r j) = 1 - ((K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) *ᵥ πS) j / πT j := by
    have hcolM : (∑ r : (Sᶜ : Finset ι), rcmcM K S r j) =
        1 + ((fun _ : (Sᶜ : Finset ι) ↦ (1 : ℝ)) ᵥ*
          ((K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) * (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧))) j := by
      simp only [rcmcM_def, Matrix.add_apply, Finset.sum_add_distrib, Matrix.vecMul, dotProduct,
        one_mul, Matrix.mul_assoc]
      rw [show (∑ r : (Sᶜ : Finset ι), (1 : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) r j) = 1
        by simp [Matrix.one_apply]]
    have h1_vec : (fun _ : (Sᶜ : Finset ι) ↦ (1 : ℝ)) ᵥ* (K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) =
        -(fun _ : S ↦ (1 : ℝ)) := by
      have h := congrArg Neg.neg (vecMul_one_neg_mul_inv_submatrix hK.colSum_eq_zero hS)
      rwa [neg_neg] at h
    have hadj_block : piAdjoint πS πT (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) = K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ := by
      dsimp only [πS, πT]
      rw [piAdjoint_mul (π ∘ Subtype.val) hπS_ne (π ∘ Subtype.val),
        piAdjoint_submatrix_eq_of_isPiSelfAdjoint hK.pi_ne_zero hK.isPiSelfAdjoint _ _,
        piAdjoint_inv hπS_ne hπS_ne,
        (isPiSelfAdjoint_iff_piAdjoint hπS_ne _).mp (hK.isPiSelfAdjoint.submatrix Subtype.val)]
    have hdual : ((fun _ : S ↦ (1 : ℝ)) ᵥ* (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧)) j =
        ((K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹) *ᵥ πS) j / πT j := by
      rw [← hadj_block]
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, piAdjoint_apply, one_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun r _ ↦ by
        have hr := hπS_ne r; have hj_ne : πT j ≠ 0 := hK.pi_ne_zero j.1
        field_simp [hr, hj_ne]
    rw [hcolM, ← Matrix.vecMul_vecMul, h1_vec, Matrix.neg_vecMul, Pi.neg_apply, hdual,
      sub_eq_add_neg]
  obtain ⟨hDS, hDT⟩ := commutator_mulVec_padFast hK.pi_ne_zero hS u
  have hOmega_Delta : rcmcOmega K S *ᵥ (rcmcCommutator K π u *ᵥ padFast S (K⟦S, S⟧⁻¹ *ᵥ πS)) =
      (rcmcVTT .typeA K S)⁻¹ *ᵥ (uT - vT) := by
    rw [rcmcOmega_mulVec, hDS, hDT, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mul_assoc K⟦Sᶜ, S⟧, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
      neg_sub, sub_add_sub_cancel]
    conv_rhs =>
      rw [Matrix.mulVec_sub, hvT, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hVdet,
        Matrix.one_mulVec, rcmcOmega_mulVec, rcmcVTT_typeA_inv hK hS]
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Matrix.mulVec_diagonal, hcol_diag j,
      Matrix.mulVec_mulVec, uT, πT]
    have hj_ne : π j.1 ≠ 0 := hK.pi_ne_zero j.1
    field_simp [hj_ne]; simp only [πS, Function.comp_apply]; ring
  rw [hOmega_Delta, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVdet, Matrix.one_mulVec]

/-- Homogeneous Type A commutator bound (`§4.3`, `main.tex:956-1053`): for any eigenpair `(lam, u)`,
`‖(1 - V_A) u‖_π ≤ (|lam| * ‖u‖_π + ‖Δ‖_π) / σ(K_{SS})`. -/
theorem lem_bound_one_sub_V_typeA_commutator_homog {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {lam : ℝ} {u : ι → ℝ}
    (hu : K *ᵥ u = lam • u) :
    piNorm π ((1 - rcmcMatrix .typeA K S) *ᵥ u) ≤
      (|lam| * piNorm π u + piOpNorm π π (rcmcCommutator K π u)) / minAbsEig K⟦S, S⟧ := by
  let πS : S → ℝ := π ∘ Subtype.val; let πT : (Sᶜ : Finset ι) → ℝ := π ∘ Subtype.val
  have hπS : ∀ i : S, 0 < πS i := fun i ↦ hK.pi_pos i.1
  have hπT : ∀ j : (Sᶜ : Finset ι), 0 < πT j := fun j ↦ hK.pi_pos j.1
  have hπT_ne : ∀ j : (Sᶜ : Finset ι), πT j ≠ 0 := fun j ↦ (hπT j).ne'
  let V := rcmcMatrix .typeA K S; let v := V *ᵥ u
  let uS : S → ℝ := fun i ↦ u i.1; let uT : (Sᶜ : Finset ι) → ℝ := fun j ↦ u j.1
  let vT : (Sᶜ : Finset ι) → ℝ := fun j ↦ v j.1
  let VTT := rcmcVTT .typeA K S; let M := rcmcM K S
  let R := piSqrt πT VTT; let RM := piSqrt πT M
  have hdet := (Matrix.isUnit_iff_isUnit_det K⟦S, S⟧).mp hS
  obtain ⟨huS, _⟩ := eigenpair_blocks S hu
  have hv_qssa := (mem_qssaSubspace_iff_submatrix_eq hS v).mp
    (rcmcMatrix_mulVec_mem_qssaSubspace hK .typeA hS u)
  obtain ⟨hadjS, hadjT⟩ := piAdjoint_rcmcOmega hK.pi_ne_zero hK.isPiSelfAdjoint S
  have hdecomp : (1 - V) *ᵥ u =
      piAdjoint πT π (rcmcOmega K S) *ᵥ (uT - vT) + lam • padFast S (K⟦S, S⟧⁻¹ *ᵥ uS) := by
    have hKinv_eq : uS + (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) *ᵥ uT = lam • (K⟦S, S⟧⁻¹ *ᵥ uS) := by
      have h := congrArg (K⟦S, S⟧⁻¹ *ᵥ ·) huS
      rwa [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h
    ext i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    by_cases hi : i ∈ S
    · let iS : S := ⟨i, hi⟩
      have hadj_i := congrFun (congrArg (· *ᵥ (uT - vT)) hadjS) iS
      rw [Matrix.neg_mulVec, Pi.neg_apply] at hadj_i
      have hv_eq : (V *ᵥ u) i = -(((K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) *ᵥ vT) iS) := by
        simpa [v, vT, Matrix.mulVec_mulVec] using congrFun hv_qssa iS
      have hk_i := congrFun hKinv_eq iS
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uS] at hk_i ⊢
      rw [show (piAdjoint πT π (rcmcOmega K S) *ᵥ (uT - vT)) i = _ from hadj_i, hv_eq,
        show padFast S (K⟦S, S⟧⁻¹ *ᵥ uS) i = (K⟦S, S⟧⁻¹ *ᵥ uS) iS by simp [padFast, hi, iS],
        Matrix.mulVec_sub]
      simp only [Pi.sub_apply]; linarith
    · let jT : (Sᶜ : Finset ι) := ⟨i, Finset.mem_compl.mpr hi⟩
      have hadj_j := congrFun (congrArg (· *ᵥ (uT - vT)) hadjT) jT
      rw [Matrix.one_mulVec] at hadj_j
      rw [show (piAdjoint πT π (rcmcOmega K S) *ᵥ (uT - vT)) i = (uT - vT) jT from hadj_j,
        show padFast S (K⟦S, S⟧⁻¹ *ᵥ uS) i = 0 by simp [padFast, hi], smul_zero, add_zero]; rfl
  have hM_psd : IsPiPosSemidef πT M :=
    (rcmcM_isPiPosDef hK.pi_pos hK.isPiSelfAdjoint S).isPiPosSemidef
  have hRR : R * R = VTT := piSqrt_mul_piSqrt hπT (rcmcVTT_isPiPosDef hK .typeA hS).isPiPosSemidef
  have hRMRM : RM * RM = M := piSqrt_mul_piSqrt hπT hM_psd
  have hRadj := (isPiSelfAdjoint_iff_piAdjoint hπT_ne R).mp
    (isPiPosSemidef_piSqrt hπT VTT).isPiSelfAdjoint
  have hRMadj := (isPiSelfAdjoint_iff_piAdjoint hπT_ne RM).mp
    (isPiPosSemidef_piSqrt hπT M).isPiSelfAdjoint
  have hRMR_psd : IsPiPosSemidef πT (R * M * R) := by
    simpa only [hRadj] using hM_psd.piAdjoint_mul_mul hπT hπT R
  obtain ⟨_, hRMR1, _⟩ := lem_order_M_VTT_rephrase hK .typeA hS
  have hnorm_RMR : piOpNorm πT πT (RM * R) ≤ 1 := by
    refine piOpNorm_le_one_of_piAdjoint_mul hπT hπT (RM * R) ?_ ?_
    all_goals
      rw [piAdjoint_mul πT hπT_ne πT, hRadj, hRMadj,
        show R * RM * (RM * R) = R * (RM * RM) * R by simp only [Matrix.mul_assoc], hRMRM]
    exacts [hRMR_psd, hRMR1]
  have hnorm_ROmega : piOpNorm πT π (R * rcmcOmega K S) ≤ 1 := by
    refine piOpNorm_le_one_of_mul_piAdjoint hπT hK.pi_pos (R * rcmcOmega K S) ?_ ?_
    all_goals
      rw [piAdjoint_mul πT hπT_ne π, hRadj,
        show R * rcmcOmega K S * (piAdjoint πT π (rcmcOmega K S) * R) =
          R * (rcmcOmega K S * piAdjoint πT π (rcmcOmega K S)) * R by simp only [Matrix.mul_assoc],
        ← rcmcM_eq_rcmcOmega_mul_piAdjoint hK.pi_ne_zero hK.isPiSelfAdjoint S]
    exacts [hRMR_psd, hRMR1]
  have hnorm_Kinv : piOpNorm πS πS K⟦S, S⟧⁻¹ = (minAbsEig K⟦S, S⟧)⁻¹ :=
    piOpNorm_inv_eq_inv_minAbsEig hπS (hK.isPiSelfAdjoint.submatrix Subtype.val)
  let z := padFast S (K⟦S, S⟧⁻¹ *ᵥ πS)
  have hz_norm : piNorm π z ≤ (minAbsEig K⟦S, S⟧)⁻¹ := by
    rw [piNorm_padFast_eq π S]
    refine (piNorm_mulVec_le hπS hπS _ _).trans ?_
    rw [hnorm_Kinv]
    calc (minAbsEig K⟦S, S⟧)⁻¹ * piNorm πS πS
        ≤ (minAbsEig K⟦S, S⟧)⁻¹ * piNorm π π :=
          mul_le_mul_of_nonneg_left (piNorm_submatrix_le hK.pi_nonneg S π)
            (inv_nonneg.mpr (minAbsEig_nonneg _))
      _ = (minAbsEig K⟦S, S⟧)⁻¹ := by rw [hK.piNorm_pi_eq_one, mul_one]
  have hterm1 : piNorm π (piAdjoint πT π (rcmcOmega K S) *ᵥ (uT - vT)) ≤
      piOpNorm π π (rcmcCommutator K π u) * (minAbsEig K⟦S, S⟧)⁻¹ := by
    rw [piNorm_piAdjoint_mulVec hK.pi_pos hπT hM_psd
        (rcmcM_eq_rcmcOmega_mul_piAdjoint hK.pi_ne_zero hK.isPiSelfAdjoint S).symm,
      sub_vT_eq_rcmcVTT_mulVec_commutator hK hS u,
      show rcmcVTT .typeA K S = R * R from hRR.symm,
      show RM *ᵥ ((R * R) *ᵥ (rcmcOmega K S *ᵥ (rcmcCommutator K π u *ᵥ z))) =
        (RM * R) *ᵥ ((R * rcmcOmega K S) *ᵥ (rcmcCommutator K π u *ᵥ z)) by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]]
    calc piNorm πT ((RM * R) *ᵥ ((R * rcmcOmega K S) *ᵥ (rcmcCommutator K π u *ᵥ z)))
        ≤ piOpNorm πT πT (RM * R) * (piOpNorm πT π (R * rcmcOmega K S) *
            (piOpNorm π π (rcmcCommutator K π u) * piNorm π z)) :=
          (piNorm_mulVec_le hπT hπT _ _).trans (mul_le_mul_of_nonneg_left
            ((piNorm_mulVec_le hπT hK.pi_pos _ _).trans (mul_le_mul_of_nonneg_left
              (piNorm_mulVec_le hK.pi_pos hK.pi_pos _ _) (piOpNorm_nonneg _ _ _)))
            (piOpNorm_nonneg _ _ _))
      _ ≤ 1 * (1 * (piOpNorm π π (rcmcCommutator K π u) * (minAbsEig K⟦S, S⟧)⁻¹)) :=
          mul_le_mul hnorm_RMR (mul_le_mul hnorm_ROmega
            (mul_le_mul_of_nonneg_left hz_norm (piOpNorm_nonneg _ _ _))
            (mul_nonneg (piOpNorm_nonneg _ _ _) (piNorm_nonneg _ _)) zero_le_one)
            (mul_nonneg (piOpNorm_nonneg _ _ _) (mul_nonneg (piOpNorm_nonneg _ _ _)
              (piNorm_nonneg _ _))) zero_le_one
      _ = piOpNorm π π (rcmcCommutator K π u) * (minAbsEig K⟦S, S⟧)⁻¹ := by ring
  have hterm2 : piNorm π (lam • padFast S (K⟦S, S⟧⁻¹ *ᵥ uS)) ≤
      |lam| * piNorm π u * (minAbsEig K⟦S, S⟧)⁻¹ := by
    rw [piNorm_smul, piNorm_padFast_eq π S]
    calc |lam| * piNorm πS (K⟦S, S⟧⁻¹ *ᵥ uS)
        ≤ |lam| * (piOpNorm πS πS K⟦S, S⟧⁻¹ * piNorm πS uS) :=
          mul_le_mul_of_nonneg_left (piNorm_mulVec_le hπS hπS _ _) (abs_nonneg _)
      _ ≤ |lam| * ((minAbsEig K⟦S, S⟧)⁻¹ * piNorm π u) := by
          rw [hnorm_Kinv]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (piNorm_submatrix_le hK.pi_nonneg S u) (inv_nonneg.mpr (minAbsEig_nonneg _)))
            (abs_nonneg _)
      _ = |lam| * piNorm π u * (minAbsEig K⟦S, S⟧)⁻¹ := by ring
  rw [hdecomp, div_eq_mul_inv, add_mul, add_comm (|lam| * _ * _)]
  exact (piNorm_add_le hK.pi_nonneg _ _).trans (add_le_add hterm1 hterm2)

/-- **`§4.3` unnumbered lemma (`main.tex:956-1053`, with required `piNorm π u = 1`)**: for an
eigenpair `(lam, u)` of `K` with `‖u‖_π = 1`,
`‖(1 - V_A) u‖_π ≤ (|lam| + ‖Δ‖_π) / σ(K_{SS})`. -/
theorem lem_bound_one_sub_V_typeA_commutator {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {lam : ℝ} {u : ι → ℝ}
    (hu : K *ᵥ u = lam • u) (hnorm : piNorm π u = 1) :
    piNorm π ((1 - rcmcMatrix .typeA K S) *ᵥ u) ≤
      (|lam| + piOpNorm π π (rcmcCommutator K π u)) / minAbsEig K⟦S, S⟧ := by
  simpa [hnorm] using lem_bound_one_sub_V_typeA_commutator_homog hK hS hu

/-- Homogeneous commutator operator-norm bound (`§4.3`, `main.tex:1087-1114` homogenized):
for any eigenpair `K *ᵥ u = lam • u`, `‖Δ‖_π ≤ √(2 ‖Π⁻¹ K‖_{∞,off} |lam|) ‖u‖_π`. -/
theorem lem_bound_commutator_homog {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {lam : ℝ} {u : ι → ℝ} (hu : K *ᵥ u = lam • u) :
    piOpNorm π π (rcmcCommutator K π u) ≤
      Real.sqrt (2 * offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) * |lam|) * piNorm π u := by
  let Δ := rcmcCommutator K π u
  have hPi_inv : (Matrix.diagonal π)⁻¹ = Matrix.diagonal (fun i ↦ (π i)⁻¹) :=
    Matrix.inv_eq_right_inv <| by
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hK.pi_ne_zero i)]
      · simp [hij]
  have htr_eq : (piAdjoint π π Δ * Δ).trace =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        ((π i)⁻¹ * K i j) * (-graphLaplacian K π i j) * (u i / π i - u j / π j) ^ 2 := by
    rw [piAdjoint_rcmcCommutator hK u, Matrix.neg_mul, Matrix.trace_neg]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      show -(Δ i i * Δ i i) = 0 by simp [Δ], zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Δ, rcmcCommutator_apply, graphLaplacian_apply]
    have h1 : K j i = K i j * π j * (π i)⁻¹ := by
      field_simp [hK.pi_ne_zero i]; linarith [hK.detailedBalance j i]
    rw [h1]; ring
  have htr_le : (piAdjoint π π Δ * Δ).trace ≤
      offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) * (-2 * piInner π u (K *ᵥ u)) := by
    rw [htr_eq, lem_laplacian_quadratic hK u]
    have hrew : -2 * ((1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          graphLaplacian K π i j * (u i / π i - u j / π j) ^ 2) =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          (-graphLaplacian K π i j) * (u i / π i - u j / π j) ^ 2 := by
      rw [← mul_assoc, show (-2 : ℝ) * (1 / 2) = -1 by norm_num, neg_one_mul,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hentry : (π i)⁻¹ * K i j ≤ offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) := by
      have habs := abs_le_offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) hij
      rw [hPi_inv, Matrix.diagonal_mul] at habs
      simpa only [hPi_inv] using (le_abs_self _).trans habs
    have hL_nn : 0 ≤ -graphLaplacian K π i j := by
      rw [graphLaplacian_apply, neg_neg]
      exact mul_nonneg (hK.isMetzler.offDiag hij) (hK.pi_nonneg j)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hentry hL_nn) (sq_nonneg _)
  have hinner_eq : -2 * piInner π u (K *ᵥ u) ≤ 2 * |lam| * piNorm π u ^ 2 := by
    rw [hu, piInner_smul_right, ← piNorm_sq hK.pi_nonneg]
    nlinarith [neg_le_abs lam, sq_nonneg (piNorm π u)]
  have hoff := offDiagInfNorm_nonneg ((Matrix.diagonal π)⁻¹ * K)
  have hsq_le : piOpNorm π π Δ ^ 2 ≤
      (Real.sqrt (2 * offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) * |lam|) * piNorm π u) ^ 2 := by
    have h1 := (piOpNorm_sq_le_trace_piAdjoint_mul_self hK.pi_pos hK.pi_pos Δ).trans htr_le
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hoff) (abs_nonneg _))]
    nlinarith [h1, hinner_eq]
  have hrhs_nn : 0 ≤
      Real.sqrt (2 * offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) * |lam|) * piNorm π u :=
    mul_nonneg (Real.sqrt_nonneg _) (piNorm_nonneg _ _)
  rw [← Real.sqrt_sq (piOpNorm_nonneg π π Δ), ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq_le

/-- **`§4.3` unnumbered lemma (`main.tex:1087-1114`, with required `piNorm π u = 1`; see
`counterexample_commutator_unnormalized_eigenvector`)**: for an eigenpair `(lam, u)` of `K` with
`‖u‖_π = 1`, `‖Δ‖_π ≤ √(2 ‖Π⁻¹ K‖_{∞,off} |lam|)`. -/
theorem lem_bound_commutator {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {lam : ℝ} {u : ι → ℝ} (hu : K *ᵥ u = lam • u)
    (hnorm : piNorm π u = 1) :
    piOpNorm π π (rcmcCommutator K π u) ≤
      Real.sqrt (2 * offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) * |lam|) := by
  simpa [hnorm] using lem_bound_commutator_homog hK hu

/-- Stationary-mode identity (`lam = 0`): if `K *ᵥ u = 0`, then `(1 - V) *ᵥ u = 0` on both Types A
and B, so `(V - exp(t • K)) *ᵥ u = 0`. -/
theorem one_sub_rcmcMatrix_mulVec_eq_zero_of_mulVec_eq_zero (ty : RCMCType) {K : Matrix ι ι ℝ}
    {π : ι → ℝ} (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {u : ι → ℝ}
    (hu : K *ᵥ u = 0) : (1 - rcmcMatrix ty K S) *ᵥ u = 0 := by
  have hu0 : K *ᵥ u = (0 : ℝ) • u := by rw [hu, zero_smul]
  have hnorm0 : piNorm π ((1 - rcmcMatrix ty K S) *ᵥ u) ≤ 0 := by
    cases ty with
    | typeA =>
      have hcomm0 : piOpNorm π π (rcmcCommutator K π u) = 0 :=
        le_antisymm (by simpa using lem_bound_commutator_homog hK hu0) (piOpNorm_nonneg _ _ _)
      simpa [hcomm0] using lem_bound_one_sub_V_typeA_commutator_homog hK hS hu0
    | typeB =>
      simpa using lem_bound_one_sub_V_typeB_homog hK hS hu0
  exact (piNorm_eq_zero_iff hK.pi_pos).mp (le_antisymm hnorm0 (piNorm_nonneg _ _))

/-- **`lem:bound-on-Vu` part 1 (`main.tex:676-681`)**: Type A fast/slow eigenvector bounds
(`lam ≠ 0` for `‖V_A u‖_π ≤ ρ(D) / |lam|`). -/
theorem lem_bound_on_Vu_typeA {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {lam : ℝ} {u : ι → ℝ}
    (hu : K *ᵥ u = lam • u) (hnorm : piNorm π u = 1) :
    (lam ≠ 0 → piNorm π (rcmcMatrix .typeA K S *ᵥ u) ≤ (schurComplement K S).perronRoot / |lam|) ∧
      piNorm π ((1 - rcmcMatrix .typeA K S) *ᵥ u) ≤
        (|lam| + Real.sqrt (2 * offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) * |lam|)) /
          minAbsEig K⟦S, S⟧ := by
  refine ⟨fun hlam ↦ lem_bound_on_Vu_both .typeA hK hS hlam hu hnorm, ?_⟩
  exact (lem_bound_one_sub_V_typeA_commutator hK hS hu hnorm).trans
    (div_le_div_of_nonneg_right (add_le_add_right (lem_bound_commutator hK hu hnorm) _)
      (minAbsEig_nonneg _))

/-- **`lem:bound-on-Vu` part 2 (`main.tex:682-688`)**: Type B fast/slow eigenvector bounds
(`lam ≠ 0` for `‖V_B u‖_π ≤ ρ(D) / |lam|`). -/
theorem lem_bound_on_Vu_typeB {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {lam : ℝ} {u : ι → ℝ}
    (hu : K *ᵥ u = lam • u) (hnorm : piNorm π u = 1) :
    (lam ≠ 0 → piNorm π (rcmcMatrix .typeB K S *ᵥ u) ≤ (schurComplement K S).perronRoot / |lam|) ∧
      piNorm π ((1 - rcmcMatrix .typeB K S) *ᵥ u) ≤ |lam| / minAbsEig K⟦S, S⟧ :=
  ⟨fun hlam ↦ lem_bound_on_Vu_both .typeB hK hS hlam hu hnorm,
    lem_bound_one_sub_V_typeB hK hS hu hnorm⟩

/-- **`lem:bound-on-Vu` (`main.tex:671-689`)**: combined fast/slow eigenvector bounds for Types A
and B (`lam ≠ 0` for `‖V u‖_π`; see `counterexample_vu_bound_zero_eigenvalue`). -/
theorem lem_bound_on_Vu {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {lam : ℝ} {u : ι → ℝ}
    (hu : K *ᵥ u = lam • u) (hnorm : piNorm π u = 1) :
    (lam ≠ 0 → piNorm π (rcmcMatrix .typeA K S *ᵥ u) ≤ (schurComplement K S).perronRoot / |lam|) ∧
      piNorm π ((1 - rcmcMatrix .typeA K S) *ᵥ u) ≤
        (|lam| + Real.sqrt (2 * offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) * |lam|)) /
          minAbsEig K⟦S, S⟧ ∧
      (lam ≠ 0 → piNorm π (rcmcMatrix .typeB K S *ᵥ u) ≤ (schurComplement K S).perronRoot / |lam|) ∧
      piNorm π ((1 - rcmcMatrix .typeB K S) *ᵥ u) ≤ |lam| / minAbsEig K⟦S, S⟧ :=
  ⟨(lem_bound_on_Vu_typeA hK hS hu hnorm).1, (lem_bound_on_Vu_typeA hK hS hu hnorm).2,
    (lem_bound_on_Vu_typeB hK hS hu hnorm).1, (lem_bound_on_Vu_typeB hK hS hu hnorm).2⟩

/-! ### 4. Main Error Theorem (`thm:error-main`) and Optimal Time Corollary (`def:t`) -/

/-- Fast-mode spectral bound coefficient `α_k` (, `main.tex:713`):
`ρ(D) / |λ| + exp(t λ)` (equal to `1` at `λ = 0` via totalized division). -/
def rcmcAlpha (K : Matrix ι ι ℝ) (S : Finset ι) (t lam : ℝ) : ℝ :=
  (schurComplement K S).perronRoot / |lam| + Real.exp (t * lam)

/-- Definitional expansion of `rcmcAlpha`. -/
theorem rcmcAlpha_def (K : Matrix ι ι ℝ) (S : Finset ι) (t lam : ℝ) :
    rcmcAlpha K S t lam = (schurComplement K S).perronRoot / |lam| + Real.exp (t * lam) := by rfl

/-- At `lam = 0`, `rcmcAlpha K S t 0 = 1`. -/
@[simp, grind =] theorem rcmcAlpha_zero (K : Matrix ι ι ℝ) (S : Finset ι) (t : ℝ) :
    rcmcAlpha K S t 0 = 1 := by simp [rcmcAlpha_def]

/-- Piecewise equivalence between `rcmcAlpha` and the explicit `lam = 0` branch. -/
theorem rcmcAlpha_eq_ite (K : Matrix ι ι ℝ) (S : Finset ι) (t lam : ℝ) :
    rcmcAlpha K S t lam =
      if lam = 0 then 1 else (schurComplement K S).perronRoot / |lam| + Real.exp (t * lam) := by
  by_cases h : lam = 0 <;> simp [h, rcmcAlpha_def]

/-- For `lam < 0`, `rcmcAlpha K S t lam = errorAlpha (schurComplement K S).perronRoot t lam`. -/
theorem rcmcAlpha_eq_errorAlpha_of_neg (K : Matrix ι ι ℝ) (S : Finset ι) (t : ℝ) {lam : ℝ}
    (hlam : lam < 0) :
    rcmcAlpha K S t lam = errorAlpha (schurComplement K S).perronRoot t lam := by
  rw [rcmcAlpha_def, errorAlpha_def, abs_of_neg hlam, div_neg, neg_div]

/-- Slow-mode spectral bound coefficient `β_k` (, `main.tex:715-718`). -/
def rcmcBeta (ty : RCMCType) (K : Matrix ι ι ℝ) (π : ι → ℝ) (S : Finset ι) (t lam : ℝ) : ℝ :=
  match ty with
  | .typeA => (|lam| + Real.sqrt (2 * offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) * |lam|)) /
      minAbsEig K⟦S, S⟧ + 1 - Real.exp (t * lam)
  | .typeB => |lam| / minAbsEig K⟦S, S⟧ + 1 - Real.exp (t * lam)

/-- Definitional expansion of `rcmcBeta`. -/
theorem rcmcBeta_def (ty : RCMCType) (K : Matrix ι ι ℝ) (π : ι → ℝ) (S : Finset ι) (t lam : ℝ) :
    rcmcBeta ty K π S t lam = match ty with
      | .typeA => (|lam| + Real.sqrt (2 * offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) * |lam|)) /
          minAbsEig K⟦S, S⟧ + 1 - Real.exp (t * lam)
      | .typeB => |lam| / minAbsEig K⟦S, S⟧ + 1 - Real.exp (t * lam) := by rfl

@[simp, grind =] theorem rcmcBeta_typeA (K : Matrix ι ι ℝ) (π : ι → ℝ) (S : Finset ι)
    (t lam : ℝ) :
    rcmcBeta .typeA K π S t lam =
      (|lam| + Real.sqrt (2 * offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) * |lam|)) /
        minAbsEig K⟦S, S⟧ + 1 - Real.exp (t * lam) := by rfl

@[simp, grind =] theorem rcmcBeta_typeB (K : Matrix ι ι ℝ) (π : ι → ℝ) (S : Finset ι)
    (t lam : ℝ) :
    rcmcBeta .typeB K π S t lam =
      |lam| / minAbsEig K⟦S, S⟧ + 1 - Real.exp (t * lam) := by rfl

@[simp, grind =] theorem rcmcBeta_zero (ty : RCMCType) (K : Matrix ι ι ℝ) (π : ι → ℝ)
    (S : Finset ι) (t : ℝ) : rcmcBeta ty K π S t 0 = 0 := by cases ty <;> simp

/-- For `lam < 0`, `rcmcBeta .typeB K π S t lam = errorBeta (minAbsEig K⟦S, S⟧) t lam`. -/
theorem rcmcBeta_typeB_eq_errorBeta_of_neg (K : Matrix ι ι ℝ) (π : ι → ℝ) (S : Finset ι) (t : ℝ)
    {lam : ℝ} (hlam : lam < 0) :
    rcmcBeta .typeB K π S t lam = errorBeta (minAbsEig K⟦S, S⟧) t lam := by
  rw [rcmcBeta_typeB, errorBeta_def, abs_of_neg hlam]

/-- Core per-eigenmode bound combining `lem:bound-on-V-minus-exp-u` and `lem:bound-on-Vu`,
handling both `lam = 0` (`(V - exp(t K)) u = 0`, `rcmcBeta = 0`) and `lam ≠ 0`. -/
theorem piNorm_rcmcMatrix_sub_exp_mulVec_le (ty : RCMCType) {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {t lam : ℝ}
    (ht : 0 ≤ t) {u : ι → ℝ} (hu : K *ᵥ u = lam • u) (hnorm : piNorm π u = 1) :
    piNorm π ((rcmcMatrix ty K S - NormedSpace.exp (t • K)) *ᵥ u) ≤
      min 1 (min (rcmcAlpha K S t lam) (rcmcBeta ty K π S t lam)) := by
  by_cases hlam : lam = 0
  · subst hlam
    have hV0 := one_sub_rcmcMatrix_mulVec_eq_zero_of_mulVec_eq_zero ty hK hS (by simpa using hu)
    have hVu : rcmcMatrix ty K S *ᵥ u = u := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hV0; exact hV0.symm
    have hEu : NormedSpace.exp (t • K) *ᵥ u = u := by
      simpa using exp_smul_mulVec_of_mulVec_eq_smul K t 0 hu
    simp [Matrix.sub_mulVec, hVu, hEu]
  · have hbound := lem_bound_on_V_minus_exp_u ty hK hS ht hu hnorm
    obtain ⟨hVA, h1VA, hVB, h1VB⟩ := lem_bound_on_Vu hK hS hu hnorm
    refine hbound.trans (min_le_min le_rfl (min_le_min ?_ ?_))
    · rw [rcmcAlpha_def]
      cases ty
      · exact add_le_add_left (hVA hlam) _
      · exact add_le_add_left (hVB hlam) _
    · cases ty
      · rw [rcmcBeta_typeA]; linarith [h1VA]
      · rw [rcmcBeta_typeB]; linarith [h1VB]

/-- **`thm:error-main` pointwise bound (, `main.tex:702-722`)**: for any
complete `π`-orthonormal eigenbasis `(u, lam)` of `K`, `t ≥ 0`, and `p ∈ Δ_n`,
`Err_{S,t}(p) ≤ min {∑_k (|⟨u_k, p⟩_π| / ‖p‖_π) min {1, α_k, β_k}, 1}`. -/
theorem thm_error_main_pointwise (ty : RCMCType) [Nonempty ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {u : κ → ι → ℝ} (hu_ortho : IsPiOrthonormal π u)
    (hcard : Fintype.card κ = Fintype.card ι) (lam : κ → ℝ)
    (hu_eig : ∀ k : κ, K *ᵥ u k = lam k • u k) {t : ℝ} (ht : 0 ≤ t) {p : ι → ℝ}
    (hp : p ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))) :
    rcmcError ty K π hK.pi_pos S t p ≤
      min (∑ k : κ, (|piInner π (u k) p| / piNorm π p) *
        min 1 (min (rcmcAlpha K S t (lam k)) (rcmcBeta ty K π S t (lam k)))) 1 := by
  refine le_min ?_ (lem_error_uniform_bound ty hK hS ht hp)
  refine (rcmcError_le_unprojected ty hK S ht hp).trans ?_
  refine (lem_error_expand_pointwise hK.pi_pos hu_ortho hcard _ K t p).trans ?_
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
    (div_nonneg (abs_nonneg _) (piNorm_nonneg _ _))
  have hnorm_k : piNorm π (u k) = 1 := by
    rw [piNorm_def, (isPiOrthonormal_def π u).mp hu_ortho k k]; simp
  exact piNorm_rcmcMatrix_sub_exp_mulVec_le ty hK hS ht (hu_eig k) hnorm_k

/-- **`thm:error-main` expectation bound (`main.tex:709`)**: for any complete `π`-orthonormal
eigenbasis `(u, lam)` of `K` and `t ≥ 0`,
`𝔼_p[Err_{S,t}(p)] ≤ min {√(n⁻¹ ∑_k min {1, α_k, β_k}^2), 1}`. -/
theorem thm_error_main_expectation (ty : RCMCType) [Nonempty ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {u : κ → ι → ℝ} (hu_ortho : IsPiOrthonormal π u)
    (hcard : Fintype.card κ = Fintype.card ι) (lam : κ → ℝ)
    (hu_eig : ∀ k : κ, K *ᵥ u k = lam k • u k) {t : ℝ} (ht : 0 ≤ t) :
    uniformVertexExpectation (rcmcError ty K π hK.pi_pos S t) ≤
      min (Real.sqrt ((Fintype.card ι : ℝ)⁻¹ *
        ∑ k : κ, min 1 (min (rcmcAlpha K S t (lam k)) (rcmcBeta ty K π S t (lam k))) ^ 2)) 1 := by
  refine le_min ?_ ?_
  · refine (uniformVertexExpectation_mono fun p hp ↦
        rcmcError_le_unprojected ty hK S ht hp).trans ?_
    refine (lem_error_expand_expectation hK.pi_pos hu_ortho hcard _ K t).trans ?_
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
      (by positivity))
    have hnorm_k : piNorm π (u k) = 1 := by
      rw [piNorm_def, (isPiOrthonormal_def π u).mp hu_ortho k k]; simp
    exact pow_le_pow_left₀ (piNorm_nonneg _ _)
      (piNorm_rcmcMatrix_sub_exp_mulVec_le ty hK hS ht (hu_eig k) hnorm_k) 2
  · have h1 : uniformVertexExpectation (fun _ : ι → ℝ ↦ (1 : ℝ)) = 1 := by
      rw [uniformVertexExpectation_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    exact (uniformVertexExpectation_mono fun p hp ↦
      lem_error_uniform_bound ty hK hS ht hp).trans_eq h1

/-- Specialization of `thm_error_main_pointwise` to `piEigenvector₀` and `piEigenvalues₀`. -/
theorem thm_error_main_pointwise₀ (ty : RCMCType) [Nonempty ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {t : ℝ} (ht : 0 ≤ t)
    {p : ι → ℝ} (hp : p ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))) :
    let u := piEigenvector₀ π K hK.pi_pos hK.isPiSelfAdjoint
    let lam := piEigenvalues₀ π K hK.pi_pos hK.isPiSelfAdjoint
    rcmcError ty K π hK.pi_pos S t p ≤
      min (∑ k : Fin (Fintype.card ι), (|piInner π (u k) p| / piNorm π p) *
        min 1 (min (rcmcAlpha K S t (lam k)) (rcmcBeta ty K π S t (lam k)))) 1 :=
  thm_error_main_pointwise ty hK hS (isPiOrthonormal_piEigenvector₀ hK.pi_pos hK.isPiSelfAdjoint)
    (Fintype.card_fin _) _ (mulVec_piEigenvector₀ hK.pi_pos hK.isPiSelfAdjoint) ht hp

/-- Specialization of `thm_error_main_expectation` to `piEigenvector₀` and `piEigenvalues₀`. -/
theorem thm_error_main_expectation₀ (ty : RCMCType) [Nonempty ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {t : ℝ} (ht : 0 ≤ t) :
    let lam := piEigenvalues₀ π K hK.pi_pos hK.isPiSelfAdjoint
    uniformVertexExpectation (rcmcError ty K π hK.pi_pos S t) ≤
      min (Real.sqrt ((Fintype.card ι : ℝ)⁻¹ *
        ∑ k : Fin (Fintype.card ι),
          min 1 (min (rcmcAlpha K S t (lam k)) (rcmcBeta ty K π S t (lam k))) ^ 2)) 1 :=
  thm_error_main_expectation ty hK hS (isPiOrthonormal_piEigenvector₀ hK.pi_pos hK.isPiSelfAdjoint)
    (Fintype.card_fin _) _ (mulVec_piEigenvector₀ hK.pi_pos hK.isPiSelfAdjoint) ht

/-- **`eq:minimize-error-problem` (`main.tex:730-740`)**: on Type B, when `0 < ρ(D)` and
`0 < σ(K_{SS})`, `𝔼_p[Err_{S,t}(p)] ≤ min 1 (optimalErrorObj ρ(D) σ(K_{SS}) t)`. -/
theorem cor_typeB_expectation_le_optimalErrorObj [Nonempty ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    (ha : 0 < (schurComplement K S).perronRoot) (hb : 0 < minAbsEig K⟦S, S⟧) {t : ℝ}
    (ht : 0 ≤ t) :
    uniformVertexExpectation (rcmcError .typeB K π hK.pi_pos S t) ≤
      min 1 (optimalErrorObj (schurComplement K S).perronRoot (minAbsEig K⟦S, S⟧) t) := by
  let a := (schurComplement K S).perronRoot; let b := minAbsEig K⟦S, S⟧
  let f := optimalErrorObj a b t
  let u := piEigenvector₀ π K hK.pi_pos hK.isPiSelfAdjoint
  let lam := piEigenvalues₀ π K hK.pi_pos hK.isPiSelfAdjoint
  have hf_pos : 0 < f := optimalErrorObj_pos ha hb ht
  have hexp := thm_error_main_expectation₀ .typeB hK hS ht
  refine le_min (hexp.trans (min_le_right _ _)) ?_
  refine (hexp.trans (min_le_left _ _)).trans ?_
  have hk_nonneg (k : Fin (Fintype.card ι)) :
      0 ≤ min 1 (min (rcmcAlpha K S t (lam k)) (rcmcBeta .typeB K π S t (lam k))) := by
    have hnorm_k : piNorm π (u k) = 1 := by
      rw [piNorm_def, (isPiOrthonormal_def π u).mp
        (isPiOrthonormal_piEigenvector₀ hK.pi_pos hK.isPiSelfAdjoint) k k]; simp
    exact (piNorm_nonneg _ _).trans (piNorm_rcmcMatrix_sub_exp_mulVec_le .typeB hK hS ht
      (mulVec_piEigenvector₀ hK.pi_pos hK.isPiSelfAdjoint k) hnorm_k)
  have hk (k : Fin (Fintype.card ι)) :
      min 1 (min (rcmcAlpha K S t (lam k)) (rcmcBeta .typeB K π S t (lam k))) ≤ f := by
    have hlam_mem : lam k ∈ spectrum ℝ K := by
      dsimp only [lam]; rw [← piEigenvalues_eq_piEigenvalues₀ hK.pi_pos hK.isPiSelfAdjoint]
      exact piEigenvalues_mem_spectrum_real hK.pi_pos hK.isPiSelfAdjoint _
    rcases eq_or_lt_of_le (hK.spectrum_nonpos hlam_mem) with h0 | hneg
    · exact (min_le_right _ _).trans
        ((min_le_right _ _).trans (by rw [h0, rcmcBeta_zero]; exact hf_pos.le))
    · rw [rcmcAlpha_eq_errorAlpha_of_neg K S t hneg,
        rcmcBeta_typeB_eq_errorBeta_of_neg K π S t hneg]
      exact (min_le_right _ _).trans (min_errorAlpha_errorBeta_le_optimalErrorObj ha hb ht hneg)
  have hsum_sq : (∑ k : Fin (Fintype.card ι),
      min 1 (min (rcmcAlpha K S t (lam k)) (rcmcBeta .typeB K π S t (lam k))) ^ 2) ≤
      (Fintype.card ι : ℝ) * f ^ 2 := by
    calc (∑ k : Fin (Fintype.card ι), _)
        ≤ ∑ _k : Fin (Fintype.card ι), f ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (hk_nonneg k) (hk k) 2
      _ = (Fintype.card ι : ℝ) * f ^ 2 := by simp [Finset.card_univ, nsmul_eq_mul]
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ∑ k : Fin (Fintype.card ι), _)
      ≤ Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * f ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
    _ = f := by rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul, Real.sqrt_sq hf_pos.le]

/-- **`def:t` (`main.tex:741-746`)**: the optimal reference time
`t* = optimalTime ρ(D) σ(K_{SS}) = ln 2 / √(σ(K_{SS}) ρ(D))` globally minimizes
`optimalErrorObj ρ(D) σ(K_{SS}) t` over `0 ≤ t`, giving
`𝔼_p[Err_{S, t*}(p)] ≤ min 1 (√(ρ(D) / σ(K_{SS})) + 1 / 2)`. -/
theorem cor_typeB_optimalTime [Nonempty ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    (ha : 0 < (schurComplement K S).perronRoot) (hb : 0 < minAbsEig K⟦S, S⟧) :
    let a := (schurComplement K S).perronRoot; let b := minAbsEig K⟦S, S⟧
    let tStar := optimalTime a b
    tStar = Real.log 2 / Real.sqrt (b * a) ∧ 0 < tStar ∧
      uniformVertexExpectation (rcmcError .typeB K π hK.pi_pos S tStar) ≤
        min 1 (Real.sqrt (a / b) + 1 / 2) ∧
      (∀ t : ℝ, 0 ≤ t → optimalErrorObj a b tStar ≤ optimalErrorObj a b t) := by
  intro a b tStar
  have htStar_pos : 0 < tStar := optimalTime_pos ha hb
  refine ⟨by dsimp only [tStar]; rw [optimalTime_def, mul_comm a b], htStar_pos, ?_,
    fun t ht ↦ optimalErrorObj_optimalTime_le ha hb ht⟩
  have hcor := cor_typeB_expectation_le_optimalErrorObj hK hS ha hb htStar_pos.le
  rwa [show optimalErrorObj (schurComplement K S).perronRoot (minAbsEig K⟦S, S⟧) tStar =
    Real.sqrt (a / b) + 1 / 2 from optimalErrorObj_optimalTime ha hb] at hcor

/-! ### 5. Concrete `Fin 3` Positive Witness -/

/-- Concrete `Fin 3` witness verifying `thm_error_main_pointwise₀`,
`thm_error_main_expectation₀`, `cor_typeB_optimalTime`, and `rcmcError_typeA_eq` on a genuine
3-state reversible rate constant matrix with `S = {0}`, `ρ(D) > 0`, and `σ(K_{SS}) = 3 > 0`. -/
theorem errorAnalysis_pos_witness_fin_three :
    let π : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-3 : ℝ), 3, 3], ![2, -4, 2], ![1, 1, -5]]
    let S : Finset (Fin 3) := {0}
    let D := schurComplement K S
    let a := D.perronRoot; let b := minAbsEig K⟦S, S⟧; let tStar := optimalTime a b
    let u := piEigenvector₀ π K (by intro i; fin_cases i <;> norm_num [π])
      ((isPiSelfAdjoint_def _ _).mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [K, π] <;> norm_num)
    let lam := piEigenvalues₀ π K (by intro i; fin_cases i <;> norm_num [π])
      ((isPiSelfAdjoint_def _ _).mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [K, π] <;> norm_num)
    IsRateConstantMatrix K π ∧ IsUnit K⟦S, S⟧ ∧ 0 < a ∧ b = 3 ∧ 0 < tStar ∧
      rcmcError .typeA K π (by intro i; fin_cases i <;> norm_num [π]) S tStar (Pi.single 0 1) ≤
        min (∑ k : Fin 3, (|piInner π (u k) (Pi.single 0 1)| / piNorm π (Pi.single 0 1)) *
          min 1 (min (rcmcAlpha K S tStar (lam k)) (rcmcBeta .typeA K π S tStar (lam k)))) 1 ∧
      uniformVertexExpectation (rcmcError .typeB K π
        (by intro i; fin_cases i <;> norm_num [π]) S tStar) ≤
        min 1 (Real.sqrt (a / b) + 1 / 2) := by
  dsimp only
  let π : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-3 : ℝ), 3, 3], ![2, -4, 2], ![1, 1, -5]]
  let S : Finset (Fin 3) := {0}
  have hK : IsRateConstantMatrix K π := by
    refine isRateConstantMatrix_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_,
      fun j ↦ by fin_cases j <;> simp [K, Fin.sum_univ_three] <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [π], by simp [π, Fin.sum_univ_three]; norm_num,
      (isPiSelfAdjoint_def _ _).mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [K, π] <;> norm_num⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [K]
  let i0 : S := ⟨0, Finset.mem_singleton_self 0⟩
  let _ : Unique S := ⟨⟨i0⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  have hS : IsUnit K⟦S, S⟧ := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_unique, Subsingleton.elim (default : S) i0]; change IsUnit (K 0 0); simp [K]
  have hKss_inv : K⟦S, S⟧⁻¹ = (-1 / 3 : ℝ) • (1 : Matrix S S ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; ext r c
    rw [Subsingleton.elim r i0, Subsingleton.elim c i0]
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul]
    rw [Subsingleton.elim (default : S) i0]
    simp only [Matrix.one_apply_eq, mul_one]
    change K 0 0 * (-1 / 3 : ℝ) = 1; simp [K]; norm_num
  have hb_eq : minAbsEig K⟦S, S⟧ = 3 := by
    have hπS : ∀ r : S, 0 < (π ∘ Subtype.val) r := fun r ↦ hK.pi_pos r.1
    have hnorm := piOpNorm_inv_eq_inv_minAbsEig hπS (hK.isPiSelfAdjoint.submatrix Subtype.val)
    rw [hKss_inv, piOpNorm_smul hπS hπS, piOpNorm_one hπS, mul_one] at hnorm
    have h1 : (minAbsEig K⟦S, S⟧)⁻¹ = 1 / 3 := by linarith [show |(-1 / 3 : ℝ)| = 1 / 3 by norm_num]
    simpa using congrArg Inv.inv h1
  have hb_pos : 0 < minAbsEig K⟦S, S⟧ := by rw [hb_eq]; norm_num
  let t1 : (Sᶜ : Finset (Fin 3)) := ⟨1, by decide⟩; let _ : Nonempty (Sᶜ : Finset (Fin 3)) := ⟨t1⟩
  have hD_tr : (schurComplement K S).trace < 0 := by
    have huniv : (Finset.univ : Finset (Sᶜ : Finset (Fin 3))) = {t1, ⟨2, by decide⟩} := by decide
    have hne : t1 ≠ (⟨2, by decide⟩ : (Sᶜ : Finset (Fin 3))) := by decide
    simp only [Matrix.trace, Matrix.diag_apply, huniv, Finset.sum_pair hne, schurComplement_def,
      Matrix.finsetSchurComplement_apply, Matrix.mul_apply, Fintype.sum_unique,
      Subsingleton.elim (default : S) i0, hKss_inv, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    change K 1 1 - K 1 0 * (-1 / 3) * K 0 1 + (K 2 2 - K 2 0 * (-1 / 3) * K 0 2) < 0
    simp [K]; norm_num
  have ha_pos : 0 < (schurComplement K S).perronRoot := by
    have hπT : ∀ j : (Sᶜ : Finset (Fin 3)), 0 < (π ∘ Subtype.val) j := fun j ↦ hK.pi_pos j.1
    have hsa := hK.schurComplement_isPiSelfAdjoint S
    have hsum := trace_eq_sum_piEigenvalues hπT hsa
    obtain ⟨k, _, hk⟩ : ∃ k ∈ (Finset.univ : Finset (Sᶜ : Finset (Fin 3))),
        piEigenvalues (π ∘ Subtype.val) (schurComplement K S) hπT hsa k < 0 := by
      by_contra hall; push Not at hall; linarith [Finset.sum_nonneg hall]
    have hle := piNorm_mulVec_le hπT hπT (schurComplement K S)
      (piEigenvector (π ∘ Subtype.val) (schurComplement K S) hπT hsa k)
    have hnorm_v :
        piNorm (π ∘ Subtype.val)
          (piEigenvector (π ∘ Subtype.val) (schurComplement K S) hπT hsa k) = 1 := by
      rw [piNorm_def, (isPiOrthonormal_def _ _).mp
        (isPiOrthonormal_piEigenvector hπT hsa) k k, ite_eq_left rfl, Real.sqrt_one]
    rw [mulVec_piEigenvector, piNorm_smul, hnorm_v, mul_one,
      piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hπT hsa, abs_of_neg hk] at hle
    linarith
  obtain ⟨_, htStar_pos, hcor_exp, _⟩ := cor_typeB_optimalTime hK hS ha_pos hb_pos
  have hpt := thm_error_main_pointwise₀ .typeA hK hS htStar_pos.le (single_one_mem_stdSimplex 0)
  exact ⟨hK, hS, ha_pos, hb_eq, htStar_pos, hpt, hcor_exp⟩

end ErrorAndLemmas

end Papers.arxiv_2312_05470
