module

/- Source paper attribution (adapted work):
   Title: Function Approximation with Randomly Initialized Neural Networks for Approximate
          Model Reference Adaptive Control
   Creators: Tyler Lekang, Andrew Lamperski
   Source: arXiv:2303.16251 (v1, 2023-03-28), https://arxiv.org/abs/2303.16251
   Copyright: Copyright © 2023 Tyler Lekang, Andrew Lamperski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2303_16251.RandomApprox
public import Papers.arxiv_2303_16251.SupNormBound

/-!
# Multi-Output Random Neural Network Parameterization and Residual Synthesis

Formalizes the multi-output hidden-layer neural regressor vector `Ψ(x)`, linearly parameterized
vector approximation `Θᵀ Ψ(x)`, Euclidean approximation residual bounds on `Metric.closedBall 0
r_ctrl ⊆ K`, and end-to-end high-probability multi-output random neural network residual synthesis
under Lipschitz and bounded-oscillation activation assumptions for `arXiv:2303.16251v1`.

## Main declarations

* Multi-output neural approximation and Euclidean residual bounds: `neuralFeatureVec`,
  `mulVec_transpose_neuralFeatureVec_apply`, `neuralApproxVec`, `mracResidual`,
  `norm_mracResidual_le_sqrt_sum_sq`, `norm_mracResidual_le_on_closedBall`.
* End-to-end multi-output random neural network residual synthesis: `optRandomWeightMatrix`,
  `one_sub_lt_prob_mracResidual_le_of_isLipschitzActOn`,
  `one_sub_lt_prob_mracResidual_le_of_isBoundedOscOn`.

## Source correspondence

* `\label{sec:apx:LMRAC}` (`application.tex:113–191`, `arXiv:2303.16251v1`):
  `neuralFeatureVec` (`\label{eq:pe:Psi}`), `mracResidual`,
  `norm_mracResidual_le_on_closedBall` (`\label{eq:apx:epsf}`),
  `one_sub_lt_prob_mracResidual_le_of_isLipschitzActOn`,
  `one_sub_lt_prob_mracResidual_le_of_isBoundedOscOn`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2303_16251

/-! ### 1. Neural Feature Map, Multi-Output Linear Parameterization, and Residual Bound -/

/-- Hidden-layer neural regressor vector `Ψ(x) = [σ ⟪γ_1, X⟫_ℝ, ..., σ ⟪γ_N, X⟫_ℝ]ᵀ` mapping
`x : EuclideanSpace ℝ (Fin n)` to `Fin N → ℝ`. -/
def neuralFeatureVec {n N : ℕ} (σ : ℝ → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : Fin N → ℝ :=
  fun k ↦ σ ⟪γ k, augInput x⟫_ℝ

theorem neuralFeatureVec_def {n N : ℕ} (σ : ℝ → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) :
    neuralFeatureVec σ γ x = fun k ↦ σ ⟪γ k, augInput x⟫_ℝ := by rfl

@[simp, grind =] theorem neuralFeatureVec_apply {n N : ℕ} (σ : ℝ → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) (k : Fin N) :
    neuralFeatureVec σ γ x k = σ ⟪γ k, augInput x⟫_ℝ := by rfl

/-- Coordinatewise evaluation of `Θᵀ *ᵥ neuralFeatureVec σ γ x` recovers the scalar
single-hidden-layer network `baseApprox σ (fun k ↦ Θ k i) γ x` for each output channel `i`. -/
theorem mulVec_transpose_neuralFeatureVec_apply {n N ℓ : ℕ} (σ : ℝ → ℝ)
    (Θ : Matrix (Fin N) (Fin ℓ) ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin ℓ) :
    (Θᵀ *ᵥ neuralFeatureVec σ γ x) i = baseApprox σ (fun k ↦ Θ k i) γ x := by
  rw [Matrix.mulVec, dotProduct, baseApprox_apply]
  simp [Matrix.transpose_apply]

/-- Multi-output linearly parameterized neural approximation `Θᵀ Ψ(x)` in
`EuclideanSpace ℝ (Fin ℓ)`. -/
def neuralApproxVec {n N ℓ : ℕ} (σ : ℝ → ℝ) (Θ : Matrix (Fin N) (Fin ℓ) ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin ℓ) :=
  WithLp.toLp 2 (Θᵀ *ᵥ neuralFeatureVec σ γ x)

theorem neuralApproxVec_def {n N ℓ : ℕ} (σ : ℝ → ℝ) (Θ : Matrix (Fin N) (Fin ℓ) ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) :
    neuralApproxVec σ Θ γ x = WithLp.toLp 2 (Θᵀ *ᵥ neuralFeatureVec σ γ x) := by rfl

@[simp, grind =] theorem neuralApproxVec_apply {n N ℓ : ℕ} (σ : ℝ → ℝ)
    (Θ : Matrix (Fin N) (Fin ℓ) ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin ℓ) :
    neuralApproxVec σ Θ γ x i = baseApprox σ (fun k ↦ Θ k i) γ x := by
  rw [neuralApproxVec_def, PiLp.toLp_apply, mulVec_transpose_neuralFeatureVec_apply]

/-- Multi-output neural approximation residual `ε_f(x) = f(x) - Θᵀ Ψ(x)` in
`EuclideanSpace ℝ (Fin ℓ)`. -/
def mracResidual {n N ℓ : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ))
    (σ : ℝ → ℝ) (Θ : Matrix (Fin N) (Fin ℓ) ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin ℓ) :=
  f x - neuralApproxVec σ Θ γ x

theorem mracResidual_def {n N ℓ : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (σ : ℝ → ℝ)
    (Θ : Matrix (Fin N) (Fin ℓ) ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    mracResidual f σ Θ γ x = f x - neuralApproxVec σ Θ γ x := by rfl

@[simp, grind =] theorem mracResidual_apply {n N ℓ : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (σ : ℝ → ℝ)
    (Θ : Matrix (Fin N) (Fin ℓ) ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin ℓ) :
    mracResidual f σ Θ γ x i = f x i - baseApprox σ (fun k ↦ Θ k i) γ x := by
  rw [mracResidual_def, PiLp.sub_apply, neuralApproxVec_apply]

/-- Uniform coordinatewise residual bounds `|f x i - baseApprox σ (fun k ↦ Θ k i) γ x| ≤ εBar i`
on `K` imply the Euclidean norm bound `‖mracResidual f σ Θ γ x‖ ≤ √(∑ i, (εBar i) ^ 2)`. -/
theorem norm_mracResidual_le_sqrt_sum_sq {n N ℓ : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {σ : ℝ → ℝ}
    {Θ : Matrix (Fin N) (Fin ℓ) ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {εBar : Fin ℓ → ℝ}
    (hcoord : ∀ i : Fin ℓ, ∀ x ∈ K, |f x i - baseApprox σ (fun k ↦ Θ k i) γ x| ≤ εBar i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    ‖mracResidual f σ Θ γ x‖ ≤ Real.sqrt (∑ i : Fin ℓ, (εBar i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.norm_eq_abs, mracResidual_apply, sq_abs]
  have hsq : |f x i - baseApprox σ (fun k ↦ Θ k i) γ x| ^ 2 ≤ (εBar i) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hcoord i x hx) 2
  simpa only [sq_abs] using hsq

/-- Specialization of `norm_mracResidual_le_sqrt_sum_sq` to a closed ball `Metric.closedBall 0
r_ctrl ⊆ K` contained in the approximation domain `K`. -/
theorem norm_mracResidual_le_on_closedBall {n N ℓ : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {r_ctrl : ℝ} (hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r_ctrl ⊆ K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {σ : ℝ → ℝ}
    {Θ : Matrix (Fin N) (Fin ℓ) ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {εBar : Fin ℓ → ℝ}
    (hcoord : ∀ i : Fin ℓ, ∀ x ∈ K, |f x i - baseApprox σ (fun k ↦ Θ k i) γ x| ≤ εBar i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 r_ctrl) :
    ‖mracResidual f σ Θ γ x‖ ≤ Real.sqrt (∑ i : Fin ℓ, (εBar i) ^ 2) :=
  norm_mracResidual_le_sqrt_sum_sq hcoord (hsub hx)

/-! ### 2. End-to-End Multi-Output Random Neural Network Residual Synthesis -/

/-- Matrix of importance-sampled optimal random output weights whose `i`-th column stores
`optRandomCoeff lam Plam (θ i) (γ i) ω`. -/
def optRandomWeightMatrix {n N R ℓ : ℕ} (lam : ℝ)
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (θ : Fin ℓ → Fin N → ℝ)
    (γ : Fin ℓ → Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (ω : Fin R → EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin R) (Fin ℓ) ℝ :=
  Matrix.of fun j i ↦ optRandomCoeff lam Plam (θ i) (γ i) ω j

theorem optRandomWeightMatrix_def {n N R ℓ : ℕ} (lam : ℝ)
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (θ : Fin ℓ → Fin N → ℝ)
    (γ : Fin ℓ → Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (ω : Fin R → EuclideanSpace ℝ (Fin (n + 1))) :
    optRandomWeightMatrix lam Plam θ γ ω =
      Matrix.of fun j i ↦ optRandomCoeff lam Plam (θ i) (γ i) ω j := by rfl

@[simp, grind =] theorem optRandomWeightMatrix_apply {n N R ℓ : ℕ} (lam : ℝ)
    (Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (θ : Fin ℓ → Fin N → ℝ)
    (γ : Fin ℓ → Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (ω : Fin R → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin R) (i : Fin ℓ) :
    optRandomWeightMatrix lam Plam θ γ ω j i = optRandomCoeff lam Plam (θ i) (γ i) ω j := by rfl

private lemma baseApprox_optRandomWeightMatrix_lip {n N R ℓ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {lam Lσ : ℝ} {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {σ : ℝ → ℝ} {θ : Fin ℓ → Fin N → ℝ} {γ : Fin ℓ → Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {SN : Fin ℓ → ℝ} (hlam : 0 < lam) (hR : 0 < R) (hΥlam_bd : Bornology.IsBounded Υlam)
    (hθ : ∀ i, ∑ k, |θ i k| ≤ SN i) (hpmin : 0 < densityMin Υlam Plam)
    (hLip : IsLipschitzActOn σ (insert 0 (feasibleInputSet Υlam K)) Lσ)
    {ω : Fin R → EuclideanSpace ℝ (Fin (n + 1))} (hω : ∀ j, ω j ∈ Υlam)
    (i : Fin ℓ)
    (hbd : ∀ j, |optRandomCoeff lam Plam (θ i) (γ i) ω j| ≤
      mollifiedCoeffMax n lam (θ i) / (densityMin Υlam Plam * R))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) (hy : y ∈ K) :
    |baseApprox σ (fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) ω x -
        baseApprox σ (fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) ω y| ≤
      (Lσ * (SN i * (bumpNormConst * lam / Real.exp 1) ^ (n + 1) / densityMin Υlam Plam) *
        paramNormMax Υlam) * ‖x - y‖ := by
  have hLip_sub := hLip.mono_set (Set.subset_insert 0 _)
  have hLσ : 0 ≤ Lσ := (isLipschitzActOn_iff.mp hLip).1.le
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hbase := abs_baseApprox_sub_le_of_isLipschitzActOn
    (θ := fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) hLip_sub hω hx hy
  refine hbase.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [baseApproxLipConst_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hLσ
  have hsum : ∑ j : Fin R, |optRandomWeightMatrix lam Plam θ γ ω j i| * ‖paramWeight (ω j)‖ ≤
      ∑ _ : Fin R, (mollifiedCoeffMax n lam (θ i) / (densityMin Υlam Plam * R)) *
        paramNormMax Υlam := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [optRandomWeightMatrix_apply]
    exact mul_le_mul (hbd j)
      ((norm_paramWeight_le (ω j)).trans (norm_le_paramNormMax_of_mem hΥlam_bd (hω j)))
      (norm_nonneg _) (div_nonneg (mollifiedCoeffMax_nonneg n hlam (θ i)) (by positivity))
  refine hsum.trans ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcoeff : (R : ℝ) * (mollifiedCoeffMax n lam (θ i) / (densityMin Υlam Plam * R)) =
      mollifiedCoeffMax n lam (θ i) / densityMin Υlam Plam := by
    field_simp [hR_pos.ne', hpmin.ne']
  rw [← mul_assoc, hcoeff]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mollifiedCoeffMax_le_of_sum_abs_le n hlam (hθ i)) hpmin.le)
    (paramNormMax_nonneg Υlam)

private lemma baseApprox_optRandomWeightMatrix_osc {n N R ℓ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {lam Dσ : ℝ} {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {σ : ℝ → ℝ} {θ : Fin ℓ → Fin N → ℝ} {γ : Fin ℓ → Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {SN : Fin ℓ → ℝ} (hlam : 0 < lam) (hR : 0 < R) (hθ : ∀ i, ∑ k, |θ i k| ≤ SN i)
    (hpmin : 0 < densityMin Υlam Plam)
    (hOsc : IsBoundedOscOn σ (insert 0 (feasibleInputSet Υlam K)) Dσ)
    {ω : Fin R → EuclideanSpace ℝ (Fin (n + 1))} (hω : ∀ j, ω j ∈ Υlam)
    (i : Fin ℓ)
    (hbd : ∀ j, |optRandomCoeff lam Plam (θ i) (γ i) ω j| ≤
      mollifiedCoeffMax n lam (θ i) / (densityMin Υlam Plam * R))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) (hy : y ∈ K) :
    |baseApprox σ (fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) ω x -
        baseApprox σ (fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) ω y| ≤
      Dσ * (SN i * (bumpNormConst * lam / Real.exp 1) ^ (n + 1) / densityMin Υlam Plam) := by
  have hOsc_sub := hOsc.mono_set (Set.subset_insert 0 _)
  have hDσ : 0 ≤ Dσ := (isBoundedOscOn_iff.mp hOsc).1.le
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hbase := abs_baseApprox_sub_le_of_isBoundedOscOn
    (θ := fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) hOsc_sub hω hx hy
  refine hbase.trans ?_
  rw [baseApproxOscConst_def]
  refine mul_le_mul_of_nonneg_left ?_ hDσ
  have hsum : ∑ j : Fin R, |optRandomWeightMatrix lam Plam θ γ ω j i| ≤
      ∑ _ : Fin R, mollifiedCoeffMax n lam (θ i) / (densityMin Υlam Plam * R) :=
    Finset.sum_le_sum fun j _ ↦ by rw [optRandomWeightMatrix_apply]; exact hbd j
  refine hsum.trans ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcoeff : (R : ℝ) * (mollifiedCoeffMax n lam (θ i) / (densityMin Υlam Plam * R)) =
      mollifiedCoeffMax n lam (θ i) / densityMin Υlam Plam := by
    field_simp [hR_pos.ne', hpmin.ne']
  rw [hcoeff]
  exact div_le_div_of_nonneg_right (mollifiedCoeffMax_le_of_sum_abs_le n hlam (hθ i)) hpmin.le

private lemma prob_iInter_fin_gt_of_channel_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℓ : ℕ} (hℓ : 0 < ℓ) {ν : ℝ}
    {E : Fin ℓ → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    (hprob : ∀ i, 1 - ν / (ℓ : ℝ) < μ.real (E i)) :
    1 - ν < μ.real (⋂ i : Fin ℓ, E i) := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hcompl_lt : ∀ i, μ.real (E i)ᶜ < ν / (ℓ : ℝ) := fun i ↦ by
    rw [MeasureTheory.probReal_compl_eq_one_sub (hE i)]; linarith [hprob i]
  have hcompl_iInter : (⋂ i : Fin ℓ, E i)ᶜ = ⋃ i : Fin ℓ, (E i)ᶜ := Set.compl_iInter E
  have hsum_lt : ∑ i : Fin ℓ, μ.real (E i)ᶜ < ∑ _ : Fin ℓ, ν / (ℓ : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hcompl_lt i
  have hsum_eq : (∑ _ : Fin ℓ, ν / (ℓ : ℝ)) = ν := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hℓ_pos.ne']
  have hbound : μ.real (⋂ i : Fin ℓ, E i)ᶜ < ν := by
    rw [hcompl_iInter]
    exact (MeasureTheory.measureReal_iUnion_fintype_le fun i ↦ (E i)ᶜ).trans_lt
      (hsum_lt.trans_eq hsum_eq)
  rw [MeasureTheory.probReal_compl_eq_one_sub (MeasurableSet.iInter hE)] at hbound
  linarith

private lemma measurableSet_channelGood {n N R : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {lam : ℝ} {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {σ : ℝ → ℝ}
    (hK_meas : MeasurableSet K) (hP : IsValidParamDensity Υlam Plam) (hσ : Measurable σ)
    (θ : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : ContinuousOn f K) (M : ℝ) :
    MeasurableSet {ω : Fin R → EuclideanSpace ℝ (Fin (n + 1)) |
      (∀ j : Fin R, ω j ∈ Υlam) ∧
      (∀ j : Fin R, |optRandomCoeff lam Plam θ γ ω j| ≤
        mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)) ∧
      l2UnifNorm K (fun x ↦ affineShift f 0 0 x -
        baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x) ≤ M} := by
  classical
  obtain ⟨hΥlam_meas, hPlam_meas, _, _⟩ := (isValidParamDensity_iff).mp hP
  have hmeas_mem : MeasurableSet {ω : Fin R → EuclideanSpace ℝ (Fin (n + 1)) |
      ∀ j : Fin R, ω j ∈ Υlam} := by
    rw [show {ω : Fin R → EuclideanSpace ℝ (Fin (n + 1)) | ∀ j : Fin R, ω j ∈ Υlam} =
        ⋂ j : Fin R, {ω | ω j ∈ Υlam} by ext; simp]
    exact MeasurableSet.iInter fun j ↦ hΥlam_meas.preimage (measurable_pi_apply j)
  have hcoeff : ∀ j : Fin R, Measurable fun ω : Fin R → EuclideanSpace ℝ (Fin (n + 1)) ↦
      optRandomCoeff lam Plam θ γ ω j := fun j ↦ by
    simp_rw [optRandomCoeff_def]
    exact ((measurable_mollifiedCoeff lam θ γ).comp (measurable_pi_apply j)).div
      ((hPlam_meas.comp (measurable_pi_apply j)).mul measurable_const)
  have hmeas_bd : MeasurableSet {ω : Fin R → EuclideanSpace ℝ (Fin (n + 1)) |
      ∀ j : Fin R, |optRandomCoeff lam Plam θ γ ω j| ≤
        mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)} := by
    rw [show {ω : Fin R → EuclideanSpace ℝ (Fin (n + 1)) | ∀ j : Fin R, _} =
        ⋂ j : Fin R, {ω | |optRandomCoeff lam Plam θ γ ω j| ≤
          mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)} by ext; simp]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le (continuous_abs.measurable.comp (hcoeff j)) measurable_const
  have hf_piece : Measurable (K.piecewise f (fun _ ↦ (0 : ℝ))) :=
    hf_cont.measurable_piecewise continuousOn_const hK_meas
  have hF_meas : Measurable (Function.uncurry fun
      (ω : Fin R → EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) ↦
      K.piecewise f (fun _ ↦ (0 : ℝ)) x - ⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫_ℝ - 0 -
        baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x) := by
    have hbase_unc : Measurable fun p : (Fin R → EuclideanSpace ℝ (Fin (n + 1))) ×
        EuclideanSpace ℝ (Fin n) ↦ baseApprox σ (optRandomCoeff lam Plam θ γ p.1) p.1 p.2 := by
      simp_rw [baseApprox_apply]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      refine ((hcoeff j).comp measurable_fst).mul (hσ.comp ?_)
      exact continuous_inner.measurable.comp
        (((measurable_pi_apply j).comp measurable_fst).prodMk
          (measurable_augInput.comp measurable_snd))
    exact ((((hf_piece.comp measurable_snd).sub
      ((continuous_const.inner continuous_id).measurable.comp measurable_snd)).sub
      measurable_const).sub hbase_unc)
  have hmeas_l2 : Measurable fun ω : Fin R → EuclideanSpace ℝ (Fin (n + 1)) ↦
      l2UnifNorm K (fun x ↦ affineShift f 0 0 x -
        baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x) := by
    have hcongr : (fun ω : Fin R → EuclideanSpace ℝ (Fin (n + 1)) ↦
        l2UnifNorm K (fun x ↦ affineShift f 0 0 x -
          baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x)) =
        fun ω ↦ l2UnifNorm K (fun x ↦ K.piecewise f (fun _ ↦ (0 : ℝ)) x -
          ⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫_ℝ - 0 -
          baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x) := by
      ext ω
      refine l2UnifNorm_congr_on hK_meas fun x hx ↦ ?_
      simp [affineShift_apply, Set.piecewise_eq_of_mem _ _ _ hx]
    rw [hcongr]
    exact measurable_l2UnifNorm K hF_meas
  exact hmeas_mem.inter (hmeas_bd.inter (measurableSet_le hmeas_l2 measurable_const))

/-- End-to-end multi-output random neural network MRAC residual synthesis under Lipschitz
activation growth on `insert 0 (feasibleInputSet Υlam K)`: with probability strictly greater than
`1 - ν`, `Θ = optRandomWeightMatrix lam Plam θ γ ω` achieves the explicit uniform Euclidean
residual bound on `Metric.closedBall 0 r_ctrl` (and on all of `K`). -/
theorem one_sub_lt_prob_mracResidual_le_of_isLipschitzActOn {n N R ℓ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ρ r_ctrl lam Lσ ν : ℝ} {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {σ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)}
    {L SN εN : Fin ℓ → ℝ} {θ : Fin ℓ → Fin N → ℝ}
    {γ : Fin ℓ → Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    (hn : 0 < n) (hℓ : 0 < ℓ) (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hvol : 0 < volume K) (hK_sub : K ⊆ Metric.closedBall 0 ρ) (hρ : 0 < ρ)
    (hρD : ρ ≤ Metric.diam K) (hball : Metric.closedBall 0 r_ctrl ⊆ K)
    (hL : ∀ i, 0 ≤ L i) (hf : ∀ i, ∀ x ∈ K, ∀ y ∈ K, |f x i - f y i| ≤ L i * ‖x - y‖)
    (hlam : 0 < lam) (hR : 0 < R) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (hΥlam_bd : Bornology.IsBounded Υlam)
    (hγ : ∀ i : Fin ℓ, ∀ k : Fin N, γ i k ∈ Υ) (hθ : ∀ i : Fin ℓ, ∑ k : Fin N, |θ i k| ≤ SN i)
    (hbase : ∀ i : Fin ℓ, l2UnifNorm K (fun x ↦ f x i - baseApprox σ (θ i) (γ i) x) ≤ εN i)
    (hεN : ∀ i, 0 < εN i) (hP : IsValidParamDensity Υlam Plam) (hpmin : 0 < densityMin Υlam Plam)
    (hLip : IsLipschitzActOn σ (insert 0 (feasibleInputSet Υlam K)) Lσ)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    let eps2 : Fin ℓ → ℝ := fun i ↦
      εN i + SN i * Lσ * ((Real.sqrt (n + 1 : ℝ) / lam) * augInputL2Norm K +
        (lam ^ (n + 1) / Real.sqrt R) * mracKL n (densityMin Υlam Plam) (Metric.diam Υlam)
          (paramNormMax Υlam) (augInputL2Norm K) (σ 0) Lσ (ν / ℓ))
    let Lhat_max : Fin ℓ → ℝ := fun i ↦
      Lσ * (SN i * (bumpNormConst * lam / Real.exp 1) ^ (n + 1) / densityMin Υlam Plam) *
        paramNormMax Υlam
    let εBar : Fin ℓ → ℝ := fun i ↦
      max (supNormGeomFactor n (centroidInradius K) (Metric.diam K) *
        ((L i + Lhat_max i) ^ n * (eps2 i) ^ 2) ^ (1 / (n + 2 : ℝ)))
        (((n + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^ ((n : ℝ) / 2) * eps2 i)
    1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
      {ω | (∀ x ∈ K, ‖mracResidual f σ (optRandomWeightMatrix lam Plam θ γ ω) ω x‖ ≤
          Real.sqrt (∑ i : Fin ℓ, (εBar i) ^ 2)) ∧
        (∀ x ∈ Metric.closedBall 0 r_ctrl,
          ‖mracResidual f σ (optRandomWeightMatrix lam Plam θ γ ω) ω x‖ ≤
            Real.sqrt (∑ i : Fin ℓ, (εBar i) ^ 2))} := by
  intro eps2 Lhat_max εBar
  have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP.isProbabilityMeasure
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hℓ_ge1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hν_chan : ν / (ℓ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hν.1 hℓ_pos, (div_lt_one hℓ_pos).mpr (hν.2.trans_le hℓ_ge1)⟩
  let E : Fin ℓ → Set (Fin R → EuclideanSpace ℝ (Fin (n + 1))) := fun i ↦
    {ω | (∀ j : Fin R, ω j ∈ Υlam) ∧
      (∀ j : Fin R, |optRandomCoeff lam Plam (θ i) (γ i) ω j| ≤
        mollifiedCoeffMax n lam (θ i) / (densityMin Υlam Plam * R)) ∧
      l2UnifNorm K (fun x ↦ affineShift (fun y ↦ f y i) 0 0 x -
        baseApprox σ (optRandomCoeff lam Plam (θ i) (γ i) ω) ω x) ≤ eps2 i}
  have hf_cont : ∀ i : Fin ℓ, ContinuousOn (fun y ↦ f y i) K := fun i ↦
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (L i)) fun x hx y hy ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal (L i) (hL i)] using
        hf i x hx y hy).continuousOn
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    measurableSet_channelGood hK_meas hP hσ (θ i) (γ i) (hf_cont i) (eps2 i)
  have hE_prob : ∀ i, 1 - ν / (ℓ : ℝ) <
      (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real (E i) := fun i ↦ by
    have hprob := one_sub_lt_prob_l2UnifNorm_affineShift_sub_optRandomCoeff_le_of_isLipschitzActOn
      (a := (0 : EuclideanSpace ℝ (Fin n))) (b := (0 : ℝ)) (SN := SN i) (εN := εN i)
      hK_comp (hf_cont i) hΥlam_bd hlam hR hσ hExp (hγ i) (hθ i)
      (by simpa [affineShift_apply] using hbase i) hP hpmin hLip hν_chan
    rw [← hP.measureReal_inter_forall_mem] at hprob
    exact hprob.trans_le (MeasureTheory.measureReal_mono fun ω ⟨⟨hbd, hl2⟩, hmem⟩ ↦
      ⟨hmem, hbd, hl2⟩)
  have hinter_prob := prob_iInter_fin_gt_of_channel_bounds hℓ hE_meas hE_prob
  refine hinter_prob.trans_le (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_iInter] at hω
  have hω_mem : ∀ j : Fin R, ω j ∈ Υlam := (hω ⟨0, hℓ⟩).1
  have heps2_pos : ∀ i : Fin ℓ, 0 < eps2 i := fun i ↦ by
    have hLσ_pos : 0 < Lσ := (isLipschitzActOn_iff.mp hLip).1
    have hSN0 : 0 ≤ SN i := (Finset.sum_nonneg fun k _ ↦ abs_nonneg (θ i k)).trans (hθ i)
    have hEB0 : 0 ≤ augInputL2Norm K := augInputL2Norm_nonneg K
    have hγ0 : 0 ≤ paramNormMax Υlam := paramNormMax_nonneg Υlam
    have hdiam0 : 0 ≤ Metric.diam Υlam := Metric.diam_nonneg
    have hlog0 : 0 ≤ Real.log (1 / (ν / (ℓ : ℝ))) :=
      Real.log_nonneg ((one_le_div hν_chan.1).mpr hν_chan.2.le)
    have hmracKL0 : 0 ≤ mracKL n (densityMin Υlam Plam) (Metric.diam Υlam)
        (paramNormMax Υlam) (augInputL2Norm K) (σ 0) Lσ (ν / ℓ) := by
      rw [mracKL_def]
      refine mul_nonneg (div_nonneg (pow_nonneg bumpNormConst_pos.le _)
        (mul_pos (pow_pos (Real.exp_pos 1) _) hpmin).le) ?_
      refine add_nonneg (add_nonneg (mul_nonneg hγ0 hEB0) (div_nonneg (abs_nonneg _) hLσ_pos.le))
        (mul_nonneg (add_nonneg (mul_nonneg (add_nonneg hdiam0 (by linarith)) hEB0)
          (by positivity)) (Real.sqrt_nonneg _))
    dsimp only [eps2]
    linarith [hεN i, show 0 ≤ SN i * Lσ * ((Real.sqrt (n + 1 : ℝ) / lam) * augInputL2Norm K +
      (lam ^ (n + 1) / Real.sqrt R) * mracKL n (densityMin Υlam Plam) (Metric.diam Υlam)
        (paramNormMax Υlam) (augInputL2Norm K) (σ 0) Lσ (ν / ℓ)) by positivity]
  have hcoord : ∀ i : Fin ℓ, ∀ x ∈ K,
      |f x i - baseApprox σ (fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) ω x| ≤ εBar i := by
    intro i x hx
    have hLhat0 : 0 ≤ Lhat_max i := by
      have hLσ_pos : 0 < Lσ := (isLipschitzActOn_iff.mp hLip).1
      have hSN0 : 0 ≤ SN i := (Finset.sum_nonneg fun k _ ↦ abs_nonneg (θ i k)).trans (hθ i)
      dsimp only [Lhat_max]
      exact mul_nonneg (mul_nonneg hLσ_pos.le (div_nonneg (mul_nonneg hSN0
        (pow_nonneg (div_nonneg (mul_nonneg bumpNormConst_pos.le hlam.le)
          (Real.exp_pos 1).le) _)) hpmin.le)) (paramNormMax_nonneg Υlam)
    have hfHat_lip : ∀ u ∈ K, ∀ v ∈ K,
        |baseApprox σ (fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) ω u -
            baseApprox σ (fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) ω v| ≤
          Lhat_max i * ‖u - v‖ := fun u hu v hv ↦
      baseApprox_optRandomWeightMatrix_lip hlam hR hΥlam_bd hθ hpmin hLip hω_mem i
        (hω i).2.1 hu hv
    have hsup := abs_affineShift_sub_le_of_lipschitz (a := (0 : EuclideanSpace ℝ (Fin n))) (b := 0)
      hn hK_conv hK_comp hvol hK_sub hρ hρD (hL i) (hf i) (heps2_pos i) hLhat0 hfHat_lip
      (hω i).2.2 hx
    rw [affineShift_apply, inner_zero_left, sub_zero, sub_zero, norm_zero, add_zero] at hsup
    exact hsup
  exact ⟨fun _ hx ↦ norm_mracResidual_le_sqrt_sum_sq hcoord hx,
    fun _ hx ↦ norm_mracResidual_le_on_closedBall hball hcoord hx⟩

/-- End-to-end multi-output random neural network MRAC residual synthesis under bounded
oscillation on `insert 0 (feasibleInputSet Υlam K)`: with probability strictly greater than
`1 - ν`, `Θ = optRandomWeightMatrix lam Plam θ γ ω` achieves the explicit uniform Euclidean
residual bound on `Metric.closedBall 0 r_ctrl` (and on all of `K`). -/
theorem one_sub_lt_prob_mracResidual_le_of_isBoundedOscOn {n N R ℓ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ρ r_ctrl lam Dσ ν : ℝ} {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {σ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)}
    {L SN εN : Fin ℓ → ℝ} {θ : Fin ℓ → Fin N → ℝ}
    {γ : Fin ℓ → Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    (hn : 0 < n) (hℓ : 0 < ℓ) (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hvol : 0 < volume K) (hK_sub : K ⊆ Metric.closedBall 0 ρ) (hρ : 0 < ρ)
    (hρD : ρ ≤ Metric.diam K) (hball : Metric.closedBall 0 r_ctrl ⊆ K)
    (hL : ∀ i, 0 ≤ L i) (hf : ∀ i, ∀ x ∈ K, ∀ y ∈ K, |f x i - f y i| ≤ L i * ‖x - y‖)
    (hlam : 0 < lam) (hR : 0 < R) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (hγ : ∀ i : Fin ℓ, ∀ k : Fin N, γ i k ∈ Υ) (hθ : ∀ i : Fin ℓ, ∑ k : Fin N, |θ i k| ≤ SN i)
    (hbase : ∀ i : Fin ℓ, l2UnifNorm K (fun x ↦ f x i - baseApprox σ (θ i) (γ i) x) ≤ εN i)
    (hεN : ∀ i, 0 < εN i) (hP : IsValidParamDensity Υlam Plam) (hpmin : 0 < densityMin Υlam Plam)
    (hOsc : IsBoundedOscOn σ (insert 0 (feasibleInputSet Υlam K)) Dσ)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    let eps2 : Fin ℓ → ℝ := fun i ↦
      εN i + SN i * Dσ * (1 + (lam ^ (n + 1) / Real.sqrt R) *
        mracKD n (densityMin Υlam Plam) (σ 0) Dσ (ν / ℓ))
    let Dhat_max : Fin ℓ → ℝ := fun i ↦
      Dσ * (SN i * (bumpNormConst * lam / Real.exp 1) ^ (n + 1) / densityMin Υlam Plam)
    let εBar : Fin ℓ → ℝ := fun i ↦
      max (supNormGeomFactor n (centroidInradius K) (Metric.diam K) *
        ((L i) ^ n * (eps2 i) ^ 2) ^ (1 / (n + 2 : ℝ)))
        (((n + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^ ((n : ℝ) / 2) * eps2 i) +
        Dhat_max i
    1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
      {ω | (∀ x ∈ K, ‖mracResidual f σ (optRandomWeightMatrix lam Plam θ γ ω) ω x‖ ≤
          Real.sqrt (∑ i : Fin ℓ, (εBar i) ^ 2)) ∧
        (∀ x ∈ Metric.closedBall 0 r_ctrl,
          ‖mracResidual f σ (optRandomWeightMatrix lam Plam θ γ ω) ω x‖ ≤
            Real.sqrt (∑ i : Fin ℓ, (εBar i) ^ 2))} := by
  intro eps2 Dhat_max εBar
  have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP.isProbabilityMeasure
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hℓ_ge1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hν_chan : ν / (ℓ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hν.1 hℓ_pos, (div_lt_one hℓ_pos).mpr (hν.2.trans_le hℓ_ge1)⟩
  let E : Fin ℓ → Set (Fin R → EuclideanSpace ℝ (Fin (n + 1))) := fun i ↦
    {ω | (∀ j : Fin R, ω j ∈ Υlam) ∧
      (∀ j : Fin R, |optRandomCoeff lam Plam (θ i) (γ i) ω j| ≤
        mollifiedCoeffMax n lam (θ i) / (densityMin Υlam Plam * R)) ∧
      l2UnifNorm K (fun x ↦ affineShift (fun y ↦ f y i) 0 0 x -
        baseApprox σ (optRandomCoeff lam Plam (θ i) (γ i) ω) ω x) ≤ eps2 i}
  have hf_cont : ∀ i : Fin ℓ, ContinuousOn (fun y ↦ f y i) K := fun i ↦
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (L i)) fun x hx y hy ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal (L i) (hL i)] using
        hf i x hx y hy).continuousOn
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    measurableSet_channelGood hK_meas hP hσ (θ i) (γ i) (hf_cont i) (eps2 i)
  have hE_prob : ∀ i, 1 - ν / (ℓ : ℝ) <
      (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real (E i) := fun i ↦ by
    have hprob := one_sub_lt_prob_l2UnifNorm_affineShift_sub_optRandomCoeff_le_of_isBoundedOscOn
      (a := (0 : EuclideanSpace ℝ (Fin n))) (b := (0 : ℝ)) (SN := SN i) (εN := εN i)
      hK_comp (hf_cont i) hlam hR hσ hExp (hγ i) (hθ i)
      (by simpa [affineShift_apply] using hbase i) hP hpmin hOsc hν_chan
    rw [← hP.measureReal_inter_forall_mem] at hprob
    exact hprob.trans_le (MeasureTheory.measureReal_mono fun ω ⟨⟨hbd, hl2⟩, hmem⟩ ↦
      ⟨hmem, hbd, hl2⟩)
  have hinter_prob := prob_iInter_fin_gt_of_channel_bounds hℓ hE_meas hE_prob
  refine hinter_prob.trans_le (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_iInter] at hω
  have hω_mem : ∀ j : Fin R, ω j ∈ Υlam := (hω ⟨0, hℓ⟩).1
  have heps2_pos : ∀ i : Fin ℓ, 0 < eps2 i := fun i ↦ by
    have hDσ_pos : 0 < Dσ := (isBoundedOscOn_iff.mp hOsc).1
    have hSN0 : 0 ≤ SN i := (Finset.sum_nonneg fun k _ ↦ abs_nonneg (θ i k)).trans (hθ i)
    have hlog0 : 0 ≤ Real.log (1 / (ν / (ℓ : ℝ))) :=
      Real.log_nonneg ((one_le_div hν_chan.1).mpr hν_chan.2.le)
    have hmracKD0 : 0 ≤ mracKD n (densityMin Υlam Plam) (σ 0) Dσ (ν / ℓ) := by
      rw [mracKD_def]
      refine mul_nonneg (div_nonneg (pow_nonneg bumpNormConst_pos.le _)
        (mul_pos (pow_pos (Real.exp_pos 1) _) hpmin).le) ?_
      refine add_nonneg (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hDσ_pos.le))
        (mul_nonneg (add_nonneg (by norm_num) (by positivity)) (Real.sqrt_nonneg _))
    dsimp only [eps2]
    linarith [hεN i, show 0 ≤ SN i * Dσ * (1 + (lam ^ (n + 1) / Real.sqrt R) *
      mracKD n (densityMin Υlam Plam) (σ 0) Dσ (ν / ℓ)) by positivity]
  have hcoord : ∀ i : Fin ℓ, ∀ x ∈ K,
      |f x i - baseApprox σ (fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) ω x| ≤ εBar i := by
    intro i x hx
    have hfHat_meas : AEStronglyMeasurable
        (baseApprox σ (fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) ω) (uniformProb K) :=
      (measurable_baseApprox hσ _ _).aestronglyMeasurable
    have hfHat_osc : ∀ u ∈ K, ∀ v ∈ K,
        |baseApprox σ (fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) ω u -
            baseApprox σ (fun j ↦ optRandomWeightMatrix lam Plam θ γ ω j i) ω v| ≤
          Dhat_max i := fun u hu v hv ↦
      baseApprox_optRandomWeightMatrix_osc hlam hR hθ hpmin hOsc hω_mem i (hω i).2.1 hu hv
    have hsup := abs_affineShift_sub_le_of_boundedOsc (a := (0 : EuclideanSpace ℝ (Fin n)))
      (b := 0) hn hK_conv hK_comp hvol hK_sub hρ hρD (hL i) (hf i) (heps2_pos i) hfHat_meas
      hfHat_osc (hω i).2.2 hx
    rw [affineShift_apply, inner_zero_left, sub_zero, sub_zero, norm_zero, add_zero] at hsup
    exact hsup
  exact ⟨fun _ hx ↦ norm_mracResidual_le_sqrt_sum_sq hcoord hx,
    fun _ hx ↦ norm_mracResidual_le_on_closedBall hball hcoord hx⟩

end Papers.arxiv_2303_16251

end
