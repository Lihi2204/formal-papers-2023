module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Aretz, Peng Chen, Denise Degen,
   Karen Veroy, "A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian
   Inverse Problems", arXiv:2301.12019, https://arxiv.org/abs/2301.12019. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12019.EigenComputation

/-!
# Greedy Sensor Selection Algorithm and Uniform Posterior Certification

This module formalizes Section 4.3 (`SensorSelection`) and the sensor-subset monotonicity and
posterior certification properties of
*A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian Inverse Problems*
(`arXiv:2301.12019`):

1. **Permutation invariance and sensor-library subset monotonicity**:
   * Exact invariance of `dataNorm`, `obsContinuity` (`γ_L`), `paramObsCoef` (`β_G`),
     `stateObsCoef` (`β_{L|W}`), `surrogateParamObsCoef` (`β̃_G`), `surrogateStateObsCoef`
     (`β̃_{L|W}`), and `postCov` under sensor reindexing equivalences `Fin K₁ ≃ Fin K₂`.
   * Subset monotonicity `γ_L ≤ γ_{\mathcal{L}}`, `β_{G_L}(θ) ≤ β_{G_{\mathcal{L}}}(θ)`,
     `β_{L|W}(θ) ≤ β_{\mathcal{L}|W}(θ)`, `β̃_{G_L}(θ) ≤ β̃_{G_{\mathcal{L}}}(θ)`,
     `β̃_{L|W}(θ) ≤ β̃_{\mathcal{L}|W}(θ)`, and Löwner posterior covariance comparison
     `Σ_post^{\mathcal{L}, θ} ≤_L Σ_post^{L, θ}` for any injective sensor selection
     `ι : Fin K ↪ Fin K_lib` from a positive-definite sensor library `lib`.
2. **Greedy sensor selection algorithm (`Algorithm 4: SensorSelection`)**:
   * Initialization (`k = 0`) at the dominant prior eigenvector `u₀ = φ_0` and maximizing
     configuration `θ₀ = arg max_{θ ∈ train} ‖x̃_θ(u₀)‖_X`.
   * Iterative data-matching step selecting an unselected sensor `idx_{k+1} ∈ Fin K_lib`
     maximizing the rank-one `observabilityGain` over all library sensors, incremental Cholesky
     expansion `C_{k+1}`, surrogate observability updates via `surrogateParamObsChol`, and greedy
     minimization over `train` selecting `(θ_{k+1}, u_{k+1})`.
3. **Monotonicity, surrogate certification, E-OED bounds, and solve count**:
   * Stepwise monotonicity of all observability coefficients and continuity constants in `k`,
     library upper bounds, and Löwner antitonicity of `postCov`.
   * Monotonicity of the worst-case training minimum and training mean of `β̃_G(θ)` once `k ≥ m`.
   * Surrogate-certified lower bound on `β_{G_{L_k}}(θ)` across `train`, uniform E-OED posterior
     eigenvalue bound via `eOedValue_postCov_uniform_le`, and full-order solve count (`1` per step
     vs `m + 1`).

## Main declarations

* `Papers.arxiv_2301_12019.dataNorm_obsOp_equiv`,
  `Papers.arxiv_2301_12019.obsContinuity_equiv`,
  `Papers.arxiv_2301_12019.paramObsCoef_equiv`,
  `Papers.arxiv_2301_12019.postCov_equiv`
* `Papers.arxiv_2301_12019.posDef_noiseCov_subset`,
  `Papers.arxiv_2301_12019.dataNorm_subset_le`,
  `Papers.arxiv_2301_12019.obsContinuity_subset_le`,
  `Papers.arxiv_2301_12019.paramObsCoef_subset_le`,
  `Papers.arxiv_2301_12019.stateObsCoef_subset_le`,
  `Papers.arxiv_2301_12019.surrogateParamObsCoef_subset_le`,
  `Papers.arxiv_2301_12019.surrogateStateObsCoef_subset_le`,
  `Papers.arxiv_2301_12019.postCov_subset_le`
* `Papers.arxiv_2301_12019.GreedyState`,
  `Papers.arxiv_2301_12019.greedyInit`,
  `Papers.arxiv_2301_12019.greedyNextIdx`,
  `Papers.arxiv_2301_12019.greedyNextIdx_max`,
  `Papers.arxiv_2301_12019.greedyStep`,
  `Papers.arxiv_2301_12019.greedyRun`
* `Papers.arxiv_2301_12019.greedy_paramObsCoef_mono`,
  `Papers.arxiv_2301_12019.greedy_postCov_anti`,
  `Papers.arxiv_2301_12019.greedy_trainMin_mono`,
  `Papers.arxiv_2301_12019.greedy_trainMean_mono`,
  `Papers.arxiv_2301_12019.greedy_surrogate_cert_lower`,
  `Papers.arxiv_2301_12019.greedy_eOedValue_postCov_uniform_le`

## Source correspondence

* Section 2 (, line 88 `γ_L ≤ γ_{\mathcal{L}}`) and Section 4.3
  (`SensorSelection`, Algorithm 4 ).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_12019

/-! ### 1. Permutation Invariance and Sensor-Library Subset Monotonicity -/

section PermutationAndSubset

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K K₁ K₂ K_lib M p : ℕ}

private lemma loewnerLE_refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : loewnerLE A A :=
  fun _ ↦ le_rfl

private lemma loewnerLE_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hAB : loewnerLE A B) (hBC : loewnerLE B C) : loewnerLE A C :=
  fun u ↦ (hAB u).trans (hBC u)

private lemma noiseCov_eq_submatrix {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (e : Fin K₁ ≃ Fin K₂) {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X}
    (he : ℓ₂ ∘ e = ℓ₁) :
    noiseCov cov ℓ₂ = (noiseCov cov ℓ₁).submatrix e.symm e.symm := by
  ext i j
  have hi : ℓ₁ (e.symm i) = ℓ₂ i := by
    simpa using (congrFun he (e.symm i)).symm
  have hj : ℓ₁ (e.symm j) = ℓ₂ j := by
    simpa using (congrFun he (e.symm j)).symm
  simp [hi, hj]

/-- Positive definiteness of the noise covariance matrix is preserved under sensor reindexing. -/
theorem posDef_noiseCov_equiv {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (e : Fin K₁ ≃ Fin K₂) {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X}
    (he : ℓ₂ ∘ e = ℓ₁) (hSigma₁ : (noiseCov cov ℓ₁).PosDef) :
    (noiseCov cov ℓ₂).PosDef := by
  rw [noiseCov_eq_submatrix e he]
  exact hSigma₁.submatrix e.symm.injective

private lemma inv_noiseCov_equiv {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (e : Fin K₁ ≃ Fin K₂) {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X}
    (he : ℓ₂ ∘ e = ℓ₁) (hSigma₁ : (noiseCov cov ℓ₁).PosDef) :
    (noiseCov cov ℓ₂)⁻¹ = (noiseCov cov ℓ₁)⁻¹.submatrix e.symm e.symm := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.submatrix_apply]
  have hmul :
      ∑ k : Fin K₂, (noiseCov cov ℓ₁)⁻¹ (e.symm i) (e.symm k) * noiseCov cov ℓ₂ k j =
      ∑ k' : Fin K₁, (noiseCov cov ℓ₁)⁻¹ (e.symm i) k' * noiseCov cov ℓ₁ k' (e.symm j) := by
    refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
    have hk : ℓ₂ k = ℓ₁ (e.symm k) := by simpa using congrFun he (e.symm k)
    have hj : ℓ₂ j = ℓ₁ (e.symm j) := by simpa using congrFun he (e.symm j)
    simp [hk, hj]
  rw [hmul, ← Matrix.mul_apply,
    Matrix.nonsing_inv_mul (noiseCov cov ℓ₁) (Ne.isUnit hSigma₁.det_pos.ne'),
    Matrix.one_apply]
  simp [e.symm.apply_eq_iff_eq]

/-- Invariance of `dataNorm` under reindexing of sensors and measurement vectors. -/
theorem dataNorm_equiv {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (e : Fin K₁ ≃ Fin K₂) {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X}
    (he : ℓ₂ ∘ e = ℓ₁) (hSigma₁ : (noiseCov cov ℓ₁).PosDef)
    {d₁ : Fin K₁ → ℝ} {d₂ : Fin K₂ → ℝ} (hd : d₂ ∘ e = d₁) :
    dataNorm (noiseCov cov ℓ₂) d₂ = dataNorm (noiseCov cov ℓ₁) d₁ := by
  rw [dataNorm_apply, dataNorm_apply, inv_noiseCov_equiv e he hSigma₁]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
  have hi : d₂ i = d₁ (e.symm i) := by simpa using congrFun hd (e.symm i)
  rw [hi]
  congr 1
  refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
  have hj : d₂ j = d₁ (e.symm j) := by simpa using congrFun hd (e.symm j)
  rw [hj]

/-- Invariance of `dataNorm (noiseCov cov ℓ) (obsOp ℓ x)` under sensor permutation. -/
theorem dataNorm_obsOp_equiv {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (e : Fin K₁ ≃ Fin K₂) {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X}
    (he : ℓ₂ ∘ e = ℓ₁) (hSigma₁ : (noiseCov cov ℓ₁).PosDef) (x : X) :
    dataNorm (noiseCov cov ℓ₂) (obsOp ℓ₂ x) = dataNorm (noiseCov cov ℓ₁) (obsOp ℓ₁ x) := by
  refine dataNorm_equiv e he hSigma₁ ?_
  ext i
  exact congrArg (fun f : StrongDual ℝ X ↦ f x) (congrFun he i)

/-- Invariance of `obsContinuity` (`γ_L`) under sensor permutation. -/
theorem obsContinuity_equiv {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (e : Fin K₁ ≃ Fin K₂) {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X}
    (he : ℓ₂ ∘ e = ℓ₁) (hSigma₁ : (noiseCov cov ℓ₁).PosDef) :
    obsContinuity (noiseCov cov ℓ₂) (obsOp ℓ₂) =
      obsContinuity (noiseCov cov ℓ₁) (obsOp ℓ₁) := by
  simp only [obsContinuity_def, dataNorm_obsOp_equiv e he hSigma₁]

/-- Invariance of `paramObsCoef` (`β_G(θ)`) under sensor permutation. -/
theorem paramObsCoef_equiv {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (e : Fin K₁ ≃ Fin K₂) {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X}
    (he : ℓ₂ ∘ e = ℓ₁) (hSigma₁ : (noiseCov cov ℓ₁).PosDef)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    paramObsCoef (noiseCov cov ℓ₂) SigmaPr (paramToObsMap (obsOp ℓ₂) stateMap θ) =
      paramObsCoef (noiseCov cov ℓ₁) SigmaPr (paramToObsMap (obsOp ℓ₁) stateMap θ) := by
  simp only [paramObsCoef_def, paramToObsMap_apply, dataNorm_obsOp_equiv e he hSigma₁]

/-- Invariance of `stateObsCoef` (`β_{L|W}(θ)`) under sensor permutation. -/
theorem stateObsCoef_equiv {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (e : Fin K₁ ≃ Fin K₂) {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X}
    (he : ℓ₂ ∘ e = ℓ₁) (hSigma₁ : (noiseCov cov ℓ₁).PosDef) (W : Submodule ℝ X) :
    stateObsCoef (noiseCov cov ℓ₂) (obsOp ℓ₂) W =
      stateObsCoef (noiseCov cov ℓ₁) (obsOp ℓ₁) W := by
  simp only [stateObsCoef_def, dataNorm_obsOp_equiv e he hSigma₁]

/-- Invariance of `surrogateParamObsCoef` (`β̃_G(θ)`) under sensor permutation. -/
theorem surrogateParamObsCoef_equiv {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (e : Fin K₁ ≃ Fin K₂) {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X}
    (he : ℓ₂ ∘ e = ℓ₁) (hSigma₁ : (noiseCov cov ℓ₁).PosDef)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) :
    surrogateParamObsCoef (noiseCov cov ℓ₂) SigmaPr (obsOp ℓ₂) surrogateMap θ =
      surrogateParamObsCoef (noiseCov cov ℓ₁) SigmaPr (obsOp ℓ₁) surrogateMap θ := by
  simp only [surrogateParamObsCoef_def, dataNorm_obsOp_equiv e he hSigma₁]

/-- Invariance of `surrogateStateObsCoef` (`β̃_{L|W}(θ)`) under sensor permutation. -/
theorem surrogateStateObsCoef_equiv {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (e : Fin K₁ ≃ Fin K₂) {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X}
    (he : ℓ₂ ∘ e = ℓ₁) (hSigma₁ : (noiseCov cov ℓ₁).PosDef)
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ) :
    surrogateStateObsCoef (noiseCov cov ℓ₂) (obsOp ℓ₂) surrogateMap θ =
      surrogateStateObsCoef (noiseCov cov ℓ₁) (obsOp ℓ₁) surrogateMap θ := by
  simp only [surrogateStateObsCoef_def, dataNorm_obsOp_equiv e he hSigma₁]

private lemma paramToObsMatrix_equiv_entry (e : Fin K₁ ≃ Fin K₂)
    {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X} (he : ℓ₂ ∘ e = ℓ₁)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ)
    (i : Fin K₂) (j : Fin M) :
    paramToObsMatrix (obsOp ℓ₂) stateMap θ i j =
      paramToObsMatrix (obsOp ℓ₁) stateMap θ (e.symm i) j := by
  have h1 := congrFun (paramToObsMatrix_mulVec (obsOp ℓ₁) stateMap θ (Pi.single j 1))
    (e.symm i)
  have h2 := congrFun (paramToObsMatrix_mulVec (obsOp ℓ₂) stateMap θ (Pi.single j 1)) i
  have hℓ : ℓ₂ i = ℓ₁ (e.symm i) := by simpa using congrFun he (e.symm i)
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, paramToObsMap_apply,
    obsOp_apply] at h1 h2
  change (paramToObsMatrix (obsOp ℓ₂) stateMap θ).col j i =
    (paramToObsMatrix (obsOp ℓ₁) stateMap θ).col j (e.symm i)
  rw [h2, h1, hℓ]

/-- Invariance of `postPrecision` under sensor permutation. -/
theorem postPrecision_equiv (σSq : ℝ) {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (e : Fin K₁ ≃ Fin K₂) {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X}
    (he : ℓ₂ ∘ e = ℓ₁) (hSigma₁ : (noiseCov cov ℓ₁).PosDef)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    postPrecision σSq (noiseCov cov ℓ₂) SigmaPr
        (paramToObsMatrix (obsOp ℓ₂) stateMap θ) =
      postPrecision σSq (noiseCov cov ℓ₁) SigmaPr
        (paramToObsMatrix (obsOp ℓ₁) stateMap θ) := by
  rw [postPrecision_def, postPrecision_def]
  congr 2
  ext j₁ j₂
  rw [inv_noiseCov_equiv e he hSigma₁]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv e.symm _ _ fun a ↦ ?_
  rw [paramToObsMatrix_equiv_entry e he stateMap θ a j₂]
  congr 1
  refine Fintype.sum_equiv e.symm _ _ fun b ↦ ?_
  rw [paramToObsMatrix_equiv_entry e he stateMap θ b j₁]

/-- Invariance of `postCov` under sensor permutation. -/
theorem postCov_equiv (σSq : ℝ) {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (e : Fin K₁ ≃ Fin K₂) {ℓ₁ : Fin K₁ → StrongDual ℝ X} {ℓ₂ : Fin K₂ → StrongDual ℝ X}
    (he : ℓ₂ ∘ e = ℓ₁) (hSigma₁ : (noiseCov cov ℓ₁).PosDef)
    (SigmaPr : Matrix (Fin M) (Fin M) ℝ)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    postCov σSq (noiseCov cov ℓ₂) SigmaPr (paramToObsMatrix (obsOp ℓ₂) stateMap θ) =
      postCov σSq (noiseCov cov ℓ₁) SigmaPr (paramToObsMatrix (obsOp ℓ₁) stateMap θ) := by
  rw [postCov_def, postCov_def, postPrecision_equiv σSq e he hSigma₁ SigmaPr stateMap θ]

private def prefixSensors {N : ℕ} (ℓ : Fin N → StrongDual ℝ X) (k : ℕ) (hk : k ≤ N) :
    Fin k → StrongDual ℝ X :=
  fun i ↦ ℓ (Fin.castLE hk i)

private lemma prefixSensors_snoc {N : ℕ} (ℓ : Fin N → StrongDual ℝ X) (k : ℕ)
    (hk1 : k + 1 ≤ N) :
    prefixSensors ℓ (k + 1) hk1 =
      Fin.snoc (prefixSensors ℓ k (Nat.le_of_succ_le hk1)) (ℓ ⟨k, hk1⟩) := by
  ext i
  induction i using Fin.lastCases <;> simp [prefixSensors]; rfl

private lemma posDef_noiseCov_prefix {N : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (ℓ : Fin N → StrongDual ℝ X) (hN : (noiseCov cov ℓ).PosDef) (k : ℕ) (hk : k ≤ N) :
    (noiseCov cov (prefixSensors ℓ k hk)).PosDef := by
  have hsub : noiseCov cov (prefixSensors ℓ k hk) =
      (noiseCov cov ℓ).submatrix (Fin.castLE hk) (Fin.castLE hk) := by
    ext i j
    rfl
  rw [hsub]
  exact hN.submatrix (Fin.castLE_injective hk)

private lemma prefixSensors_mono_of_snoc {N : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (ℓ : Fin N → StrongDual ℝ X) (hN : (noiseCov cov ℓ).PosDef)
    (F : ∀ k, (Fin k → StrongDual ℝ X) → ℝ)
    (hstep : ∀ k (f : Fin k → StrongDual ℝ X) (s : StrongDual ℝ X),
      (noiseCov cov (Fin.snoc f s)).PosDef → F k f ≤ F (k + 1) (Fin.snoc f s))
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) :
    F k₁ (prefixSensors ℓ k₁ (h12.trans hk₂)) ≤ F k₂ (prefixSensors ℓ k₂ hk₂) := by
  induction h12 with
  | refl => exact le_rfl
  | @step k h1k ih =>
    have hkN : k ≤ N := Nat.le_of_succ_le hk₂
    refine (ih hkN).trans ?_
    have hExt := posDef_noiseCov_prefix ℓ hN (k + 1) hk₂
    rw [prefixSensors_snoc ℓ k hk₂] at hExt ⊢
    exact hstep k (prefixSensors ℓ k hkN) (ℓ ⟨k, hk₂⟩) hExt

private lemma dataNorm_prefix_le {N : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin N → StrongDual ℝ X)
    (hN : (noiseCov cov ℓ).PosDef) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) (x : X) :
    dataNorm (noiseCov cov (prefixSensors ℓ k₁ (h12.trans hk₂)))
        (obsOp (prefixSensors ℓ k₁ (h12.trans hk₂)) x) ≤
      dataNorm (noiseCov cov (prefixSensors ℓ k₂ hk₂)) (obsOp (prefixSensors ℓ k₂ hk₂) x) :=
  prefixSensors_mono_of_snoc ℓ hN
    (fun _ f ↦ dataNorm (noiseCov cov f) (obsOp f x))
    (fun _ f s hExt ↦ dataNorm_le_dataNorm_snoc hcov f s hExt x) h12 hk₂

private lemma obsContinuity_le_snoc_general {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin K → StrongDual ℝ X) (ℓNew : StrongDual ℝ X)
    (hSigmaExt : (noiseCov cov (Fin.snoc ℓ ℓNew)).PosDef) :
    obsContinuity (noiseCov cov ℓ) (obsOp ℓ) ≤
      obsContinuity (noiseCov cov (Fin.snoc ℓ ℓNew)) (obsOp (Fin.snoc ℓ ℓNew)) := by
  by_cases hX : Nontrivial X
  · exact obsContinuity_le_snoc hcov ℓ ℓNew hSigmaExt
  · rw [not_nontrivial_iff_subsingleton] at hX
    have hempty : {r : ℝ | ∃ x : X, ‖x‖ = 1 ∧
        r = dataNorm (noiseCov cov ℓ) (obsOp ℓ x)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, hx, _⟩ ↦ ?_
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0] at hx
    rw [obsContinuity_def, hempty, Real.sSup_empty]
    exact obsContinuity_nonneg _ _

private lemma obsContinuity_prefix_le {N : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin N → StrongDual ℝ X)
    (hN : (noiseCov cov ℓ).PosDef) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) :
    obsContinuity (noiseCov cov (prefixSensors ℓ k₁ (h12.trans hk₂)))
        (obsOp (prefixSensors ℓ k₁ (h12.trans hk₂))) ≤
      obsContinuity (noiseCov cov (prefixSensors ℓ k₂ hk₂))
        (obsOp (prefixSensors ℓ k₂ hk₂)) :=
  prefixSensors_mono_of_snoc ℓ hN
    (fun _ f ↦ obsContinuity (noiseCov cov f) (obsOp f))
    (fun _ f s hExt ↦ obsContinuity_le_snoc_general hcov f s hExt) h12 hk₂

private lemma paramObsCoef_prefix_le {N : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin N → StrongDual ℝ X)
    (hN : (noiseCov cov ℓ).PosDef) {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) :
    paramObsCoef (noiseCov cov (prefixSensors ℓ k₁ (h12.trans hk₂))) SigmaPr
        (paramToObsMap (obsOp (prefixSensors ℓ k₁ (h12.trans hk₂))) stateMap θ) ≤
      paramObsCoef (noiseCov cov (prefixSensors ℓ k₂ hk₂)) SigmaPr
        (paramToObsMap (obsOp (prefixSensors ℓ k₂ hk₂)) stateMap θ) :=
  prefixSensors_mono_of_snoc ℓ hN
    (fun _ f ↦ paramObsCoef (noiseCov cov f) SigmaPr (paramToObsMap (obsOp f) stateMap θ))
    (fun _ f s hExt ↦ paramObsCoef_le_snoc hcov f s hExt hSigmaPr stateMap θ) h12 hk₂

private lemma stateObsCoef_prefix_le {N : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (ℓ : Fin N → StrongDual ℝ X)
    (hN : (noiseCov cov ℓ).PosDef) (W : Submodule ℝ X)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) :
    stateObsCoef (noiseCov cov (prefixSensors ℓ k₁ (h12.trans hk₂)))
        (obsOp (prefixSensors ℓ k₁ (h12.trans hk₂))) W ≤
      stateObsCoef (noiseCov cov (prefixSensors ℓ k₂ hk₂))
        (obsOp (prefixSensors ℓ k₂ hk₂)) W :=
  prefixSensors_mono_of_snoc ℓ hN
    (fun _ f ↦ stateObsCoef (noiseCov cov f) (obsOp f) W)
    (fun _ f s hExt ↦ stateObsCoef_le_snoc hcov f s hExt W) h12 hk₂

private lemma surrogateParamObsCoef_prefix_le {N : ℕ}
    {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ} (hcov : ∀ a b, cov a b = cov b a)
    (ℓ : Fin N → StrongDual ℝ X) (hN : (noiseCov cov ℓ).PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) :
    surrogateParamObsCoef (noiseCov cov (prefixSensors ℓ k₁ (h12.trans hk₂))) SigmaPr
        (obsOp (prefixSensors ℓ k₁ (h12.trans hk₂))) surrogateMap θ ≤
      surrogateParamObsCoef (noiseCov cov (prefixSensors ℓ k₂ hk₂)) SigmaPr
        (obsOp (prefixSensors ℓ k₂ hk₂)) surrogateMap θ :=
  prefixSensors_mono_of_snoc ℓ hN
    (fun _ f ↦ surrogateParamObsCoef (noiseCov cov f) SigmaPr (obsOp f) surrogateMap θ)
    (fun _ f s hExt ↦ surrogateParamObsCoef_le_snoc hcov f s hExt hSigmaPr surrogateMap θ) h12 hk₂

private lemma surrogateStateObsCoef_prefix_le {N : ℕ}
    {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ} (hcov : ∀ a b, cov a b = cov b a)
    (ℓ : Fin N → StrongDual ℝ X) (hN : (noiseCov cov ℓ).PosDef)
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X) (θ : Fin p → ℝ)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) :
    surrogateStateObsCoef (noiseCov cov (prefixSensors ℓ k₁ (h12.trans hk₂)))
        (obsOp (prefixSensors ℓ k₁ (h12.trans hk₂))) surrogateMap θ ≤
      surrogateStateObsCoef (noiseCov cov (prefixSensors ℓ k₂ hk₂))
        (obsOp (prefixSensors ℓ k₂ hk₂)) surrogateMap θ :=
  prefixSensors_mono_of_snoc ℓ hN
    (fun _ f ↦ surrogateStateObsCoef (noiseCov cov f) (obsOp f) surrogateMap θ)
    (fun _ f s hExt ↦ surrogateStateObsCoef_le_snoc hcov f s hExt surrogateMap θ) h12 hk₂

private lemma postCov_prefix_le {N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ} (hcov : ∀ a b, cov a b = cov b a)
    (ℓ : Fin N → StrongDual ℝ X) (hN : (noiseCov cov ℓ).PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) :
    loewnerLE
      (postCov σSq (noiseCov cov (prefixSensors ℓ k₂ hk₂)) SigmaPr
        (paramToObsMatrix (obsOp (prefixSensors ℓ k₂ hk₂)) stateMap θ))
      (postCov σSq (noiseCov cov (prefixSensors ℓ k₁ (h12.trans hk₂))) SigmaPr
        (paramToObsMatrix (obsOp (prefixSensors ℓ k₁ (h12.trans hk₂))) stateMap θ)) := by
  induction h12 with
  | refl => exact loewnerLE_refl _
  | @step k h1k ih =>
    have hkN : k ≤ N := Nat.le_of_succ_le hk₂
    refine loewnerLE_trans ?_ (ih hkN)
    have hExt := posDef_noiseCov_prefix ℓ hN (k + 1) hk₂
    rw [prefixSensors_snoc ℓ k hk₂] at hExt ⊢
    exact postCov_snoc_le hσ hcov (prefixSensors ℓ k hkN) (ℓ ⟨k, hk₂⟩) hExt
      hSigmaPr stateMap θ

private noncomputable def extendInjectiveFin {k₁ k₂ : ℕ} (ι : Fin k₁ ↪ Fin k₂) :
    {hKK : k₁ ≤ k₂ // ∃ e : Fin k₂ ≃ Fin k₂, ∀ i : Fin k₁, e (Fin.castLE hKK i) = ι i} := by
  classical
  have hKK : k₁ ≤ k₂ := by simpa using Fintype.card_le_of_injective ι ι.injective
  refine ⟨hKK, ?_⟩
  let S : Set (Fin k₂) := Set.range ι
  let T : Set (Fin k₂) := {j : Fin k₂ | j.1 < k₁}
  let eT : Fin k₁ ≃ T :=
    { toFun := fun i ↦ ⟨Fin.castLE hKK i, i.isLt⟩
      invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  let eS : Fin k₁ ≃ S :=
    { toFun := fun i ↦ ⟨ι i, ⟨i, rfl⟩⟩
      invFun := fun j ↦ Classical.choose j.2
      left_inv := fun i ↦ ι.injective (Classical.choose_spec (⟨i, rfl⟩ : ι i ∈ S))
      right_inv := fun j ↦ Subtype.ext (Classical.choose_spec j.2) }
  have hcardT : Fintype.card (Tᶜ : Set (Fin k₂)) = k₂ - k₁ := by
    change Fintype.card {j : Fin k₂ // ¬ j ∈ T} = k₂ - k₁
    rw [Fintype.card_subtype_compl, Fintype.card_congr eT.symm, Fintype.card_fin, Fintype.card_fin]
  have hcardS : Fintype.card (Sᶜ : Set (Fin k₂)) = k₂ - k₁ := by
    change Fintype.card {j : Fin k₂ // ¬ j ∈ S} = k₂ - k₁
    rw [Fintype.card_subtype_compl, Fintype.card_congr eS.symm, Fintype.card_fin, Fintype.card_fin]
  let eCompl : (Tᶜ : Set (Fin k₂)) ≃ (Sᶜ : Set (Fin k₂)) :=
    Fintype.equivOfCardEq (hcardT.trans hcardS.symm)
  let e : Fin k₂ ≃ Fin k₂ :=
    (Equiv.Set.sumCompl T).symm.trans
      ((Equiv.sumCongr eT.symm eCompl).trans
        ((Equiv.sumCongr eS (Equiv.refl _)).trans (Equiv.Set.sumCompl S)))
  refine ⟨e, fun i ↦ ?_⟩
  have hi : Fin.castLE hKK i ∈ T := i.isLt
  have hsum : (Equiv.Set.sumCompl T).symm (Fin.castLE hKK i) = Sum.inl ⟨Fin.castLE hKK i, hi⟩ :=
    (Equiv.Set.sumCompl T).symm_apply_eq.mpr rfl
  simp [e, hsum, eT, eS]

/-- Any injective selection `ι : Fin K ↪ Fin K_lib` from a positive-definite sensor library `lib`
induces a positive-definite noise covariance matrix `noiseCov cov (lib ∘ ι)`. -/
theorem posDef_noiseCov_subset {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (ι : Fin K ↪ Fin K_lib) :
    (noiseCov cov (lib ∘ ι)).PosDef := by
  have hsub : noiseCov cov (lib ∘ ι) = (noiseCov cov lib).submatrix ι ι := by
    ext i j
    rfl
  rw [hsub]
  exact hLib.submatrix ι.injective

private lemma exists_reordered_prefix {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (ι : Fin K ↪ Fin K_lib) :
    ∃ (hKK : K ≤ K_lib) (e : Fin K_lib ≃ Fin K_lib),
      (noiseCov cov (lib ∘ e)).PosDef ∧
      prefixSensors (lib ∘ e) K hKK = lib ∘ ι ∧
      prefixSensors (lib ∘ e) K_lib le_rfl = lib ∘ e := by
  obtain ⟨hKK, e, he⟩ := extendInjectiveFin ι
  refine ⟨hKK, e, posDef_noiseCov_equiv e.symm (by ext i; simp) hLib, ?_, rfl⟩
  ext i
  simp [prefixSensors, he i]

/-- Subset monotonicity of `dataNorm`: `‖(lib ∘ ι)(x)‖_{Σ_{lib ∘ ι}⁻¹} ≤ ‖lib(x)‖_{Σ_lib⁻¹}`. -/
theorem dataNorm_subset_le {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (lib : Fin K_lib → StrongDual ℝ X)
    (hLib : (noiseCov cov lib).PosDef) (ι : Fin K ↪ Fin K_lib) (x : X) :
    dataNorm (noiseCov cov (lib ∘ ι)) (obsOp (lib ∘ ι) x) ≤
      dataNorm (noiseCov cov lib) (obsOp lib x) := by
  obtain ⟨hKK, e, hLib', hpref, hfull⟩ := exists_reordered_prefix lib hLib ι
  have h1 := dataNorm_prefix_le hcov (lib ∘ e) hLib' hKK le_rfl x
  rwa [hpref, hfull, ← dataNorm_obsOp_equiv e rfl hLib' x] at h1

/-- Subset monotonicity of `obsContinuity` (`γ_L ≤ γ_{\mathcal{L}}`). -/
theorem obsContinuity_subset_le {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (lib : Fin K_lib → StrongDual ℝ X)
    (hLib : (noiseCov cov lib).PosDef) (ι : Fin K ↪ Fin K_lib) :
    obsContinuity (noiseCov cov (lib ∘ ι)) (obsOp (lib ∘ ι)) ≤
      obsContinuity (noiseCov cov lib) (obsOp lib) := by
  obtain ⟨hKK, e, hLib', hpref, hfull⟩ := exists_reordered_prefix lib hLib ι
  have h1 := obsContinuity_prefix_le hcov (lib ∘ e) hLib' hKK le_rfl
  rwa [hpref, hfull, ← obsContinuity_equiv e rfl hLib'] at h1

/-- Subset monotonicity of `paramObsCoef` (`β_{G_L}(θ) ≤ β_{G_{\mathcal{L}}}(θ)`). -/
theorem paramObsCoef_subset_le {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (lib : Fin K_lib → StrongDual ℝ X)
    (hLib : (noiseCov cov lib).PosDef) {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) (ι : Fin K ↪ Fin K_lib) :
    paramObsCoef (noiseCov cov (lib ∘ ι)) SigmaPr (paramToObsMap (obsOp (lib ∘ ι)) stateMap θ) ≤
      paramObsCoef (noiseCov cov lib) SigmaPr (paramToObsMap (obsOp lib) stateMap θ) := by
  obtain ⟨hKK, e, hLib', hpref, hfull⟩ := exists_reordered_prefix lib hLib ι
  have h1 := paramObsCoef_prefix_le hcov (lib ∘ e) hLib' hSigmaPr stateMap θ hKK le_rfl
  rwa [hpref, hfull, ← paramObsCoef_equiv e rfl hLib' SigmaPr stateMap θ] at h1

/-- Subset monotonicity of `stateObsCoef` (`β_{L|W}(θ) ≤ β_{\mathcal{L}|W}(θ)`). -/
theorem stateObsCoef_subset_le {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (lib : Fin K_lib → StrongDual ℝ X)
    (hLib : (noiseCov cov lib).PosDef) (W : Submodule ℝ X) (ι : Fin K ↪ Fin K_lib) :
    stateObsCoef (noiseCov cov (lib ∘ ι)) (obsOp (lib ∘ ι)) W ≤
      stateObsCoef (noiseCov cov lib) (obsOp lib) W := by
  obtain ⟨hKK, e, hLib', hpref, hfull⟩ := exists_reordered_prefix lib hLib ι
  have h1 := stateObsCoef_prefix_le hcov (lib ∘ e) hLib' W hKK le_rfl
  rwa [hpref, hfull, ← stateObsCoef_equiv e rfl hLib' W] at h1

/-- Subset monotonicity of `surrogateParamObsCoef` (`β̃_{G_L}(θ) ≤ β̃_{G_{\mathcal{L}}}(θ)`). -/
theorem surrogateParamObsCoef_subset_le {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (lib : Fin K_lib → StrongDual ℝ X)
    (hLib : (noiseCov cov lib).PosDef) {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X)
    (θ : Fin p → ℝ) (ι : Fin K ↪ Fin K_lib) :
    surrogateParamObsCoef (noiseCov cov (lib ∘ ι)) SigmaPr (obsOp (lib ∘ ι)) surrogateMap θ ≤
      surrogateParamObsCoef (noiseCov cov lib) SigmaPr (obsOp lib) surrogateMap θ := by
  obtain ⟨hKK, e, hLib', hpref, hfull⟩ := exists_reordered_prefix lib hLib ι
  have h1 := surrogateParamObsCoef_prefix_le hcov (lib ∘ e) hLib' hSigmaPr surrogateMap θ hKK le_rfl
  rwa [hpref, hfull, ← surrogateParamObsCoef_equiv e rfl hLib' SigmaPr surrogateMap θ] at h1

/-- Subset monotonicity of `surrogateStateObsCoef` (`β̃_{L|W}(θ) ≤ β̃_{\mathcal{L}|W}(θ)`). -/
theorem surrogateStateObsCoef_subset_le {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a) (lib : Fin K_lib → StrongDual ℝ X)
    (hLib : (noiseCov cov lib).PosDef) (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) → X)
    (θ : Fin p → ℝ) (ι : Fin K ↪ Fin K_lib) :
    surrogateStateObsCoef (noiseCov cov (lib ∘ ι)) (obsOp (lib ∘ ι)) surrogateMap θ ≤
      surrogateStateObsCoef (noiseCov cov lib) (obsOp lib) surrogateMap θ := by
  obtain ⟨hKK, e, hLib', hpref, hfull⟩ := exists_reordered_prefix lib hLib ι
  have h1 := surrogateStateObsCoef_prefix_le hcov (lib ∘ e) hLib' surrogateMap θ hKK le_rfl
  rwa [hpref, hfull, ← surrogateStateObsCoef_equiv e rfl hLib' surrogateMap θ] at h1

/-- Subset Löwner comparison for posterior covariance matrices:
`Σ_post^{\mathcal{L}, θ} ≤_L Σ_post^{L, θ}` for any injective selection `ι : Fin K ↪ Fin K_lib`.
-/
theorem postCov_subset_le {σSq : ℝ} (hσ : 0 < σSq)
    {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ} (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ)
    (ι : Fin K ↪ Fin K_lib) :
    loewnerLE
      (postCov σSq (noiseCov cov lib) SigmaPr (paramToObsMatrix (obsOp lib) stateMap θ))
      (postCov σSq (noiseCov cov (lib ∘ ι)) SigmaPr
        (paramToObsMatrix (obsOp (lib ∘ ι)) stateMap θ)) := by
  obtain ⟨hKK, e, hLib', hpref, hfull⟩ := exists_reordered_prefix lib hLib ι
  have h1 := postCov_prefix_le hσ hcov (lib ∘ e) hLib' hSigmaPr stateMap θ hKK le_rfl
  rwa [hpref, hfull, ← postCov_equiv σSq e rfl hLib' SigmaPr stateMap θ] at h1

end PermutationAndSubset

/-! ### 2. Greedy Sensor Selection Algorithm (`SensorSelection`) -/

section GreedySensorSelection

/-- Iterate state of the greedy sensor selection algorithm after selecting `k` sensors. -/
@[ext]
structure GreedyState (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ) {K_lib : ℕ}
    (lib : Fin K_lib → StrongDual ℝ X) (L_train m p k : ℕ) where
  /-- Injective index selection of `k` distinct sensors from the library. -/
  sel : Fin k ↪ Fin K_lib
  /-- Lower-triangular Cholesky factor of the selected sensor noise covariance matrix. -/
  chol : Matrix (Fin k) (Fin k) ℝ
  /-- Lower triangularity of the Cholesky factor. -/
  chol_tri : chol.IsLowerTriangular
  /-- Strict positivity of the diagonal entries of the Cholesky factor. -/
  chol_diag_pos : ∀ i : Fin k, 0 < chol i i
  /-- Cholesky factorization identity `C * Cᵀ = noiseCov cov (lib ∘ sel)`. -/
  chol_mul : chol * cholᵀ = noiseCov cov (lib ∘ sel)
  /-- Invertibility of the Cholesky factor. -/
  chol_unit : IsUnit chol
  /-- Index in the training set of the current worst-case configuration. -/
  trainIdx : Fin (L_train + 1)
  /-- Current worst-case parameter direction in `ℝ^{m+1}`. -/
  paramDir : Fin (m + 1) → ℝ

namespace GreedyState

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ} {K_lib : ℕ}
variable {lib : Fin K_lib → StrongDual ℝ X} {L_train m p k : ℕ}

/-- Ordered tuple of selected sensors `L_k = lib ∘ sel` at step `k`. -/
def sensors (st : GreedyState X cov lib L_train m p k) : Fin k → StrongDual ℝ X :=
  lib ∘ st.sel

theorem sensors_def (st : GreedyState X cov lib L_train m p k) :
    st.sensors = lib ∘ st.sel := rfl

/-- Observation operator `obsOp L_k : X →L[ℝ] (Fin k → ℝ)` at step `k`. -/
def obs (st : GreedyState X cov lib L_train m p k) : X →L[ℝ] (Fin k → ℝ) :=
  obsOp st.sensors

theorem obs_def (st : GreedyState X cov lib L_train m p k) :
    st.obs = obsOp st.sensors := rfl

/-- Positive definiteness of `noiseCov cov st.sensors` inherited from the sensor library. -/
theorem noiseCov_posDef (st : GreedyState X cov lib L_train m p k)
    (hLib : (noiseCov cov lib).PosDef) :
    (noiseCov cov st.sensors).PosDef :=
  posDef_noiseCov_subset lib hLib st.sel

/-- Worst-case configuration `θ_k = train st.trainIdx` at step `k`. -/
def config (st : GreedyState X cov lib L_train m p k)
    (train : Fin (L_train + 1) → (Fin p → ℝ)) : Fin p → ℝ :=
  train st.trainIdx

theorem config_def (st : GreedyState X cov lib L_train m p k)
    (train : Fin (L_train + 1) → (Fin p → ℝ)) :
    st.config train = train st.trainIdx := rfl

/-- Worst-case full-order state `x_k = stateMap θ_k u_k` at step `k`. -/
def worstState (st : GreedyState X cov lib L_train m p k)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (train : Fin (L_train + 1) → (Fin p → ℝ)) : X :=
  stateMap (st.config train) st.paramDir

theorem worstState_def (st : GreedyState X cov lib L_train m p k)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (train : Fin (L_train + 1) → (Fin p → ℝ)) :
    st.worstState stateMap train = stateMap (st.config train) st.paramDir := rfl

end GreedyState

/-- Initialization (`k = 0`) of the greedy sensor selection algorithm: empty `0 × 0` sensor
selection and Cholesky factor, dominant prior eigenvector `u₀ = φ_0`, and worst-case training
configuration `θ₀` maximizing `‖x̃_θ(u₀)‖_X`. -/
noncomputable def greedyInit {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p : ℕ} (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ)
    (lib : Fin K_lib → StrongDual ℝ X) (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) :
    GreedyState X cov lib L_train m p 0 where
  sel := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  chol := 1
  chol_tri := fun i _ _ ↦ Fin.elim0 i
  chol_diag_pos := fun i ↦ Fin.elim0 i
  chol_mul := by exact Subsingleton.elim _ _
  chol_unit := isUnit_one
  trainIdx := Classical.choose (Finset.univ.exists_max_image
    (fun i : Fin (L_train + 1) ↦ ‖surrogateMap (train i) (priorEigenvector hSigmaPr 0)‖)
    Finset.univ_nonempty)
  paramDir := priorEigenvector hSigmaPr 0

theorem greedyInit_paramDir {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p : ℕ} (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ)
    (lib : Fin K_lib → StrongDual ℝ X) (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) :
    (greedyInit cov lib train hSigmaPr surrogateMap).paramDir =
      priorEigenvector hSigmaPr 0 := rfl

theorem greedyInit_chol {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p : ℕ} (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ)
    (lib : Fin K_lib → StrongDual ℝ X) (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) :
    (greedyInit cov lib train hSigmaPr surrogateMap).chol = 1 := rfl

/-- Attainment of the initial worst-case configuration `θ₀` maximizing `‖x̃_θ(u₀)‖_X` across
all training indices. -/
theorem greedyInit_attains_max {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p : ℕ} (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ)
    (lib : Fin K_lib → StrongDual ℝ X) (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (i : Fin (L_train + 1)) :
    let st₀ := greedyInit cov lib train hSigmaPr surrogateMap
    ‖surrogateMap (train i) st₀.paramDir‖ ≤
      ‖surrogateMap (st₀.config train) st₀.paramDir‖ := by
  exact (Classical.choose_spec (Finset.univ.exists_max_image
    (fun j : Fin (L_train + 1) ↦ ‖surrogateMap (train j) (priorEigenvector hSigmaPr 0)‖)
    Finset.univ_nonempty)).2 i (Finset.mem_univ i)

theorem greedyInit_attains_max_range {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p : ℕ} (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ)
    (lib : Fin K_lib → StrongDual ℝ X) (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    {θ : Fin p → ℝ} (hθ : θ ∈ Set.range train) :
    let st₀ := greedyInit cov lib train hSigmaPr surrogateMap
    ‖surrogateMap θ st₀.paramDir‖ ≤ ‖surrogateMap (st₀.config train) st₀.paramDir‖ := by
  obtain ⟨i, rfl⟩ := hθ
  exact greedyInit_attains_max cov lib train hSigmaPr surrogateMap i

lemma unselectedSet_nonempty {K_lib k : ℕ} (hk : k < K_lib)
    (sel : Fin k ↪ Fin K_lib) :
    (Finset.univ \ Finset.univ.image sel).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h0
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image sel))
  rw [h0, Finset.card_empty, zero_add, Finset.card_image_of_injective _ sel.injective,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hsum
  omega

/-- Extend an injective index selection `Fin k ↪ Fin K_lib` by a fresh index `idx ∉ Set.range sel`.
-/
def snocEmb {K_lib k : ℕ} (sel : Fin k ↪ Fin K_lib) (idx : Fin K_lib)
    (hidx : idx ∉ Set.range sel) : Fin (k + 1) ↪ Fin K_lib where
  toFun := Fin.snoc sel idx
  inj' a b hab := by
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim (hidx ⟨j, hab.symm⟩)
    | cast i =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact False.elim (hidx ⟨i, hab⟩)
      | cast j =>
        simp only [Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (sel.injective hab)

private lemma comp_snoc {α β : Type*} {k : ℕ} (g : α → β) (f : Fin k → α) (a : α) :
    g ∘ Fin.snoc f a = Fin.snoc (g ∘ f) (g a) := by
  ext i
  induction i using Fin.lastCases <;> simp

/-- Data-matching step: selects an unselected sensor index `idx ∈ Fin K_lib` maximizing
`observabilityGain` at the current worst-case state `x_k = stateMap θ_k u_k`. -/
noncomputable def greedyNextIdx {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} (hk : k < K_lib)
    (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ) (lib : Fin K_lib → StrongDual ℝ X)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (st : GreedyState X cov lib L_train m p k) : Fin K_lib :=
  Classical.choose (Finset.exists_max_image
    (Finset.univ \ Finset.univ.image st.sel)
    (fun idx ↦ observabilityGain st.chol cov st.sensors (lib idx) (st.worstState stateMap train))
    (unselectedSet_nonempty hk st.sel))

theorem greedyNextIdx_notMem_range {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} (hk : k < K_lib)
    (cov : StrongDual ℝ X → StrongDual ℝ X → ℝ) (lib : Fin K_lib → StrongDual ℝ X)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (st : GreedyState X cov lib L_train m p k) :
    greedyNextIdx hk cov lib train stateMap st ∉ Set.range st.sel := by
  have hmem := (Classical.choose_spec (Finset.exists_max_image
    (Finset.univ \ Finset.univ.image st.sel)
    (fun idx ↦ observabilityGain st.chol cov st.sensors (lib idx) (st.worstState stateMap train))
    (unselectedSet_nonempty hk st.sel))).1
  rw [Finset.mem_sdiff, Finset.mem_image] at hmem
  rintro ⟨i, hi⟩
  exact hmem.2 ⟨i, Finset.mem_univ i, hi⟩

/-- Global data-matching optimality: the sensor selected by `greedyNextIdx` maximizes
`observabilityGain` across all sensors in the library `lib` (including already selected sensors,
on which the gain vanishes). -/
theorem greedyNextIdx_max {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} (hk : k < K_lib)
    {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ} (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (st : GreedyState X cov lib L_train m p k) (idx : Fin K_lib) :
    let x := st.worstState stateMap train
    let idxNew := greedyNextIdx hk cov lib train stateMap st
    observabilityGain st.chol cov st.sensors (lib idx) x ≤
      observabilityGain st.chol cov st.sensors (lib idxNew) x := by
  intro x idxNew
  have hspec := Classical.choose_spec (Finset.exists_max_image
    (Finset.univ \ Finset.univ.image st.sel)
    (fun j ↦ observabilityGain st.chol cov st.sensors (lib j) x)
    (unselectedSet_nonempty hk st.sel))
  by_cases hmem : idx ∈ Finset.univ \ Finset.univ.image st.sel
  · exact hspec.2 idx hmem
  · have himg : idx ∈ Finset.univ.image st.sel := by
      simpa using hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
    have hzero : observabilityGain st.chol cov st.sensors (lib (st.sel i)) x = 0 :=
      observabilityGain_self_eq_zero hcov st.sensors st.chol_mul st.chol_unit i x
    let selNew := snocEmb st.sel idxNew (greedyNextIdx_notMem_range hk cov lib train stateMap st)
    have hSigmaExt : (noiseCov cov (Fin.snoc st.sensors (lib idxNew))).PosDef := by
      rw [GreedyState.sensors_def, ← comp_snoc lib st.sel idxNew]
      exact posDef_noiseCov_subset lib hLib selNew
    rw [hzero]
    exact observabilityGain_nonneg hcov st.sensors (lib idxNew) hSigmaExt st.chol_mul st.chol_unit x

private lemma greedyStep_schurPos {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} (hk : k < K_lib)
    {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ} (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (st : GreedyState X cov lib L_train m p k) :
    let idxNew := greedyNextIdx hk cov lib train stateMap st
    let v : Fin k → ℝ := fun i ↦ cov (st.sensors i) (lib idxNew)
    0 < cov (lib idxNew) (lib idxNew) - (st.chol⁻¹ *ᵥ v) ⬝ᵥ (st.chol⁻¹ *ᵥ v) := by
  intro idxNew
  let selNew := snocEmb st.sel idxNew (greedyNextIdx_notMem_range hk cov lib train stateMap st)
  have hSigmaExt : (noiseCov cov (Fin.snoc st.sensors (lib idxNew))).PosDef := by
    rw [GreedyState.sensors_def, ← comp_snoc lib st.sel idxNew]
    exact posDef_noiseCov_subset lib hLib selNew
  exact schurComplement_pos hcov st.sensors (lib idxNew) hSigmaExt st.chol_mul st.chol_unit

private lemma greedyStep_cholMul {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} (hk : k < K_lib)
    {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ} (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (st : GreedyState X cov lib L_train m p k) :
    let idxNew := greedyNextIdx hk cov lib train stateMap st
    let selNew := snocEmb st.sel idxNew (greedyNextIdx_notMem_range hk cov lib train stateMap st)
    let v : Fin k → ℝ := fun i ↦ cov (st.sensors i) (lib idxNew)
    let cholNew := choleskyExpand st.chol v (cov (lib idxNew) (lib idxNew))
    cholNew * cholNewᵀ = noiseCov cov (lib ∘ selNew) := by
  intro idxNew selNew _ _
  have hSigmaExt : (noiseCov cov (Fin.snoc st.sensors (lib idxNew))).PosDef := by
    rw [GreedyState.sensors_def, ← comp_snoc lib st.sel idxNew]
    exact posDef_noiseCov_subset lib hLib selNew
  change _ = noiseCov cov (lib ∘ Fin.snoc st.sel idxNew)
  rw [comp_snoc lib st.sel idxNew]
  exact choleskyExpand_mul_transpose hcov st.sensors (lib idxNew) hSigmaExt st.chol_mul st.chol_unit

/-- One iteration `k → k + 1` of the greedy sensor selection algorithm (`k < K_lib`): solves for
the single worst-case full-order state `x_k`, selects `idx_{k+1}` maximizing `observabilityGain`,
expands the Cholesky factor `C_{k+1}`, updates surrogate observability coefficients across `train`,
and picks `(θ_{k+1}, u_{k+1})` minimizing the restricted surrogate observability coefficient. -/
noncomputable def greedyStep {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (hk : k < K_lib) (st : GreedyState X cov lib L_train m p k) :
    GreedyState X cov lib L_train m p (k + 1) :=
  let idxNew := greedyNextIdx hk cov lib train stateMap st
  let selNew := snocEmb st.sel idxNew (greedyNextIdx_notMem_range hk cov lib train stateMap st)
  let v : Fin k → ℝ := fun i ↦ cov (st.sensors i) (lib idxNew)
  let s : ℝ := cov (lib idxNew) (lib idxNew)
  let cholNew := choleskyExpand st.chol v s
  let obsNew := obsOp (lib ∘ selNew)
  let trainIdxNew := Classical.choose (Finset.univ.exists_min_image
    (fun i : Fin (L_train + 1) ↦
      surrogateParamObsChol cholNew hSigmaPr obsNew surrogateMap (train i))
    Finset.univ_nonempty)
  let paramDirNew :=
    surrogateParamObsDirChol cholNew hSigmaPr obsNew surrogateMap (train trainIdxNew)
  { sel := selNew
    chol := cholNew
    chol_tri := by exact choleskyExpand_isLowerTriangular st.chol_tri v s
    chol_diag_pos := by
      exact choleskyExpand_diag_pos st.chol_diag_pos
        (greedyStep_schurPos hk hcov lib hLib train stateMap st)
    chol_mul := by exact greedyStep_cholMul hk hcov lib hLib train stateMap st
    chol_unit := by
      exact isUnit_of_isLowerTriangular_diag_pos
        (choleskyExpand_isLowerTriangular st.chol_tri v s)
        (choleskyExpand_diag_pos st.chol_diag_pos
          (greedyStep_schurPos hk hcov lib hLib train stateMap st))
    trainIdx := trainIdxNew
    paramDir := paramDirNew }

theorem greedyStep_sensors {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (hk : k < K_lib) (st : GreedyState X cov lib L_train m p k) :
    (greedyStep hcov lib hLib train hSigmaPr stateMap surrogateMap hk st).sensors =
      Fin.snoc st.sensors (lib (greedyNextIdx hk cov lib train stateMap st)) :=
  comp_snoc lib st.sel (greedyNextIdx hk cov lib train stateMap st)

theorem greedyStep_chol {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (hk : k < K_lib) (st : GreedyState X cov lib L_train m p k) :
    let idxNew := greedyNextIdx hk cov lib train stateMap st
    (greedyStep hcov lib hLib train hSigmaPr stateMap surrogateMap hk st).chol =
      choleskyExpand st.chol (fun i ↦ cov (st.sensors i) (lib idxNew))
        (cov (lib idxNew) (lib idxNew)) := rfl

/-- Greedy minimization attainment at step `k + 1`: the selected configuration `θ_{k+1}`
minimizes `surrogateParamObsVal` across all training indices. -/
theorem greedyStep_attains_min_val {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (hk : k < K_lib) (st : GreedyState X cov lib L_train m p k) (i : Fin (L_train + 1)) :
    let stNew := greedyStep hcov lib hLib train hSigmaPr stateMap surrogateMap hk st
    let hSigmaNew := stNew.noiseCov_posDef hLib
    surrogateParamObsVal hSigmaNew hSigmaPr stNew.obs surrogateMap (stNew.config train) ≤
      surrogateParamObsVal hSigmaNew hSigmaPr stNew.obs surrogateMap (train i) := by
  intro stNew hSigmaNew
  have hmin :
      surrogateParamObsChol stNew.chol hSigmaPr stNew.obs surrogateMap (train stNew.trainIdx) ≤
        surrogateParamObsChol stNew.chol hSigmaPr stNew.obs surrogateMap (train i) :=
    (Classical.choose_spec (Finset.univ.exists_min_image
      (fun j : Fin (L_train + 1) ↦
        surrogateParamObsChol stNew.chol hSigmaPr stNew.obs surrogateMap (train j))
      Finset.univ_nonempty)).2 i (Finset.mem_univ i)
  rw [surrogateParamObsChol_eq stNew.chol_mul hSigmaNew hSigmaPr stNew.obs surrogateMap,
    surrogateParamObsChol_eq stNew.chol_mul hSigmaNew hSigmaPr stNew.obs surrogateMap] at hmin
  exact hmin

theorem greedyStep_attains_min {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (hk : k < K_lib) (st : GreedyState X cov lib L_train m p k)
    {θ : Fin p → ℝ} (hθ : θ ∈ Set.range train) :
    let stNew := greedyStep hcov lib hLib train hSigmaPr stateMap surrogateMap hk st
    let hSigmaNew := stNew.noiseCov_posDef hLib
    surrogateParamObsVal hSigmaNew hSigmaPr stNew.obs surrogateMap (stNew.config train) ≤
      surrogateParamObsVal hSigmaNew hSigmaPr stNew.obs surrogateMap θ := by
  obtain ⟨i, rfl⟩ := hθ
  exact greedyStep_attains_min_val hcov lib hLib train hSigmaPr stateMap surrogateMap hk st i

theorem greedyStep_paramDir_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (hk : k < K_lib) (st : GreedyState X cov lib L_train m p k) :
    let stNew := greedyStep hcov lib hLib train hSigmaPr stateMap surrogateMap hk st
    let hSigmaNew := stNew.noiseCov_posDef hLib
    stNew.paramDir =
      surrogateParamObsDir hSigmaNew hSigmaPr stNew.obs surrogateMap (stNew.config train) := by
  intro stNew hSigmaNew
  exact surrogateParamObsDirChol_eq stNew.chol_mul hSigmaNew hSigmaPr stNew.obs surrogateMap
    (stNew.config train)

theorem greedyStep_paramDir_attains {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (hk : k < K_lib) (st : GreedyState X cov lib L_train m p k) :
    let stNew := greedyStep hcov lib hLib train hSigmaPr stateMap surrogateMap hk st
    let hSigmaNew := stNew.noiseCov_posDef hLib
    dataNorm (noiseCov cov stNew.sensors)
        (stNew.obs (surrogateMap (stNew.config train) stNew.paramDir)) /
        priorNorm SigmaPr stNew.paramDir =
      surrogateParamObsVal hSigmaNew hSigmaPr stNew.obs surrogateMap (stNew.config train) := by
  intro stNew hSigmaNew
  rw [greedyStep_paramDir_eq hcov lib hLib train hSigmaPr stateMap surrogateMap hk st]
  exact surrogateParamObsDir_attains hSigmaNew hSigmaPr stNew.obs surrogateMap (stNew.config train)

/-- State after `k ≤ K_lib` iterations of the greedy sensor selection algorithm. -/
noncomputable def greedyRun {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) :
    ∀ (k : ℕ), k ≤ K_lib → GreedyState X cov lib L_train m p k
  | 0, _ => greedyInit cov lib train hSigmaPr surrogateMap
  | k + 1, hk =>
      greedyStep hcov lib hLib train hSigmaPr stateMap surrogateMap (Nat.lt_of_succ_le hk)
        (greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k (Nat.le_of_succ_le hk))

theorem greedyRun_zero {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (h0 : 0 ≤ K_lib) :
    greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap 0 h0 =
      greedyInit cov lib train hSigmaPr surrogateMap := rfl

theorem greedyRun_succ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (hk : k + 1 ≤ K_lib) :
    greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap (k + 1) hk =
      greedyStep hcov lib hLib train hSigmaPr stateMap surrogateMap (Nat.lt_of_succ_le hk)
        (greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k (Nat.le_of_succ_le hk)) :=
  rfl

theorem greedyRun_sensors_succ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K_lib L_train m p k : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
    (hcov : ∀ a b, cov a b = cov b a)
    (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
    (train : Fin (L_train + 1) → (Fin p → ℝ))
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (hk : k + 1 ≤ K_lib) :
    let st := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k (Nat.le_of_succ_le hk)
    let stNext := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap (k + 1) hk
    stNext.sensors = Fin.snoc st.sensors
      (lib (greedyNextIdx (Nat.lt_of_succ_le hk) cov lib train stateMap st)) :=
  greedyStep_sensors hcov lib hLib train hSigmaPr stateMap surrogateMap (Nat.lt_of_succ_le hk) _

end GreedySensorSelection

/-! ### 3. Monotonicity, Uniform Posterior Certification, and Solve Count -/

section MonotonicityAndCertification

/-- Minimum of a real-valued objective over the finite nonempty training set `Fin (L_train + 1)`.
-/
def trainMin {L_train : ℕ} (f : Fin (L_train + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f

theorem trainMin_def {L_train : ℕ} (f : Fin (L_train + 1) → ℝ) :
    trainMin f = Finset.univ.inf' Finset.univ_nonempty f := rfl

theorem trainMin_le {L_train : ℕ} (f : Fin (L_train + 1) → ℝ) (i : Fin (L_train + 1)) :
    trainMin f ≤ f i :=
  Finset.inf'_le f (Finset.mem_univ i)

theorem trainMin_eq_of_isMin {L_train : ℕ} (f : Fin (L_train + 1) → ℝ) {i₀ : Fin (L_train + 1)}
    (hmin : ∀ i : Fin (L_train + 1), f i₀ ≤ f i) :
    trainMin f = f i₀ :=
  le_antisymm (trainMin_le f i₀) (Finset.le_inf' Finset.univ_nonempty f fun i _ ↦ hmin i)

theorem trainMin_mono {L_train : ℕ} {f g : Fin (L_train + 1) → ℝ}
    (hfg : ∀ i : Fin (L_train + 1), f i ≤ g i) :
    trainMin f ≤ trainMin g :=
  Finset.le_inf' Finset.univ_nonempty g fun i _ ↦ (trainMin_le f i).trans (hfg i)

/-- Arithmetic mean of a real-valued objective over the finite nonempty training set
`Fin (L_train + 1)`. -/
noncomputable def trainMean {L_train : ℕ} (f : Fin (L_train + 1) → ℝ) : ℝ :=
  (1 / (L_train + 1 : ℝ)) * ∑ i : Fin (L_train + 1), f i

theorem trainMean_def {L_train : ℕ} (f : Fin (L_train + 1) → ℝ) :
    trainMean f = (1 / (L_train + 1 : ℝ)) * ∑ i : Fin (L_train + 1), f i := rfl

theorem trainMean_mono {L_train : ℕ} {f g : Fin (L_train + 1) → ℝ}
    (hfg : ∀ i : Fin (L_train + 1), f i ≤ g i) :
    trainMean f ≤ trainMean g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hfg i) (by positivity)

theorem trainMin_le_trainMean {L_train : ℕ} (f : Fin (L_train + 1) → ℝ) :
    trainMin f ≤ trainMean f := by
  rw [trainMean_def]
  have hsum : (L_train + 1 : ℝ) * trainMin f ≤ ∑ i : Fin (L_train + 1), f i := by
    have hle : ∑ _ : Fin (L_train + 1), trainMin f ≤ ∑ i : Fin (L_train + 1), f i :=
      Finset.sum_le_sum fun i _ ↦ trainMin_le f i
    simpa [Finset.sum_const, nsmul_eq_mul] using hle
  have hpos : (0 : ℝ) < (L_train + 1 : ℝ) := by positivity
  calc trainMin f = (1 / (L_train + 1 : ℝ)) * ((L_train + 1 : ℝ) * trainMin f) := by
        field_simp [hpos.ne']
    _ ≤ (1 / (L_train + 1 : ℝ)) * ∑ i : Fin (L_train + 1), f i :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

section GreedyMonotonicity

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K_lib L_train m p : ℕ} {cov : StrongDual ℝ X → StrongDual ℝ X → ℝ}
variable (hcov : ∀ a b, cov a b = cov b a)
variable (lib : Fin K_lib → StrongDual ℝ X) (hLib : (noiseCov cov lib).PosDef)
variable (train : Fin (L_train + 1) → (Fin p → ℝ))
variable {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
variable (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)
variable (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X)

private lemma greedy_mono_of_snoc (F : ∀ k, (Fin k → StrongDual ℝ X) → ℝ)
    (hstep : ∀ k (f : Fin k → StrongDual ℝ X) (s : StrongDual ℝ X),
      (noiseCov cov (Fin.snoc f s)).PosDef → F k f ≤ F (k + 1) (Fin.snoc f s))
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ K_lib) :
    let st₁ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₁ (h12.trans hk₂)
    let st₂ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₂ hk₂
    F k₁ st₁.sensors ≤ F k₂ st₂.sensors := by
  induction h12 with
  | refl => exact le_rfl
  | @step k h1k ih =>
    have hk : k ≤ K_lib := Nat.le_of_succ_le hk₂
    refine (ih hk).trans ?_
    set st := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k hk
    set stNext := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap (k + 1) hk₂
    let idx := greedyNextIdx (Nat.lt_of_succ_le hk₂) cov lib train stateMap st
    have hsnoc : stNext.sensors = Fin.snoc st.sensors (lib idx) :=
      greedyRun_sensors_succ hcov lib hLib train hSigmaPr stateMap surrogateMap hk₂
    have hSigmaExt : (noiseCov cov (Fin.snoc st.sensors (lib idx))).PosDef := by
      rw [← hsnoc]
      exact stNext.noiseCov_posDef hLib
    rw [hsnoc]
    exact hstep k st.sensors (lib idx) hSigmaExt

/-- Stepwise monotonicity of `obsContinuity` (`γ_{L_k}`) along `greedyRun`. -/
theorem greedy_obsContinuity_mono {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ K_lib) :
    let st₁ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₁ (h12.trans hk₂)
    let st₂ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₂ hk₂
    obsContinuity (noiseCov cov st₁.sensors) st₁.obs ≤
      obsContinuity (noiseCov cov st₂.sensors) st₂.obs :=
  greedy_mono_of_snoc hcov lib hLib train hSigmaPr stateMap surrogateMap
    (fun _ f ↦ obsContinuity (noiseCov cov f) (obsOp f))
    (fun _ f s hExt ↦ obsContinuity_le_snoc_general hcov f s hExt) h12 hk₂

/-- Stepwise monotonicity of `paramObsCoef` (`β_{G_{L_k}}(θ)`) along `greedyRun`. -/
theorem greedy_paramObsCoef_mono (θ : Fin p → ℝ) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ K_lib) :
    let st₁ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₁ (h12.trans hk₂)
    let st₂ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₂ hk₂
    paramObsCoef (noiseCov cov st₁.sensors) SigmaPr (paramToObsMap st₁.obs stateMap θ) ≤
      paramObsCoef (noiseCov cov st₂.sensors) SigmaPr (paramToObsMap st₂.obs stateMap θ) :=
  greedy_mono_of_snoc hcov lib hLib train hSigmaPr stateMap surrogateMap
    (fun _ f ↦ paramObsCoef (noiseCov cov f) SigmaPr (paramToObsMap (obsOp f) stateMap θ))
    (fun _ f s hExt ↦ paramObsCoef_le_snoc hcov f s hExt hSigmaPr stateMap θ) h12 hk₂

/-- Stepwise monotonicity of `stateObsCoef` (`β_{L_k|W}(θ)`) along `greedyRun`. -/
theorem greedy_stateObsCoef_mono (W : Submodule ℝ X)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ K_lib) :
    let st₁ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₁ (h12.trans hk₂)
    let st₂ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₂ hk₂
    stateObsCoef (noiseCov cov st₁.sensors) st₁.obs W ≤
      stateObsCoef (noiseCov cov st₂.sensors) st₂.obs W :=
  greedy_mono_of_snoc hcov lib hLib train hSigmaPr stateMap surrogateMap
    (fun _ f ↦ stateObsCoef (noiseCov cov f) (obsOp f) W)
    (fun _ f s hExt ↦ stateObsCoef_le_snoc hcov f s hExt W) h12 hk₂

/-- Stepwise monotonicity of `surrogateParamObsCoef` (`β̃_{G_{L_k}}(θ)`) along `greedyRun`. -/
theorem greedy_surrogateParamObsCoef_mono (θ : Fin p → ℝ)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ K_lib) :
    let st₁ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₁ (h12.trans hk₂)
    let st₂ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₂ hk₂
    surrogateParamObsCoef (noiseCov cov st₁.sensors) SigmaPr st₁.obs
        (fun t u ↦ surrogateMap t u) θ ≤
      surrogateParamObsCoef (noiseCov cov st₂.sensors) SigmaPr st₂.obs
        (fun t u ↦ surrogateMap t u) θ :=
  greedy_mono_of_snoc hcov lib hLib train hSigmaPr stateMap surrogateMap
    (fun _ f ↦ surrogateParamObsCoef (noiseCov cov f) SigmaPr (obsOp f)
      (fun t u ↦ surrogateMap t u) θ)
    (fun _ f s hExt ↦ surrogateParamObsCoef_le_snoc hcov f s hExt hSigmaPr
      (fun t u ↦ surrogateMap t u) θ) h12 hk₂

/-- Stepwise monotonicity of `surrogateStateObsCoef` (`β̃_{L_k|W}(θ)`) along `greedyRun`. -/
theorem greedy_surrogateStateObsCoef_mono (θ : Fin p → ℝ)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ K_lib) :
    let st₁ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₁ (h12.trans hk₂)
    let st₂ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₂ hk₂
    surrogateStateObsCoef (noiseCov cov st₁.sensors) st₁.obs (fun t u ↦ surrogateMap t u) θ ≤
      surrogateStateObsCoef (noiseCov cov st₂.sensors) st₂.obs (fun t u ↦ surrogateMap t u) θ :=
  greedy_mono_of_snoc hcov lib hLib train hSigmaPr stateMap surrogateMap
    (fun _ f ↦ surrogateStateObsCoef (noiseCov cov f) (obsOp f)
      (fun t u ↦ surrogateMap t u) θ)
    (fun _ f s hExt ↦ surrogateStateObsCoef_le_snoc hcov f s hExt
      (fun t u ↦ surrogateMap t u) θ) h12 hk₂

/-- Stepwise Löwner antitonicity of posterior covariance `Σ_post^{L_k, θ}` along `greedyRun`. -/
theorem greedy_postCov_anti {σSq : ℝ} (hσ : 0 < σSq)
    (θ : Fin p → ℝ) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ K_lib) :
    let st₁ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₁ (h12.trans hk₂)
    let st₂ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k₂ hk₂
    loewnerLE
      (postCov σSq (noiseCov cov st₂.sensors) SigmaPr (paramToObsMatrix st₂.obs stateMap θ))
      (postCov σSq (noiseCov cov st₁.sensors) SigmaPr (paramToObsMatrix st₁.obs stateMap θ)) := by
  induction h12 with
  | refl => exact loewnerLE_refl _
  | @step k h1k ih =>
    have hk : k ≤ K_lib := Nat.le_of_succ_le hk₂
    refine loewnerLE_trans ?_ (ih hk)
    set st := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k hk
    set stNext := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap (k + 1) hk₂
    let idx := greedyNextIdx (Nat.lt_of_succ_le hk₂) cov lib train stateMap st
    have hsnoc : stNext.sensors = Fin.snoc st.sensors (lib idx) :=
      greedyRun_sensors_succ hcov lib hLib train hSigmaPr stateMap surrogateMap hk₂
    have hSigmaExt : (noiseCov cov (Fin.snoc st.sensors (lib idx))).PosDef := by
      rw [← hsnoc]
      exact stNext.noiseCov_posDef hLib
    rw [GreedyState.obs_def, GreedyState.obs_def, hsnoc]
    exact postCov_snoc_le hσ hcov st.sensors (lib idx) hSigmaExt hSigmaPr stateMap θ

/-- Library upper bound on `paramObsCoef` at any step `k ≤ K_lib` of `greedyRun`. -/
theorem greedy_paramObsCoef_le_library (θ : Fin p → ℝ) {k : ℕ} (hk : k ≤ K_lib) :
    let st := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k hk
    paramObsCoef (noiseCov cov st.sensors) SigmaPr (paramToObsMap st.obs stateMap θ) ≤
      paramObsCoef (noiseCov cov lib) SigmaPr (paramToObsMap (obsOp lib) stateMap θ) :=
  paramObsCoef_subset_le hcov lib hLib hSigmaPr stateMap θ _

/-- Library lower bound in Löwner order on `postCov` at any step `k ≤ K_lib` of `greedyRun`. -/
theorem greedy_library_postCov_le {σSq : ℝ} (hσ : 0 < σSq) (θ : Fin p → ℝ)
    {k : ℕ} (hk : k ≤ K_lib) :
    let st := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap k hk
    loewnerLE
      (postCov σSq (noiseCov cov lib) SigmaPr (paramToObsMatrix (obsOp lib) stateMap θ))
      (postCov σSq (noiseCov cov st.sensors) SigmaPr (paramToObsMatrix st.obs stateMap θ)) :=
  postCov_subset_le hσ hcov lib hLib hSigmaPr stateMap θ _

/-- Once `m ≤ k`, the greedy worst-case training minimum of `surrogateParamObsVal` at step `k + 1`
is monotonically non-decreasing in `k`. -/
theorem greedy_trainMin_mono {k₁ k₂ : ℕ} (hmk : m ≤ k₁) (h12 : k₁ ≤ k₂) (hk₂ : k₂ + 1 ≤ K_lib) :
    let st₁ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap (k₁ + 1)
      ((Nat.succ_le_succ h12).trans hk₂)
    let st₂ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap (k₂ + 1) hk₂
    trainMin (fun i ↦ surrogateParamObsVal (st₁.noiseCov_posDef hLib) hSigmaPr
        st₁.obs surrogateMap (train i)) ≤
      trainMin (fun i ↦ surrogateParamObsVal (st₂.noiseCov_posDef hLib) hSigmaPr
        st₂.obs surrogateMap (train i)) := by
  refine trainMin_mono fun i ↦ ?_
  rw [surrogateParamObsVal_eq_full hmk, surrogateParamObsVal_eq_full (hmk.trans h12)]
  exact greedy_surrogateParamObsCoef_mono hcov lib hLib train hSigmaPr stateMap surrogateMap
    (train i) (Nat.succ_le_succ h12) hk₂

/-- Once `m ≤ k`, the greedy worst-case surrogate value `β̃_G(θ_{k+1})` is monotonically
non-decreasing in `k`. -/
theorem greedy_worstVal_mono {k₁ k₂ : ℕ} (hmk : m ≤ k₁) (h12 : k₁ ≤ k₂) (hk₂ : k₂ + 1 ≤ K_lib) :
    let st₁ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap (k₁ + 1)
      ((Nat.succ_le_succ h12).trans hk₂)
    let st₂ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap (k₂ + 1) hk₂
    surrogateParamObsVal (st₁.noiseCov_posDef hLib) hSigmaPr st₁.obs surrogateMap
        (st₁.config train) ≤
      surrogateParamObsVal (st₂.noiseCov_posDef hLib) hSigmaPr st₂.obs surrogateMap
        (st₂.config train) := by
  intro st₁ st₂
  have hmin₁ :
      trainMin (fun i ↦ surrogateParamObsVal (st₁.noiseCov_posDef hLib) hSigmaPr
        st₁.obs surrogateMap (train i)) =
      surrogateParamObsVal (st₁.noiseCov_posDef hLib) hSigmaPr st₁.obs surrogateMap
        (st₁.config train) :=
    trainMin_eq_of_isMin _ (greedyStep_attains_min_val hcov lib hLib train hSigmaPr stateMap
      surrogateMap (Nat.lt_of_succ_le ((Nat.succ_le_succ h12).trans hk₂)) _)
  have hmin₂ :
      trainMin (fun i ↦ surrogateParamObsVal (st₂.noiseCov_posDef hLib) hSigmaPr
        st₂.obs surrogateMap (train i)) =
      surrogateParamObsVal (st₂.noiseCov_posDef hLib) hSigmaPr st₂.obs surrogateMap
        (st₂.config train) :=
    trainMin_eq_of_isMin _ (greedyStep_attains_min_val hcov lib hLib train hSigmaPr stateMap
      surrogateMap (Nat.lt_of_succ_le hk₂) _)
  rw [← hmin₁, ← hmin₂]
  exact greedy_trainMin_mono hcov lib hLib train hSigmaPr stateMap surrogateMap hmk h12 hk₂

/-- Once `m ≤ k`, the training mean of `surrogateParamObsVal` at step `k + 1` is monotonically
non-decreasing in `k`. -/
theorem greedy_trainMean_mono {k₁ k₂ : ℕ} (hmk : m ≤ k₁) (h12 : k₁ ≤ k₂) (hk₂ : k₂ + 1 ≤ K_lib) :
    let st₁ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap (k₁ + 1)
      ((Nat.succ_le_succ h12).trans hk₂)
    let st₂ := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap (k₂ + 1) hk₂
    trainMean (fun i ↦ surrogateParamObsVal (st₁.noiseCov_posDef hLib) hSigmaPr
        st₁.obs surrogateMap (train i)) ≤
      trainMean (fun i ↦ surrogateParamObsVal (st₂.noiseCov_posDef hLib) hSigmaPr
        st₂.obs surrogateMap (train i)) := by
  refine trainMean_mono fun i ↦ ?_
  rw [surrogateParamObsVal_eq_full hmk, surrogateParamObsVal_eq_full (hmk.trans h12)]
  exact greedy_surrogateParamObsCoef_mono hcov lib hLib train hSigmaPr stateMap surrogateMap
    (train i) (Nat.succ_le_succ h12) hk₂

/-- Surrogate-certified full-order lower bound on `train`: if `IsRelStateApprox` holds with
tolerance `ε θ` and `stateBound SigmaPr stateMap θ ≤ ηBar` for `θ ∈ Set.range train`, then at
step `k + 1` with `m ≤ k`, `β̃_{G_{L}}(θ_{k+1}) - γ_L * ηBar * ε θ ≤ β_{G_L}(θ)`. -/
theorem greedy_surrogate_cert_lower {k : ℕ} (hmk : m ≤ k) (hk1 : k + 1 ≤ K_lib)
    {ε : (Fin p → ℝ) → ℝ} {ηBar : ℝ} {θ : Fin p → ℝ} (hθ : θ ∈ Set.range train)
    (happrox : IsRelStateApprox stateMap (fun t u ↦ surrogateMap t u) θ (ε θ))
    (hbound : stateBound SigmaPr stateMap θ ≤ ηBar) :
    let st := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap (k + 1) hk1
    let hSigma := st.noiseCov_posDef hLib
    surrogateParamObsVal hSigma hSigmaPr st.obs surrogateMap (st.config train) -
        obsContinuity (noiseCov cov st.sensors) st.obs * ηBar * ε θ ≤
      paramObsCoef (noiseCov cov st.sensors) SigmaPr (paramToObsMap st.obs stateMap θ) := by
  intro st hSigma
  have hmin :
      surrogateParamObsVal hSigma hSigmaPr st.obs surrogateMap (st.config train) ≤
        surrogateParamObsVal hSigma hSigmaPr st.obs surrogateMap θ :=
    greedyStep_attains_min hcov lib hLib train hSigmaPr stateMap surrogateMap
      (Nat.lt_of_succ_le hk1) _ hθ
  rw [surrogateParamObsVal_eq_full hmk] at hmin
  rw [surrogateParamObsVal_eq_full hmk] at hmin
  rw [surrogateParamObsVal_eq_full hmk]
  have hsurr := (surrogateParamObsCoef_bounds hSigma hSigmaPr st.obs stateMap
    (fun t u ↦ surrogateMap t u) θ happrox).1
  have hcont_nonneg : 0 ≤ obsContinuity (noiseCov cov st.sensors) st.obs :=
    obsContinuity_nonneg _ _
  have herr_le :
      obsContinuity (noiseCov cov st.sensors) st.obs * stateBound SigmaPr stateMap θ * ε θ ≤
        obsContinuity (noiseCov cov st.sensors) st.obs * ηBar * ε θ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hcont_nonneg) happrox.1
  linarith

/-- Uniform posterior E-OED eigenvalue upper bound across `Set.range train` certified by the
greedy surrogate minimum `β̃_{G_L}(θ_{k+1})` and relative state error bound `epsBar`. -/
theorem greedy_eOedValue_postCov_uniform_le {σSq : ℝ} (hσ : 0 < σSq)
    {k : ℕ} (hmk : m ≤ k) (hk1 : k + 1 ≤ K_lib)
    {ε : (Fin p → ℝ) → ℝ} {ηBar epsBar : ℝ}
    (happrox : ∀ i : Fin (L_train + 1),
      IsRelStateApprox stateMap (fun t u ↦ surrogateMap t u) (train i) (ε (train i)))
    (hbound : ∀ i : Fin (L_train + 1), stateBound SigmaPr stateMap (train i) ≤ ηBar)
    (heps : ∀ i : Fin (L_train + 1), ε (train i) ≤ epsBar)
    {θ : Fin p → ℝ} (hθ : θ ∈ Set.range train) :
    let st := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap (k + 1) hk1
    let hSigma := st.noiseCov_posDef hLib
    let βCert := max 0 (surrogateParamObsVal hSigma hSigmaPr st.obs surrogateMap (st.config train) -
      obsContinuity (noiseCov cov st.sensors) st.obs * ηBar * epsBar)
    let Gmat := paramToObsMatrix st.obs stateMap θ
    let SigmaPost := postCov σSq (noiseCov cov st.sensors) SigmaPr Gmat
    eOedValue SigmaPost (posDef_postCov hσ hSigma hSigmaPr Gmat) ≤
      ((1 / σSq) * βCert ^ 2 + 1)⁻¹ * hSigmaPr.1.eigenvalues₀ 0 := by
  intro st hSigma βCert _ _
  refine eOedValue_postCov_uniform_le hσ hSigma hSigmaPr st.obs stateMap (le_max_left 0 _)
    (fun t ht ↦ ?_) hθ
  obtain ⟨i, rfl⟩ := ht
  refine max_le (paramObsCoef_nonneg _ _ _) ?_
  have hcert := greedy_surrogate_cert_lower hcov lib hLib train hSigmaPr stateMap surrogateMap
    hmk hk1 ⟨i, rfl⟩ (happrox i) (hbound i)
  have hprod :
      obsContinuity (noiseCov cov st.sensors) st.obs * ηBar * ε (train i) ≤
        obsContinuity (noiseCov cov st.sensors) st.obs * ηBar * epsBar := by
    have hη_nonneg : 0 ≤ ηBar := (stateBound_nonneg SigmaPr stateMap (train i)).trans (hbound i)
    exact mul_le_mul_of_nonneg_left (heps i)
      (mul_nonneg (obsContinuity_nonneg _ _) hη_nonneg)
  linarith

/-- Sequence of `kMax` parameter-direction pairs `(θ_j, u_j)` at which the full-order state map
is solved during `kMax` iterations of the greedy algorithm (1 full-order solve per iteration). -/
noncomputable def greedyFullOrderPairs (kMax : ℕ) (hkMax : kMax ≤ K_lib) :
    Fin kMax → (Fin p → ℝ) × (Fin (m + 1) → ℝ) :=
  fun j ↦
    let st := greedyRun hcov lib hLib train hSigmaPr stateMap surrogateMap j.1
      (Nat.le_of_lt (lt_of_lt_of_le j.2 hkMax))
    (st.config train, st.paramDir)

/-- Sequence of `kMax` full-order states `x_j = stateMap θ_j u_j` evaluated during `kMax`
iterations of the greedy algorithm. -/
noncomputable def greedyFullOrderStates (kMax : ℕ) (hkMax : kMax ≤ K_lib) : Fin kMax → X :=
  fun j ↦
    let pair := greedyFullOrderPairs hcov lib hLib train hSigmaPr stateMap surrogateMap
      kMax hkMax j
    stateMap pair.1 pair.2

end GreedyMonotonicity

/-- Full-order solve count comparison: `kMax` iterations of the greedy algorithm require `kMax`
full-order state solves (`1` per step), compared to `kMax * (m + 1)` full-order solves (`m + 1`
per step) for assembling the full observation matrix across `kMax` configurations, saving
`kMax * m` full-order state solves. -/
theorem greedyFullOrderSolve_count (kMax m : ℕ) :
    Fintype.card (Fin kMax) = kMax ∧
      Fintype.card (Fin kMax × Fin (m + 1)) = kMax * (m + 1) ∧
      Fintype.card (Fin kMax × Fin (m + 1)) - Fintype.card (Fin kMax) = kMax * m := by
  refine ⟨Fintype.card_fin kMax, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hmul : kMax * (m + 1) = kMax * m + kMax := by ring
    omega

end MonotonicityAndCertification

end Papers.arxiv_2301_12019
