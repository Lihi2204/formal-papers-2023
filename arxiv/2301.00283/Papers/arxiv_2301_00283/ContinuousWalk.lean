module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, "Scaling limit of the time
   averaged distribution for continuous time quantum walk and Szegedy's walk on the path",
   arXiv:2301.00283 (v1), https://arxiv.org/abs/2301.00283v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00283/README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.CDF
public import Papers.arxiv_2301_00283.JacobiSpectrum

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuous-Time Quantum Walk Spectral Decomposition and Time-Averaged Distribution

Spectral decomposition of the continuous-time quantum walk evolution operator `B.ctqwOp t`,
convergence and closed-form spectral formula for the Cesàro time-averaged distribution
`B.ctqwTimeAvg`, and the cumulative distribution function `B.ctqwCDF` of the time-averaged random
variable $\bar{X}_n^C$ on the path graph $P_{n+1}$ (`Fin (n + 1)`), proved under standard Lean
axioms from Section 2 and Section 3 of Yusuke Ide, `arXiv:2301.00283v1`.

## Main declarations

- `Papers.arxiv_2301_00283.BirthDeathChain.ctqwOp_eq_sum`,
  `Papers.arxiv_2301_00283.BirthDeathChain.ctqwOp_eq_exp_mul_sum`,
  `Papers.arxiv_2301_00283.BirthDeathChain.ctqwOp_apply`: spectral decomposition of
  $U_{\mathrm{CTQW}}(t) = \exp(it\mathcal{L})$ in the Jacobi eigenbasis.
- `Papers.arxiv_2301_00283.BirthDeathChain.tendsto_ctqwTimeAvg`,
  `Papers.arxiv_2301_00283.BirthDeathChain.ctqwTimeAvg_eq_sum`: convergence of the Cesàro time
  average $\frac{1}{T}\int_0^T \mathbb{P}(X_t^C = j \mid X_0^C = 0)\,dt$ as $T \to \infty$ to
  $\sum_{\ell=0}^n |v_\ell(j)|^2 |v_\ell(0)|^2$, using simplicity of the Jacobi spectrum.
- `Papers.arxiv_2301_00283.BirthDeathChain.ctqwTimeAvg_nonneg`,
  `Papers.arxiv_2301_00283.BirthDeathChain.sum_ctqwTimeAvg_eq_one`: nonnegativity and
  normalization of $\bar{p}_C$.
- `Papers.arxiv_2301_00283.BirthDeathChain.ctqwPMF`,
  `Papers.arxiv_2301_00283.BirthDeathChain.ctqwCDF`,
  `Papers.arxiv_2301_00283.BirthDeathChain.ctqwCDF_eq_sum`,
  `Papers.arxiv_2301_00283.BirthDeathChain.ctqwCDF_nat_eq_sum`,
  `Papers.arxiv_2301_00283.BirthDeathChain.ctqwCDF_nat_eq_spectral_sum`: probability mass
  function and cumulative distribution function $\bar{F}_n^C(x) = \sum_{j \le x} \bar{p}_C(j)$.

## Source correspondence

- `main.tex`: Section 2 (lines 217–238) and Section 3
  (, lines 321–356 and 518–534).

## Formalization Notes

None for the continuous-time quantum walk formulas. Note that the integer cumulative sum formula
stated for $0 \le k \le n - 1$ on lines 518–534 holds for all $0 \le k \le n$.
-/

public section

namespace Papers.arxiv_2301_00283

namespace BirthDeathChain

open Filter Matrix MeasureTheory
open scoped ENNReal Topology

section SpectralDecomposition

variable {n : ℕ} (B : BirthDeathChain n)

private noncomputable def eigUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun j ℓ ↦ (B.jacobiEigVec ℓ j : ℂ)

private theorem eigUnitary_conjTranspose_mul :
    (eigUnitary B)ᴴ * eigUnitary B = 1 := by
  ext ℓ m
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [eigUnitary, conjTranspose_apply, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hdot : ∑ j : Fin (n + 1), B.jacobiEigVec ℓ j * B.jacobiEigVec m j =
      if ℓ = m then 1 else 0 := by
    simpa [dotProduct] using B.jacobiEigVec_dotProduct ℓ m
  rw [hdot]
  split_ifs <;> simp

private theorem eigUnitary_mul_conjTranspose :
    eigUnitary B * (eigUnitary B)ᴴ = 1 :=
  mul_eq_one_comm.mp B.eigUnitary_conjTranspose_mul

private theorem eigUnitary_mul_diagonal_mul_conjTranspose (d : Fin (n + 1) → ℂ) :
    eigUnitary B * Matrix.diagonal d * (eigUnitary B)ᴴ =
      ∑ ℓ : Fin (n + 1),
        d ℓ • (Matrix.vecMulVec (B.jacobiEigVec ℓ) (B.jacobiEigVec ℓ)).map Complex.ofRealHom := by
  ext j k
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.mul_diagonal]
  simp only [eigUnitary, conjTranspose_apply, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Matrix.vecMulVec_apply, Complex.ofReal_mul]
  ring

/-- Spectral decomposition of the CTQW evolution operator:
`U_CTQW(t) = ∑ ℓ, exp(i t (1 - λ_ℓ)) • |v_ℓ⟩⟨v_ℓ|`. -/
theorem ctqwOp_eq_sum (t : ℝ) :
    B.ctqwOp t = ∑ ℓ : Fin (n + 1),
      Complex.exp (Complex.I * (t : ℂ) * (1 - (B.jacobiEig ℓ : ℂ))) •
        (Matrix.vecMulVec (B.jacobiEigVec ℓ) (B.jacobiEigVec ℓ)).map Complex.ofRealHom := by
  let U := eigUnitary B
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, B.eigUnitary_mul_conjTranspose,
    B.eigUnitary_conjTranspose_mul⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv B.eigUnitary_mul_conjTranspose
  let d : Fin (n + 1) → ℂ := fun ℓ ↦ Complex.I * (t : ℂ) * (1 - (B.jacobiEig ℓ : ℂ))
  have hL : (Complex.I * (t : ℂ)) • B.normLaplacian.map Complex.ofRealHom =
      U * Matrix.diagonal d * U⁻¹ := by
    rw [hU_inv, B.eigUnitary_mul_diagonal_mul_conjTranspose d, B.normLaplacian_eq_sum_vecMulVec]
    ext j k
    simp only [Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Finset.mul_sum, d]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [B.ctqwOp_def t, hL, Matrix.exp_conj U (Matrix.diagonal d) hU_unit,
    Matrix.exp_diagonal, hU_inv]
  have hexp : NormedSpace.exp d = fun ℓ ↦ Complex.exp (d ℓ) := by
    ext ℓ
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rw [hexp]
  exact B.eigUnitary_mul_diagonal_mul_conjTranspose (fun ℓ ↦ Complex.exp (d ℓ))

/-- Factored spectral decomposition of the CTQW evolution operator:
`U_CTQW(t) = exp(i t) • ∑ ℓ, exp(-i t λ_ℓ) • |v_ℓ⟩⟨v_ℓ|`. -/
theorem ctqwOp_eq_exp_mul_sum (t : ℝ) :
    B.ctqwOp t = Complex.exp (Complex.I * (t : ℂ)) •
      ∑ ℓ : Fin (n + 1),
        Complex.exp (-Complex.I * (t : ℂ) * (B.jacobiEig ℓ : ℂ)) •
          (Matrix.vecMulVec (B.jacobiEigVec ℓ) (B.jacobiEigVec ℓ)).map Complex.ofRealHom := by
  rw [B.ctqwOp_eq_sum t, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hexp : Complex.I * (t : ℂ) * (1 - (B.jacobiEig ℓ : ℂ)) =
      Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) * (B.jacobiEig ℓ : ℂ) := by ring
  rw [hexp, Complex.exp_add, mul_smul]

/-- Entrywise formula for `U_CTQW(t)` in the Jacobi eigenbasis. -/
theorem ctqwOp_apply (t : ℝ) (j k : Fin (n + 1)) :
    B.ctqwOp t j k = ∑ ℓ : Fin (n + 1),
      Complex.exp (Complex.I * (t : ℂ) * (1 - (B.jacobiEig ℓ : ℂ))) *
        (B.jacobiEigVec ℓ j : ℂ) * (B.jacobiEigVec ℓ k : ℂ) := by
  rw [B.ctqwOp_eq_sum t, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Matrix.vecMulVec_apply, Complex.ofReal_mul]
  ring

end SpectralDecomposition

section TimeAverage

variable {n : ℕ} (B : BirthDeathChain n)

/-- Trigonometric expansion of the transition probability `P(X^C_t = j | X^C_0 = 0)` over pairs
of Jacobi modes. -/
theorem ctqwProbAt_eq_sum_cos (t : ℝ) (j : Fin (n + 1)) :
    B.ctqwProbAt t j =
      ∑ ℓ : Fin (n + 1), ∑ m : Fin (n + 1),
        (B.jacobiEigVec ℓ j * B.jacobiEigVec ℓ 0 *
          B.jacobiEigVec m j * B.jacobiEigVec m 0) *
          Real.cos (t * (B.jacobiEig m - B.jacobiEig ℓ)) := by
  have hnorm : B.ctqwProbAt t j = (B.ctqwOp t j 0 * star (B.ctqwOp t j 0)).re := by
    rw [B.ctqwProbAt_def t j, Complex.star_def, mul_comm, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hnorm, B.ctqwOp_apply t j 0, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  let c : ℝ := B.jacobiEigVec ℓ j * B.jacobiEigVec ℓ 0 * B.jacobiEigVec m j * B.jacobiEigVec m 0
  let θ : ℝ := t * (B.jacobiEig m - B.jacobiEig ℓ)
  have hprod :
      Complex.exp (Complex.I * (t : ℂ) * (1 - (B.jacobiEig ℓ : ℂ))) *
          (B.jacobiEigVec ℓ j : ℂ) * (B.jacobiEigVec ℓ 0 : ℂ) *
        star (Complex.exp (Complex.I * (t : ℂ) * (1 - (B.jacobiEig m : ℂ))) *
          (B.jacobiEigVec m j : ℂ) * (B.jacobiEigVec m 0 : ℂ)) =
      (c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, map_sub, map_one,
      Complex.conj_I, Complex.conj_ofReal]
    have hreord :
        Complex.exp (Complex.I * (t : ℂ) * (1 - (B.jacobiEig ℓ : ℂ))) *
            (B.jacobiEigVec ℓ j : ℂ) * (B.jacobiEigVec ℓ 0 : ℂ) *
          (Complex.exp (-Complex.I * (t : ℂ) * (1 - (B.jacobiEig m : ℂ))) *
            (B.jacobiEigVec m j : ℂ) * (B.jacobiEigVec m 0 : ℂ)) =
        ((B.jacobiEigVec ℓ j : ℂ) * (B.jacobiEigVec ℓ 0 : ℂ) *
            (B.jacobiEigVec m j : ℂ) * (B.jacobiEigVec m 0 : ℂ)) *
          (Complex.exp (Complex.I * (t : ℂ) * (1 - (B.jacobiEig ℓ : ℂ))) *
            Complex.exp (-Complex.I * (t : ℂ) * (1 - (B.jacobiEig m : ℂ)))) := by ring
    rw [hreord, ← Complex.exp_add]
    have hexp : Complex.I * (t : ℂ) * (1 - (B.jacobiEig ℓ : ℂ)) +
        -Complex.I * (t : ℂ) * (1 - (B.jacobiEig m : ℂ)) = (θ : ℂ) * Complex.I := by
      simp only [θ, Complex.ofReal_mul, Complex.ofReal_sub]
      ring
    have hc : (B.jacobiEigVec ℓ j : ℂ) * (B.jacobiEigVec ℓ 0 : ℂ) *
        (B.jacobiEigVec m j : ℂ) * (B.jacobiEigVec m 0 : ℂ) = (c : ℂ) := by
      simp [c]
    rw [hexp, hc]
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Continuity of `t ↦ B.ctqwProbAt t j`. -/
theorem continuous_ctqwProbAt (j : Fin (n + 1)) : Continuous (fun t ↦ B.ctqwProbAt t j) := by
  simp_rw [B.ctqwProbAt_eq_sum_cos _ j]
  refine continuous_finsetSum _ fun ℓ _ ↦ continuous_finsetSum _ fun m _ ↦ ?_
  exact continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))

/-- Interval integrability of `t ↦ B.ctqwProbAt t j` on every compact interval. -/
theorem intervalIntegrable_ctqwProbAt (a b : ℝ) (j : Fin (n + 1)) :
    IntervalIntegrable (fun t ↦ B.ctqwProbAt t j) volume a b :=
  (B.continuous_ctqwProbAt j).intervalIntegrable a b

private theorem tendsto_inv_mul_integral_cos_zero :
    Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (t * 0))
      Filter.atTop (𝓝 1) := by
  have heq : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[Filter.atTop]
      fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (t * 0) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    simp [inv_mul_cancel₀ hT.ne']
  exact tendsto_const_nhds.congr' heq

private theorem tendsto_inv_mul_integral_cos_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) :
    Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (t * ω))
      Filter.atTop (𝓝 0) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin (s * ω) / ω) (Real.cos (t * ω)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s * ω) (1 * ω) t := (hasDerivAt_id t).mul_const ω
    have h2 := h1.sin.div_const ω
    simpa [mul_div_assoc, div_self hω] using h2
  have hint : ∀ T : ℝ, (∫ t in (0 : ℝ)..T, Real.cos (t * ω)) = Real.sin (T * ω) / ω := by
    intro T
    have hcont : Continuous (fun t : ℝ ↦ Real.cos (t * ω)) :=
      Real.continuous_cos.comp (continuous_id.mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hcont.intervalIntegrable 0 T)]
    simp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Filter.Tendsto (fun T : ℝ ↦ |ω|⁻¹ * T⁻¹) Filter.atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul |ω|⁻¹
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  rw [hint T, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hT), abs_div]
  have hsin : |Real.sin (T * ω)| / |ω| ≤ 1 / |ω| :=
    div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg ω)
  calc T⁻¹ * (|Real.sin (T * ω)| / |ω|)
      ≤ T⁻¹ * (1 / |ω|) := mul_le_mul_of_nonneg_left hsin (inv_nonneg.mpr hT.le)
    _ = |ω|⁻¹ * T⁻¹ := by rw [one_div, mul_comm]

/-- Cesàro time average `(1 / T) ∫_0^T P(X^C_t = j | X^C_0 = 0) dt` converges as `T → ∞` to the
spectral sum `∑ ℓ, v_ℓ(j)^2 * v_ℓ(0)^2`. -/
theorem tendsto_ctqwTimeAvg (j : Fin (n + 1)) :
    Filter.Tendsto
      (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, B.ctqwProbAt t j)
      Filter.atTop
      (𝓝 (∑ ℓ : Fin (n + 1), B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2)) := by
  let c : Fin (n + 1) → Fin (n + 1) → ℝ := fun ℓ m ↦
    B.jacobiEigVec ℓ j * B.jacobiEigVec ℓ 0 * B.jacobiEigVec m j * B.jacobiEigVec m 0
  let ω : Fin (n + 1) → Fin (n + 1) → ℝ := fun ℓ m ↦ B.jacobiEig m - B.jacobiEig ℓ
  have hint_eq : ∀ T : ℝ, T⁻¹ * (∫ t in (0 : ℝ)..T, B.ctqwProbAt t j) =
      ∑ ℓ : Fin (n + 1), ∑ m : Fin (n + 1),
        c ℓ m * (T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (t * ω ℓ m)) := by
    intro T
    simp_rw [B.ctqwProbAt_eq_sum_cos _ j]
    have hcont : ∀ ℓ m : Fin (n + 1),
        Continuous (fun t : ℝ ↦ c ℓ m * Real.cos (t * ω ℓ m)) := fun ℓ m ↦
      continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
    rw [intervalIntegral.integral_finsetSum fun ℓ _ ↦
      (continuous_finsetSum _ fun m _ ↦ hcont ℓ m).intervalIntegrable 0 T]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun m _ ↦ (hcont ℓ m).intervalIntegrable 0 T,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [hint_eq]
  have hlim_sum :
      (∑ ℓ : Fin (n + 1), B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) =
      ∑ ℓ : Fin (n + 1), ∑ m : Fin (n + 1), c ℓ m * (if ℓ = m then 1 else 0) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.sum_eq_single ℓ]
    · simp only [↓reduceIte, mul_one, c]
      ring
    · intro m _ hm
      simp [hm.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hlim_sum]
  refine tendsto_finsetSum _ fun ℓ _ ↦ tendsto_finsetSum _ fun m _ ↦ ?_
  refine Tendsto.const_mul (c ℓ m) ?_
  by_cases hℓm : ℓ = m
  · subst hℓm
    simpa [ω] using tendsto_inv_mul_integral_cos_zero
  · simp only [hℓm, ↓reduceIte]
    have hne : ω ℓ m ≠ 0 := sub_ne_zero.mpr fun h ↦ hℓm (B.jacobiEig_injective h.symm)
    exact tendsto_inv_mul_integral_cos_of_ne_zero hne

/-- Closed-form spectral expression for the CTQW time-averaged distribution:
`p̄_C(j) = ∑ ℓ, v_ℓ(j)^2 * v_ℓ(0)^2`. -/
theorem ctqwTimeAvg_eq_sum (j : Fin (n + 1)) :
    B.ctqwTimeAvg j =
      ∑ ℓ : Fin (n + 1), B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2 := by
  rw [B.ctqwTimeAvg_def j, (B.tendsto_ctqwTimeAvg j).limUnder_eq]

/-- Nonnegativity `0 ≤ p̄_C(j)` of the CTQW time-averaged distribution. -/
theorem ctqwTimeAvg_nonneg (j : Fin (n + 1)) : 0 ≤ B.ctqwTimeAvg j := by
  rw [B.ctqwTimeAvg_eq_sum j]
  exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Normalization `∑ j, p̄_C(j) = 1` of the CTQW time-averaged distribution. -/
@[simp]
theorem sum_ctqwTimeAvg_eq_one : ∑ j : Fin (n + 1), B.ctqwTimeAvg j = 1 := by
  calc ∑ j : Fin (n + 1), B.ctqwTimeAvg j
      = ∑ j : Fin (n + 1), ∑ ℓ : Fin (n + 1),
          B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ B.ctqwTimeAvg_eq_sum j
    _ = ∑ ℓ : Fin (n + 1),
          (∑ j : Fin (n + 1), B.jacobiEigVec ℓ j ^ 2) * B.jacobiEigVec ℓ 0 ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ℓ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ ℓ : Fin (n + 1), B.jacobiEigVec ℓ 0 ^ 2 := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          have hnorm : ∑ j : Fin (n + 1), B.jacobiEigVec ℓ j ^ 2 = 1 := by
            simpa [dotProduct, sq] using B.jacobiEigVec_dotProduct ℓ ℓ
          rw [hnorm, one_mul]
    _ = 1 := by
          simpa [sq] using B.sum_jacobiEigVec_mul 0 0

/-- Upper bound `p̄_C(j) ≤ 1` for every vertex `j`. -/
theorem ctqwTimeAvg_le_one (j : Fin (n + 1)) : B.ctqwTimeAvg j ≤ 1 := by
  rw [← B.sum_ctqwTimeAvg_eq_one]
  exact Finset.single_le_sum (fun k _ ↦ B.ctqwTimeAvg_nonneg k) (Finset.mem_univ j)

end TimeAverage

section DistributionFunction

variable {n : ℕ} (B : BirthDeathChain n)

/-- Normalization of `ENNReal.ofReal (B.ctqwTimeAvg j)` over `Fin (n + 1)`. -/
theorem sum_ofReal_ctqwTimeAvg :
    ∑ j : Fin (n + 1), ENNReal.ofReal (B.ctqwTimeAvg j) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ B.ctqwTimeAvg_nonneg j),
    B.sum_ctqwTimeAvg_eq_one, ENNReal.ofReal_one]

/-- Probability mass function of the time-averaged CTQW random variable `X̄_n^C` on
`Fin (n + 1)`. -/
noncomputable def ctqwPMF : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (B.ctqwTimeAvg j)) B.sum_ofReal_ctqwTimeAvg

/-- Definitional formula for `ctqwPMF`. -/
theorem ctqwPMF_def :
    B.ctqwPMF =
      PMF.ofFintype (fun j ↦ ENNReal.ofReal (B.ctqwTimeAvg j)) B.sum_ofReal_ctqwTimeAvg := by
  rw [ctqwPMF]

/-- Mass assigned to vertex `j` by `ctqwPMF`. -/
@[simp]
theorem ctqwPMF_apply (j : Fin (n + 1)) :
    B.ctqwPMF j = ENNReal.ofReal (B.ctqwTimeAvg j) := by
  rw [ctqwPMF_def, PMF.ofFintype_apply]

/-- Real-valued probability mass `(B.ctqwPMF j).toReal = B.ctqwTimeAvg j`. -/
theorem ctqwPMF_toReal (j : Fin (n + 1)) :
    (B.ctqwPMF j).toReal = B.ctqwTimeAvg j := by
  rw [ctqwPMF_apply, ENNReal.toReal_ofReal (B.ctqwTimeAvg_nonneg j)]

/-- Cumulative distribution function `F̄_n^C(x) = P(X̄_n^C ≤ x)` of the real-valued pushforward of
`ctqwPMF`. -/
noncomputable def ctqwCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (B.ctqwPMF.toMeasure.map (fun j : Fin (n + 1) ↦ (j : ℝ))) x

/-- Definitional formula for `ctqwCDF`. -/
theorem ctqwCDF_def (x : ℝ) :
    B.ctqwCDF x =
      ProbabilityTheory.cdf (B.ctqwPMF.toMeasure.map (fun j : Fin (n + 1) ↦ (j : ℝ))) x := by
  rw [ctqwCDF]

/-- Explicit finite-sum formula `F̄_n^C(x) = ∑_{j ≤ x} p̄_C(j)` for all `x : ℝ`. -/
theorem ctqwCDF_eq_sum (x : ℝ) :
    B.ctqwCDF x = ∑ j : Fin (n + 1) with (j.1 : ℝ) ≤ x, B.ctqwTimeAvg j := by
  classical
  have hmeas : Measurable (fun j : Fin (n + 1) ↦ (j : ℝ)) := measurable_of_finite _
  have hprob : IsProbabilityMeasure (B.ctqwPMF.toMeasure.map (fun j : Fin (n + 1) ↦ (j : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [B.ctqwCDF_def x, ProbabilityTheory.cdf_eq_real, Measure.real,
    Measure.map_apply hmeas measurableSet_Iic, PMF.toMeasure_apply_fintype]
  rw [ENNReal.toReal_sum]
  · simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_Iic]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · exact B.ctqwPMF_toReal j
    · exact ENNReal.toReal_zero
  · intro j _
    simp only [Set.indicator_apply]
    split_ifs
    · exact B.ctqwPMF.apply_ne_top j
    · exact ENNReal.zero_ne_top

/-- Cumulative distribution function at integer points `0 ≤ k ≤ n` in terms of `Finset.Iic`:
`F̄_n^C(k) = ∑_{j ≤ ⟨k, _⟩} p̄_C(j)`. -/
theorem ctqwCDF_nat_eq_sum_Iic {k : ℕ} (hk : k ≤ n) :
    B.ctqwCDF k = ∑ j ∈ Finset.Iic ⟨k, Nat.lt_succ_of_le hk⟩, B.ctqwTimeAvg j := by
  rw [B.ctqwCDF_eq_sum k]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [Fin.le_def]

/-- Cumulative distribution function at integer points `0 ≤ k ≤ n`:
`F̄_n^C(k) = ∑_{j=0}^k p̄_C(j)`. -/
theorem ctqwCDF_nat_eq_sum {k : ℕ} (hk : k ≤ n) :
    B.ctqwCDF k = ∑ j : Fin (n + 1) with j.1 ≤ k, B.ctqwTimeAvg j := by
  rw [B.ctqwCDF_nat_eq_sum_Iic hk]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [Fin.le_def]

/-- Spectral double-sum expression for `F̄_n^C(k)` at integer points `0 ≤ k ≤ n`:
`F̄_n^C(k) = ∑_{j=0}^k ∑_{ℓ=0}^n v_ℓ(j)^2 * v_ℓ(0)^2`. -/
theorem ctqwCDF_nat_eq_spectral_sum {k : ℕ} (hk : k ≤ n) :
    B.ctqwCDF k = ∑ j : Fin (n + 1) with j.1 ≤ k,
      ∑ ℓ : Fin (n + 1), B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2 := by
  rw [B.ctqwCDF_nat_eq_sum hk]
  exact Finset.sum_congr rfl fun j _ ↦ B.ctqwTimeAvg_eq_sum j

end DistributionFunction

end BirthDeathChain

end Papers.arxiv_2301_00283
