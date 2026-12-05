module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Cheng Jiang, Hui-Ming Wang, "Two-phase
   Unsourced Random Access in Massive MIMO: Performance Analysis and Approximate Message Passing
   Decoder", arXiv:2306.15193 (v1), https://arxiv.org/abs/2306.15193. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_15193/README.md.
-/

public import Papers.arxiv_2306_15193.ReplicaSymmetryDet
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Topology.Instances.Matrix

/-!
# Replica-Symmetric Potential, Saddle-Point Stationarity, and Free Entropy

Formalizes the single-site replicated moment and Hubbard–Stratonovich continuation, the
replica-symmetric potential $\tilde{\Phi}$ and $n \to 0$ replica-trick limits, primal saddle-point
directional derivatives and stationarity, the Bayes-optimal Nishimori reduction to
$\bar{\Phi}(\mathbf{E})$, and Theorem 1 from Section IV.A and Appendix A of Jiang and Wang
(`arXiv:2306.15193v1`), proved under standard Lean axioms.

## Main declarations & source correspondence
- `rsSingleSiteReplicatedMoment`, `rsSingleSiteAnalyticMoment`,
  `rsSingleSiteReplicatedMoment_eq_analytic`, `hasDerivAt_log_rsSingleSiteAnalyticMoment_zero`
  (`a.tex:718-720, 809-820`).
- `rsPotentialTilde`, `rsReplicatedLogIntegrand`, `exp_rsReplicatedLogIntegrand_nat_eq`,
  `hasDerivAt_rsReplicatedLogIntegrand_zero`, `tendsto_replicaTrick_rsReplicatedLogIntegrand`.
- `hasDerivAt_rsPotentialTilde_M`, `hasDerivAt_rsPotentialTilde_T_fixedDiff`,
  `hasDerivAt_rsPotentialTilde_diff_fixedT`, `rsPotentialTilde_stationary_iff`,
  `rsPotentialTilde_nishimori_reduction`, `rsPotentialTilde_nishimori_unitNoise`,
  `theorem1_freeEntropy_nishimori_saddle`, `intendedDomain_theorem1_witness`,
  `errata_appendixA_offDiagCrossTerm_counterexample`,
  `errata_theorem1_logSigmaSq_offset_counterexample` (`\label{extr}`, Thm. 1).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2306_15193
private abbrev gaussianStd (N : ℕ) : Measure (Fin N → ℂ) :=
  properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)
private abbrev singleSiteInner (N : ℕ) (MHat QHat THat : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) (z : Fin N → ℂ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, Real.exp (((MHatᵀ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) -
    2⁻¹ * ((QHatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j) -
    Real.sqrt 2 * ((CFC.sqrt THat *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) -
    2⁻¹ * ((THatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j))
private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P) ∧ Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rcases ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) with ⟨hsum, hint⟩
    have ha_int := hf a (Finset.mem_insert_self a s)
    exact ⟨by simp only [Finset.sum_insert ha]; rw [integral_add ha_int hint, hsum],
      by simpa only [Finset.sum_insert ha] using ha_int.fun_add hint⟩
private lemma integral_gaussianStd_neg {N : ℕ} (f : (Fin N → ℂ) → ℝ)
    (hf : AEStronglyMeasurable f (gaussianStd N)) :
    (∫ z, f z ∂(gaussianStd N)) = ∫ z, f ((-1 : ℂ) • z) ∂(gaussianStd N) := by
  have hrot := properComplexGaussianMeasure_centered_rotation (ι := Fin N) 1 (u := -1) (by norm_num)
  conv_lhs => dsimp only [gaussianStd]; rw [← hrot]
  exact integral_map (by fun_prop) (hrot.symm ▸ hf)
private lemma posSemidef_transpose {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (h : M.PosSemidef) :
    Mᵀ = M := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, h.isHermitian.eq]

/-- Exact integer-$n$ single-site replicated moment under the uniform one-hot prior. -/
def rsSingleSiteReplicatedMoment (N n : ℕ) (MHat QHat THat : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ((N : ℝ)⁻¹) ^ n * ∑ j : Fin n → Fin N,
    Real.exp ((∑ a : Fin n, ((MHatᵀ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N (j a))) -
      2⁻¹ * (∑ a : Fin n, ((QHatᵀ *ᵥ oneHotCodeword N (j a)) ⬝ᵥ oneHotCodeword N (j a))) +
      ∑ a : Fin n, ∑ b : Fin n,
        if a < b then oneHotCodeword N (j a) ⬝ᵥ (THat *ᵥ oneHotCodeword N (j b)) else 0)
/-- Definitional unfolding of `rsSingleSiteReplicatedMoment`. -/
theorem rsSingleSiteReplicatedMoment_def (N n : ℕ) (MHat QHat THat : Matrix (Fin N) (Fin N) ℝ) :
    rsSingleSiteReplicatedMoment N n MHat QHat THat =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ((N : ℝ)⁻¹) ^ n * ∑ j : Fin n → Fin N,
        Real.exp ((∑ a : Fin n, ((MHatᵀ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N (j a))) -
          2⁻¹ * (∑ a : Fin n, ((QHatᵀ *ᵥ oneHotCodeword N (j a)) ⬝ᵥ oneHotCodeword N (j a))) +
          ∑ a : Fin n, ∑ b : Fin n, if a < b then
            oneHotCodeword N (j a) ⬝ᵥ (THat *ᵥ oneHotCodeword N (j b)) else 0) := by rfl
/-- Real-$n$ Hubbard–Stratonovich Gaussian analytic continuation of the single-site moment. -/
def rsSingleSiteAnalyticMoment (N : ℕ) (MHat QHat THat : Matrix (Fin N) (Fin N) ℝ) (n : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z : Fin N → ℂ, ((N : ℝ)⁻¹ * ∑ j : Fin N,
    Real.exp (((MHatᵀ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) -
      2⁻¹ * ((QHatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j) -
      Real.sqrt 2 * ((CFC.sqrt THat *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) -
      2⁻¹ * ((THatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j))) ^ n
    ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))
/-- Definitional unfolding of `rsSingleSiteAnalyticMoment`. -/
theorem rsSingleSiteAnalyticMoment_def (N : ℕ) (MHat QHat THat : Matrix (Fin N) (Fin N) ℝ)
    (n : ℝ) : rsSingleSiteAnalyticMoment N MHat QHat THat n =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z : Fin N → ℂ, ((N : ℝ)⁻¹ * ∑ j : Fin N,
        Real.exp (((MHatᵀ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) -
          2⁻¹ * ((QHatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j) -
          Real.sqrt 2 * ((CFC.sqrt THat *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) -
          2⁻¹ * ((THatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j))) ^ n
        ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by rfl
@[simp] theorem rsSingleSiteAnalyticMoment_zero {N : ℕ} (hN : 0 < N)
    (MHat QHat THat : Matrix (Fin N) (Fin N) ℝ) :
    rsSingleSiteAnalyticMoment N MHat QHat THat 0 = 1 := by
  rw [rsSingleSiteAnalyticMoment_def]; simp [Nat.cast_ne_zero.mpr hN.ne']
private lemma integrable_exp_const_add_re_dot {N : ℕ} (c : ℝ) (u : Fin N → ℝ) :
    Integrable (fun z : Fin N → ℂ ↦ Real.exp (c + u ⬝ᵥ (Complex.re ∘ z))) (gaussianStd N) := by
  have hmem : (1 : ℝ) ∈ integrableExpSet (fun z ↦ (star (fun k : Fin N ↦ (u k : ℂ)) ⬝ᵥ z).re)
      (gaussianStd N) := by
    rw [integrableExpSet_re_dotProduct_properComplexGaussianMeasure]; exact Set.mem_univ 1
  refine ((integrable_of_mem_integrableExpSet hmem).const_mul (Real.exp c)).congr
    (ae_of_all _ fun z ↦ ?_); dsimp only; rw [← Real.exp_add]; congr 1
  simp only [one_mul, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Complex.re_sum, Complex.re_ofReal_mul, Function.comp_apply]

/-- Discrete single-site moment equals its real-$n$ continuation for
$\hat{\mathbf{T}} \succeq 0$. -/
theorem rsSingleSiteReplicatedMoment_eq_analytic (N n : ℕ)
    (MHat QHat THat : Matrix (Fin N) (Fin N) ℝ) (hTHat : THat.PosSemidef) :
    rsSingleSiteReplicatedMoment N n MHat QHat THat =
      rsSingleSiteAnalyticMoment N MHat QHat THat n := by
  rw [rsSingleSiteReplicatedMoment_def, rsSingleSiteAnalyticMoment_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; have hTHat_symm := posSemidef_transpose hTHat
  have hsqrt_symm := posSemidef_transpose (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg THat))
  have hcont : Continuous (fun z ↦ (singleSiteInner N MHat QHat THat i z) ^ (n : ℝ)) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl <| ne_of_gt <|
      mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Fin.pos i)))
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)
  change ((N : ℝ)⁻¹) ^ n * _ =
    ∫ z : Fin N → ℂ, (singleSiteInner N MHat QHat THat i z) ^ (n : ℝ) ∂(gaussianStd N)
  rw [integral_gaussianStd_neg _ hcont.aestronglyMeasurable]
  let c₀ : (Fin n → Fin N) → ℝ := fun j ↦
    (∑ a, ((MHatᵀ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N (j a))) -
      2⁻¹ * (∑ a, ((QHatᵀ *ᵥ oneHotCodeword N (j a)) ⬝ᵥ oneHotCodeword N (j a)))
  let cT : (Fin n → Fin N) → ℝ := fun j ↦
    2⁻¹ * (∑ a, oneHotCodeword N (j a) ⬝ᵥ (THat *ᵥ oneHotCodeword N (j a)))
  have hexpand : ∀ z : Fin N → ℂ, (singleSiteInner N MHat QHat THat i ((-1 : ℂ) • z)) ^ (n : ℝ) =
      ((N : ℝ)⁻¹) ^ n * ∑ j : Fin n → Fin N, Real.exp (c₀ j) * Real.exp ((∑ a : Fin n,
        Real.sqrt 2 * ((CFC.sqrt THat *ᵥ oneHotCodeword N (j a)) ⬝ᵥ (Complex.re ∘ z))) - cT j) := by
    intro z; simp only [singleSiteInner, Real.rpow_natCast, mul_pow]; congr 1
    rw [Fintype.sum_pow]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.exp_sum, ← Real.exp_add]; congr 1
    have hre : Complex.re ∘ ((-1 : ℂ) • z) = -(Complex.re ∘ z) := by ext k; simp
    have hs1 : ∀ a, (CFC.sqrt THat *ᵥ (Complex.re ∘ ((-1 : ℂ) • z))) ⬝ᵥ oneHotCodeword N (j a) =
        -((CFC.sqrt THat *ᵥ oneHotCodeword N (j a)) ⬝ᵥ (Complex.re ∘ z)) := fun a ↦ by
      rw [hre, Matrix.mulVec_neg, neg_dotProduct, ← Matrix.vecMul_transpose, hsqrt_symm,
        ← Matrix.dotProduct_mulVec, dotProduct_comm]
    have hs2 : ∀ a, (THatᵀ *ᵥ oneHotCodeword N (j a)) ⬝ᵥ oneHotCodeword N (j a) =
        oneHotCodeword N (j a) ⬝ᵥ (THat *ᵥ oneHotCodeword N (j a)) := fun a ↦ by
      rw [hTHat_symm, dotProduct_comm]
    simp_rw [hs1, hs2, mul_neg, sub_neg_eq_add, sub_eq_add_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum]; simp only [c₀, cT]; ring
  simp_rw [hexpand]; rw [integral_const_mul]; congr 1
  rw [(integral_sum_finset (gaussianStd N) Finset.univ _ fun j _ ↦
    (integrable_exp_const_add_re_dot (c₀ j - cT j)
      (Real.sqrt 2 • ∑ a, CFC.sqrt THat *ᵥ oneHotCodeword N (j a))).congr (ae_of_all _ fun z ↦ by
        dsimp only; rw [← Real.exp_add]; congr 1
        simp only [smul_dotProduct, sum_dotProduct, smul_eq_mul, Finset.mul_sum]; ring)).1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← hubbardStratonovich_properComplexGaussian THat hTHat
    (fun a ↦ oneHotCodeword N (j a)), ← Real.exp_add]

/-- Exact $n \to 0$ derivative of $\log \mathrm{rsSingleSiteAnalyticMoment}$ for $N > 0$. -/
theorem hasDerivAt_log_rsSingleSiteAnalyticMoment_zero {N : ℕ} (hN : 0 < N)
    (MHat QHat THat : Matrix (Fin N) (Fin N) ℝ) :
    HasDerivAt (fun n : ℝ ↦ Real.log (rsSingleSiteAnalyticMoment N MHat QHat THat n))
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z : Fin N → ℂ, Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
        Real.exp (((MHatᵀ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) -
          2⁻¹ * ((QHatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j) -
          Real.sqrt 2 * ((CFC.sqrt THat *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) -
          2⁻¹ * ((THatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j)))
        ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))) 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm : ∀ i : Fin N,
      HasDerivAt (fun n : ℝ ↦ ∫ z, (singleSiteInner N MHat QHat THat i z) ^ n ∂(gaussianStd N))
        (∫ z, Real.log (singleSiteInner N MHat QHat THat i z) ∂(gaussianStd N)) 0 := fun i ↦ by
    let α_t : Fin N → ℝ := fun j ↦ ((MHatᵀ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) -
      2⁻¹ * ((QHatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j) -
      2⁻¹ * ((THatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j)
    let C₀ : ℝ := ∑ j, |α_t j|; let S : ℝ := ∑ j, ∑ k, |CFC.sqrt THat j k|
    let C₁ : ℝ := Real.sqrt 2 * S; let g := singleSiteInner N MHat QHat THat i
    have hg_pos : ∀ z, 0 < g z := fun _ ↦ mul_pos (inv_pos.mpr hN_pos)
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
    have hg_cont : Continuous g := by fun_prop
    let signExp (s : Fin N → Bool) (z : Fin N → ℂ) : ℝ :=
      Real.exp (∑ k, (if s k then 2 * C₁ else -(2 * C₁)) * (z k).re)
    let bound (z : Fin N → ℂ) : ℝ := Real.exp (2 * C₀) * ∑ s : Fin N → Bool, signExp s z
    have hbound_int : Integrable bound (gaussianStd N) :=
      (integral_sum_finset (gaussianStd N) Finset.univ signExp fun s _ ↦ by
        simpa [signExp, dotProduct] using integrable_exp_const_add_re_dot 0
          (fun k ↦ if s k then 2 * C₁ else -(2 * C₁))).2.const_mul (Real.exp (2 * C₀))
    have hS_le (j k : Fin N) : |CFC.sqrt THat j k| ≤ S :=
      (Finset.single_le_sum (f := fun k' ↦ |CFC.sqrt THat j k'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ k)).trans (Finset.single_le_sum
          (f := fun j' ↦ ∑ k', |CFC.sqrt THat j' k'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
    have h_bound : ∀ᵐ z ∂(gaussianStd N), ∀ n ∈ Set.Ioo (-1 : ℝ) 1,
        ‖g z ^ n * Real.log (g z)‖ ≤ bound z := ae_of_all _ fun z n hn ↦ by
      let Mz : ℝ := C₀ + C₁ * ∑ k, |(z k).re|
      let u (j : Fin N) : ℝ :=
        α_t j - Real.sqrt 2 * ((CFC.sqrt THat *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j)
      have hexp_abs (j : Fin N) : |u j| ≤ Mz := by
        have hdot : (CFC.sqrt THat *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j =
            ∑ k, CFC.sqrt THat j k * (z k).re := by simp [dotProduct, oneHotCodeword_apply, mulVec]
        refine (abs_sub _ _).trans (add_le_add (Finset.single_le_sum (f := fun m ↦ |α_t m|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) ?_)
        dsimp only [C₁]; rw [hdot, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), mul_assoc]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          (Real.sqrt_nonneg 2)
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hS_le j k) (abs_nonneg _)
      have hu_eq : g z = (N : ℝ)⁻¹ * ∑ j, Real.exp (u j) :=
        congrArg ((N : ℝ)⁻¹ * ·)
          (Finset.sum_congr rfl fun j _ ↦ congrArg Real.exp (by simp [u, α_t]; ring))
      have havg (c : ℝ) : (N : ℝ)⁻¹ * ∑ _ : Fin N, c = c := by
        simp [inv_mul_cancel_left₀ hN_pos.ne']
      have hg_lo : Real.exp (-Mz) ≤ g z := by
        rw [hu_eq, ← havg (Real.exp (-Mz))]; exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr (abs_le.mp (hexp_abs j)).1)
          (inv_nonneg.mpr hN_pos.le)
      have hg_hi : g z ≤ Real.exp Mz := by
        rw [hu_eq, ← havg (Real.exp Mz)]; exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr (abs_le.mp (hexp_abs j)).2)
          (inv_nonneg.mpr hN_pos.le)
      have hlog_abs : |Real.log (g z)| ≤ Mz := abs_le.mpr
        ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hg_lo,
          by simpa only [Real.log_exp] using Real.log_le_log (hg_pos z) hg_hi⟩
      have hrpow_le : g z ^ n ≤ Real.exp Mz := by
        rw [Real.rpow_def_of_pos (hg_pos z), Real.exp_le_exp]
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul hlog_abs
          (abs_le.mpr ⟨hn.1.le, hn.2.le⟩) (abs_nonneg n) ((abs_nonneg _).trans hlog_abs)).trans_eq
          (mul_one Mz)))
      have hprod_le : ‖g z ^ n * Real.log (g z)‖ ≤ Real.exp (2 * Mz) := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hg_pos z) n), two_mul,
          Real.exp_add]
        exact mul_le_mul hrpow_le ((hlog_abs.trans (le_add_of_nonneg_right zero_le_one)).trans
          (Real.add_one_le_exp Mz)) (abs_nonneg _) (Real.exp_pos Mz).le
      let s₀ (k : Fin N) : Bool := decide (0 ≤ (z k).re)
      have hs : (2 * C₁) * ∑ k, |(z k).re| =
          ∑ k, (if s₀ k then 2 * C₁ else -(2 * C₁)) * (z k).re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : 0 ≤ (z k).re
        · simp [s₀, hk, abs_of_nonneg hk]
        · simp [s₀, hk, abs_of_neg (not_le.mp hk)]
      have hsplit_M : Real.exp (2 * Mz) = Real.exp (2 * C₀) * signExp s₀ z := by
        dsimp only [signExp]
        rw [show 2 * Mz = 2 * C₀ + (2 * C₁) * ∑ k, |(z k).re| by simp only [Mz]; ring,
          Real.exp_add, hs]
      exact hprod_le.trans (hsplit_M.trans_le (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun s ↦ signExp s z) (fun _ _ ↦ (Real.exp_pos _).le)
          (Finset.mem_univ s₀)) (Real.exp_pos _).le))
    simpa [g] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      (Filter.Eventually.of_forall fun n ↦
        (hg_cont.rpow_const fun z ↦ Or.inl (hg_pos z).ne').aestronglyMeasurable) (by simp)
      (((hg_cont.rpow_const fun z ↦ Or.inl (hg_pos z).ne').mul
        (hg_cont.log fun z ↦ (hg_pos z).ne')).aestronglyMeasurable) h_bound hbound_int
      (ae_of_all _ fun z n _ ↦ (Real.hasStrictDerivAt_const_rpow (hg_pos z) n).hasDerivAt)).2
  have hmom : HasDerivAt (rsSingleSiteAnalyticMoment N MHat QHat THat)
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z, Real.log (singleSiteInner N MHat QHat THat i z)
        ∂(gaussianStd N)) 0 := by
    rw [show rsSingleSiteAnalyticMoment N MHat QHat THat = _ from
      funext (rsSingleSiteAnalyticMoment_def N MHat QHat THat)]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul (N : ℝ)⁻¹
  simpa only [rsSingleSiteAnalyticMoment_zero hN, div_one] using
    hmom.log (by rw [rsSingleSiteAnalyticMoment_zero hN]; exact one_ne_zero)

/-- Replica-symmetric potential $\tilde{\Phi}$. -/
def rsPotentialTilde (N : ℕ) (α σSq : ℝ)
    (C M_ov Q T MHat QHat THat : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * Q) + (2⁻¹ : ℝ) • (THatᵀ * T)).trace -
    α * ((σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (Q - T))⁻¹ *
      (α⁻¹ • (C + T - M_ov - M_ovᵀ) + σSq • 1)).trace -
    α * Real.log (1 + (α * σSq)⁻¹ • (Q - T)).det +
    (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z : Fin N → ℂ, Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
      Real.exp (((MHatᵀ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) -
        2⁻¹ * ((QHatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j) -
        Real.sqrt 2 * ((CFC.sqrt THat *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) -
        2⁻¹ * ((THatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j)))
      ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))
/-- Definitional unfolding of `rsPotentialTilde`. -/
theorem rsPotentialTilde_def (N : ℕ) (α σSq : ℝ)
    (C M_ov Q T MHat QHat THat : Matrix (Fin N) (Fin N) ℝ) :
    rsPotentialTilde N α σSq C M_ov Q T MHat QHat THat =
      (-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * Q) + (2⁻¹ : ℝ) • (THatᵀ * T)).trace -
        α * ((σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (Q - T))⁻¹ *
          (α⁻¹ • (C + T - M_ov - M_ovᵀ) + σSq • 1)).trace -
        α * Real.log (1 + (α * σSq)⁻¹ • (Q - T)).det +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z : Fin N → ℂ, Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
          Real.exp (((MHatᵀ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) -
            2⁻¹ * ((QHatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j) -
            Real.sqrt 2 * ((CFC.sqrt THat *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) -
            2⁻¹ * ((THatᵀ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j)))
          ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by rfl

/-- Real-$n$ per-user replica-symmetric log-integrand. -/
def rsReplicatedLogIntegrand (N : ℕ) (α σSq : ℝ)
    (C M_ov Q T MHat QHat THat : Matrix (Fin N) (Fin N) ℝ) (n : ℝ) : ℝ :=
  n * (-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * Q)).trace - (n * (n - 1) / 2) * (THatᵀ * T).trace -
    α * rsBlockLogDet (1 + (α * σSq)⁻¹ • (Q - T))
      (σSq⁻¹ • (α⁻¹ • (C + T - M_ov - M_ovᵀ) + σSq • 1)) n +
    Real.log (rsSingleSiteAnalyticMoment N MHat QHat THat n)
/-- Definitional unfolding of `rsReplicatedLogIntegrand`. -/
theorem rsReplicatedLogIntegrand_def (N : ℕ) (α σSq : ℝ)
    (C M_ov Q T MHat QHat THat : Matrix (Fin N) (Fin N) ℝ) (n : ℝ) :
    rsReplicatedLogIntegrand N α σSq C M_ov Q T MHat QHat THat n =
      n * (-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * Q)).trace -
        (n * (n - 1) / 2) * (THatᵀ * T).trace -
        α * rsBlockLogDet (1 + (α * σSq)⁻¹ • (Q - T))
          (σSq⁻¹ • (α⁻¹ • (C + T - M_ov - M_ovᵀ) + σSq • 1)) n +
        Real.log (rsSingleSiteAnalyticMoment N MHat QHat THat n) := by rfl
@[simp] theorem rsReplicatedLogIntegrand_zero {N : ℕ} (hN : 0 < N) (α σSq : ℝ)
    (C M_ov Q T MHat QHat THat : Matrix (Fin N) (Fin N) ℝ) :
    rsReplicatedLogIntegrand N α σSq C M_ov Q T MHat QHat THat 0 = 0 := by
  rw [rsReplicatedLogIntegrand_def, rsBlockLogDet_def, rsSingleSiteAnalyticMoment_zero hN]; simp

/-- At positive integer $n > 0$ with $\alpha = M / K$, $\hat{\mathbf{T}} \succeq 0$,
and positive block determinants, $\exp(K \cdot \mathrm{rsReplicatedLogIntegrand})$ recovers the
integer-$n$ RS integrand. -/
theorem exp_rsReplicatedLogIntegrand_nat_eq {M K N n : ℕ} (hM : 0 < M) (hK : 0 < K) (hN : 0 < N)
    (hn : 0 < n) {α σSq : ℝ} (hα : α = (M : ℝ) / K)
    (C M_ov Q T MHat QHat THat : Matrix (Fin N) (Fin N) ℝ) (hTHat : THat.PosSemidef)
    (hD : 0 < (1 + (α * σSq)⁻¹ • (Q - T)).det) (hDB : 0 < ((1 + (α * σSq)⁻¹ • (Q - T)) +
      (n : ℝ) • (σSq⁻¹ • (α⁻¹ • (C + T - M_ov - M_ovᵀ) + σSq • 1))).det) :
    let G_RS : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ :=
      (allOnesMatrix n ℝ ⊗ₖ (α⁻¹ • (C + T - M_ov - M_ovᵀ) + σSq • 1)) +
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (α⁻¹ • (Q - T)))
    0 < α ∧
      Real.exp ((K : ℝ) * rsReplicatedLogIntegrand N α σSq C M_ov Q T MHat QHat THat n) =
        (((1 + σSq⁻¹ • G_RS).det)⁻¹) ^ M *
          Real.exp ((K : ℝ) * ((n : ℝ) * (-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * Q)).trace -
            ((n : ℝ) * ((n : ℝ) - 1) / 2) * (THatᵀ * T).trace)) *
          (rsSingleSiteReplicatedMoment N n MHat QHat THat) ^ K := by
  intro G_RS
  have hα_pos : 0 < α := by
    rw [hα]
    exact div_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hK)
  refine ⟨hα_pos, ?_⟩
  let D : Matrix (Fin N) (Fin N) ℝ := 1 + (α * σSq)⁻¹ • (Q - T)
  let B : Matrix (Fin N) (Fin N) ℝ := σSq⁻¹ • (α⁻¹ • (C + T - M_ov - M_ovᵀ) + σSq • 1)
  have hkr : 1 + σSq⁻¹ • G_RS =
      (allOnesMatrix n ℝ ⊗ₖ B) + ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D) := by
    ext ⟨a, i⟩ ⟨b, j⟩; by_cases hab : a = b <;> by_cases hij : i = j <;>
      simp only [G_RS, B, D, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        allOnesMatrix_apply, Matrix.one_apply, Prod.mk.injEq, hab, hij, and_self, and_false,
        false_and, ↓reduceIte, smul_eq_mul, mul_inv] <;> ring
  have hmom_pos : 0 < rsSingleSiteReplicatedMoment N n MHat QHat THat := by
    rw [rsSingleSiteReplicatedMoment_def]; exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN))
      (Finset.sum_pos (fun _ _ ↦ mul_pos (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) n)
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨fun _ ↦ ⟨0, hN⟩, Finset.mem_univ _⟩))
        ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  rw [rsReplicatedLogIntegrand_def, ← rsSingleSiteReplicatedMoment_eq_analytic N n MHat QHat THat
    hTHat]; have hKα : (K : ℝ) * α = (M : ℝ) := by rw [hα]; field_simp [Nat.cast_ne_zero.mpr hK.ne']
  change Real.exp ((K : ℝ) * (_ - _ - α * rsBlockLogDet D B n + _)) = _
  rw [show (K : ℝ) * ((n : ℝ) * (-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * Q)).trace -
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * (THatᵀ * T).trace - α * rsBlockLogDet D B n +
      Real.log (rsSingleSiteReplicatedMoment N n MHat QHat THat)) =
      (-(rsBlockLogDet D B n * (M : ℝ))) + ((K : ℝ) * ((n : ℝ) *
        (-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * Q)).trace -
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * (THatᵀ * T).trace)) +
        ((K : ℝ) * Real.log (rsSingleSiteReplicatedMoment N n MHat QHat THat)) by
    linear_combination -rsBlockLogDet D B n * hKα, Real.exp_add, Real.exp_add]; congr 2
  · rw [Real.exp_neg, Real.exp_mul, exp_rsBlockLogDet_eq_det hn D B hD hDB, ← hkr,
      Real.rpow_natCast, inv_pow]
  · rw [mul_comm (K : ℝ), Real.exp_mul, Real.exp_log hmom_pos, Real.rpow_natCast]

private lemma hasDerivAt_affine (c₀ c₁ : ℝ) : HasDerivAt (fun t : ℝ ↦ c₀ + t * c₁) c₁ 0 := by
  simpa using HasDerivAt.const_add c₀ ((hasDerivAt_id (0 : ℝ)).mul_const c₁)

/-- Exact $n = 0$ derivative of `rsReplicatedLogIntegrand`, yielding `rsPotentialTilde`. -/
theorem hasDerivAt_rsReplicatedLogIntegrand_zero {N : ℕ} (hN : 0 < N) {α σSq : ℝ}
    (hσ : σSq ≠ 0) (C M_ov Q T MHat QHat THat : Matrix (Fin N) (Fin N) ℝ)
    (hA : (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (Q - T)).det ≠ 0) :
    HasDerivAt (rsReplicatedLogIntegrand N α σSq C M_ov Q T MHat QHat THat)
      (rsPotentialTilde N α σSq C M_ov Q T MHat QHat THat) 0 := by
  have hd1 : HasDerivAt (fun n : ℝ ↦ n * (-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * Q)).trace)
      ((-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * Q)).trace) 0 := by
    simpa only [zero_add] using
      hasDerivAt_affine 0 ((-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * Q)).trace)
  have hq : HasDerivAt (fun n : ℝ ↦ n * (n - 1)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_mul ((hasDerivAt_id (0 : ℝ)).sub_const 1)
  rw [show rsReplicatedLogIntegrand N α σSq C M_ov Q T MHat QHat THat = _ from
    funext (rsReplicatedLogIntegrand_def N α σSq C M_ov Q T MHat QHat THat)]
  refine (((hd1.fun_sub ((hq.div_const 2).mul_const (THatᵀ * T).trace)).fun_sub
    ((hasDerivAt_rsBlockLogDet_zero hσ C M_ov Q T hA).const_mul α)).fun_add
    (hasDerivAt_log_rsSingleSiteAnalyticMoment_zero hN MHat QHat THat)).congr_deriv ?_
  rw [rsPotentialTilde_def]; simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring

/-- Replica-trick difference-quotient limit as $n \to 0$ ($n \neq 0$) for any $K > 0$. -/
theorem tendsto_replicaTrick_rsReplicatedLogIntegrand {K N : ℕ} (hK : 0 < K) (hN : 0 < N)
    {α σSq : ℝ} (hσ : σSq ≠ 0)
    (C M_ov Q T MHat QHat THat : Matrix (Fin N) (Fin N) ℝ)
    (hA : (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (Q - T)).det ≠ 0) :
    Filter.Tendsto (fun n : ℝ ↦
      (Real.exp ((K : ℝ) * rsReplicatedLogIntegrand N α σSq C M_ov Q T MHat QHat THat n) - 1) /
        ((K : ℝ) * n))
      (nhdsWithin 0 {0}ᶜ) (nhds (rsPotentialTilde N α σSq C M_ov Q T MHat QHat THat)) := by
  let f := rsReplicatedLogIntegrand N α σSq C M_ov Q T MHat QHat THat
  have hf0 : f 0 = 0 := rsReplicatedLogIntegrand_zero hN α σSq C M_ov Q T MHat QHat THat
  have hexp : HasDerivAt (fun n : ℝ ↦ Real.exp ((K : ℝ) * f n))
      ((K : ℝ) * rsPotentialTilde N α σSq C M_ov Q T MHat QHat THat) 0 := by
    simpa only [f, hf0, mul_zero, Real.exp_zero, one_mul] using
      ((hasDerivAt_rsReplicatedLogIntegrand_zero hN hσ C M_ov Q T MHat QHat THat hA).const_mul
        (K : ℝ)).exp
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hexp).const_mul (K : ℝ)⁻¹
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hK.ne')] at hslope; exact hslope.congr fun n ↦ by
    simp only [f, zero_add, hf0, mul_zero, Real.exp_zero, smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring

/-- Directional derivative of $\tilde{\Phi}$ along $\mathbf{M} + t\mathbf{H}$ at $t = 0$. -/
theorem hasDerivAt_rsPotentialTilde_M {N : ℕ} {α : ℝ} (hα : α ≠ 0) (σSq : ℝ)
    (C M_ov Q T MHat QHat THat H : Matrix (Fin N) (Fin N) ℝ) :
    let A : Matrix (Fin N) (Fin N) ℝ := σSq • 1 + α⁻¹ • (Q - T)
    HasDerivAt (fun t : ℝ ↦ rsPotentialTilde N α σSq C (M_ov + t • H) Q T MHat QHat THat)
      (((-MHatᵀ + A⁻¹ + (A⁻¹)ᵀ) * H).trace) 0 := by
  intro A; have htrH : (A⁻¹ * Hᵀ).trace = ((A⁻¹)ᵀ * H).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  simp_rw [show ∀ t : ℝ, rsPotentialTilde N α σSq C (M_ov + t • H) Q T MHat QHat THat =
      rsPotentialTilde N α σSq C M_ov Q T MHat QHat THat +
        t * (((-MHatᵀ + A⁻¹ + (A⁻¹)ᵀ) * H).trace) from fun t ↦ by
    rw [rsPotentialTilde_def, rsPotentialTilde_def]
    change _ - α * (A⁻¹ * _).trace - _ + _ = (_ - α * (A⁻¹ * _).trace - _ + _) + _
    simp only [Matrix.transpose_add, Matrix.transpose_smul, sub_add_eq_sub_sub, smul_add,
      smul_sub, smul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.neg_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul,
      smul_eq_mul, htrH]
    linear_combination t * ((A⁻¹ * H).trace + ((A⁻¹)ᵀ * H).trace) * mul_inv_cancel₀ hα]
  exact hasDerivAt_affine _ _

/-- Directional derivative of $\tilde{\Phi}$ along $(\mathbf{Q} + t\mathbf{H},
\mathbf{T} + t\mathbf{H})$ at fixed difference $\mathbf{Q} - \mathbf{T}$. -/
theorem hasDerivAt_rsPotentialTilde_T_fixedDiff {N : ℕ} {α : ℝ} (hα : α ≠ 0) (σSq : ℝ)
    (C M_ov Q T MHat QHat THat H : Matrix (Fin N) (Fin N) ℝ) :
    let A : Matrix (Fin N) (Fin N) ℝ := σSq • 1 + α⁻¹ • (Q - T)
    HasDerivAt (fun t : ℝ ↦ rsPotentialTilde N α σSq C M_ov (Q + t • H) (T + t • H) MHat QHat THat)
      ((((2⁻¹ : ℝ) • (QHatᵀ + THatᵀ) - A⁻¹) * H).trace) 0 := by
  intro A; simp_rw [show ∀ t : ℝ, rsPotentialTilde N α σSq C M_ov (Q + t • H) (T + t • H) MHat
      QHat THat = rsPotentialTilde N α σSq C M_ov Q T MHat QHat THat +
        t * ((((2⁻¹ : ℝ) • (QHatᵀ + THatᵀ) - A⁻¹) * H).trace) from fun t ↦ by
    rw [rsPotentialTilde_def, rsPotentialTilde_def]; simp only [add_sub_add_right_eq_sub]
    change _ - α * (A⁻¹ * _).trace - _ + _ = (_ - α * (A⁻¹ * _).trace - _ + _) + _
    simp only [sub_eq_add_neg, smul_add, smul_neg, smul_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    linear_combination -t * (A⁻¹ * H).trace * mul_inv_cancel₀ hα]
  exact hasDerivAt_affine _ _

private lemma hasDerivAt_trace_add_smul_inv_mul {N : ℕ}
    (A K B₀ : Matrix (Fin N) (Fin N) ℝ) (hA : A.det ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ((A + t • K)⁻¹ * B₀).trace) (-((A⁻¹ * K * A⁻¹ * B₀).trace)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : Continuous (fun t : ℝ ↦ A + t • K) := by fun_prop
  have hdet0 : (A + (0 : ℝ) • K).det ≠ 0 := by simpa using hA
  have htr : ContinuousAt (fun t : ℝ ↦ ((A + t • K)⁻¹ * (K * A⁻¹ * B₀)).trace) 0 :=
    (continuous_id.matrix_trace.continuousAt).comp
      ((hcont.continuousAt.matrix_inv hdet0).mul continuousAt_const)
  have htend : Filter.Tendsto (fun t : ℝ ↦ -(((A + t • K)⁻¹ * K * A⁻¹ * B₀).trace))
      (nhdsWithin 0 {0}ᶜ) (nhds (-((A⁻¹ * K * A⁻¹ * B₀).trace))) := by
    simpa only [Matrix.mul_assoc, zero_smul, add_zero] using
      htr.tendsto.neg.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hcont.matrix_det.continuousAt.eventually_ne hdet0),
    self_mem_nhdsWithin] with t ht_det ht_ne
  have ht0 : t ≠ 0 := ht_ne; simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  have hdiff : (A + t • K)⁻¹ - A⁻¹ = -(t • ((A + t • K)⁻¹ * K * A⁻¹)) := by
    calc (A + t • K)⁻¹ - A⁻¹ = (A + t • K)⁻¹ * (A - (A + t • K)) * A⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht_det), Matrix.one_mul]
      _ = _ := by
          rw [sub_add_cancel_left, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Matrix.trace_sub, ← Matrix.sub_mul, hdiff, Matrix.neg_mul, Matrix.smul_mul,
    Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]; field_simp [ht0]

/-- Directional derivative of $\tilde{\Phi}$ along $(\mathbf{Q} + t\mathbf{H}, \mathbf{T})$
(perturbing $\mathbf{Q} - \mathbf{T}$ at fixed $\mathbf{T}$). -/
theorem hasDerivAt_rsPotentialTilde_diff_fixedT {N : ℕ} {α σSq : ℝ} (hα : α ≠ 0) (hσ : σSq ≠ 0)
    (C M_ov Q T MHat QHat THat H : Matrix (Fin N) (Fin N) ℝ)
    (hA : (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (Q - T)).det ≠ 0) :
    let A : Matrix (Fin N) (Fin N) ℝ := σSq • 1 + α⁻¹ • (Q - T)
    let B₀ : Matrix (Fin N) (Fin N) ℝ := α⁻¹ • (C + T - M_ov - M_ovᵀ) + σSq • 1
    HasDerivAt (fun t : ℝ ↦ rsPotentialTilde N α σSq C M_ov (Q + t • H) T MHat QHat THat)
      ((((2⁻¹ : ℝ) • QHatᵀ + A⁻¹ * B₀ * A⁻¹ - A⁻¹) * H).trace) 0 := by
  intro A B₀
  have hd1 : HasDerivAt (fun t : ℝ ↦ (-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * (Q + t • H)) +
      (2⁻¹ : ℝ) • (THatᵀ * T)).trace) (((2⁻¹ : ℝ) • QHatᵀ * H).trace) 0 := by
    simp_rw [show ∀ t : ℝ, (-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * (Q + t • H)) +
        (2⁻¹ : ℝ) • (THatᵀ * T)).trace = (-MHatᵀ * M_ov + (2⁻¹ : ℝ) • (QHatᵀ * Q) +
          (2⁻¹ : ℝ) • (THatᵀ * T)).trace + t * (((2⁻¹ : ℝ) • QHatᵀ * H).trace) from fun t ↦ by
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring]; exact hasDerivAt_affine _ _
  have hd2 : HasDerivAt (fun t : ℝ ↦
      α * ((σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (Q + t • H - T))⁻¹ * B₀).trace)
      (-((A⁻¹ * B₀ * A⁻¹ * H).trace)) 0 := by
    simp_rw [show ∀ t : ℝ, σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (Q + t • H - T) =
      A + t • (α⁻¹ • H) from fun t ↦ by
        rw [add_sub_right_comm, smul_add, smul_comm α⁻¹ t, add_assoc]]
    refine ((hasDerivAt_trace_add_smul_inv_mul A (α⁻¹ • H) B₀ hA).const_mul α).congr_deriv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_neg,
      (by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (A⁻¹ * H) (A⁻¹ * B₀) :
        (A⁻¹ * H * A⁻¹ * B₀).trace = (A⁻¹ * B₀ * A⁻¹ * H).trace)]; field_simp [hα]
  let D : Matrix (Fin N) (Fin N) ℝ := 1 + (α * σSq)⁻¹ • (Q - T)
  have hD_eq : D = σSq⁻¹ • A := by
    simp only [D, A, smul_add, smul_smul, inv_mul_cancel₀ hσ, one_smul]; congr 2; ring
  have hD_det : D.det ≠ 0 := by
    rw [hD_eq, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero N (inv_ne_zero hσ)) hA
  have hD_inv : D⁻¹ = σSq • A⁻¹ := Matrix.inv_eq_left_inv (by
    rw [hD_eq, smul_mul_smul_comm, mul_inv_cancel₀ hσ, one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)])
  have hd3 : HasDerivAt (fun t : ℝ ↦ α * Real.log (1 + (α * σSq)⁻¹ • (Q + t • H - T)).det)
      ((A⁻¹ * H).trace) 0 := by
    simp_rw [show ∀ t : ℝ, Real.log ((1 : Matrix (Fin N) (Fin N) ℝ) +
        (α * σSq)⁻¹ • (Q + t • H - T)).det = rsBlockLogDet D ((α * σSq)⁻¹ • H) t -
        (-Real.log D.det + t * Real.log D.det) from fun t ↦ by
      rw [rsBlockLogDet_def, add_sub_right_comm, smul_add, smul_comm (α * σSq)⁻¹ t, add_assoc]
      ring]
    refine (((hasDerivAt_rsBlockLogDet_zero_general D ((α * σSq)⁻¹ • H) hD_det).fun_sub
      (hasDerivAt_affine (-Real.log D.det) (Real.log D.det))).const_mul α).congr_deriv ?_
    rw [add_sub_cancel_left, hD_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; field_simp [hα, hσ]
  rw [show (fun t : ℝ ↦ rsPotentialTilde N α σSq C M_ov (Q + t • H) T MHat QHat THat) = _ from
    funext fun t ↦ rsPotentialTilde_def N α σSq C M_ov (Q + t • H) T MHat QHat THat]
  refine (((hd1.fun_sub hd2).fun_sub hd3).add_const _).congr_deriv ?_
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add]; ring

private lemma stationary_trace_iff {N : ℕ} (f : Matrix (Fin N) (Fin N) ℝ → ℝ → ℝ)
    (X : Matrix (Fin N) (Fin N) ℝ) (hf : ∀ H, HasDerivAt (f H) ((X * H).trace) 0) :
    (∀ H, HasDerivAt (f H) 0 0) ↔ X = 0 := by
  have htr : (∀ H : Matrix (Fin N) (Fin N) ℝ, (X * H).trace = 0) ↔ X = 0 := by
    refine ⟨fun h ↦ ?_, fun h H ↦ by rw [h]; simp⟩; have h0 := h Xᵀ
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      at h0; ext i j; exact sq_eq_zero_iff.mp (le_antisymm (h0 ▸
      (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (X i j')) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))) (sq_nonneg _))
  rw [← htr]; exact forall_congr' fun H ↦ ⟨(hf H).unique, fun h ↦ h ▸ hf H⟩
private lemma transpose_inv_of_symm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_symm : Aᵀ = A) (hA_det : A.det ≠ 0) : (A⁻¹)ᵀ = A⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  calc (A⁻¹)ᵀ * A = (A⁻¹)ᵀ * Aᵀ := by rw [hA_symm]
    _ = (A * A⁻¹)ᵀ := (Matrix.transpose_mul A A⁻¹).symm
    _ = 1 := by rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_det), Matrix.transpose_one]

/-- Primal stationarity characterization of $\tilde{\Phi}$ for symmetric invertible $\mathbf{A}$. -/
theorem rsPotentialTilde_stationary_iff {N : ℕ} {α σSq : ℝ} (hα : α ≠ 0) (hσ : 0 < σSq)
    (C M_ov Q T MHat QHat THat : Matrix (Fin N) (Fin N) ℝ)
    (hA_symm : (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (Q - T))ᵀ =
      σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (Q - T))
    (hA_det : (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (Q - T)).det ≠ 0) :
    let A : Matrix (Fin N) (Fin N) ℝ := σSq • 1 + α⁻¹ • (Q - T)
    let B₀ : Matrix (Fin N) (Fin N) ℝ := α⁻¹ • (C + T - M_ov - M_ovᵀ) + σSq • 1
    ((∀ H, HasDerivAt
        (fun t : ℝ ↦ rsPotentialTilde N α σSq C (M_ov + t • H) Q T MHat QHat THat) 0 0) ∧
      (∀ H, HasDerivAt
        (fun t : ℝ ↦ rsPotentialTilde N α σSq C M_ov (Q + t • H) (T + t • H) MHat QHat THat) 0 0) ∧
      (∀ H, HasDerivAt
        (fun t : ℝ ↦ rsPotentialTilde N α σSq C M_ov (Q + t • H) T MHat QHat THat) 0 0)) ↔
      MHatᵀ = 2 • A⁻¹ ∧ QHatᵀ + THatᵀ = 2 • A⁻¹ ∧ THatᵀ = 2 • (A⁻¹ * B₀ * A⁻¹) := by
  intro A B₀
  rw [stationary_trace_iff _ _ (hasDerivAt_rsPotentialTilde_M hα σSq C M_ov Q T MHat QHat THat),
    stationary_trace_iff _ _
      (hasDerivAt_rsPotentialTilde_T_fixedDiff hα σSq C M_ov Q T MHat QHat THat),
    stationary_trace_iff _ _ (fun H ↦ hasDerivAt_rsPotentialTilde_diff_fixedT hα hσ.ne' C M_ov Q T
      MHat QHat THat H hA_det), transpose_inv_of_symm hA_symm hA_det]
  simp only [← Matrix.ext_iff, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, two_smul]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun i j ↦ by linarith [h1 i j], fun i j ↦ by linarith [h2 i j],
    fun i j ↦ by linarith [h2 i j, h3 i j]⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i j ↦ by linarith [h1 i j], fun i j ↦ by linarith [h2 i j],
    fun i j ↦ by linarith [h2 i j, h3 i j]⟩⟩

private lemma cfc_sqrt_two_smul {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt ((2 : ℝ) • S) = Real.sqrt 2 • CFC.sqrt S := by
  refine (CFC.sqrt_eq_iff ((2 : ℝ) • S) (Real.sqrt 2 • CFC.sqrt S)
    (smul_nonneg (by norm_num) hS.nonneg)
    (smul_nonneg (Real.sqrt_nonneg 2) (CFC.sqrt_nonneg S))).2 ?_
  rw [smul_mul_smul_comm, Real.mul_self_sqrt (by norm_num), CFC.sqrt_mul_sqrt_self S hS.nonneg]
private lemma symm_of_posDef_shifted {N : ℕ} {α σSq : ℝ} (hα : α ≠ 0) {E : Matrix (Fin N) (Fin N) ℝ}
    (hA : (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • E).PosDef) :
    (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • E)ᵀ = σSq • 1 + α⁻¹ • E ∧
      ((σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • E)⁻¹)ᵀ = (σSq • 1 + α⁻¹ • E)⁻¹ ∧ Eᵀ = E := by
  let A := σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • E
  have hA_symm := posSemidef_transpose hA.posSemidef
  refine ⟨hA_symm, transpose_inv_of_symm hA_symm hA.det_pos.ne', ?_⟩
  have hsmul : α⁻¹ • Eᵀ = α⁻¹ • E := by
    rw [← Matrix.transpose_smul, show α⁻¹ • E = A - σSq • 1 by simp [A], Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, hA_symm]
  calc Eᵀ = α • (α⁻¹ • Eᵀ) := by rw [smul_smul, mul_inv_cancel₀ hα, one_smul]
    _ = E := by rw [hsmul, smul_smul, mul_inv_cancel₀ hα, one_smul]

/-- Exact Bayes-optimal Nishimori reduction of $\tilde{\Phi}$ to
$\bar{\Phi}(\mathbf{E}) + N\alpha\log\sigma^2$. -/
theorem rsPotentialTilde_nishimori_reduction (N : ℕ) {α σSq : ℝ} (hα : α ≠ 0) (hσ : 0 < σSq)
    (C E : Matrix (Fin N) (Fin N) ℝ)
    (hA : (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • E).PosDef) :
    let A : Matrix (Fin N) (Fin N) ℝ := σSq • 1 + α⁻¹ • E
    rsPotentialTilde N α σSq C (C - E) C (C - E) (2 • A⁻¹) 0 (2 • A⁻¹) =
      matrixFreeEntropyBar N α σSq C E + (N : ℝ) * α * Real.log σSq := by
  intro A; rw [rsPotentialTilde_def, matrixFreeEntropyBar_def]; dsimp only
  obtain ⟨_, hAInv_raw, hE_symm⟩ := symm_of_posDef_shifted hα hA
  have hAInv_symm : (A⁻¹)ᵀ = A⁻¹ := hAInv_raw; have hQT : C - (C - E) = E := sub_sub_cancel C E
  have htr1 : (-(2 • A⁻¹)ᵀ * (C - E) + (2⁻¹ : ℝ) • ((0 : Matrix (Fin N) (Fin N) ℝ)ᵀ * C) +
      (2⁻¹ : ℝ) • ((2 • A⁻¹)ᵀ * (C - E))).trace = -(A⁻¹ * (C - E)).trace := by
    simp only [two_smul, Matrix.transpose_add, Matrix.transpose_zero, Matrix.zero_mul, smul_zero,
      add_zero, hAInv_symm, Matrix.neg_mul, Matrix.add_mul, smul_add, Matrix.trace_add,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]; ring
  have htr2 : ((σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (C - (C - E)))⁻¹ *
      (α⁻¹ • (C + (C - E) - (C - E) - (C - E)ᵀ) + σSq • 1)).trace = (N : ℝ) := by
    rw [hQT, show C + (C - E) - (C - E) - (C - E)ᵀ = E + (C - Cᵀ) by
      rw [Matrix.transpose_sub, hE_symm]; abel, smul_add, add_right_comm, add_comm (α⁻¹ • E)]
    change (A⁻¹ * (A + α⁻¹ • (C - Cᵀ))).trace = N
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
      Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_sub, Matrix.trace_sub, ← Matrix.trace_transpose (A⁻¹ * Cᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose, hAInv_symm, Matrix.trace_mul_comm C A⁻¹, sub_self, smul_zero,
      add_zero]
  have htr_bar : -(A⁻¹ * ((α * σSq) • 1 + C)).trace = -(A⁻¹ * (C - E)).trace - α * (N : ℝ) := by
    rw [show (α * σSq) • (1 : Matrix (Fin N) (Fin N) ℝ) + C = α • A + (C - E) by
      simp only [A, smul_add, smul_smul, mul_inv_cancel₀ hα, one_smul]; abel,
      Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.trace_one,
      Fintype.card_fin]; ring
  have hlog : α * Real.log (1 + (α * σSq)⁻¹ • (C - (C - E))).det =
      α * Real.log A.det - (N : ℝ) * α * Real.log σSq := by
    rw [hQT, show (1 : Matrix (Fin N) (Fin N) ℝ) + (α * σSq)⁻¹ • E = σSq⁻¹ • A by
      simp only [A, smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]; congr 2; ring,
      Matrix.det_smul, Fintype.card_fin,
      Real.log_mul (pow_pos (inv_pos.mpr hσ) N).ne' hA.det_pos.ne', Real.log_pow, Real.log_inv]
    ring
  have hint_eq : (∑ i : Fin N, ∫ z, Real.log (singleSiteInner N (2 • A⁻¹) 0 (2 • A⁻¹) i z)
      ∂(gaussianStd N)) = ∑ i : Fin N, ∫ z, Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
        Real.exp (2 * ((A⁻¹ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) +
          2 * ((CFC.sqrt A⁻¹ *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) -
          (A⁻¹ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j)) ∂(gaussianStd N) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_gaussianStd_neg (fun z ↦ Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
      Real.exp (2 * ((A⁻¹ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) +
        2 * ((CFC.sqrt A⁻¹ *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) -
        (A⁻¹ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j)))
      ((Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [singleSiteInner]; congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    have h2v (k : Fin N) : ((2 • A⁻¹)ᵀ *ᵥ oneHotCodeword N k) ⬝ᵥ oneHotCodeword N j =
        2 * ((A⁻¹ *ᵥ oneHotCodeword N k) ⬝ᵥ oneHotCodeword N j) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2 A⁻¹, Nat.cast_ofNat, Matrix.transpose_smul, hAInv_symm,
        Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
    have h4 : Real.sqrt 2 * ((CFC.sqrt (2 • A⁻¹) *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) =
        -(2 * ((CFC.sqrt A⁻¹ *ᵥ (Complex.re ∘ ((-1 : ℂ) • z))) ⬝ᵥ oneHotCodeword N j)) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2 A⁻¹, Nat.cast_ofNat, cfc_sqrt_two_smul hA.inv.posSemidef,
        Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, ← mul_assoc,
        Real.mul_self_sqrt (by norm_num),
        show Complex.re ∘ ((-1 : ℂ) • z) = -(Complex.re ∘ z) by ext k; simp,
        Matrix.mulVec_neg, neg_dotProduct]; ring
    rw [h2v i, h2v j, h4]; simp
  change _ - _ - _ + (N : ℝ)⁻¹ * ∑ i : Fin N,
    ∫ z, Real.log (singleSiteInner N (2 • A⁻¹) 0 (2 • A⁻¹) i z) ∂(gaussianStd N) = _
  rw [htr1, htr2, hlog, hint_eq, htr_bar]; ring

/-- At unit noise variance $\sigma^2 = 1$, the Nishimori potential equals
$\bar{\Phi}(\mathbf{E})$. -/
theorem rsPotentialTilde_nishimori_unitNoise (N : ℕ) {α : ℝ} (hα : α ≠ 0)
    (C E : Matrix (Fin N) (Fin N) ℝ)
    (hA : ((1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • E).PosDef) :
    let A : Matrix (Fin N) (Fin N) ℝ := (1 : ℝ) • 1 + α⁻¹ • E
    rsPotentialTilde N α 1 C (C - E) C (C - E) (2 • A⁻¹) 0 (2 • A⁻¹) =
      matrixFreeEntropyBar N α 1 C E := by
  intro A; have h := rsPotentialTilde_nishimori_reduction N hα zero_lt_one C E hA
  dsimp only [A] at h ⊢; simpa only [Real.log_one, mul_zero, add_zero] using h

/-- Bayes-optimal replica-symmetric free entropy characterization: unique primal saddle-point
stationarity at $(\mathbf{M}, \mathbf{Q}, \mathbf{T}) = (\mathbf{C} - \mathbf{E}, \mathbf{C},
\mathbf{C} - \mathbf{E})$ and $n \to 0$ reduction to
$\bar{\Phi}(\mathbf{E}) + N\alpha\log\sigma^2$. -/
theorem theorem1_freeEntropy_nishimori_saddle {N : ℕ} (hN : 0 < N) {α σSq : ℝ}
    (hα : 0 < α) (hσ : 0 < σSq) (C E : Matrix (Fin N) (Fin N) ℝ) (hC : Cᵀ = C)
    (hA : (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • E).PosDef) :
    let A : Matrix (Fin N) (Fin N) ℝ := σSq • 1 + α⁻¹ • E
    (∀ MHat QHat THat : Matrix (Fin N) (Fin N) ℝ, ((∀ H, HasDerivAt (fun t : ℝ ↦
        rsPotentialTilde N α σSq C ((C - E) + t • H) C (C - E) MHat QHat THat) 0 0) ∧
      (∀ H, HasDerivAt (fun t : ℝ ↦
        rsPotentialTilde N α σSq C (C - E) (C + t • H) ((C - E) + t • H) MHat QHat THat) 0 0) ∧
      (∀ H, HasDerivAt (fun t : ℝ ↦
        rsPotentialTilde N α σSq C (C - E) (C + t • H) (C - E) MHat QHat THat) 0 0)) ↔
      MHat = 2 • A⁻¹ ∧ QHat = 0 ∧ THat = 2 • A⁻¹) ∧
      HasDerivAt (rsReplicatedLogIntegrand N α σSq C (C - E) C (C - E) (2 • A⁻¹) 0 (2 • A⁻¹))
        (matrixFreeEntropyBar N α σSq C E + (N : ℝ) * α * Real.log σSq) 0 ∧
      rsPotentialTilde N α σSq C (C - E) C (C - E) (2 • A⁻¹) 0 (2 • A⁻¹) =
        matrixFreeEntropyBar N α σSq C E + (N : ℝ) * α * Real.log σSq := by
  intro A; have hQT : C - (C - E) = E := sub_sub_cancel C E
  obtain ⟨hA_symm, hAInv_symm, hE_symm⟩ := symm_of_posDef_shifted hα.ne' hA
  change Aᵀ = A at hA_symm; change (A⁻¹)ᵀ = A⁻¹ at hAInv_symm
  have hB₀ : α⁻¹ • (C + (C - E) - (C - E) - (C - E)ᵀ) + σSq • (1 : Matrix (Fin N) (Fin N) ℝ) =
      A := by
    rw [show C + (C - E) - (C - E) - (C - E)ᵀ = E by rw [Matrix.transpose_sub, hC, hE_symm]; abel,
      add_comm]
  have hred := rsPotentialTilde_nishimori_reduction N hα.ne' hσ C E hA
  refine ⟨fun MHat QHat THat ↦ ?_, ?_, hred⟩
  · have hstat := rsPotentialTilde_stationary_iff hα.ne' hσ C (C - E) C (C - E) MHat QHat THat
      (by simpa only [hQT] using hA_symm) (by simpa only [hQT] using hA.det_pos.ne')
    dsimp only at hstat; rw [hstat, hQT, hB₀]
    change (MHatᵀ = 2 • A⁻¹ ∧ QHatᵀ + THatᵀ = 2 • A⁻¹ ∧ THatᵀ = 2 • (A⁻¹ * A * A⁻¹)) ↔ _
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.one_mul]
    have hs (i j : Fin N) : A⁻¹ j i = A⁻¹ i j := congrFun (congrFun hAInv_symm i) j
    simp only [← Matrix.ext_iff, Matrix.transpose_apply, Matrix.add_apply, Matrix.zero_apply,
      two_smul]; exact ⟨fun ⟨hm, hqt, ht⟩ ↦ ⟨fun i j ↦ by linarith [hm j i, hs i j],
      fun i j ↦ by linarith [hqt j i, ht j i], fun i j ↦ by linarith [ht j i, hs i j]⟩,
      fun ⟨hm, hq, ht⟩ ↦ ⟨fun i j ↦ by linarith [hm j i, hs j i],
      fun i j ↦ by linarith [hq j i, ht j i, hs j i], fun i j ↦ by linarith [ht j i, hs j i]⟩⟩
  · have hd := hasDerivAt_rsReplicatedLogIntegrand_zero hN hσ.ne' C (C - E) C (C - E)
      (2 • A⁻¹) 0 (2 • A⁻¹) (by simpa only [hQT] using hA.det_pos.ne'); rwa [hred] at hd

private lemma witnessE_posSemidef :
    ((4 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (8 : ℝ)⁻¹ • allOnesMatrix 2 ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j; fin_cases i <;> fin_cases j <;> simp [allOnesMatrix_apply]) fun x ↦ ?_
  rw [show star x ⬝ᵥ ((4 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (8 : ℝ)⁻¹ • allOnesMatrix 2 ℝ) *ᵥ x = (1 : ℝ) / 8 * (x 0 - x 1) ^ 2 by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, allOnesMatrix_apply, smul_eq_mul, Fin.isValue]
    norm_num; ring]; positivity
private lemma witnessA_posDef : ((10 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    ((2 : ℝ)⁻¹)⁻¹ • ((4 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (8 : ℝ)⁻¹ • allOnesMatrix 2 ℝ)).PosDef :=
  (Matrix.PosDef.one.smul (by norm_num)).add_posSemidef (witnessE_posSemidef.smul (by norm_num))

/-- Non-degenerate intended-domain witness at $N = 2$ ($L = 1$), $\alpha = 1/2$, $\sigma^2 = 1/10$,
$\mathbf{C} = \frac{1}{2}\mathbf{I}_2$, and non-diagonal
$\mathbf{E} = \frac{1}{4}\mathbf{I}_2 - \frac{1}{8}\boldsymbol{\amalg}_2 \succeq 0$. -/
theorem intendedDomain_theorem1_witness :
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      (2 : ℝ)⁻¹ • ∑ i : Fin 2, vecMulVec (oneHotCodeword 2 i) (oneHotCodeword 2 i)
    let E : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ)⁻¹ • 1 - (8 : ℝ)⁻¹ • allOnesMatrix 2 ℝ
    let A : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ)⁻¹ • 1 + ((2 : ℝ)⁻¹)⁻¹ • E
    C = (2 : ℝ)⁻¹ • 1 ∧ E 0 1 ≠ 0 ∧ E.PosSemidef ∧ A.PosDef ∧
      (∀ MHat QHat THat : Matrix (Fin 2) (Fin 2) ℝ, ((∀ H, HasDerivAt (fun t : ℝ ↦
          rsPotentialTilde 2 (2⁻¹) (10⁻¹) C ((C - E) + t • H) C (C - E) MHat QHat THat) 0 0) ∧
        (∀ H, HasDerivAt (fun t : ℝ ↦ rsPotentialTilde 2 (2⁻¹) (10⁻¹) C (C - E) (C + t • H)
          ((C - E) + t • H) MHat QHat THat) 0 0) ∧ (∀ H, HasDerivAt (fun t : ℝ ↦
          rsPotentialTilde 2 (2⁻¹) (10⁻¹) C (C - E) (C + t • H) (C - E) MHat QHat THat) 0 0)) ↔
        MHat = 2 • A⁻¹ ∧ QHat = 0 ∧ THat = 2 • A⁻¹) ∧
      HasDerivAt
        (rsReplicatedLogIntegrand 2 (2⁻¹) (10⁻¹) C (C - E) C (C - E) (2 • A⁻¹) 0 (2 • A⁻¹))
        (matrixFreeEntropyBar 2 (2⁻¹) (10⁻¹) C E + ((2 : ℕ) : ℝ) * (2⁻¹ : ℝ) * Real.log (10⁻¹)) 0 ∧
      rsPotentialTilde 2 (2⁻¹) (10⁻¹) C (C - E) C (C - E) (2 • A⁻¹) 0 (2 • A⁻¹) =
        matrixFreeEntropyBar 2 (2⁻¹) (10⁻¹) C E + ((2 : ℕ) : ℝ) * (2⁻¹ : ℝ) * Real.log (10⁻¹) := by
  intro C E A
  have hC_eq : C = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := secondMoment_oneHotCodeword 2
  have hE_nondiag : E 0 1 ≠ 0 := by
    simp only [E, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, allOnesMatrix_apply,
      smul_eq_mul, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]; norm_num
  have hthm1 := theorem1_freeEntropy_nishimori_saddle (by decide : 0 < 2)
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 10⁻¹) C E
    (by rw [hC_eq, Matrix.transpose_smul, Matrix.transpose_one]) witnessA_posDef
  exact ⟨hC_eq, hE_nondiag, witnessE_posSemidef, witnessA_posDef, hthm1.1, hthm1.2.1, hthm1.2.2⟩

/-- Concrete one-hot configuration counterexample ($K = 1, N = 2, n = 2$) showing that for
$a = 0 \neq 1 = b$, the empirical cross-moment equals $\mathbf{C} - \mathbf{M}^{(b)} -
\mathbf{M}^{(a)T} + \mathbf{T}^{(ab)}$ and differs from $\mathbf{C} - \mathbf{M}^{(a)} -
\mathbf{M}^{(b)T} + \mathbf{T}^{(ab)}$. -/
theorem errata_appendixA_offDiagCrossTerm_counterexample :
    let X : Matrix (Fin 1) (Fin 2) ℝ := oneHotRowConfig 1 2 (fun _ ↦ 0)
    let XHat : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun a ↦ oneHotRowConfig 1 2 (fun _ ↦ a)
    let C : Matrix (Fin 2) (Fin 2) ℝ := overlapGram X X
    let M_ov : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun a ↦ overlapGram X (XHat a)
    let T : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun a b ↦ overlapGram (XHat a) (XHat b)
    overlapGram (X - XHat 0) (X - XHat 1) = C - M_ov 1 - (M_ov 0)ᵀ + T 0 1 ∧
      overlapGram (X - XHat 0) (X - XHat 1) ≠ C - M_ov 0 - (M_ov 1)ᵀ + T 0 1 := by
  intro X XHat C M_ov T; refine ⟨by ext i j; fin_cases i <;> fin_cases j <;>
    simp [C, M_ov, T, X, XHat, overlapGram_apply, oneHotRowConfig_apply, oneHotCodeword_apply],
    fun h ↦ ?_⟩; have h01 := congrFun (congrFun h 0) 1
  simp [C, M_ov, T, X, XHat, overlapGram_apply, oneHotRowConfig_apply, oneHotCodeword_apply] at h01

/-- Concrete intended-domain counterexample ($N = 2, \alpha = 1/2, \sigma^2 = 1/10$) showing that
$\tilde{\Phi}$ at the Nishimori saddle point differs from $\bar{\Phi}(\mathbf{E})$ by
$2 \cdot \frac{1}{2} \cdot \log\frac{1}{10} \neq 0$. -/
theorem errata_theorem1_logSigmaSq_offset_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • 1
    let E : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ)⁻¹ • 1 - (8 : ℝ)⁻¹ • allOnesMatrix 2 ℝ
    let A : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ)⁻¹ • 1 + ((2 : ℝ)⁻¹)⁻¹ • E
    rsPotentialTilde 2 (2⁻¹) (10⁻¹) C (C - E) C (C - E) (2 • A⁻¹) 0 (2 • A⁻¹) -
        matrixFreeEntropyBar 2 (2⁻¹) (10⁻¹) C E = (2 : ℝ) * (2⁻¹ : ℝ) * Real.log (10⁻¹) ∧
      rsPotentialTilde 2 (2⁻¹) (10⁻¹) C (C - E) C (C - E) (2 • A⁻¹) 0 (2 • A⁻¹) ≠
        matrixFreeEntropyBar 2 (2⁻¹) (10⁻¹) C E := by
  intro C E A; have hred := rsPotentialTilde_nishimori_reduction 2 (by norm_num : (2⁻¹ : ℝ) ≠ 0)
    (by norm_num : (0 : ℝ) < 10⁻¹) C E witnessA_posDef
  change rsPotentialTilde 2 (2⁻¹) (10⁻¹) C (C - E) C (C - E) (2 • A⁻¹) 0 (2 • A⁻¹) =
    matrixFreeEntropyBar 2 (2⁻¹) (10⁻¹) C E + ((2 : ℕ) : ℝ) * (2⁻¹ : ℝ) * Real.log (10⁻¹) at hred
  rw [Nat.cast_ofNat] at hred
  exact ⟨by linarith, fun heq ↦ by
    linarith [Real.log_neg (by norm_num : (0 : ℝ) < 10⁻¹) (by norm_num : (10⁻¹ : ℝ) < 1)]⟩

end Papers.arxiv_2306_15193
end
