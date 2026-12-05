module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia
   Tao, "Joint Coding-Modulation for Digital Semantic Communications via Variational
   Autoencoder", arXiv:2310.06690 (v1), https://arxiv.org/abs/2310.06690. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2310_06690.GumbelMax

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gumbel-Softmax Relaxation, Zero-Temperature Limit, and Reparameterization Gradient

This module formalizes the Gumbel-Softmax continuous relaxation, zero-temperature hard limit, and
Leibniz reparameterization gradient estimator from Section III-D (`Differentiable Constellation
Symbol Generation`, Eqs. (17)–(19)) of `arXiv:2310.06690v1` under standard
Lean axioms:

1. **Gumbel-Softmax constellation relaxation**: simplex positivity, normalization, and uniform
   sup-norm bounds for `gumbelSoftmaxWeight`, `gumbelSoftmaxSymbol`, and `gumbelSoftmaxSeq`.
2. **Zero-temperature hard limit (`ρ → 0⁺`)**: pointwise convergence to `oneHot` and `c m₀` off
   tie hyperplanes, almost-everywhere convergence to `gumbelSeqSample` under `stdGumbelMatMeasure`,
   and dominated expectation convergence to `encoderModulatorMeasure`.
3. **Reparameterization gradient estimator**: closed-form Fréchet derivative of
   `gumbelSoftmaxWeight`, noise-uniform operator-norm bound, Fréchet smoothness of
   `gumbelSoftmaxSeq`, Leibniz differentiation under joint source-semantic and Gumbel expectations,
   and a concrete non-uniform BPSK witness.

## Main declarations

* `Papers.arxiv_2310_06690.gumbelSoftmaxWeight`, `gumbelSoftmaxSymbol`,
  `gumbelSoftmaxSymbol_def_eq_exp_div`, `gumbelSoftmaxSeq`, `gumbelSoftmaxWeight_pos`,
  `sum_gumbelSoftmaxWeight`, `norm_gumbelSoftmaxSeq_le`: Gumbel-Softmax constellation relaxation.
* `Papers.arxiv_2310_06690.tendsto_gumbelSoftmaxWeight_nhdsGT_zero`,
  `tendsto_gumbelSoftmaxSymbol_nhdsGT_zero`, `ae_tendsto_gumbelSoftmaxSeq_nhdsGT_zero`,
  `tendsto_integral_gumbelSoftmaxSeq_nhdsGT_zero`: zero-temperature hard limits.
* `Papers.arxiv_2310_06690.hasFDerivAt_gumbelSoftmaxWeight`,
  `differentiableAt_gumbelSoftmaxWeight`, `norm_fderiv_gumbelSoftmaxWeight_le`,
  `differentiableAt_gumbelSoftmaxSeq`, `fderiv_integral_gumbelSoftmaxSeq`,
  `bpskGumbelSoftmax_reparam_witness`: Fréchet derivatives, gradient interchange, and BPSK witness.

## Source correspondence

* Section III-D, Eqs. (17)–(19) (`\label{graEstimation}`, `conference_101719.tex`, lines 631–657):
  `gumbelSoftmaxWeight`, `gumbelSoftmaxSymbol`, `gumbelSoftmaxSymbol_def_eq_exp_div`,
  `gumbelSoftmaxSeq`, `gumbelSoftmaxWeight_pos`, `sum_gumbelSoftmaxWeight`,
  `tendsto_gumbelSoftmaxWeight_nhdsGT_zero`, `tendsto_gumbelSoftmaxSymbol_nhdsGT_zero`,
  `ae_tendsto_gumbelSoftmaxSeq_nhdsGT_zero`, `tendsto_integral_gumbelSoftmaxSeq_nhdsGT_zero`,
  `hasFDerivAt_gumbelSoftmaxWeight`, `differentiableAt_gumbelSoftmaxWeight`,
  `differentiableAt_gumbelSoftmaxSeq`, `fderiv_integral_gumbelSoftmaxSeq`,
  `bpskGumbelSoftmax_reparam_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_06690

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Gumbel-Softmax Relaxation, Zero-Temperature Limit, and Reparameterization Gradient -/

/-- Gumbel-Softmax relaxed weight $\mathrm{softmax}_m((\log q_k + \tau_k) / \rho)$ at temperature
`ρ`. -/
def gumbelSoftmaxWeight {M : ℕ} (ρ : ℝ) (q : Fin M → ℝ) (τ : Fin M → ℝ) (m : Fin M) : ℝ :=
  Finset.univ.softmax (fun k ↦ (Real.log (q k) + τ k) / ρ) m

theorem gumbelSoftmaxWeight_def {M : ℕ} (ρ : ℝ) (q : Fin M → ℝ) (τ : Fin M → ℝ) (m : Fin M) :
    gumbelSoftmaxWeight ρ q τ m =
      Finset.univ.softmax (fun k ↦ (Real.log (q k) + τ k) / ρ) m := rfl

/-- Single-symbol Gumbel-Softmax relaxed constellation point $\sum_m v_m c_m \in \mathbb{C}$. -/
def gumbelSoftmaxSymbol {M : ℕ} (c : Fin M → ℂ) (ρ : ℝ) (q : Fin M → ℝ) (τ : Fin M → ℝ) : ℂ :=
  ∑ m : Fin M, (gumbelSoftmaxWeight ρ q τ m : ℂ) * c m

theorem gumbelSoftmaxSymbol_def {M : ℕ} (c : Fin M → ℂ) (ρ : ℝ) (q : Fin M → ℝ) (τ : Fin M → ℝ) :
    gumbelSoftmaxSymbol c ρ q τ = ∑ m : Fin M, (gumbelSoftmaxWeight ρ q τ m : ℂ) * c m := rfl

/-- Explicit exponential-quotient representation of `gumbelSoftmaxSymbol`. -/
theorem gumbelSoftmaxSymbol_def_eq_exp_div {M : ℕ} (c : Fin M → ℂ) (ρ : ℝ) (q : Fin M → ℝ)
    (τ : Fin M → ℝ) :
    gumbelSoftmaxSymbol c ρ q τ =
      ∑ m : Fin M,
        ((Real.exp ((Real.log (q m) + τ m) / ρ) /
            ∑ k : Fin M, Real.exp ((Real.log (q k) + τ k) / ρ) : ℝ) : ℂ) * c m := rfl

/-- Multi-symbol `n`-codeword Gumbel-Softmax relaxation $\tilde{\mathbf{y}}_\theta(\mathbf{x},
\boldsymbol{\tau}) \in \mathbb{C}^n$. -/
def gumbelSoftmaxSeq {n M : ℕ} (c : Fin M → ℂ) (ρ : ℝ) (q : Fin n → Fin M → ℝ)
    (τ : Fin n → Fin M → ℝ) : Fin n → ℂ := fun i ↦ gumbelSoftmaxSymbol c ρ (q i) (τ i)

theorem gumbelSoftmaxSeq_def {n M : ℕ} (c : Fin M → ℂ) (ρ : ℝ) (q : Fin n → Fin M → ℝ)
    (τ : Fin n → Fin M → ℝ) :
    gumbelSoftmaxSeq c ρ q τ = fun i ↦ gumbelSoftmaxSymbol c ρ (q i) (τ i) := rfl

@[simp, grind =]
theorem gumbelSoftmaxSeq_apply {n M : ℕ} (c : Fin M → ℂ) (ρ : ℝ) (q : Fin n → Fin M → ℝ)
    (τ : Fin n → Fin M → ℝ) (i : Fin n) :
    gumbelSoftmaxSeq c ρ q τ i = gumbelSoftmaxSymbol c ρ (q i) (τ i) := rfl

/-- Nonnegativity of `gumbelSoftmaxWeight` for all parameters. -/
theorem gumbelSoftmaxWeight_nonneg {M : ℕ} (ρ : ℝ) (q : Fin M → ℝ) (τ : Fin M → ℝ) (m : Fin M) :
    0 ≤ gumbelSoftmaxWeight ρ q τ m := Finset.univ.softmax_nonneg _ m

/-- Upper bound `gumbelSoftmaxWeight ρ q τ m ≤ 1` for every `m : Fin M`. -/
theorem gumbelSoftmaxWeight_le_one {M : ℕ} (ρ : ℝ) (q : Fin M → ℝ) (τ : Fin M → ℝ) (m : Fin M) :
    gumbelSoftmaxWeight ρ q τ m ≤ 1 := Finset.softmax_le_one _ (Finset.mem_univ m)

/-- Strict positivity `0 < gumbelSoftmaxWeight ρ q τ m` for every `m : Fin M`. -/
theorem gumbelSoftmaxWeight_pos {M : ℕ} (ρ : ℝ) (q : Fin M → ℝ) (τ : Fin M → ℝ) (m : Fin M) :
    0 < gumbelSoftmaxWeight ρ q τ m := Finset.softmax_pos ⟨m, Finset.mem_univ m⟩ _ m

/-- Simplex normalization `∑ m, gumbelSoftmaxWeight ρ q τ m = 1` for `[NeZero M]`. -/
@[simp, grind =]
theorem sum_gumbelSoftmaxWeight {M : ℕ} [NeZero M] (ρ : ℝ) (q : Fin M → ℝ) (τ : Fin M → ℝ) :
    ∑ m : Fin M, gumbelSoftmaxWeight ρ q τ m = 1 := Finset.sum_softmax Finset.univ_nonempty _

/-- Uniform sup-norm bound on `gumbelSoftmaxSeq` independent of `ρ`, `q`, and `τ`. -/
theorem norm_gumbelSoftmaxSeq_le {n M : ℕ} (c : Fin M → ℂ) (ρ : ℝ) (q : Fin n → Fin M → ℝ)
    (τ : Fin n → Fin M → ℝ) :
    ‖gumbelSoftmaxSeq c ρ q τ‖ ≤ ∑ m : Fin M, ‖c m‖ := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun i ↦ ?_
  refine (norm_sum_le (Finset.univ : Finset (Fin M)) _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gumbelSoftmaxWeight_nonneg _ _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (gumbelSoftmaxWeight_le_one _ _ _ _)

private lemma tendsto_finset_sum_nhds {ι α E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sum_aux {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Zero-temperature hard limit for `gumbelSoftmaxWeight`: when `m₀` strictly maximizes
`k ↦ Real.log (q k) + τ k`, `gumbelSoftmaxWeight ρ q τ m → oneHot m₀ m` as `ρ → 0⁺`. -/
theorem tendsto_gumbelSoftmaxWeight_nhdsGT_zero {M : ℕ} (q : Fin M → ℝ) (τ : Fin M → ℝ)
    {m₀ : Fin M} (hmax : ∀ k ≠ m₀, Real.log (q k) + τ k < Real.log (q m₀) + τ m₀) (m : Fin M) :
    Tendsto (fun ρ : ℝ ↦ gumbelSoftmaxWeight ρ q τ m) (𝓝[>] 0) (𝓝 (oneHot m₀ m)) := by
  have hs : (Finset.univ : Finset (Fin M)).Nonempty := ⟨m₀, Finset.mem_univ m₀⟩
  let H : Fin M → ℝ := fun k ↦ -(Real.log (q k) + τ k)
  have hinf : Finset.univ.inf' hs H = H m₀ :=
    le_antisymm (Finset.inf'_le H (Finset.mem_univ m₀)) (Finset.le_inf' hs H fun k _ ↦ by
      rcases eq_or_ne k m₀ with rfl | hne; exacts [le_rfl, neg_le_neg (hmax k hne).le])
  rw [show (fun ρ : ℝ ↦ gumbelSoftmaxWeight ρ q τ m) =
      (fun β : ℝ ↦ Finset.univ.softmax (fun k ↦ -(β * H k)) m) ∘ Inv.inv by
    ext ρ; simp only [Function.comp_apply, gumbelSoftmaxWeight_def, H]; congr 1; ext k; ring]
  rcases eq_or_ne m m₀ with rfl | hne
  · simp only [oneHot_apply, ↓reduceIte]
    have hgs : {k ∈ ((Finset.univ : Finset (Fin M)) : Set (Fin M)) |
        H k = Finset.univ.inf' hs H} = {m} := by
      ext k; simp only [Finset.mem_coe, Finset.mem_univ, true_and, hinf, mem_singleton_iff]
      exact ⟨fun hk ↦ by by_contra hkm; exact (neg_lt_neg (hmax k hkm)).ne hk.symm,
        fun hk ↦ hk ▸ rfl⟩
    have hlim := Finset.tendsto_softmax_neg_mul_atTop_of_eq_inf' hs H hinf.symm
    rw [hgs, Set.ncard_singleton, Nat.cast_one, inv_one] at hlim
    exact hlim.comp tendsto_inv_nhdsGT_zero
  · simp only [oneHot_apply, hne, ↓reduceIte]
    exact (Finset.tendsto_softmax_neg_mul_atTop_of_gt hs H
      (hinf.trans_lt (neg_lt_neg (hmax m hne)))).comp tendsto_inv_nhdsGT_zero

/-- Zero-temperature hard limit for `gumbelSoftmaxSymbol`: when `m₀` strictly maximizes
`k ↦ Real.log (q k) + τ k`, `gumbelSoftmaxSymbol c ρ q τ → c m₀` as `ρ → 0⁺`. -/
theorem tendsto_gumbelSoftmaxSymbol_nhdsGT_zero {M : ℕ} (c : Fin M → ℂ) (q : Fin M → ℝ)
    (τ : Fin M → ℝ) {m₀ : Fin M}
    (hmax : ∀ k ≠ m₀, Real.log (q k) + τ k < Real.log (q m₀) + τ m₀) :
    Tendsto (fun ρ : ℝ ↦ gumbelSoftmaxSymbol c ρ q τ) (𝓝[>] 0) (𝓝 (c m₀)) := by
  rw [← sum_oneHot_mul_complex c m₀]
  exact tendsto_finset_sum_nhds Finset.univ fun m _ ↦
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_gumbelSoftmaxWeight_nhdsGT_zero q τ hmax m)).mul_const (c m)

/-- For `stdGumbelMatMeasure n M`-almost every `τ`, `gumbelSoftmaxSeq` converges to the exact
Gumbel-Max constellation sample `gumbelSeqSample c q τ` as `ρ → 0⁺`. -/
theorem ae_tendsto_gumbelSoftmaxSeq_nhdsGT_zero {n M : ℕ} [NeZero M] (c : Fin M → ℂ)
    (q : Fin n → StdSimplex ℝ≥0 (Fin M)) :
    ∀ᵐ τ ∂stdGumbelMatMeasure n M,
      Tendsto (fun ρ : ℝ ↦ gumbelSoftmaxSeq c ρ (fun i m ↦ ((q i).weights m : ℝ)) τ)
        (𝓝[>] 0) (𝓝 (gumbelSeqSample c q τ)) := by
  let a : Fin n → Fin M → ℝ := fun i m ↦ Real.log ((q i).weights m)
  filter_upwards [compl_mem_ae_iff.mpr (stdGumbelMatMeasure_ties_eq_zero a)] with τ hτ
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  simp_rw [gumbelSoftmaxSeq_apply, gumbelSeqSample_apply, gumbelSymbolSample_eq]
  refine tendsto_gumbelSoftmaxSymbol_nhdsGT_zero c _ (τ i) fun k hk ↦ ?_
  have hle := ((gumbelMaxIndex_eq_iff (q i) (τ i) (gumbelMaxIndex (q i) (τ i))).mp rfl).1 k
  have hne : τ i k + a i k ≠ τ i (gumbelMaxIndex (q i) (τ i)) +
      a i (gumbelMaxIndex (q i) (τ i)) := fun heq ↦ hτ ⟨i, k, _, hk, heq⟩
  linarith [lt_of_le_of_ne hle hne]

/-- Zero-temperature expectation convergence: for strictly positive simplex weights `q` and any
continuous objective `h : (Fin n → ℂ) → ℝ` (including all bounded continuous objectives), the
Gumbel-Softmax expectation converges as `ρ → 0⁺` to `∫ z, h z ∂encoderModulatorMeasure c q`. -/
theorem tendsto_integral_gumbelSoftmaxSeq_nhdsGT_zero {n M : ℕ} [NeZero M] (c : Fin M → ℂ)
    (q : Fin n → StdSimplex ℝ≥0 (Fin M)) (hq : ∀ i m, 0 < (q i).weights m)
    {h : (Fin n → ℂ) → ℝ} (hh : Continuous h) :
    Tendsto
      (fun ρ : ℝ ↦ ∫ τ, h (gumbelSoftmaxSeq c ρ (fun i m ↦ ((q i).weights m : ℝ)) τ)
        ∂stdGumbelMatMeasure n M)
      (𝓝[>] 0) (𝓝 (∫ z, h z ∂encoderModulatorMeasure c q)) := by
  rw [integral_encoderModulatorMeasure_eq_gumbelSeqSample c q hq h]
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Fin n → ℂ) (∑ m : Fin M, ‖c m‖)).exists_bound_of_continuousOn
      hh.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · refine Eventually.of_forall fun ρ ↦ (hh.comp (continuous_pi fun i ↦ ?_)).aestronglyMeasurable
    refine continuous_finset_sum_aux (Finset.univ : Finset (Fin M)) fun m _ ↦ ?_
    exact (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop)
      (continuous_finset_sum_aux (Finset.univ : Finset (Fin M)) fun _ _ ↦ by fun_prop)
      fun _ ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne')).mul continuous_const
  · refine Eventually.of_forall fun ρ ↦ ae_of_all _ fun τ ↦ hC _ ?_
    rw [Metric.mem_closedBall, dist_zero_right]; exact norm_gumbelSoftmaxSeq_le c ρ _ τ
  · filter_upwards [ae_tendsto_gumbelSoftmaxSeq_nhdsGT_zero c q] with τ hτ
    exact hh.continuousAt.tendsto.comp hτ

/-- Closed-form Fréchet derivative of `θ ↦ gumbelSoftmaxWeight ρ (q θ) τ m` for strictly positive
Fréchet-differentiable probabilities `q θ`. -/
theorem hasFDerivAt_gumbelSoftmaxWeight {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {M : ℕ} (ρ : ℝ) {q : Θ → Fin M → ℝ} (τ : Fin M → ℝ) (m : Fin M) {θ₀ : Θ}
    (hq_pos : ∀ k : Fin M, 0 < q θ₀ k)
    (hq_diff : ∀ k : Fin M, DifferentiableAt ℝ (fun θ ↦ q θ k) θ₀) :
    let du : Fin M → Θ →L[ℝ] ℝ :=
      fun k ↦ ρ⁻¹ • ((q θ₀ k)⁻¹ • fderiv ℝ (fun θ ↦ q θ k) θ₀)
    HasFDerivAt (fun θ ↦ gumbelSoftmaxWeight ρ (q θ) τ m)
      (gumbelSoftmaxWeight ρ (q θ₀) τ m •
        (du m - ∑ k : Fin M, gumbelSoftmaxWeight ρ (q θ₀) τ k • du k)) θ₀ := by
  intro du
  have hs : (Finset.univ : Finset (Fin M)).Nonempty := ⟨m, Finset.mem_univ m⟩
  let u : Θ → Fin M → ℝ := fun θ k ↦ (Real.log (q θ k) + τ k) / ρ
  have hu_deriv : ∀ k : Fin M, HasFDerivAt (fun θ ↦ u θ k) (du k) θ₀ := fun k ↦
    ((((hq_diff k).hasFDerivAt.log (hq_pos k).ne').add_const (τ k)).const_smul ρ⁻¹)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [u, div_eq_inv_mul])
  have hexp_sum : HasFDerivAt (fun θ ↦ ∑ k : Fin M, Real.exp (u θ k))
      (∑ k : Fin M, Real.exp (u θ₀ k) • du k) θ₀ := by
    simpa only [Finset.sum_fn] using
      HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ (hu_deriv k).exp
  have hlse : HasFDerivAt (fun θ ↦ Finset.univ.logSumExp (u θ))
      (∑ k : Fin M, gumbelSoftmaxWeight ρ (q θ₀) τ k • du k) θ₀ := by
    have hd := hexp_sum.log (Finset.sum_exp_pos hs (u θ₀)).ne'
    have hsmul : (∑ k : Fin M, Real.exp (u θ₀ k))⁻¹ • ∑ k : Fin M, Real.exp (u θ₀ k) • du k =
        ∑ k : Fin M, gumbelSoftmaxWeight ρ (q θ₀) τ k • du k := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [u, smul_smul, gumbelSoftmaxWeight_def, Finset.softmax_apply, div_eq_inv_mul]
    simpa only [Finset.logSumExp_def, hsmul] using hd
  have hsub := ((hu_deriv m).sub hlse).exp
  have hpt : ∀ θ : Θ, Real.exp (u θ m - Finset.univ.logSumExp (u θ)) =
      gumbelSoftmaxWeight ρ (q θ) τ m := fun θ ↦ by
    rw [← Finset.log_softmax hs (u θ) m, Real.exp_log (Finset.softmax_pos hs (u θ) m)]; rfl
  have hd_eq : Real.exp (((fun θ ↦ u θ m) - fun θ ↦ Finset.univ.logSumExp (u θ)) θ₀) =
      gumbelSoftmaxWeight ρ (q θ₀) τ m := hpt θ₀
  rw [hd_eq] at hsub
  exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ (hpt θ).symm)

/-- Fréchet differentiability of `θ ↦ gumbelSoftmaxWeight ρ (q θ) τ m`. -/
theorem differentiableAt_gumbelSoftmaxWeight {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {M : ℕ} (ρ : ℝ) {q : Θ → Fin M → ℝ} (τ : Fin M → ℝ) (m : Fin M) {θ₀ : Θ}
    (hq_pos : ∀ k : Fin M, 0 < q θ₀ k)
    (hq_diff : ∀ k : Fin M, DifferentiableAt ℝ (fun θ ↦ q θ k) θ₀) :
    DifferentiableAt ℝ (fun θ ↦ gumbelSoftmaxWeight ρ (q θ) τ m) θ₀ :=
  (hasFDerivAt_gumbelSoftmaxWeight ρ τ m hq_pos hq_diff).differentiableAt

/-- Noise-uniform Fréchet derivative bound on `gumbelSoftmaxWeight` at `0 < ρ`. -/
theorem norm_fderiv_gumbelSoftmaxWeight_le {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {M : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {q : Θ → Fin M → ℝ} (τ : Fin M → ℝ) (m : Fin M) {θ₀ : Θ}
    (hq_pos : ∀ k : Fin M, 0 < q θ₀ k)
    (hq_diff : ∀ k : Fin M, DifferentiableAt ℝ (fun θ ↦ q θ k) θ₀) :
    ‖fderiv ℝ (fun θ ↦ gumbelSoftmaxWeight ρ (q θ) τ m) θ₀‖ ≤
      2 * ρ⁻¹ * ∑ k : Fin M, (q θ₀ k)⁻¹ * ‖fderiv ℝ (fun θ ↦ q θ k) θ₀‖ := by
  let du : Fin M → Θ →L[ℝ] ℝ :=
    fun k ↦ ρ⁻¹ • ((q θ₀ k)⁻¹ • fderiv ℝ (fun θ ↦ q θ k) θ₀)
  rw [(hasFDerivAt_gumbelSoftmaxWeight ρ τ m hq_pos hq_diff).fderiv]
  have hdu_norm : ∀ k : Fin M,
      ‖du k‖ = ρ⁻¹ * ((q θ₀ k)⁻¹ * ‖fderiv ℝ (fun θ ↦ q θ k) θ₀‖) := fun k ↦ by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
      Real.norm_of_nonneg (inv_nonneg.mpr (hq_pos k).le)]
  have hdu_m : ‖du m‖ ≤ ∑ k : Fin M, ‖du k‖ :=
    Finset.single_le_sum (fun k _ ↦ norm_nonneg (du k)) (Finset.mem_univ m)
  have hw_sum : ‖∑ k : Fin M, gumbelSoftmaxWeight ρ (q θ₀) τ k • du k‖ ≤ ∑ k : Fin M, ‖du k‖ :=
    (norm_sum_le (Finset.univ : Finset (Fin M)) _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (gumbelSoftmaxWeight_nonneg _ _ _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (gumbelSoftmaxWeight_le_one _ _ _ _))
  calc
    ‖gumbelSoftmaxWeight ρ (q θ₀) τ m •
        (du m - ∑ k : Fin M, gumbelSoftmaxWeight ρ (q θ₀) τ k • du k)‖
      ≤ 1 * (‖du m‖ + ‖∑ k : Fin M, gumbelSoftmaxWeight ρ (q θ₀) τ k • du k‖) := by
        rw [norm_smul, Real.norm_of_nonneg (gumbelSoftmaxWeight_nonneg _ _ _ _)]
        exact mul_le_mul (gumbelSoftmaxWeight_le_one _ _ _ _) (norm_sub_le _ _) (norm_nonneg _)
          zero_le_one
    _ ≤ 2 * ∑ k : Fin M, ‖du k‖ := by linarith
    _ = 2 * ρ⁻¹ * ∑ k : Fin M, (q θ₀ k)⁻¹ * ‖fderiv ℝ (fun θ ↦ q θ k) θ₀‖ := by
        simp_rw [hdu_norm, ← Finset.mul_sum]; ring

/-- Fréchet differentiability of `θ ↦ gumbelSoftmaxSeq c ρ (q θ) τ`. -/
theorem differentiableAt_gumbelSoftmaxSeq {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {n M : ℕ} (c : Fin M → ℂ) (ρ : ℝ) {q : Θ → Fin n → Fin M → ℝ}
    (τ : Fin n → Fin M → ℝ) {θ₀ : Θ}
    (hq_pos : ∀ i m, 0 < q θ₀ i m)
    (hq_diff : ∀ i m, DifferentiableAt ℝ (fun θ ↦ q θ i m) θ₀) :
    DifferentiableAt ℝ (fun θ ↦ gumbelSoftmaxSeq c ρ (q θ) τ) θ₀ :=
  differentiableAt_pi.mpr fun i ↦ by
    simp only [gumbelSoftmaxSeq_apply, gumbelSoftmaxSymbol_def]
    exact DifferentiableAt.fun_sum (u := Finset.univ) fun m _ ↦ by
      have hd := (Complex.ofRealCLM.differentiableAt.comp θ₀
        (differentiableAt_gumbelSoftmaxWeight ρ (τ i) m (hq_pos i) (hq_diff i))).mul_const (c m)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hd

/-- Reparameterization gradient interchange across joint source-semantic and Gumbel expectations:
$\nabla_\theta \mathbb{E}_{p(x, s)} \mathbb{E}_{p(\tau)}[h(\tilde{y}_\theta(x, \tau))] =
\mathbb{E}_{p(x, s)} \mathbb{E}_{p(\tau)}[\nabla_\theta h(\tilde{y}_\theta(x, \tau))]$. -/
theorem fderiv_integral_gumbelSoftmaxSeq {Θ X S : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace X] [MeasurableSpace S] {n M : ℕ}
    (μXS : Measure (X × S)) [SigmaFinite μXS]
    (c : Fin M → ℂ) (ρ : ℝ) (q : Θ → X → Fin n → Fin M → ℝ) (h : (Fin n → ℂ) → ℝ)
    {θ₀ : Θ} {u : Set Θ} {bound : (X × S) × (Fin n → Fin M → ℝ) → ℝ} (hu : u ∈ 𝓝 θ₀)
    (hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable
      (fun p : (X × S) × (Fin n → Fin M → ℝ) ↦ h (gumbelSoftmaxSeq c ρ (q θ p.1.1) p.2))
      (μXS.prod (stdGumbelMatMeasure n M)))
    (hF_int : Integrable
      (fun p : (X × S) × (Fin n → Fin M → ℝ) ↦ h (gumbelSoftmaxSeq c ρ (q θ₀ p.1.1) p.2))
      (μXS.prod (stdGumbelMatMeasure n M)))
    (hF'_meas : AEStronglyMeasurable
      (fun p : (X × S) × (Fin n → Fin M → ℝ) ↦
        fderiv ℝ (fun θ ↦ h (gumbelSoftmaxSeq c ρ (q θ p.1.1) p.2)) θ₀)
      (μXS.prod (stdGumbelMatMeasure n M)))
    (h_diff : ∀ᵐ p ∂μXS.prod (stdGumbelMatMeasure n M), ∀ θ ∈ u,
      DifferentiableAt ℝ (fun θ' ↦ h (gumbelSoftmaxSeq c ρ (q θ' p.1.1) p.2)) θ)
    (h_bound : ∀ᵐ p ∂μXS.prod (stdGumbelMatMeasure n M), ∀ θ ∈ u,
      ‖fderiv ℝ (fun θ' ↦ h (gumbelSoftmaxSeq c ρ (q θ' p.1.1) p.2)) θ‖ ≤ bound p)
    (hbound_int : Integrable bound (μXS.prod (stdGumbelMatMeasure n M))) :
    fderiv ℝ (fun θ ↦
        ∫ xs, (∫ τ, h (gumbelSoftmaxSeq c ρ (q θ xs.1) τ) ∂stdGumbelMatMeasure n M) ∂μXS) θ₀ =
      ∫ xs, (∫ τ, fderiv ℝ (fun θ ↦ h (gumbelSoftmaxSeq c ρ (q θ xs.1) τ)) θ₀
        ∂stdGumbelMatMeasure n M) ∂μXS := by
  let F : Θ → (X × S) × (Fin n → Fin M → ℝ) → ℝ :=
    fun θ p ↦ h (gumbelSoftmaxSeq c ρ (q θ p.1.1) p.2)
  let F' : Θ → (X × S) × (Fin n → Fin M → ℝ) → Θ →L[ℝ] ℝ :=
    fun θ p ↦ fderiv ℝ (fun θ' ↦ F θ' p) θ
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hF_meas.and hu)
  have hlip : ∀ᵐ p ∂μXS.prod (stdGumbelMatMeasure n M),
      ∀ θ ∈ Metric.ball θ₀ ε, ‖F θ p - F θ₀ p‖ ≤ |bound p| * ‖θ - θ₀‖ := by
    filter_upwards [h_diff, h_bound] with p hp_diff hp_bound θ hθ
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (s := Metric.ball θ₀ ε) (f := fun θ' ↦ F θ' p) (f' := fun θ' ↦ F' θ' p)
      (fun y hy ↦ (hp_diff y (hball y hy).2).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy ↦ (hp_bound y (hball y hy).2).trans (le_abs_self _))
      (convex_ball θ₀ ε) (Metric.mem_ball_self hε) hθ
  have hprod := hasFDerivAt_integral_of_dominated_loc_of_lip' (F := F) (F' := F' θ₀)
    (bound := fun p ↦ |bound p|) (Metric.ball_mem_nhds θ₀ hε)
    (fun θ hθ ↦ (hball θ hθ).1) hF_int hF'_meas hlip hbound_int.norm
    (h_diff.mono fun p hp ↦ (hp θ₀ (mem_of_mem_nhds hu)).hasFDerivAt)
  have hev : (fun θ ↦ ∫ xs, (∫ τ, F θ (xs, τ) ∂stdGumbelMatMeasure n M) ∂μXS) =ᶠ[𝓝 θ₀]
      fun θ ↦ ∫ p, F θ p ∂μXS.prod (stdGumbelMatMeasure n M) := by
    filter_upwards [Metric.ball_mem_nhds θ₀ hε] with θ hθ
    have hnorm_le : ‖θ - θ₀‖ ≤ ε := (mem_ball_iff_norm.mp hθ).le
    have hsub_le : ∀ᵐ p ∂μXS.prod (stdGumbelMatMeasure n M), ‖F θ₀ p - F θ p‖ ≤ ε * |bound p| := by
      filter_upwards [hlip] with p hp; rw [norm_sub_rev]
      exact (hp θ hθ).trans (by
        rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left hnorm_le (abs_nonneg _))
    exact (integral_prod (F θ)
      (integrable_of_norm_sub_le (hball θ hθ).1 hF_int (hbound_int.norm.const_mul ε) hsub_le)).symm
  rw [hev.fderiv_eq, hprod.2.fderiv, integral_prod (F' θ₀) hprod.1]

/-! ### Concrete Non-Uniform BPSK Reparameterization Witness -/

private lemma bpskSoftmaxParam_diff_and_norm (θ : ℝ) :
    (∀ m : Fin 2, DifferentiableAt ℝ (fun t : ℝ ↦ (![t, 1 - t] : Fin 2 → ℝ) m) θ) ∧
      ∀ m : Fin 2, ‖fderiv ℝ (fun t : ℝ ↦ (![t, 1 - t] : Fin 2 → ℝ) m) θ‖ ≤ 1 := by
  have hd0 : HasFDerivAt (fun t : ℝ ↦ (![t, 1 - t] : Fin 2 → ℝ) 0)
      (ContinuousLinearMap.id ℝ ℝ) θ := hasFDerivAt_id θ
  have hd1 : HasFDerivAt (fun t : ℝ ↦ (![t, 1 - t] : Fin 2 → ℝ) 1)
      (0 - ContinuousLinearMap.id ℝ ℝ) θ := (hasFDerivAt_const (1 : ℝ) θ).sub (hasFDerivAt_id θ)
  refine ⟨Fin.forall_fin_two.mpr ⟨hd0.differentiableAt, hd1.differentiableAt⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [hd0.fderiv]; exact ContinuousLinearMap.norm_id_le
  · rw [hd1.fderiv, zero_sub, norm_neg]; exact ContinuousLinearMap.norm_id_le

/-- Concrete non-uniform BPSK (`θ₀ = 1 / 3`) witness for Gumbel-Softmax: for any `0 < ρ`, the
joint-expectation Leibniz reparameterization gradient identity holds, and as `ρ → 0⁺` the relaxed
expectation converges to `-1 / 3`. -/
theorem bpskGumbelSoftmax_reparam_witness {ρ : ℝ} (hρ : 0 < ρ) :
    let μXS : Measure (Unit × Unit) := Measure.dirac ((), ())
    let q : ℝ → Unit → Fin 1 → Fin 2 → ℝ := fun θ _ _ ↦ ![θ, 1 - θ]
    let h : (Fin 1 → ℂ) → ℝ := fun z ↦ (z 0).re
    (fderiv ℝ (fun θ ↦
        ∫ xs, (∫ τ, h (gumbelSoftmaxSeq bpskConstellation ρ (q θ xs.1) τ)
          ∂stdGumbelMatMeasure 1 2) ∂μXS) (1 / 3) =
      ∫ xs, (∫ τ, fderiv ℝ
        (fun θ ↦ h (gumbelSoftmaxSeq bpskConstellation ρ (q θ xs.1) τ)) (1 / 3)
        ∂stdGumbelMatMeasure 1 2) ∂μXS) ∧
    Tendsto
      (fun r : ℝ ↦
        ∫ τ, h (gumbelSoftmaxSeq bpskConstellation r (q (1 / 3) ()) τ) ∂stdGumbelMatMeasure 1 2)
      (𝓝[>] 0) (𝓝 (-1 / 3)) := by
  intro μXS q h
  let qVec : ℝ → Fin 2 → ℝ := fun t ↦ ![t, 1 - t]
  let u : Set ℝ := Ioo (1 / 6) (5 / 6)
  have hu : u ∈ 𝓝 (1 / 3 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hpos_u : ∀ θ ∈ u, ∀ m : Fin 2, 1 / 6 < qVec θ m :=
    fun θ ⟨h1, h2⟩ ↦ Fin.forall_fin_two.mpr ⟨h1, by dsimp [qVec]; linarith⟩
  have hsimp_val : ∀ (θ : ℝ) (τ : Fin 1 → Fin 2 → ℝ),
      h (gumbelSoftmaxSeq bpskConstellation ρ (q θ ()) τ) =
        2 * gumbelSoftmaxWeight ρ (qVec θ) (τ 0) 0 - 1 := fun θ τ ↦ by
    have hsum : gumbelSoftmaxWeight ρ (qVec θ) (τ 0) 0 +
        gumbelSoftmaxWeight ρ (qVec θ) (τ 0) 1 = 1 := by
      rw [← Fin.sum_univ_two]; exact sum_gumbelSoftmaxWeight ρ (qVec θ) (τ 0)
    have hval : h (gumbelSoftmaxSeq bpskConstellation ρ (q θ ()) τ) =
        gumbelSoftmaxWeight ρ (qVec θ) (τ 0) 0 -
          gumbelSoftmaxWeight ρ (qVec θ) (τ 0) 1 := by
      simp [h, q, qVec, gumbelSoftmaxSeq_apply, gumbelSoftmaxSymbol_def, Fin.sum_univ_two]; ring
    linarith
  have hcont_w : ∀ (θ : ℝ) (m : Fin 2),
      Continuous fun p : (Unit × Unit) × (Fin 1 → Fin 2 → ℝ) ↦
        gumbelSoftmaxWeight ρ (qVec θ) (p.2 0) m := fun θ _ ↦
    Continuous.div (by fun_prop)
      (continuous_finset_sum_aux (Finset.univ : Finset (Fin 2)) fun _ _ ↦ by fun_prop)
      fun _ ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne'
  have hF_meas : ∀ θ : ℝ, AEStronglyMeasurable
      (fun p : (Unit × Unit) × (Fin 1 → Fin 2 → ℝ) ↦
        h (gumbelSoftmaxSeq bpskConstellation ρ (q θ p.1.1) p.2))
      (μXS.prod (stdGumbelMatMeasure 1 2)) := fun θ ↦ by
    rw [show (fun p : (Unit × Unit) × (Fin 1 → Fin 2 → ℝ) ↦
        h (gumbelSoftmaxSeq bpskConstellation ρ (q θ p.1.1) p.2)) =
        fun p ↦ 2 * gumbelSoftmaxWeight ρ (qVec θ) (p.2 0) 0 - 1 from
      funext fun p ↦ hsimp_val θ p.2]
    exact ((continuous_const.mul (hcont_w θ 0)).sub continuous_const).aestronglyMeasurable
  have hF_int : Integrable
      (fun p : (Unit × Unit) × (Fin 1 → Fin 2 → ℝ) ↦
        h (gumbelSoftmaxSeq bpskConstellation ρ (q (1 / 3) p.1.1) p.2))
      (μXS.prod (stdGumbelMatMeasure 1 2)) := by
    refine Integrable.of_bound (hF_meas (1 / 3)) 1 (ae_of_all _ fun p ↦ ?_)
    rw [hsimp_val (1 / 3) p.2, Real.norm_eq_abs]
    have h0 := gumbelSoftmaxWeight_nonneg ρ (qVec (1 / 3)) (p.2 0) 0
    have h1 := gumbelSoftmaxWeight_le_one ρ (qVec (1 / 3)) (p.2 0) 0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hderiv_u : ∀ (p : (Unit × Unit) × (Fin 1 → Fin 2 → ℝ)) (θ : ℝ), θ ∈ u →
      HasFDerivAt (fun t ↦ h (gumbelSoftmaxSeq bpskConstellation ρ (q t p.1.1) p.2))
        ((2 : ℝ) • fderiv ℝ (fun t ↦ gumbelSoftmaxWeight ρ (qVec t) (p.2 0) 0) θ) θ := by
    intro p θ hθ
    have hpos : ∀ m : Fin 2, 0 < qVec θ m :=
      fun m ↦ (by norm_num : (0 : ℝ) < 1 / 6).trans (hpos_u θ hθ m)
    have hw := (differentiableAt_gumbelSoftmaxWeight (q := qVec) ρ (p.2 0) 0 hpos
      (bpskSoftmaxParam_diff_and_norm θ).1).hasFDerivAt
    exact ((hw.const_smul (2 : ℝ)).sub_const 1).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [hsimp_val t p.2])
  have hF'_cont : Continuous fun p : (Unit × Unit) × (Fin 1 → Fin 2 → ℝ) ↦
      fderiv ℝ (fun θ ↦ h (gumbelSoftmaxSeq bpskConstellation ρ (q θ p.1.1) p.2)) (1 / 3) := by
    let du : Fin 2 → ℝ →L[ℝ] ℝ := fun k ↦
      ρ⁻¹ • ((qVec (1 / 3) k)⁻¹ • fderiv ℝ (fun θ : ℝ ↦ qVec θ k) (1 / 3))
    have hpos0 : ∀ m : Fin 2, 0 < qVec (1 / 3) m :=
      Fin.forall_fin_two.mpr ⟨by norm_num [qVec], by norm_num [qVec]⟩
    have heq : (fun p : (Unit × Unit) × (Fin 1 → Fin 2 → ℝ) ↦
        fderiv ℝ (fun θ ↦ h (gumbelSoftmaxSeq bpskConstellation ρ (q θ p.1.1) p.2)) (1 / 3)) =
        fun p ↦ (2 : ℝ) • (gumbelSoftmaxWeight ρ (qVec (1 / 3)) (p.2 0) 0 •
          (du 0 - (gumbelSoftmaxWeight ρ (qVec (1 / 3)) (p.2 0) 0 • du 0 +
            gumbelSoftmaxWeight ρ (qVec (1 / 3)) (p.2 0) 1 • du 1))) := by
      ext p : 1
      rw [(hderiv_u p (1 / 3) (mem_of_mem_nhds hu)).fderiv,
        (hasFDerivAt_gumbelSoftmaxWeight (q := qVec) ρ (p.2 0) 0 hpos0
          (bpskSoftmaxParam_diff_and_norm (1 / 3)).1).fderiv,
        Fin.sum_univ_two]
    rw [heq]
    exact ((hcont_w (1 / 3) 0).smul
      (continuous_const.sub (((hcont_w (1 / 3) 0).smul continuous_const).add
        ((hcont_w (1 / 3) 1).smul continuous_const)))).const_smul (2 : ℝ)
  have hbound : ∀ (p : (Unit × Unit) × (Fin 1 → Fin 2 → ℝ)) (θ : ℝ), θ ∈ u →
      ‖fderiv ℝ (fun t ↦ h (gumbelSoftmaxSeq bpskConstellation ρ (q t p.1.1) p.2)) θ‖ ≤
        48 * ρ⁻¹ := fun p θ hθ ↦ by
    have hpos : ∀ m : Fin 2, 0 < qVec θ m :=
      fun m ↦ (by norm_num : (0 : ℝ) < 1 / 6).trans (hpos_u θ hθ m)
    rw [(hderiv_u p θ hθ).fderiv, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hb0 := norm_fderiv_gumbelSoftmaxWeight_le (q := qVec) hρ (p.2 0) 0 hpos
      (bpskSoftmaxParam_diff_and_norm θ).1
    have hinv_le : ∀ m : Fin 2, (qVec θ m)⁻¹ *
        ‖fderiv ℝ (fun t : ℝ ↦ qVec t m) θ‖ ≤ 6 := fun m ↦ by
      have hgt := hpos_u θ hθ m
      have hi : (qVec θ m)⁻¹ ≤ 6 := by
        rw [inv_le_comm₀ (hpos m) (by norm_num : (0 : ℝ) < 6)]; linarith
      exact (mul_le_of_le_one_right (inv_nonneg.mpr (hpos m).le)
        ((bpskSoftmaxParam_diff_and_norm θ).2 m)).trans hi
    have hsum_le : ∑ k : Fin 2, (qVec θ k)⁻¹ *
        ‖fderiv ℝ (fun t : ℝ ↦ qVec t k) θ‖ ≤ 12 := by
      rw [Fin.sum_univ_two]; linarith [hinv_le 0, hinv_le 1]
    have hρ_inv : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
    nlinarith
  have hreparam := fderiv_integral_gumbelSoftmaxSeq μXS bpskConstellation ρ q h
    (u := u) (bound := fun _ ↦ 48 * ρ⁻¹) hu
    (Eventually.of_forall hF_meas) hF_int hF'_cont.aestronglyMeasurable
    (ae_of_all _ fun p θ hθ ↦ (hderiv_u p θ hθ).differentiableAt)
    (ae_of_all _ fun p θ hθ ↦ hbound p θ hθ) (integrable_const _)
  refine ⟨hreparam, ?_⟩
  let qSimplex : Fin 1 → StdSimplex ℝ≥0 (Fin 2) :=
    fun _ ↦ bernoulliSimplex (1 / 3) (by norm_num) (by norm_num)
  have hweights_eq :
      (fun (i : Fin 1) (m : Fin 2) ↦ ((qSimplex i).weights m : ℝ)) = q (1 / 3) () := by
    funext _; refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · exact coe_weights_bernoulliSimplex_zero (1 / 3) (by norm_num) (by norm_num)
    · exact coe_weights_bernoulliSimplex_one (1 / 3) (by norm_num) (by norm_num)
  have hqS_pos : ∀ (i : Fin 1) (m : Fin 2), 0 < (qSimplex i).weights m := fun i m ↦ by
    rw [← NNReal.coe_pos, congr_fun (congr_fun hweights_eq i) m]
    exact (by norm_num : (0 : ℝ) < 1 / 6).trans (hpos_u (1 / 3) (mem_of_mem_nhds hu) m)
  have hh_cont : Continuous h := Complex.continuous_re.comp (continuous_apply 0)
  have htend := tendsto_integral_gumbelSoftmaxSeq_nhdsGT_zero bpskConstellation qSimplex hqS_pos
    hh_cont
  rw [hweights_eq] at htend
  have hint_lim : ∫ z, h z ∂encoderModulatorMeasure bpskConstellation qSimplex = -1 / 3 := by
    change ∫ z, Complex.re (z 0) ∂encoderModulatorMeasure bpskConstellation qSimplex = _
    rw [← integral_map (measurable_pi_apply 0).aemeasurable
        Complex.continuous_re.aestronglyMeasurable,
      map_eval_encoderModulatorMeasure, symbolModulatorMeasure_def,
      integral_map (measurable_of_finite bpskConstellation).aemeasurable
        Complex.continuous_re.aestronglyMeasurable,
      integral_categoricalMeasure, Fin.sum_univ_two]
    have hw0 := congr_fun (congr_fun hweights_eq 0) 0
    have hw1 := congr_fun (congr_fun hweights_eq 0) 1
    simp only [hw0, hw1, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      bpskConstellation_zero, bpskConstellation_one, Complex.one_re, Complex.neg_re, smul_eq_mul]
    norm_num
  rwa [hint_lim] at htend

end Papers.arxiv_2310_06690
