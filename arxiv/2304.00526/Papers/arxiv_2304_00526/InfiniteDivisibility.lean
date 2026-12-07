module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "Stable Densities, Fractional Integrals and the Mittag-Leffler Function",
arXiv:2304.00526v3 (2023), https://arxiv.org/abs/2304.00526v3. Original paper copyright (c) 2023
Nomvelo Karabo Sibisi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
public import PaperLib.Probability.LevyProcess.InfinitelyDivisible
public import Papers.arxiv_2304_00526.FractionalStable
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2304_00526.LaplaceUniqueness
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Exponential.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic
import TauCeti.Analysis.CompletelyMonotone.Limits
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Infinitely Divisible Distributions on the Nonnegative Half-Line

This module formalizes Section 6 (Infinitely Divisible Distributions) of Nomvelo Karabo Sibisi,
*Stable Densities, Fractional Integrals and the Mittag-Leffler Function* (`arXiv:2304.00526v3`),
stated directly on the canonical carriers `ProbabilityTheory.IsInfinitelyDivisible`,
`MeasureTheory.Measure.convolutionPower`, and `MeasureTheory.halfLineConv`. It establishes the
Bernstein / Lévy–Khintchine infinite divisibility equivalence on $\mathbb{R}_{\ge 0}$, the
Laplace-derivative and half-line convolution characterization
$x f(x \mid t) = t \{\rho \star f(\cdot \mid t)\}(x)$ for infinitely divisible densities on
$(0, \infty)$, infinite divisibility of `oneSidedStableMeasure α t` ($0 < \alpha \le 1$, $t > 0$),
and the specialization to the one-sided $\alpha$-stable density ($0 < \alpha < 1$) with Bernstein
exponent $\psi_\alpha(s) = s^\alpha$ and Lévy-derivative density
$\rho_\alpha(x) = \alpha x^{-\alpha} / \Gamma(1 - \alpha)$.

## Main declarations

- **Bernstein / Lévy–Khintchine infinite divisibility on $\mathbb{R}_{\ge 0}$**:
  `bernsteinSubordinatorMeasure`, `isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_bernstein`,
  `representsLaplace_bernsteinSubordinatorMeasure`,
  `isProbabilityMeasure_bernsteinSubordinatorMeasure`, `bernsteinSubordinatorMeasure_add`,
  `representsLaplace_convolutionPower`, `bernsteinSubordinatorMeasure_root_pow`,
  `isInfinitelyDivisible_bernsteinSubordinatorMeasure`,
  `isBernsteinFunction_neg_log_laplaceTransform_of_infDiv`, and
  `isInfinitelyDivisible_nnreal_iff_exists_bernstein`.
- **Laplace-derivative and half-line convolution characterization**:
  `integrableOn_exp_neg_mul_halfLineConv`, `laplace_halfLineConv`, `hasDerivAt_laplace_infDiv`,
  `neg_deriv_laplace_eq_mul_of_infDiv`, and `self_mul_eq_halfLineConv_of_laplace` (stated on
  canonical `MeasureTheory.halfLineConv`).
- **Specialization to the one-sided $\alpha$-stable law and density**:
  `isBernsteinFunction_rpow_of_mem_Ioc`,
  `toNNRealMeasure_oneSidedStableMeasure_eq_bernsteinSubordinatorMeasure`,
  `isInfinitelyDivisible_toNNRealMeasure_oneSidedStableMeasure`,
  `isInfinitelyDivisible_oneSidedStableMeasure`, `stableLevyDerivDensity`,
  `laplace_stableLevyDerivDensity`, `halfLineConv_stableLevyDerivDensity`, and
  `mul_oneSidedStableDensity_eq_of_infDiv`.

## Source correspondence

* `MittagLeffler-RL.tex`:
  - `\label{sec:ID}`: Bernstein / Lévy–Khintchine subordinator semigroup, $n$-th convolution
    roots, infinite-divisibility iff characterization on $\mathbb{R}_{\ge 0}$, and infinite
    divisibility of the one-sided stable distribution (`bernsteinSubordinatorMeasure`,
    `representsLaplace_bernsteinSubordinatorMeasure`,
    `isProbabilityMeasure_bernsteinSubordinatorMeasure`, `bernsteinSubordinatorMeasure_add`,
    `representsLaplace_convolutionPower`, `bernsteinSubordinatorMeasure_root_pow`,
    `isInfinitelyDivisible_bernsteinSubordinatorMeasure`,
    `isInfinitelyDivisible_nnreal_iff_exists_bernstein`,
    `isInfinitelyDivisible_toNNRealMeasure_oneSidedStableMeasure`,
    `isInfinitelyDivisible_oneSidedStableMeasure`).
  - `\label{eq:IDLaplace}`: logarithmic derivative identity
    $-\widetilde{f}'(s \mid t) / \widetilde{f}(s \mid t) = t \psi'(s) = t \widetilde{\rho}(s)$
    (`hasDerivAt_laplace_infDiv`, `neg_deriv_laplace_eq_mul_of_infDiv`).
  - `\label{eq:IDConv}`: half-line convolution equation
    $x f(x \mid t) = t \{\rho \star f(\cdot \mid t)\}(x)$
    (`integrableOn_exp_neg_mul_halfLineConv`, `laplace_halfLineConv`,
    `self_mul_eq_halfLineConv_of_laplace`).
  - `\label{eq:RLstable3par1}`: specialization to the one-sided $\alpha$-stable density
    $f_\alpha(x \mid t)$ with $\psi_\alpha(s) = s^\alpha$ and
    $\rho_\alpha(x) = \alpha x^{-\alpha} / \Gamma(1 - \alpha)$ (`stableLevyDerivDensity`,
    `isBernsteinFunction_rpow_of_mem_Ioc`, `laplace_stableLevyDerivDensity`,
    `halfLineConv_stableLevyDerivDensity`, `mul_oneSidedStableDensity_eq_of_infDiv`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_00526

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Convolution ENNReal NNReal Real

/-! ### 1. Bernstein / Lévy–Khintchine Infinite Divisibility on $\mathbb{R}_{\ge 0}$ -/

/-- Canonical representing measure on $\mathbb{R}_{\ge 0}$ of the Laplace transform
$s \mapsto \exp(-t \psi(s))$ associated with a Bernstein function $\psi$ at scale $t \ge 0$. -/
noncomputable def bernsteinSubordinatorMeasure (ψ : ℝ → ℝ) (t : ℝ) : Measure ℝ≥0 :=
  TauCeti.bernsteinMeasure (fun s ↦ Real.exp (-(t * ψ s)))

/-- Definitional unfolding of `bernsteinSubordinatorMeasure`. -/
lemma bernsteinSubordinatorMeasure_def (ψ : ℝ → ℝ) (t : ℝ) :
    bernsteinSubordinatorMeasure ψ t =
      TauCeti.bernsteinMeasure (fun s ↦ Real.exp (-(t * ψ s))) := rfl

/-- `bernsteinSubordinatorMeasure ψ t` is a finite measure on $\mathbb{R}_{\ge 0}$. -/
instance isFiniteMeasure_bernsteinSubordinatorMeasure (ψ : ℝ → ℝ) (t : ℝ) :
    IsFiniteMeasure (bernsteinSubordinatorMeasure ψ t) := by
  rw [bernsteinSubordinatorMeasure_def]; infer_instance

/-- For any Bernstein function $\psi$ and $t \ge 0$, the Laplace-exponent function
$s \mapsto \exp(-t \psi(s))$ is continuous on $[0, \infty)$ and completely monotone on
$(0, \infty)$. -/
theorem isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_bernstein {ψ : ℝ → ℝ}
    (hψ : TauCeti.IsBernsteinFunction ψ) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun s ↦ Real.exp (-(t * ψ s))) := by
  have heq : (fun s : ℝ ↦ Real.exp (-(t * ψ s))) = fun s : ℝ ↦ Real.exp (-t * ψ s) := by
    ext s; rw [neg_mul]
  rw [heq]
  exact hψ.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul ht

/-- For a Bernstein function $\psi$ and $t \ge 0$, `bernsteinSubordinatorMeasure ψ t` represents
$s \mapsto \exp(-t \psi(s))$ via its Laplace transform on $[0, \infty)$. -/
theorem representsLaplace_bernsteinSubordinatorMeasure {ψ : ℝ → ℝ}
    (hψ : TauCeti.IsBernsteinFunction ψ) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.RepresentsLaplace (bernsteinSubordinatorMeasure ψ t)
      (fun s ↦ Real.exp (-(t * ψ s))) := by
  rw [bernsteinSubordinatorMeasure_def]
  exact TauCeti.representsLaplace_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_bernstein hψ ht)

/-- When $\psi(0) = 0$ (no killing), `bernsteinSubordinatorMeasure ψ t` is a probability measure
on $\mathbb{R}_{\ge 0}$ for every $t \ge 0$. -/
theorem isProbabilityMeasure_bernsteinSubordinatorMeasure {ψ : ℝ → ℝ}
    (hψ : TauCeti.IsBernsteinFunction ψ) (hψ0 : ψ 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (bernsteinSubordinatorMeasure ψ t) := by
  rw [bernsteinSubordinatorMeasure_def]
  exact TauCeti.isProbabilityMeasure_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_bernstein hψ ht) (by simp [hψ0])

/-- Convolution semigroup law for Bernstein subordinator measures: for $t_1, t_2 \ge 0$,
`bernsteinSubordinatorMeasure ψ (t₁ + t₂)` is the additive convolution of the measures at $t_1$
and $t_2$. -/
theorem bernsteinSubordinatorMeasure_add {ψ : ℝ → ℝ} (hψ : TauCeti.IsBernsteinFunction ψ)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    bernsteinSubordinatorMeasure ψ (t₁ + t₂) =
      bernsteinSubordinatorMeasure ψ t₁ ∗ bernsteinSubordinatorMeasure ψ t₂ := by
  rw [bernsteinSubordinatorMeasure_def, bernsteinSubordinatorMeasure_def,
    bernsteinSubordinatorMeasure_def,
    ← TauCeti.bernsteinMeasure_mul
      (isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_bernstein hψ ht₁)
      (isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_bernstein hψ ht₂)]
  congr 1; ext s; simp only [Pi.mul_apply]; rw [← Real.exp_add]; congr 1; ring

/-- If $\mu$ represents $f$ by its Laplace transform on $[0, \infty)$, then the $n$-fold
convolution power `μ.convolutionPower n` represents $s \mapsto f(s)^n$ on $[0, \infty)$. -/
theorem representsLaplace_convolutionPower {μ : Measure ℝ≥0} {f : ℝ → ℝ}
    (hμ : TauCeti.RepresentsLaplace μ f) (n : ℕ) :
    TauCeti.RepresentsLaplace (μ.convolutionPower n) (fun s ↦ f s ^ n) := by
  induction n with
  | zero => simpa [Measure.convolutionPower_zero] using TauCeti.representsLaplace_dirac 0
  | succ k ih =>
    rw [Measure.convolutionPower_succ]
    exact (ih.conv hμ).congr fun s _ ↦ by simp [Pi.mul_apply, pow_succ]

/-- Infinite divisibility root identity for Bernstein subordinator measures: for every $t \ge 0$
and $n \ge 1$, `bernsteinSubordinatorMeasure ψ t` is the $n$-fold convolution power of
`bernsteinSubordinatorMeasure ψ (t / n)`. -/
theorem bernsteinSubordinatorMeasure_root_pow {ψ : ℝ → ℝ} (hψ : TauCeti.IsBernsteinFunction ψ)
    {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    (bernsteinSubordinatorMeasure ψ (t / n)).convolutionPower n =
      bernsteinSubordinatorMeasure ψ t := by
  have htn : 0 ≤ t / n := div_nonneg ht (Nat.cast_nonneg n)
  have hrep := representsLaplace_convolutionPower
    (representsLaplace_bernsteinSubordinatorMeasure hψ htn) n
  have hpow : TauCeti.RepresentsLaplace
      ((bernsteinSubordinatorMeasure ψ (t / n)).convolutionPower n)
      (fun s ↦ Real.exp (-(t * ψ s))) := by
    refine hrep.congr fun s _ ↦ ?_
    dsimp only; rw [← Real.exp_nat_mul]; congr 1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_ne]
  exact (TauCeti.eq_bernsteinMeasure _ hpow).trans (bernsteinSubordinatorMeasure_def ψ t).symm

/-- Every `bernsteinSubordinatorMeasure ψ t` with Bernstein exponent $\psi$ satisfying
$\psi(0) = 0$ and scale $t \ge 0$ is infinitely divisible
(`ProbabilityTheory.IsInfinitelyDivisible`) on $\mathbb{R}_{\ge 0}$. -/
theorem isInfinitelyDivisible_bernsteinSubordinatorMeasure {ψ : ℝ → ℝ}
    (hψ : TauCeti.IsBernsteinFunction ψ) (hψ0 : ψ 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    IsInfinitelyDivisible (bernsteinSubordinatorMeasure ψ t) :=
  ⟨isProbabilityMeasure_bernsteinSubordinatorMeasure hψ hψ0 ht, fun n hn ↦
    ⟨bernsteinSubordinatorMeasure ψ (t / n),
      isProbabilityMeasure_bernsteinSubordinatorMeasure hψ hψ0
        (div_nonneg ht (Nat.cast_nonneg n)),
      bernsteinSubordinatorMeasure_root_pow hψ ht hn⟩⟩

private lemma laplaceTransform_pos_of_isProbabilityMeasure (μ : Measure ℝ≥0)
    [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 ≤ s) :
    0 < TauCeti.laplaceTransform μ s := by
  by_contra hle
  have h0 : TauCeti.laplaceTransform μ s = 0 :=
    le_antisymm (not_lt.mp hle) (TauCeti.laplaceTransform_nonneg μ s)
  rw [TauCeti.laplaceTransform_apply] at h0
  have hint : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(s * (p : ℝ)))) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs p.coe_nonneg))
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun p : ℝ≥0 ↦ (Real.exp_pos (-(s * (p : ℝ)))).le) hint).mp h0
  obtain ⟨p, hp⟩ := hae.exists
  exact (Real.exp_pos (-(s * (p : ℝ)))).ne' hp

/-- If $\mu$ is an infinitely divisible probability measure on $\mathbb{R}_{\ge 0}$, then its
negative log-Laplace exponent $\psi(s) = -\log(\mathcal{L}\mu(s))$ is a Bernstein function on
$[0, \infty)$ with $\psi(0) = 0$. -/
theorem isBernsteinFunction_neg_log_laplaceTransform_of_infDiv {μ : Measure ℝ≥0}
    (hμ : IsInfinitelyDivisible μ) :
    TauCeti.IsBernsteinFunction (fun s : ℝ ↦ -Real.log (TauCeti.laplaceTransform μ s)) ∧
      -Real.log (TauCeti.laplaceTransform μ 0) = 0 := by
  let _ := hμ.isProbabilityMeasure
  let L : ℝ → ℝ := TauCeti.laplaceTransform μ
  let ψ : ℝ → ℝ := fun s ↦ -Real.log (L s)
  have hL_pos : ∀ s ≥ 0, 0 < L s := fun s hs ↦ laplaceTransform_pos_of_isProbabilityMeasure μ hs
  have hL0 : L 0 = 1 := by simp [L, TauCeti.laplaceTransform_zero]
  have hψ0 : ψ 0 = 0 := by simp [ψ, hL0]
  have hL_le_one : ∀ s ≥ 0, L s ≤ 1 := fun s hs ↦ by
    simpa [L, hL0] using
      (TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform μ).le_apply_zero hs
  have hψ_nn : ∀ s ≥ 0, 0 ≤ ψ s := fun s hs ↦
    neg_nonneg.mpr (Real.log_nonpos (hL_pos s hs).le (hL_le_one s hs))
  have hψ_cont0 : ContinuousWithinAt ψ (Ici (0 : ℝ)) 0 :=
    (Real.continuousAt_log (hL_pos 0 le_rfl).ne').comp_continuousWithinAt
      ((TauCeti.continuousOn_Ici_laplaceTransform μ) 0 (mem_Ici.mpr le_rfl)) |>.neg
  have hrat_cm : ∀ p q : ℕ, 0 < q →
      TauCeti.IsCompletelyMonotoneOnIoi (fun s ↦ Real.exp (-((p : ℝ) / q * ψ s))) := by
    intro p q hq
    obtain ⟨ν, hν_prob, hν_eq⟩ : ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧
        ∀ s ≥ 0, TauCeti.laplaceTransform ν s = L s ^ ((1 : ℝ) / q) := by
      obtain ⟨ν, hν_prob, hν_pow⟩ := hμ.exists_root hq
      let _ := hν_prob
      refine ⟨ν, hν_prob, fun s hs ↦ ?_⟩
      have hrep : TauCeti.RepresentsLaplace ν (TauCeti.laplaceTransform ν) :=
        TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun _ _ ↦ rfl⟩
      have hrep_q := representsLaplace_convolutionPower hrep q
      rw [hν_pow] at hrep_q
      have hpow_eq : (TauCeti.laplaceTransform ν s) ^ q = L s := hrep_q.eq_laplaceTransform hs
      have hν_nn : 0 ≤ TauCeti.laplaceTransform ν s := TauCeti.laplaceTransform_nonneg ν s
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      calc TauCeti.laplaceTransform ν s
          = ((TauCeti.laplaceTransform ν s) ^ (q : ℝ)) ^ ((1 : ℝ) / q) := by
            rw [← Real.rpow_mul hν_nn, mul_one_div_cancel hq_ne, Real.rpow_one]
        _ = L s ^ ((1 : ℝ) / q) := by rw [Real.rpow_natCast, hpow_eq]
    let _ := hν_prob
    have hrep_p := representsLaplace_convolutionPower
      (TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun _ _ ↦ rfl⟩ :
        TauCeti.RepresentsLaplace ν (TauCeti.laplaceTransform ν)) p
    refine hrep_p.isContinuousCompletelyMonotoneOnIoi.isCompletelyMonotoneOnIoi.congr ?_
    intro s (hs : 0 < s)
    dsimp only [ψ]
    rw [hν_eq s hs.le, ← Real.rpow_natCast, ← Real.rpow_mul (hL_pos s hs.le).le,
      Real.rpow_def_of_pos (hL_pos s hs.le)]
    congr 1; ring
  have hreal_cm : ∀ x : ℝ, 0 < x →
      TauCeti.IsCompletelyMonotoneOnIoi (fun s ↦ Real.exp (-x * ψ s)) := by
    intro x hx
    let F : ℕ → ℝ → ℝ := fun n s ↦
      Real.exp (-((Nat.floor (x * ((n + 1 : ℕ) : ℝ)) : ℝ) / ((n + 1 : ℕ) : ℝ) * ψ s))
    have hF : ∀ᶠ n in atTop, TauCeti.IsCompletelyMonotoneOnIoi (F n) :=
      Filter.Eventually.of_forall fun n ↦ hrat_cm (Nat.floor (x * ((n + 1 : ℕ) : ℝ))) (n + 1)
        (Nat.succ_pos n)
    refine TauCeti.isCompletelyMonotoneOnIoi_of_tendsto hF fun s _ ↦ ?_
    have hratio : Tendsto
        (fun n : ℕ ↦ (Nat.floor (x * ((n + 1 : ℕ) : ℝ)) : ℝ) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ x - 1 / ((n + 1 : ℕ) : ℝ)) (h := fun _ : ℕ ↦ x)
        ?_ tendsto_const_nhds ?_ ?_
      · simpa [Nat.cast_add, Nat.cast_one] using tendsto_const_nhds.sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · exact Filter.Eventually.of_forall fun n ↦ by
          have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
          linarith [Nat.lt_floor_add_one (x * ((n + 1 : ℕ) : ℝ))]
      · exact Filter.Eventually.of_forall fun n ↦ by
          have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_iff₀ hn]; exact Nat.floor_le (by positivity)
    have harg : Tendsto
        (fun n : ℕ ↦ -((Nat.floor (x * ((n + 1 : ℕ) : ℝ)) : ℝ) / ((n + 1 : ℕ) : ℝ) * ψ s))
        atTop (𝓝 (-x * ψ s)) := by simpa [neg_mul] using (hratio.mul_const (ψ s)).neg
    exact Real.continuous_exp.continuousAt.tendsto.comp harg
  exact ⟨TauCeti.isBernsteinFunction_of_forall_isCompletelyMonotoneOnIoi_exp_neg_mul
    hψ_cont0 hψ_nn hreal_cm, hψ0⟩

/-- **Bernstein–Feller characterization of infinitely divisible probability laws on
$\mathbb{R}_{\ge 0}$**: a measure $\mu$ on $\mathbb{R}_{\ge 0}$ satisfies
`ProbabilityTheory.IsInfinitelyDivisible μ` if and only if there exists a Bernstein function $\psi$
with $\psi(0) = 0$ such that $\mu$ represents $s \mapsto \exp(-\psi(s))$ via its Laplace transform
on $[0, \infty)$ (equivalently, $\mu = \mathrm{bernsteinSubordinatorMeasure}\,\psi\,1$). -/
theorem isInfinitelyDivisible_nnreal_iff_exists_bernstein {μ : Measure ℝ≥0} :
    IsInfinitelyDivisible μ ↔
      ∃ ψ : ℝ → ℝ, TauCeti.IsBernsteinFunction ψ ∧ ψ 0 = 0 ∧
        TauCeti.RepresentsLaplace μ (fun s ↦ Real.exp (-ψ s)) := by
  constructor
  · intro hμ
    let _ := hμ.isProbabilityMeasure
    obtain ⟨hψ, hψ0⟩ := isBernsteinFunction_neg_log_laplaceTransform_of_infDiv hμ
    refine ⟨fun s ↦ -Real.log (TauCeti.laplaceTransform μ s), hψ, hψ0, ?_⟩
    rw [TauCeti.representsLaplace_iff]
    exact ⟨inferInstance, fun s hs ↦ by
      rw [neg_neg, Real.exp_log (laplaceTransform_pos_of_isProbabilityMeasure μ hs)]⟩
  · rintro ⟨ψ, hψ, hψ0, hrep⟩
    have hrep1 : TauCeti.RepresentsLaplace (bernsteinSubordinatorMeasure ψ 1)
        (fun s ↦ Real.exp (-ψ s)) :=
      (representsLaplace_bernsteinSubordinatorMeasure hψ zero_le_one).congr fun s _ ↦ by simp
    rw [hrep.unique hrep1]
    exact isInfinitelyDivisible_bernsteinSubordinatorMeasure hψ hψ0 zero_le_one

/-! ### 2. Laplace-Derivative and Half-Line Convolution Characterization -/

private lemma halfLineConv_eq_setIntegral_Ioo (g h : ℝ → ℝ) (x : ℝ) :
    halfLineConv g h x = ∫ y in Ioo (0 : ℝ) x, g y * h (x - y) := by
  rw [halfLineConv_eq_setIntegral_Ioc, integral_Ioc_eq_integral_Ioo]

private lemma halfLineConv_eq_setIntegral_Ioo_sub (g h : ℝ → ℝ) (x : ℝ) :
    halfLineConv g h x = ∫ u in Ioo (0 : ℝ) x, g (x - u) * h u := by
  rw [halfLineConv_comm, halfLineConv_eq_setIntegral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ mul_comm (h u) (g (x - u))

private lemma halfLineConv_nonneg_of_pos {g h : ℝ → ℝ} (hg : ∀ x > 0, 0 ≤ g x)
    (hh : ∀ x > 0, 0 ≤ h x) (x : ℝ) :
    0 ≤ halfLineConv g h x := by
  rw [halfLineConv_eq_setIntegral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun y hy ↦
    mul_nonneg (hg y hy.1) (hh (x - y) (sub_pos.mpr hy.2))

private lemma halfLineConv_indicator_Ioi_exp_neg_mul (g h : ℝ → ℝ) (s x : ℝ) :
    halfLineConv
        ((Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp (-(s * y)) * g y))
        ((Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp (-(s * y)) * h y)) x =
      Real.exp (-(s * x)) * halfLineConv g h x := by
  rw [halfLineConv_eq_setIntegral_Ioo, halfLineConv_eq_setIntegral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  rw [indicator_of_mem (mem_Ioi.mpr hy.1), indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr hy.2))]
  calc (Real.exp (-(s * y)) * g y) * (Real.exp (-(s * (x - y))) * h (x - y))
      = (Real.exp (-(s * y)) * Real.exp (-(s * (x - y)))) * (g y * h (x - y)) := by ring
    _ = Real.exp (-(s * x)) * (g y * h (x - y)) := by rw [← Real.exp_add]; congr 2; ring

private lemma integrableOn_and_laplace_halfLineConv {g h : ℝ → ℝ} {s : ℝ}
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_nn : ∀ x > 0, 0 ≤ g x) (hh_nn : ∀ x > 0, 0 ≤ h x)
    (hg_int : IntegrableOn (fun x ↦ Real.exp (-(s * x)) * g x) (Ioi (0 : ℝ)) volume)
    (hh_int : IntegrableOn (fun x ↦ Real.exp (-(s * x)) * h x) (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun x ↦ Real.exp (-(s * x)) * halfLineConv g h x) (Ioi (0 : ℝ)) volume ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * halfLineConv g h x =
        (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * g x) *
          (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * h x) := by
  let G : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp (-(s * y)) * g y)
  let H : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp (-(s * y)) * h y)
  have hG_meas : Measurable G :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      hg_meas).indicator measurableSet_Ioi
  have hH_meas : Measurable H :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      hh_meas).indicator measurableSet_Ioi
  have hG_nn : ∀ y ≥ 0, 0 ≤ G y := fun y _ ↦
    indicator_nonneg (fun u hu ↦ mul_nonneg (Real.exp_pos _).le (hg_nn u hu)) y
  have hH_nn : ∀ y ≥ 0, 0 ≤ H y := fun y _ ↦
    indicator_nonneg (fun u hu ↦ mul_nonneg (Real.exp_pos _).le (hh_nn u hu)) y
  have hG_int : IntegrableOn G (Ici (0 : ℝ)) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (hg_int.congr_fun (fun x hx ↦ by simp [G, indicator_of_mem hx]) measurableSet_Ioi)
  have hH_int : IntegrableOn H (Ici (0 : ℝ)) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (hh_int.congr_fun (fun x hx ↦ by simp [H, indicator_of_mem hx]) measurableSet_Ioi)
  have hconv_eq : halfLineConv G H = fun x ↦ Real.exp (-(s * x)) * halfLineConv g h x :=
    funext (halfLineConv_indicator_Ioi_exp_neg_mul g h s)
  have hconv_int_Ici := integrableOn_halfLineConv_Ici hG_meas hH_meas hG_nn hH_nn hG_int hH_int
  have hconv_set := setIntegral_Ici_halfLineConv hG_meas hH_meas hG_nn hH_nn hG_int hH_int
  rw [hconv_eq, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
    integral_Ici_eq_integral_Ioi] at hconv_set
  rw [hconv_eq] at hconv_int_Ici
  refine ⟨hconv_int_Ici.mono_set Ioi_subset_Ici_self, hconv_set.trans ?_⟩
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ indicator_of_mem hx _
  · exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ indicator_of_mem hx _

/-- Exponential integrability on $(0, \infty)$ is preserved under `MeasureTheory.halfLineConv` for
nonnegative measurable functions. -/
theorem integrableOn_exp_neg_mul_halfLineConv {g h : ℝ → ℝ} {s : ℝ}
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_nn : ∀ x > 0, 0 ≤ g x) (hh_nn : ∀ x > 0, 0 ≤ h x)
    (hg_int : IntegrableOn (fun x ↦ Real.exp (-(s * x)) * g x) (Ioi (0 : ℝ)) volume)
    (hh_int : IntegrableOn (fun x ↦ Real.exp (-(s * x)) * h x) (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun x ↦ Real.exp (-(s * x)) * halfLineConv g h x) (Ioi (0 : ℝ)) volume :=
  (integrableOn_and_laplace_halfLineConv hg_meas hh_meas hg_nn hh_nn hg_int hh_int).1

/-- Convolution theorem for the unilateral Laplace transform on $(0, \infty)$: the Laplace
transform of `MeasureTheory.halfLineConv g h` is the product of the Laplace transforms of `g` and
`h`. -/
theorem laplace_halfLineConv {g h : ℝ → ℝ} {s : ℝ}
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_nn : ∀ x > 0, 0 ≤ g x) (hh_nn : ∀ x > 0, 0 ≤ h x)
    (hg_int : IntegrableOn (fun x ↦ Real.exp (-(s * x)) * g x) (Ioi (0 : ℝ)) volume)
    (hh_int : IntegrableOn (fun x ↦ Real.exp (-(s * x)) * h x) (Ioi (0 : ℝ)) volume) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * halfLineConv g h x =
      (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * g x) *
        (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * h x) :=
  (integrableOn_and_laplace_halfLineConv hg_meas hh_meas hg_nn hh_nn hg_int hh_int).2

/-- Differentiation of the unilateral Laplace transform $\widetilde{f}(s \mid t) = e^{-t\psi(s)}$
at $s > 0$ when $\psi$ has derivative $\psi'(s)$ at $s$. -/
theorem hasDerivAt_laplace_infDiv {f ψ ψ' : ℝ → ℝ} {t s : ℝ} (hs : 0 < s)
    (hlap : ∀ u > 0, ∫ x in Ioi (0 : ℝ), Real.exp (-(u * x)) * f x = Real.exp (-(t * ψ u)))
    (hψ : HasDerivAt ψ (ψ' s) s) :
    HasDerivAt (fun u ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(u * x)) * f x)
      (-(t * ψ' s * Real.exp (-(t * ψ s)))) s := by
  have hcongr : (fun u : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(u * x)) * f x) =ᶠ[𝓝 s]
      fun u : ℝ ↦ Real.exp (-(t * ψ u)) := by
    filter_upwards [Ioi_mem_nhds hs] with u (hu : 0 < u) using hlap u hu
  have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-(t * ψ u)))
      (Real.exp (-(t * ψ s)) * -(t * ψ' s)) s := ((hψ.const_mul t).neg).exp
  exact (hd.congr_of_eventuallyEq hcongr).congr_deriv (by ring)

/-- Logarithmic-derivative and product-derivative relations for the Laplace transform of an
infinitely divisible density with $\widetilde{f}(s \mid t) = e^{-t\psi(s)}$ and
$\psi'(s) = \widetilde{\rho}(s)$. -/
theorem neg_deriv_laplace_eq_mul_of_infDiv {f ψ ψ' ρ : ℝ → ℝ} {t s : ℝ} (hs : 0 < s)
    (hlap : ∀ u > 0, ∫ x in Ioi (0 : ℝ), Real.exp (-(u * x)) * f x = Real.exp (-(t * ψ u)))
    (hψ : HasDerivAt ψ (ψ' s) s)
    (hρ : ψ' s = ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * ρ x) :
    -(deriv (fun u ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(u * x)) * f x) s) =
      t * (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * ρ x) *
        (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * f x) ∧
    -(deriv (fun u ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(u * x)) * f x) s) /
      (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * f x) = t * ψ' s := by
  have hneg : -(deriv (fun u ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(u * x)) * f x) s) =
      t * ψ' s * Real.exp (-(t * ψ s)) := by
    rw [(hasDerivAt_laplace_infDiv hs hlap hψ).deriv, neg_neg]
  exact ⟨by rw [hneg, hlap s hs, ← hρ],
    by rw [hneg, hlap s hs, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']⟩

/-- Convolution equation $x f(x) = t (\rho \star f)(x)$ on $(0, \infty)$ for an infinitely
divisible density $f$ with Laplace transform $e^{-t\psi(s)}$ and Lévy-derivative density $\rho$
satisfying $\widetilde{\rho}(s) = \psi'(s)$. -/
theorem self_mul_eq_halfLineConv_of_laplace {f ψ ρ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hψ : DifferentiableOn ℝ ψ (Ioi (0 : ℝ)))
    (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hf_int : ∀ s > 0, IntegrableOn (fun x ↦ Real.exp (-(s * x)) * f x) (Ioi (0 : ℝ)) volume)
    (hlap : ∀ s > 0, ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * f x = Real.exp (-(t * ψ s)))
    (hρ_meas : Measurable ρ)
    (hρ_nn : ∀ x > 0, 0 ≤ ρ x)
    (hρ_lap : ∀ s > 0, IntegrableOn (fun x ↦ Real.exp (-(s * x)) * ρ x) (Ioi (0 : ℝ)) volume ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * ρ x = deriv ψ s)
    (hf_cont : ContinuousOn f (Ioi (0 : ℝ)))
    (hconv_cont : ContinuousOn (halfLineConv ρ f) (Ioi (0 : ℝ))) :
    ∀ x > 0, x * f x = t * halfLineConv ρ f x := by
  let f₀ : ℝ → ℝ := Set.piecewise (Ioi (0 : ℝ)) f (fun _ ↦ 0)
  have hf₀_meas : Measurable f₀ :=
    hf_cont.measurable_piecewise continuous_zero.continuousOn measurableSet_Ioi
  have hf₀_nn : ∀ x > 0, 0 ≤ f₀ x := fun x hx ↦ by simp [f₀, mem_Ioi.mpr hx, hf_nn x hx]
  have hf₀_int : ∀ s > 0, IntegrableOn (fun x ↦ Real.exp (-(s * x)) * f₀ x) (Ioi (0 : ℝ)) volume :=
    fun s hs ↦ (hf_int s hs).congr_fun (fun x hx ↦ by simp [f₀, hx]) measurableSet_Ioi
  have hconv_eq : ∀ x : ℝ, halfLineConv ρ f₀ x = halfLineConv ρ f x := fun x ↦ by
    rw [halfLineConv_eq_setIntegral_Ioo_sub, halfLineConv_eq_setIntegral_Ioo_sub]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by simp [f₀, mem_Ioi.mpr hu.1]
  have hint_l :
      IntegrableOn (fun x ↦ Real.exp (-(1 * x)) * (x * f x)) (Ioi (0 : ℝ)) volume :=
    (hasDerivAt_laplace_of_nonneg hf_nn hf_int one_pos).1
  have hint_r :
      IntegrableOn (fun x ↦ Real.exp (-(1 * x)) * (t * halfLineConv ρ f x))
        (Ioi (0 : ℝ)) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_halfLineConv hρ_meas hf₀_meas hρ_nn hf₀_nn
      (hρ_lap 1 one_pos).1 (hf₀_int 1 one_pos)).const_mul t)
      (fun x _ ↦ by rw [hconv_eq x]; ring) measurableSet_Ioi
  have hlap_eq : ∀ s ≥ (1 : ℝ),
      ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (x * f x) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (t * halfLineConv ρ f x) := by
    intro s hs
    have hs_pos : 0 < s := by linarith
    have hd₁ := hasDerivAt_laplace_of_nonneg hf_nn hf_int hs_pos
    have hψ_at : HasDerivAt ψ (deriv ψ s) s :=
      (hψ.differentiableAt (isOpen_Ioi.mem_nhds hs_pos)).hasDerivAt
    have hd₂ := hasDerivAt_laplace_infDiv (ψ' := deriv ψ) hs_pos hlap hψ_at
    have hlhs : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (x * f x) =
        t * deriv ψ s * Real.exp (-(t * ψ s)) := neg_injective (hd₁.2.unique hd₂)
    have hconv_lap := laplace_halfLineConv hρ_meas hf₀_meas hρ_nn hf₀_nn
      (hρ_lap s hs_pos).1 (hf₀_int s hs_pos)
    have hf₀_lap : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * f₀ x = Real.exp (-(t * ψ s)) := by
      rw [← hlap s hs_pos]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [f₀, hx]
    have hpull : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (t * halfLineConv ρ f x) =
        t * ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * halfLineConv ρ f₀ x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [hconv_eq x]; ring
    rw [hlhs, hpull, hconv_lap, (hρ_lap s hs_pos).2, hf₀_lap, mul_assoc]
  have heq_on := eqOn_Ioi_of_laplace_eq_of_nonneg
    (continuousOn_id.mul hf_cont) (continuousOn_const.mul hconv_cont)
    (fun x hx ↦ mul_nonneg (mem_Ioi.mp hx).le (hf_nn x hx))
    (fun x _ ↦ mul_nonneg ht (halfLineConv_nonneg_of_pos hρ_nn hf_nn x))
    hint_l hint_r hlap_eq
  exact fun x hx ↦ heq_on hx

/-! ### 3. Specialization to the One-Sided $\alpha$-Stable Law and Density -/

/-- For $0 < \alpha \le 1$, the fractional power $s \mapsto s^\alpha$ is a Bernstein function on
$[0, \infty)$. -/
theorem isBernsteinFunction_rpow_of_mem_Ioc {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    TauCeti.IsBernsteinFunction (fun s : ℝ ↦ s ^ α) := by
  have hderiv : EqOn (deriv fun s : ℝ ↦ s ^ α)
      (α • fun s : ℝ ↦ s ^ (-(1 - α))) (Ioi (0 : ℝ)) := fun s hs ↦ by
    rw [(Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hs).ne')).deriv]
    simp [Pi.smul_apply, smul_eq_mul, neg_sub]
  exact TauCeti.isBernsteinFunction_iff.mpr
    ⟨(Real.continuous_rpow_const hα0.le).continuousOn,
      fun s hs ↦ (Real.contDiffAt_rpow_const_of_ne (mem_Ioi.mp hs).ne').contDiffWithinAt,
      fun s hs ↦ Real.rpow_nonneg hs α,
      ((TauCeti.isCompletelyMonotoneOnIoi_rpow_neg
        (by linarith : (0 : ℝ) ≤ 1 - α)).smul hα0.le).congr hderiv⟩

/-- Identification of the $\mathbb{R}_{\ge 0}$-pushforward of `oneSidedStableMeasure α t` ($0 <
\alpha \le 1$, $t > 0$) with the Bernstein subordinator measure of $\psi_\alpha(s) = s^\alpha$. -/
theorem toNNRealMeasure_oneSidedStableMeasure_eq_bernsteinSubordinatorMeasure {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    toNNRealMeasure (oneSidedStableMeasure α t) =
      bernsteinSubordinatorMeasure (fun s : ℝ ↦ s ^ α) t := by
  let _ := isProbabilityMeasure_oneSidedStableMeasure hα0 hα1 t
  have hrep_stable : TauCeti.RepresentsLaplace (toNNRealMeasure (oneSidedStableMeasure α t))
      (fun s ↦ Real.exp (-(t * s ^ α))) :=
    TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun s hs ↦ by
      rw [laplaceTransform_toNNRealMeasure (oneSidedStableMeasure_Iio_zero hα0 hα1 ht),
        laplace_oneSidedStableMeasure hα0 hα1 ht hs]⟩
  exact hrep_stable.unique
    (representsLaplace_bernsteinSubordinatorMeasure
      (isBernsteinFunction_rpow_of_mem_Ioc hα0 hα1) ht.le)

/-- For $0 < \alpha \le 1$ and $t > 0$, `toNNRealMeasure (oneSidedStableMeasure α t)` is infinitely
divisible on $\mathbb{R}_{\ge 0}$. -/
theorem isInfinitelyDivisible_toNNRealMeasure_oneSidedStableMeasure {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    IsInfinitelyDivisible (toNNRealMeasure (oneSidedStableMeasure α t)) := by
  rw [toNNRealMeasure_oneSidedStableMeasure_eq_bernsteinSubordinatorMeasure hα0 hα1 ht]
  exact isInfinitelyDivisible_bernsteinSubordinatorMeasure
    (isBernsteinFunction_rpow_of_mem_Ioc hα0 hα1) (Real.zero_rpow hα0.ne') ht.le

private lemma map_coe_toNNRealMeasure_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    (toNNRealMeasure μ).map NNReal.toRealHom.toAddMonoidHom = μ := by
  have hcoe : Measurable (NNReal.toRealHom.toAddMonoidHom : ℝ≥0 → ℝ) :=
    NNReal.continuous_coe.measurable
  rw [toNNRealMeasure_def, Measure.map_map hcoe measurable_real_toNNReal]
  have hae : ((NNReal.toRealHom.toAddMonoidHom : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[μ] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hμ
    by_contra hnn
    exact hx (Real.coe_toNNReal x (not_lt.mp hnn))
  rw [Measure.map_congr hae, Measure.map_id]

/-- For $0 < \alpha \le 1$ and $t > 0$, `oneSidedStableMeasure α t` is infinitely divisible on
$\mathbb{R}$, connecting the Section 2 one-sided stable law directly to Section 6. -/
theorem isInfinitelyDivisible_oneSidedStableMeasure {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    IsInfinitelyDivisible (oneSidedStableMeasure α t) := by
  rw [← map_coe_toNNRealMeasure_of_Iio_zero (oneSidedStableMeasure_Iio_zero hα0 hα1 ht)]
  exact (isInfinitelyDivisible_toNNRealMeasure_oneSidedStableMeasure hα0 hα1 ht).map
    NNReal.toRealHom.toAddMonoidHom NNReal.continuous_coe.measurable

/-- Lévy-derivative density $\rho_\alpha(x) = \alpha h_{1 - \alpha}(x) =
\frac{\alpha x^{-\alpha}}{\Gamma(1 - \alpha)}$ ($x > 0$) associated with the one-sided
$\alpha$-stable Bernstein exponent $\psi_\alpha(s) = s^\alpha$. -/
noncomputable def stableLevyDerivDensity (α x : ℝ) : ℝ :=
  α * rlKernel (1 - α) x

/-- Definitional unfolding of `stableLevyDerivDensity`. -/
lemma stableLevyDerivDensity_def (α x : ℝ) :
    stableLevyDerivDensity α x = α * rlKernel (1 - α) x := rfl

/-- Evaluation of `stableLevyDerivDensity α x` for $x > 0$:
$\rho_\alpha(x) = \alpha x^{-\alpha} / \Gamma(1 - \alpha)$. -/
@[simp, grind =]
lemma stableLevyDerivDensity_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    stableLevyDerivDensity α x = α * x ^ (-α) / Real.Gamma (1 - α) := by
  rw [stableLevyDerivDensity_def, rlKernel_of_pos hx, sub_sub_cancel_left, mul_div_assoc]

/-- Vanishing of `stableLevyDerivDensity α x` for $x \le 0$. -/
@[simp, grind =]
lemma stableLevyDerivDensity_of_nonpos (α : ℝ) {x : ℝ} (hx : x ≤ 0) :
    stableLevyDerivDensity α x = 0 := by
  rw [stableLevyDerivDensity_def, rlKernel_of_nonpos hx, mul_zero]

private lemma stableLevyDerivDensity_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (x : ℝ) :
    0 ≤ stableLevyDerivDensity α x := by
  by_cases hx : 0 < x
  · rw [stableLevyDerivDensity_of_pos α hx]
    exact div_nonneg (mul_nonneg hα0 (Real.rpow_nonneg hx.le _))
      (Real.Gamma_pos_of_pos (by linarith)).le
  · rw [stableLevyDerivDensity_of_nonpos α (not_lt.mp hx)]

private lemma measurable_stableLevyDerivDensity (α : ℝ) :
    Measurable (stableLevyDerivDensity α) := by
  have heq : stableLevyDerivDensity α =
      fun x : ℝ ↦ if 0 < x then α * x ^ (-α) / Real.Gamma (1 - α) else 0 := funext fun x ↦ by
    by_cases hx : 0 < x
    · rw [ite_eq_left hx, stableLevyDerivDensity_of_pos α hx]
    · rw [ite_eq_right hx, stableLevyDerivDensity_of_nonpos α (not_lt.mp hx)]
  rw [heq]
  exact Measurable.ite (isOpen_lt continuous_const continuous_id).measurableSet
    (((measurable_id.pow_const (-α)).const_mul α).div_const _) measurable_const

private lemma integrableOn_exp_neg_mul_stableLevyDerivDensity {α s : ℝ} (hα1 : α < 1)
    (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * stableLevyDerivDensity α x)
      (Ioi (0 : ℝ)) volume :=
  IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 1 - α) hs).const_mul
      (α / Real.Gamma (1 - α)))
    (fun x (hx : 0 < x) ↦ by rw [stableLevyDerivDensity_of_pos α hx, sub_sub_cancel_left]; ring)
    measurableSet_Ioi

/-- Exact unilateral Laplace transform of `stableLevyDerivDensity α`: for $0 < \alpha < 1$ and
$s > 0$, $\int_0^\infty e^{-sx} \rho_\alpha(x)\,dx = \alpha s^{\alpha - 1}$. -/
theorem laplace_stableLevyDerivDensity {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * stableLevyDerivDensity α x =
      α * s ^ (α - 1) := by
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * stableLevyDerivDensity α x =
      α * ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rlKernel (1 - α) x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hnn : 0 ≤ stableLevyDerivDensity α x := stableLevyDerivDensity_nonneg hα0.le hα1 x
    have hk_nn : 0 ≤ rlKernel (1 - α) x := by
      by_cases hx : 0 < x
      · rw [rlKernel_of_pos hx]
        exact div_nonneg (Real.rpow_nonneg hx.le _)
          (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α)).le
      · rw [rlKernel_of_nonpos (not_lt.mp hx)]
    rw [← abs_of_nonneg hnn, stableLevyDerivDensity_def, abs_of_nonneg
      (mul_nonneg hα0.le hk_nn)]
    ring
  rw [hcongr, laplace_rlKernel (by linarith : 0 < 1 - α) hs, neg_sub]

/-- Half-line convolution of `stableLevyDerivDensity α` with `oneSidedStableDensity α t` for
$0 < \alpha < 1$ equals $\alpha$ times the Riemann–Liouville fractional integral
$\{I_+^{1-\alpha} f_\alpha(\cdot \mid t)\}$:
$(\rho_\alpha \star f_\alpha(\cdot \mid t))(x) =
\alpha \{I_+^{1-\alpha} f_\alpha(\cdot \mid t)\}(x)$. -/
theorem halfLineConv_stableLevyDerivDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t x : ℝ) :
    halfLineConv (stableLevyDerivDensity α) (oneSidedStableDensity α t) x =
      α * rlStable α (1 - α) t x := by
  rw [halfLineConv_eq_setIntegral_Ioo_sub, rlStable_of_lt_one hα1,
    rlIntegral_of_pos (by linarith : 0 < 1 - α), riemannLiouvilleIntegral_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hnn : 0 ≤ stableLevyDerivDensity α (x - u) :=
    stableLevyDerivDensity_nonneg hα0.le hα1 (x - u)
  rw [← abs_of_nonneg hnn, stableLevyDerivDensity_of_pos α (sub_pos.mpr hu.2), abs_of_nonneg
    (div_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg (sub_pos.mpr hu.2).le _))
      (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α)).le),
    sub_sub_cancel_left, smul_eq_mul]
  ring

/-- Infinite-divisibility derivation of the three-parameter stable identity: for $0 < \alpha < 1$,
$t > 0$, and $x > 0$,
$x f_\alpha(x \mid t) = \alpha t \{I_+^{1 - \alpha} f_\alpha(\cdot \mid t)\}(x)$. -/
theorem mul_oneSidedStableDensity_eq_of_infDiv {α t x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hx : 0 < x) :
    x * oneSidedStableDensity α t x = α * t * rlStable α (1 - α) t x := by
  have hconv_eq : halfLineConv (stableLevyDerivDensity α) (oneSidedStableDensity α t) =
      fun y : ℝ ↦ α * rlStable α (1 - α) t y :=
    funext (halfLineConv_stableLevyDerivDensity hα0 hα1 t)
  have hconv_cont :
      ContinuousOn (halfLineConv (stableLevyDerivDensity α) (oneSidedStableDensity α t))
        (Ioi (0 : ℝ)) := by
    rw [hconv_eq]
    exact continuousOn_const.mul
      ((continuousOn_rlStable_Ici hα1 (by linarith : 0 ≤ 1 - α) t).mono Ioi_subset_Ici_self)
  have hρ_lap : ∀ s > 0,
      IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * y)) * stableLevyDerivDensity α y)
        (Ioi (0 : ℝ)) volume ∧
      ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * stableLevyDerivDensity α y =
        deriv (fun u : ℝ ↦ u ^ α) s := fun s hs ↦
    ⟨integrableOn_exp_neg_mul_stableLevyDerivDensity hα1 hs, by
      rw [laplace_stableLevyDerivDensity hα0 hα1 hs,
        (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).deriv]⟩
  have hid := self_mul_eq_halfLineConv_of_laplace ht.le
    (isBernsteinFunction_rpow_of_mem_Ioc hα0 hα1.le).differentiableOn
    (fun y _ ↦ oneSidedStableDensity_nonneg α t y)
    (fun s hs ↦ integrableOn_exp_neg_mul_oneSidedStableDensity hs.le)
    (fun s hs ↦ laplace_oneSidedStableDensity hα0 hα1 ht hs.le)
    (measurable_stableLevyDerivDensity α)
    (fun y _ ↦ stableLevyDerivDensity_nonneg hα0.le hα1 y)
    hρ_lap (continuous_oneSidedStableDensity α t).continuousOn hconv_cont x hx
  rw [hid, halfLineConv_stableLevyDerivDensity hα0 hα1 t x]
  ring

end Papers.arxiv_2304_00526
