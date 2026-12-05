module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michel Waldschmidt, "Lidstone interpolation I. One variable", arXiv:2303.04514v1,
https://arxiv.org/abs/2303.04514v1. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_04514/README.md. -/

public import PaperLib.Analysis.Complex.ExponentialType.BorelTransform
public import PaperLib.Analysis.Complex.ExponentialType.OrderType
public import Papers.arxiv_2303_04514.BuckKernel

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Buck and Schoenberg Expansions for Entire Functions of Finite Exponential Type

This module formalizes the main expansion theorems and examples of Section 8
(, lines 902–995) of Michel Waldschmidt's
*"Lidstone interpolation I. One variable"* (`arXiv:2303.04514v1`):

1. **Buck's expansion theorem (`Prop:Buck`) and explicit example $f(z) = \sin(\pi z)$**:
   - `Lidstone.buckCoeff`, `Lidstone.buckCoeff_eq_integral_buckTrigKernel`,
     `Lidstone.buckCoeff_eq_of_lt`, `Lidstone.buck_expansion`: for any entire function $f$ with
     $\tau(f) < (K + 1)\pi$ and any radius $r$ satisfying $\tau(f) < r < (K + 1)\pi$,
     $f(z) = \sum_{n=0}^\infty f^{(2n)}(0)\,g_{K, 2n}(1 - z)
     + \sum_{n=0}^\infty f^{(2n)}(1)\,g_{K, 2n}(z) + \sum_{k=1}^K C_k \sin(k\pi z)$ with
     $C_k = -k i \oint_{|\zeta|=r} \frac{1 + (-1)^{k+1} e^\zeta}{\zeta^2 + k^2\pi^2}
     F(\zeta)\,d\zeta$ independent of $r > \tau(f)$ and matching the removable-singularity
     integrand `buckTrigKernel k ζ * F(ζ)` even when $r = k\pi$.
   - `Lidstone.circleIntegral_one_add_cexp_div_sq`, `Lidstone.buckCoeff_sin_pi`: explicit
     evaluation $\oint_{|\zeta|=r} (1 + e^\zeta)/(\zeta^2 + \pi^2)^2\,d\zeta = i/\pi$ and $C_1 = 1$
     for $f(z) = \sin(\pi z)$ for all $r > \pi$ (in particular $\pi < r < 2\pi$).
2. **Schoenberg's theorem (`Corollary:Schoenberg`) and exponential-type quantization**:
   - `Lidstone.schoenberg_sin_expansion`: any entire function $f$ of finite exponential type with
     $f^{(2n)}(0) = f^{(2n)}(1) = 0$ for all $n \in \mathbb{N}$ is a finite sine polynomial
     $f(z) = \sum_{k=1}^K C_k \sin(k\pi z)$ with $K \le \tau(f)/\pi$.
   - `Lidstone.schoenberg_exponentialType_eq_nat_mul_pi`: the exponential type $\tau(f)$ of any
     such function is an integer multiple $m\pi$ ($m \in \mathbb{N}$).

## Main declarations

- `Lidstone.buckCoeff`, `Lidstone.buckCoeff_def`, `Lidstone.buckCoeff_eq_integral_buckTrigKernel`,
  `Lidstone.buckCoeff_eq_of_lt`, `Lidstone.buck_expansion`
- `Lidstone.circleIntegral_one_add_cexp_div_sq`, `Lidstone.buckCoeff_sin_pi`
- `Lidstone.schoenberg_sin_expansion`, `Lidstone.schoenberg_exponentialType_eq_nat_mul_pi`

## Source correspondence

Corresponds to `Proposition`, the example $f(z) = \sin(\pi z)$, and
`Corollary` in Section 8 (,
lines 902–995) of Michel Waldschmidt, *"Lidstone interpolation I. One variable"*,
`arXiv:2303.04514v1`:
- `Proposition` (, lines 902–917) and `\eqref{Equation:Ck}`:
  `Lidstone.buckCoeff`, `Lidstone.buckCoeff_eq_integral_buckTrigKernel`,
  `Lidstone.buckCoeff_eq_of_lt`, `Lidstone.buck_expansion`.
- Example $f(z) = \sin(\pi z)$ (lines 948–966):
  `Lidstone.circleIntegral_one_add_cexp_div_sq`, `Lidstone.buckCoeff_sin_pi`.
- `Corollary` (, lines 984–993):
  `Lidstone.schoenberg_sin_expansion`, `Lidstone.schoenberg_exponentialType_eq_nat_mul_pi`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_04514.Lidstone

open scoped Topology Filter NNReal Real Interval
open Filter MeasureTheory PaperLib

/-! ### Buck's expansion theorem `Prop:Buck` (lines 902–945) -/

/-- The trigonometric coefficients $C_k$ (`\eqref{Equation:Ck}`, line 910) in Buck's expansion:
$C_k = -k i \oint_{|\zeta| = r} \frac{1 + (-1)^{k+1} e^\zeta}{\zeta^2 + k^2\pi^2} F(\zeta)\,d\zeta$,
where $F = \mathcal{B} f$ is the Borel--Laplace transform of $f$. -/
noncomputable def buckCoeff (f : ℂ → ℂ) (r : ℝ) (k : ℕ) : ℂ :=
  -(k : ℂ) * Complex.I *
    ∮ ζ in C(0, r),
      ((1 + (-1 : ℂ) ^ (k + 1) * Complex.exp ζ) /
        (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)) * Complex.borelTransform f ζ

theorem buckCoeff_def (f : ℂ → ℂ) (r : ℝ) (k : ℕ) :
    buckCoeff f r k =
      -(k : ℂ) * Complex.I *
        ∮ ζ in C(0, r),
          ((1 + (-1 : ℂ) ^ (k + 1) * Complex.exp ζ) /
            (ζ ^ 2 + ((k : ℂ) * Real.pi) ^ 2)) * Complex.borelTransform f ζ := by
  rfl

private lemma continuousOn_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {S : Set ℂ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a t ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma circleIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    (∮ ζ in C(c, R), ∑ i ∈ s, f i ζ) = ∑ i ∈ s, ∮ ζ in C(c, R), f i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := circleIntegral.integral_const_mul (0 : ℂ) (c := c) (R := R) (f := fun _ ↦ (0 : ℂ))
    simpa using h0
  | @insert a t ha ih =>
    have ha_int : CircleIntegrable (f a) c R := hf a (Finset.mem_insert_self a t)
    have ht_int : CircleIntegrable (fun ζ ↦ ∑ i ∈ t, f i ζ) c R := by
      have hsub : ∀ i ∈ t, CircleIntegrable (f i) c R :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear ha ih hf
      induction t using Finset.induction_on with
      | empty =>
        simp [(continuousOn_const (c := (0 : ℂ))).circleIntegrable hR]
      | @insert b u hb ihu =>
        have hfun' : (fun ζ ↦ ∑ i ∈ insert b u, f i ζ) = f b + fun ζ ↦ ∑ i ∈ u, f i ζ := by
          ext ζ; exact Finset.sum_insert hb
        rw [hfun']
        exact CircleIntegrable.add (hsub b (Finset.mem_insert_self b u))
          (ihu fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))
    have hadd := circleIntegral.integral_add ha_int ht_int
    simp only [Finset.sum_insert ha] at hadd ⊢
    rw [hadd, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma countable_circleMap_eq {r : ℝ} (hr : 0 < r) (w : ℂ) :
    {θ : ℝ | circleMap 0 r θ = w}.Countable := by
  rcases Set.eq_empty_or_nonempty {θ : ℝ | circleMap 0 r θ = w} with h | ⟨θ₀, hθ₀⟩
  · simp [h]
  · refine (Set.countable_range (fun n : ℤ ↦ θ₀ + (n : ℝ) * (2 * Real.pi))).mono ?_
    intro θ hθ
    have hmap : circleMap 0 r θ = circleMap 0 r θ₀ := hθ.trans hθ₀.symm
    simp only [circleMap, zero_add] at hmap
    have hexp : Complex.exp (θ * Complex.I) = Complex.exp (θ₀ * Complex.I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') hmap
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨n, ?_⟩
    have hn' : ((θ : ℂ) - θ₀ - (n : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
      linear_combination hn
    have hzero : (θ : ℂ) - θ₀ - (n : ℂ) * (2 * Real.pi) = 0 :=
      mul_right_cancel₀ Complex.I_ne_zero (by simpa using hn')
    have hreal : (θ : ℂ) = ((θ₀ + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast
      linear_combination hzero
    exact (Complex.ofReal_injective hreal).symm

private lemma ae_circleMap_ne {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ∀ᵐ θ ∂volume, circleMap 0 r θ ≠ w :=
  ae_iff.mpr (by simpa only [not_not] using (countable_circleMap_eq hr w).measure_zero volume)

/-- Bridge between the rational integrand in `buckCoeff` (`\eqref{Equation:Ck}`) and the entire
removable-singularity kernel `buckTrigKernel`, valid for every $r > 0$ (including $r = k\pi$). -/
theorem buckCoeff_eq_integral_buckTrigKernel {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) {k : ℕ}
    (hk : 1 ≤ k) :
    buckCoeff f r k =
      -(k : ℂ) * Complex.I *
        ∮ ζ in C(0, r), buckTrigKernel k ζ * Complex.borelTransform f ζ := by
  rw [buckCoeff_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_circleMap_ne hr (polePoint k)).and
    (ae_circleMap_ne hr (polePoint (-(k : ℤ))))] with θ ⟨h1, h2⟩ _
  rw [buckTrigKernel_eq_div hk h1 h2]

/-- **Radius independence of Buck coefficients (`Prop:Buck`, line 916)**:
for any entire function $f$ and any $k \ge 1$, the coefficient $C_k$ is independent of the choice
of contour radius $r > \tau(f)$. -/
theorem buckCoeff_eq_of_lt {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r₁ r₂ : ℝ}
    (h₁ : Complex.exponentialType f < ENNReal.ofReal r₁)
    (h₂ : Complex.exponentialType f < ENNReal.ofReal r₂) {k : ℕ} (hk : 1 ≤ k) :
    buckCoeff f r₁ k = buckCoeff f r₂ k := by
  have hpos : ∀ {r : ℝ}, Complex.exponentialType f < ENNReal.ofReal r → 0 < r := by
    intro r hr
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hr
    exact not_lt_zero hr
  have hr₁ : 0 < r₁ := hpos h₁
  have hr₂ : 0 < r₂ := hpos h₂
  rw [buckCoeff_eq_integral_buckTrigKernel hr₁ hk, buckCoeff_eq_integral_buckTrigKernel hr₂ hk]
  congr 1
  have hle_eq : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      Complex.exponentialType f < ENNReal.ofReal a →
      (∮ ζ in C(0, b), buckTrigKernel k ζ * Complex.borelTransform f ζ) =
        ∮ ζ in C(0, a), buckTrigKernel k ζ * Complex.borelTransform f ζ := by
    intro a b ha hab hτa
    let g : ℂ → ℂ := fun ζ ↦ buckTrigKernel k ζ * Complex.borelTransform f ζ
    let U : Set ℂ := {ζ : ℂ | Complex.exponentialType f < ENNReal.ofReal ‖ζ‖}
    have hdU : DifferentiableOn ℂ g U :=
      (differentiable_buckTrigKernel k).differentiableOn.mul
        (Complex.differentiableOn_borelTransform hf)
    have hann_sub : Metric.closedBall (0 : ℂ) b \ Metric.ball (0 : ℂ) a ⊆ U := by
      intro ζ hζ
      have ha_le : a ≤ ‖ζ‖ := by
        simpa [Metric.mem_ball, dist_zero_right] using hζ.2
      exact lt_of_lt_of_le hτa (ENNReal.ofReal_le_ofReal ha_le)
    have hopen_sub : Metric.ball (0 : ℂ) b \ Metric.closedBall (0 : ℂ) a ⊆ U :=
      (Set.sdiff_subset_sdiff Metric.ball_subset_closedBall Metric.ball_subset_closedBall).trans
        hann_sub
    have hc : ContinuousOn g (Metric.closedBall (0 : ℂ) b \ Metric.ball (0 : ℂ) a) :=
      hdU.continuousOn.mono hann_sub
    have hd : ∀ ζ ∈ (Metric.ball (0 : ℂ) b \ Metric.closedBall (0 : ℂ) a) \ (∅ : Set ℂ),
        DifferentiableAt ℂ g ζ := by
      intro ζ hζ
      exact hdU.differentiableAt (Filter.mem_of_superset
        ((Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).mem_nhds hζ.1) hopen_sub)
    exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      ha hab Set.countable_empty hc hd
  rcases le_total r₁ r₂ with hab | hba
  · exact (hle_eq hr₁ hab h₁).symm
  · exact hle_eq hr₂ hba h₂

/-- **Buck's expansion theorem (`Prop:Buck`, lines 902–917)**:
Let $K \in \mathbb{N}$ (in particular $K \ge 1$), let $f \colon \mathbb{C} \to \mathbb{C}$ be an
entire function with exponential type $\tau(f) < (K + 1)\pi$, and let $r \in \mathbb{R}$ satisfy
$\tau(f) < r < (K + 1)\pi$. Then for every $z \in \mathbb{C}$, both series
$\sum_{n=0}^\infty f^{(2n)}(0)\,g_{K, 2n}(1 - z)$ and
$\sum_{n=0}^\infty f^{(2n)}(1)\,g_{K, 2n}(z)$ are absolutely convergent, and
\[
  f(z) = \sum_{n=0}^\infty f^{(2n)}(0)\,g_{K, 2n}(1 - z)
       + \sum_{n=0}^\infty f^{(2n)}(1)\,g_{K, 2n}(z)
       + \sum_{k=1}^K C_k \sin(k\pi z).
\] -/
theorem buck_expansion {K : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hτr : Complex.exponentialType f < ENNReal.ofReal r)
    (hrK : r < ((K + 1 : ℕ) : ℝ) * Real.pi) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv (2 * n) f 0 * buckPoly K n (1 - z)‖) ∧
    Summable (fun n : ℕ ↦ ‖iteratedDeriv (2 * n) f 1 * buckPoly K n z‖) ∧
    f z =
      (∑' n : ℕ, iteratedDeriv (2 * n) f 0 * buckPoly K n (1 - z)) +
      (∑' n : ℕ, iteratedDeriv (2 * n) f 1 * buckPoly K n z) +
      ∑ k ∈ Finset.Icc 1 K, buckCoeff f r k * Complex.sin ((k : ℂ) * Real.pi * z) := by
  have hr_pos : 0 < r := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hτr
    exact not_lt_zero hτr
  have hτ_ne_top : Complex.exponentialType f ≠ ⊤ := (hτr.trans ENNReal.ofReal_lt_top).ne
  let τ : ℝ := (Complex.exponentialType f).toReal
  have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg
  have hτ_eq : ENNReal.ofReal τ = Complex.exponentialType f := ENNReal.ofReal_toReal hτ_ne_top
  have hτ_lt_r : τ < r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (hτ_eq.symm ▸ hτr)
  let σ : ℝ := (τ + r) / 2
  have hτσ_real : τ < σ := by dsimp [σ]; linarith
  have hσ_lt_real : σ < r := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := lt_of_le_of_lt hτ_nn hτσ_real
  have hτσ : Complex.exponentialType f < ENNReal.ofReal σ := by
    rw [← hτ_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hσ_pos).mpr hτσ_real
  obtain ⟨M₀, _, hM₀⟩ :=
    Complex.exists_iteratedDeriv_bound_of_exponentialType_lt hf hτσ 0
  obtain ⟨M₁, _, hM₁⟩ :=
    Complex.exists_iteratedDeriv_bound_of_exponentialType_lt hf hτσ 1
  let ρ : ℝ := (r + ((K + 1 : ℕ) : ℝ) * Real.pi) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρK : ρ < ((K + 1 : ℕ) : ℝ) * Real.pi := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := lt_trans hr_pos hrρ
  have hnorm_ρ : ‖(ρ : ℂ)‖ < ((K + 1 : ℕ) : ℝ) * Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    exact hρK
  have hsumm_g0 : Summable (fun n : ℕ ↦ ‖buckPoly K n (1 - z)‖ * ρ ^ (2 * n)) := by
    have h1 := summable_norm_buckKernelG K (1 - z) hnorm_ρ
    refine h1.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
  have hsumm_g1 : Summable (fun n : ℕ ↦ ‖buckPoly K n z‖ * ρ ^ (2 * n)) := by
    have h1 := summable_norm_buckKernelG K z hnorm_ρ
    refine h1.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
  have hmaj0 : Summable (fun n : ℕ ↦ M₀ * (‖buckPoly K n (1 - z)‖ * ρ ^ (2 * n))) :=
    hsumm_g0.mul_left M₀
  have hmaj1 : Summable (fun n : ℕ ↦ M₁ * (‖buckPoly K n z‖ * ρ ^ (2 * n))) :=
    hsumm_g1.mul_left M₁
  have hσ_le_ρ : σ ≤ ρ := (hσ_lt_real.trans hrρ).le
  have hbound0 : ∀ n : ℕ, ‖iteratedDeriv (2 * n) f 0 * buckPoly K n (1 - z)‖ ≤
      M₀ * (‖buckPoly K n (1 - z)‖ * ρ ^ (2 * n)) := by
    intro n
    rw [norm_mul]
    calc ‖iteratedDeriv (2 * n) f 0‖ * ‖buckPoly K n (1 - z)‖
        ≤ (M₀ * σ ^ (2 * n)) * ‖buckPoly K n (1 - z)‖ :=
          mul_le_mul_of_nonneg_right (hM₀ (2 * n)) (norm_nonneg _)
      _ ≤ (M₀ * ρ ^ (2 * n)) * ‖buckPoly K n (1 - z)‖ := by gcongr
      _ = M₀ * (‖buckPoly K n (1 - z)‖ * ρ ^ (2 * n)) := by ring
  have hbound1 : ∀ n : ℕ, ‖iteratedDeriv (2 * n) f 1 * buckPoly K n z‖ ≤
      M₁ * (‖buckPoly K n z‖ * ρ ^ (2 * n)) := by
    intro n
    rw [norm_mul]
    calc ‖iteratedDeriv (2 * n) f 1‖ * ‖buckPoly K n z‖
        ≤ (M₁ * σ ^ (2 * n)) * ‖buckPoly K n z‖ :=
          mul_le_mul_of_nonneg_right (hM₁ (2 * n)) (norm_nonneg _)
      _ ≤ (M₁ * ρ ^ (2 * n)) * ‖buckPoly K n z‖ := by gcongr
      _ = M₁ * (‖buckPoly K n z‖ * ρ ^ (2 * n)) := by ring
  refine ⟨hmaj0.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound0,
    hmaj1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound1, ?_⟩
  have hinv := Complex.borelTransform_inversion hf hr_pos hτr z
  have hF_cont : ContinuousOn (Complex.borelTransform f) (Metric.sphere 0 r) :=
    Complex.continuousOn_borelTransform_sphere hf hr_pos hτr
  obtain ⟨MF, hMF⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_sphere 0 r) hF_cont
  have hterm0 : (2 * Real.pi * Complex.I)⁻¹ *
      (∮ ζ in C(0, r), buckKernelG K ζ (1 - z) * Complex.borelTransform f ζ) =
      ∑' n : ℕ, iteratedDeriv (2 * n) f 0 * buckPoly K n (1 - z) := by
    have hnorm_bd : ∀ n : ℕ, ∀ ζ ∈ Metric.sphere (0 : ℂ) r,
        ‖(buckPoly K n (1 - z) * ζ ^ (2 * n)) * Complex.borelTransform f ζ‖ ≤
          MF * (‖buckPoly K n (1 - z)‖ * ρ ^ (2 * n)) := by
      intro n ζ hζ
      have hζ_norm : ‖ζ‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      rw [norm_mul, norm_mul, norm_pow, hζ_norm]
      calc ‖buckPoly K n (1 - z)‖ * r ^ (2 * n) * ‖Complex.borelTransform f ζ‖
          ≤ (‖buckPoly K n (1 - z)‖ * ρ ^ (2 * n)) * MF := by
            gcongr
            exact hMF ζ hζ
        _ = MF * (‖buckPoly K n (1 - z)‖ * ρ ^ (2 * n)) := by ring
    have hcont_seq : ∀ n : ℕ, ContinuousOn
        (fun ζ : ℂ ↦ (buckPoly K n (1 - z) * ζ ^ (2 * n)) * Complex.borelTransform f ζ)
        (Metric.sphere 0 r) := fun n ↦
      ((continuous_const.mul (continuous_id.pow (2 * n))).continuousOn).mul hF_cont
    have htsum_eq :
        (∮ ζ in C(0, r), buckKernelG K ζ (1 - z) * Complex.borelTransform f ζ) =
        ∮ ζ in C(0, r), ∑' n : ℕ,
          (buckPoly K n (1 - z) * ζ ^ (2 * n)) * Complex.borelTransform f ζ := by
      refine circleIntegral.integral_congr hr_pos.le fun ζ hζ ↦ ?_
      have hζ_norm : ‖ζ‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      rw [← ((hasSum_buckKernelG K (1 - z) (hζ_norm ▸ hrK)).mul_right _).tsum_eq]
    have hint := Complex.circleIntegral_tsum_of_norm_bounded hr_pos.le (hsumm_g0.mul_left MF)
      hcont_seq hnorm_bd
    rw [htsum_eq, hint, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hrew : (fun ζ : ℂ ↦ (buckPoly K n (1 - z) * ζ ^ (2 * n)) * Complex.borelTransform f ζ) =
        fun ζ : ℂ ↦ buckPoly K n (1 - z) *
          (ζ ^ (2 * n) * Complex.exp (ζ * 0) * Complex.borelTransform f ζ) := by
      ext ζ; simp [mul_assoc, mul_left_comm]
    rw [hrew, circleIntegral.integral_const_mul, ← mul_assoc,
      mul_comm ((2 * Real.pi * Complex.I)⁻¹) (buckPoly K n (1 - z)), mul_assoc,
      ← Complex.borelTransform_inversion_iteratedDeriv hf hr_pos hτr (2 * n) 0, mul_comm]
  have hterm1 : (2 * Real.pi * Complex.I)⁻¹ *
      (∮ ζ in C(0, r), Complex.exp ζ * buckKernelG K ζ z * Complex.borelTransform f ζ) =
      ∑' n : ℕ, iteratedDeriv (2 * n) f 1 * buckPoly K n z := by
    have hnorm_bd : ∀ n : ℕ, ∀ ζ ∈ Metric.sphere (0 : ℂ) r,
        ‖(buckPoly K n z * ζ ^ (2 * n) * Complex.exp ζ) * Complex.borelTransform f ζ‖ ≤
          (Real.exp r * MF) * (‖buckPoly K n z‖ * ρ ^ (2 * n)) := by
      intro n ζ hζ
      have hζ_norm : ‖ζ‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hexp_bd : ‖Complex.exp ζ‖ ≤ Real.exp r := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm ζ).trans_eq hζ_norm)
      rw [norm_mul, norm_mul, norm_mul, norm_pow, hζ_norm]
      calc ‖buckPoly K n z‖ * r ^ (2 * n) * ‖Complex.exp ζ‖ * ‖Complex.borelTransform f ζ‖
          ≤ (‖buckPoly K n z‖ * ρ ^ (2 * n)) * Real.exp r * MF := by
            gcongr
            exact hMF ζ hζ
        _ = (Real.exp r * MF) * (‖buckPoly K n z‖ * ρ ^ (2 * n)) := by ring
    have hcont_seq : ∀ n : ℕ, ContinuousOn
        (fun ζ : ℂ ↦ (buckPoly K n z * ζ ^ (2 * n) * Complex.exp ζ) * Complex.borelTransform f ζ)
        (Metric.sphere 0 r) := fun n ↦
      (((continuous_const.mul (continuous_id.pow (2 * n))).mul
        Complex.continuous_exp).continuousOn).mul hF_cont
    have htsum_eq :
        (∮ ζ in C(0, r), Complex.exp ζ * buckKernelG K ζ z * Complex.borelTransform f ζ) =
        ∮ ζ in C(0, r), ∑' n : ℕ,
          (buckPoly K n z * ζ ^ (2 * n) * Complex.exp ζ) * Complex.borelTransform f ζ := by
      refine circleIntegral.integral_congr hr_pos.le fun ζ hζ ↦ ?_
      have hζ_norm : ‖ζ‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hs := ((hasSum_buckKernelG K z (hζ_norm ▸ hrK)).mul_left (Complex.exp ζ)).mul_right
        (Complex.borelTransform f ζ)
      rw [← hs.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      ring
    have hint := Complex.circleIntegral_tsum_of_norm_bounded hr_pos.le
      (hsumm_g1.mul_left (Real.exp r * MF)) hcont_seq hnorm_bd
    rw [htsum_eq, hint, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hrew : (fun ζ : ℂ ↦
          (buckPoly K n z * ζ ^ (2 * n) * Complex.exp ζ) * Complex.borelTransform f ζ) =
        fun ζ : ℂ ↦ buckPoly K n z *
          (ζ ^ (2 * n) * Complex.exp (ζ * 1) * Complex.borelTransform f ζ) := by
      ext ζ; simp [mul_assoc, mul_left_comm]
    rw [hrew, circleIntegral.integral_const_mul, ← mul_assoc,
      mul_comm ((2 * Real.pi * Complex.I)⁻¹) (buckPoly K n z), mul_assoc,
      ← Complex.borelTransform_inversion_iteratedDeriv hf hr_pos hτr (2 * n) 1, mul_comm]
  have hterm2 : (2 * Real.pi * Complex.I)⁻¹ *
      (∮ ζ in C(0, r),
        (2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
          (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) * buckTrigKernel k ζ) *
          Complex.borelTransform f ζ) =
      ∑ k ∈ Finset.Icc 1 K, buckCoeff f r k * Complex.sin ((k : ℂ) * Real.pi * z) := by
    have hrew_sum :
        (fun ζ : ℂ ↦
          (2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
            (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) * buckTrigKernel k ζ) *
            Complex.borelTransform f ζ) =
        fun ζ : ℂ ↦
          ∑ k ∈ Finset.Icc 1 K,
            (2 * Real.pi * (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z)) *
              (buckTrigKernel k ζ * Complex.borelTransform f ζ) := by
      ext ζ
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hint_k : ∀ k ∈ Finset.Icc 1 K,
        CircleIntegrable
          (fun ζ : ℂ ↦
            (2 * Real.pi * (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z)) *
              (buckTrigKernel k ζ * Complex.borelTransform f ζ))
          0 r := fun k _ ↦
      (continuousOn_const.mul
        ((differentiable_buckTrigKernel k).continuous.continuousOn.mul hF_cont)).circleIntegrable
        hr_pos.le
    rw [hrew_sum, circleIntegral_finset_sum_aux _ _ hr_pos.le hint_k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [circleIntegral.integral_const_mul,
      buckCoeff_eq_integral_buckTrigKernel hr_pos (Finset.mem_Icc.mp hk).1]
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hfac_I : (2 * Real.pi * Complex.I)⁻¹ *
        (2 * Real.pi * (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z)) =
        -(k : ℂ) * Complex.I * Complex.sin ((k : ℂ) * Real.pi * z) := by
      rw [mul_inv, Complex.inv_I]
      field_simp [h2pi_ne]
    rw [← mul_assoc, hfac_I]
    ring
  have hG0_cont : ContinuousOn (fun ζ ↦ buckKernelG K ζ (1 - z) * Complex.borelTransform f ζ)
      (Metric.sphere 0 r) := by
    refine ((differentiableOn_buckKernelG K (1 - z)).continuousOn.mono ?_).mul hF_cont
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    rw [Metric.mem_ball, dist_zero_right, hζ]
    simpa [Nat.cast_add, Nat.cast_one] using hrK
  have hG1_cont : ContinuousOn
      (fun ζ ↦ Complex.exp ζ * buckKernelG K ζ z * Complex.borelTransform f ζ)
      (Metric.sphere 0 r) := by
    refine ((Complex.continuous_exp.continuousOn.mul
      ((differentiableOn_buckKernelG K z).continuousOn.mono ?_))).mul hF_cont
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    rw [Metric.mem_ball, dist_zero_right, hζ]
    simpa [Nat.cast_add, Nat.cast_one] using hrK
  have hS_cont : ContinuousOn
      (fun ζ ↦
        (2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
          (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) * buckTrigKernel k ζ) *
          Complex.borelTransform f ζ)
      (Metric.sphere 0 r) :=
    (continuousOn_const.mul (continuousOn_finset_sum_aux _ _ fun k _ ↦
      continuousOn_const.mul (differentiable_buckTrigKernel k).continuous.continuousOn)).mul
      hF_cont
  have hcongr :
      (∮ ζ in C(0, r), Complex.exp (ζ * z) * Complex.borelTransform f ζ) =
      ∮ ζ in C(0, r),
        (buckKernelG K ζ (1 - z) * Complex.borelTransform f ζ +
          Complex.exp ζ * buckKernelG K ζ z * Complex.borelTransform f ζ +
          (2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
            (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) * buckTrigKernel k ζ) *
            Complex.borelTransform f ζ) := by
    refine circleIntegral.integral_congr hr_pos.le fun ζ hζ ↦ ?_
    have hζ_norm : ‖ζ‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    rw [cexp_mul_eq_buckKernelG_on_ball K z (hζ_norm ▸ hrK)]
    ring
  have hsplit :
      (∮ ζ in C(0, r),
        (buckKernelG K ζ (1 - z) * Complex.borelTransform f ζ +
          Complex.exp ζ * buckKernelG K ζ z * Complex.borelTransform f ζ +
          (2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
            (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) * buckTrigKernel k ζ) *
            Complex.borelTransform f ζ)) =
      (∮ ζ in C(0, r), buckKernelG K ζ (1 - z) * Complex.borelTransform f ζ) +
        (∮ ζ in C(0, r), Complex.exp ζ * buckKernelG K ζ z * Complex.borelTransform f ζ) +
        (∮ ζ in C(0, r),
          (2 * Real.pi * ∑ k ∈ Finset.Icc 1 K,
            (k : ℂ) * Complex.sin ((k : ℂ) * Real.pi * z) * buckTrigKernel k ζ) *
            Complex.borelTransform f ζ) := by
    have h12 := circleIntegral.integral_add (hG0_cont.circleIntegrable hr_pos.le)
      (hG1_cont.circleIntegrable hr_pos.le)
    have h123 := circleIntegral.integral_add
      ((hG0_cont.add hG1_cont).circleIntegrable hr_pos.le)
      (hS_cont.circleIntegrable hr_pos.le)
    simpa only [Pi.add_apply, h12] using h123
  rw [hinv, hcongr, hsplit, mul_add, mul_add, hterm0, hterm1, hterm2]

/-! ### Explicit example $f(z) = \sin(\pi z)$ (lines 948–966) -/

/-- **Integral evaluation in the example of Section 8 (line 950)**:
for every $r > \pi$ (in particular $\pi < r < 2\pi$ as in the paper's example),
$\oint_{|\zeta| = r} \frac{1 + e^\zeta}{(\zeta^2 + \pi^2)^2}\,\mathrm{d}\zeta = \frac{i}{\pi}$. -/
theorem circleIntegral_one_add_cexp_div_sq {r : ℝ} (hr1 : Real.pi < r) :
    (∮ ζ in C(0, r), (1 + Complex.exp ζ) / (ζ ^ 2 + (Real.pi : ℂ) ^ 2) ^ 2) =
      Complex.I / Real.pi := by
  have hr_pos : 0 < r := lt_trans Real.pi_pos hr1
  let p1 : ℂ := Real.pi * Complex.I
  let p2 : ℂ := -(Real.pi * Complex.I)
  let S : Finset ℂ := {p1, p2}
  let g : ℂ → ℂ := fun ζ ↦ (1 + Complex.exp ζ) / (ζ ^ 2 + (Real.pi : ℂ) ^ 2) ^ 2
  have hp_ne : p1 ≠ p2 := by
    intro h
    have h2 : (2 : ℂ) * (Real.pi * Complex.I) = 0 := by dsimp [p1, p2] at h; linear_combination h
    have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
    exact mul_ne_zero two_ne_zero hpiI h2
  have hS_ball : (S : Set ℂ) ⊆ Metric.ball (0 : ℂ) r := by
    intro w hw
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rw [Metric.mem_ball, dist_zero_right]
    rcases hw with rfl | rfl <;>
      simpa [p1, p2, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I] using hr1
  have hg_mero : MeromorphicOn g (Metric.closedBall (0 : ℂ) r) := by
    intro ζ _
    have hnum : AnalyticAt ℂ (fun w : ℂ ↦ 1 + Complex.exp w) ζ :=
      ((differentiable_const 1).add Complex.differentiable_exp).analyticAt ζ
    have hden : AnalyticAt ℂ (fun w : ℂ ↦ (w ^ 2 + (Real.pi : ℂ) ^ 2) ^ 2) ζ :=
      ((analyticAt_id.pow 2).add analyticAt_const).pow 2
    exact hnum.meromorphicAt.fun_div hden.meromorphicAt
  have hfac_sq : ∀ ζ : ℂ, (ζ ^ 2 + (Real.pi : ℂ) ^ 2) ^ 2 = (ζ - p1) ^ 2 * (ζ - p2) ^ 2 := by
    intro ζ
    dsimp [p1, p2]
    calc (ζ ^ 2 + (Real.pi : ℂ) ^ 2) ^ 2
        = ((ζ - Real.pi * Complex.I) * (ζ - -(Real.pi * Complex.I))) ^ 2 := by
          congr 1; rw [sub_neg_eq_add]; ring_nf; rw [Complex.I_sq]; ring
      _ = (ζ - Real.pi * Complex.I) ^ 2 * (ζ - -(Real.pi * Complex.I)) ^ 2 := mul_pow _ _ 2
  have hg_supp : ∀ ζ ∈ Metric.closedBall (0 : ℂ) r, meromorphicOrderAt g ζ < 0 → ζ ∈ S := by
    intro ζ _ hord
    by_contra hnotS
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotS
    have hden : (ζ ^ 2 + (Real.pi : ℂ) ^ 2) ^ 2 ≠ 0 := by
      rw [hfac_sq]
      exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hnotS.1))
        (pow_ne_zero 2 (sub_ne_zero.mpr hnotS.2))
    have han : AnalyticAt ℂ g ζ :=
      (((differentiable_const 1).add Complex.differentiable_exp).analyticAt ζ).div
        (((analyticAt_id.pow 2).add analyticAt_const).pow 2) hden
    exact (han.meromorphicOrderAt_nonneg.not_gt) hord
  have hres := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hr_pos S hg_mero hS_ball hg_supp
  have hres_p1 : TauCeti.Contour.residue g p1 = (4 * (Real.pi : ℂ) ^ 2)⁻¹ := by
    let num : ℂ → ℂ := fun ζ ↦ 1 + Complex.exp ζ
    have hnum_p1 : num p1 = 0 := by
      dsimp [num, p1]
      rw [Complex.exp_pi_mul_I]
      ring
    have hfg : g =ᶠ[𝓝[≠] p1]
        fun ζ ↦ (ζ - p1) ^ (-1 : ℤ) • (dslope num p1 ζ / (ζ - p2) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      have hne1 : ζ - p1 ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hζ)
      dsimp [g]
      rw [zpow_neg_one, hfac_sq,
        dslope_of_ne _ (Set.mem_compl_singleton_iff.mp hζ), slope_def_field, hnum_p1, sub_zero]
      dsimp [num]
      field_simp [hne1]
    have han_dslope : AnalyticAt ℂ (dslope num p1) p1 := by
      have hd : Differentiable ℂ (dslope num p1) := by
        rw [← differentiableOn_univ]
        exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
          ((differentiable_const 1).add Complex.differentiable_exp).differentiableOn
      exact hd.analyticAt p1
    have han : AnalyticAt ℂ (fun ζ ↦ dslope num p1 ζ / (ζ - p2) ^ 2) p1 :=
      han_dslope.div ((analyticAt_id.sub analyticAt_const).pow 2)
        (pow_ne_zero 2 (sub_ne_zero.mpr hp_ne))
    rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul le_rfl han hfg]
    simp only [sub_self, Int.toNat_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul]
    have hderiv_num : deriv num p1 = -1 := by
      have hd : HasDerivAt num (0 + Complex.exp p1) p1 :=
        (hasDerivAt_const p1 (1 : ℂ)).add (Complex.hasDerivAt_exp p1)
      rw [hd.deriv, zero_add]
      dsimp [p1]
      exact Complex.exp_pi_mul_I
    rw [dslope_same, hderiv_num]
    dsimp [p1, p2]
    have hdiff_p : (Real.pi : ℂ) * Complex.I - -(Real.pi * Complex.I) =
        2 * Real.pi * Complex.I := by ring
    rw [hdiff_p]
    calc (-1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) ^ 2
        = (-1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2) := by ring
      _ = (4 * (Real.pi : ℂ) ^ 2)⁻¹ := by rw [Complex.I_sq]; ring
  have hres_p2 : TauCeti.Contour.residue g p2 = (4 * (Real.pi : ℂ) ^ 2)⁻¹ := by
    let num : ℂ → ℂ := fun ζ ↦ 1 + Complex.exp ζ
    have hnum_p2 : num p2 = 0 := by
      dsimp [num, p2]
      rw [Complex.exp_neg_pi_mul_I]
      ring
    have hfg : g =ᶠ[𝓝[≠] p2]
        fun ζ ↦ (ζ - p2) ^ (-1 : ℤ) • (dslope num p2 ζ / (ζ - p1) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      have hne2 : ζ - p2 ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hζ)
      dsimp [g]
      rw [zpow_neg_one, hfac_sq,
        dslope_of_ne _ (Set.mem_compl_singleton_iff.mp hζ), slope_def_field, hnum_p2, sub_zero]
      dsimp [num]
      field_simp [hne2]
    have han_dslope : AnalyticAt ℂ (dslope num p2) p2 := by
      have hd : Differentiable ℂ (dslope num p2) := by
        rw [← differentiableOn_univ]
        exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
          ((differentiable_const 1).add Complex.differentiable_exp).differentiableOn
      exact hd.analyticAt p2
    have han : AnalyticAt ℂ (fun ζ ↦ dslope num p2 ζ / (ζ - p1) ^ 2) p2 :=
      han_dslope.div ((analyticAt_id.sub analyticAt_const).pow 2)
        (pow_ne_zero 2 (sub_ne_zero.mpr hp_ne.symm))
    rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul le_rfl han hfg]
    simp only [sub_self, Int.toNat_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul]
    have hderiv_num : deriv num p2 = -1 := by
      have hd : HasDerivAt num (0 + Complex.exp p2) p2 :=
        (hasDerivAt_const p2 (1 : ℂ)).add (Complex.hasDerivAt_exp p2)
      rw [hd.deriv, zero_add]
      dsimp [p2]
      exact Complex.exp_neg_pi_mul_I
    rw [dslope_same, hderiv_num]
    dsimp [p1, p2]
    have hdiff_p : -(Real.pi * Complex.I) - (Real.pi : ℂ) * Complex.I =
        -(2 * Real.pi * Complex.I) := by ring
    rw [hdiff_p]
    calc (-1 : ℂ) / (-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2
        = (-1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2) := by ring
      _ = (4 * (Real.pi : ℂ) ^ 2)⁻¹ := by rw [Complex.I_sq]; ring
  rw [Finset.sum_pair hp_ne, hres_p1, hres_p2] at hres
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp [g] at hres
  rw [hres]
  field_simp [hpi_ne]
  ring

/-- **Example in Section 8 (lines 948–966)**: for $f(z) = \sin(\pi z)$ and every $r > \pi$
(in particular $\pi < r < 2\pi$ as in the paper's example), the first Buck coefficient equals
$C_1 = 1$. -/
theorem buckCoeff_sin_pi {r : ℝ} (hr1 : Real.pi < r) :
    buckCoeff (fun z ↦ Complex.sin (Real.pi * z)) r 1 = 1 := by
  have hr_pos : 0 < r := lt_trans Real.pi_pos hr1
  rw [buckCoeff_def]
  simp only [Nat.cast_one]
  have hcongr :
      (∮ ζ in C(0, r),
        ((1 + (-1 : ℂ) ^ (1 + 1) * Complex.exp ζ) /
          (ζ ^ 2 + ((1 : ℂ) * Real.pi) ^ 2)) *
          Complex.borelTransform (fun z ↦ Complex.sin (Real.pi * z)) ζ) =
      (Real.pi : ℂ) *
        ∮ ζ in C(0, r), (1 + Complex.exp ζ) / (ζ ^ 2 + (Real.pi : ℂ) ^ 2) ^ 2 := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hr_pos.le fun ζ hζ ↦ ?_
    have hζ_norm : ‖ζ‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hgt : ‖(Real.pi : ℂ)‖ < ‖ζ‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hζ_norm]
      exact hr1
    rw [Complex.borelTransform_sin_mul hgt]
    have hsq : (-1 : ℂ) ^ (1 + 1) = 1 := by norm_num
    simp only [hsq, one_mul]
    ring_nf
    rw [inv_pow]
    ring
  rw [hcongr, circleIntegral_one_add_cexp_div_sq hr1]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi_ne]
  rw [Complex.I_sq]
  ring

/-! ### Schoenberg's theorem `Corollary:Schoenberg` (lines 984–993) -/

/-- **Schoenberg's theorem (`Corollary:Schoenberg`, lines 984–991)**:
Let $f \colon \mathbb{C} \to \mathbb{C}$ be an entire function of finite exponential type
$\tau(f) < \infty$ satisfying $f^{(2n)}(0) = f^{(2n)}(1) = 0$ for all $n \in \mathbb{N}$. Setting
$K = \lfloor \tau(f)/\pi \rfloor \in \mathbb{N}$ (so $K\pi \le \tau(f) < (K + 1)\pi$), for every
radius $r \in (\tau(f), (K + 1)\pi)$ and every $z \in \mathbb{C}$ we have
\[
  f(z) = \sum_{k=1}^K C_k \sin(k\pi z)
\]
with $C_1, \dots, C_K$ given by `\eqref{Equation:Ck}`. -/
theorem schoenberg_sin_expansion {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hτ : Complex.exponentialType f < ⊤)
    (hzero : ∀ n : ℕ, iteratedDeriv (2 * n) f 0 = 0 ∧ iteratedDeriv (2 * n) f 1 = 0) :
    let K : ℕ := ⌊(Complex.exponentialType f).toReal / Real.pi⌋₊
    ENNReal.ofReal ((K : ℝ) * Real.pi) ≤ Complex.exponentialType f ∧
    Complex.exponentialType f < ENNReal.ofReal (((K + 1 : ℕ) : ℝ) * Real.pi) ∧
    ∀ {r : ℝ}, Complex.exponentialType f < ENNReal.ofReal r →
      r < ((K + 1 : ℕ) : ℝ) * Real.pi →
      ∀ z : ℂ, f z =
        ∑ k ∈ Finset.Icc 1 K, buckCoeff f r k * Complex.sin ((k : ℂ) * Real.pi * z) := by
  intro K
  have hτ_eq : Complex.exponentialType f = ENNReal.ofReal (Complex.exponentialType f).toReal :=
    (ENNReal.ofReal_toReal hτ.ne).symm
  have hq_nn : 0 ≤ (Complex.exponentialType f).toReal / Real.pi :=
    div_nonneg ENNReal.toReal_nonneg Real.pi_pos.le
  have hK_le : (K : ℝ) ≤ (Complex.exponentialType f).toReal / Real.pi :=
    Nat.floor_le hq_nn
  have hlt_K1 : (Complex.exponentialType f).toReal / Real.pi < (K : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hK_pi_le : (K : ℝ) * Real.pi ≤ (Complex.exponentialType f).toReal :=
    (le_div_iff₀ Real.pi_pos).mp hK_le
  have hτ_lt_K1_pi : (Complex.exponentialType f).toReal < ((K + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast
    exact (div_lt_iff₀ Real.pi_pos).mp hlt_K1
  refine ⟨?_, ?_, fun {r} hτr hrK z ↦ ?_⟩
  · rw [hτ_eq]
    exact ENNReal.ofReal_le_ofReal hK_pi_le
  · rw [hτ_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hτ_lt_K1_pi
  · obtain ⟨_, _, hexp⟩ := buck_expansion hf hτr hrK z
    simp only [hzero, zero_mul, tsum_zero, add_zero, zero_add] at hexp
    exact hexp

private lemma exponentialType_finset_sum_sin_pi {S : Finset ℕ} (hS : S.Nonempty)
    {C : ℕ → ℂ} (hC : ∀ k ∈ S, C k ≠ 0) :
    Complex.exponentialType
        (fun z : ℂ ↦ ∑ k ∈ S, C k * Complex.sin ((k : ℂ) * Real.pi * z)) =
      ENNReal.ofReal ((S.max' hS : ℝ) * Real.pi) := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a T ha ih =>
    have hfun : (fun z : ℂ ↦ ∑ k ∈ insert a T, C k * Complex.sin ((k : ℂ) * Real.pi * z)) =
        fun z : ℂ ↦ C a * Complex.sin ((a : ℂ) * Real.pi * z) +
          ∑ k ∈ T, C k * Complex.sin ((k : ℂ) * Real.pi * z) := by
      ext z
      exact Finset.sum_insert ha
    rw [hfun]
    have ha_cont : Continuous (fun z : ℂ ↦ C a * Complex.sin ((a : ℂ) * Real.pi * z)) :=
      ((Complex.differentiable_sin.comp
        ((differentiable_const _).mul differentiable_id)).const_mul _).continuous
    have ha_type : Complex.exponentialType
        (fun z : ℂ ↦ C a * Complex.sin ((a : ℂ) * Real.pi * z)) =
        ENNReal.ofReal ((a : ℝ) * Real.pi) := by
      rw [Complex.exponentialType_const_mul (hC a (Finset.mem_insert_self a T)),
        Complex.exponentialType_sin_pi_mul_nat a]
    rcases T.eq_empty_or_nonempty with rfl | hT
    · have hzero_fn : (fun z : ℂ ↦ C a * Complex.sin ((a : ℂ) * Real.pi * z) +
          ∑ k ∈ (∅ : Finset ℕ), C k * Complex.sin ((k : ℂ) * Real.pi * z)) =
          fun z : ℂ ↦ C a * Complex.sin ((a : ℂ) * Real.pi * z) := by
        ext z; simp
      have hmax : (insert a (∅ : Finset ℕ)).max' hS = a := Finset.max'_singleton a
      rw [hzero_fn, hmax]
      exact ha_type
    · have hT_cont : Continuous
          (fun z : ℂ ↦ ∑ k ∈ T, C k * Complex.sin ((k : ℂ) * Real.pi * z)) :=
        (Differentiable.fun_sum fun k _ ↦ (Complex.differentiable_sin.comp
          ((differentiable_const _).mul differentiable_id)).const_mul _).continuous
      have hT_type := ih hT fun k hk ↦ hC k (Finset.mem_insert_of_mem hk)
      have hne_idx : a ≠ T.max' hT := fun h ↦ ha (h ▸ Finset.max'_mem T hT)
      have hne_type : Complex.exponentialType
          (fun z : ℂ ↦ C a * Complex.sin ((a : ℂ) * Real.pi * z)) ≠
          Complex.exponentialType
          (fun z : ℂ ↦ ∑ k ∈ T, C k * Complex.sin ((k : ℂ) * Real.pi * z)) := by
        rw [ha_type, hT_type]
        intro hEq
        have hreal : (a : ℝ) * Real.pi = (T.max' hT : ℝ) * Real.pi :=
          (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hEq
        have hnat : a = T.max' hT :=
          Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hreal)
        exact hne_idx hnat
      rw [Complex.exponentialType_add_eq_max_of_ne ha_cont hT_cont hne_type, ha_type, hT_type,
        ← ENNReal.ofReal_max, Finset.max'_insert]
      · refine congrArg ENNReal.ofReal ?_
        rw [← max_mul_of_nonneg _ _ Real.pi_pos.le, Nat.cast_max]

/-- **Side result of Corollary (, line 993)**:
any entire function $f$ of finite exponential type satisfying $f^{(2n)}(0) = f^{(2n)}(1) = 0$ for
all $n \in \mathbb{N}$ has exponential type equal to an integer multiple $m\pi$
($m \in \mathbb{N}$). -/
theorem schoenberg_exponentialType_eq_nat_mul_pi {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hτ : Complex.exponentialType f < ⊤)
    (hzero : ∀ n : ℕ, iteratedDeriv (2 * n) f 0 = 0 ∧ iteratedDeriv (2 * n) f 1 = 0) :
    ∃ m : ℕ, Complex.exponentialType f = ENNReal.ofReal ((m : ℝ) * Real.pi) := by
  obtain ⟨_, hτ_lt, hexp⟩ := schoenberg_sin_expansion hf hτ hzero
  set K : ℕ := ⌊(Complex.exponentialType f).toReal / Real.pi⌋₊
  have hτ_eq : Complex.exponentialType f = ENNReal.ofReal (Complex.exponentialType f).toReal :=
    (ENNReal.ofReal_toReal hτ.ne).symm
  have hτ_lt_real : (Complex.exponentialType f).toReal < ((K + 1 : ℕ) : ℝ) * Real.pi := by
    rw [hτ_eq] at hτ_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hτ_lt
  let r : ℝ := ((Complex.exponentialType f).toReal + ((K + 1 : ℕ) : ℝ) * Real.pi) / 2
  have hτr : Complex.exponentialType f < ENNReal.ofReal r := by
    rw [hτ_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by
      have : 0 ≤ (Complex.exponentialType f).toReal := ENNReal.toReal_nonneg
      have : 0 < ((K + 1 : ℕ) : ℝ) * Real.pi := by positivity
      dsimp [r]; linarith)).mpr (by dsimp [r]; linarith)
  have hrK : r < ((K + 1 : ℕ) : ℝ) * Real.pi := by dsimp [r]; linarith
  let S : Finset ℕ := (Finset.Icc 1 K).filter (fun k ↦ buckCoeff f r k ≠ 0)
  have hf_eq : f = fun z : ℂ ↦ ∑ k ∈ S, buckCoeff f r k * Complex.sin ((k : ℂ) * Real.pi * z) := by
    ext z
    rw [hexp hτr hrK z]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hkS ↦ ?_
    simp only [S, Finset.mem_filter, not_and, not_not] at hkS
    have hk0 : buckCoeff f r k = 0 := hkS ‹_›
    simp [hk0]
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨0, ?_⟩
    have hf0 : f = fun _ : ℂ ↦ 0 := by
      ext z
      rw [hf_eq, hS]
      simp
    rw [Complex.exponentialType_congr (fun z ↦ congrFun hf0 z),
      Complex.exponentialType_const]
    simp
  · refine ⟨S.max' hS, ?_⟩
    rw [Complex.exponentialType_congr (fun z ↦ congrFun hf_eq z)]
    exact exponentialType_finset_sum_sin_pi hS fun k hk ↦ (Finset.mem_filter.mp hk).2

end Papers.arxiv_2303_04514.Lidstone
