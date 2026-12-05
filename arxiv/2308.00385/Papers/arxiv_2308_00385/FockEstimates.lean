module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
import PaperLib.Analysis.Gabor.ShortTimeFourier
import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Auxiliary Fock Space Estimates and Zero-Perturbation Bounds

This module formalizes Section 5 (`main.tex:691-1049`, `arXiv:2308.00385`, dated 2025-03-06) of
Philipp Grohs, Lukas Liehr, and Martin Rathmair's *"Phase retrieval in Fock space and
perturbation of Liouville sets"*, establishing all auxiliary analytic and reproducing-kernel
estimates under standard Lean axioms.

## Main declarations

- `phaseEquiv_of_wronskian_product_eq_zero` (Proposition `lma:uniqueness_lemma`):
  Wronskian-product vanishing on `ℂ` together with equal moduli on a Fock uniqueness set implies
  global phase equivalence.
- `euclidNormSq`, `euclidNorm`, `fockKernelDist_eq_sqrt`, `fockKernelDist_le_of_euclidNorm`,
  `fockKernelDist1_eq_sqrt`, `fockKernelDist1_le` (Lemma `lem:estdist`): exact kernel metric
  formula and Euclidean upper bound on `ℂ^d` and `ℂ`.
- `abs_re_le_norm_mul_fockKernelDist` (Lemma `lem:realpartest`): Lipschitz bound on real parts
  from a zero of `Re G`.
- `norm_deriv_bargmannFock_le`: Haslinger's pointwise bound on `‖F'(w)‖` in `BargmannFockSpace α`.
- `fPrimeFStar_mem_multiFock_and_norm_le` (Lemma `lem:FprimeFbarest`): holomorphic extension of
  `F' \bar F` into `MultiBargmannFockSpace β 2` for `β > 2α` with explicit norm estimate.
- `dirDeriv_norm_sq_sub_norm_sq`, `zeroPerturbation_bound` (Proposition `prop:zeroperturbation`):
  quantitative bound on `‖(F' \bar F - H' \bar H)(z₀)‖` from nearby directional zeros.
- `isFockLiouvilleSet_of_isFClose` (Lemma `lma:liouville_invariance`): stability of Fock
  Liouville sets under exponentially decaying perturbations `exp (-γ |z|²)` (`γ > α / 2`).
- `fPrime_sub_conj_mul_memLp`, `wronskian_mem_fock_two_mul`:
  `F'(z) - α \bar z F(z) ∈ L²(μ_α)` and `F H' - F' H ∈ BargmannFockSpace (2 * α)`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 5 (`main.tex:691-1049`):
  - `\label{lma:uniqueness_lemma}` (`main.tex:697-710`):
    `phaseEquiv_of_wronskian_product_eq_zero`.
  - `\label{lem:estdist}` (`main.tex:752-755`, `757-803`): `fockKernelDist_eq_sqrt`,
    `fockKernelDist_le_of_euclidNorm`, `fockKernelDist1_eq_sqrt`, `fockKernelDist1_le`.
  - `\label{lem:realpartest}` (`main.tex:806-822`): `abs_re_le_norm_mul_fockKernelDist`.
  - Haslinger derivative bound (`main.tex:842-845`): `norm_deriv_bargmannFock_le`.
  - `\label{lem:FprimeFbarest}` (`main.tex:828-870`): `fPrimeFStar_mem_multiFock_and_norm_le`.
  - `\label{prop:zeroperturbation}` (`main.tex:735-749`, `873-997`):
    `dirDeriv_norm_sq_sub_norm_sq`, `zeroPerturbation_bound`.
  - `\label{lma:liouville_invariance}` (`main.tex:1002-1019`): `isFockLiouvilleSet_of_isFClose`.
  - `\label{lem:Fprimegrowth}` (`main.tex:1025-1049`): `fPrime_sub_conj_mul_memLp`,
    `wronskian_mem_fock_two_mul`.

-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Papers.arxiv_2308_00385

scoped instance instFactTwoMulPos (α : ℝ) [hα : Fact (0 < α)] : Fact (0 < 2 * α) :=
  ⟨by linarith [hα.out]⟩

/-! ### 1. First Uniqueness Statement (Proposition `lma:uniqueness_lemma`) -/

private lemma entire_mul_eq_zero_iff {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hfg : ∀ z : ℂ, f z * g z = 0) :
    (∀ z : ℂ, f z = 0) ∨ (∀ z : ℂ, g z = 0) := by
  by_cases hf0 : ∀ z : ℂ, f z = 0
  · exact Or.inl hf0
  · right
    push Not at hf0
    obtain ⟨z₀, hz₀⟩ := hf0
    have hne : ∀ᶠ z in 𝓝 z₀, f z ≠ 0 := hf.continuous.continuousAt.eventually_ne hz₀
    have hgz₀ : g =ᶠ[𝓝 z₀] 0 := hne.mono fun z hz ↦ (mul_eq_zero.mp (hfg z)).resolve_left hz
    have han : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
    exact fun z ↦ han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z₀) hgz₀ (Set.mem_univ z)

private lemma phaseEquiv_of_wronskian_eq_zero {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ}
    (hΛ : Complex.IsFockUniquenessSet α Λ) {F H : Complex.BargmannFockSpace α}
    (habs : ∀ l ∈ Λ, ‖F l‖ = ‖H l‖) (hF0 : ¬ ∀ z : ℂ, F z = 0)
    (hW : ∀ z : ℂ, F z * deriv (H : ℂ → ℂ) z - deriv (F : ℂ → ℂ) z * H z = 0) :
    Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ) := by
  push Not at hF0
  obtain ⟨z₀, hz₀⟩ := hF0
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_ne_fun F.continuous continuous_const) z₀ hz₀
  let c : ℂ := H z₀ / F z₀
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ H z / F z) (Metric.ball z₀ r) :=
    fun z hz ↦ ((H.differentiable z).div (F.differentiable z) (hball hz)).differentiableWithinAt
  have hfderiv : ∀ z ∈ Metric.ball z₀ r,
      fderivWithin ℂ (fun w : ℂ ↦ H w / F w) (Metric.ball z₀ r) z = 0 := by
    intro z hz
    have hd : HasDerivAt (fun w : ℂ ↦ H w / F w)
        ((deriv (H : ℂ → ℂ) z * F z - H z * deriv (F : ℂ → ℂ) z) / F z ^ 2) z :=
      (H.differentiable z).hasDerivAt.div (F.differentiable z).hasDerivAt (hball hz)
    have hnum : deriv (H : ℂ → ℂ) z * F z - H z * deriv (F : ℂ → ℂ) z = 0 := by
      have := hW z
      linear_combination this
    rw [hnum, zero_div] at hd
    simpa using hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (Metric.isOpen_ball.uniqueDiffWithinAt hz)
  have hconst : ∀ z ∈ Metric.ball z₀ r, H z - c * F z = 0 := by
    intro z hz
    have hval := Convex.is_const_of_fderivWithin_eq_zero (convex_ball z₀ r) hdiff hfderiv hz
      (Metric.mem_ball_self hr_pos)
    rw [div_eq_iff (hball hz)] at hval
    linear_combination hval
  have hev : (fun z : ℂ ↦ H z - c * F z) =ᶠ[𝓝 z₀] 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr_pos) hconst
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ H z - c * F z) Set.univ :=
    (H.differentiable.sub (F.differentiable.const_mul c)).differentiableOn.analyticOnNhd
      isOpen_univ
  have hH_eq : ∀ z : ℂ, H z = c * F z := fun z ↦ by
    have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z₀) hev (Set.mem_univ z)
    exact sub_eq_zero.mp hz
  have hFne : F ≠ 0 := fun h ↦ hz₀ (by simp [h])
  have hex : ∃ l ∈ Λ, F l ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hFne ((Complex.isFockUniquenessSet_iff).mp hΛ F hnone)
  obtain ⟨l, hlΛ, hl0⟩ := hex
  have hnorm_c : ‖c‖ = 1 := by
    have h1 := habs l hlΛ
    rw [hH_eq l, norm_mul] at h1
    have hFl_pos : 0 < ‖F l‖ := norm_pos_iff.mpr hl0
    nlinarith
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_c]; exact one_ne_zero)
  refine Gabor.phaseEquiv_of_const_mul_unit_norm (c := c⁻¹) (by simp [hnorm_c]) fun z ↦ ?_
  rw [hH_eq z, inv_mul_cancel_left₀ hc0]

/-- If `Λ` is a uniqueness set for `BargmannFockSpace α`, `F, H ∈ BargmannFockSpace α` have equal
modulus on `Λ`, and `F * H * (F * H' - F' * H) = 0` on `ℂ`, then `F` and `H` are
phase-equivalent. -/
theorem phaseEquiv_of_wronskian_product_eq_zero {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ}
    (hΛ : Complex.IsFockUniquenessSet α Λ) {F H : Complex.BargmannFockSpace α}
    (habs : ∀ l ∈ Λ, ‖F l‖ = ‖H l‖)
    (hG : ∀ z : ℂ,
      F z * H z * (F z * deriv (H : ℂ → ℂ) z - deriv (F : ℂ → ℂ) z * H z) = 0) :
    Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ) := by
  have hWdiff : Differentiable ℂ
      (fun z : ℂ ↦ F z * deriv (H : ℂ → ℂ) z - deriv (F : ℂ → ℂ) z * H z) :=
    (F.differentiable.mul H.differentiable.deriv).sub
      (F.differentiable.deriv.mul H.differentiable)
  rcases entire_mul_eq_zero_iff (F.differentiable.mul H.differentiable) hWdiff hG with hFH | hW
  · rcases entire_mul_eq_zero_iff F.differentiable H.differentiable hFH with hF0 | hH0
    · have hH_on : ∀ l ∈ Λ, H l = 0 := fun l hl ↦ by
        simpa [hF0 l] using (habs l hl).symm
      have hH_zero : H = 0 := (Complex.isFockUniquenessSet_iff).mp hΛ H hH_on
      exact Gabor.phaseEquiv_iff.mpr ⟨0, fun z ↦ by simp [hF0 z, hH_zero]⟩
    · have hF_on : ∀ l ∈ Λ, F l = 0 := fun l hl ↦ by
        simpa [hH0 l] using habs l hl
      have hF_zero : F = 0 := (Complex.isFockUniquenessSet_iff).mp hΛ F hF_on
      exact Gabor.phaseEquiv_iff.mpr ⟨0, fun z ↦ by simp [hF_zero, hH0 z]⟩
  · by_cases hF0 : ∀ z : ℂ, F z = 0
    · have hH_on : ∀ l ∈ Λ, H l = 0 := fun l hl ↦ by
        simpa [hF0 l] using (habs l hl).symm
      have hH_zero : H = 0 := (Complex.isFockUniquenessSet_iff).mp hΛ H hH_on
      exact Gabor.phaseEquiv_iff.mpr ⟨0, fun z ↦ by simp [hF0 z, hH_zero]⟩
    · exact phaseEquiv_of_wronskian_eq_zero hΛ habs hF0 hW

/-! ### 2. Euclidean Norm on `Fin d → ℂ` and Kernel Distance Estimates (`lem:estdist`) -/

/-- Squared Euclidean norm `∑ i, ‖z i‖ ^ 2` on `Fin d → ℂ`. -/
def euclidNormSq {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, ‖z i‖ ^ 2

/-- Definitional equation for `euclidNormSq`. -/
theorem euclidNormSq_def {d : ℕ} (z : Fin d → ℂ) :
    euclidNormSq z = ∑ i : Fin d, ‖z i‖ ^ 2 := by rfl

/-- Evaluation of `euclidNormSq`. -/
@[simp, grind =]
theorem euclidNormSq_apply {d : ℕ} (z : Fin d → ℂ) :
    euclidNormSq z = ∑ i : Fin d, ‖z i‖ ^ 2 := by rfl

/-- Nonnegativity of `euclidNormSq`. -/
theorem euclidNormSq_nonneg {d : ℕ} (z : Fin d → ℂ) : 0 ≤ euclidNormSq z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean norm `√(∑ i, ‖z i‖ ^ 2)` on `Fin d → ℂ` (distinct from the Pi sup-norm). -/
def euclidNorm {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  Real.sqrt (euclidNormSq z)

/-- Definitional equation for `euclidNorm`. -/
theorem euclidNorm_def {d : ℕ} (z : Fin d → ℂ) :
    euclidNorm z = Real.sqrt (euclidNormSq z) := by rfl

/-- Evaluation of `euclidNorm`. -/
@[simp, grind =]
theorem euclidNorm_apply {d : ℕ} (z : Fin d → ℂ) :
    euclidNorm z = Real.sqrt (euclidNormSq z) := by rfl

/-- Nonnegativity of `euclidNorm`. -/
theorem euclidNorm_nonneg {d : ℕ} (z : Fin d → ℂ) : 0 ≤ euclidNorm z :=
  Real.sqrt_nonneg _

/-- Squaring `euclidNorm` recovers `euclidNormSq`. -/
theorem sq_euclidNorm {d : ℕ} (z : Fin d → ℂ) : euclidNorm z ^ 2 = euclidNormSq z :=
  Real.sq_sqrt (euclidNormSq_nonneg z)

/-- Symmetry of `euclidNorm (z - w)`. -/
theorem euclidNorm_sub_rev {d : ℕ} (z w : Fin d → ℂ) :
    euclidNorm (z - w) = euclidNorm (w - z) := by
  simp only [euclidNorm_apply, euclidNormSq_apply, Pi.sub_apply, norm_sub_rev]

private lemma inner_multiFockKernel {α : ℝ} [Fact (0 < α)] {d : ℕ} (z w : Fin d → ℂ) :
    ⟪Complex.multiFockKernel α z, Complex.multiFockKernel α w⟫_ℂ =
      Complex.exp ((α : ℂ) * ∑ i : Fin d, z i * starRingEnd ℂ (w i)) := by
  rw [Complex.inner_multiFockKernel_left, Complex.multiFockKernel_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma norm_multiFockKernel_sq {α : ℝ} [Fact (0 < α)] {d : ℕ} (z : Fin d → ℂ) :
    ‖Complex.multiFockKernel α z‖ ^ 2 = Real.exp (α * ∑ i : Fin d, ‖z i‖ ^ 2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_multiFockKernel]
  have hexp : (α : ℂ) * ∑ i : Fin d, z i * starRingEnd ℂ (z i) =
      ((α * ∑ i : Fin d, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hexp, ← Complex.ofReal_exp]
  exact Complex.ofReal_re _

/-- Exact square-root formula for `fockKernelDist α z w`. -/
theorem fockKernelDist_eq_sqrt {α : ℝ} [Fact (0 < α)] {d : ℕ} (z w : Fin d → ℂ) :
    fockKernelDist α z w = Real.sqrt (Real.exp (α * ∑ i : Fin d, ‖z i‖ ^ 2) -
      2 * (Complex.exp ((α : ℂ) * ∑ i : Fin d, z i * starRingEnd ℂ (w i))).re +
      Real.exp (α * ∑ i : Fin d, ‖w i‖ ^ 2)) := by
  rw [← Real.sqrt_sq (fockKernelDist_nonneg α z w), fockKernelDist_apply,
    norm_sub_sq (𝕜 := ℂ), norm_multiFockKernel_sq, norm_multiFockKernel_sq,
    inner_multiFockKernel]
  rfl

private lemma exp_one_lt_272 : Real.exp 1 < 2.72 := by
  have hb := Real.exp_bound (x := 1) (by norm_num) (by norm_num : 0 < 4)
  have hsum : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / m.factorial) = 8 / 3 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hsum, abs_one, one_pow, one_mul, abs_le] at hb
  linarith

private lemma norm_exp_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖Complex.exp u - 1‖ ≤ (Real.exp 1 - 1) * ‖u‖ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * u))
        (u * Complex.exp ((t : ℂ) * u)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t := by
      simpa using (Complex.ofRealCLM.hasDerivAt).mul_const u
    simpa [mul_comm] using hlin.cexp
  have hint : IntervalIntegrable (fun s : ℝ ↦ u * Complex.exp ((s : ℂ) * u)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hnorm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖u * Complex.exp ((t : ℂ) * u)‖ ≤ ‖u‖ * Real.exp t := fun t ht ↦ by
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg u)
    calc t * u.re ≤ t * ‖u‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm u) ht.1
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hu ht.1
      _ = t := mul_one t
  have hint_exp : IntervalIntegrable (fun t : ℝ ↦ ‖u‖ * Real.exp t) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  calc ‖∫ s in (0 : ℝ)..1, u * Complex.exp ((s : ℂ) * u)‖
      ≤ ∫ s in (0 : ℝ)..1, ‖u * Complex.exp ((s : ℂ) * u)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, ‖u‖ * Real.exp s :=
        intervalIntegral.integral_mono_on zero_le_one hint.norm hint_exp hnorm_le
    _ = ‖u‖ * (Real.exp 1 - 1) := by
        rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
    _ = (Real.exp 1 - 1) * ‖u‖ := mul_comm _ _

private lemma real_exp_sub_one_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ (Real.exp 1 - 1) * t := by
  have h := norm_exp_sub_one_le (u := (t : ℂ)) (by simpa [abs_of_nonneg ht0] using ht1)
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht0)),
    Real.norm_of_nonneg ht0] at h
  exact h

private lemma real_exp_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (2 * x) ≤ 1 + (Real.exp 2 - 1) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [mul_comm x 2] at hconv
  linarith

private lemma fockKernelDist_le_two_mul_of_euclidNorm {α : ℝ} [hα : Fact (0 < α)] {d : ℕ}
    {z w : Fin d → ℂ} (h1 : euclidNorm (z - w) ≤ (Real.sqrt α)⁻¹)
    (h2 : α * euclidNorm z * euclidNorm (z - w) ≤ 1) :
    fockKernelDist α z w ≤
      2 * euclidNorm (z - w) * Real.exp (α * euclidNormSq z / 2) *
        (α * euclidNorm z + Real.sqrt α) := by
  have hα_pos : 0 < α := hα.out
  let δ : Fin d → ℂ := w - z
  have hδ_norm : euclidNorm δ = euclidNorm (z - w) := euclidNorm_sub_rev w z
  have hδ_sq : euclidNormSq δ = euclidNormSq (z - w) := by
    rw [← sq_euclidNorm δ, hδ_norm, sq_euclidNorm]
  let s : ℂ := ∑ i : Fin d, z i * starRingEnd ℂ (δ i)
  have hzw : ∑ i : Fin d, z i * starRingEnd ℂ (w i) = (euclidNormSq z : ℂ) + s := by
    have hterm : ∀ i : Fin d, z i * starRingEnd ℂ (w i) =
        (‖z i‖ ^ 2 : ℂ) + z i * starRingEnd ℂ (δ i) := fun i ↦ by
      have hw : w i = z i + δ i := by simp [δ]
      rw [hw, map_add, mul_add, mul_comm (z i) (starRingEnd ℂ (z i)), Complex.conj_mul',
        ← Complex.ofReal_pow]
    simp_rw [hterm, Finset.sum_add_distrib, euclidNormSq_apply]
    push_cast
    rfl
  have hw_sq : euclidNormSq w = euclidNormSq z + 2 * s.re + euclidNormSq δ := by
    have hterm : ∀ i : Fin d, ‖w i‖ ^ 2 =
        ‖z i‖ ^ 2 + 2 * (z i * starRingEnd ℂ (δ i)).re + ‖δ i‖ ^ 2 := fun i ↦ by
      have hw : w i = z i + δ i := by simp [δ]
      rw [hw]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [euclidNormSq_apply, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Complex.re_sum]
  let A : ℝ := ‖Complex.exp ((α : ℂ) * s) - 1‖ ^ 2 +
    Real.exp (2 * α * s.re) * (Real.exp (α * euclidNormSq δ) - 1)
  have hdist_sq : fockKernelDist α z w ^ 2 = Real.exp (α * euclidNormSq z) * A := by
    rw [fockKernelDist_apply, norm_sub_sq (𝕜 := ℂ), norm_multiFockKernel_sq,
      norm_multiFockKernel_sq, inner_multiFockKernel, ← euclidNormSq_apply z,
      ← euclidNormSq_apply w, hzw, hw_sq, mul_add, Complex.exp_add,
      show (α : ℂ) * (euclidNormSq z : ℂ) = ((α * euclidNormSq z : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp, RCLike.re_to_complex, Complex.re_ofReal_mul,
      show α * (euclidNormSq z + 2 * s.re + euclidNormSq δ) =
        α * euclidNormSq z + (2 * α * s.re + α * euclidNormSq δ) by ring,
      Real.exp_add]
    have hnorm_exp_sq : ‖Complex.exp ((α : ℂ) * s)‖ ^ 2 = Real.exp (2 * α * s.re) := by
      rw [Complex.norm_exp, ← Real.exp_nat_mul]
      congr 1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hA_expand : A = 1 - 2 * (Complex.exp ((α : ℂ) * s)).re +
        Real.exp (2 * α * s.re + α * euclidNormSq δ) := by
      dsimp only [A]
      have hsub1 : ‖Complex.exp ((α : ℂ) * s) - 1‖ ^ 2 =
          ‖Complex.exp ((α : ℂ) * s)‖ ^ 2 - 2 * (Complex.exp ((α : ℂ) * s)).re + 1 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
        ring
      rw [hsub1, hnorm_exp_sq, mul_sub, mul_one, ← Real.exp_add]
      ring
    rw [hA_expand]
    ring
  have hs_norm : ‖s‖ ≤ euclidNorm z * euclidNorm δ := by
    calc ‖s‖ ≤ ∑ i : Fin d, ‖z i * starRingEnd ℂ (δ i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, ‖z i‖ * ‖δ i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, Complex.norm_conj]
      _ ≤ Real.sqrt (∑ i : Fin d, ‖z i‖ ^ 2) * Real.sqrt (∑ i : Fin d, ‖δ i‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = euclidNorm z * euclidNorm δ := rfl
  let x : ℝ := α * euclidNorm z * euclidNorm δ
  let y : ℝ := Real.sqrt α * euclidNorm δ
  have hx0 : 0 ≤ x :=
    mul_nonneg (mul_nonneg hα_pos.le (euclidNorm_nonneg z)) (euclidNorm_nonneg δ)
  have hx1 : x ≤ 1 := by dsimp only [x]; rw [hδ_norm]; exact h2
  have hy0 : 0 ≤ y := mul_nonneg (Real.sqrt_nonneg α) (euclidNorm_nonneg δ)
  have hy1 : y ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hδ_norm.symm ▸ h1) (Real.sqrt_nonneg α)
    rwa [mul_inv_cancel₀ (Real.sqrt_pos.mpr hα_pos).ne'] at this
  have hαs_le : ‖(α : ℂ) * s‖ ≤ x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
    calc α * ‖s‖ ≤ α * (euclidNorm z * euclidNorm δ) :=
          mul_le_mul_of_nonneg_left hs_norm hα_pos.le
      _ = x := by ring
  have hαs1 : ‖(α : ℂ) * s‖ ≤ 1 := hαs_le.trans hx1
  have he1 : Real.exp 1 - 1 < 1.72 := by linarith [exp_one_lt_272]
  have he2 : Real.exp 2 - 1 < 6.4 := by
    have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [exp_one_lt_272, Real.exp_pos 1]
  have hterm1 : ‖Complex.exp ((α : ℂ) * s) - 1‖ ^ 2 ≤ 2.96 * x ^ 2 := by
    have hle := (norm_exp_sub_one_le hαs1).trans
      (mul_le_mul_of_nonneg_left hαs_le (sub_nonneg.mpr (Real.one_le_exp zero_le_one)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow] at hsq
    have hconst : (Real.exp 1 - 1) ^ 2 ≤ 2.96 := by
      nlinarith [exp_one_lt_272, Real.one_le_exp zero_le_one]
    exact hsq.trans (mul_le_mul_of_nonneg_right hconst (sq_nonneg x))
  have hre_le : α * s.re ≤ x := by
    calc α * s.re ≤ α * ‖s‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm s) hα_pos.le
      _ ≤ α * (euclidNorm z * euclidNorm δ) := mul_le_mul_of_nonneg_left hs_norm hα_pos.le
      _ = x := by ring
  have hterm2_exp : Real.exp (2 * α * s.re) ≤ 1 + 6.4 * x := by
    calc Real.exp (2 * α * s.re) = Real.exp (2 * (α * s.re)) := by ring_nf
      _ ≤ Real.exp (2 * x) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 + (Real.exp 2 - 1) * x := real_exp_two_mul_le hx0 hx1
      _ ≤ 1 + 6.4 * x := by nlinarith
  have hy_sq : α * euclidNormSq δ = y ^ 2 := by
    dsimp only [y]
    rw [mul_pow, Real.sq_sqrt hα_pos.le, sq_euclidNorm]
  have hterm2_sub : Real.exp (α * euclidNormSq δ) - 1 ≤ 1.72 * y ^ 2 := by
    rw [hy_sq]
    have hle := real_exp_sub_one_le (sq_nonneg y) (by nlinarith)
    exact hle.trans (mul_le_mul_of_nonneg_right he1.le (sq_nonneg y))
  have hA_le : A ≤ 4 * (x + y) ^ 2 := by
    have hsub0 : 0 ≤ Real.exp (α * euclidNormSq δ) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα_pos.le (euclidNormSq_nonneg δ)))
    have hmul := mul_le_mul hterm2_exp hterm2_sub hsub0 (by positivity)
    have hy2_le : y ^ 2 ≤ y := by nlinarith
    have hquad : 2.96 * x ^ 2 + (1 + 6.4 * x) * (1.72 * y ^ 2) ≤ 4 * (x + y) ^ 2 := by
      have h104 : 0 ≤ (104 * x - 150.4 * y) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hy2_le (by positivity : 0 ≤ 6.4 * x * 1.72)]
    dsimp only [A]
    linarith [hterm1, hmul, hquad]
  have hxy : x + y = euclidNorm (z - w) * (α * euclidNorm z + Real.sqrt α) := by
    dsimp only [x, y]
    rw [hδ_norm]
    ring
  have hdist_sq_le : fockKernelDist α z w ^ 2 ≤
      (2 * euclidNorm (z - w) * Real.exp (α * euclidNormSq z / 2) *
        (α * euclidNorm z + Real.sqrt α)) ^ 2 := by
    rw [hdist_sq]
    calc Real.exp (α * euclidNormSq z) * A
        ≤ Real.exp (α * euclidNormSq z) * (4 * (x + y) ^ 2) :=
          mul_le_mul_of_nonneg_left hA_le (Real.exp_pos _).le
      _ = (2 * euclidNorm (z - w) * Real.exp (α * euclidNormSq z / 2) *
            (α * euclidNorm z + Real.sqrt α)) ^ 2 := by
          rw [hxy, mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
          norm_num
          ring
  have hrhs_nn : 0 ≤ 2 * euclidNorm (z - w) * Real.exp (α * euclidNormSq z / 2) *
      (α * euclidNorm z + Real.sqrt α) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (euclidNorm_nonneg _))
      (Real.exp_pos _).le) (add_nonneg (mul_nonneg hα_pos.le (euclidNorm_nonneg _))
        (Real.sqrt_nonneg _))
  exact le_of_sq_le_sq hdist_sq_le hrhs_nn

/-- Euclidean upper bound on `fockKernelDist α z w`. -/
theorem fockKernelDist_le_of_euclidNorm {α : ℝ} [hα : Fact (0 < α)] {d : ℕ} {z w : Fin d → ℂ}
    (h1 : euclidNorm (z - w) ≤ (Real.sqrt α)⁻¹)
    (h2 : α * euclidNorm z * euclidNorm (z - w) ≤ 1) :
    fockKernelDist α z w ≤
      4 * euclidNorm (z - w) * Real.exp (α * euclidNormSq z / 2) *
        (α * euclidNorm z + Real.sqrt α) := by
  have hle := fockKernelDist_le_two_mul_of_euclidNorm h1 h2
  have hnonneg : 0 ≤ euclidNorm (z - w) * Real.exp (α * euclidNormSq z / 2) *
      (α * euclidNorm z + Real.sqrt α) :=
    mul_nonneg (mul_nonneg (euclidNorm_nonneg _) (Real.exp_pos _).le)
      (add_nonneg (mul_nonneg hα.out.le (euclidNorm_nonneg _)) (Real.sqrt_nonneg _))
  linarith

/-- Exact square-root formula for the 1D kernel distance `fockKernelDist1 α z w`. -/
theorem fockKernelDist1_eq_sqrt {α : ℝ} [Fact (0 < α)] (z w : ℂ) :
    fockKernelDist1 α z w = Real.sqrt (Real.exp (α * ‖z‖ ^ 2) -
      2 * (Complex.exp ((α : ℂ) * z * starRingEnd ℂ w)).re + Real.exp (α * ‖w‖ ^ 2)) := by
  rw [fockKernelDist1_apply, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ),
    Complex.norm_fockKernel, Complex.norm_fockKernel, Complex.inner_fockKernel,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, RCLike.re_to_complex, Nat.cast_ofNat]
  congr 2 <;> ring_nf

/-- Euclidean upper bound on the 1D kernel distance `fockKernelDist1 α z w`. -/
theorem fockKernelDist1_le {α : ℝ} [Fact (0 < α)] {z w : ℂ}
    (h1 : ‖z - w‖ ≤ (Real.sqrt α)⁻¹) (h2 : α * ‖z‖ * ‖z - w‖ ≤ 1) :
    fockKernelDist1 α z w ≤
      4 * ‖z - w‖ * Real.exp (α * ‖z‖ ^ 2 / 2) * (α * ‖z‖ + Real.sqrt α) := by
  let z1 : Fin 1 → ℂ := fun _ ↦ z
  let w1 : Fin 1 → ℂ := fun _ ↦ w
  have heq : fockKernelDist1 α z w = fockKernelDist α z1 w1 := by
    rw [fockKernelDist1_eq_sqrt, fockKernelDist_eq_sqrt]
    simp [z1, w1, mul_assoc]
  have hnz : euclidNorm z1 = ‖z‖ := by
    simp [euclidNorm_apply, euclidNormSq_apply, z1, Real.sqrt_sq (norm_nonneg z)]
  have hnd : euclidNorm (z1 - w1) = ‖z - w‖ := by
    simp [euclidNorm_apply, euclidNormSq_apply, z1, w1, Real.sqrt_sq (norm_nonneg (z - w))]
  have hsq : euclidNormSq z1 = ‖z‖ ^ 2 := by simp [euclidNormSq_apply, z1]
  rw [heq, ← hnd, ← hsq, ← hnz]
  exact fockKernelDist_le_of_euclidNorm (by rwa [hnd]) (by rwa [hnz, hnd])

/-! ### 3. Real-Part Lipschitz Estimate -/

/-- If `G ∈ MultiBargmannFockSpace α d` satisfies `(G ζ).re = 0`, then
`|(G ζ').re| ≤ ‖G‖ * fockKernelDist α ζ' ζ` for all `ζ' : Fin d → ℂ`. -/
theorem abs_re_le_norm_mul_fockKernelDist {α : ℝ} [Fact (0 < α)] {d : ℕ}
    (G : Complex.MultiBargmannFockSpace α d) {ζ : Fin d → ℂ} (hζ : (G ζ).re = 0)
    (ζ' : Fin d → ℂ) :
    |(G ζ').re| ≤ ‖G‖ * fockKernelDist α ζ' ζ := by
  have hre : (G ζ').re = (G ζ' - G ζ).re := by simp [hζ]
  rw [hre, ← Complex.inner_multiFockKernel_left ζ' G, ← Complex.inner_multiFockKernel_left ζ G,
    ← inner_sub_left]
  calc |(⟪Complex.multiFockKernel α ζ' - Complex.multiFockKernel α ζ, G⟫_ℂ).re|
      ≤ ‖⟪Complex.multiFockKernel α ζ' - Complex.multiFockKernel α ζ, G⟫_ℂ‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖Complex.multiFockKernel α ζ' - Complex.multiFockKernel α ζ‖ * ‖G‖ :=
        norm_inner_le_norm _ _
    _ = ‖G‖ * fockKernelDist α ζ' ζ := by rw [fockKernelDist_apply, mul_comm]

/-! ### 4. Haslinger Derivative Bound -/

/-- Haslinger's derivative estimate:
`‖F'(w)‖ ≤ √(α * (1 + α * ‖w‖²)) * exp (α / 2 * ‖w‖²) * ‖F‖` for `F ∈ BargmannFockSpace α`. -/
theorem norm_deriv_bargmannFock_le {α : ℝ} [hα : Fact (0 < α)]
    (F : Complex.BargmannFockSpace α) (w : ℂ) :
    ‖deriv (F : ℂ → ℂ) w‖ ≤
      Real.sqrt (α * (1 + α * ‖w‖ ^ 2)) * Real.exp (α / 2 * ‖w‖ ^ 2) * ‖F‖ := by
  have hα_pos : 0 < α := hα.out
  let G : Complex.BargmannFockSpace α := Complex.weylTranslation α (-w) F
  have hG_norm : ‖G‖ = ‖F‖ := (Complex.weylTranslation α (-w)).norm_map F
  let c : ℂ := Complex.exp (-((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ))
  have hG_eq : (G : ℂ → ℂ) = fun z : ℂ ↦
      F (z + w) * Complex.exp (-(α : ℂ) * starRingEnd ℂ w * z -
        ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) := by
    funext z
    dsimp only [G]
    rw [Complex.weylTranslation_apply, sub_neg_eq_add, map_neg, norm_neg]
    ring_nf
  have hG0 : G 0 = F w * c := by
    rw [congrFun hG_eq 0, zero_add, mul_zero, zero_sub]
  have hF_shift : HasDerivAt (fun z : ℂ ↦ F (z + w)) (deriv (F : ℂ → ℂ) w) 0 := by
    have hd1 : HasDerivAt (fun z : ℂ ↦ z + w) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).add_const w
    have hcomp : HasDerivAt ((F : ℂ → ℂ) ∘ fun z : ℂ ↦ z + w)
        (deriv (F : ℂ → ℂ) (0 + w) * 1) 0 :=
      ((F.differentiable (0 + w)).hasDerivAt).comp 0 hd1
    rw [zero_add, mul_one] at hcomp
    exact hcomp
  have hexp_deriv : HasDerivAt
      (fun z : ℂ ↦ Complex.exp (-(α : ℂ) * starRingEnd ℂ w * z - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)))
      ((-(α : ℂ) * starRingEnd ℂ w) * c) 0 := by
    have hlin : HasDerivAt
        (fun z : ℂ ↦ -(α : ℂ) * starRingEnd ℂ w * z - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ))
        (-(α : ℂ) * starRingEnd ℂ w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-(α : ℂ) * starRingEnd ℂ w)).sub_const
        ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)
    simpa [c, mul_comm] using hlin.cexp
  have hG_deriv : deriv (G : ℂ → ℂ) 0 =
      (deriv (F : ℂ → ℂ) w - (α : ℂ) * starRingEnd ℂ w * F w) * c := by
    have hmul : HasDerivAt (G : ℂ → ℂ)
        (deriv (F : ℂ → ℂ) w * Complex.exp (-(α : ℂ) * starRingEnd ℂ w * 0 -
            ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) +
          F (0 + w) * (-(α : ℂ) * starRingEnd ℂ w * c)) 0 := by
      rw [hG_eq]
      exact hF_shift.mul hexp_deriv
    rw [hmul.deriv]
    simp only [zero_add, mul_zero, zero_sub]
    dsimp only [c]
    ring
  have hcomb : deriv (F : ℂ → ℂ) w * c =
      deriv (G : ℂ → ℂ) 0 + (α : ℂ) * starRingEnd ℂ w * G 0 := by
    rw [hG_deriv, hG0]
    ring
  have hsum := sum_le_hasSum (Finset.range 2) (fun n _ ↦ by positivity)
    (Complex.BargmannFockSpace.hasSum_taylor_norm_sq G)
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one,
    iteratedDeriv_zero, iteratedDeriv_one] at hsum
  rw [hG_norm] at hsum
  have hc_norm : ‖c‖ = Real.exp (-(α / 2 * ‖w‖ ^ 2)) := by
    dsimp only [c]
    rw [Complex.norm_exp, ← Complex.ofReal_neg, Complex.ofReal_re]
  have hnorm_comb : ‖deriv (F : ℂ → ℂ) w‖ * Real.exp (-(α / 2 * ‖w‖ ^ 2)) ≤
      ‖deriv (G : ℂ → ℂ) 0‖ + (α * ‖w‖) * ‖G 0‖ := by
    calc ‖deriv (F : ℂ → ℂ) w‖ * Real.exp (-(α / 2 * ‖w‖ ^ 2))
        = ‖deriv (F : ℂ → ℂ) w * c‖ := by rw [norm_mul, hc_norm]
      _ = ‖deriv (G : ℂ → ℂ) 0 + (α : ℂ) * starRingEnd ℂ w * G 0‖ := by rw [hcomb]
      _ ≤ ‖deriv (G : ℂ → ℂ) 0‖ + ‖(α : ℂ) * starRingEnd ℂ w * G 0‖ := norm_add_le _ _
      _ = ‖deriv (G : ℂ → ℂ) 0‖ + (α * ‖w‖) * ‖G 0‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
            Complex.norm_conj]
  let u : ℝ := ‖deriv (G : ℂ → ℂ) 0‖ / Real.sqrt α
  let v : ℝ := ‖G 0‖
  have huv_sq : u ^ 2 + v ^ 2 ≤ ‖F‖ ^ 2 := by
    have hu_sq : u ^ 2 = ‖deriv (G : ℂ → ℂ) 0‖ ^ 2 / α := by
      dsimp only [u]
      rw [div_pow, Real.sq_sqrt hα_pos.le]
    linarith [hsum, hu_sq]
  have hcs : (Real.sqrt α * u + (α * ‖w‖) * v) ^ 2 ≤
      α * (1 + α * ‖w‖ ^ 2) * (u ^ 2 + v ^ 2) := by
    have h1 : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα_pos.le
    have h2 : 0 ≤ (Real.sqrt α * v - (α * ‖w‖) * u) ^ 2 := sq_nonneg _
    nlinarith
  have hprod_eq : Real.sqrt α * u + (α * ‖w‖) * v =
      ‖deriv (G : ℂ → ℂ) 0‖ + (α * ‖w‖) * ‖G 0‖ := by
    dsimp only [u, v]
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hα_pos).ne']
  have hsq_bound : (‖deriv (F : ℂ → ℂ) w‖ * Real.exp (-(α / 2 * ‖w‖ ^ 2))) ^ 2 ≤
      (Real.sqrt (α * (1 + α * ‖w‖ ^ 2)) * ‖F‖) ^ 2 := by
    have hle1 : (‖deriv (F : ℂ → ℂ) w‖ * Real.exp (-(α / 2 * ‖w‖ ^ 2))) ^ 2 ≤
        (Real.sqrt α * u + (α * ‖w‖) * v) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rwa [hprod_eq]
    have hle2 : α * (1 + α * ‖w‖ ^ 2) * (u ^ 2 + v ^ 2) ≤
        α * (1 + α * ‖w‖ ^ 2) * ‖F‖ ^ 2 :=
      mul_le_mul_of_nonneg_left huv_sq (by positivity)
    have hle3 : (Real.sqrt (α * (1 + α * ‖w‖ ^ 2)) * ‖F‖) ^ 2 =
        α * (1 + α * ‖w‖ ^ 2) * ‖F‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [hle1, hcs, hle2, hle3]
  have hlin : ‖deriv (F : ℂ → ℂ) w‖ * Real.exp (-(α / 2 * ‖w‖ ^ 2)) ≤
      Real.sqrt (α * (1 + α * ‖w‖ ^ 2)) * ‖F‖ :=
    le_of_sq_le_sq hsq_bound (by positivity)
  have hpos_exp : 0 < Real.exp (α / 2 * ‖w‖ ^ 2) := Real.exp_pos _
  calc ‖deriv (F : ℂ → ℂ) w‖
      = (‖deriv (F : ℂ → ℂ) w‖ * Real.exp (-(α / 2 * ‖w‖ ^ 2))) *
          Real.exp (α / 2 * ‖w‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (Real.sqrt (α * (1 + α * ‖w‖ ^ 2)) * ‖F‖) * Real.exp (α / 2 * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hlin hpos_exp.le
    _ = Real.sqrt (α * (1 + α * ‖w‖ ^ 2)) * Real.exp (α / 2 * ‖w‖ ^ 2) * ‖F‖ := by ring

/-! ### 5. Holomorphic Extension of `F' \bar F` (`lem:FprimeFbarest`) -/

private lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (w : ℂ) :
    HasDerivAt (fun z : ℂ ↦ starRingEnd ℂ (f (starRingEnd ℂ z)))
      (starRingEnd ℂ (deriv f (starRingEnd ℂ w))) w := by
  have ho : (fun k : ℂ ↦ f k - f (starRingEnd ℂ w) -
      (k - starRingEnd ℂ w) • deriv f (starRingEnd ℂ w)) =o[𝓝 (starRingEnd ℂ w)]
      fun k ↦ k - starRingEnd ℂ w :=
    hasDerivAt_iff_isLittleO.mp (hf (starRingEnd ℂ w)).hasDerivAt
  have ho_comp := ho.comp_tendsto (continuous_conj.continuousAt (x := w))
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  rw [Asymptotics.isLittleO_iff] at ho_comp
  intro c hc
  filter_upwards [ho_comp hc] with z hz
  have hleft : f (starRingEnd ℂ z) - f (starRingEnd ℂ w) -
      (starRingEnd ℂ z - starRingEnd ℂ w) • deriv f (starRingEnd ℂ w) =
      starRingEnd ℂ (starRingEnd ℂ (f (starRingEnd ℂ z)) -
        starRingEnd ℂ (f (starRingEnd ℂ w)) -
        (z - w) • starRingEnd ℂ (deriv f (starRingEnd ℂ w))) := by
    simp only [smul_eq_mul, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hnorm_l : ‖starRingEnd ℂ (f (starRingEnd ℂ z)) - starRingEnd ℂ (f (starRingEnd ℂ w)) -
      (z - w) • starRingEnd ℂ (deriv f (starRingEnd ℂ w))‖ =
      ‖f (starRingEnd ℂ z) - f (starRingEnd ℂ w) -
        (starRingEnd ℂ z - starRingEnd ℂ w) • deriv f (starRingEnd ℂ w)‖ := by
    rw [hleft, Complex.norm_conj]
  have hnorm_r : ‖z - w‖ = ‖starRingEnd ℂ z - starRingEnd ℂ w‖ := by
    rw [← map_sub, Complex.norm_conj]
  simpa only [Function.comp_apply, hnorm_l, hnorm_r] using hz

/-- Differentiability of the two-variable holomorphic extension
`z ↦ F'(z₀ + i z₁) F^*(z₀ - i z₁)` on `Fin 2 → ℂ`. -/
theorem fPrimeFStar_differentiable {α : ℝ} [Fact (0 < α)]
    (F : Complex.BargmannFockSpace α) :
    Differentiable ℂ (fun z : Fin 2 → ℂ ↦
      deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1) *
        starRingEnd ℂ (F (starRingEnd ℂ (z 0 - Complex.I * z 1)))) := by
  have hd1 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1)) :=
    F.differentiable.deriv.comp ((differentiable_apply (0 : Fin 2)).add
      ((differentiable_apply (1 : Fin 2)).const_mul Complex.I))
  have hconj : Differentiable ℂ (fun w : ℂ ↦ starRingEnd ℂ (F (starRingEnd ℂ w))) :=
    fun w ↦ (hasDerivAt_conj_comp_conj F.differentiable w).differentiableAt
  have hd2 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
      starRingEnd ℂ (F (starRingEnd ℂ (z 0 - Complex.I * z 1)))) :=
    hconj.comp ((differentiable_apply (0 : Fin 2)).sub
      ((differentiable_apply (1 : Fin 2)).const_mul Complex.I))
  exact hd1.mul hd2

private lemma integral_coord_norm_sq_gaussianPiMeasure {δ : ℝ} (hδ : 0 < δ) (i : Fin 2) :
    (∫ z : Fin 2 → ℂ, ‖z i‖ ^ 2 ∂Complex.gaussianPiMeasure δ 2) = δ⁻¹ := by
  let β : Fin 2 → ℕ := fun j ↦ if j = i then 1 else 0
  have hint_c : Integrable (fun z : Fin 2 → ℂ ↦ ((‖z i‖ ^ 2 : ℝ) : ℂ))
      (Complex.gaussianPiMeasure δ 2) := by
    have hmem := Complex.memLp_monomial_gaussianPiMeasure hδ β
    have hsq := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    have heq : (fun z : Fin 2 → ℂ ↦ ‖∏ j : Fin 2, z j ^ β j‖ ^ 2) =
        fun z : Fin 2 → ℂ ↦ ‖z i‖ ^ 2 := by
      ext z
      fin_cases i <;> simp [β]
    rw [heq] at hsq
    exact hsq.ofReal
  have him := Complex.integral_conj_monomial_mul_monomial_gaussianPiMeasure hδ β β
  simp only [↓reduceIte] at him
  have heq_int : (fun z : Fin 2 → ℂ ↦
      (∏ j : Fin 2, starRingEnd ℂ (z j) ^ β j) * (∏ j : Fin 2, z j ^ β j)) =
      fun z : Fin 2 → ℂ ↦ ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
    ext z
    fin_cases i <;> simp [β, Complex.conj_mul', Complex.ofReal_pow]
  have hprod_fac : (∏ j : Fin 2, (β j).factorial : ℂ) = 1 := by
    fin_cases i <;> simp [β]
  have hsum_deg : (∑ j : Fin 2, β j) = 1 := by
    fin_cases i <;> simp [β]
  rw [heq_int, hprod_fac, hsum_deg, pow_one] at him
  have hre := Complex.reCLM.integral_comp_comm hint_c
  rw [him] at hre
  simp only [Complex.reCLM_apply, Complex.ofReal_re, one_div, ← Complex.ofReal_inv] at hre
  exact hre

private lemma fPrimeFStar_pointwise_sq_le {α β : ℝ} [hα : Fact (0 < α)]
    (F : Complex.BargmannFockSpace α) (z : Fin 2 → ℂ) :
    Real.exp (-β * ∑ i : Fin 2, ‖z i‖ ^ 2) •
        ‖deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1) *
          starRingEnd ℂ (F (starRingEnd ℂ (z 0 - Complex.I * z 1)))‖ ^ 2 ≤
      Real.exp (-(β - 2 * α) * ∑ i : Fin 2, ‖z i‖ ^ 2) •
        (α * (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) * ‖F‖ ^ 4) := by
  have hα_pos : 0 < α := hα.out
  have hsum_z : (∑ i : Fin 2, ‖z i‖ ^ 2) = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := Fin.sum_univ_two _
  have hpara : ‖z 0 + Complex.I * z 1‖ ^ 2 +
      ‖starRingEnd ℂ (z 0 - Complex.I * z 1)‖ ^ 2 = 2 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := by
    rw [Complex.norm_conj, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hu_le : ‖z 0 + Complex.I * z 1‖ ^ 2 ≤ 2 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := by
    linarith [sq_nonneg ‖starRingEnd ℂ (z 0 - Complex.I * z 1)‖]
  have hd_le := norm_deriv_bargmannFock_le F (z 0 + Complex.I * z 1)
  have hf_le := F.norm_apply_le (starRingEnd ℂ (z 0 - Complex.I * z 1))
  have h1 : ‖deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1)‖ ^ 2 ≤
      α * (1 + α * ‖z 0 + Complex.I * z 1‖ ^ 2) *
        Real.exp (α * ‖z 0 + Complex.I * z 1‖ ^ 2) * ‖F‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hd_le 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul] at hsq
    calc ‖deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1)‖ ^ 2
        ≤ α * (1 + α * ‖z 0 + Complex.I * z 1‖ ^ 2) *
            Real.exp (2 * (α / 2 * ‖z 0 + Complex.I * z 1‖ ^ 2)) * ‖F‖ ^ 2 := hsq
      _ = _ := by congr 3; ring
  have h2 : ‖starRingEnd ℂ (F (starRingEnd ℂ (z 0 - Complex.I * z 1)))‖ ^ 2 ≤
      Real.exp (α * ‖starRingEnd ℂ (z 0 - Complex.I * z 1)‖ ^ 2) * ‖F‖ ^ 2 := by
    rw [Complex.norm_conj]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hf_le 2
    rw [mul_pow, ← Real.exp_nat_mul] at hsq
    calc ‖F (starRingEnd ℂ (z 0 - Complex.I * z 1))‖ ^ 2
        ≤ Real.exp (2 * (α / 2 * ‖starRingEnd ℂ (z 0 - Complex.I * z 1)‖ ^ 2)) * ‖F‖ ^ 2 := hsq
      _ = _ := by congr 2; ring
  have hmul := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  rw [← mul_pow, ← norm_mul] at hmul
  have hexp : Real.exp (α * ‖z 0 + Complex.I * z 1‖ ^ 2) *
      Real.exp (α * ‖starRingEnd ℂ (z 0 - Complex.I * z 1)‖ ^ 2) =
      Real.exp (2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) := by
    rw [← Real.exp_add, ← mul_add, hpara]; ring_nf
  have hlin : α * (1 + α * ‖z 0 + Complex.I * z 1‖ ^ 2) ≤
      α * (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) := by
    calc α * (1 + α * ‖z 0 + Complex.I * z 1‖ ^ 2)
        ≤ α * (1 + α * (2 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2))) := by gcongr
      _ = α * (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) := by ring
  have hG_sq : ‖deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1) *
        starRingEnd ℂ (F (starRingEnd ℂ (z 0 - Complex.I * z 1)))‖ ^ 2 ≤
      α * (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) * ‖F‖ ^ 4 *
        Real.exp (2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) := by
    refine hmul.trans ?_
    calc α * (1 + α * ‖z 0 + Complex.I * z 1‖ ^ 2) *
          Real.exp (α * ‖z 0 + Complex.I * z 1‖ ^ 2) * ‖F‖ ^ 2 *
          (Real.exp (α * ‖starRingEnd ℂ (z 0 - Complex.I * z 1)‖ ^ 2) * ‖F‖ ^ 2)
        = α * (1 + α * ‖z 0 + Complex.I * z 1‖ ^ 2) * ‖F‖ ^ 4 *
            (Real.exp (α * ‖z 0 + Complex.I * z 1‖ ^ 2) *
              Real.exp (α * ‖starRingEnd ℂ (z 0 - Complex.I * z 1)‖ ^ 2)) := by ring
      _ = α * (1 + α * ‖z 0 + Complex.I * z 1‖ ^ 2) * ‖F‖ ^ 4 *
            Real.exp (2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) := by rw [hexp]
      _ ≤ α * (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) * ‖F‖ ^ 4 *
            Real.exp (2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) := by gcongr
  rw [smul_eq_mul, smul_eq_mul]
  calc Real.exp (-β * ∑ i : Fin 2, ‖z i‖ ^ 2) *
          ‖deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1) *
            starRingEnd ℂ (F (starRingEnd ℂ (z 0 - Complex.I * z 1)))‖ ^ 2
      ≤ Real.exp (-β * ∑ i : Fin 2, ‖z i‖ ^ 2) *
          (α * (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) * ‖F‖ ^ 4 *
            Real.exp (2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hG_sq (Real.exp_pos _).le
    _ = Real.exp (-(β - 2 * α) * ∑ i : Fin 2, ‖z i‖ ^ 2) *
          (α * (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) * ‖F‖ ^ 4) := by
        rw [hsum_z]
        calc Real.exp (-β * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) *
              (α * (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) * ‖F‖ ^ 4 *
                Real.exp (2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)))
            = (Real.exp (-β * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) *
                Real.exp (2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2))) *
                (α * (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) * ‖F‖ ^ 4) := by ring
          _ = Real.exp (-(β - 2 * α) * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) *
                (α * (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) * ‖F‖ ^ 4) := by
              rw [← Real.exp_add]; congr 1; ring

/-- Membership in `L²(μ_{β, 2})` for `F'(z₀ + i z₁) F^*(z₀ - i z₁)` when `β > 2 * α`. -/
theorem fPrimeFStar_memLp {α β : ℝ} [hα : Fact (0 < α)] (hβ : 2 * α < β)
    (F : Complex.BargmannFockSpace α) :
    MemLp (fun z : Fin 2 → ℂ ↦
      deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1) *
        starRingEnd ℂ (F (starRingEnd ℂ (z 0 - Complex.I * z 1))))
      2 (Complex.gaussianPiMeasure β 2) := by
  have hα_pos : 0 < α := hα.out
  have hδ_pos : 0 < β - 2 * α := sub_pos.mpr hβ
  have hβ_pos : 0 < β := by linarith
  have hdiff := fPrimeFStar_differentiable F
  rw [memLp_two_iff_integrable_sq_norm hdiff.continuous.aestronglyMeasurable,
    Complex.integrable_gaussianPiMeasure_iff hβ_pos]
  let B : (Fin 2 → ℂ) → ℝ := fun z ↦ α * (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) * ‖F‖ ^ 4
  have h0 : Integrable (fun z : Fin 2 → ℂ ↦ ‖z 0‖ ^ 2)
      (Complex.gaussianPiMeasure (β - 2 * α) 2) := by
    have hmem := Complex.memLp_monomial_gaussianPiMeasure hδ_pos ![1, 0]
    simpa [Fin.prod_univ_two] using
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have h1 : Integrable (fun z : Fin 2 → ℂ ↦ ‖z 1‖ ^ 2)
      (Complex.gaussianPiMeasure (β - 2 * α) 2) := by
    have hmem := Complex.memLp_monomial_gaussianPiMeasure hδ_pos ![0, 1]
    simpa [Fin.prod_univ_two] using
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have : IsProbabilityMeasure (Complex.gaussianPiMeasure (β - 2 * α) 2) :=
    ⟨Complex.gaussianPiMeasure_univ hδ_pos 2⟩
  have hB_int : Integrable B (Complex.gaussianPiMeasure (β - 2 * α) 2) :=
    (((integrable_const (1 : ℝ)).add ((h0.add h1).const_mul (2 * α))).const_mul α).mul_const
      (‖F‖ ^ 4)
  have hB_vol : Integrable (fun z : Fin 2 → ℂ ↦
      Real.exp (-(β - 2 * α) * ∑ i : Fin 2, ‖z i‖ ^ 2) • B z) volume :=
    (Complex.integrable_gaussianPiMeasure_iff hδ_pos).mp hB_int
  have haes : AEStronglyMeasurable (fun z : Fin 2 → ℂ ↦
      Real.exp (-β * ∑ i : Fin 2, ‖z i‖ ^ 2) •
        ‖deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1) *
          starRingEnd ℂ (F (starRingEnd ℂ (z 0 - Complex.I * z 1)))‖ ^ 2) volume := by
    have heq : (fun z : Fin 2 → ℂ ↦
        Real.exp (-β * ∑ i : Fin 2, ‖z i‖ ^ 2) •
          ‖deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1) *
            starRingEnd ℂ (F (starRingEnd ℂ (z 0 - Complex.I * z 1)))‖ ^ 2) =
        fun z : Fin 2 → ℂ ↦
          Real.exp (-β * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) •
            ‖deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1) *
              starRingEnd ℂ (F (starRingEnd ℂ (z 0 - Complex.I * z 1)))‖ ^ 2 := by
      ext z; simp [Fin.sum_univ_two]
    rw [heq]
    exact ((Real.continuous_exp.comp (continuous_const.mul
      (((continuous_apply 0).norm.pow 2).add ((continuous_apply 1).norm.pow 2)))).smul
        (hdiff.continuous.norm.pow 2)).aestronglyMeasurable
  refine hB_vol.mono haes (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact fPrimeFStar_pointwise_sq_le F z

/-- For `F ∈ BargmannFockSpace α` and `β > 2 * α`, the entire function
`G(z₀, z₁) = F'(z₀ + i z₁) F^*(z₀ - i z₁)` lies in `MultiBargmannFockSpace β 2` with
`‖G‖ ≤ (β ^ 2 / (β - 2 * α) ^ (3 / 2 : ℝ)) * ‖F‖ ^ 2`. -/
theorem fPrimeFStar_mem_multiFock_and_norm_le {α β : ℝ} [hα : Fact (0 < α)] (hβ : 2 * α < β)
    (F : Complex.BargmannFockSpace α) :
    ∃ g : Complex.MultiBargmannFockSpace β 2,
      (∀ z : Fin 2 → ℂ,
        g z = deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1) *
          starRingEnd ℂ (F (starRingEnd ℂ (z 0 - Complex.I * z 1)))) ∧
      ‖g‖ ≤ (β ^ 2 / (β - 2 * α) ^ (3 / 2 : ℝ)) * ‖F‖ ^ 2 := by
  have hα_pos : 0 < α := hα.out
  have hδ_pos : 0 < β - 2 * α := sub_pos.mpr hβ
  have hβ_pos : 0 < β := by linarith
  have : Fact (0 < β) := ⟨hβ_pos⟩
  let G : (Fin 2 → ℂ) → ℂ := fun z ↦
    deriv (F : ℂ → ℂ) (z 0 + Complex.I * z 1) *
      starRingEnd ℂ (F (starRingEnd ℂ (z 0 - Complex.I * z 1)))
  have hdiff : Differentiable ℂ G := fPrimeFStar_differentiable F
  have hmem : MemLp G 2 (Complex.gaussianPiMeasure β 2) := fPrimeFStar_memLp hβ F
  let g : Complex.MultiBargmannFockSpace β 2 := Complex.MultiBargmannFockSpace.ofEntire hdiff hmem
  refine ⟨g, fun z ↦ Complex.MultiBargmannFockSpace.ofEntire_apply hdiff hmem z, ?_⟩
  let B : (Fin 2 → ℂ) → ℝ := fun z ↦ α * (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) * ‖F‖ ^ 4
  have h0 : Integrable (fun z : Fin 2 → ℂ ↦ ‖z 0‖ ^ 2)
      (Complex.gaussianPiMeasure (β - 2 * α) 2) := by
    have hmem0 := Complex.memLp_monomial_gaussianPiMeasure hδ_pos ![1, 0]
    simpa [Fin.prod_univ_two] using
      (memLp_two_iff_integrable_sq_norm hmem0.aestronglyMeasurable).mp hmem0
  have h1 : Integrable (fun z : Fin 2 → ℂ ↦ ‖z 1‖ ^ 2)
      (Complex.gaussianPiMeasure (β - 2 * α) 2) := by
    have hmem1 := Complex.memLp_monomial_gaussianPiMeasure hδ_pos ![0, 1]
    simpa [Fin.prod_univ_two] using
      (memLp_two_iff_integrable_sq_norm hmem1.aestronglyMeasurable).mp hmem1
  have : IsProbabilityMeasure (Complex.gaussianPiMeasure (β - 2 * α) 2) :=
    ⟨Complex.gaussianPiMeasure_univ hδ_pos 2⟩
  have hB_int : Integrable B (Complex.gaussianPiMeasure (β - 2 * α) 2) :=
    (((integrable_const (1 : ℝ)).add ((h0.add h1).const_mul (2 * α))).const_mul α).mul_const
      (‖F‖ ^ 4)
  have hB_eval : ∫ z : Fin 2 → ℂ, B z ∂Complex.gaussianPiMeasure (β - 2 * α) 2 =
      α * (β + 2 * α) / (β - 2 * α) * ‖F‖ ^ 4 := by
    have hsum_int :
        (∫ z : Fin 2 → ℂ, (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2))
          ∂Complex.gaussianPiMeasure (β - 2 * α) 2) =
          (β + 2 * α) / (β - 2 * α) := by
      have hadd := integral_add (integrable_const (1 : ℝ)) ((h0.add h1).const_mul (2 * α))
      simp only [Pi.add_apply] at hadd
      rw [hadd, integral_const_mul, integral_add h0 h1,
        integral_coord_norm_sq_gaussianPiMeasure hδ_pos 0,
        integral_coord_norm_sq_gaussianPiMeasure hδ_pos 1,
        integral_const, probReal_univ, smul_eq_mul, mul_one]
      have hδ_ne : β - 2 * α ≠ 0 := hδ_pos.ne'
      field_simp [hδ_ne]
      ring
    have hB_eq : (∫ z : Fin 2 → ℂ, B z ∂Complex.gaussianPiMeasure (β - 2 * α) 2) =
        α * (∫ z : Fin 2 → ℂ, (1 + 2 * α * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2))
          ∂Complex.gaussianPiMeasure (β - 2 * α) 2) * ‖F‖ ^ 4 := by
      dsimp only [B]
      rw [integral_mul_const, integral_const_mul]
    rw [hB_eq, hsum_int]
    ring
  have hG_vol : Integrable (fun z : Fin 2 → ℂ ↦
      Real.exp (-β * ∑ i : Fin 2, ‖z i‖ ^ 2) • ‖G z‖ ^ 2) volume :=
    (Complex.integrable_gaussianPiMeasure_iff hβ_pos).mp
      ((memLp_two_iff_integrable_sq_norm hdiff.continuous.aestronglyMeasurable).mp hmem)
  have hB_vol : Integrable (fun z : Fin 2 → ℂ ↦
      Real.exp (-(β - 2 * α) * ∑ i : Fin 2, ‖z i‖ ^ 2) • B z) volume :=
    (Complex.integrable_gaussianPiMeasure_iff hδ_pos).mp hB_int
  have hint_mono := integral_mono hG_vol hB_vol (fPrimeFStar_pointwise_sq_le F)
  have hg_sq : ‖g‖ ^ 2 ≤ (β / (β - 2 * α)) ^ 2 * (α * (β + 2 * α) / (β - 2 * α) * ‖F‖ ^ 4) := by
    rw [Complex.MultiBargmannFockSpace.norm_sq_eq_integral]
    have hcoe : (fun z : Fin 2 → ℂ ↦ ‖g z‖ ^ 2) = fun z ↦ ‖G z‖ ^ 2 := by
      ext z; rw [Complex.MultiBargmannFockSpace.ofEntire_apply hdiff hmem z]
    rw [hcoe, Complex.integral_gaussianPiMeasure hβ_pos, smul_eq_mul]
    have hB_int_vol :
        (∫ w : Fin 2 → ℂ, Real.exp (-(β - 2 * α) * ∑ i : Fin 2, ‖w i‖ ^ 2) • B w) =
          (Real.pi / (β - 2 * α)) ^ 2 *
            ∫ z : Fin 2 → ℂ, B z ∂Complex.gaussianPiMeasure (β - 2 * α) 2 := by
      have h0' := Complex.integral_gaussianPiMeasure hδ_pos B
      rw [smul_eq_mul] at h0'
      rw [h0']
      field_simp [hδ_pos.ne', Real.pi_pos.ne']
    calc (β / Real.pi) ^ 2 * ∫ w : Fin 2 → ℂ, Real.exp (-β * ∑ i : Fin 2, ‖w i‖ ^ 2) • ‖G w‖ ^ 2
        ≤ (β / Real.pi) ^ 2 *
            ∫ w : Fin 2 → ℂ, Real.exp (-(β - 2 * α) * ∑ i : Fin 2, ‖w i‖ ^ 2) • B w :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ = (β / Real.pi) ^ 2 * ((Real.pi / (β - 2 * α)) ^ 2 *
            ∫ z : Fin 2 → ℂ, B z ∂Complex.gaussianPiMeasure (β - 2 * α) 2) := by
          rw [hB_int_vol]
      _ = (β / (β - 2 * α)) ^ 2 * (α * (β + 2 * α) / (β - 2 * α) * ‖F‖ ^ 4) := by
          rw [hB_eval]
          field_simp [hδ_pos.ne', Real.pi_pos.ne']
  have hbound_sq : ‖g‖ ^ 2 ≤ ((β ^ 2 / (β - 2 * α) ^ (3 / 2 : ℝ)) * ‖F‖ ^ 2) ^ 2 := by
    have hrpow : ((β - 2 * α) ^ (3 / 2 : ℝ)) ^ 2 = (β - 2 * α) ^ 3 := by
      rw [← Real.rpow_natCast ((β - 2 * α) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hδ_pos.le]
      norm_num
    have hnum : α * (β + 2 * α) ≤ β ^ 2 := by nlinarith
    have h1a : β ^ 2 * (α * (β + 2 * α)) ≤ β ^ 4 := by
      calc β ^ 2 * (α * (β + 2 * α)) ≤ β ^ 2 * β ^ 2 :=
            mul_le_mul_of_nonneg_left hnum (sq_nonneg β)
        _ = β ^ 4 := by ring
    have h1 : β ^ 2 * (α * (β + 2 * α)) * ‖F‖ ^ 4 ≤ β ^ 4 * ‖F‖ ^ 4 :=
      mul_le_mul_of_nonneg_right h1a (pow_nonneg (norm_nonneg F) 4)
    have hdiv : (β / (β - 2 * α)) ^ 2 * (α * (β + 2 * α) / (β - 2 * α) * ‖F‖ ^ 4) ≤
        ((β ^ 2 / (β - 2 * α) ^ (3 / 2 : ℝ)) * ‖F‖ ^ 2) ^ 2 := by
      rw [mul_pow, div_pow, div_pow, hrpow]
      calc (β ^ 2 / (β - 2 * α) ^ 2) * (α * (β + 2 * α) / (β - 2 * α) * ‖F‖ ^ 4)
          = (β ^ 2 * (α * (β + 2 * α)) * ‖F‖ ^ 4) / (β - 2 * α) ^ 3 := by
            field_simp [hδ_pos.ne']
        _ ≤ (β ^ 4 * ‖F‖ ^ 4) / (β - 2 * α) ^ 3 :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = (β ^ 2) ^ 2 / (β - 2 * α) ^ 3 * (‖F‖ ^ 2) ^ 2 := by ring
    exact hg_sq.trans hdiv
  exact le_of_sq_le_sq hbound_sq (by positivity)

/-! ### 6. First-Order Zero-Perturbation Estimate -/

/-- Exact directional derivative formula for `‖F‖ ^ 2 - ‖H‖ ^ 2` when `F, H : ℂ → ℂ` are
entire. -/
theorem dirDeriv_norm_sq_sub_norm_sq (θ : ℝ) {F H : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hH : Differentiable ℂ H) (z : ℂ) :
    dirDeriv θ (fun w ↦ ‖F w‖ ^ 2 - ‖H w‖ ^ 2) z =
      (2 * Complex.exp (Complex.I * (θ : ℂ)) *
        (deriv F z * starRingEnd ℂ (F z) - deriv H z * starRingEnd ℂ (H z))).re := by
  have hlin : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      (Complex.exp (Complex.I * (θ : ℂ))) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const
      (Complex.exp (Complex.I * (θ : ℂ)))).const_add z
  have hFz : HasDerivAt F (deriv F z) (z + (0 : ℝ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    simpa using (hF z).hasDerivAt
  have hHz : HasDerivAt H (deriv H z) (z + (0 : ℝ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    simpa using (hH z).hasDerivAt
  have hsub : HasDerivAt
      (fun t : ℝ ↦ ‖F (z + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 -
        ‖H (z + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)
      (2 * inner ℝ (F z) (Complex.exp (Complex.I * (θ : ℂ)) * deriv F z) -
        2 * inner ℝ (H z) (Complex.exp (Complex.I * (θ : ℂ)) * deriv H z)) 0 := by
    have hdF : HasDerivAt
        (fun t : ℝ ↦ ‖F (z + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)
        (2 * inner ℝ (F z) (Complex.exp (Complex.I * (θ : ℂ)) * deriv F z)) 0 := by
      have hn := (hFz.scomp 0 hlin).norm_sq
      simpa [Function.comp_def, smul_eq_mul] using hn
    have hdH : HasDerivAt
        (fun t : ℝ ↦ ‖H (z + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)
        (2 * inner ℝ (H z) (Complex.exp (Complex.I * (θ : ℂ)) * deriv H z)) 0 := by
      have hn := (hHz.scomp 0 hlin).norm_sq
      simpa [Function.comp_def, smul_eq_mul] using hn
    exact hdF.sub hdH
  rw [dirDeriv_apply, hsub.deriv, Complex.inner, Complex.inner]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma abs_sin_sub_mul_norm_le {θ₁ θ₂ : ℝ} {W : ℂ} {B₀ : ℝ} (hB : 0 ≤ B₀)
    (hw1 : |(Complex.exp (Complex.I * (θ₁ : ℂ)) * W).re| ≤ B₀)
    (hw2 : |(Complex.exp (Complex.I * (θ₂ : ℂ)) * W).re| ≤ B₀) :
    |Real.sin (θ₁ - θ₂)| * ‖W‖ ≤ 2 * B₀ := by
  let w₁ : ℝ := (Complex.exp (Complex.I * (θ₁ : ℂ)) * W).re
  let w₂ : ℝ := (Complex.exp (Complex.I * (θ₂ : ℂ)) * W).re
  have hw_formula : ∀ θ : ℝ, (Complex.exp (Complex.I * (θ : ℂ)) * W).re =
      Real.cos θ * W.re - Real.sin θ * W.im := fun θ ↦ by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.mul_re, Complex.add_re,
      Complex.add_im]
    simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im]
  have hlin_re : Real.sin θ₂ * w₁ - Real.sin θ₁ * w₂ = -Real.sin (θ₁ - θ₂) * W.re := by
    dsimp only [w₁, w₂]
    rw [hw_formula θ₁, hw_formula θ₂, Real.sin_sub]
    ring
  have hlin_im : Real.cos θ₂ * w₁ - Real.cos θ₁ * w₂ = -Real.sin (θ₁ - θ₂) * W.im := by
    dsimp only [w₁, w₂]
    rw [hw_formula θ₁, hw_formula θ₂, Real.sin_sub]
    ring
  have hsin_sq : Real.sin (θ₁ - θ₂) ^ 2 * ‖W‖ ^ 2 ≤ 2 * (w₁ ^ 2 + w₂ ^ 2) := by
    have hnormW : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have hid : Real.sin (θ₁ - θ₂) ^ 2 * ‖W‖ ^ 2 =
        (Real.sin θ₂ * w₁ - Real.sin θ₁ * w₂) ^ 2 +
          (Real.cos θ₂ * w₁ - Real.cos θ₁ * w₂) ^ 2 := by
      rw [hlin_re, hlin_im, hnormW]; ring
    have hpara : (Real.sin θ₂ * w₁ - Real.sin θ₁ * w₂) ^ 2 +
          (Real.cos θ₂ * w₁ - Real.cos θ₁ * w₂) ^ 2 +
          (Real.sin θ₂ * w₁ + Real.sin θ₁ * w₂) ^ 2 +
          (Real.cos θ₂ * w₁ + Real.cos θ₁ * w₂) ^ 2 =
        2 * (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2) * w₁ ^ 2 +
          2 * (Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) * w₂ ^ 2 := by ring
    rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq] at hpara
    linarith [hid, hpara, sq_nonneg (Real.sin θ₂ * w₁ + Real.sin θ₁ * w₂),
      sq_nonneg (Real.cos θ₂ * w₁ + Real.cos θ₁ * w₂)]
  have hw_sq_sum : 2 * (w₁ ^ 2 + w₂ ^ 2) ≤ (2 * B₀) ^ 2 := by
    have hw1_sq : w₁ ^ 2 ≤ B₀ ^ 2 := by nlinarith [abs_le.mp hw1]
    have hw2_sq : w₂ ^ 2 ≤ B₀ ^ 2 := by nlinarith [abs_le.mp hw2]
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_abs]
  exact hsin_sq.trans hw_sq_sum

/-- Quantitative bound on `‖(F' \bar F - H' \bar H)(z₀)‖` from vanishing directional derivatives of
`‖F‖² - ‖H‖²` at points `p₁, p₂ ∈ closedBall z₀ η`. -/
theorem zeroPerturbation_bound {α : ℝ} [hα : Fact (0 < α)] {ε : ℝ} (hε : 0 < ε) {z₀ : ℂ}
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ (Real.sqrt (2 * α + ε))⁻¹)
    (hη2 : (2 * α + ε) * ‖z₀‖ * η ≤ 1)
    (F H : Complex.BargmannFockSpace α) {θ₁ θ₂ : ℝ} (hsin : Real.sin (θ₁ - θ₂) ≠ 0)
    {p₁ p₂ : ℂ} (hp₁ : p₁ ∈ Metric.closedBall z₀ η) (hp₂ : p₂ ∈ Metric.closedBall z₀ η)
    (hd₁ : dirDeriv θ₁ (fun z ↦ ‖F z‖ ^ 2 - ‖H z‖ ^ 2) p₁ = 0)
    (hd₂ : dirDeriv θ₂ (fun z ↦ ‖F z‖ ^ 2 - ‖H z‖ ^ 2) p₂ = 0) :
    ‖deriv (F : ℂ → ℂ) z₀ * starRingEnd ℂ (F z₀) -
        deriv (H : ℂ → ℂ) z₀ * starRingEnd ℂ (H z₀)‖ ≤
      (4 * (2 * α + ε) ^ 2 / ε ^ (3 / 2 : ℝ) * (2 * α + ε + 1) * (‖F‖ ^ 2 + ‖H‖ ^ 2)) *
        ((‖z₀‖ + 1) * Real.exp ((α + ε / 2) * ‖z₀‖ ^ 2) / |Real.sin (θ₁ - θ₂)|) * η := by
  have hα_pos : 0 < α := hα.out
  let β : ℝ := 2 * α + ε
  have hβ_gt : 2 * α < β := by dsimp only [β]; linarith
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have : Fact (0 < β) := ⟨hβ_pos⟩
  obtain ⟨gF, hgF_eq, hgF_norm⟩ := fPrimeFStar_mem_multiFock_and_norm_le hβ_gt F
  obtain ⟨gH, hgH_eq, hgH_norm⟩ := fPrimeFStar_mem_multiFock_and_norm_le hβ_gt H
  have hβ_sub : β - 2 * α = ε := by dsimp only [β]; ring
  rw [hβ_sub] at hgF_norm hgH_norm
  let toC2 : ℂ → Fin 2 → ℂ := fun p ↦ ![((p.re : ℂ)), ((p.im : ℂ))]
  let ζ' : Fin 2 → ℂ := toC2 z₀
  have htoC2_eval : ∀ p : ℂ,
      (toC2 p) 0 + Complex.I * (toC2 p) 1 = p ∧
        starRingEnd ℂ ((toC2 p) 0 - Complex.I * (toC2 p) 1) = p := fun p ↦ by
    refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;> simp [toC2]
  have hζ'_normSq : euclidNormSq ζ' = ‖z₀‖ ^ 2 := by
    simp only [euclidNormSq_apply, Fin.sum_univ_two, ζ', toC2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hζ'_norm : euclidNorm ζ' = ‖z₀‖ := by
    rw [euclidNorm_apply, hζ'_normSq, Real.sqrt_sq (norm_nonneg z₀)]
  have hdist_est : ∀ p ∈ Metric.closedBall z₀ η,
      fockKernelDist β ζ' (toC2 p) ≤
        2 * η * Real.exp ((α + ε / 2) * ‖z₀‖ ^ 2) * (β + 1) * (‖z₀‖ + 1) := by
    intro p hp
    have hp_dist : ‖p - z₀‖ ≤ η := by rwa [Metric.mem_closedBall, dist_eq_norm] at hp
    have hdiff_norm : euclidNorm (ζ' - toC2 p) = ‖p - z₀‖ := by
      simp only [euclidNorm_apply, euclidNormSq_apply, Fin.sum_univ_two, Pi.sub_apply, ζ', toC2,
        Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      rw [← Real.sqrt_sq (norm_nonneg (p - z₀)), Complex.sq_norm, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im]
      congr 1; ring
    have h1' : euclidNorm (ζ' - toC2 p) ≤ (Real.sqrt β)⁻¹ := by
      rw [hdiff_norm]; exact hp_dist.trans hη1
    have h2' : β * euclidNorm ζ' * euclidNorm (ζ' - toC2 p) ≤ 1 := by
      rw [hζ'_norm, hdiff_norm]
      calc β * ‖z₀‖ * ‖p - z₀‖ ≤ β * ‖z₀‖ * η :=
            mul_le_mul_of_nonneg_left hp_dist (by positivity)
        _ ≤ 1 := hη2
    have hkern := fockKernelDist_le_two_mul_of_euclidNorm h1' h2'
    have hsqrt_le : Real.sqrt β ≤ β + 1 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [Real.sq_sqrt hβ_pos.le]
      nlinarith [hβ_pos]
    have hexp_eq : Real.exp (β * euclidNormSq ζ' / 2) =
        Real.exp ((α + ε / 2) * ‖z₀‖ ^ 2) := by
      rw [hζ'_normSq]; dsimp only [β]; congr 1; ring
    rw [hdiff_norm, hζ'_norm, hexp_eq] at hkern
    have hfac1 : β * ‖z₀‖ + Real.sqrt β ≤ (β + 1) * (‖z₀‖ + 1) := by
      have hz0_nn : 0 ≤ ‖z₀‖ := norm_nonneg z₀
      nlinarith [hsqrt_le, hβ_pos]
    calc fockKernelDist β ζ' (toC2 p)
        ≤ 2 * ‖p - z₀‖ * Real.exp ((α + ε / 2) * ‖z₀‖ ^ 2) * (β * ‖z₀‖ + Real.sqrt β) :=
          hkern
      _ ≤ 2 * η * Real.exp ((α + ε / 2) * ‖z₀‖ ^ 2) * (β * ‖z₀‖ + Real.sqrt β) := by gcongr
      _ ≤ 2 * η * Real.exp ((α + ε / 2) * ‖z₀‖ ^ 2) * ((β + 1) * (‖z₀‖ + 1)) := by gcongr
      _ = 2 * η * Real.exp ((α + ε / 2) * ‖z₀‖ ^ 2) * (β + 1) * (‖z₀‖ + 1) := by ring
  let W : ℂ := deriv (F : ℂ → ℂ) z₀ * starRingEnd ℂ (F z₀) -
    deriv (H : ℂ → ℂ) z₀ * starRingEnd ℂ (H z₀)
  let B₀ : ℝ := 2 * (β ^ 2 / ε ^ (3 / 2 : ℝ) * (‖F‖ ^ 2 + ‖H‖ ^ 2)) *
    η * Real.exp ((α + ε / 2) * ‖z₀‖ ^ 2) * (β + 1) * (‖z₀‖ + 1)
  have hw_bound : ∀ (θ : ℝ) (p : ℂ), p ∈ Metric.closedBall z₀ η →
      dirDeriv θ (fun z ↦ ‖F z‖ ^ 2 - ‖H z‖ ^ 2) p = 0 →
      |(Complex.exp (Complex.I * (θ : ℂ)) * W).re| ≤ B₀ := by
    intro θ p hp hd
    let Gθ : Complex.MultiBargmannFockSpace β 2 :=
      Complex.exp (Complex.I * (θ : ℂ)) • (gF - gH)
    have hGθ_eval : ∀ q : ℂ, Gθ (toC2 q) = Complex.exp (Complex.I * (θ : ℂ)) *
        (deriv (F : ℂ → ℂ) q * starRingEnd ℂ (F q) -
          deriv (H : ℂ → ℂ) q * starRingEnd ℂ (H q)) := fun q ↦ by
      dsimp only [Gθ]
      rw [Complex.MultiBargmannFockSpace.smul_apply, Complex.MultiBargmannFockSpace.sub_apply,
        hgF_eq, hgH_eq, (htoC2_eval q).1, (htoC2_eval q).2]
    have hzero : (Gθ (toC2 p)).re = 0 := by
      have hdd := dirDeriv_norm_sq_sub_norm_sq θ F.differentiable H.differentiable p
      rw [hd] at hdd
      have hdd' : 2 * (Gθ (toC2 p)).re = 0 := by
        rw [hGθ_eval p]
        have h2re : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z ↦ by
          simp [Complex.mul_re]
        have hre_eq : (2 * Complex.exp (Complex.I * (θ : ℂ)) *
            (deriv (⇑F) p * starRingEnd ℂ (F p) -
              deriv (⇑H) p * starRingEnd ℂ (H p))).re =
            2 * (Complex.exp (Complex.I * (θ : ℂ)) *
              (deriv (⇑F) p * starRingEnd ℂ (F p) -
                deriv (⇑H) p * starRingEnd ℂ (H p))).re := by
          rw [mul_assoc, h2re]
        linarith [hdd, hre_eq]
      linarith
    have hlip := abs_re_le_norm_mul_fockKernelDist Gθ hzero ζ'
    have hGθ_norm : ‖Gθ‖ ≤ β ^ 2 / ε ^ (3 / 2 : ℝ) * (‖F‖ ^ 2 + ‖H‖ ^ 2) := by
      dsimp only [Gθ]
      have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp, mul_comm, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
          Real.exp_zero]
      rw [norm_smul, hexp_norm, one_mul]
      calc ‖gF - gH‖ ≤ ‖gF‖ + ‖gH‖ := norm_sub_le gF gH
        _ ≤ (β ^ 2 / ε ^ (3 / 2 : ℝ)) * ‖F‖ ^ 2 + (β ^ 2 / ε ^ (3 / 2 : ℝ)) * ‖H‖ ^ 2 :=
            add_le_add hgF_norm hgH_norm
        _ = β ^ 2 / ε ^ (3 / 2 : ℝ) * (‖F‖ ^ 2 + ‖H‖ ^ 2) := by ring
    have hζ'_eq : (Gθ ζ').re = (Complex.exp (Complex.I * (θ : ℂ)) * W).re := by
      change (Gθ (toC2 z₀)).re = _
      rw [hGθ_eval z₀]
    rw [hζ'_eq] at hlip
    have hmul := mul_le_mul hGθ_norm (hdist_est p hp) (fockKernelDist_nonneg β ζ' (toC2 p))
      (by positivity)
    calc |(Complex.exp (Complex.I * (θ : ℂ)) * W).re|
        ≤ ‖Gθ‖ * fockKernelDist β ζ' (toC2 p) := hlip
      _ ≤ (β ^ 2 / ε ^ (3 / 2 : ℝ) * (‖F‖ ^ 2 + ‖H‖ ^ 2)) *
            (2 * η * Real.exp ((α + ε / 2) * ‖z₀‖ ^ 2) * (β + 1) * (‖z₀‖ + 1)) := hmul
      _ = B₀ := by dsimp only [B₀]; ring
  have hB₀_nn : 0 ≤ B₀ := by
    dsimp only [B₀]
    positivity
  have hprod_le :=
    abs_sin_sub_mul_norm_le hB₀_nn (hw_bound θ₁ p₁ hp₁ hd₁) (hw_bound θ₂ p₂ hp₂ hd₂)
  have hsin_abs_pos : 0 < |Real.sin (θ₁ - θ₂)| := abs_pos.mpr hsin
  calc ‖W‖ ≤ (2 * B₀) / |Real.sin (θ₁ - θ₂)| := (le_div_iff₀' hsin_abs_pos).mpr hprod_le
    _ = (4 * (2 * α + ε) ^ 2 / ε ^ (3 / 2 : ℝ) * (2 * α + ε + 1) * (‖F‖ ^ 2 + ‖H‖ ^ 2)) *
          ((‖z₀‖ + 1) * Real.exp ((α + ε / 2) * ‖z₀‖ ^ 2) / |Real.sin (θ₁ - θ₂)|) * η := by
        dsimp only [B₀, β]; ring

/-! ### 7. Perturbation of Liouville Sets -/

/-- If `Λ` is a Fock Liouville set for `BargmannFockSpace α` and `Γ : Λ → ℂ` is
`exp (-γ * ‖z‖ ^ 2)`-close to `Λ` with `γ > α / 2`, then `Set.range Γ` is also a Fock Liouville
set for `BargmannFockSpace α`. -/
theorem isFockLiouvilleSet_of_isFClose {α γ : ℝ} [hα : Fact (0 < α)] {Λ : Set ℂ}
    (hΛ : IsFockLiouvilleSet α Λ) (hγ : α / 2 < γ) {Γ : Λ → ℂ}
    (hΓ : IsFClose Γ Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2))) :
    IsFockLiouvilleSet α (Set.range Γ) := by
  have hα_pos : 0 < α := hα.out
  have hδ_pos : 0 < γ - α / 2 := sub_pos.mpr hγ
  have hγ_pos : 0 < γ := by linarith
  rw [isFockLiouvilleSet_iff] at hΛ ⊢
  rw [isFClose_iff] at hΓ
  obtain ⟨κ, hκ_pos, hκ⟩ := hΓ
  intro F ⟨C, hC⟩
  let R : ℝ := max 1 (max (κ * Real.sqrt α / γ) (α * κ / γ))
  let B₁ : ℝ := 4 * κ * (α * (2 * Real.sqrt (γ - α / 2))⁻¹ + Real.sqrt α)
  refine hΛ F ⟨max (Real.exp (α / 2 * R ^ 2) * ‖F‖) (B₁ * ‖F‖ + C), fun l hl ↦ ?_⟩
  by_cases hR : ‖l‖ ≤ R
  · have hle : ‖F l‖ ≤ Real.exp (α / 2 * R ^ 2) * ‖F‖ := by
      calc ‖F l‖ ≤ Real.exp (α / 2 * ‖l‖ ^ 2) * ‖F‖ := F.norm_apply_le l
        _ ≤ Real.exp (α / 2 * R ^ 2) * ‖F‖ := by gcongr
    exact hle.trans (le_max_left _ _)
  · push Not at hR
    have hl1 : 1 ≤ ‖l‖ := (le_max_left _ _).trans hR.le
    have hl_sq : ‖l‖ ≤ ‖l‖ ^ 2 := by nlinarith
    have hγ_exp : ∀ x : ℝ, 0 ≤ x → x ≤ Real.exp x := fun x _ ↦ by
      linarith [Real.add_one_le_exp x]
    have h1 : ‖l - Γ ⟨l, hl⟩‖ ≤ (Real.sqrt α)⁻¹ := by
      have hκl := hκ ⟨l, hl⟩
      rw [norm_sub_rev]
      have hmin : κ * Real.sqrt α ≤ Real.exp (γ * ‖l‖ ^ 2) := by
        have hr1 : κ * Real.sqrt α / γ ≤ ‖l‖ :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hR.le
        have hr2 : κ * Real.sqrt α ≤ γ * ‖l‖ := by
          have := (div_le_iff₀ hγ_pos).mp hr1
          linarith
        calc κ * Real.sqrt α ≤ γ * ‖l‖ := hr2
          _ ≤ γ * ‖l‖ ^ 2 := mul_le_mul_of_nonneg_left hl_sq hγ_pos.le
          _ ≤ Real.exp (γ * ‖l‖ ^ 2) := hγ_exp _ (by positivity)
      have hmul : κ * Real.exp (-γ * ‖l‖ ^ 2) * Real.sqrt α ≤ 1 := by
        rw [neg_mul, Real.exp_neg, mul_assoc, mul_comm (Real.exp (γ * ‖l‖ ^ 2))⁻¹, ← mul_assoc,
          inv_eq_one_div, mul_one_div, div_le_one (Real.exp_pos _)]
        exact hmin
      have hdiv : κ * Real.exp (-γ * ‖l‖ ^ 2) ≤ (Real.sqrt α)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hα_pos)]
        exact hmul
      exact hκl.trans hdiv
    have h2 : α * ‖l‖ * ‖l - Γ ⟨l, hl⟩‖ ≤ 1 := by
      have hκl := hκ ⟨l, hl⟩
      rw [norm_sub_rev]
      have hr1 : α * κ / γ ≤ ‖l‖ :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hR.le
      have hr2 : α * κ ≤ γ * ‖l‖ := by
        have := (div_le_iff₀ hγ_pos).mp hr1
        linarith
      have hexp : α * ‖l‖ * κ ≤ Real.exp (γ * ‖l‖ ^ 2) := by
        calc α * ‖l‖ * κ = (α * κ) * ‖l‖ := by ring
          _ ≤ (γ * ‖l‖) * ‖l‖ := mul_le_mul_of_nonneg_right hr2 (norm_nonneg l)
          _ = γ * ‖l‖ ^ 2 := by ring
          _ ≤ Real.exp (γ * ‖l‖ ^ 2) := hγ_exp _ (by positivity)
      calc α * ‖l‖ * ‖Γ ⟨l, hl⟩ - l‖ ≤ α * ‖l‖ * (κ * Real.exp (-γ * ‖l‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hκl (by positivity)
        _ = (α * ‖l‖ * κ) * (Real.exp (γ * ‖l‖ ^ 2))⁻¹ := by
            rw [neg_mul, Real.exp_neg]; ring
        _ ≤ Real.exp (γ * ‖l‖ ^ 2) * (Real.exp (γ * ‖l‖ ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    have hkdist := fockKernelDist1_le h1 h2
    have hexp_prod : Real.exp (-γ * ‖l‖ ^ 2) * Real.exp (α * ‖l‖ ^ 2 / 2) =
        Real.exp (-((γ - α / 2) * ‖l‖ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdecay1 : ‖l‖ * Real.exp (-((γ - α / 2) * ‖l‖ ^ 2)) ≤ (2 * Real.sqrt (γ - α / 2))⁻¹ := by
      have hsq : 2 * Real.sqrt (γ - α / 2) * ‖l‖ ≤ Real.exp ((γ - α / 2) * ‖l‖ ^ 2) := by
        have hs0 := sq_nonneg (Real.sqrt (γ - α / 2) * ‖l‖ - 1)
        have hsqrt : Real.sqrt (γ - α / 2) ^ 2 = γ - α / 2 := Real.sq_sqrt hδ_pos.le
        have hex := Real.add_one_le_exp ((γ - α / 2) * ‖l‖ ^ 2)
        nlinarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm _ (Real.exp _),
        ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (γ - α / 2))]
      linarith
    have hdecay2 : Real.exp (-((γ - α / 2) * ‖l‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hδ_pos, sq_nonneg ‖l‖])
    have hkdist_B1 : fockKernelDist1 α l (Γ ⟨l, hl⟩) ≤ B₁ := by
      have hκl : ‖l - Γ ⟨l, hl⟩‖ ≤ κ * Real.exp (-γ * ‖l‖ ^ 2) := by
        rw [norm_sub_rev]; exact hκ ⟨l, hl⟩
      calc fockKernelDist1 α l (Γ ⟨l, hl⟩)
          ≤ 4 * ‖l - Γ ⟨l, hl⟩‖ * Real.exp (α * ‖l‖ ^ 2 / 2) * (α * ‖l‖ + Real.sqrt α) :=
            hkdist
        _ ≤ 4 * (κ * Real.exp (-γ * ‖l‖ ^ 2)) * Real.exp (α * ‖l‖ ^ 2 / 2) *
              (α * ‖l‖ + Real.sqrt α) := by gcongr
        _ = 4 * κ * (α * (‖l‖ * Real.exp (-((γ - α / 2) * ‖l‖ ^ 2))) +
              Real.sqrt α * Real.exp (-((γ - α / 2) * ‖l‖ ^ 2))) := by
            calc 4 * (κ * Real.exp (-γ * ‖l‖ ^ 2)) * Real.exp (α * ‖l‖ ^ 2 / 2) *
                  (α * ‖l‖ + Real.sqrt α)
                = 4 * κ * ((Real.exp (-γ * ‖l‖ ^ 2) * Real.exp (α * ‖l‖ ^ 2 / 2)) *
                    (α * ‖l‖ + Real.sqrt α)) := by ring
              _ = 4 * κ * (Real.exp (-((γ - α / 2) * ‖l‖ ^ 2)) * (α * ‖l‖ + Real.sqrt α)) := by
                  rw [hexp_prod]
              _ = _ := by ring
        _ ≤ 4 * κ * (α * (2 * Real.sqrt (γ - α / 2))⁻¹ + Real.sqrt α * 1) := by gcongr
        _ = B₁ := by dsimp only [B₁]; ring
    have hFl_le : ‖F l‖ ≤ fockKernelDist1 α l (Γ ⟨l, hl⟩) * ‖F‖ + ‖F (Γ ⟨l, hl⟩)‖ := by
      have hdiff : F l - F (Γ ⟨l, hl⟩) =
          ⟪Complex.fockKernel α l - Complex.fockKernel α (Γ ⟨l, hl⟩), F⟫_ℂ := by
        rw [inner_sub_left, Complex.inner_fockKernel_left, Complex.inner_fockKernel_left]
      calc ‖F l‖ = ‖(F l - F (Γ ⟨l, hl⟩)) + F (Γ ⟨l, hl⟩)‖ := by ring_nf
        _ ≤ ‖F l - F (Γ ⟨l, hl⟩)‖ + ‖F (Γ ⟨l, hl⟩)‖ := norm_add_le _ _
        _ = ‖⟪Complex.fockKernel α l - Complex.fockKernel α (Γ ⟨l, hl⟩), F⟫_ℂ‖ +
              ‖F (Γ ⟨l, hl⟩)‖ := by rw [hdiff]
        _ ≤ ‖Complex.fockKernel α l - Complex.fockKernel α (Γ ⟨l, hl⟩)‖ * ‖F‖ +
              ‖F (Γ ⟨l, hl⟩)‖ := by gcongr; exact norm_inner_le_norm _ _
        _ = fockKernelDist1 α l (Γ ⟨l, hl⟩) * ‖F‖ + ‖F (Γ ⟨l, hl⟩)‖ := by
            rw [fockKernelDist1_apply]
    have hFC : ‖F (Γ ⟨l, hl⟩)‖ ≤ C := hC (Γ ⟨l, hl⟩) ⟨⟨l, hl⟩, rfl⟩
    calc ‖F l‖ ≤ fockKernelDist1 α l (Γ ⟨l, hl⟩) * ‖F‖ + ‖F (Γ ⟨l, hl⟩)‖ := hFl_le
      _ ≤ B₁ * ‖F‖ + C := by gcongr
      _ ≤ max (Real.exp (α / 2 * R ^ 2) * ‖F‖) (B₁ * ‖F‖ + C) := le_max_right _ _

/-! ### 8. Integrability of the Wronskian -/

private lemma map_mulLeft_volume {c : ℂ} (hc : c ≠ 0) :
    Measure.map (c * ·) (volume : Measure ℂ) = ENNReal.ofReal ((‖c‖ ^ 2)⁻¹) • volume := by
  let L : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ c).restrictScalars ℝ
  have hdet : LinearMap.det L = ‖c‖ ^ 2 := by
    rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.det_mulLeft, Complex.normSq_eq_norm_sq]
  have hdet_ne : LinearMap.det L ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) (f := L) hdet_ne
  have hcoe : (L : ℂ → ℂ) = (c * ·) := rfl
  rwa [hcoe, hdet, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hc)))] at h

private lemma integrable_comp_mul_left_iff {E : Type*} [NormedAddCommGroup E] {c : ℂ} (hc : c ≠ 0)
    {F : ℂ → E} :
    Integrable (fun η : ℂ ↦ F (c * η)) volume ↔ Integrable F volume := by
  have he : MeasurableEmbedding (c * ·) := (Homeomorph.mulLeft₀ c hc).measurableEmbedding
  have hne : ENNReal.ofReal ((‖c‖ ^ 2)⁻¹) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hc)))
  rw [← Function.comp_def, ← he.integrable_map_iff, map_mulLeft_volume hc,
    integrable_smul_measure hne ENNReal.ofReal_ne_top]

/-- Polyanalytic Bargmann–Fock derivative difference `F'(z) - α * conj z * F(z)` belongs to
`L²(ℂ, gaussianPlanarMeasure α)`. -/
theorem fPrime_sub_conj_mul_memLp {α : ℝ} [hα : Fact (0 < α)]
    (F : Complex.BargmannFockSpace α) :
    MemLp (fun z : ℂ ↦ deriv (F : ℂ → ℂ) z - (α : ℂ) * starRingEnd ℂ z * F z) 2
      (Complex.gaussianPlanarMeasure α) := by
  have hα_pos : 0 < α := hα.out
  let c : ℂ := ((Real.sqrt (α / Real.pi) : ℝ) : ℂ)
  have hc_pos : 0 < Real.sqrt (α / Real.pi) := Real.sqrt_pos.mpr (div_pos hα_pos Real.pi_pos)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have : NeZero c := ⟨hc0⟩
  have hc_norm_sq : ‖c‖ ^ 2 = α / Real.pi := by
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      Real.sq_sqrt (div_pos hα_pos Real.pi_pos).le]
  have hα_div_eq : α / ‖c‖ ^ 2 = Real.pi := by
    rw [hc_norm_sq, div_div_cancel₀ hα_pos.ne']
  let G₀ := Complex.fockDilation α c F
  let G : Complex.BargmannFockSpace Real.pi :=
    Complex.BargmannFockSpace.ofEntire G₀.differentiable (hα_div_eq ▸ G₀.memLp)
  have hG_apply : ∀ w : ℂ, G w = F (w / c) := fun w ↦ by
    dsimp only [G, G₀]
    rw [Complex.BargmannFockSpace.ofEntire_apply, Complex.fockDilation_apply]
  have hF_eq : ∀ z : ℂ, F z = G (c * z) := fun z ↦ by
    rw [hG_apply, mul_div_cancel_left₀ z hc0]
  have hF_deriv : ∀ z : ℂ, deriv (F : ℂ → ℂ) z = c * deriv (G : ℂ → ℂ) (c * z) := fun z ↦ by
    have hcomp : HasDerivAt (fun w : ℂ ↦ G (c * w)) (c * deriv (G : ℂ → ℂ) (c * z)) z := by
      have hg := (G.differentiable (c * z)).hasDerivAt
      have hm : HasDerivAt (fun w : ℂ ↦ c * w) c z := by
        simpa using (hasDerivAt_id z).const_mul c
      have hc' := hg.comp z hm
      rw [mul_comm] at hc'
      exact hc'
    have heq_fun : (F : ℂ → ℂ) = fun w : ℂ ↦ G (c * w) := funext hF_eq
    rw [heq_fun, hcomp.deriv]
  have hdiff_id : ∀ z : ℂ,
      deriv (F : ℂ → ℂ) z - (α : ℂ) * starRingEnd ℂ z * F z =
        c * (deriv (G : ℂ → ℂ) (c * z) - (Real.pi : ℂ) * starRingEnd ℂ (c * z) * G (c * z)) :=
    fun z ↦ by
    have hcc : c * ((Real.pi : ℂ) * c) = (α : ℂ) := by
      dsimp only [c]
      rw [mul_left_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_pos hα_pos Real.pi_pos).le,
        mul_div_cancel₀ α Real.pi_pos.ne']
    have hconj_c : starRingEnd ℂ c = c := Complex.conj_ofReal _
    rw [hF_deriv z, hF_eq z]
    rw [map_mul (starRingEnd ℂ), hconj_c]
    calc c * deriv (G : ℂ → ℂ) (c * z) - (α : ℂ) * starRingEnd ℂ z * G (c * z)
        = c * deriv (G : ℂ → ℂ) (c * z) - (c * ((Real.pi : ℂ) * c)) * starRingEnd ℂ z *
            G (c * z) := by rw [hcc]
      _ = _ := by ring
  let f : Lp ℂ 2 (volume : Measure ℝ) := Gabor.bargmannTransformPi.symm G
  have hf_eq : Gabor.bargmannTransformPi f = G := Gabor.bargmannTransformPi.apply_symm_apply G
  have hstft := fun w : ℂ ↦ Gabor.stft_hermiteWindowOneLp_mul_bargmannEta f w
  simp_rw [hf_eq] at hstft
  have hint_stft : Integrable (fun w : ℂ ↦
      Real.exp (-Real.pi * ‖w‖ ^ 2) *
        ‖deriv (G : ℂ → ℂ) w - (Real.pi : ℂ) * starRingEnd ℂ w * G w‖ ^ 2) volume := by
    refine (Gabor.integrable_norm_stft_conj_sq Gabor.hermiteWindowOneLp f).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [← hstft w, norm_mul, mul_pow, Gabor.norm_bargmannEta, ← Real.exp_nat_mul]
    calc ‖Gabor.stft Gabor.hermiteWindowOneLp f w.re (-w.im)‖ ^ 2
        = ‖Gabor.stft Gabor.hermiteWindowOneLp f w.re (-w.im)‖ ^ 2 *
            (Real.exp (-Real.pi * ‖w‖ ^ 2) * Real.exp (2 * (Real.pi / 2 * ‖w‖ ^ 2))) := by
          rw [← Real.exp_add, show -Real.pi * ‖w‖ ^ 2 + 2 * (Real.pi / 2 * ‖w‖ ^ 2) = 0 by ring,
            Real.exp_zero, mul_one]
      _ = _ := by ring
  have hint_comp := (integrable_comp_mul_left_iff hc0).mpr hint_stft
  have hmeas : AEStronglyMeasurable
      (fun z : ℂ ↦ deriv (F : ℂ → ℂ) z - (α : ℂ) * starRingEnd ℂ z * F z)
      (Complex.gaussianPlanarMeasure α) := by
    have hcont : Continuous
        (fun z : ℂ ↦ deriv (F : ℂ → ℂ) z - (α : ℂ) * starRingEnd ℂ z * F z) :=
      (F.differentiable.deriv.continuous).sub
        ((continuous_const.mul continuous_conj).mul F.continuous)
    exact hcont.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas,
    Complex.integrable_gaussianPlanarMeasure_iff hα_pos.le]
  refine (hint_comp.const_mul ((α / Real.pi) * ‖c‖ ^ 2)).congr
    (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [hdiff_id z, norm_mul, mul_pow, norm_mul, mul_pow, hc_norm_sq,
    show -Real.pi * (α / Real.pi * ‖z‖ ^ 2) = -α * ‖z‖ ^ 2 by field_simp [Real.pi_pos.ne']]
  ring

/-- For `F, H ∈ BargmannFockSpace α`, the Wronskian `F H' - F' H` belongs to
`BargmannFockSpace (2 * α)`. -/
theorem wronskian_mem_fock_two_mul {α : ℝ} [hα : Fact (0 < α)]
    (F H : Complex.BargmannFockSpace α) :
    ∃ W : Complex.BargmannFockSpace (2 * α),
      ∀ z : ℂ, W z = F z * deriv (H : ℂ → ℂ) z - deriv (F : ℂ → ℂ) z * H z := by
  have hα_pos : 0 < α := hα.out
  have h2α_pos : 0 < 2 * α := by positivity
  let Wfun : ℂ → ℂ := fun z ↦ F z * deriv (H : ℂ → ℂ) z - deriv (F : ℂ → ℂ) z * H z
  have hdiff : Differentiable ℂ Wfun :=
    (F.differentiable.mul H.differentiable.deriv).sub
      (F.differentiable.deriv.mul H.differentiable)
  let Ftilde : ℂ → ℂ := fun z ↦ deriv (F : ℂ → ℂ) z - (α : ℂ) * starRingEnd ℂ z * F z
  let Htilde : ℂ → ℂ := fun z ↦ deriv (H : ℂ → ℂ) z - (α : ℂ) * starRingEnd ℂ z * H z
  have hmemF : MemLp Ftilde 2 (Complex.gaussianPlanarMeasure α) := fPrime_sub_conj_mul_memLp F
  have hmemH : MemLp Htilde 2 (Complex.gaussianPlanarMeasure α) := fPrime_sub_conj_mul_memLp H
  have hF_vol : Integrable (fun z : ℂ ↦ ((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2)) •
      ‖Ftilde z‖ ^ 2) volume :=
    (Complex.integrable_gaussianPlanarMeasure_iff hα_pos.le).mp
      ((memLp_two_iff_integrable_sq_norm hmemF.aestronglyMeasurable).mp hmemF)
  have hH_vol : Integrable (fun z : ℂ ↦ ((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2)) •
      ‖Htilde z‖ ^ 2) volume :=
    (Complex.integrable_gaussianPlanarMeasure_iff hα_pos.le).mp
      ((memLp_two_iff_integrable_sq_norm hmemH.aestronglyMeasurable).mp hmemH)
  have hmaj : Integrable (fun z : ℂ ↦
      2 * (‖F‖ ^ 2 * (((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2)) • ‖Htilde z‖ ^ 2) +
        ‖H‖ ^ 2 * (((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2)) • ‖Ftilde z‖ ^ 2))) volume :=
    ((hH_vol.const_mul (‖F‖ ^ 2)).add (hF_vol.const_mul (‖H‖ ^ 2))).const_mul 2
  have hmemW : MemLp Wfun 2 (Complex.gaussianPlanarMeasure (2 * α)) := by
    rw [memLp_two_iff_integrable_sq_norm hdiff.continuous.aestronglyMeasurable,
      Complex.integrable_gaussianPlanarMeasure_iff h2α_pos.le]
    have hconst : Integrable (fun z : ℂ ↦
        (2 : ℝ) * (2 * (‖F‖ ^ 2 * (((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2)) • ‖Htilde z‖ ^ 2) +
          ‖H‖ ^ 2 * (((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2)) • ‖Ftilde z‖ ^ 2)))) volume :=
      hmaj.const_mul 2
    refine hconst.mono (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
    have hW_id : Wfun z = F z * Htilde z - Ftilde z * H z := by
      dsimp only [Wfun, Ftilde, Htilde]
      ring
    have hsq_sub : ‖Wfun z‖ ^ 2 ≤ 2 * (‖F z * Htilde z‖ ^ 2 + ‖Ftilde z * H z‖ ^ 2) := by
      rw [hW_id]
      have htri : ‖F z * Htilde z - Ftilde z * H z‖ ≤ ‖F z * Htilde z‖ + ‖Ftilde z * H z‖ :=
        norm_sub_le _ _
      nlinarith [sq_nonneg (‖F z * Htilde z‖ - ‖Ftilde z * H z‖),
        norm_nonneg (F z * Htilde z - Ftilde z * H z)]
    have hF_sq : ‖F z‖ ^ 2 ≤ Real.exp (α * ‖z‖ ^ 2) * ‖F‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (F.norm_apply_le z) 2
      rw [mul_pow, ← Real.exp_nat_mul] at hsq
      simpa [show (2 : ℝ) * (α / 2 * ‖z‖ ^ 2) = α * ‖z‖ ^ 2 by ring] using hsq
    have hH_sq : ‖H z‖ ^ 2 ≤ Real.exp (α * ‖z‖ ^ 2) * ‖H‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (H.norm_apply_le z) 2
      rw [mul_pow, ← Real.exp_nat_mul] at hsq
      simpa [show (2 : ℝ) * (α / 2 * ‖z‖ ^ 2) = α * ‖z‖ ^ 2 by ring] using hsq
    have h1 : Real.exp (-(2 * α) * ‖z‖ ^ 2) * ‖F z * Htilde z‖ ^ 2 ≤
        ‖F‖ ^ 2 * (Real.exp (-α * ‖z‖ ^ 2) * ‖Htilde z‖ ^ 2) := by
      rw [norm_mul, mul_pow]
      calc Real.exp (-(2 * α) * ‖z‖ ^ 2) * (‖F z‖ ^ 2 * ‖Htilde z‖ ^ 2)
          ≤ Real.exp (-(2 * α) * ‖z‖ ^ 2) *
              ((Real.exp (α * ‖z‖ ^ 2) * ‖F‖ ^ 2) * ‖Htilde z‖ ^ 2) := by gcongr
        _ = ‖F‖ ^ 2 * ((Real.exp (-(2 * α) * ‖z‖ ^ 2) * Real.exp (α * ‖z‖ ^ 2)) *
              ‖Htilde z‖ ^ 2) := by ring
        _ = ‖F‖ ^ 2 * (Real.exp (-α * ‖z‖ ^ 2) * ‖Htilde z‖ ^ 2) := by
            rw [← Real.exp_add]; congr 3; ring
    have h2 : Real.exp (-(2 * α) * ‖z‖ ^ 2) * ‖Ftilde z * H z‖ ^ 2 ≤
        ‖H‖ ^ 2 * (Real.exp (-α * ‖z‖ ^ 2) * ‖Ftilde z‖ ^ 2) := by
      rw [norm_mul, mul_pow]
      calc Real.exp (-(2 * α) * ‖z‖ ^ 2) * (‖Ftilde z‖ ^ 2 * ‖H z‖ ^ 2)
          ≤ Real.exp (-(2 * α) * ‖z‖ ^ 2) *
              (‖Ftilde z‖ ^ 2 * (Real.exp (α * ‖z‖ ^ 2) * ‖H‖ ^ 2)) := by gcongr
        _ = ‖H‖ ^ 2 * ((Real.exp (-(2 * α) * ‖z‖ ^ 2) * Real.exp (α * ‖z‖ ^ 2)) *
              ‖Ftilde z‖ ^ 2) := by ring
        _ = ‖H‖ ^ 2 * (Real.exp (-α * ‖z‖ ^ 2) * ‖Ftilde z‖ ^ 2) := by
            rw [← Real.exp_add]; congr 3; ring
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    calc (2 * α / Real.pi) * Real.exp (-(2 * α) * ‖z‖ ^ 2) * ‖Wfun z‖ ^ 2
        ≤ (2 * α / Real.pi) * Real.exp (-(2 * α) * ‖z‖ ^ 2) *
            (2 * (‖F z * Htilde z‖ ^ 2 + ‖Ftilde z * H z‖ ^ 2)) := by gcongr
      _ = (2 : ℝ) * (2 * (α / Real.pi * (Real.exp (-(2 * α) * ‖z‖ ^ 2) * ‖F z * Htilde z‖ ^ 2 +
            Real.exp (-(2 * α) * ‖z‖ ^ 2) * ‖Ftilde z * H z‖ ^ 2))) := by ring
      _ ≤ (2 : ℝ) * (2 * (α / Real.pi *
            (‖F‖ ^ 2 * (Real.exp (-α * ‖z‖ ^ 2) * ‖Htilde z‖ ^ 2) +
              ‖H‖ ^ 2 * (Real.exp (-α * ‖z‖ ^ 2) * ‖Ftilde z‖ ^ 2)))) := by gcongr
      _ = _ := by ring
  exact ⟨Complex.BargmannFockSpace.ofEntire hdiff hmemW, fun z ↦
    Complex.BargmannFockSpace.ofEntire_apply hdiff hmemW z⟩

end Papers.arxiv_2308_00385
