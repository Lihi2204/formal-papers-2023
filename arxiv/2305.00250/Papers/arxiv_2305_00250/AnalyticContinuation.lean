module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Ning, Fuqun Han, Jun Zou, "A
   direct sampling-based deep learning approach for inverse medium scattering problems",
   arXiv:2305.00250, https://arxiv.org/abs/2305.00250, DOI:
   https://doi.org/10.1088/1361-6420/ad0dba. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00250.Defs
public import Papers.arxiv_2305_00250.HankelDerivatives
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Real-Analytic Continuation of the Direct Sampling Operator on `B(0, R)`

Proves that for `N ∈ {2, 3}`, `k > 0`, `R > 0`, and any `u ∈ L²(∂B(0, R))`, if
`𝒯(u)(x) = ∫_S u(y) star(G(x, y)) dS(y)` vanishes on a nonempty open subset `Ω ⊆ B(0, R)`, then
`𝒯(u)(x) = 0` throughout `B(0, R)`:

* Complexifies the squared Euclidean distance along segments `γ(w) = (1 - w) x₀ + w x₁` via
  `complexDistSq x₀ x₁ w y = ∑ i : Fin N, ((1 - w) x₀ᵢ + w x₁ᵢ - yᵢ)^2`, establishing a uniform
  positive lower bound `(complexDistSq x₀ x₁ w y).re ≥ (3/4) δ^2 > 0` on an open convex complex
  neighborhood `U_C` of `[0, 1]`.
* Holomorphically extends the conjugate Green's kernel `star(G(x, y))` across `U_C` via the
  principal square root `exp((1/2) log(complexDistSq x₀ x₁ w y))` and Hankel / exponential kernels,
  differentiating under the Bochner integral sign.
* Applies the complex identity theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`) on
  `U_C` to propagate vanishing from `Ω` to all of `B(0, R)`.

## Source correspondence

* `dl_dsm27april23.tex` (`arXiv:2305.00250`):
  * Theorem 1: real-analytic continuation of `𝒯(u)` from any nonempty open
    subdomain `Ω ⊆ B(0, R)` to all of `B(0, R)`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_00250

/-! ### Complexified squared distance along segments in `B(0, R)` -/

/-- Complexified squared distance `∑_{i=1}^N ((1 - w) x₀ᵢ + w x₁ᵢ - yᵢ)^2` along the complex line
through `x₀, x₁ ∈ ℝ^N` evaluated at `y ∈ ℝ^N`. -/
private def complexDistSq {N : ℕ} (x₀ x₁ : Euc N) (w : ℂ) (y : Euc N) : ℂ :=
  ∑ i : Fin N, (((1 - w) * (x₀ i : ℂ) + w * (x₁ i : ℂ) - (y i : ℂ)) ^ 2)

/-- `w`-derivative of `complexDistSq x₀ x₁ w y`. -/
private def complexDistSqDeriv {N : ℕ} (x₀ x₁ : Euc N) (w : ℂ) (y : Euc N) : ℂ :=
  ∑ i : Fin N,
    (2 * ((1 - w) * (x₀ i : ℂ) + w * (x₁ i : ℂ) - (y i : ℂ)) * ((x₁ i : ℂ) - (x₀ i : ℂ)))

private theorem hasDerivAt_complexDistSq {N : ℕ} (x₀ x₁ : Euc N) (w : ℂ) (y : Euc N) :
    HasDerivAt (fun z : ℂ ↦ complexDistSq x₀ x₁ z y) (complexDistSqDeriv x₀ x₁ w y) w := by
  unfold complexDistSq complexDistSqDeriv
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hlin : HasDerivAt
      (fun z : ℂ ↦ (1 - z) * (x₀ i : ℂ) + z * (x₁ i : ℂ) - (y i : ℂ))
      ((x₁ i : ℂ) - (x₀ i : ℂ)) w := by
    have h1 : HasDerivAt
        (fun z : ℂ ↦ ((x₁ i : ℂ) - (x₀ i : ℂ)) * z + ((x₀ i : ℂ) - (y i : ℂ)))
        ((x₁ i : ℂ) - (x₀ i : ℂ)) w := by
      simpa using ((hasDerivAt_id w).const_mul ((x₁ i : ℂ) - (x₀ i : ℂ))).add_const
        ((x₀ i : ℂ) - (y i : ℂ))
    have hfun : (fun z : ℂ ↦ (1 - z) * (x₀ i : ℂ) + z * (x₁ i : ℂ) - (y i : ℂ)) =
        fun z : ℂ ↦ ((x₁ i : ℂ) - (x₀ i : ℂ)) * z + ((x₀ i : ℂ) - (y i : ℂ)) :=
      funext fun z ↦ by ring
    rwa [hfun]
  have hsq : HasDerivAt
      (fun z : ℂ ↦ ((1 - z) * (x₀ i : ℂ) + z * (x₁ i : ℂ) - (y i : ℂ)) ^ 2)
      (2 * ((1 - w) * (x₀ i : ℂ) + w * (x₁ i : ℂ) - (y i : ℂ)) * ((x₁ i : ℂ) - (x₀ i : ℂ))) w := by
    have heq :
        ((x₁ i : ℂ) - (x₀ i : ℂ)) * ((1 - w) * (x₀ i : ℂ) + w * (x₁ i : ℂ) - (y i : ℂ)) +
          ((1 - w) * (x₀ i : ℂ) + w * (x₁ i : ℂ) - (y i : ℂ)) * ((x₁ i : ℂ) - (x₀ i : ℂ)) =
        2 * ((1 - w) * (x₀ i : ℂ) + w * (x₁ i : ℂ) - (y i : ℂ)) * ((x₁ i : ℂ) - (x₀ i : ℂ)) := by
      ring
    have hm := (hlin.mul hlin).congr_deriv heq
    have hfun_sq :
        ((fun z : ℂ ↦ (1 - z) * (x₀ i : ℂ) + z * (x₁ i : ℂ) - (y i : ℂ)) *
          fun z : ℂ ↦ (1 - z) * (x₀ i : ℂ) + z * (x₁ i : ℂ) - (y i : ℂ)) =
        fun z : ℂ ↦ ((1 - z) * (x₀ i : ℂ) + z * (x₁ i : ℂ) - (y i : ℂ)) ^ 2 :=
      funext fun z ↦ (sq _).symm
    rwa [hfun_sq] at hm
  exact hsq

private theorem complexDistSq_ofReal {N : ℕ} (x₀ x₁ : Euc N) (t : ℝ) (y : Euc N) :
    complexDistSq x₀ x₁ (t : ℂ) y =
      ((‖(1 - t) • x₀ + t • x₁ - y‖ ^ 2 : ℝ) : ℂ) := by
  unfold complexDistSq
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (((1 - t) • x₀ + t • x₁ - y) i : ℂ) =
      (1 - (t : ℂ)) * (x₀ i : ℂ) + (t : ℂ) * (x₁ i : ℂ) - (y i : ℂ) := by
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow, hcoord]

private theorem complexDistSq_re_eq {N : ℕ} (x₀ x₁ : Euc N) (w : ℂ) (y : Euc N) :
    (complexDistSq x₀ x₁ w y).re =
      ‖(1 - w.re) • x₀ + w.re • x₁ - y‖ ^ 2 - w.im ^ 2 * ‖x₁ - x₀‖ ^ 2 := by
  unfold complexDistSq
  rw [Complex.re_sum, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set a : ℝ := (1 - w.re) * x₀ i + w.re * x₁ i - y i
  set b : ℝ := x₁ i - x₀ i
  have hterm : (1 - w) * (x₀ i : ℂ) + w * (x₁ i : ℂ) - (y i : ℂ) =
      (a : ℂ) + ((w.im * b : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · dsimp only [a, b]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.one_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · dsimp only [a, b]
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [hterm]
  have hsq_re : (((a : ℂ) + ((w.im * b : ℝ) : ℂ) * Complex.I) ^ 2).re =
      a ^ 2 - w.im ^ 2 * b ^ 2 := by
    have hexp : ((a : ℂ) + ((w.im * b : ℝ) : ℂ) * Complex.I) ^ 2 =
        ((a ^ 2 - w.im ^ 2 * b ^ 2 : ℝ) : ℂ) +
          ((2 * a * w.im * b : ℝ) : ℂ) * Complex.I := by
      calc ((a : ℂ) + ((w.im * b : ℝ) : ℂ) * Complex.I) ^ 2
          = (a : ℂ) ^ 2 + 2 * (a : ℂ) * ((w.im * b : ℝ) : ℂ) * Complex.I +
              (((w.im * b : ℝ) : ℂ)) ^ 2 * (Complex.I * Complex.I) := by ring
        _ = ((a ^ 2 - w.im ^ 2 * b ^ 2 : ℝ) : ℂ) +
              ((2 * a * w.im * b : ℝ) : ℂ) * Complex.I := by
            rw [Complex.I_mul_I]
            push_cast
            ring
    rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hsq_re]
  have ha_norm : ‖((1 - w.re) • x₀ + w.re • x₁ - y) i‖ ^ 2 = a ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    simp [a]
  have hb_norm : ‖(x₁ - x₀) i‖ ^ 2 = b ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    simp [b]
  rw [ha_norm, hb_norm]

/-! ### Principal complex square root and conjugate Green's kernel extension -/

/-- Principal square root `exp((1/2) log z)` on `Complex.slitPlane`. -/
private def csqrt (z : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log z)

private theorem hasDerivAt_csqrt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt csqrt ((1 / 2 : ℂ) * z⁻¹ * csqrt z) z := by
  have hlog : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) * Complex.log w) ((1 / 2 : ℂ) * z⁻¹) z :=
    (Complex.hasDerivAt_log hz).const_mul (1 / 2 : ℂ)
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log w))
      (Complex.exp ((1 / 2 : ℂ) * Complex.log z) * ((1 / 2 : ℂ) * z⁻¹)) z :=
    (Complex.hasDerivAt_exp ((1 / 2 : ℂ) * Complex.log z)).comp z hlog
  exact hexp.congr_deriv (by unfold csqrt; ring)

private theorem csqrt_ofReal_of_pos {s : ℝ} (hs : 0 < s) :
    csqrt (s : ℂ) = (Real.sqrt s : ℂ) := by
  unfold csqrt
  rw [← Complex.ofReal_log hs.le]
  have hmul : (1 / 2 : ℂ) * (Real.log s : ℂ) = ((Real.log s * (1 / 2 : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hmul, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs]

private theorem csqrt_re_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    0 < (csqrt z).re := by
  unfold csqrt
  have harg_abs : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have him : ((1 / 2 : ℂ) * Complex.log z).im = (1 / 2 : ℝ) * z.arg := by
    simp [Complex.log_im]
  rw [Complex.exp_re, him]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  rw [abs_lt] at harg_abs
  constructor <;> linarith

private theorem continuousOn_csqrt : ContinuousOn csqrt Complex.slitPlane := by
  intro z hz
  exact (hasDerivAt_csqrt hz).continuousAt.continuousWithinAt

/-- Complexified conjugate Green's kernel `star(G((1 - w) x₀ + w x₁, y))` on `U_C`. -/
private def complexConjGreen {N : ℕ} {R : ℝ} (k : ℝ) (x₀ x₁ : Euc N) (w : ℂ)
    (y : sphere (0 : Euc N) R) : ℂ :=
  if N = 2 then
    (-Complex.I / 4) * Complex.hankelH2 0 ((k : ℂ) * csqrt (complexDistSq x₀ x₁ w y))
  else
    Complex.exp (Complex.I * (k : ℂ) * csqrt (complexDistSq x₀ x₁ w y)) /
      ((4 * Real.pi : ℂ) * csqrt (complexDistSq x₀ x₁ w y))

/-- Complex `w`-derivative of `complexConjGreen k x₀ x₁ w y`. -/
private def complexConjGreenDeriv {N : ℕ} {R : ℝ} (k : ℝ) (x₀ x₁ : Euc N) (w : ℂ)
    (y : sphere (0 : Euc N) R) : ℂ :=
  let γ := complexDistSq x₀ x₁ w y
  let γ' := complexDistSqDeriv x₀ x₁ w y
  let s := csqrt γ
  let s' := (1 / 2 : ℂ) * γ⁻¹ * s * γ'
  let ζ := (k : ℂ) * s
  let ζ' := (k : ℂ) * s'
  if N = 2 then
    (-Complex.I / 4) * ((-Complex.hankelH2 1 ζ) * ζ')
  else
    ((Complex.exp (Complex.I * ζ) * (Complex.I * ζ')) * ((4 * Real.pi : ℂ) * s) -
      Complex.exp (Complex.I * ζ) * ((4 * Real.pi : ℂ) * s')) /
      (((4 * Real.pi : ℂ) * s) ^ 2)

private theorem hasDerivAt_complexConjGreen {N : ℕ} {k R : ℝ} (hk : 0 < k)
    (x₀ x₁ : Euc N) {w : ℂ} (y : sphere (0 : Euc N) R)
    (hγ_re : 0 < (complexDistSq x₀ x₁ w y).re) :
    HasDerivAt (fun z : ℂ ↦ complexConjGreen (R := R) k x₀ x₁ z y)
      (complexConjGreenDeriv (R := R) k x₀ x₁ w y) w := by
  set γ := complexDistSq x₀ x₁ w y
  set γ' := complexDistSqDeriv x₀ x₁ w y
  set s := csqrt γ
  set s' := (1 / 2 : ℂ) * γ⁻¹ * s * γ'
  have hγ_slit : γ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hγ_re)
  have hs_re : 0 < s.re := csqrt_re_pos_of_re_pos hγ_re
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_re
  have hζ_re : 0 < ((k : ℂ) * s).re := by
    simpa using mul_pos hk hs_re
  have hζ_slit : (k : ℂ) * s ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hζ_re)
  have hs_deriv : HasDerivAt (fun z : ℂ ↦ csqrt (complexDistSq x₀ x₁ z y)) s' w := by
    have heq : (1 / 2 : ℂ) * γ⁻¹ * s * γ' = s' := rfl
    exact ((hasDerivAt_csqrt hγ_slit).comp w (hasDerivAt_complexDistSq x₀ x₁ w y)).congr_deriv heq
  have hζ_deriv : HasDerivAt (fun z : ℂ ↦ (k : ℂ) * csqrt (complexDistSq x₀ x₁ z y))
      ((k : ℂ) * s') w :=
    hs_deriv.const_mul (k : ℂ)
  unfold complexConjGreen complexConjGreenDeriv
  dsimp only
  split_ifs
  · have hh2 := (Complex.hasDerivAt_hankelH2 0 hζ_slit).comp w hζ_deriv
    have heq1 :
        ((0 / ((k : ℂ) * s) * Complex.hankelH2 0 ((k : ℂ) * s) -
          Complex.hankelH2 (0 + 1) ((k : ℂ) * s)) * ((k : ℂ) * s')) =
        ((-Complex.hankelH2 1 ((k : ℂ) * s)) * ((k : ℂ) * s')) := by
      simp only [zero_div, zero_mul, zero_sub, zero_add]
    have hh2' : HasDerivAt
        (fun z : ℂ ↦ Complex.hankelH2 0 ((k : ℂ) * csqrt (complexDistSq x₀ x₁ z y)))
        ((-Complex.hankelH2 1 ((k : ℂ) * s)) * ((k : ℂ) * s')) w :=
      hh2.congr_deriv heq1
    exact hh2'.const_mul (-Complex.I / 4)
  · have harg : HasDerivAt
        (fun z : ℂ ↦ Complex.I * (k : ℂ) * csqrt (complexDistSq x₀ x₁ z y))
        (Complex.I * ((k : ℂ) * s')) w := by
      have hmul : (fun z : ℂ ↦ Complex.I * (k : ℂ) * csqrt (complexDistSq x₀ x₁ z y)) =
          fun z : ℂ ↦ Complex.I * ((k : ℂ) * csqrt (complexDistSq x₀ x₁ z y)) :=
        funext fun z ↦ mul_assoc Complex.I (k : ℂ) (csqrt (complexDistSq x₀ x₁ z y))
      rw [hmul]
      exact hζ_deriv.const_mul Complex.I
    have heq2 :
        Complex.exp (Complex.I * (k : ℂ) * s) * (Complex.I * ((k : ℂ) * s')) =
        Complex.exp (Complex.I * ((k : ℂ) * s)) * (Complex.I * ((k : ℂ) * s')) := by
      rw [mul_assoc Complex.I (k : ℂ) s]
    have hexp_deriv : HasDerivAt
        (fun z : ℂ ↦ Complex.exp (Complex.I * (k : ℂ) * csqrt (complexDistSq x₀ x₁ z y)))
        (Complex.exp (Complex.I * ((k : ℂ) * s)) * (Complex.I * ((k : ℂ) * s'))) w :=
      ((Complex.hasDerivAt_exp (Complex.I * (k : ℂ) * csqrt (complexDistSq x₀ x₁ w y))).comp w
        harg).congr_deriv heq2
    have hden_deriv : HasDerivAt
        (fun z : ℂ ↦ (4 * Real.pi : ℂ) * csqrt (complexDistSq x₀ x₁ z y))
        ((4 * Real.pi : ℂ) * s') w :=
      hs_deriv.const_mul (4 * Real.pi : ℂ)
    have hden_ne : (4 * Real.pi : ℂ) * s ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) hs_ne
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have heq3 :
        ((Complex.exp (Complex.I * ((k : ℂ) * s)) * (Complex.I * ((k : ℂ) * s'))) *
            ((4 * Real.pi : ℂ) * s) -
          Complex.exp (Complex.I * (k : ℂ) * s) * ((4 * Real.pi : ℂ) * s')) /
          (((4 * Real.pi : ℂ) * s) ^ 2) =
        ((Complex.exp (Complex.I * ((k : ℂ) * s)) * (Complex.I * ((k : ℂ) * s'))) *
            ((4 * Real.pi : ℂ) * s) -
          Complex.exp (Complex.I * ((k : ℂ) * s)) * ((4 * Real.pi : ℂ) * s')) /
          (((4 * Real.pi : ℂ) * s) ^ 2) := by
      rw [mul_assoc Complex.I (k : ℂ) s]
    exact (hexp_deriv.div hden_deriv hden_ne).congr_deriv heq3

private theorem continuousOn_complexConjGreenDeriv {N : ℕ} {k R : ℝ} (hk : 0 < k)
    (x₀ x₁ : Euc N) {U : Set ℂ}
    (hγ_re : ∀ w ∈ U, ∀ y : sphere (0 : Euc N) R, 0 < (complexDistSq x₀ x₁ w y).re) :
    ContinuousOn
      (fun p : ℂ × sphere (0 : Euc N) R ↦ complexConjGreenDeriv (R := R) k x₀ x₁ p.1 p.2)
      (U ×ˢ Set.univ) := by
  have hγ_cont : Continuous (fun p : ℂ × sphere (0 : Euc N) R ↦ complexDistSq x₀ x₁ p.1 p.2) := by
    unfold complexDistSq
    fun_prop
  have hγ'_cont :
      Continuous (fun p : ℂ × sphere (0 : Euc N) R ↦ complexDistSqDeriv x₀ x₁ p.1 p.2) := by
    unfold complexDistSqDeriv
    fun_prop
  have hγ_slit : ∀ p ∈ U ×ˢ (Set.univ : Set (sphere (0 : Euc N) R)),
      complexDistSq x₀ x₁ p.1 p.2 ∈ Complex.slitPlane := fun p hp ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hγ_re p.1 hp.1 p.2))
  have hγ_ne : ∀ p ∈ U ×ˢ (Set.univ : Set (sphere (0 : Euc N) R)),
      complexDistSq x₀ x₁ p.1 p.2 ≠ 0 := fun p hp ↦
    Complex.slitPlane_ne_zero (hγ_slit p hp)
  have hs_cont : ContinuousOn
      (fun p : ℂ × sphere (0 : Euc N) R ↦ csqrt (complexDistSq x₀ x₁ p.1 p.2))
      (U ×ˢ Set.univ) :=
    continuousOn_csqrt.comp hγ_cont.continuousOn hγ_slit
  have hs'_cont : ContinuousOn
      (fun p : ℂ × sphere (0 : Euc N) R ↦
        (1 / 2 : ℂ) * (complexDistSq x₀ x₁ p.1 p.2)⁻¹ *
          csqrt (complexDistSq x₀ x₁ p.1 p.2) * complexDistSqDeriv x₀ x₁ p.1 p.2)
      (U ×ˢ Set.univ) :=
    ((continuousOn_const.mul (hγ_cont.continuousOn.inv₀ hγ_ne)).mul hs_cont).mul
      hγ'_cont.continuousOn
  have hζ_cont : ContinuousOn
      (fun p : ℂ × sphere (0 : Euc N) R ↦ (k : ℂ) * csqrt (complexDistSq x₀ x₁ p.1 p.2))
      (U ×ˢ Set.univ) :=
    continuousOn_const.mul hs_cont
  have hζ'_cont : ContinuousOn
      (fun p : ℂ × sphere (0 : Euc N) R ↦
        (k : ℂ) * ((1 / 2 : ℂ) * (complexDistSq x₀ x₁ p.1 p.2)⁻¹ *
          csqrt (complexDistSq x₀ x₁ p.1 p.2) * complexDistSqDeriv x₀ x₁ p.1 p.2))
      (U ×ˢ Set.univ) :=
    continuousOn_const.mul hs'_cont
  unfold complexConjGreenDeriv
  dsimp only
  split_ifs
  · have hζ_slit : ∀ p ∈ U ×ˢ (Set.univ : Set (sphere (0 : Euc N) R)),
        (k : ℂ) * csqrt (complexDistSq x₀ x₁ p.1 p.2) ∈ Complex.slitPlane := by
      intro p hp
      have hs_re : 0 < (csqrt (complexDistSq x₀ x₁ p.1 p.2)).re :=
        csqrt_re_pos_of_re_pos (hγ_re p.1 hp.1 p.2)
      have hre : 0 < ((k : ℂ) * csqrt (complexDistSq x₀ x₁ p.1 p.2)).re := by
        simpa using mul_pos hk hs_re
      exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    have hh2_cont : ContinuousOn
        (fun p : ℂ × sphere (0 : Euc N) R ↦
          Complex.hankelH2 1 ((k : ℂ) * csqrt (complexDistSq x₀ x₁ p.1 p.2)))
        (U ×ˢ Set.univ) :=
      (Complex.analyticOnNhd_hankelH2 1).continuousOn.comp hζ_cont hζ_slit
    exact continuousOn_const.mul (hh2_cont.neg.mul hζ'_cont)
  · have hden_ne : ∀ p ∈ U ×ˢ (Set.univ : Set (sphere (0 : Euc N) R)),
        (4 * Real.pi : ℂ) * csqrt (complexDistSq x₀ x₁ p.1 p.2) ≠ 0 := by
      intro p hp
      have hs_re : 0 < (csqrt (complexDistSq x₀ x₁ p.1 p.2)).re :=
        csqrt_re_pos_of_re_pos (hγ_re p.1 hp.1 p.2)
      have hs_ne : csqrt (complexDistSq x₀ x₁ p.1 p.2) ≠ 0 := fun h ↦ by simp [h] at hs_re
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) hs_ne
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp_cont : ContinuousOn
        (fun p : ℂ × sphere (0 : Euc N) R ↦
          Complex.exp (Complex.I * ((k : ℂ) * csqrt (complexDistSq x₀ x₁ p.1 p.2))))
        (U ×ˢ Set.univ) :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hζ_cont)
    exact ((hexp_cont.mul (continuousOn_const.mul hζ'_cont)).mul
      (continuousOn_const.mul hs_cont) |>.sub
      (hexp_cont.mul (continuousOn_const.mul hs'_cont))).div
      ((continuousOn_const.mul hs_cont).pow 2)
      (fun p hp ↦ pow_ne_zero 2 (hden_ne p hp))

private theorem star_hankelH1_zero_ofReal {x : ℝ} (hx : 0 < x) :
    star (Complex.hankelH1 0 (x : ℂ)) = Complex.hankelH2 0 (x : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.hankelH1_eq 0 hx0, Complex.hankelH2_eq 0 hx0]
  obtain ⟨rY, hrY⟩ := exists_ofReal_besselY 0 hx
  have hrY' : Complex.besselY 0 (x : ℂ) = (rY : ℂ) := by simpa using hrY
  have hrJ : Complex.besselJ 0 (x : ℂ) = ((Real.besselJ 0 x : ℝ) : ℂ) :=
    (Real.ofReal_besselJ_of_pos 0 hx).symm
  rw [hrJ, hrY']
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem complexConjGreen_ofReal_eq_star_freeSpaceGreen {N : ℕ} {k R : ℝ} (hk : 0 < k)
    (x₀ x₁ : Euc N) {t : ℝ} (y : sphere (0 : Euc N) R)
    (hne : (1 - t) • x₀ + t • x₁ ≠ (y : Euc N)) :
    complexConjGreen (R := R) k x₀ x₁ (t : ℂ) y =
      star (freeSpaceGreen N k ((1 - t) • x₀ + t • x₁) (y : Euc N)) := by
  set r : ℝ := ‖(1 - t) • x₀ + t • x₁ - (y : Euc N)‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsq_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hcs : csqrt (complexDistSq x₀ x₁ (t : ℂ) y) = (r : ℂ) := by
    rw [complexDistSq_ofReal, csqrt_ofReal_of_pos hsq_pos, Real.sqrt_sq hr_pos.le]
  unfold complexConjGreen
  rw [hcs, freeSpaceGreen_def, ite_eq_right fun h ↦ False.elim (hne h)]
  split_ifs
  · have hkr : 0 < k * r := mul_pos hk hr_pos
    have hmul : (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) := by push_cast; rfl
    have hcoeff : star (Complex.I / 4 : ℂ) = -Complex.I / 4 := by
      simp only [star_div₀, Complex.star_def, Complex.conj_I, map_ofNat]
    rw [hmul, star_mul, star_hankelH1_zero_ofReal hkr, hcoeff, mul_comm]
  · simp only [star_div₀, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal]
    dsimp only [r]
    push_cast
    congr 1
    congr 1
    ring

/-! ### Complex strip geometry and holomorphic extension of `𝒯(u)` -/

private def complexRect (η r₀ : ℝ) : Set ℂ :=
  {w : ℂ | w.re ∈ Ioo (-η) (1 + η) ∧ |w.im| < r₀}

private theorem isOpen_complexRect (η r₀ : ℝ) : IsOpen (complexRect η r₀) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

private theorem convex_complexRect (η r₀ : ℝ) : Convex ℝ (complexRect η r₀) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1 := hw₁.1.1
    have h2 := hw₂.1.1
    have heq_eta : a * (-η) + b * (-η) = -η := by
      calc a * (-η) + b * (-η) = -((a + b) * η) := by ring
        _ = -η := by rw [hab, one_mul]
    rw [← heq_eta]
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; simpa using h2
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hapos)
        (mul_le_mul_of_nonneg_left h2.le hb)
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1 := hw₁.1.2
    have h2 := hw₂.1.2
    have heq_eta : a * (1 + η) + b * (1 + η) = 1 + η := by
      calc a * (1 + η) + b * (1 + η) = (a + b) * (1 + η) := by ring
        _ = 1 + η := by rw [hab, one_mul]
    rw [← heq_eta]
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; simpa using h2
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hapos)
        (mul_le_mul_of_nonneg_left h2.le hb)
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have h1 := hw₁.2
    have h2 := hw₂.2
    have habs : |a * w₁.im + b * w₂.im| ≤ a * |w₁.im| + b * |w₂.im| := by
      calc |a * w₁.im + b * w₂.im|
          ≤ |a * w₁.im| + |b * w₂.im| := abs_add_le _ _
        _ = a * |w₁.im| + b * |w₂.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have heq_r0 : a * r₀ + b * r₀ = r₀ := by
      calc a * r₀ + b * r₀ = (a + b) * r₀ := by ring
        _ = r₀ := by rw [hab, one_mul]
    refine lt_of_le_of_lt habs ?_
    rw [← heq_r0]
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; simpa using h2
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hapos)
        (mul_le_mul_of_nonneg_left h2.le hb)

private theorem complexDistSq_re_pos_on_rect {N : ℕ} {R : ℝ} {x₀ x₁ : Euc N}
    (hx₀ : ‖x₀‖ < R) (hx₁ : ‖x₁‖ < R) {w : ℂ}
    (hw : w ∈ complexRect (((R - max ‖x₀‖ ‖x₁‖) / 2) / (2 * (‖x₀‖ + ‖x₁‖) + 1))
      (((R - max ‖x₀‖ ‖x₁‖) / 2) / (2 * (‖x₁ - x₀‖ + 1))))
    (y : sphere (0 : Euc N) R) :
    0 < (complexDistSq x₀ x₁ w y).re := by
  set M : ℝ := max ‖x₀‖ ‖x₁‖
  have hM_lt : M < R := max_lt hx₀ hx₁
  set δ : ℝ := (R - M) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set η : ℝ := δ / (2 * (‖x₀‖ + ‖x₁‖) + 1)
  have hη : 0 < η := div_pos hδ (by positivity)
  set r₀ : ℝ := δ / (2 * (‖x₁ - x₀‖ + 1))
  have hr₀ : 0 < r₀ := div_pos hδ (by positivity)
  have hy_norm : ‖(y : Euc N)‖ = R := mem_sphere_zero_iff_norm.mp y.2
  have hM0 : ‖x₀‖ ≤ M := le_max_left _ _
  have hM1 : ‖x₁‖ ≤ M := le_max_right _ _
  have hseg_norm : ‖(1 - w.re) • x₀ + w.re • x₁‖ ≤ M + δ := by
    by_cases hw_unit : 0 ≤ w.re ∧ w.re ≤ 1
    · have h1m : 0 ≤ 1 - w.re := by linarith
      have hm0 : 0 ≤ (1 - w.re) * (M - ‖x₀‖) := mul_nonneg h1m (by linarith)
      have hm1 : 0 ≤ w.re * (M - ‖x₁‖) := mul_nonneg hw_unit.1 (by linarith)
      calc ‖(1 - w.re) • x₀ + w.re • x₁‖
          ≤ ‖(1 - w.re) • x₀‖ + ‖w.re • x₁‖ := norm_add_le _ _
        _ = (1 - w.re) * ‖x₀‖ + w.re * ‖x₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1m, Real.norm_of_nonneg hw_unit.1]
        _ ≤ (1 - w.re) * M + w.re * M := by linarith
        _ = M := by ring
        _ ≤ M + δ := by linarith
    · have hsum_abs : |1 - w.re| + |w.re| ≤ 1 + 2 * η := by
        have := hw.1.1
        have := hw.1.2
        by_cases hw0 : w.re < 0
        · rw [abs_of_pos (by linarith), abs_of_neg hw0]; linarith
        · have hw1 : 1 < w.re := by
            push Not at hw0
            by_contra hle
            exact hw_unit ⟨hw0, by linarith⟩
          rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith
      have hM_nn : 0 ≤ M := le_trans (norm_nonneg x₀) hM0
      have hM_le_sum : M ≤ ‖x₀‖ + ‖x₁‖ := by
        dsimp only [M]
        exact max_le (by linarith [norm_nonneg x₁]) (by linarith [norm_nonneg x₀])
      have hη_mul : 2 * η * M ≤ δ := by
        have hpos : 0 < 2 * (‖x₀‖ + ‖x₁‖) + 1 := by positivity
        calc 2 * η * M
            = η * (2 * M) := by ring
          _ ≤ η * (2 * (‖x₀‖ + ‖x₁‖) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hη.le
          _ = δ := div_mul_cancel₀ δ hpos.ne'
      calc ‖(1 - w.re) • x₀ + w.re • x₁‖
          ≤ ‖(1 - w.re) • x₀‖ + ‖w.re • x₁‖ := norm_add_le _ _
        _ = |1 - w.re| * ‖x₀‖ + |w.re| * ‖x₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |1 - w.re| * M + |w.re| * M :=
            add_le_add (mul_le_mul_of_nonneg_left hM0 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hM1 (abs_nonneg _))
        _ = (|1 - w.re| + |w.re|) * M := by ring
        _ ≤ (1 + 2 * η) * M := mul_le_mul_of_nonneg_right hsum_abs hM_nn
        _ = M + 2 * η * M := by ring
        _ ≤ M + δ := by linarith
  have hdiff_ge : δ ≤ ‖(1 - w.re) • x₀ + w.re • x₁ - (y : Euc N)‖ := by
    have hrev := norm_sub_norm_le (y : Euc N) ((1 - w.re) • x₀ + w.re • x₁)
    rw [norm_sub_rev] at hrev
    dsimp only [δ] at hseg_norm ⊢
    linarith
  have him_sq : w.im ^ 2 * ‖x₁ - x₀‖ ^ 2 ≤ (1 / 4 : ℝ) * δ ^ 2 := by
    have him_abs : |w.im| ≤ r₀ := le_of_lt hw.2
    have hprod : |w.im| * ‖x₁ - x₀‖ ≤ δ / 2 := by
      have hpos : 0 < 2 * (‖x₁ - x₀‖ + 1) := by positivity
      calc |w.im| * ‖x₁ - x₀‖
          ≤ r₀ * (‖x₁ - x₀‖ + 1) := by
            refine mul_le_mul him_abs (by linarith) (norm_nonneg _) hr₀.le
        _ = δ / 2 := by
            dsimp only [r₀]
            field_simp [hpos.ne']
    calc w.im ^ 2 * ‖x₁ - x₀‖ ^ 2
        = (|w.im| * ‖x₁ - x₀‖) ^ 2 := by rw [← sq_abs w.im, ← mul_pow]
      _ ≤ (δ / 2) ^ 2 := by gcongr
      _ = (1 / 4 : ℝ) * δ ^ 2 := by ring
  rw [complexDistSq_re_eq]
  have hsq_ge : δ ^ 2 ≤ ‖(1 - w.re) • x₀ + w.re • x₁ - (y : Euc N)‖ ^ 2 := by gcongr
  have hδ_sq_pos : 0 < (3 / 4 : ℝ) * δ ^ 2 := by positivity
  linarith

private theorem continuousOn_complexConjGreen {N : ℕ} {k R : ℝ} (hk : 0 < k)
    (x₀ x₁ : Euc N) {U : Set ℂ}
    (hγ_re_pos : ∀ w ∈ U, ∀ y : sphere (0 : Euc N) R, 0 < (complexDistSq x₀ x₁ w y).re) :
    ContinuousOn
      (fun p : ℂ × sphere (0 : Euc N) R ↦ complexConjGreen (R := R) k x₀ x₁ p.1 p.2)
      (U ×ˢ Set.univ) := by
  have hγ_cont : Continuous
      (fun p : ℂ × sphere (0 : Euc N) R ↦ complexDistSq x₀ x₁ p.1 p.2) := by
    unfold complexDistSq; fun_prop
  have hγ_slit : ∀ p ∈ U ×ˢ (Set.univ : Set (sphere (0 : Euc N) R)),
      complexDistSq x₀ x₁ p.1 p.2 ∈ Complex.slitPlane := fun p hp ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hγ_re_pos p.1 hp.1 p.2))
  have hs_cont := continuousOn_csqrt.comp hγ_cont.continuousOn hγ_slit
  have hζ_cont : ContinuousOn
      (fun p : ℂ × sphere (0 : Euc N) R ↦ (k : ℂ) * csqrt (complexDistSq x₀ x₁ p.1 p.2))
      (U ×ˢ Set.univ) := continuousOn_const.mul hs_cont
  unfold complexConjGreen
  split_ifs
  · have hζ_slit : ∀ p ∈ U ×ˢ (Set.univ : Set (sphere (0 : Euc N) R)),
        (k : ℂ) * csqrt (complexDistSq x₀ x₁ p.1 p.2) ∈ Complex.slitPlane := by
      intro p hp
      have hs_re := csqrt_re_pos_of_re_pos (hγ_re_pos p.1 hp.1 p.2)
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using mul_pos hk hs_re))
    exact continuousOn_const.mul
      ((Complex.analyticOnNhd_hankelH2 0).continuousOn.comp hζ_cont hζ_slit)
  · have hden_ne : ∀ p ∈ U ×ˢ (Set.univ : Set (sphere (0 : Euc N) R)),
        (4 * Real.pi : ℂ) * csqrt (complexDistSq x₀ x₁ p.1 p.2) ≠ 0 := by
      intro p hp
      have hs_re := csqrt_re_pos_of_re_pos (hγ_re_pos p.1 hp.1 p.2)
      have hs_ne : csqrt (complexDistSq x₀ x₁ p.1 p.2) ≠ 0 := fun h ↦ by simp [h] at hs_re
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hs_ne
    have hIζ_cont : ContinuousOn
        (fun p : ℂ × sphere (0 : Euc N) R ↦
          Complex.I * (k : ℂ) * csqrt (complexDistSq x₀ x₁ p.1 p.2))
        (U ×ˢ Set.univ) := by
      have heq : (fun p : ℂ × sphere (0 : Euc N) R ↦
            Complex.I * (k : ℂ) * csqrt (complexDistSq x₀ x₁ p.1 p.2)) =
          fun p : ℂ × sphere (0 : Euc N) R ↦
            Complex.I * ((k : ℂ) * csqrt (complexDistSq x₀ x₁ p.1 p.2)) := by
        ext p; ring
      rw [heq]
      exact continuousOn_const.mul hζ_cont
    exact (Complex.continuous_exp.comp_continuousOn hIζ_cont).div
      (continuousOn_const.mul hs_cont) hden_ne

private theorem differentiableOn_dsmOperator_complex {N : ℕ} {k R : ℝ}
    (hk : 0 < k) (x₀ x₁ : Euc N)
    {u : sphere (0 : Euc N) R → ℂ} (hu : Integrable u (sphereSurfaceMeasure N R))
    {U : Set ℂ} (hU_open : IsOpen U)
    (hγ_re_pos : ∀ w ∈ U, ∀ y : sphere (0 : Euc N) R, 0 < (complexDistSq x₀ x₁ w y).re) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ ∫ y : sphere (0 : Euc N) R, u y * complexConjGreen (R := R) k x₀ x₁ w y
        ∂sphereSurfaceMeasure N R) U := by
  intro w₀ hw₀
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hw₀)
  have hcomp_set : IsCompact (Metric.closedBall w₀ ρ ×ˢ (Set.univ : Set (sphere (0 : Euc N) R))) :=
    (isCompact_closedBall w₀ ρ).prod isCompact_univ
  have hderiv_cont : ContinuousOn
      (fun p : ℂ × sphere (0 : Euc N) R ↦ ‖complexConjGreenDeriv (R := R) k x₀ x₁ p.1 p.2‖)
      (Metric.closedBall w₀ ρ ×ˢ Set.univ) :=
    continuous_norm.comp_continuousOn
      ((continuousOn_complexConjGreenDeriv hk x₀ x₁ hγ_re_pos).mono
        (Set.prod_mono hρ_sub Subset.rfl))
  obtain ⟨M₀, hM₀⟩ := (hcomp_set.image_of_continuousOn hderiv_cont).bddAbove
  obtain ⟨M_K, hM_K_le⟩ : ∃ M_K : ℝ, ∀ w ∈ Metric.closedBall w₀ ρ, ∀ y : sphere (0 : Euc N) R,
      ‖complexConjGreenDeriv (R := R) k x₀ x₁ w y‖ ≤ M_K :=
    ⟨M₀, fun w hw y ↦ hM₀ ⟨(w, y), ⟨hw, Set.mem_univ y⟩, rfl⟩⟩
  have hderiv_le : ∀ w ∈ Metric.closedBall w₀ ρ, ∀ y : sphere (0 : Euc N) R,
      ‖u y * complexConjGreenDeriv (R := R) k x₀ x₁ w y‖ ≤ ‖u y‖ * M_K := by
    intro w hw y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM_K_le w hw y) (norm_nonneg _)
  have hint_w : ∀ w ∈ Metric.closedBall w₀ ρ,
      Integrable (fun y : sphere (0 : Euc N) R ↦ u y * complexConjGreen (R := R) k x₀ x₁ w y)
        (sphereSurfaceMeasure N R) := by
    intro w hw
    have hcont_y : Continuous (fun y : sphere (0 : Euc N) R ↦
        complexConjGreen (R := R) k x₀ x₁ w y) :=
      (continuousOn_complexConjGreen hk x₀ x₁ hγ_re_pos).comp_continuous
        (f := fun y : sphere (0 : Euc N) R ↦ (w, y))
        (continuous_const.prodMk continuous_id) (fun y ↦ ⟨hρ_sub hw, Set.mem_univ y⟩)
    obtain ⟨C_y, hC_y⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_y.continuousOn
    have heq_mul : (fun y : sphere (0 : Euc N) R ↦
        u y * complexConjGreen (R := R) k x₀ x₁ w y) =
        fun y : sphere (0 : Euc N) R ↦ complexConjGreen (R := R) k x₀ x₁ w y * u y :=
      funext fun y ↦ mul_comm _ _
    rw [heq_mul]
    exact hu.bdd_mul (c := C_y) hcont_y.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ hC_y y (Set.mem_univ y))
  have hcont_deriv0 : Continuous (fun y : sphere (0 : Euc N) R ↦
      complexConjGreenDeriv (R := R) k x₀ x₁ w₀ y) :=
    (continuousOn_complexConjGreenDeriv hk x₀ x₁ hγ_re_pos).comp_continuous
      (f := fun y : sphere (0 : Euc N) R ↦ (w₀, y))
      (continuous_const.prodMk continuous_id) (fun y ↦ ⟨hw₀, Set.mem_univ y⟩)
  let F_int : ℂ → sphere (0 : Euc N) R → ℂ :=
    fun w y ↦ u y * complexConjGreen (R := R) k x₀ x₁ w y
  let F'_int : ℂ → sphere (0 : Euc N) R → ℂ :=
    fun w y ↦ u y * complexConjGreenDeriv (R := R) k x₀ x₁ w y
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F_int) (F' := F'_int) (bound := fun y ↦ ‖u y‖ * M_K)
    (s := Metric.closedBall w₀ ρ)
    (Metric.closedBall_mem_nhds w₀ hρ_pos)
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds w₀ hρ_pos)
      fun w hw ↦ (hint_w w hw).aestronglyMeasurable)
    (hint_w w₀ (Metric.mem_closedBall_self hρ_pos.le))
    (hu.aestronglyMeasurable.mul hcont_deriv0.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y w hw ↦ hderiv_le w hw y)
    (hu.norm.mul_const M_K)
    (Filter.Eventually.of_forall fun y w hw ↦
      (hasDerivAt_complexConjGreen hk x₀ x₁ y (hγ_re_pos w (hρ_sub hw) y)).const_mul (u y))).2
  exact hd.differentiableAt.differentiableWithinAt

/-! ### Real-analytic continuation of `𝒯(u)` from open `Ω ⊆ B(0, R)` to `B(0, R)` -/

/-- **Real-Analytic Continuation of `𝒯(u)` on `B(0, R)`**: if `0 < k`, `Ω ⊆ B(0, R)` is nonempty
and open, `u : ∂B(0, R) → ℂ` is integrable with respect to `sphereSurfaceMeasure N R`, and
`dsmOperator N k R u x = 0` for all `x ∈ Ω`, then `dsmOperator N k R u x = 0` for every
`x ∈ B(0, R)`. -/
theorem dsmOperator_eq_zero_on_ball_of_eq_zero_on_open {N : ℕ} {k R : ℝ}
    (hk : 0 < k)
    {Ω : Set (Euc N)} (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hΩsub : Ω ⊆ Metric.ball (0 : Euc N) R)
    {u : sphere (0 : Euc N) R → ℂ} (hu : Integrable u (sphereSurfaceMeasure N R))
    (hzero : ∀ x ∈ Ω, dsmOperator N k R u x = 0) :
    ∀ x ∈ Metric.ball (0 : Euc N) R, dsmOperator N k R u x = 0 := by
  obtain ⟨x₀, hx₀Ω⟩ := hΩne
  intro x₁ hx₁B
  have hx₀B : x₀ ∈ Metric.ball (0 : Euc N) R := hΩsub hx₀Ω
  have hx₀_norm : ‖x₀‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx₀B
  have hx₁_norm : ‖x₁‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx₁B
  set M : ℝ := max ‖x₀‖ ‖x₁‖
  have hM_lt : M < R := max_lt hx₀_norm hx₁_norm
  set δ : ℝ := (R - M) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set η : ℝ := δ / (2 * (‖x₀‖ + ‖x₁‖) + 1)
  have hη : 0 < η := div_pos hδ (by positivity)
  set r₀ : ℝ := δ / (2 * (‖x₁ - x₀‖ + 1))
  have hr₀ : 0 < r₀ := div_pos hδ (by positivity)
  let U_C : Set ℂ := complexRect η r₀
  have h0_mem : (0 : ℂ) ∈ U_C := ⟨⟨by simp [hη], by simp; linarith⟩, by simp [hr₀]⟩
  have h1_mem : (1 : ℂ) ∈ U_C := ⟨⟨by simp; linarith, by simp [hη]⟩, by simp [hr₀]⟩
  have hγ_re_pos : ∀ w ∈ U_C, ∀ y : sphere (0 : Euc N) R,
      0 < (complexDistSq x₀ x₁ w y).re :=
    fun _ hw y ↦ complexDistSq_re_pos_on_rect hx₀_norm hx₁_norm hw y
  let F : ℂ → ℂ := fun w ↦
    ∫ y : sphere (0 : Euc N) R, u y * complexConjGreen (R := R) k x₀ x₁ w y
      ∂sphereSurfaceMeasure N R
  have hF_analytic : AnalyticOnNhd ℂ F U_C :=
    (differentiableOn_dsmOperator_complex hk x₀ x₁ hu
      (isOpen_complexRect η r₀) hγ_re_pos).analyticOnNhd (isOpen_complexRect η r₀)
  have hzero_analytic : AnalyticOnNhd ℂ (fun _ : ℂ ↦ (0 : ℂ)) U_C :=
    analyticOnNhd_const
  have hseg_cont : Continuous (fun t : ℝ ↦ (1 - t) • x₀ + t • x₁) := by fun_prop
  have hseg0 : (1 - (0 : ℝ)) • x₀ + (0 : ℝ) • x₁ = x₀ := by simp
  have hseg_pre : (fun t : ℝ ↦ (1 - t) • x₀ + t • x₁) ⁻¹' Ω ∈ 𝓝 (0 : ℝ) :=
    (hseg_cont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
      (by simpa [hseg0] using hΩopen.mem_nhds hx₀Ω)
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hseg_pre
  set ε₀ : ℝ := min ε η
  have hε₀_pos : 0 < ε₀ := lt_min hε_pos hη
  let wSeq : ℕ → ℂ := fun n ↦ ((ε₀ / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hwSeq_tendsto : Filter.Tendsto wSeq Filter.atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
    · have hreal : Filter.Tendsto (fun n : ℕ ↦ ε₀ / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    · have hpos : 0 < ε₀ / ((n : ℝ) + 2) := div_pos hε₀_pos (by positivity)
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), F w = (0 : ℂ) := by
    refine hwSeq_tendsto.frequently (Filter.Eventually.of_forall fun n ↦ ?_).frequently
    set t : ℝ := ε₀ / ((n : ℝ) + 2)
    have ht_pos : 0 < t := div_pos hε₀_pos (by positivity)
    have ht_lt_ε₀ : t < ε₀ := div_lt_self hε₀_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have ht_mem_ball : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_lt_of_le ht_lt_ε₀ (min_le_left _ _)
    have hx_mem_Ω : (1 - t) • x₀ + t • x₁ ∈ Ω := hε_sub ht_mem_ball
    have ht_lt_η : t < η := lt_of_lt_of_le ht_lt_ε₀ (min_le_right _ _)
    have hw_mem_UC : (t : ℂ) ∈ U_C :=
      ⟨⟨by simp; linarith, by simp; linarith⟩, by simp [hr₀]⟩
    have hne_all : ∀ y : sphere (0 : Euc N) R, (1 - t) • x₀ + t • x₁ ≠ (y : Euc N) := by
      intro y heq
      have hre := hγ_re_pos (t : ℂ) hw_mem_UC y
      rw [complexDistSq_ofReal, heq, sub_self, norm_zero] at hre
      simp at hre
    have hF_eq_dsm : F (t : ℂ) = dsmOperator N k R u ((1 - t) • x₀ + t • x₁) := by
      dsimp only [F, wSeq]
      rw [dsmOperator_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [complexConjGreen_ofReal_eq_star_freeSpaceGreen hk x₀ x₁ y (hne_all y)]
    rw [hF_eq_dsm, hzero _ hx_mem_Ω]
  have hF1 : F 1 = 0 :=
    hF_analytic.eqOn_of_preconnected_of_frequently_eq hzero_analytic
      (convex_complexRect η r₀).isPreconnected h0_mem hfreq h1_mem
  have h1_coe : ((1 : ℝ) : ℂ) = (1 : ℂ) := by simp
  have hseg1 : (1 - (1 : ℝ)) • x₀ + (1 : ℝ) • x₁ = x₁ := by simp
  have hne1 : ∀ y : sphere (0 : Euc N) R, (1 - (1 : ℝ)) • x₀ + (1 : ℝ) • x₁ ≠ (y : Euc N) := by
    intro y heq
    rw [hseg1] at heq
    have hy_norm : ‖(y : Euc N)‖ = R := mem_sphere_zero_iff_norm.mp y.2
    linarith [heq ▸ hy_norm]
  have hF1_eq : F 1 = dsmOperator N k R u x₁ := by
    rw [← h1_coe]
    dsimp only [F]
    rw [dsmOperator_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [complexConjGreen_ofReal_eq_star_freeSpaceGreen hk x₀ x₁ y (hne1 y), hseg1]
  rw [← hF1_eq, hF1]

end Papers.arxiv_2305_00250
