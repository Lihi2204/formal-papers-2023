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

public import PaperLib.Analysis.CylinderFunction.Hankel
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Radial Hankel Derivatives and Polynomial Chain-Rule Expansion

Auxiliary radial calculus lemmas used to prove injectivity of the direct sampling operator
`𝒯 : L²(S) → C^∞(Ω)` (Theorem 1):

* Non-vanishing of `H_μ^{(1)}(x)` and `H_μ^{(2)}(x)` for real order `μ` and positive real `x` via
  reality of `J_μ(x)`, `Y_μ(x)` and the Bessel–Neumann Wronskian.
* Closed-form `m`-th `s`-derivatives of `s ↦ s^{-ν/2} H_ν^{(j)}(k √s)` (`j = 1, 2`) on `(0, ∞)`
  and their non-vanishing at `s = R²`.
* Connection to the radial Green's function kernels in `ℝ²` (`ν = 0`, `j = 1`) and `ℝ³`
  (`ν = 1/2`, `j = 2`).
* Polynomial-degree structure of `iteratedDeriv m (fun t ↦ f (t² - 2 a t + R²)) 0` in the inner
  product parameter `a = ⟨v, y⟩`.

## Source correspondence

* `dl_dsm27april23.tex` (`arXiv:2305.00250`):
  * Theorem 1: radial multipole/moment extraction on `B(0, R)` in `ℝ²` and `ℝ³`.
-/

public section

noncomputable section

open Complex Real Set

namespace Papers.arxiv_2305_00250

/-! ### Reality of Bessel functions and non-vanishing of Hankel functions on `(0, ∞)` -/

/-- For real order `μ` and `x > 0`, `Complex.besselY μ x` is the coercion of a real number. -/
theorem exists_ofReal_besselY (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, Complex.besselY (μ : ℂ) (x : ℂ) = (r : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  by_cases hsin : Complex.sin ((Real.pi : ℂ) * (μ : ℂ)) = 0
  · refine ⟨(1 / Real.pi) *
        (deriv (fun t : ℝ ↦ Real.besselJ t x) μ +
          Real.cos (Real.pi * μ) * deriv (fun t : ℝ ↦ Real.besselJ t x) (-μ)), ?_⟩
    rw [Complex.besselY_def]
    simp only [hx0, hsin, ↓reduceIte]
    have hd1 : ((deriv (fun t : ℝ ↦ Real.besselJ t x) μ : ℝ) : ℂ) =
        deriv (fun κ : ℂ ↦ Complex.besselJ κ (x : ℂ)) (μ : ℂ) :=
      Real.deriv_besselJ_order_ofReal hx μ
    have hd2 : ((deriv (fun t : ℝ ↦ Real.besselJ t x) (-μ) : ℝ) : ℂ) =
        deriv (fun κ : ℂ ↦ Complex.besselJ κ (x : ℂ)) (-(μ : ℂ)) := by
      simpa using Real.deriv_besselJ_order_ofReal hx (-μ)
    push_cast
    rw [hd1, hd2]
  · refine ⟨(Real.cos (Real.pi * μ) * Real.besselJ μ x - Real.besselJ (-μ) x) /
        Real.sin (Real.pi * μ), ?_⟩
    rw [Complex.besselY_eq_of_sin_ne_zero hx0 hsin]
    have hj1 : ((Real.besselJ μ x : ℝ) : ℂ) = Complex.besselJ (μ : ℂ) (x : ℂ) :=
      Real.ofReal_besselJ_of_pos μ hx
    have hj2 : ((Real.besselJ (-μ) x : ℝ) : ℂ) = Complex.besselJ (-(μ : ℂ)) (x : ℂ) := by
      simpa using Real.ofReal_besselJ_of_pos (-μ) hx
    push_cast
    rw [hj1, hj2]

/-- `H_μ^{(1)}(x) ≠ 0` for every real order `μ` and positive real argument `x > 0`. -/
theorem hankelH1_ne_zero_of_pos (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    Complex.hankelH1 (μ : ℂ) (x : ℂ) ≠ 0 := by
  intro h0
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.hankelH1_eq (μ : ℂ) hx0] at h0
  obtain ⟨rY, hrY⟩ := exists_ofReal_besselY μ hx
  rw [← Real.ofReal_besselJ_of_pos μ hx, hrY] at h0
  have hre : Real.besselJ μ x = 0 := by
    have := congrArg Complex.re h0
    simpa using this
  have him : rY = 0 := by
    have := congrArg Complex.im h0
    simpa using this
  have hJ0 : Complex.besselJ (μ : ℂ) (x : ℂ) = 0 := by
    rw [← Real.ofReal_besselJ_of_pos μ hx, hre, Complex.ofReal_zero]
  have hY0 : Complex.besselY (μ : ℂ) (x : ℂ) = 0 := by
    rw [hrY, him, Complex.ofReal_zero]
  have hslit : (x : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl hx
  have hw := Complex.besselJ_mul_besselY_sub (μ : ℂ) hslit
  rw [hJ0, hY0, zero_mul, mul_zero, sub_self] at hw
  have hrhs : (-2 : ℂ) / ((Real.pi : ℂ) * (x : ℂ)) ≠ 0 := by
    refine div_ne_zero (by norm_num) (mul_ne_zero ?_ hx0)
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact hrhs hw.symm

/-- `H_μ^{(2)}(x) ≠ 0` for every real order `μ` and positive real argument `x > 0`. -/
theorem hankelH2_ne_zero_of_pos (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    Complex.hankelH2 (μ : ℂ) (x : ℂ) ≠ 0 := by
  intro h0
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.hankelH2_eq (μ : ℂ) hx0] at h0
  obtain ⟨rY, hrY⟩ := exists_ofReal_besselY μ hx
  rw [← Real.ofReal_besselJ_of_pos μ hx, hrY] at h0
  have hre : Real.besselJ μ x = 0 := by
    have := congrArg Complex.re h0
    simpa using this
  have him : rY = 0 := by
    have := congrArg Complex.im h0
    simpa using this
  have hJ0 : Complex.besselJ (μ : ℂ) (x : ℂ) = 0 := by
    rw [← Real.ofReal_besselJ_of_pos μ hx, hre, Complex.ofReal_zero]
  have hY0 : Complex.besselY (μ : ℂ) (x : ℂ) = 0 := by
    rw [hrY, him, Complex.ofReal_zero]
  have hslit : (x : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl hx
  have hw := Complex.besselJ_mul_besselY_sub (μ : ℂ) hslit
  rw [hJ0, hY0, zero_mul, mul_zero, sub_self] at hw
  have hrhs : (-2 : ℂ) / ((Real.pi : ℂ) * (x : ℂ)) ≠ 0 := by
    refine div_ne_zero (by norm_num) (mul_ne_zero ?_ hx0)
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact hrhs hw.symm

/-! ### `s`-derivatives of `s^{-ν/2} H_ν^{(j)}(k √s)` on `(0, ∞)` -/

/-- Radial Hankel kernel `s ↦ (s ^ (-ν / 2) : ℝ) * H_ν^{(1)}(k √s)` for `s > 0`. -/
def radialHankel1 (ν k s : ℝ) : ℂ :=
  ((s ^ (-ν / 2) : ℝ) : ℂ) * Complex.hankelH1 (ν : ℂ) ((k * Real.sqrt s : ℝ) : ℂ)

/-- Radial Hankel kernel `s ↦ (s ^ (-ν / 2) : ℝ) * H_ν^{(2)}(k √s)` for `s > 0`. -/
def radialHankel2 (ν k s : ℝ) : ℂ :=
  ((s ^ (-ν / 2) : ℝ) : ℂ) * Complex.hankelH2 (ν : ℂ) ((k * Real.sqrt s : ℝ) : ℂ)

private theorem hasDerivAt_real_sqrt {s : ℝ} (hs : 0 < s) :
    HasDerivAt Real.sqrt ((2 * Real.sqrt s)⁻¹) s := by
  have h := Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := (1 / 2 : ℝ))
  have heq : (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) = Real.sqrt := by
    ext t
    exact (Real.sqrt_eq_rpow t).symm
  rw [heq] at h
  convert h using 1
  rw [Real.sqrt_eq_rpow, mul_inv, ← Real.rpow_neg hs.le]
  have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp]
  ring

/-- First `s`-derivative identity `(d/ds)(s^{-ν/2} H_ν^{(1)}(k √s)) =
(-k/2) s^{-(ν+1)/2} H_{ν+1}^{(1)}(k √s)` for `k > 0`, `s > 0`. -/
theorem hasDerivAt_radialHankel1 (ν : ℝ) {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    HasDerivAt (radialHankel1 ν k) (((-k / 2 : ℝ) : ℂ) * radialHankel1 (ν + 1) k s) s := by
  have hpow : HasDerivAt (fun t : ℝ ↦ ((t ^ (-ν / 2) : ℝ) : ℂ))
      (((-ν / 2) * s ^ (-ν / 2 - 1) : ℝ) : ℂ) s := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := -ν / 2)).ofReal_comp
  have hsqrt : HasDerivAt (fun t : ℝ ↦ ((k * Real.sqrt t : ℝ) : ℂ))
      (((k * (2 * Real.sqrt s)⁻¹ : ℝ) : ℂ)) s := by
    simpa using ((hasDerivAt_real_sqrt hs).const_mul k).ofReal_comp
  have hslit : ((k * Real.sqrt s : ℝ) : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl (mul_pos hk (Real.sqrt_pos.mpr hs))
  have hh1 : HasDerivAt (fun t : ℝ ↦ Complex.hankelH1 (ν : ℂ) ((k * Real.sqrt t : ℝ) : ℂ))
      (((ν : ℂ) / ((k * Real.sqrt s : ℝ) : ℂ) *
          Complex.hankelH1 (ν : ℂ) ((k * Real.sqrt s : ℝ) : ℂ) -
        Complex.hankelH1 ((ν : ℂ) + 1) ((k * Real.sqrt s : ℝ) : ℂ)) *
        ((k * (2 * Real.sqrt s)⁻¹ : ℝ) : ℂ)) s :=
    HasDerivAt.comp s (Complex.hasDerivAt_hankelH1 (ν : ℂ) hslit) hsqrt
  have hprod := hpow.mul hh1
  have hfun : (fun t : ℝ ↦ ((t ^ (-ν / 2) : ℝ) : ℂ)) *
      (fun t : ℝ ↦ Complex.hankelH1 (ν : ℂ) ((k * Real.sqrt t : ℝ) : ℂ)) =
      radialHankel1 ν k := rfl
  rw [hfun] at hprod
  convert hprod using 1
  unfold radialHankel1
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hsq_ne : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hs)
  have hpow_rel : s ^ (-(ν + 1) / 2) = s ^ (-ν / 2) * (Real.sqrt s)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
    congr 1
    ring
  have hpow_rel2 : s ^ (-ν / 2 - 1) = s ^ (-ν / 2) * ((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) := by
    have hsq : s⁻¹ = (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ := by
      conv_lhs => rw [← Real.mul_self_sqrt hs.le]
      rw [mul_inv]
    rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_neg_one, hsq]
  push_cast
  rw [hpow_rel, hpow_rel2]
  push_cast
  field_simp [hk_ne, hsq_ne]
  ring

/-- First `s`-derivative identity `(d/ds)(s^{-ν/2} H_ν^{(2)}(k √s)) =
(-k/2) s^{-(ν+1)/2} H_{ν+1}^{(2)}(k √s)` for `k > 0`, `s > 0`. -/
theorem hasDerivAt_radialHankel2 (ν : ℝ) {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    HasDerivAt (radialHankel2 ν k) (((-k / 2 : ℝ) : ℂ) * radialHankel2 (ν + 1) k s) s := by
  have hpow : HasDerivAt (fun t : ℝ ↦ ((t ^ (-ν / 2) : ℝ) : ℂ))
      (((-ν / 2) * s ^ (-ν / 2 - 1) : ℝ) : ℂ) s := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := -ν / 2)).ofReal_comp
  have hsqrt : HasDerivAt (fun t : ℝ ↦ ((k * Real.sqrt t : ℝ) : ℂ))
      (((k * (2 * Real.sqrt s)⁻¹ : ℝ) : ℂ)) s := by
    simpa using ((hasDerivAt_real_sqrt hs).const_mul k).ofReal_comp
  have hslit : ((k * Real.sqrt s : ℝ) : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl (mul_pos hk (Real.sqrt_pos.mpr hs))
  have hh2 : HasDerivAt (fun t : ℝ ↦ Complex.hankelH2 (ν : ℂ) ((k * Real.sqrt t : ℝ) : ℂ))
      (((ν : ℂ) / ((k * Real.sqrt s : ℝ) : ℂ) *
          Complex.hankelH2 (ν : ℂ) ((k * Real.sqrt s : ℝ) : ℂ) -
        Complex.hankelH2 ((ν : ℂ) + 1) ((k * Real.sqrt s : ℝ) : ℂ)) *
        ((k * (2 * Real.sqrt s)⁻¹ : ℝ) : ℂ)) s :=
    HasDerivAt.comp s (Complex.hasDerivAt_hankelH2 (ν : ℂ) hslit) hsqrt
  have hprod := hpow.mul hh2
  have hfun : (fun t : ℝ ↦ ((t ^ (-ν / 2) : ℝ) : ℂ)) *
      (fun t : ℝ ↦ Complex.hankelH2 (ν : ℂ) ((k * Real.sqrt t : ℝ) : ℂ)) =
      radialHankel2 ν k := rfl
  rw [hfun] at hprod
  convert hprod using 1
  unfold radialHankel2
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hsq_ne : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hs)
  have hpow_rel : s ^ (-(ν + 1) / 2) = s ^ (-ν / 2) * (Real.sqrt s)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
    congr 1
    ring
  have hpow_rel2 : s ^ (-ν / 2 - 1) = s ^ (-ν / 2) * ((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) := by
    have hsq : s⁻¹ = (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ := by
      conv_lhs => rw [← Real.mul_self_sqrt hs.le]
      rw [mul_inv]
    rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_neg_one, hsq]
  push_cast
  rw [hpow_rel, hpow_rel2]
  push_cast
  field_simp [hk_ne, hsq_ne]
  ring

/-- `m`-th `s`-derivative of `radialHankel1 ν k` on `(0, ∞)`. -/
theorem iteratedDeriv_radialHankel1 (m : ℕ) (ν : ℝ) {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    iteratedDeriv m (radialHankel1 ν k) s =
      (((-k / 2) ^ m : ℝ) : ℂ) * radialHankel1 (ν + m) k s := by
  induction m generalizing ν s with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have heq : EqOn (iteratedDeriv m (radialHankel1 ν k))
        (fun t ↦ (((-k / 2) ^ m : ℝ) : ℂ) * radialHankel1 (ν + m) k t) (Ioi 0) :=
      fun t ht ↦ ih ν ht
    rw [heq.deriv isOpen_Ioi hs]
    have hd := (hasDerivAt_radialHankel1 (ν + m) hk hs).const_mul (((-k / 2) ^ m : ℝ) : ℂ)
    rw [hd.deriv]
    have hord : (ν + (m : ℝ)) + 1 = ν + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hord, pow_succ]
    push_cast
    ring

/-- `m`-th `s`-derivative of `radialHankel2 ν k` on `(0, ∞)`. -/
theorem iteratedDeriv_radialHankel2 (m : ℕ) (ν : ℝ) {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    iteratedDeriv m (radialHankel2 ν k) s =
      (((-k / 2) ^ m : ℝ) : ℂ) * radialHankel2 (ν + m) k s := by
  induction m generalizing ν s with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have heq : EqOn (iteratedDeriv m (radialHankel2 ν k))
        (fun t ↦ (((-k / 2) ^ m : ℝ) : ℂ) * radialHankel2 (ν + m) k t) (Ioi 0) :=
      fun t ht ↦ ih ν ht
    rw [heq.deriv isOpen_Ioi hs]
    have hd := (hasDerivAt_radialHankel2 (ν + m) hk hs).const_mul (((-k / 2) ^ m : ℝ) : ℂ)
    rw [hd.deriv]
    have hord : (ν + (m : ℝ)) + 1 = ν + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hord, pow_succ]
    push_cast
    ring

/-- Non-vanishing of `iteratedDeriv m (radialHankel1 ν k) s` for `k > 0`, `s > 0`. -/
theorem iteratedDeriv_radialHankel1_ne_zero (m : ℕ) (ν : ℝ) {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    iteratedDeriv m (radialHankel1 ν k) s ≠ 0 := by
  rw [iteratedDeriv_radialHankel1 m ν hk hs]
  unfold radialHankel1
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (by linarith))) ?_
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs _).ne') ?_
  exact hankelH1_ne_zero_of_pos (ν + m) (mul_pos hk (Real.sqrt_pos.mpr hs))

/-- Non-vanishing of `iteratedDeriv m (radialHankel2 ν k) s` for `k > 0`, `s > 0`. -/
theorem iteratedDeriv_radialHankel2_ne_zero (m : ℕ) (ν : ℝ) {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    iteratedDeriv m (radialHankel2 ν k) s ≠ 0 := by
  rw [iteratedDeriv_radialHankel2 m ν hk hs]
  unfold radialHankel2
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (by linarith))) ?_
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs _).ne') ?_
  exact hankelH2_ne_zero_of_pos (ν + m) (mul_pos hk (Real.sqrt_pos.mpr hs))

/-- `m`-th `s`-derivative of `radialHankel1 ν k` satisfies `HasDerivAt` for `k > 0`, `s > 0`. -/
theorem hasDerivAt_iteratedDeriv_radialHankel1 (r : ℕ) (ν : ℝ) {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    HasDerivAt (iteratedDeriv r (radialHankel1 ν k))
      (iteratedDeriv (r + 1) (radialHankel1 ν k) s) s := by
  have heq : EqOn (iteratedDeriv r (radialHankel1 ν k))
      (fun t ↦ (((-k / 2) ^ r : ℝ) : ℂ) * radialHankel1 (ν + r) k t) (Ioi 0) :=
    fun t ht ↦ iteratedDeriv_radialHankel1 r ν hk ht
  have hd := (hasDerivAt_radialHankel1 (ν + r) hk hs).const_mul (((-k / 2) ^ r : ℝ) : ℂ)
  rw [iteratedDeriv_radialHankel1 (r + 1) ν hk hs]
  refine (hd.congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs))).congr_deriv ?_
  have hord : (ν + (r : ℝ)) + 1 = ν + ((r + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hord, pow_succ]
  push_cast
  ring

/-- `m`-th `s`-derivative of `radialHankel2 ν k` satisfies `HasDerivAt` for `k > 0`, `s > 0`. -/
theorem hasDerivAt_iteratedDeriv_radialHankel2 (r : ℕ) (ν : ℝ) {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    HasDerivAt (iteratedDeriv r (radialHankel2 ν k))
      (iteratedDeriv (r + 1) (radialHankel2 ν k) s) s := by
  have heq : EqOn (iteratedDeriv r (radialHankel2 ν k))
      (fun t ↦ (((-k / 2) ^ r : ℝ) : ℂ) * radialHankel2 (ν + r) k t) (Ioi 0) :=
    fun t ht ↦ iteratedDeriv_radialHankel2 r ν hk ht
  have hd := (hasDerivAt_radialHankel2 (ν + r) hk hs).const_mul (((-k / 2) ^ r : ℝ) : ℂ)
  rw [iteratedDeriv_radialHankel2 (r + 1) ν hk hs]
  refine (hd.congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs))).congr_deriv ?_
  have hord : (ν + (r : ℝ)) + 1 = ν + ((r + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hord, pow_succ]
  push_cast
  ring

/-- Connection between the 2D radial Green's kernel `(i/4) H_0^{(1)}(k √s)` and
`radialHankel1 0 k s`. -/
theorem radialGreen2_eq_radialHankel1 (k s : ℝ) :
    (Complex.I / 4) * Complex.hankelH1 0 ((k * Real.sqrt s : ℝ) : ℂ) =
      (Complex.I / 4) * radialHankel1 0 k s := by
  unfold radialHankel1
  simp

/-- Connection between the 3D radial Green's kernel `exp(-i k √s) / (4π √s)` and
`radialHankel2 (1 / 2) k s` for `k > 0` and `s > 0`. -/
theorem radialGreen3_eq_radialHankel2 {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    Complex.exp (-Complex.I * ((k * Real.sqrt s : ℝ) : ℂ)) /
        ((4 * Real.pi * Real.sqrt s : ℝ) : ℂ) =
      (-Complex.I / 4 * ((Real.sqrt (k / (2 * Real.pi)) : ℝ) : ℂ)) *
        radialHankel2 (1 / 2) k s := by
  have hx : 0 < k * Real.sqrt s := mul_pos hk (Real.sqrt_pos.mpr hs)
  unfold radialHankel2
  have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [h12, Complex.hankelH2_one_half hx]
  have hexp : (((Real.sin (k * Real.sqrt s) : ℝ) : ℂ) +
      Complex.I * ((Real.cos (k * Real.sqrt s) : ℝ) : ℂ)) =
      Complex.I * Complex.exp (-Complex.I * ((k * Real.sqrt s : ℝ) : ℂ)) := by
    have he := Complex.exp_mul_I (-((k * Real.sqrt s : ℝ) : ℂ))
    rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at he
    have h1 : -((k * Real.sqrt s : ℝ) : ℂ) * Complex.I =
        -Complex.I * ((k * Real.sqrt s : ℝ) : ℂ) := by ring
    rw [h1] at he
    calc ((Real.sin (k * Real.sqrt s) : ℝ) : ℂ) +
          Complex.I * ((Real.cos (k * Real.sqrt s) : ℝ) : ℂ)
        = Complex.I * (((Real.cos (k * Real.sqrt s) : ℝ) : ℂ) +
            -((Real.sin (k * Real.sqrt s) : ℝ) : ℂ) * Complex.I) := by
          calc ((Real.sin (k * Real.sqrt s) : ℝ) : ℂ) +
                Complex.I * ((Real.cos (k * Real.sqrt s) : ℝ) : ℂ)
              = Complex.I * ((Real.cos (k * Real.sqrt s) : ℝ) : ℂ) -
                  (Complex.I * Complex.I) * ((Real.sin (k * Real.sqrt s) : ℝ) : ℂ) := by
                rw [Complex.I_mul_I]; ring
            _ = Complex.I * (((Real.cos (k * Real.sqrt s) : ℝ) : ℂ) +
                  -((Real.sin (k * Real.sqrt s) : ℝ) : ℂ) * Complex.I) := by ring
      _ = Complex.I * Complex.exp (-Complex.I * ((k * Real.sqrt s : ℝ) : ℂ)) := by
          rw [← he]
  rw [hexp]
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq_ne : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hprod_sqrt : Real.sqrt (k / (2 * Real.pi)) * s ^ (-(1 / 2 : ℝ) / 2) *
      Real.sqrt (2 / (Real.pi * (k * Real.sqrt s))) = (Real.pi * Real.sqrt s)⁻¹ := by
    have hpow : s ^ (-(1 / 2 : ℝ) / 2) = (Real.sqrt (Real.sqrt s))⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le, ← Real.rpow_neg hs.le]
      congr 1
      ring
    rw [hpow, Real.sqrt_div (by positivity), Real.sqrt_div zero_le_two,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hssq : 0 < Real.sqrt (Real.sqrt s) := Real.sqrt_pos.mpr hsq_pos
    field_simp [hsk.ne', hspi.ne', hssq.ne']
    rw [Real.sqrt_mul hk.le, Real.sq_sqrt Real.pi_pos.le]
    have hsq2 : Real.sqrt (Real.sqrt s) * Real.sqrt (Real.sqrt s) = Real.sqrt s :=
      Real.mul_self_sqrt hsq_pos.le
    linear_combination Real.pi * Real.sqrt k * hsq2.symm
  calc Complex.exp (-Complex.I * ((k * Real.sqrt s : ℝ) : ℂ)) /
          ((4 * Real.pi * Real.sqrt s : ℝ) : ℂ)
      = ((-Complex.I / 4) * Complex.I) *
          (((Real.pi * Real.sqrt s)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((k * Real.sqrt s : ℝ) : ℂ)) := by
        push_cast
        have : (-Complex.I / 4) * Complex.I = (1 / 4 : ℂ) := by
          calc (-Complex.I / 4) * Complex.I = -(Complex.I * Complex.I) / 4 := by ring
            _ = -(-1) / 4 := by rw [Complex.I_mul_I]
            _ = 1 / 4 := by ring
        rw [this]
        field_simp [hpi_ne, hsq_ne]
    _ = (-Complex.I / 4 * ((Real.sqrt (k / (2 * Real.pi)) : ℝ) : ℂ)) *
          (((s ^ (-(1 / 2 : ℝ) / 2) : ℝ) : ℂ) *
            (((Real.sqrt (2 / (Real.pi * (k * Real.sqrt s))) : ℝ) : ℂ) *
              (Complex.I * Complex.exp (-Complex.I * ((k * Real.sqrt s : ℝ) : ℂ))))) := by
        rw [← hprod_sqrt]
        push_cast
        ring

/-! ### Polynomial expansion of `iteratedDeriv m (fun t ↦ f (t² - 2 a t + R²)) 0` -/

/-- Explicit polynomial coefficients `polyT m r j : Polynomial ℝ` (in `t`) multiplying
`a ^ j * iteratedDeriv r f (t ^ 2 - 2 * a * t + R ^ 2)` in `(d/dt)^m (f(t^2 - 2 a t + R^2))`. -/
def polyT : ℕ → ℕ → ℕ → Polynomial ℝ
  | 0, _, _ => 0
  | m + 1, r, j =>
    (if r = m ∧ j ≤ m - 1 then
      Polynomial.C (2 * (m : ℝ) * (Nat.choose (m - 1) j : ℝ) *
        (2 : ℝ) ^ (m - 1 - j) * (-2 : ℝ) ^ j) * Polynomial.X ^ (m - 1 - j)
    else 0) +
    (polyT m r j).derivative +
    (if 1 ≤ r then
      2 * Polynomial.X * polyT m (r - 1) j -
        (if 1 ≤ j then 2 * polyT m (r - 1) (j - 1) else 0)
    else 0)

theorem polyT_eq_zero_of_lt {m r j : ℕ} (hrj : r < j) : polyT m r j = 0 := by
  induction m generalizing r j with
  | zero => simp [polyT]
  | succ m ih =>
    simp only [polyT]
    have h1 : ¬ (r = m ∧ j ≤ m - 1) := by omega
    simp only [h1, ↓reduceIte, ih hrj, Polynomial.derivative_zero]
    split_ifs with hr1 hj1
    · rw [ih (by omega), ih (by omega)]
      simp
    · rw [ih (by omega)]
      simp
    · simp

theorem polyT_eq_zero_of_le {m r j : ℕ} (hmr : m ≤ r) : polyT m r j = 0 := by
  induction m generalizing r j with
  | zero => simp [polyT]
  | succ m ih =>
    simp only [polyT]
    have h1 : ¬ (r = m ∧ j ≤ m - 1) := by omega
    simp only [h1, ↓reduceIte]
    rw [ih (by omega), Polynomial.derivative_zero]
    split_ifs with hr1 hj1
    · rw [ih (by omega), ih (by omega)]
      simp
    · rw [ih (by omega)]
      simp
    · simp

private theorem linear_pow_eq_sum (n : ℕ) (t a : ℝ) :
    (2 * t - 2 * a) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        ((Nat.choose n j : ℝ) * (2 : ℝ) ^ (n - j) * (-2 : ℝ) ^ j * t ^ (n - j)) * a ^ j := by
  have h : 2 * t - 2 * a = (-2 * a) + (2 * t) := by ring
  rw [h, add_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_pow, mul_pow]
  ring

private theorem hasDerivAt_quad_term (m : ℕ) (a _R t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (2 * τ - 2 * a) ^ m)
      (2 * (m : ℝ) * (2 * t - 2 * a) ^ (m - 1)) t := by
  cases m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul]
    exact hasDerivAt_const t (1 : ℝ)
  | succ m =>
    have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * τ - 2 * a) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (2 * a)
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      HasDerivAt.comp t (hasDerivAt_pow (m + 1) (2 * t - 2 * a)) hlin

/-- Inductive derivative expansion of `t ↦ f (t ^ 2 - 2 * a * t + R ^ 2)` on an open interval `U`
where `t ^ 2 - 2 * a * t + R ^ 2 > 0` and `iteratedDeriv r f` is differentiable on `(0, ∞)`. -/
theorem iteratedDeriv_comp_quad (m : ℕ) {f : ℝ → ℂ}
    (hf_deriv : ∀ r : ℕ, ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f s) s)
    {U : Set ℝ} (hU : IsOpen U) (a R : ℝ)
    (hpos : ∀ t ∈ U, 0 < t ^ 2 - 2 * a * t + R ^ 2) :
    ∀ t ∈ U,
      iteratedDeriv m (fun τ ↦ f (τ ^ 2 - 2 * a * τ + R ^ 2)) t =
        (((2 * t - 2 * a) ^ m : ℝ) : ℂ) * iteratedDeriv m f (t ^ 2 - 2 * a * t + R ^ 2) +
          ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
            ((((polyT m r j).eval t * a ^ j) : ℝ) : ℂ) *
              iteratedDeriv r f (t ^ 2 - 2 * a * t + R ^ 2) := by
  induction m with
  | zero =>
    intro t _
    simp
  | succ m ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have heq : EqOn (iteratedDeriv m (fun τ ↦ f (τ ^ 2 - 2 * a * τ + R ^ 2)))
        (fun τ ↦ (((2 * τ - 2 * a) ^ m : ℝ) : ℂ) * iteratedDeriv m f (τ ^ 2 - 2 * a * τ + R ^ 2) +
          ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
            ((((polyT m r j).eval τ * a ^ j) : ℝ) : ℂ) *
              iteratedDeriv r f (τ ^ 2 - 2 * a * τ + R ^ 2)) U := ih
    rw [heq.deriv hU ht]
    have hq : ∀ τ : ℝ, HasDerivAt (fun s ↦ s ^ 2 - 2 * a * s + R ^ 2) (2 * τ - 2 * a) τ := by
      intro τ
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ := by simpa using hasDerivAt_pow 2 τ
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * a * s) (2 * a) τ := by
        simpa using (hasDerivAt_id τ).const_mul (2 * a)
      simpa [sub_eq_add_neg] using (h1.sub h2).add_const (R ^ 2)
    have hd_main : HasDerivAt
        (fun τ ↦ (((2 * τ - 2 * a) ^ m : ℝ) : ℂ) * iteratedDeriv m f (τ ^ 2 - 2 * a * τ + R ^ 2))
        ((((2 * (m : ℝ) * (2 * t - 2 * a) ^ (m - 1)) : ℝ) : ℂ) *
            iteratedDeriv m f (t ^ 2 - 2 * a * t + R ^ 2) +
          (((2 * t - 2 * a) ^ m : ℝ) : ℂ) *
            (((2 * t - 2 * a) : ℝ) • iteratedDeriv (m + 1) f (t ^ 2 - 2 * a * t + R ^ 2))) t := by
      have hcomp : HasDerivAt (fun τ ↦ iteratedDeriv m f (τ ^ 2 - 2 * a * τ + R ^ 2))
          (((2 * t - 2 * a) : ℝ) • iteratedDeriv (m + 1) f (t ^ 2 - 2 * a * t + R ^ 2)) t :=
        HasDerivAt.scomp t (hf_deriv m _ (hpos t ht)) (hq t)
      exact (hasDerivAt_quad_term m a R t).ofReal_comp.mul hcomp
    have hd_sum : HasDerivAt
        (fun τ ↦ ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
          ((((polyT m r j).eval τ * a ^ j) : ℝ) : ℂ) *
            iteratedDeriv r f (τ ^ 2 - 2 * a * τ + R ^ 2))
        (∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
          (((((polyT m r j).derivative.eval t * a ^ j) : ℝ) : ℂ) *
              iteratedDeriv r f (t ^ 2 - 2 * a * t + R ^ 2) +
            ((((polyT m r j).eval t * a ^ j) : ℝ) : ℂ) *
              (((2 * t - 2 * a) : ℝ) •
                iteratedDeriv (r + 1) f (t ^ 2 - 2 * a * t + R ^ 2)))) t := by
      have hs := HasDerivAt.sum fun r (_ : r ∈ Finset.range m) ↦
        HasDerivAt.sum fun j (_ : j ∈ Finset.range (r + 1)) ↦ by
          have hp : HasDerivAt (fun τ ↦ (((polyT m r j).eval τ * a ^ j : ℝ) : ℂ))
              ((((polyT m r j).derivative.eval t * a ^ j : ℝ) : ℂ)) t :=
            ((Polynomial.hasDerivAt (polyT m r j) t).mul_const (a ^ j)).ofReal_comp
          have hcomp : HasDerivAt (fun τ ↦ iteratedDeriv r f (τ ^ 2 - 2 * a * τ + R ^ 2))
              (((2 * t - 2 * a) : ℝ) • iteratedDeriv (r + 1) f (t ^ 2 - 2 * a * t + R ^ 2)) t :=
            HasDerivAt.scomp t (hf_deriv r _ (hpos t ht)) (hq t)
          exact hp.mul hcomp
      convert hs using 1
      ext τ
      simp [Finset.sum_apply]
    have hadd_deriv : deriv
        (fun τ ↦
          (((2 * τ - 2 * a) ^ m : ℝ) : ℂ) * iteratedDeriv m f (τ ^ 2 - 2 * a * τ + R ^ 2) +
            ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
              ((((polyT m r j).eval τ * a ^ j) : ℝ) : ℂ) *
                iteratedDeriv r f (τ ^ 2 - 2 * a * τ + R ^ 2)) t =
        ((((2 * (m : ℝ) * (2 * t - 2 * a) ^ (m - 1)) : ℝ) : ℂ) *
            iteratedDeriv m f (t ^ 2 - 2 * a * t + R ^ 2) +
          (((2 * t - 2 * a) ^ m : ℝ) : ℂ) *
            (((2 * t - 2 * a) : ℝ) • iteratedDeriv (m + 1) f (t ^ 2 - 2 * a * t + R ^ 2))) +
        (∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
          (((((polyT m r j).derivative.eval t * a ^ j) : ℝ) : ℂ) *
              iteratedDeriv r f (t ^ 2 - 2 * a * t + R ^ 2) +
            ((((polyT m r j).eval t * a ^ j) : ℝ) : ℂ) *
              (((2 * t - 2 * a) : ℝ) •
                iteratedDeriv (r + 1) f (t ^ 2 - 2 * a * t + R ^ 2)))) :=
      (hd_main.add hd_sum).deriv
    rw [hadd_deriv]
    have hlead :
        (((2 * t - 2 * a) ^ m : ℝ) : ℂ) *
          (((2 * t - 2 * a) : ℝ) • iteratedDeriv (m + 1) f (t ^ 2 - 2 * a * t + R ^ 2)) =
        (((2 * t - 2 * a) ^ (m + 1) : ℝ) : ℂ) *
          iteratedDeriv (m + 1) f (t ^ 2 - 2 * a * t + R ^ 2) := by
      rw [Complex.real_smul, pow_succ]
      push_cast
      ring
    rw [hlead]
    have hcoeff : ∀ r ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (r + 1),
          ((((polyT (m + 1) r j).eval t * a ^ j) : ℝ) : ℂ) =
        (if r = m then (((2 * (m : ℝ) * (2 * t - 2 * a) ^ (m - 1)) : ℝ) : ℂ) else 0) +
        (if r < m then ∑ j ∈ Finset.range (r + 1),
          ((((polyT m r j).derivative.eval t * a ^ j) : ℝ) : ℂ) else 0) +
        (if 1 ≤ r then ∑ j ∈ Finset.range r,
          ((((polyT m (r - 1) j).eval t * (2 * t - 2 * a) * a ^ j) : ℝ) : ℂ) else 0) := by
      intro r hr
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [polyT, Polynomial.eval_add]
      have hpart1 :
          ∑ j ∈ Finset.range (r + 1),
            ((((if r = m ∧ j ≤ m - 1 then
              Polynomial.C (2 * (m : ℝ) * (Nat.choose (m - 1) j : ℝ) *
                (2 : ℝ) ^ (m - 1 - j) * (-2 : ℝ) ^ j) * Polynomial.X ^ (m - 1 - j)
            else 0).eval t * a ^ j) : ℝ) : ℂ) =
          if r = m then (((2 * (m : ℝ) * (2 * t - 2 * a) ^ (m - 1)) : ℝ) : ℂ) else 0 := by
        by_cases hreq : r = m
        · subst hreq
          simp only [↓reduceIte, true_and]
          rw [linear_pow_eq_sum (r - 1) t a]
          push_cast
          rw [Finset.mul_sum]
          cases r with
          | zero => simp
          | succ r' =>
            conv_lhs => rw [Finset.sum_range_succ]
            have hnotle : ¬ (r' + 1 ≤ r') := Nat.not_succ_le_self r'
            simp only [Nat.succ_sub_one, hnotle, ↓reduceIte, Polynomial.eval_zero, zero_mul,
              Complex.ofReal_zero, add_zero]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjle : j ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [hjle, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X]
            push_cast
            ring
        · simp only [hreq, false_and, ↓reduceIte, Polynomial.eval_zero, zero_mul,
            Complex.ofReal_zero, Finset.sum_const_zero]
      have hpart2 :
          ∑ j ∈ Finset.range (r + 1),
            ((((polyT m r j).derivative.eval t * a ^ j) : ℝ) : ℂ) =
          if r < m then ∑ j ∈ Finset.range (r + 1),
            ((((polyT m r j).derivative.eval t * a ^ j) : ℝ) : ℂ) else 0 := by
        by_cases hrlt : r < m
        · simp only [hrlt, ↓reduceIte]
        · simp only [hrlt, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [polyT_eq_zero_of_le (by omega)]
          simp
      have hpart3 :
          ∑ j ∈ Finset.range (r + 1),
            ((((if 1 ≤ r then
              2 * Polynomial.X * polyT m (r - 1) j -
                (if 1 ≤ j then 2 * polyT m (r - 1) (j - 1) else 0)
            else 0).eval t * a ^ j) : ℝ) : ℂ) =
          if 1 ≤ r then ∑ j ∈ Finset.range r,
            ((((polyT m (r - 1) j).eval t * (2 * t - 2 * a) * a ^ j) : ℝ) : ℂ) else 0 := by
        by_cases hr1 : 1 ≤ r
        · simp only [hr1, ↓reduceIte, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_ofNat, Polynomial.eval_X]
          have htop : (polyT m (r - 1) r).eval t = 0 := by
            rw [polyT_eq_zero_of_lt (by omega)]
            simp
          have hsplit1 :
              ∑ j ∈ Finset.range (r + 1),
                ((((2 * t * (polyT m (r - 1) j).eval t -
                  (if 1 ≤ j then 2 * polyT m (r - 1) (j - 1) else 0).eval t) * a ^ j) : ℝ) : ℂ) =
              (∑ j ∈ Finset.range (r + 1),
                (((2 * t * (polyT m (r - 1) j).eval t * a ^ j) : ℝ) : ℂ)) -
              (∑ j ∈ Finset.range (r + 1),
                (((if 1 ≤ j then 2 * (polyT m (r - 1) (j - 1)).eval t * a ^ j
                  else 0) : ℝ) : ℂ)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs
            · simp [sub_mul]
            · simp
          rw [hsplit1, Finset.sum_range_succ, htop]
          simp only [mul_zero, zero_mul, Complex.ofReal_zero, add_zero]
          have hshift :
              ∑ j ∈ Finset.range (r + 1),
                (((if 1 ≤ j then 2 * (polyT m (r - 1) (j - 1)).eval t * a ^ j
                  else 0) : ℝ) : ℂ) =
              ∑ j ∈ Finset.range r,
                (((2 * (polyT m (r - 1) j).eval t * a ^ (j + 1)) : ℝ) : ℂ) := by
            rw [Finset.sum_range_succ']
            simp
          rw [hshift, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_succ]
          push_cast
          ring
        · simp only [hr1, ↓reduceIte, Polynomial.eval_zero, zero_mul, Complex.ofReal_zero,
            Finset.sum_const_zero]
      have hcomb :
          ∑ j ∈ Finset.range (r + 1),
            (((((if r = m ∧ j ≤ m - 1 then
              Polynomial.C (2 * (m : ℝ) * (Nat.choose (m - 1) j : ℝ) *
                (2 : ℝ) ^ (m - 1 - j) * (-2 : ℝ) ^ j) * Polynomial.X ^ (m - 1 - j)
            else 0).eval t + (polyT m r j).derivative.eval t +
            (if 1 ≤ r then
              2 * Polynomial.X * polyT m (r - 1) j -
                (if 1 ≤ j then 2 * polyT m (r - 1) (j - 1) else 0)
            else 0).eval t) * a ^ j) : ℝ) : ℂ) =
          (∑ j ∈ Finset.range (r + 1),
            ((((if r = m ∧ j ≤ m - 1 then
              Polynomial.C (2 * (m : ℝ) * (Nat.choose (m - 1) j : ℝ) *
                (2 : ℝ) ^ (m - 1 - j) * (-2 : ℝ) ^ j) * Polynomial.X ^ (m - 1 - j)
            else 0).eval t * a ^ j) : ℝ) : ℂ)) +
          (∑ j ∈ Finset.range (r + 1),
            ((((polyT m r j).derivative.eval t * a ^ j) : ℝ) : ℂ)) +
          (∑ j ∈ Finset.range (r + 1),
            ((((if 1 ≤ r then
              2 * Polynomial.X * polyT m (r - 1) j -
                (if 1 ≤ j then 2 * polyT m (r - 1) (j - 1) else 0)
            else 0).eval t * a ^ j) : ℝ) : ℂ)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring
      rw [hcomb, hpart1, hpart3]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl hpart2) rfl
    have hrhs_expand :
        ∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (r + 1),
          ((((polyT (m + 1) r j).eval t * a ^ j) : ℝ) : ℂ) *
            iteratedDeriv r f (t ^ 2 - 2 * a * t + R ^ 2) =
        ∑ r ∈ Finset.range (m + 1),
          ((if r = m then (((2 * (m : ℝ) * (2 * t - 2 * a) ^ (m - 1)) : ℝ) : ℂ) else 0) +
           (if r < m then ∑ j ∈ Finset.range (r + 1),
             ((((polyT m r j).derivative.eval t * a ^ j) : ℝ) : ℂ) else 0) +
           (if 1 ≤ r then ∑ j ∈ Finset.range r,
             ((((polyT m (r - 1) j).eval t * (2 * t - 2 * a) * a ^ j) : ℝ) : ℂ) else 0)) *
          iteratedDeriv r f (t ^ 2 - 2 * a * t + R ^ 2) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [← Finset.sum_mul, hcoeff r hr]
    rw [hrhs_expand]
    have hsplit_r :
        ∑ r ∈ Finset.range (m + 1),
          ((if r = m then (((2 * (m : ℝ) * (2 * t - 2 * a) ^ (m - 1)) : ℝ) : ℂ) else 0) +
           (if r < m then ∑ j ∈ Finset.range (r + 1),
             ((((polyT m r j).derivative.eval t * a ^ j) : ℝ) : ℂ) else 0) +
           (if 1 ≤ r then ∑ j ∈ Finset.range r,
             ((((polyT m (r - 1) j).eval t * (2 * t - 2 * a) * a ^ j) : ℝ) : ℂ) else 0)) *
          iteratedDeriv r f (t ^ 2 - 2 * a * t + R ^ 2) =
        (((2 * (m : ℝ) * (2 * t - 2 * a) ^ (m - 1)) : ℝ) : ℂ) *
          iteratedDeriv m f (t ^ 2 - 2 * a * t + R ^ 2) +
        (∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
          ((((polyT m r j).derivative.eval t * a ^ j) : ℝ) : ℂ) *
            iteratedDeriv r f (t ^ 2 - 2 * a * t + R ^ 2)) +
        (∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
          ((((polyT m r j).eval t * a ^ j) : ℝ) : ℂ) *
            (((2 * t - 2 * a) : ℝ) •
              iteratedDeriv (r + 1) f (t ^ 2 - 2 * a * t + R ^ 2))) := by
      rw [Finset.sum_range_succ]
      have h_last :
          ((if m = m then (((2 * (m : ℝ) * (2 * t - 2 * a) ^ (m - 1)) : ℝ) : ℂ) else 0) +
           (if m < m then ∑ j ∈ Finset.range (m + 1),
             ((((polyT m m j).derivative.eval t * a ^ j) : ℝ) : ℂ) else 0) +
           (if 1 ≤ m then ∑ j ∈ Finset.range m,
             ((((polyT m (m - 1) j).eval t * (2 * t - 2 * a) * a ^ j) : ℝ) : ℂ) else 0)) *
          iteratedDeriv m f (t ^ 2 - 2 * a * t + R ^ 2) =
          (((2 * (m : ℝ) * (2 * t - 2 * a) ^ (m - 1)) : ℝ) : ℂ) *
            iteratedDeriv m f (t ^ 2 - 2 * a * t + R ^ 2) +
          (if 1 ≤ m then ∑ j ∈ Finset.range m,
            ((((polyT m (m - 1) j).eval t * (2 * t - 2 * a) * a ^ j) : ℝ) : ℂ) *
              iteratedDeriv m f (t ^ 2 - 2 * a * t + R ^ 2) else 0) := by
        simp only [↓reduceIte, lt_self_iff_false]
        split_ifs <;> simp [add_mul, Finset.sum_mul]
      have h_init :
          ∑ r ∈ Finset.range m,
            ((if r = m then (((2 * (m : ℝ) * (2 * t - 2 * a) ^ (m - 1)) : ℝ) : ℂ) else 0) +
             (if r < m then ∑ j ∈ Finset.range (r + 1),
               ((((polyT m r j).derivative.eval t * a ^ j) : ℝ) : ℂ) else 0) +
             (if 1 ≤ r then ∑ j ∈ Finset.range r,
               ((((polyT m (r - 1) j).eval t * (2 * t - 2 * a) * a ^ j) : ℝ) : ℂ) else 0)) *
            iteratedDeriv r f (t ^ 2 - 2 * a * t + R ^ 2) =
          (∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
            ((((polyT m r j).derivative.eval t * a ^ j) : ℝ) : ℂ) *
              iteratedDeriv r f (t ^ 2 - 2 * a * t + R ^ 2)) +
          (∑ r ∈ Finset.range m,
            if 1 ≤ r then ∑ j ∈ Finset.range r,
              ((((polyT m (r - 1) j).eval t * (2 * t - 2 * a) * a ^ j) : ℝ) : ℂ) *
                iteratedDeriv r f (t ^ 2 - 2 * a * t + R ^ 2) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrlt : r < m := Finset.mem_range.mp hr
        simp only [hrlt.ne, hrlt, ↓reduceIte, zero_add, add_mul, Finset.sum_mul]
        congr 1
        split_ifs <;> simp [Finset.sum_mul]
      rw [h_init, h_last]
      have hshift_r :
          (∑ r ∈ Finset.range m,
            if 1 ≤ r then ∑ j ∈ Finset.range r,
              ((((polyT m (r - 1) j).eval t * (2 * t - 2 * a) * a ^ j) : ℝ) : ℂ) *
                iteratedDeriv r f (t ^ 2 - 2 * a * t + R ^ 2) else 0) +
          (if 1 ≤ m then ∑ j ∈ Finset.range m,
            ((((polyT m (m - 1) j).eval t * (2 * t - 2 * a) * a ^ j) : ℝ) : ℂ) *
              iteratedDeriv m f (t ^ 2 - 2 * a * t + R ^ 2) else 0) =
          ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
            ((((polyT m r j).eval t * a ^ j) : ℝ) : ℂ) *
              (((2 * t - 2 * a) : ℝ) •
                iteratedDeriv (r + 1) f (t ^ 2 - 2 * a * t + R ^ 2)) := by
        rw [← Finset.sum_range_succ, Finset.sum_range_succ']
        have hnot1 : ¬ (1 ≤ (0 : ℕ)) := by omega
        simp only [hnot1, ↓reduceIte, le_add_iff_nonneg_left, zero_le,
          add_tsub_cancel_right, add_zero]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.real_smul]
        push_cast
        ring
      linear_combination hshift_r
    rw [hsplit_r]
    simp only [Finset.sum_add_distrib]
    ring_nf

/-- Evaluation at `t = 0` of `iteratedDeriv m (fun τ ↦ f (τ ^ 2 - 2 * a * τ + R ^ 2))`:
separates the leading term `(-2)^m * iteratedDeriv m f (R^2) * a^m` from lower-degree moments
`a^j` with `j ≤ r < m`. -/
theorem iteratedDeriv_comp_quad_zero (m : ℕ) {f : ℝ → ℂ}
    (hf_deriv : ∀ r : ℕ, ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f s) s)
    {U : Set ℝ} (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U) (a R : ℝ)
    (hpos : ∀ t ∈ U, 0 < t ^ 2 - 2 * a * t + R ^ 2) :
    iteratedDeriv m (fun τ ↦ f (τ ^ 2 - 2 * a * τ + R ^ 2)) 0 =
      (((-2 : ℝ) ^ m : ℝ) : ℂ) * iteratedDeriv m f (R ^ 2) * ((a ^ m : ℝ) : ℂ) +
        ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1),
          (((polyT m r j).eval 0 : ℝ) : ℂ) * iteratedDeriv r f (R ^ 2) *
            ((a ^ j : ℝ) : ℂ) := by
  have h := iteratedDeriv_comp_quad m hf_deriv hU a R hpos 0 h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
    zero_sub, zero_add] at h
  rw [h]
  have hneg : (-(2 * a)) ^ m = (-2 : ℝ) ^ m * a ^ m := by
    have hbase : -(2 * a) = (-2 : ℝ) * a := by ring
    rw [hbase, mul_pow]
  rw [hneg]
  push_cast
  ring_nf

end Papers.arxiv_2305_00250
