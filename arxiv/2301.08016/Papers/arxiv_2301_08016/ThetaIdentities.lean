module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhatnagar, Archna Kumari, Michael J.
   Schlosser, "A weighted extension of Fibonacci numbers", arXiv:2301.08016 (v1),
   https://arxiv.org/abs/2301.08016. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08016.Defs
public import PaperLib.NumberTheory.QSeries.ThetaIdentities
public import PaperLib.Analysis.SpecialFunctions.EllipticHypergeometric.EllipticFunctionFactorization
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Modified Jacobi Theta Identities and Doubly Periodic Balanced Theta Ratios

Formalization of Sections 2.1--2.2 (`main.tex`, lines 186--231) of
Bhatnagar--Kumari--Schlosser, *A weighted extension of Fibonacci numbers* (`arXiv:2301.08016v1`),
built on `TauCeti.qTheta`, `TauCeti.qThetaProd`, `TauCeti.qTheta_zero_left`,
`TauCeti.qTheta_one_div`, `TauCeti.qTheta_div_self`, and `TauCeti.qTheta_weierstrass` from
`PaperLib.NumberTheory.QSeries.ThetaIdentities`, and `EllipticHypergeometric.thetaRatio` and
`EllipticHypergeometric.thetaRatioExp` from
`PaperLib.Analysis.EllipticHypergeometric.EllipticFunctionFactorization`.

## Main declarations

- `qTheta_zero_nome`, `qTheta_eq_neg_mul_inv`, `qTheta_div_self`, `qTheta_gr_11_2_42`,
  `qTheta_div_self_zero_nome_ne`: modified Jacobi theta nome specialization and reflection/inversion
  symmetries (`\eqref{GR11.2.42}`).
- `qTheta_riemann_addition`, `qThetaProd_riemann_addition`: Riemann's three-term addition formula
  (`\eqref{addf}`) in scalar and multivariable `TauCeti.qThetaProd` forms.
- `ellipticRatio`, `ellipticRatio_def`, `ellipticRatio_eq_qThetaProd`, `ellipticRatioExp`,
  `ellipticRatioExp_def`, `ellipticRatioExp_eq_ellipticRatio`, `ellipticRatioExp_add_inv`,
  `ellipticRatioExp_add_div`, `ellipticRatioExp_periodic`, `ellipticRatioExp_meromorphicAt`,
  `exists_ellipticRatioExp_of_doubly_periodic`, `ellipticRatio_denom_ne_zero`: balanced theta ratios
  as transparent abbreviations over `EllipticHypergeometric.thetaRatio` and
  `EllipticHypergeometric.thetaRatioExp`, double periodicity with periods $\sigma^{-1}$ and
  $\tau / \sigma$, meromorphy, theta-product factorization, and denominator nonvanishing.
- `im_log_div_two_pi_I_pos`, `qTheta_101_mem_ne`, `ofReal_qTheta`, `qTheta_101_real_pos`,
  `exists_ellipticRatioExp_nonzero_denom`: auxiliary positivity/nonvanishing helpers and joint
  non-vacuity witness on `ℂ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08016

open Complex Filter Topology PaperLib
open scoped Real

/-! ### Modified Jacobi Theta Function Properties -/

section ThetaIdentities

/-- Specialization of the modified Jacobi theta function at nome $p = 0$:
$\theta(a; 0) = 1 - a$. -/
theorem qTheta_zero_nome (a : ℂ) : TauCeti.qTheta 0 a = 1 - a :=
  TauCeti.qTheta_zero_left a

/-- Inversion symmetry of the modified Jacobi theta function:
$\theta(a; p) = -a \theta(1 / a; p)$ for $a \ne 0$. -/
theorem qTheta_eq_neg_mul_inv (p : ℂ) {a : ℂ} (ha : a ≠ 0) :
    TauCeti.qTheta p a = -a * TauCeti.qTheta p (1 / a) := by
  rw [TauCeti.qTheta_one_div p ha]
  field_simp [ha]

/-- Nome reflection symmetry of the modified Jacobi theta function:
$\theta(a; p) = \theta(p / a; p)$ for $\lVert p \rVert < 1$, $p \ne 0$, and $a \ne 0$. -/
theorem qTheta_div_self {p a : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (ha : a ≠ 0) :
    TauCeti.qTheta p a = TauCeti.qTheta p (p / a) :=
  (TauCeti.qTheta_div_self hp hp₀ ha).symm

/-- Combined reflection and inversion symmetries of the modified Jacobi theta function
(`\eqref{GR11.2.42}`): for $\lVert p \rVert < 1$, $p \ne 0$, and $a \ne 0$,
$\theta(a; p) = \theta(p / a; p) = -a \theta(1 / a; p)$. -/
theorem qTheta_gr_11_2_42 {p a : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (ha : a ≠ 0) :
    TauCeti.qTheta p a = TauCeti.qTheta p (p / a) ∧
      TauCeti.qTheta p (p / a) = -a * TauCeti.qTheta p (1 / a) :=
  ⟨qTheta_div_self hp hp₀ ha,
    (qTheta_div_self hp hp₀ ha).symm.trans (qTheta_eq_neg_mul_inv p ha)⟩

/-- Sharpness check for `qTheta_div_self` at $p = 0$: the nonzero-nome hypothesis `p ≠ 0`
cannot be omitted, since $\theta(2; 0) = -1 \ne 1 = \theta(0 / 2; 0)$. -/
theorem qTheta_div_self_zero_nome_ne :
    TauCeti.qTheta 0 (2 : ℂ) ≠ TauCeti.qTheta 0 (0 / (2 : ℂ)) := by
  rw [zero_div, qTheta_zero_nome, qTheta_zero_nome]
  norm_num

/-- **Riemann's three-term addition formula** (`\eqref{addf}`) for the modified Jacobi theta
function: for $\lVert p \rVert < 1$ and $x, y, u, v \in \mathbb{C}^\times$,
$$\theta(xy, x/y, uv, u/v; p) - \theta(xv, x/v, uy, u/y; p) =
\frac{u}{y}\theta(yv, y/v, xu, x/u; p).$$ -/
theorem qTheta_riemann_addition {p x y u v : ℂ} (hp : ‖p‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    TauCeti.qTheta p (x * y) * TauCeti.qTheta p (x / y) *
        TauCeti.qTheta p (u * v) * TauCeti.qTheta p (u / v) -
      TauCeti.qTheta p (x * v) * TauCeti.qTheta p (x / v) *
        TauCeti.qTheta p (u * y) * TauCeti.qTheta p (u / y) =
      (u / y) * (TauCeti.qTheta p (y * v) * TauCeti.qTheta p (y / v) *
        TauCeti.qTheta p (x * u) * TauCeti.qTheta p (x / u)) := by
  by_cases hp₀ : p = 0
  · subst hp₀
    simp only [qTheta_zero_nome]
    field_simp
    ring
  · have h := TauCeti.qTheta_weierstrass hp hx hy hu hv
    linear_combination h

/-- Multivariable `TauCeti.qThetaProd` form of Riemann's three-term addition formula
(`\eqref{addf}`):
$$\theta(xy, x/y, uv, u/v; p) - \theta(xv, x/v, uy, u/y; p) =
\frac{u}{y}\theta(yv, y/v, xu, x/u; p).$$ -/
theorem qThetaProd_riemann_addition {p x y u v : ℂ} (hp : ‖p‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    TauCeti.qThetaProd p [x * y, x / y, u * v, u / v] -
        TauCeti.qThetaProd p [x * v, x / v, u * y, u / y] =
      (u / y) * TauCeti.qThetaProd p [y * v, y / v, x * u, x / u] := by
  simp only [TauCeti.qThetaProd_cons, TauCeti.qThetaProd_nil, mul_one]
  simpa only [← mul_assoc] using qTheta_riemann_addition hp hx hy hu hv

end ThetaIdentities

/-! ### Doubly Periodic Balanced Theta Ratio -/

section EllipticRatio

/-- Multiplicative balanced theta ratio
$c \prod_k \theta(a_k q^x; p) / \prod_k \theta(b_k q^x; p)$, defined as a transparent abbreviation
over `EllipticHypergeometric.thetaRatio`. -/
public noncomputable abbrev ellipticRatio {r : ℕ} (a b : Fin r → ℂ) (c p q x : ℂ) : ℂ :=
  EllipticHypergeometric.thetaRatio p q c a b x

/-- Defining formula for `ellipticRatio`. -/
theorem ellipticRatio_def {r : ℕ} (a b : Fin r → ℂ) (c p q x : ℂ) :
    ellipticRatio a b c p q x =
      c * (∏ k : Fin r, TauCeti.qTheta p (a k * q ^ x)) /
        (∏ k : Fin r, TauCeti.qTheta p (b k * q ^ x)) :=
  EllipticHypergeometric.thetaRatio_def p q c a b x

/-- Connection between `ellipticRatio` on `Fin r` and `TauCeti.qThetaProd`:
$$c \frac{\theta(a_1 q^x, \dots, a_r q^x; p)}{\theta(b_1 q^x, \dots, b_r q^x; p)}.$$ -/
theorem ellipticRatio_eq_qThetaProd {r : ℕ} (a b : Fin r → ℂ) (c p q x : ℂ) :
    ellipticRatio a b c p q x =
      c * TauCeti.qThetaProd p (List.ofFn fun k ↦ a k * q ^ x) /
        TauCeti.qThetaProd p (List.ofFn fun k ↦ b k * q ^ x) := by
  simp only [ellipticRatio_def, TauCeti.qThetaProd_def, List.map_ofFn, Function.comp_def,
    List.prod_ofFn]

/-- Exponentially parameterized balanced theta ratio
$c \prod_k \theta(a_k e^{2\pi i \sigma x}; e^{2\pi i \tau}) /
\prod_k \theta(b_k e^{2\pi i \sigma x}; e^{2\pi i \tau})$, defined as a transparent abbreviation
over `EllipticHypergeometric.thetaRatioExp`. -/
public noncomputable abbrev ellipticRatioExp {r : ℕ} (a b : Fin r → ℂ) (c σ τ x : ℂ) : ℂ :=
  EllipticHypergeometric.thetaRatioExp (cexp (2 * π * I * τ)) σ c a b x

/-- Defining formula for `ellipticRatioExp`. -/
theorem ellipticRatioExp_def {r : ℕ} (a b : Fin r → ℂ) (c σ τ x : ℂ) :
    ellipticRatioExp a b c σ τ x =
      c * (∏ k : Fin r, TauCeti.qTheta (cexp (2 * π * I * τ))
          (a k * cexp (2 * π * I * σ * x))) /
        (∏ k : Fin r, TauCeti.qTheta (cexp (2 * π * I * τ))
          (b k * cexp (2 * π * I * σ * x))) :=
  EllipticHypergeometric.thetaRatioExp_def (cexp (2 * π * I * τ)) σ c a b x

/-- Identification of `ellipticRatioExp` with `ellipticRatio` for $q \ne 0$ and
$\sigma = \log q / (2\pi i)$. -/
theorem ellipticRatioExp_eq_ellipticRatio {r : ℕ} (a b : Fin r → ℂ) (c : ℂ) {q σ : ℂ}
    (hq : q ≠ 0) (hσ : σ = Complex.log q / (2 * π * I)) (τ x : ℂ) :
    ellipticRatioExp a b c σ τ x = ellipticRatio a b c (cexp (2 * π * I * τ)) q x :=
  EllipticHypergeometric.thetaRatioExp_eq_thetaRatio hq hσ a b x

/-- First periodicity of `ellipticRatioExp`: $g(x + \sigma^{-1}) = g(x)$ for $\sigma \ne 0$. -/
theorem ellipticRatioExp_add_inv {r : ℕ} (a b : Fin r → ℂ) (c : ℂ) {σ : ℂ}
    (hσ : σ ≠ 0) (τ x : ℂ) :
    ellipticRatioExp a b c σ τ (x + σ⁻¹) = ellipticRatioExp a b c σ τ x :=
  EllipticHypergeometric.thetaRatioExp_periodic_inv (cexp (2 * π * I * τ)) hσ c a b x

/-- Second periodicity of `ellipticRatioExp`: under the balancing condition
$\prod_k a_k = \prod_k b_k$ with nonzero parameters, $\sigma \ne 0$, and $\mathrm{Im}\,\tau > 0$,
$g(x + \tau / \sigma) = g(x)$. -/
theorem ellipticRatioExp_add_div {r : ℕ} {a b : Fin r → ℂ} (c : ℂ) {σ τ : ℂ}
    (hσ : σ ≠ 0) (hτ : 0 < τ.im) (ha : ∀ k, a k ≠ 0) (hb : ∀ k, b k ≠ 0)
    (hbal : ∏ k : Fin r, a k = ∏ k : Fin r, b k) (x : ℂ) :
    ellipticRatioExp a b c σ τ (x + τ / σ) = ellipticRatioExp a b c σ τ x := by
  rw [div_eq_mul_inv]
  exact EllipticHypergeometric.thetaRatioExp_periodic_mul_inv hσ hτ rfl c ha hb hbal x

/-- Double periodicity of `ellipticRatioExp` with periods $\sigma^{-1}$ and $\tau / \sigma$. -/
theorem ellipticRatioExp_periodic {r : ℕ} {a b : Fin r → ℂ} (c : ℂ) {σ τ : ℂ}
    (hσ : σ ≠ 0) (hτ : 0 < τ.im) (ha : ∀ k, a k ≠ 0) (hb : ∀ k, b k ≠ 0)
    (hbal : ∏ k : Fin r, a k = ∏ k : Fin r, b k) :
    Function.Periodic (ellipticRatioExp a b c σ τ) σ⁻¹ ∧
      Function.Periodic (ellipticRatioExp a b c σ τ) (τ / σ) :=
  ⟨fun x ↦ ellipticRatioExp_add_inv a b c hσ τ x,
    fun x ↦ ellipticRatioExp_add_div c hσ hτ ha hb hbal x⟩

private theorem norm_cexp_two_pi_I_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * π * I * τ).re = -2 * π * τ.im := by
    have h1 : (2 * π * I * τ) = ↑(2 * π) * (I * τ) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re]
    ring
  rw [hre, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-- Meromorphy of `ellipticRatioExp a b c σ τ` everywhere on `ℂ` for $\mathrm{Im}\,\tau > 0$. -/
theorem ellipticRatioExp_meromorphicAt {r : ℕ} (a b : Fin r → ℂ) (c σ : ℂ) {τ : ℂ}
    (hτ : 0 < τ.im) (x : ℂ) :
    MeromorphicAt (ellipticRatioExp a b c σ τ) x :=
  EllipticHypergeometric.meromorphicAt_thetaRatioExp (norm_cexp_two_pi_I_lt_one hτ) σ c a b x

/-- Characterization of doubly periodic meromorphic functions on `ℂ` via `ellipticRatioExp`:
every meromorphic function `g : ℂ → ℂ` with periods $\sigma^{-1}$ and $\tau / \sigma$
($\sigma \ne 0$, $\mathrm{Im}\,\tau > 0$) agrees in normal form (and pointwise at all analytic
points, with nonvanishing denominator) with `ellipticRatioExp a b c σ τ` for some balanced
nonzero parameters $a, b : \mathrm{Fin}\,r \to \mathbb{C}$. -/
theorem exists_ellipticRatioExp_of_doubly_periodic {σ τ : ℂ} (hσ : σ ≠ 0) (hτ : 0 < τ.im)
    {g : ℂ → ℂ} (hg : ∀ x, MeromorphicAt g x)
    (hper1 : Function.Periodic g σ⁻¹) (hperτ : Function.Periodic g (τ / σ)) :
    ∃ (r : ℕ) (c : ℂ) (a b : Fin r → ℂ),
      (∀ k, a k ≠ 0) ∧ (∀ k, b k ≠ 0) ∧ (∏ k : Fin r, a k = ∏ k : Fin r, b k) ∧
      (∀ i j, ∀ k : ℤ, a i ≠ (cexp (2 * π * I * τ)) ^ k * b j) ∧
      (∀ x, toMeromorphicNFOn g Set.univ x = ellipticRatioExp a b c σ τ x) ∧
      (∀ x, AnalyticAt ℂ g x → g x = ellipticRatioExp a b c σ τ x ∧
        ∏ k : Fin r, TauCeti.qTheta (cexp (2 * π * I * τ))
          (b k * cexp (2 * π * I * σ * x)) ≠ 0) :=
  EllipticHypergeometric.exists_thetaRatioExp_of_doubly_periodic hσ hτ rfl hg
    (fun x ↦ hper1 x) (fun x ↦ div_eq_mul_inv τ σ ▸ hperτ x)

/-- Nonvanishing criterion for the denominator of `ellipticRatio`: when $\lVert p \rVert < 1$
and no $b_k q^x$ is an integral power of $p$, $\prod_k \theta(b_k q^x; p) \ne 0$. -/
theorem ellipticRatio_denom_ne_zero {r : ℕ} (b : Fin r → ℂ) {p q x : ℂ}
    (hp : ‖p‖ < 1) (hb : ∀ k (m : ℤ), b k * q ^ x ≠ p ^ m) :
    ∏ k : Fin r, TauCeti.qTheta p (b k * q ^ x) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ ↦ TauCeti.qTheta_ne_zero hp (hb k)

end EllipticRatio

/-! ### Auxiliary Positivity/Nonvanishing Helpers and Non-Vacuity Witness -/

section HelpersAndNonVacuity

/-- For $0 < \lVert p \rVert < 1$, $\tau = \log p / (2\pi i)$ lies in the upper half-plane
($\mathrm{Im}\,\tau > 0$). -/
theorem im_log_div_two_pi_I_pos {p : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) :
    0 < (Complex.log p / (2 * π * I)).im := by
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h2piR : (2 * π : ℝ) ≠ 0 := by positivity
  have hτeq : Complex.log p / (2 * π * I) = (-(Complex.log p * I)) / ((2 * π : ℝ) : ℂ) := by
    rw [div_eq_div_iff h2pi (ofReal_ne_zero.mpr h2piR)]
    push_cast
    calc Complex.log p * (2 * π : ℂ) = -(Complex.log p * (-1)) * (2 * π : ℂ) := by ring
      _ = -(Complex.log p * (I * I)) * (2 * π : ℂ) := by rw [I_mul_I]
      _ = -(Complex.log p * I) * (2 * π * I) := by ring
  rw [hτeq, Complex.div_ofReal_im, Complex.neg_im, Complex.mul_I_im, Complex.log_re]
  exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hp₀) hp)) (by positivity)

private theorem rat_one_div_zpow_mul (p : ℕ) (hp : (p : ℚ) ≠ 0) (z : ℤ) :
    (1 / (p : ℚ)) ^ z * (p : ℚ) ^ z.toNat = (p : ℚ) ^ (-z).toNat := by
  rcases le_or_gt 0 z with hz | hz
  · have h1 : (-z).toNat = 0 := Int.toNat_of_nonpos (by omega)
    lift z to ℕ using hz
    rw [h1, Int.toNat_natCast, pow_zero, zpow_natCast, one_div, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero z hp)]
  · have h1 : z.toNat = 0 := Int.toNat_of_nonpos hz.le
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -z = n := ⟨(-z).toNat, by omega⟩
    have h2 : (-z).toNat = n := by omega
    rw [h1, h2, pow_zero, mul_one, show z = -(n : ℤ) by omega, zpow_neg, zpow_natCast,
      one_div, inv_pow, inv_inv]

private theorem eq_zero_of_coprime_mul_pow {p a b : ℕ} (hp : 1 < p) (ha : Nat.Coprime p a)
    (hb : Nat.Coprime p b) {z : ℤ} (h : a * p ^ z.toNat = b * p ^ (-z).toNat) : z = 0 := by
  by_contra hz
  have not_dvd {m : ℕ} (hc : Nat.Coprime p m) (hd : p ∣ m) : False :=
    absurd (Nat.le_of_dvd one_pos (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)) (by omega)
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hd : p ∣ b * p ^ (-z).toNat := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
    rw [← h, Int.toNat_of_nonpos hneg.le, pow_zero, mul_one] at hd
    exact not_dvd ha hd
  · have hd : p ∣ a * p ^ z.toNat := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
    rw [h, Int.toNat_of_nonpos (by omega), pow_zero, mul_one] at hd
    exact not_dvd hb hd

private theorem rat_ratio_mul_half_zpow_ne_101_zpow {u v : ℕ}
    (hu : u ∈ ({1, 3, 5, 9} : Finset ℕ)) (hv : v ∈ ({1, 3, 5, 9} : Finset ℕ))
    {r : ℤ} (huv : u ≠ v ∨ r ≠ 0) (k : ℤ) :
    ((u : ℚ) / (v : ℚ)) * (1 / 2 : ℚ) ^ r ≠ (1 / 101 : ℚ) ^ k := by
  intro heq
  have hv0 : (v : ℚ) ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv; norm_cast; omega
  have h2 := rat_one_div_zpow_mul 2 (by norm_num) r
  have h101 := rat_one_div_zpow_mul 101 (by norm_num) k
  norm_num at h2 h101
  have hrat : ((u : ℚ) * (2 : ℚ) ^ (-r).toNat) * (101 : ℚ) ^ k.toNat =
      ((v : ℚ) * (2 : ℚ) ^ r.toNat) * (101 : ℚ) ^ (-k).toNat := by
    have hm := congrArg (· * ((v : ℚ) * (2 : ℚ) ^ r.toNat * (101 : ℚ) ^ k.toNat)) heq
    rw [show ((u : ℚ) / v * (1 / 2) ^ r) * (v * 2 ^ r.toNat * 101 ^ k.toNat) =
          (((u : ℚ) / v) * v) * ((1 / 2) ^ r * 2 ^ r.toNat) * 101 ^ k.toNat by ring,
        div_mul_cancel₀ _ hv0, h2,
        show (1 / 101 : ℚ) ^ k * ((v : ℚ) * 2 ^ r.toNat * 101 ^ k.toNat) =
          ((v : ℚ) * 2 ^ r.toNat) * ((1 / 101) ^ k * 101 ^ k.toNat) by ring, h101] at hm
    simpa [mul_assoc] using hm
  have hnat : (u * 2 ^ (-r).toNat) * 101 ^ k.toNat =
      (v * 2 ^ r.toNat) * 101 ^ (-k).toNat := by exact_mod_cast hrat
  have hcop {m : ℕ} (hm : m ∈ ({1, 3, 5, 9} : Finset ℕ)) :
      Nat.Coprime 101 m ∧ Nat.Coprime 2 m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hu101, hu2⟩ := hcop hu
  obtain ⟨hv101, hv2⟩ := hcop hv
  have hk0 : k = 0 := eq_zero_of_coprime_mul_pow (by decide)
    (hu101.mul_right (Nat.Coprime.pow_right _ (by decide)))
    (hv101.mul_right (Nat.Coprime.pow_right _ (by decide))) hnat
  subst hk0
  simp only [Int.toNat_zero, neg_zero, pow_zero, mul_one] at hnat
  have hr0 : r = 0 := eq_zero_of_coprime_mul_pow (by decide) hv2 hu2 hnat.symm
  subst hr0
  simp only [Int.toNat_zero, neg_zero, pow_zero, mul_one] at hnat
  exact (huv.resolve_right (fun h ↦ h rfl)) hnat

private theorem qTheta_101_ratio_ne_zero {u v : ℕ} (hu : u ∈ ({1, 3, 5, 9} : Finset ℕ))
    (hv : v ∈ ({1, 3, 5, 9} : Finset ℕ)) {r : ℤ} (huv : u ≠ v ∨ r ≠ 0) :
    TauCeti.qTheta (1 / 101 : ℂ) (((u : ℂ) / (v : ℂ)) * (1 / 2 : ℂ) ^ r) ≠ 0 := by
  refine TauCeti.qTheta_ne_zero (by norm_num) fun k hk ↦ ?_
  have hkC : ((((u : ℚ) / (v : ℚ)) * (1 / 2 : ℚ) ^ r : ℚ) : ℂ) =
      (((1 / 101 : ℚ) ^ k : ℚ) : ℂ) := by push_cast; exact hk
  exact rat_ratio_mul_half_zpow_ne_101_zpow hu hv huv k (Rat.cast_inj.mp hkC)

/-- Nonvanishing of $\theta((u / v) \cdot 2^{-r}; 1 / 101)$ on `ℂ` for $u, v \in \{1, 3, 5, 9\}$
with $(u, r) \ne (v, 0)$. -/
theorem qTheta_101_mem_ne (u v : ℕ) (r : ℤ) {z : ℂ}
    (hu : u ∈ ({1, 3, 5, 9} : Finset ℕ) := by decide)
    (hv : v ∈ ({1, 3, 5, 9} : Finset ℕ) := by decide)
    (huv : u ≠ v ∨ r ≠ 0 := by decide)
    (hz : ((u : ℂ) / (v : ℂ)) * (1 / 2 : ℂ) ^ r = z := by norm_num) :
    TauCeti.qTheta (1 / 101 : ℂ) z ≠ 0 :=
  hz ▸ qTheta_101_ratio_ne_zero hu hv huv

/-- Compatibility of `TauCeti.qTheta` with `Complex.ofReal` for real nome $\lVert p \rVert < 1$.
-/
theorem ofReal_qTheta {p w : ℝ} (hp : ‖p‖ < 1) :
    TauCeti.qTheta (p : ℂ) (w : ℂ) = ((TauCeti.qTheta p w : ℝ) : ℂ) := by
  have hm := TauCeti.multipliable_qTheta hp w
  have hmap := (hm.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  rw [TauCeti.qTheta_def, TauCeti.qTheta_def]
  push_cast; congr 1; simpa [Function.comp_def] using hmap

private theorem qTheta_real_pos {p w : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hpw : p < w) (hw₁ : w < 1)
    (hne : TauCeti.qTheta (p : ℂ) (w : ℂ) ≠ 0) :
    0 < TauCeti.qTheta p w := by
  have hpnorm : ‖p‖ < 1 := by simpa [Real.norm_of_nonneg hp₀.le] using hp₁
  have hm := TauCeti.multipliable_qTheta hpnorm w
  have hnonneg : 0 ≤ ∏' n : ℕ, (1 - p ^ (n + 1) * w) * (1 - p ^ (n + 1) * w⁻¹) := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hm.hasProd fun s ↦ ?_
    refine Finset.prod_nonneg fun n _ ↦ mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr ?_)
    · have hp_le : p ^ (n + 1) ≤ 1 := pow_le_one₀ hp₀.le hp₁.le
      nlinarith
    · have hp_le : p ^ (n + 1) ≤ p := by
        rw [pow_succ]; exact mul_le_of_le_one_left hp₀.le (pow_le_one₀ hp₀.le hp₁.le)
      have hpw_lt : p * w⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (hp₀.trans hpw)]; exact hpw
      exact (mul_le_mul_of_nonneg_right hp_le (inv_pos.mpr (hp₀.trans hpw)).le).trans hpw_lt.le
  have hqne : TauCeti.qTheta p w ≠ 0 := fun h0 ↦
    hne (by rw [ofReal_qTheta hpnorm, h0, Complex.ofReal_zero])
  refine lt_of_le_of_ne ?_ hqne.symm
  rw [TauCeti.qTheta_def]; exact mul_nonneg (sub_nonneg.mpr hw₁.le) hnonneg

/-- Strict positivity of $\theta((u / v) \cdot 2^{-r}; 1 / 101)$ on `ℝ` for
$u, v \in \{1, 3, 5, 9\}$ when $(u / v) \cdot 2^{-r} \in (1 / 101, 1)$. -/
theorem qTheta_101_real_pos (u v : ℕ) (r : ℤ) {w : ℝ}
    (hu : u ∈ ({1, 3, 5, 9} : Finset ℕ) := by decide)
    (hv : v ∈ ({1, 3, 5, 9} : Finset ℕ) := by decide)
    (huv : u ≠ v ∨ r ≠ 0 := by decide)
    (hw : ((u : ℝ) / (v : ℝ)) * (1 / 2 : ℝ) ^ r = w := by norm_num)
    (hw0 : (1 / 101 : ℝ) < w := by norm_num) (hw1 : w < 1 := by norm_num) :
    0 < TauCeti.qTheta (1 / 101 : ℝ) w := by
  refine qTheta_real_pos (by norm_num) (by norm_num) hw0 hw1 ?_
  have hne := qTheta_101_mem_ne u v r hu hv huv (z := (w : ℂ)) (by rw [← hw]; push_cast; rfl)
  simpa using hne

/-- Non-vacuity witness for `ellipticRatioExp` on `ℂ`: with $\sigma = 1$,
$e^{2\pi i \tau} = 1 / 101$, $a = (1/3, 1/6)$, $b = (1/2, 1/9)$, $c = 1$, and $x = 0$, the
balancing condition holds, `ellipticRatioExp a b c σ τ` is meromorphic at `x` and doubly
periodic with periods $\sigma^{-1}$ and $\tau / \sigma$, and the denominator and ratio are
nonzero. -/
theorem exists_ellipticRatioExp_nonzero_denom :
    ∃ (a b : Fin 2 → ℂ) (c σ τ x : ℂ),
      σ ≠ 0 ∧ 0 < τ.im ∧ (∀ k, a k ≠ 0) ∧ (∀ k, b k ≠ 0) ∧ c ≠ 0 ∧
      (∏ k : Fin 2, a k = ∏ k : Fin 2, b k) ∧
      MeromorphicAt (ellipticRatioExp a b c σ τ) x ∧
      Function.Periodic (ellipticRatioExp a b c σ τ) σ⁻¹ ∧
      Function.Periodic (ellipticRatioExp a b c σ τ) (τ / σ) ∧
      (∏ k : Fin 2, TauCeti.qTheta (cexp (2 * π * I * τ))
        (b k * cexp (2 * π * I * σ * x)) ≠ 0) ∧
      ellipticRatioExp a b c σ τ x ≠ 0 := by
  set τ : ℂ := Complex.log (1 / 101 : ℂ) / (2 * π * I)
  have hτ : 0 < τ.im := im_log_div_two_pi_I_pos (by norm_num) (by norm_num)
  have hp_exp : cexp (2 * π * I * τ) = (1 / 101 : ℂ) := by
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [show 2 * π * I * τ = Complex.log (1 / 101 : ℂ) by
      dsimp only [τ]; exact mul_div_cancel₀ _ h2pi, Complex.exp_log (by norm_num)]
  let a : Fin 2 → ℂ := ![1 / 3, 1 / 6]
  let b : Fin 2 → ℂ := ![1 / 2, 1 / 9]
  have ha : ∀ k, a k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [a]
  have hb : ∀ k, b k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [b]
  have hbal : ∏ k : Fin 2, a k = ∏ k : Fin 2, b k := by norm_num [a, b, Fin.prod_univ_two]
  have hden : ∏ k : Fin 2, TauCeti.qTheta (cexp (2 * π * I * τ))
      (b k * cexp (2 * π * I * 1 * 0)) ≠ 0 := by
    rw [hp_exp, Fin.prod_univ_two]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Complex.exp_zero, mul_one]
    exact mul_ne_zero (qTheta_101_mem_ne 1 1 1) (qTheta_101_mem_ne 1 9 0)
  have hnum : ∏ k : Fin 2, TauCeti.qTheta (cexp (2 * π * I * τ))
      (a k * cexp (2 * π * I * 1 * 0)) ≠ 0 := by
    rw [hp_exp, Fin.prod_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Complex.exp_zero, mul_one]
    exact mul_ne_zero (qTheta_101_mem_ne 1 3 0) (qTheta_101_mem_ne 1 3 1)
  obtain ⟨hper1, hperτ⟩ := ellipticRatioExp_periodic 1 one_ne_zero hτ ha hb hbal
  refine ⟨a, b, 1, 1, τ, 0, one_ne_zero, hτ, ha, hb, one_ne_zero, hbal,
    ellipticRatioExp_meromorphicAt a b 1 1 hτ 0, hper1, hperτ, hden, ?_⟩
  rw [ellipticRatioExp_def]
  exact div_ne_zero (mul_ne_zero one_ne_zero hnum) hden

end HelpersAndNonVacuity

end Papers.arxiv_2301_08016
