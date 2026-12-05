module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import PaperLib.Analysis.SpecialFunctions.GammaQuadrant.StirlingMonotonicity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Algebraic Growth Limits and Real-Axis Finiteness for Euler's Gamma Function

Formalization of Corollaries 2.3 and 2.4 (`\label{GammaLimitYtoInfty}`,
`\label{GammaLimitXtoInfty}`, `transAMS.tex`, lines 237–245) and Lemma 3.10 (`transAMS.tex`,
lines 874–882) of Sebastian Eterović and Adele Padgett, *Some equations involving the gamma
function*, `arXiv:2310.01658` (`transAMS.tex`), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».toPolyInY`: ring equivalence `ℂ[X, Y] ≃+* (ℂ[X])[Y]`.
- `Papers.«arxiv-2310.01658».exists_norm_le_of_eval_eq_zero`,
  `Papers.«arxiv-2310.01658».exists_le_norm_of_eval_eq_zero`: Cauchy polynomial upper and lower
  root bounds for bivariate algebraic equations `p(z, w) = 0` at large `‖z‖`.
- `Papers.«arxiv-2310.01658».tendsto_Gamma_div_alg_im_atTop`: Corollary 2.3 for any algebraic
  function `A` satisfying a nontrivial polynomial equation `p(z, A(z)) = 0` with `Y ∤ p`.
- `Papers.«arxiv-2310.01658».tendsto_norm_Gamma_div_alg_re_atTop`: Corollary 2.4 for any algebraic
  function `A` satisfying a nontrivial polynomial equation `p(z, A(z)) = 0` with `Y ∤ p`.
- `Papers.«arxiv-2310.01658».finite_pos_real_zeros_Gamma`: for every nonzero `p ∈ ℂ[X, Y]`,
  `{x > 0 | p(x, Γ(x)) = 0}` is finite.
- `Papers.«arxiv-2310.01658».finite_pos_real_inter_Gamma_of_proper_variety`: geometric form of
  Lemma 3.10 for proper algebraic subvarieties `V ⊂neq ℂ²`.

## Source correspondence

- Corollary 2.3 (`\label{GammaLimitYtoInfty}`, `transAMS.tex`, lines 237–240):
  `tendsto_Gamma_div_alg_im_atTop`.
- Corollary 2.4 (`\label{GammaLimitXtoInfty}`, `transAMS.tex`, lines 242–245):
  `tendsto_norm_Gamma_div_alg_re_atTop`.
- Lemma 3.10 (`transAMS.tex`, lines 874–882): `finite_pos_real_zeros_Gamma`,
  `finite_pos_real_inter_Gamma_of_proper_variety`.

-/

@[expose] public section

namespace Papers.arxiv_2310_01658

open Complex Filter Metric Polynomial Set Topology
open scoped Real Interval

/-! ### Part 1: Elementary Real-Axis Finiteness for $\Gamma$ (Lemma 3.10) -/

section RealAxisFiniteness

/-- Ring equivalence `ℂ[X, Y] ≃+* ℂ[X][Y]` viewing `Y = X 1` as the outer variable. -/
noncomputable def toPolyInY :
    MvPolynomial (Fin 2) ℂ ≃+* Polynomial (Polynomial ℂ) :=
  ((MvPolynomial.renameEquiv ℂ (Equiv.swap 0 1)).toRingEquiv.trans
    (MvPolynomial.finSuccEquiv ℂ 1).toRingEquiv).trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv)

/-- Definitional unfolding of `toPolyInY`. -/
theorem toPolyInY_def :
    toPolyInY =
      ((MvPolynomial.renameEquiv ℂ (Equiv.swap 0 1)).toRingEquiv.trans
        (MvPolynomial.finSuccEquiv ℂ 1).toRingEquiv).trans
        (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv) := rfl

/-- Evaluation of `toPolyInY p` at `x` and `y` equals `MvPolynomial.eval ![x, y] p`. -/
theorem toPolyInY_eval (p : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    ((toPolyInY p).map (Polynomial.evalRingHom x)).eval y = MvPolynomial.eval ![x, y] p := by
  have hmap : toPolyInY p = Polynomial.map (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv
      (MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.rename (Equiv.swap 0 1) p)) := rfl
  rw [hmap, Polynomial.map_map]
  have hcomp : (Polynomial.evalRingHom x).comp
      ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv :
        MvPolynomial (Fin 1) ℂ →+* Polynomial ℂ) =
      MvPolynomial.eval (fun _ : Fin 1 ↦ x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [MvPolynomial.uniqueAlgEquiv]
    · intro i; fin_cases i; simp [MvPolynomial.uniqueAlgEquiv]
  rw [hcomp]
  have hcons : Fin.cons y (fun _ : Fin 1 ↦ x) = ![y, x] := by ext i; fin_cases i <;> rfl
  have h1 := MvPolynomial.eval_eq_eval_mv_eval' (s := fun _ : Fin 1 ↦ x) (y := y)
    (f := MvPolynomial.rename (Equiv.swap 0 1) p)
  rw [hcons] at h1
  rw [← h1, MvPolynomial.eval_rename]
  have hfun : ![y, x] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [hfun]

/-- Nonzero bivariate polynomials map to nonzero univariate polynomials in `Y`. -/
lemma toPolyInY_ne_zero {p : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0) :
    toPolyInY p ≠ 0 := fun h0 ↦ hp (toPolyInY.injective (by simpa using h0))

/-- Leading-term lower bound for a nonzero complex polynomial along large positive reals. -/
private lemma exists_real_le_norm_poly_eval (f : Polynomial ℂ) (hf : f ≠ 0) :
    ∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x → ‖f.leadingCoeff‖ / 2 ≤ ‖f.eval (x : ℂ)‖ := by
  set k := f.natDegree
  set lc := f.leadingCoeff
  have hlc : 0 < ‖lc‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)
  let tailSum : ℝ := ∑ r ∈ Finset.range k, ‖f.coeff r‖
  refine ⟨max 2 (2 * tailSum / ‖lc‖ + 1), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := by linarith [le_max_left 2 (2 * tailSum / ‖lc‖ + 1)]
  have hx2 : 2 * tailSum / ‖lc‖ + 1 ≤ x := (le_max_right _ _).trans hx
  by_cases hk0 : k = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hk0, Polynomial.eval_C]
    have : f.coeff 0 = lc := by simp [lc, Polynomial.leadingCoeff, k, hk0]
    rw [this]; linarith
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hsplit : f.eval (x : ℂ) =
      lc * ((x : ℂ) ^ k) + ∑ r ∈ Finset.range k, f.coeff r * ((x : ℂ) ^ r) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]; rfl
  rw [hsplit]
  have htail : ‖∑ r ∈ Finset.range k, f.coeff r * ((x : ℂ) ^ r)‖ ≤ tailSum * x ^ (k - 1) := by
    calc _ ≤ ∑ r ∈ Finset.range k, ‖f.coeff r‖ * x ^ r := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ ∑ r ∈ Finset.range k, ‖f.coeff r‖ * x ^ (k - 1) :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hr))) (norm_nonneg _)
      _ = tailSum * x ^ (k - 1) := (Finset.sum_mul _ _ _).symm
  have hmain : ‖lc * ((x : ℂ) ^ k)‖ = ‖lc‖ * x ^ k := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hpow : x ^ k = x ^ (k - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hk_pos]
  have hrev := norm_sub_norm_le (lc * ((x : ℂ) ^ k))
    (-(∑ r ∈ Finset.range k, f.coeff r * ((x : ℂ) ^ r)))
  rw [sub_neg_eq_add, norm_neg, hmain, hpow] at hrev
  have hts : 0 ≤ tailSum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hgt : 2 * tailSum < ‖lc‖ * x := by
    have hlt : 2 * tailSum / ‖lc‖ < x := by linarith
    have h1 := (div_lt_iff₀ hlc).mp hlt
    linarith
  have hpow_ge : 1 ≤ x ^ (k - 1) := one_le_pow₀ hx1
  nlinarith

/-- Super-polynomial growth of `Real.Gamma` along the positive real axis: for any $M \in \mathbb{N}$
and $C > 0$, there exists $X_0 \ge 2$ such that $C x^M < \Gamma(x)$ for all real $x \ge X_0$. -/
private lemma exists_poly_lt_real_Gamma (M : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → C * x ^ M < Real.Gamma x := by
  have hlim : Tendsto (fun n : ℕ ↦ (3 * (n : ℝ)) ^ M / (Nat.factorial n : ℝ)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ M / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt M (by norm_num : (1 : ℝ) < 2)
    have hmul :
        Tendsto (fun n : ℕ ↦ 2 * (3 : ℝ) ^ M * ((n : ℝ) ^ M / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * (3 : ℝ) ^ M)).mul hbase
    refine squeeze_zero_norm' ?_ hmul
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnat2 : 2 ^ (n - 1) ≤ Nat.factorial n := by
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ k =>
          have h1 : 2 ^ k ≤ Nat.factorial (k + 1) := ih (Nat.succ_pos k)
          have hsub : k + 1 + 1 - 1 = k + 1 := by omega
          rw [hsub, Nat.factorial_succ, pow_succ]
          calc 2 ^ k * 2 ≤ Nat.factorial (k + 1) * 2 := Nat.mul_le_mul_right 2 h1
            _ = 2 * Nat.factorial (k + 1) := Nat.mul_comm _ _
            _ ≤ (k + 2) * Nat.factorial (k + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2r : (2 : ℝ) ^ n ≤ 2 * (Nat.factorial n : ℝ) := by
      have hpow2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
      have hcast : (2 : ℝ) ^ (n - 1) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast hnat2
      linarith
    have hdiv : (1 : ℝ) / (Nat.factorial n : ℝ) ≤ 2 / (2 : ℝ) ^ n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [mul_pow]
    calc (3 : ℝ) ^ M * (n : ℝ) ^ M / (Nat.factorial n : ℝ)
      _ = (3 : ℝ) ^ M * (n : ℝ) ^ M * (1 / (Nat.factorial n : ℝ)) := by ring
      _ ≤ (3 : ℝ) ^ M * (n : ℝ) ^ M * (2 / (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * (3 : ℝ) ^ M * ((n : ℝ) ^ M / (2 : ℝ) ^ n) := by ring
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (1 / C) (by positivity)
  refine ⟨max ((N + 2 : ℕ) : ℝ) 2, le_max_right _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hxN : ((N + 2 : ℕ) : ℝ) ≤ x := (le_max_left _ _).trans hx
  let k : ℕ := ⌊x⌋₊
  have hk_ge : N + 2 ≤ k := Nat.le_floor hxN
  let n : ℕ := k - 1
  have hdist := hN n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have h1 : (3 * (n : ℝ)) ^ M < (1 / C) * (Nat.factorial n : ℝ) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial n : ℝ))).mp hdist
  have h2 : C * (3 * (n : ℝ)) ^ M < (Nat.factorial n : ℝ) := by
    have := mul_lt_mul_of_pos_left h1 hC
    rwa [← mul_assoc, mul_one_div_cancel hC.ne', one_mul] at this
  have hxk : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hkx : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hkn : (k : ℝ) = (n : ℝ) + 1 := by
    have : k = n + 1 := by omega
    rw [this]; push_cast; rfl
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hGamma_ge : (Nat.factorial n : ℝ) ≤ Real.Gamma x := by
    have hGn := Real.Gamma_nat_eq_factorial n
    have h2le : (2 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hle_x : (n : ℝ) + 1 ≤ x := by linarith
    rw [← hGn]
    exact Real.Gamma_strictMonoOn_Ici.monotoneOn h2le hx2 hle_x
  calc C * x ^ M
    _ ≤ C * (3 * (n : ℝ)) ^ M :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) M) hC.le
    _ < (Nat.factorial n : ℝ) := h2
    _ ≤ Real.Gamma x := hGamma_ge

/-- For any nonzero $p \in \mathbb{C}[X, Y]$, $p(x, \Gamma(x)) \neq 0$ for all large real $x$. -/
private lemma eventually_eval_Gamma_ne_zero_real {p : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      MvPolynomial.eval ![(x : ℂ), Complex.Gamma (x : ℂ)] p ≠ 0 := by
  let Q := toPolyInY p
  have hQ0 : Q ≠ 0 := toPolyInY_ne_zero hp
  set d := Q.natDegree
  have hQd_ne : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  obtain ⟨X₁, hX₁_ge2, hlead_lb⟩ := exists_real_le_norm_poly_eval (Q.coeff d) hQd_ne
  set lc := (Q.coeff d).leadingCoeff
  have hlc : 0 < ‖lc‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQd_ne)
  by_cases hd0 : d = 0
  · refine ⟨X₁, by linarith, fun x hx hev ↦ ?_⟩
    rw [← toPolyInY_eval p (x : ℂ) (Complex.Gamma (x : ℂ))] at hev
    have hdeg0 : (Q.map (Polynomial.evalRingHom (x : ℂ))).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (hd0 ▸ Polynomial.natDegree_map_le)
    rw [Polynomial.eval_eq_sum_range, hdeg0, Finset.range_one, Finset.sum_singleton, pow_zero,
      mul_one, Polynomial.coeff_map, Polynomial.coe_evalRingHom] at hev
    have hlb := hlead_lb x hx
    rw [hd0] at hlb
    have hev' : (Q.coeff 0).eval (x : ℂ) = 0 := hev
    rw [hev', norm_zero] at hlb
    linarith
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  let M : ℕ := (Finset.range d).sup (fun j ↦ (Q.coeff j).natDegree)
  let Ctot : ℝ := (∑ j ∈ Finset.range d,
    ∑ r ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff r‖) + 1
  have hCtot_pos : 0 < Ctot := by
    have : 0 ≤ ∑ j ∈ Finset.range d,
        ∑ r ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff r‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  obtain ⟨X₂, hX₂_ge, hX₂⟩ := exists_poly_lt_real_Gamma M (C := Ctot / (‖lc‖ / 2)) (by positivity)
  refine ⟨max X₁ X₂, by linarith [le_max_left X₁ X₂], fun x hx hev ↦ ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : X₂ ≤ x := (le_max_right _ _).trans hx
  have hx_ge2 : 2 ≤ x := hX₂_ge.trans hx2
  rw [← toPolyInY_eval p (x : ℂ) (Complex.Gamma (x : ℂ)),
    Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le Polynomial.natDegree_map_le),
    Finset.sum_range_succ] at hev
  have hG_real : Complex.Gamma (x : ℂ) = (Real.Gamma x : ℂ) := Complex.Gamma_ofReal x
  have hG_ge1 : (1 : ℝ) ≤ Real.Gamma x := by
    have h1 : (1 : ℝ) = Real.Gamma 2 := by
      have hG := Real.Gamma_nat_eq_factorial 1
      have h2 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [Nat.cast_one, h2, Nat.factorial_one, Nat.cast_one] at hG
      exact hG.symm
    rw [h1]; exact Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp) hx_ge2 hx_ge2
  have hG_norm : ‖Complex.Gamma (x : ℂ)‖ = Real.Gamma x := by
    rw [hG_real, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hnorm_eq : ‖(Q.coeff d).eval (x : ℂ)‖ * (Real.Gamma x) ^ d =
      ‖∑ j ∈ Finset.range d, (Q.coeff j).eval (x : ℂ) * (Complex.Gamma (x : ℂ)) ^ j‖ := by
    have h := congrArg norm (eq_neg_of_add_eq_zero_right hev)
    simpa [Q, Polynomial.coeff_map, norm_mul, norm_pow, hG_norm] using h
  have hrhs_le : ‖∑ j ∈ Finset.range d, (Q.coeff j).eval (x : ℂ) * (Complex.Gamma (x : ℂ)) ^ j‖ ≤
      Ctot * x ^ M * (Real.Gamma x) ^ (d - 1) := by
    calc _ ≤ ∑ j ∈ Finset.range d, ‖(Q.coeff j).eval (x : ℂ)‖ * (Real.Gamma x) ^ j := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [norm_mul, norm_pow, hG_norm]
      _ ≤ ∑ j ∈ Finset.range d,
          ((∑ r ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff r‖) * x ^ M) *
            (Real.Gamma x) ^ (d - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul ?_
            (pow_le_pow_right₀ hG_ge1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))
            (by positivity) (by positivity)
          rw [Polynomial.eval_eq_sum_range]
          calc _ ≤ ∑ r ∈ Finset.range ((Q.coeff j).natDegree + 1),
                ‖(Q.coeff j).coeff r‖ * x ^ r := by
                refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
                rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
            _ ≤ ∑ r ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff r‖ * x ^ M :=
                Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ (by linarith)
                    ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans
                      (Finset.le_sup (f := fun j ↦ (Q.coeff j).natDegree) hj)))
                  (norm_nonneg _)
            _ = _ := (Finset.sum_mul _ _ _).symm
      _ = (∑ j ∈ Finset.range d,
            ∑ r ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff r‖) *
            x ^ M * (Real.Gamma x) ^ (d - 1) := by rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ Ctot * x ^ M * (Real.Gamma x) ^ (d - 1) := by
          have : (∑ j ∈ Finset.range d,
              ∑ r ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff r‖) ≤ Ctot := by
            dsimp only [Ctot]; linarith
          gcongr
  have hGamma_gt : Ctot * x ^ M < (‖lc‖ / 2) * Real.Gamma x := by
    have h1 := mul_lt_mul_of_pos_left (hX₂ x hx2) (by positivity : 0 < ‖lc‖ / 2)
    have h2 : (‖lc‖ / 2) * (Ctot / (‖lc‖ / 2) * x ^ M) = Ctot * x ^ M := by field_simp
    linarith
  have hlhs_ge : (‖lc‖ / 2) * (Real.Gamma x) ^ d ≤
      ‖(Q.coeff d).eval (x : ℂ)‖ * (Real.Gamma x) ^ d := by
    gcongr; exact hlead_lb x hx1
  have hpow_d : (Real.Gamma x) ^ d = Real.Gamma x * (Real.Gamma x) ^ (d - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd_pos]
  have hpos_pow : 0 < (Real.Gamma x) ^ (d - 1) := by positivity
  rw [hpow_d] at hlhs_ge hnorm_eq
  nlinarith

/-- For every nonzero bivariate polynomial $p \in \mathbb{C}[X, Y]$, the set of positive real
solutions $\{x \in \mathbb{R} \mid 0 < x \land p(x, \Gamma(x)) = 0\}$ is finite. -/
theorem finite_pos_real_zeros_Gamma {p : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0) :
    {x : ℝ | 0 < x ∧ MvPolynomial.eval ![(x : ℂ), (Real.Gamma x : ℂ)] p = 0}.Finite := by
  obtain ⟨X₀, hX₀_ge1, hX₀⟩ := eventually_eval_Gamma_ne_zero_real hp
  let Q := toPolyInY p
  set d := Q.natDegree
  let U : Set ℂ := {z : ℂ | -1 < z.re}
  let g : ℂ → ℂ := fun z ↦
    ∑ j ∈ Finset.range (d + 1), (Q.coeff j).eval z * z ^ (d - j) * (Complex.Gamma (z + 1)) ^ j
  have hU_preconn : IsPreconnected U := Convex.isPreconnected fun z hz w hw a b ha hb hab ↦ by
    have hz' : -1 < z.re := hz
    have hw' : -1 < w.re := hw
    change -1 < (a • z + b • w).re
    simp only [add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have h1 : a * (-1) ≤ a * z.re := mul_le_mul_of_nonneg_left hz'.le ha
    have h2 : b * (-1) ≤ b * w.re := mul_le_mul_of_nonneg_left hw'.le hb
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1s : a * (-1) < a * z.re := mul_lt_mul_of_pos_left hz' ha_pos
      linarith
  have hg_an : AnalyticOnNhd ℂ g U := fun z hz ↦ by
    have hG1 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + 1)) z := by
      refine (Complex.analyticAt_Gamma fun m hm ↦ ?_).comp (analyticAt_id.add analyticAt_const)
      have hre := congrArg Complex.re hm
      simp only [add_re, one_re, neg_re, natCast_re] at hre
      have hz' : -1 < z.re := hz
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hsum := Finset.analyticAt_sum (Finset.range (d + 1)) fun j _ ↦
      (((AnalyticOnNhd.eval_polynomial (Q.coeff j) z (Set.mem_univ z)).mul
        (analyticAt_id.pow (d - j))).mul (hG1.pow j))
    exact hsum.congr (Filter.Eventually.of_forall fun w ↦ by
      simp [g, Finset.sum_apply])
  have hg_eq : ∀ z : ℂ, z ≠ 0 → g z = z ^ d * MvPolynomial.eval ![z, Complex.Gamma z] p := by
    intro z hz0
    rw [← toPolyInY_eval p z (Complex.Gamma z),
      Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le Polynomial.natDegree_map_le),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Complex.Gamma_add_one z hz0, mul_pow]
    have hpow : z ^ (d - j) * z ^ j = z ^ d := by rw [← pow_add, Nat.sub_add_cancel hjd]
    calc (Q.coeff j).eval z * z ^ (d - j) * (z ^ j * Complex.Gamma z ^ j)
      _ = (Q.coeff j).eval z * (z ^ (d - j) * z ^ j) * Complex.Gamma z ^ j := by ring
      _ = z ^ d * ((Q.coeff j).eval z * Complex.Gamma z ^ j) := by rw [hpow]; ring
  have hX₀_mem : (X₀ : ℂ) ∈ U := by simp only [U, Set.mem_ofPred_eq, ofReal_re]; linarith
  have hg_X₀_ne : g (X₀ : ℂ) ≠ 0 := by
    have hne0 : (X₀ : ℂ) ≠ 0 := by exact_mod_cast (show X₀ ≠ 0 by linarith)
    rw [hg_eq (X₀ : ℂ) hne0]
    exact mul_ne_zero (pow_ne_zero d hne0) (hX₀ X₀ le_rfl)
  let K : Set ℂ := ((↑) : ℝ → ℂ) '' Icc 0 X₀
  have hK_fin : {z ∈ K | g z = 0}.Finite :=
    hg_an.finite_setOf_mem_and_eq_zero_of_isCompact hU_preconn hX₀_mem hg_X₀_ne
      (isCompact_Icc.image continuous_ofReal)
      (fun _ ⟨x, hx, h⟩ ↦ by subst h; simp only [U, Set.mem_ofPred_eq, ofReal_re]; linarith [hx.1])
  refine Set.Finite.of_finite_image (f := ((↑) : ℝ → ℂ)) (hK_fin.subset ?_)
    Complex.ofReal_injective.injOn
  rintro _ ⟨x, ⟨hxpos, hpx⟩, rfl⟩
  have hx_le : x ≤ X₀ := by
    by_contra hlt; push Not at hlt
    have hne := hX₀ x hlt.le
    rw [Complex.Gamma_ofReal] at hne
    exact hne hpx
  refine ⟨⟨x, ⟨hxpos.le, hx_le⟩, rfl⟩, ?_⟩
  rw [hg_eq (x : ℂ) (by exact_mod_cast hxpos.ne'), Complex.Gamma_ofReal, hpx, mul_zero]

/-- For every proper affine algebraic subvariety $V \subsetneq \mathbb{C}^2$, the set
$\{x \in \mathbb{R} \mid 0 < x \land (x, \Gamma(x)) \in V\}$ is finite. -/
theorem finite_pos_real_inter_Gamma_of_proper_variety {V : Set (Fin 2 → ℂ)}
    (hV_closed : (MvPolynomial.zariskiClosure ℂ).IsClosed V) (hV_prop : V ⊂ Set.univ) :
    {x : ℝ | 0 < x ∧ (![(x : ℂ), (Real.Gamma x : ℂ)] : Fin 2 → ℂ) ∈ V}.Finite := by
  have hvan_ne : MvPolynomial.vanishingIdeal ℂ V ≠ ⊥ := fun hbot ↦
    hV_prop.ne (by
      rw [← hV_closed.closure_eq, MvPolynomial.zariskiClosure_apply, hbot,
        MvPolynomial.zeroLocus_bot, Set.top_eq_univ])
  obtain ⟨p, hp_mem, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hvan_ne
  exact (finite_pos_real_zeros_Gamma hp_ne).subset fun x hx ↦
    ⟨hx.1, by simpa [MvPolynomial.aeval_eq_eval] using hp_mem _ hx.2⟩

end RealAxisFiniteness

/-! ### Part 2: Algebraic Cauchy Root Bounds and Corollaries 2.3–2.4 -/

section AlgebraicGammaLimits

private lemma exists_le_norm_poly_eval_complex (f : Polynomial ℂ) (hf : f ≠ 0) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖f.leadingCoeff‖ / 2 ≤ ‖f.eval z‖ := by
  set k := f.natDegree
  set lc := f.leadingCoeff
  have hlc : 0 < ‖lc‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)
  let tailSum : ℝ := ∑ r ∈ Finset.range k, ‖f.coeff r‖
  refine ⟨max 1 (2 * tailSum / ‖lc‖ + 1), le_max_left _ _, fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hz2 : 2 * tailSum / ‖lc‖ + 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
  by_cases hk0 : k = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hk0, Polynomial.eval_C]
    have : f.coeff 0 = lc := by simp [lc, Polynomial.leadingCoeff, k, hk0]
    rw [this]; linarith
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hsplit : f.eval z = lc * z ^ k + ∑ r ∈ Finset.range k, f.coeff r * z ^ r := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]; rfl
  rw [hsplit]
  have htail : ‖∑ r ∈ Finset.range k, f.coeff r * z ^ r‖ ≤ tailSum * ‖z‖ ^ (k - 1) := by
    calc _ ≤ ∑ r ∈ Finset.range k, ‖f.coeff r‖ * ‖z‖ ^ r := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
          rw [norm_mul, norm_pow]
      _ ≤ ∑ r ∈ Finset.range k, ‖f.coeff r‖ * ‖z‖ ^ (k - 1) :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hr))) (norm_nonneg _)
      _ = tailSum * ‖z‖ ^ (k - 1) := (Finset.sum_mul _ _ _).symm
  have hmain : ‖lc * z ^ k‖ = ‖lc‖ * ‖z‖ ^ k := by rw [norm_mul, norm_pow]
  have hpow : ‖z‖ ^ k = ‖z‖ ^ (k - 1) * ‖z‖ := by rw [← pow_succ, Nat.sub_add_cancel hk_pos]
  have hrev := norm_sub_norm_le (lc * z ^ k) (-(∑ r ∈ Finset.range k, f.coeff r * z ^ r))
  rw [sub_neg_eq_add, norm_neg, hmain, hpow] at hrev
  have hts : 0 ≤ tailSum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hgt : 2 * tailSum < ‖lc‖ * ‖z‖ := by
    have hlt : 2 * tailSum / ‖lc‖ < ‖z‖ := by linarith
    have h1 := (div_lt_iff₀ hlc).mp hlt
    linarith
  have hpow_ge : 1 ≤ ‖z‖ ^ (k - 1) := one_le_pow₀ hz1
  nlinarith

private lemma norm_poly_eval_le_complex (f : Polynomial ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖f.eval z‖ ≤ (∑ r ∈ Finset.range (f.natDegree + 1), ‖f.coeff r‖) * ‖z‖ ^ f.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  calc _ ≤ ∑ r ∈ Finset.range (f.natDegree + 1), ‖f.coeff r‖ * ‖z‖ ^ r := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
        rw [norm_mul, norm_pow]
    _ ≤ ∑ r ∈ Finset.range (f.natDegree + 1), ‖f.coeff r‖ * ‖z‖ ^ f.natDegree :=
        Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hz (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

private lemma natDegree_toPolyInY_pos_of_degreeOf_ne_zero {p : MvPolynomial (Fin 2) ℂ}
    (hY : p.degreeOf 1 ≠ 0) : 0 < (toPolyInY p).natDegree := by
  by_contra h0; push Not at h0
  have hQeq : toPolyInY p = Polynomial.C ((toPolyInY p).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
  let q0 : MvPolynomial (Fin 2) ℂ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) ((toPolyInY p).coeff 0)
  have hp_eq : p = q0 := MvPolynomial.funext fun v ↦ by
    have h1 := toPolyInY_eval p (v 0) (v 1)
    have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    rw [hv] at h1
    rw [← h1, hQeq, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom]
    dsimp only [q0]; rw [← MvPolynomial.aeval_eq_eval]
    induction ((toPolyInY p).coeff 0) using Polynomial.induction_on' with
    | add a b ha hb => simp [ha, hb]
    | monomial n c => simp
  apply hY; rw [hp_eq]; dsimp only [q0]
  induction ((toPolyInY p).coeff 0) using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 1 _ _).trans (by simp [ha, hb]))
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    have hXn : ∀ m : ℕ, MvPolynomial.degreeOf 1
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ m) = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have hle := MvPolynomial.degreeOf_mul_le 1
          ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ k) (MvPolynomial.X 0)
        have hX0 : MvPolynomial.degreeOf 1
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) = 0 := by
          rw [MvPolynomial.degreeOf_X]; simp
        exact Nat.eq_zero_of_le_zero (hle.trans (by rw [ih, hX0]))
    have h1 := MvPolynomial.degreeOf_mul_le 1 (MvPolynomial.C c : MvPolynomial (Fin 2) ℂ)
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ n)
    have hC : MvPolynomial.degreeOf 1 (MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) = 0 := by simp
    change MvPolynomial.degreeOf 1 (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ n) = 0
    exact Nat.eq_zero_of_le_zero (h1.trans (by rw [hC, hXn n]))

private lemma coeff_zero_toPolyInY_ne_zero_of_not_dvd_X_one {p : MvPolynomial (Fin 2) ℂ}
    (hnotY : ¬ MvPolynomial.X 1 ∣ p) : (toPolyInY p).coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨R, hR⟩ := Polynomial.X_dvd_iff.mpr h0
  have heX1 : toPolyInY (MvPolynomial.X 1) = Polynomial.X := by
    simp [toPolyInY_def, MvPolynomial.finSuccEquiv_X_zero]
  apply hnotY
  refine ⟨toPolyInY.symm R, toPolyInY.injective ?_⟩
  rw [map_mul, heX1, RingEquiv.apply_symm_apply, hR]

/-- **Cauchy polynomial upper root bound** for bivariate algebraic equations `p(z, w) = 0`:
if `p ∈ ℂ[X, Y]` depends on `Y` (`p.degreeOf 1 ≠ 0`), then there exist `C > 0`, `M : ℕ`, and
`R₀ ≥ 1` such that every root `w` of `p(z, w) = 0` with `‖z‖ ≥ R₀` satisfies
`‖w‖ ≤ C * ‖z‖ ^ M`. -/
theorem exists_norm_le_of_eval_eq_zero {p : MvPolynomial (Fin 2) ℂ} (hY : p.degreeOf 1 ≠ 0) :
    ∃ (C : ℝ) (M : ℕ) (R₀ : ℝ), 0 < C ∧ 1 ≤ R₀ ∧
      ∀ z w : ℂ, R₀ ≤ ‖z‖ → MvPolynomial.eval ![z, w] p = 0 → ‖w‖ ≤ C * ‖z‖ ^ M := by
  let Q := toPolyInY p
  set d := Q.natDegree
  have hd_pos : 0 < d := natDegree_toPolyInY_pos_of_degreeOf_ne_zero hY
  have hQ0 : Q ≠ 0 := fun h0 ↦ by simp [d, h0] at hd_pos
  have hQd_ne : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  obtain ⟨R₁, hR₁_ge1, hlead_lb⟩ := exists_le_norm_poly_eval_complex (Q.coeff d) hQd_ne
  set lc := (Q.coeff d).leadingCoeff
  have hlc : 0 < ‖lc‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQd_ne)
  let M : ℕ := (Finset.range d).sup (fun j ↦ (Q.coeff j).natDegree)
  let Ctot : ℝ := (∑ j ∈ Finset.range d,
    ∑ r ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff r‖) + 1
  have hCtot_pos : 0 < Ctot := by
    have : 0 ≤ ∑ j ∈ Finset.range d,
        ∑ r ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff r‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let C : ℝ := max 1 (Ctot / (‖lc‖ / 2))
  refine ⟨C, M, R₁, lt_of_lt_of_le one_pos (le_max_left _ _), hR₁_ge1, fun z w hz hev ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := hR₁_ge1.trans hz
  by_cases hw1 : ‖w‖ ≤ 1
  · calc ‖w‖ ≤ 1 := hw1
      _ = 1 * 1 := (mul_one 1).symm
      _ ≤ C * ‖z‖ ^ M := mul_le_mul (le_max_left _ _) (one_le_pow₀ hz1) zero_le_one
          (le_trans zero_le_one (le_max_left _ _))
  push Not at hw1
  rw [← toPolyInY_eval p z w,
    Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le Polynomial.natDegree_map_le),
    Finset.sum_range_succ] at hev
  have hnorm_eq : ‖(Q.coeff d).eval z‖ * ‖w‖ ^ d =
      ‖∑ j ∈ Finset.range d, (Q.coeff j).eval z * w ^ j‖ := by
    have h := congrArg norm (eq_neg_of_add_eq_zero_right hev)
    simpa [Q, Polynomial.coeff_map, norm_mul, norm_pow] using h
  have hrhs_le : ‖∑ j ∈ Finset.range d, (Q.coeff j).eval z * w ^ j‖ ≤
      Ctot * ‖z‖ ^ M * ‖w‖ ^ (d - 1) := by
    calc _ ≤ ∑ j ∈ Finset.range d, ‖(Q.coeff j).eval z‖ * ‖w‖ ^ j := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ Finset.range d,
          ((∑ r ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff r‖) * ‖z‖ ^ M) *
            ‖w‖ ^ (d - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul ?_
            (pow_le_pow_right₀ hw1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))
            (by positivity) (by positivity)
          exact (norm_poly_eval_le_complex (Q.coeff j) hz1).trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hz1 (Finset.le_sup (f := fun j ↦ (Q.coeff j).natDegree) hj))
              (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      _ = (∑ j ∈ Finset.range d,
            ∑ r ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff r‖) *
            ‖z‖ ^ M * ‖w‖ ^ (d - 1) := by rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ Ctot * ‖z‖ ^ M * ‖w‖ ^ (d - 1) := by
          have : (∑ j ∈ Finset.range d,
              ∑ r ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff r‖) ≤ Ctot := by
            dsimp only [Ctot]; linarith
          gcongr
  have hlhs_ge : (‖lc‖ / 2) * ‖w‖ ^ d ≤ ‖(Q.coeff d).eval z‖ * ‖w‖ ^ d := by
    gcongr; exact hlead_lb z hz
  have hpow_d : ‖w‖ ^ d = ‖w‖ * ‖w‖ ^ (d - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd_pos]
  have hpos_pow : 0 < ‖w‖ ^ (d - 1) := pow_pos (by linarith) _
  rw [hpow_d] at hlhs_ge hnorm_eq
  have hkey : (‖lc‖ / 2) * ‖w‖ ≤ Ctot * ‖z‖ ^ M := by nlinarith
  have hdiv : ‖w‖ ≤ (Ctot / (‖lc‖ / 2)) * ‖z‖ ^ M := by
    have h := (le_div_iff₀' (by positivity : 0 < ‖lc‖ / 2)).mpr hkey
    linarith [show Ctot * ‖z‖ ^ M / (‖lc‖ / 2) = (Ctot / (‖lc‖ / 2)) * ‖z‖ ^ M by ring]
  exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Cauchy polynomial lower root bound** for bivariate algebraic equations `p(z, w) = 0`:
if `p ∈ ℂ[X, Y]` depends on `Y` (`p.degreeOf 1 ≠ 0`) and is not divisible by `Y`
(`¬ MvPolynomial.X 1 ∣ p`), then there exist `c > 0`, `M : ℕ`, and `R₀ ≥ 1` such that every root
`w` of `p(z, w) = 0` with `‖z‖ ≥ R₀` satisfies `c * ‖z‖ ^ (-(M : ℝ)) ≤ ‖w‖` (and hence `w ≠ 0`). -/
theorem exists_le_norm_of_eval_eq_zero {p : MvPolynomial (Fin 2) ℂ}
    (hY : p.degreeOf 1 ≠ 0) (hnotY : ¬ MvPolynomial.X 1 ∣ p) :
    ∃ (c : ℝ) (M : ℕ) (R₀ : ℝ), 0 < c ∧ 1 ≤ R₀ ∧
      ∀ z w : ℂ, R₀ ≤ ‖z‖ → MvPolynomial.eval ![z, w] p = 0 →
        c * ‖z‖ ^ (-(M : ℝ)) ≤ ‖w‖ := by
  let Q := toPolyInY p
  set d := Q.natDegree
  have hd_pos : 0 < d := natDegree_toPolyInY_pos_of_degreeOf_ne_zero hY
  have hQ0_ne : Q.coeff 0 ≠ 0 := coeff_zero_toPolyInY_ne_zero_of_not_dvd_X_one hnotY
  obtain ⟨R₁, hR₁_ge1, hc0_lb⟩ := exists_le_norm_poly_eval_complex (Q.coeff 0) hQ0_ne
  set lc₀ := (Q.coeff 0).leadingCoeff
  have hlc₀ : 0 < ‖lc₀‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ0_ne)
  let M : ℕ := (Finset.range d).sup (fun j ↦ (Q.coeff (j + 1)).natDegree)
  let Ctot : ℝ := (∑ j ∈ Finset.range d,
    ∑ r ∈ Finset.range ((Q.coeff (j + 1)).natDegree + 1), ‖(Q.coeff (j + 1)).coeff r‖) + 1
  have hCtot_pos : 0 < Ctot := by
    have : 0 ≤ ∑ j ∈ Finset.range d,
        ∑ r ∈ Finset.range ((Q.coeff (j + 1)).natDegree + 1), ‖(Q.coeff (j + 1)).coeff r‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let c : ℝ := min 1 ((‖lc₀‖ / 2) / Ctot)
  have hc_pos : 0 < c := lt_min one_pos (by positivity)
  refine ⟨c, M, R₁, hc_pos, hR₁_ge1, fun z w hz hev ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := hR₁_ge1.trans hz
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le one_pos hz1
  have hrpow_le1 : ‖z‖ ^ (-(M : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hz_pos.le, Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hz1)
  by_cases hw1 : 1 ≤ ‖w‖
  · calc c * ‖z‖ ^ (-(M : ℝ)) ≤ 1 * 1 :=
          mul_le_mul (min_le_left _ _) hrpow_le1 (Real.rpow_nonneg hz_pos.le _) zero_le_one
      _ = 1 := mul_one 1
      _ ≤ ‖w‖ := hw1
  push Not at hw1
  rw [← toPolyInY_eval p z w,
    Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le Polynomial.natDegree_map_le),
    Finset.sum_range_succ'] at hev
  have hnorm_eq : ‖(Q.coeff 0).eval z‖ =
      ‖∑ j ∈ Finset.range d, (Q.coeff (j + 1)).eval z * w ^ (j + 1)‖ := by
    have h := congrArg norm (eq_neg_of_add_eq_zero_right hev)
    simpa [Q, Polynomial.coeff_map, pow_zero, mul_one] using h
  have hrhs_le : ‖∑ j ∈ Finset.range d, (Q.coeff (j + 1)).eval z * w ^ (j + 1)‖ ≤
      ‖w‖ * (Ctot * ‖z‖ ^ M) := by
    calc _ ≤ ∑ j ∈ Finset.range d, ‖(Q.coeff (j + 1)).eval z‖ * ‖w‖ ^ (j + 1) := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ Finset.range d,
          ((∑ r ∈ Finset.range ((Q.coeff (j + 1)).natDegree + 1),
            ‖(Q.coeff (j + 1)).coeff r‖) * ‖z‖ ^ M) * ‖w‖ := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · exact (norm_poly_eval_le_complex (Q.coeff (j + 1)) hz1).trans
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hz1
                  (Finset.le_sup (f := fun j ↦ (Q.coeff (j + 1)).natDegree) hj))
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          · rw [pow_succ']
            exact mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ (norm_nonneg w) hw1.le)
      _ = (∑ j ∈ Finset.range d,
            ∑ r ∈ Finset.range ((Q.coeff (j + 1)).natDegree + 1),
              ‖(Q.coeff (j + 1)).coeff r‖) * ‖z‖ ^ M * ‖w‖ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ Ctot * ‖z‖ ^ M * ‖w‖ := by
          have : (∑ j ∈ Finset.range d,
              ∑ r ∈ Finset.range ((Q.coeff (j + 1)).natDegree + 1),
                ‖(Q.coeff (j + 1)).coeff r‖) ≤ Ctot := by
            dsimp only [Ctot]; linarith
          gcongr
      _ = ‖w‖ * (Ctot * ‖z‖ ^ M) := by ring
  have hkey : ‖lc₀‖ / 2 ≤ ‖w‖ * (Ctot * ‖z‖ ^ M) := (hc0_lb z hz).trans (hnorm_eq.symm ▸ hrhs_le)
  have hdiv : ((‖lc₀‖ / 2) / Ctot) * ‖z‖ ^ (-(M : ℝ)) ≤ ‖w‖ := by
    rw [Real.rpow_neg hz_pos.le, Real.rpow_natCast]
    have hpos : 0 < Ctot * ‖z‖ ^ M := by positivity
    have h1 := (div_le_iff₀ hpos).mpr hkey
    have heq : (‖lc₀‖ / 2) / (Ctot * ‖z‖ ^ M) = ((‖lc₀‖ / 2) / Ctot) * (‖z‖ ^ M)⁻¹ := by
      field_simp
    linarith
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hz_pos.le _)).trans hdiv

/-- **Vertical quotient limit for algebraic functions** (Corollary 2.3,
`\label{GammaLimitYtoInfty}`): for every nonzero algebraic function `A` satisfying a bivariate
polynomial relation `p(x + i y, A(x + i y)) = 0` (`p.degreeOf 1 ≠ 0`, `¬ MvPolynomial.X 1 ∣ p`)
for all sufficiently large `y`, and every fixed `x : ℝ`,
`lim_{y → +∞} Γ(x + i y) / A(x + i y) = 0`. -/
theorem tendsto_Gamma_div_alg_im_atTop {p : MvPolynomial (Fin 2) ℂ}
    (hY : p.degreeOf 1 ≠ 0) (hnotY : ¬ MvPolynomial.X 1 ∣ p)
    {A : ℂ → ℂ} (x : ℝ)
    (hA : ∀ᶠ y : ℝ in atTop,
      MvPolynomial.eval ![(x : ℂ) + (y : ℂ) * I, A ((x : ℂ) + (y : ℂ) * I)] p = 0) :
    Tendsto (fun y : ℝ ↦ Complex.Gamma ((x : ℂ) + (y : ℂ) * I) / A ((x : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) := by
  obtain ⟨c, M, R₀, hc, _, hlb⟩ := exists_le_norm_of_eval_eq_zero hY hnotY
  refine Complex.tendsto_Gamma_div_im_atTop (c := c) (d := -(M : ℝ)) hc x ?_
  filter_upwards [hA, eventually_ge_atTop (max R₀ 0)] with y hAy hy
  have hy_nonneg : 0 ≤ y := (le_max_right _ _).trans hy
  have hnorm_ge : R₀ ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
    have him : y ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
      simpa [abs_of_nonneg hy_nonneg] using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
    exact ((le_max_left _ _).trans hy).trans him
  exact hlb _ _ hnorm_ge hAy

/-- **Horizontal quotient divergence for algebraic functions** (Corollary 2.4,
`\label{GammaLimitXtoInfty}`): for every nonzero algebraic function `A` satisfying a bivariate
polynomial relation `p(x + i y, A(x + i y)) = 0` (`p.degreeOf 1 ≠ 0`, `¬ MvPolynomial.X 1 ∣ p`)
for all sufficiently large `x`, and every fixed `y : ℝ`,
`lim_{x → +∞} ‖Γ(x + i y) / A(x + i y)‖ = +∞`. -/
theorem tendsto_norm_Gamma_div_alg_re_atTop {p : MvPolynomial (Fin 2) ℂ}
    (hY : p.degreeOf 1 ≠ 0) (hnotY : ¬ MvPolynomial.X 1 ∣ p)
    {A : ℂ → ℂ} (y : ℝ)
    (hA : ∀ᶠ x : ℝ in atTop,
      MvPolynomial.eval ![(x : ℂ) + (y : ℂ) * I, A ((x : ℂ) + (y : ℂ) * I)] p = 0) :
    Tendsto (fun x : ℝ ↦
      ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * I) / A ((x : ℂ) + (y : ℂ) * I)‖)
      atTop atTop := by
  obtain ⟨C, M₁, R₁, _, _, hub⟩ := exists_norm_le_of_eval_eq_zero hY
  obtain ⟨c, M₂, R₂, hc, hR₂, hlb⟩ := exists_le_norm_of_eval_eq_zero hY hnotY
  refine Complex.tendsto_norm_Gamma_div_re_atTop (C := C) (d := (M₁ : ℝ)) y ?_ ?_
  · filter_upwards [hA, eventually_ge_atTop (max R₁ 0)] with x hAx hx
    have hx_nonneg : 0 ≤ x := (le_max_right _ _).trans hx
    have hnorm_ge : R₁ ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
      have hre : x ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
        simpa [abs_of_nonneg hx_nonneg] using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * I)
      exact ((le_max_left _ _).trans hx).trans hre
    simpa [Real.rpow_natCast] using hub _ _ hnorm_ge hAx
  · filter_upwards [hA, eventually_ge_atTop (max R₂ 0)] with x hAx hx
    have hx_nonneg : 0 ≤ x := (le_max_right _ _).trans hx
    have hnorm_ge : R₂ ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
      have hre : x ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
        simpa [abs_of_nonneg hx_nonneg] using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * I)
      exact ((le_max_left _ _).trans hx).trans hre
    have hpos : 0 < ‖A ((x : ℂ) + (y : ℂ) * I)‖ :=
      lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (lt_of_lt_of_le (by linarith) hnorm_ge) _))
        (hlb _ _ hnorm_ge hAx)
    exact norm_pos_iff.mp hpos

end AlgebraicGammaLimits

end Papers.arxiv_2310_01658
