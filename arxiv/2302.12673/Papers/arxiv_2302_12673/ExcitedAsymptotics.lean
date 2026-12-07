module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Nagiyev, A. M. Jafarova, E. I.
   Jafarov, "The Wigner function of a semiconfined harmonic oscillator model with a
   position-dependent effective mass", arXiv:2302.12673, https://arxiv.org/abs/2302.12673v5, DOI:
   https://doi.org/10.1063/5.0160514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PolynomialDiffOp
public import Papers.arxiv_2302_12673.CanonicalOscillator
public import Papers.arxiv_2302_12673.GroundAsymptotics
public import Papers.arxiv_2302_12673.SemiconfinedExcitedWigner

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HermiteLimit

/-! # Excited-State Differential-Operator Representation and Continuum Limit

Differential-operator representation `(\ref{wfc-fd})` of the arbitrary `n`-th excited semiconfined
harmonic oscillator Wigner distribution in terms of generalized Laguerre momentum differential
operators acting on the ground-state Wigner distribution, together with the unconditional
large-semiconfinement (`a → ∞`) recovery `(\ref{wfn-lim})` of the canonical harmonic oscillator
Wigner distribution `W_{Nn}^g(p, x)` across all `n : ℕ` and `(g, p, x) ∈ ℝ³` via the
Laguerre-to-Hermite polynomial limit, from Section 4 of Nagiyev–Jafarova–Jafarov (*J. Math. Phys.*
**65** (2024), `arXiv:2302.12673v5`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_12673.semiconfinedDiffPolyPlus`,
  `Papers.arxiv_2302_12673.semiconfinedDiffPolyMinus`: complex polynomial symbols encoding
  `L_n^{(2 λ₀² a²)}(2 λ₀² g₀ a (x + a ± (i ħ / 2) ∂_p))`.
* `Papers.arxiv_2302_12673.semiconfinedWigner_eq_evalDiffOp`,
  `Papers.arxiv_2302_12673.semiconfinedWigner_zeroField_eq_evalDiffOp`: differential-operator
  representation `(\ref{wfc-fd})` for general external field `g : ℝ` and zero field `g = 0`.
* `Papers.arxiv_2302_12673.tendsto_semiconfinedWigner`,
  `Papers.arxiv_2302_12673.tendsto_semiconfinedWigner_zeroField`: unconditional continuum limit
  `lim_{a → ∞} W_n^g(p, x) = W_{Nn}^g(p, x)` (`(\ref{wfn-lim})`) for all `n : ℕ` and
  `g, p, x : ℝ`.
* `Papers.arxiv_2302_12673.semiconfinedWigner_unit_one_evalDiffOp`,
  `Papers.arxiv_2302_12673.tendsto_semiconfinedWigner_unit_one`: non-degenerate witnesses.

## Source correspondence

* `smn_amj_eij_wigner_jmp_v2.tex` (`arXiv:2302.12673v5`):
  - `\label{wfc-fd}` (lines 464–466): `semiconfinedDiffPolyPlus`, `semiconfinedDiffPolyMinus`,
    `semiconfinedWigner_eq_evalDiffOp`, `semiconfinedWigner_zeroField_eq_evalDiffOp`.
  - Laguerre-to-Hermite limit & `\label{wfn-lim}` (lines 468–478): `tendsto_semiconfinedWigner`,
    `tendsto_semiconfinedWigner_zeroField`.
-/

noncomputable section

namespace Papers.arxiv_2302_12673

open MeasureTheory Filter Topology PaperLib.Polynomial Polynomial

public section

/-! ### 1. Differential-Operator Representation of Excited Semiconfined Wigner Functions -/

/-- Complex polynomial symbol encoding
`L_n^{(2 λ₀² a²)}(2 λ₀² g₀ a (x + a + (i ħ / 2) ∂_p))` in `(\ref{wfc-fd})`. -/
def semiconfinedDiffPolyPlus (m₀ ω ħ a g x : ℝ) (n : ℕ) : ℂ[X] :=
  ((Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).map
    (algebraMap ℝ ℂ)).comp
    (C ((2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g : ℝ) : ℂ) *
      (C ((x + a : ℝ) : ℂ) + C (Complex.I * (ħ : ℂ) / 2) * X))

/-- Unfolding formula for `semiconfinedDiffPolyPlus`. -/
@[simp]
theorem semiconfinedDiffPolyPlus_def (m₀ ω ħ a g x : ℝ) (n : ℕ) :
    semiconfinedDiffPolyPlus m₀ ω ħ a g x n =
      ((Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).map
        (algebraMap ℝ ℂ)).comp
        (C ((2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g : ℝ) : ℂ) *
          (C ((x + a : ℝ) : ℂ) + C (Complex.I * (ħ : ℂ) / 2) * X)) := by rfl

/-- Complex polynomial symbol encoding
`L_n^{(2 λ₀² a²)}(2 λ₀² g₀ a (x + a - (i ħ / 2) ∂_p))` in `(\ref{wfc-fd})`. -/
def semiconfinedDiffPolyMinus (m₀ ω ħ a g x : ℝ) (n : ℕ) : ℂ[X] :=
  ((Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).map
    (algebraMap ℝ ℂ)).comp
    (C ((2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g : ℝ) : ℂ) *
      (C ((x + a : ℝ) : ℂ) - C (Complex.I * (ħ : ℂ) / 2) * X))

/-- Unfolding formula for `semiconfinedDiffPolyMinus`. -/
@[simp]
theorem semiconfinedDiffPolyMinus_def (m₀ ω ħ a g x : ℝ) (n : ℕ) :
    semiconfinedDiffPolyMinus m₀ ω ħ a g x n =
      ((Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).map
        (algebraMap ℝ ℂ)).comp
        (C ((2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g : ℝ) : ℂ) *
          (C ((x + a : ℝ) : ℂ) - C (Complex.I * (ħ : ℂ) / 2) * X)) := by rfl

private lemma iteratedDeriv_zero_fun (k : ℕ) (q : ℝ) :
    iteratedDeriv k (fun _ : ℝ ↦ (0 : ℂ)) q = 0 := by
  have h : iteratedDeriv k (fun _ : ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 := by
    induction k with
    | zero => rfl
    | succ m ih =>
      ext y
      rw [iteratedDeriv_succ, ih, deriv_const]
  exact congrFun h q

private lemma evalDiffOp_fun_zero (Q : ℂ[X]) (p : ℝ) :
    Polynomial.evalDiffOp Q (fun _ : ℝ ↦ (0 : ℂ)) p = 0 := by
  rw [Polynomial.evalDiffOp_def]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [iteratedDeriv_zero_fun, mul_zero]

private lemma I_mul_hbar_div_two_mul_neg_two_I_mul_div_hbar {ħ : ℝ} (hħ : ħ ≠ 0) (x a u : ℝ) :
    Complex.I * (ħ : ℂ) / 2 *
        ((-2 * Complex.I * ((x + a : ℝ) : ℂ) / (ħ : ℂ)) * (u : ℂ)) =
      ((x + a : ℝ) : ℂ) * (u : ℂ) := by
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  calc Complex.I * (ħ : ℂ) / 2 *
          ((-2 * Complex.I * ((x + a : ℝ) : ℂ) / (ħ : ℂ)) * (u : ℂ))
      = (-(Complex.I ^ 2)) * (2 / 2 : ℂ) * ((ħ : ℂ) / (ħ : ℂ)) *
          (((x + a : ℝ) : ℂ) * (u : ℂ)) := by ring
    _ = ((x + a : ℝ) : ℂ) * (u : ℂ) := by rw [Complex.I_sq, div_self hħc]; ring

private lemma eval_map_ofReal (P : ℝ[X]) (r : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((P.eval r : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

private lemma eval_semiconfinedDiffPolyPlus {m₀ ω ħ : ℝ} (hħ : ħ ≠ 0) (a g x : ℝ) (n : ℕ)
    (u : ℝ) :
    (semiconfinedDiffPolyPlus m₀ ω ħ a g x n).eval
        ((-2 * Complex.I * ((x + a : ℝ) : ℂ) / (ħ : ℂ)) * (u : ℂ)) =
      (((Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
        (2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
          (x + a) * (1 + u)) : ℝ) : ℂ) := by
  have harg : (C ((2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g : ℝ) : ℂ) *
      (C ((x + a : ℝ) : ℂ) + C (Complex.I * (ħ : ℂ) / 2) * X)).eval
      ((-2 * Complex.I * ((x + a : ℝ) : ℂ) / (ħ : ℂ)) * (u : ℂ)) =
      ((2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
        (x + a) * (1 + u) : ℝ) : ℂ) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    rw [I_mul_hbar_div_two_mul_neg_two_I_mul_div_hbar hħ x a u]
    push_cast
    ring
  rw [semiconfinedDiffPolyPlus_def, Polynomial.eval_comp, harg, eval_map_ofReal]

private lemma eval_semiconfinedDiffPolyMinus {m₀ ω ħ : ℝ} (hħ : ħ ≠ 0) (a g x : ℝ) (n : ℕ)
    (u : ℝ) :
    (semiconfinedDiffPolyMinus m₀ ω ħ a g x n).eval
        ((-2 * Complex.I * ((x + a : ℝ) : ℂ) / (ħ : ℂ)) * (u : ℂ)) =
      (((Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
        (2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
          (x + a) * (1 - u)) : ℝ) : ℂ) := by
  have harg : (C ((2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g : ℝ) : ℂ) *
      (C ((x + a : ℝ) : ℂ) - C (Complex.I * (ħ : ℂ) / 2) * X)).eval
      ((-2 * Complex.I * ((x + a : ℝ) : ℂ) / (ħ : ℂ)) * (u : ℂ)) =
      ((2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
        (x + a) * (1 - u) : ℝ) : ℂ) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    rw [I_mul_hbar_div_two_mul_neg_two_I_mul_div_hbar hħ x a u]
    push_cast
    ring
  rw [semiconfinedDiffPolyMinus_def, Polynomial.eval_comp, harg, eval_map_ofReal]

/-- Differential-operator representation `(\ref{wfc-fd})` of the arbitrary `n`-th excited
semiconfined harmonic oscillator Wigner distribution in terms of generalized Laguerre momentum
differential operators acting on the ground-state Wigner distribution `W_0^g(p, x)`. -/
theorem semiconfinedWigner_eq_evalDiffOp {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (ha : 0 < a) (g : ℝ) (n : ℕ) (p : ℝ) {x : ℝ} (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g n p x =
      (((n.factorial : ℝ) / (_root_.ascPochhammer ℝ n).eval
          (2 * semiconfinedNu m₀ ω ħ a + 1) : ℝ) : ℂ) *
        Polynomial.evalDiffOp (semiconfinedDiffPolyMinus m₀ ω ħ a g x n)
          (Polynomial.evalDiffOp (semiconfinedDiffPolyPlus m₀ ω ħ a g x n)
            (fun t : ℝ ↦ semiconfinedWigner m₀ ω ħ a g 0 t x)) p := by
  set ν := semiconfinedNu m₀ ω ħ a
  set s := semiconfinedScale m₀ ω ħ a
  set g₀ := semiconfinedFieldFactor m₀ ω a g
  have hν : 0 < ν := semiconfinedNu_pos hm₀ hω hħ ha
  have hs : 0 < s := semiconfinedScale_pos hm₀ hω hħ ha
  by_cases hg₀ : g₀ = 0
  · have hCn0 : semiconfinedFieldNorm m₀ ω ħ a g n = 0 := by
      rw [semiconfinedFieldNorm_def, show semiconfinedFieldFactor m₀ ω a g = g₀ from rfl, hg₀,
        Real.zero_rpow (by positivity), zero_mul]
    have hC00 : semiconfinedFieldNorm m₀ ω ħ a g 0 = 0 := by
      rw [semiconfinedFieldNorm_def, show semiconfinedFieldFactor m₀ ω a g = g₀ from rfl, hg₀,
        Real.zero_rpow (by positivity), zero_mul]
    rw [semiconfinedWigner_eq_intervalIntegral_t hm₀ hω hħ ha g n p hx, hCn0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      Complex.ofReal_zero]
    rw [← Polynomial.evalDiffOp_mul (contDiff_semiconfinedWigner_zero_p hm₀ hω hħ ha g x)]
    have hfn0 : (fun t : ℝ ↦ semiconfinedWigner m₀ ω ħ a g 0 t x) = fun _ ↦ 0 := by
      ext t
      rw [semiconfinedWigner_zero_eq_intervalIntegral hm₀ hω hħ ha g t hx, hC00]
      simp
    rw [hfn0, evalDiffOp_fun_zero, mul_zero]
  · rw [← Polynomial.evalDiffOp_mul (contDiff_semiconfinedWigner_zero_p hm₀ hω hħ ha g x)]
    let c : ℂ := -2 * Complex.I * ((x + a : ℝ) : ℂ) / (ħ : ℂ)
    let weight : ℝ → ℂ := fun u ↦ (((1 - u ^ 2) ^ ν : ℝ) : ℂ)
    have hweight_int : IntervalIntegrable weight volume (-1) 1 := by
      have hcont : Continuous weight := Complex.continuous_ofReal.comp
        ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hν.le)
      exact hcont.intervalIntegrable (-1) 1
    have hfn0 : (fun t : ℝ ↦ semiconfinedWigner m₀ ω ħ a g 0 t x) = fun t : ℝ ↦
        (((semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ) *
            (x + a) ^ (2 * ν + 1) * Real.exp (-2 * g₀ * s * (x + a)) : ℝ) : ℂ) *
          ∫ u in (-1 : ℝ)..1, Complex.exp (c * (u : ℂ) * (t : ℂ)) * weight u := by
      ext t
      rw [semiconfinedWigner_zero_eq_intervalIntegral hm₀ hω hħ ha g t hx]
      congr 1
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [c, weight]
      refine congrArg (· * (((1 - u ^ 2) ^ ν : ℝ) : ℂ)) (congrArg Complex.exp ?_)
      push_cast
      ring
    rw [hfn0, Polynomial.evalDiffOp_const_mul,
      Polynomial.evalDiffOp_intervalIntegral_cexp _ c hweight_int p,
      semiconfinedWigner_eq_intervalIntegral_t hm₀ hω hħ ha g n p hx]
    have hG_rat : Real.Gamma ((n : ℝ) + 2 * ν + 1) / Real.Gamma (2 * ν + 1) =
        (_root_.ascPochhammer ℝ n).eval (2 * ν + 1) := by
      rw [show (n : ℝ) + 2 * ν + 1 = (2 * ν + 1) + (n : ℝ) by ring]
      exact Real.Gamma_add_nat_div_Gamma_eq (2 * ν + 1) fun k _ ↦ by
        linarith [k.cast_nonneg (α := ℝ)]
    have hG1_ne : Real.Gamma (2 * ν + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG2_ne : Real.Gamma ((n : ℝ) + 2 * ν + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hC_rel : (semiconfinedFieldNorm m₀ ω ħ a g n) ^ 2 =
        ((n.factorial : ℝ) / (_root_.ascPochhammer ℝ n).eval (2 * ν + 1)) *
          (semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 := by
      rw [sq_semiconfinedFieldNorm hm₀ hω hħ ha g n, sq_semiconfinedFieldNorm hm₀ hω hħ ha g 0]
      simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add]
      change (2 * s * g₀) ^ (2 * ν + 1) * ((n.factorial : ℝ) / Real.Gamma ((n : ℝ) + 2 * ν + 1)) =
        ((n.factorial : ℝ) / (_root_.ascPochhammer ℝ n).eval (2 * ν + 1)) *
          ((2 * s * g₀) ^ (2 * ν + 1) * (1 / Real.Gamma (2 * ν + 1)))
      rw [← hG_rat]
      field_simp [hG1_ne, hG2_ne]
    rw [← mul_assoc, ← Complex.ofReal_mul, show
      ((n.factorial : ℝ) / (_root_.ascPochhammer ℝ n).eval (2 * ν + 1)) *
          ((semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ) *
            (x + a) ^ (2 * ν + 1) * Real.exp (-2 * g₀ * s * (x + a))) =
        (semiconfinedFieldNorm m₀ ω ħ a g n) ^ 2 / (Real.pi * ħ) *
          (x + a) ^ (2 * ν + 1) * Real.exp (-2 * g₀ * s * (x + a)) by
      rw [hC_rel]; ring]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [c, weight, ν, s, g₀]
    rw [Polynomial.eval_mul, eval_semiconfinedDiffPolyMinus hħ.ne' a g x n u,
      eval_semiconfinedDiffPolyPlus hħ.ne' a g x n u]
    push_cast
    ring_nf

/-- Zero-field (`g = 0`, `g₀ = 1`) differential-operator representation of `W_n^0(p, x)`. -/
theorem semiconfinedWigner_zeroField_eq_evalDiffOp {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hħ : 0 < ħ) (ha : 0 < a) (n : ℕ) (p : ℝ) {x : ℝ} (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a 0 n p x =
      (((n.factorial : ℝ) / (_root_.ascPochhammer ℝ n).eval
          (2 * semiconfinedNu m₀ ω ħ a + 1) : ℝ) : ℂ) *
        Polynomial.evalDiffOp (semiconfinedDiffPolyMinus m₀ ω ħ a 0 x n)
          (Polynomial.evalDiffOp (semiconfinedDiffPolyPlus m₀ ω ħ a 0 x n)
            (fun t : ℝ ↦ semiconfinedWigner m₀ ω ħ a 0 0 t x)) p :=
  semiconfinedWigner_eq_evalDiffOp hm₀ hω hħ ha 0 n p hx

/-! ### 2. Unconditional Continuum Limit for Arbitrary Excited States (`(\ref{wfn-lim})`) -/

private lemma tendsto_semiconfinedNu_atTop {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) : Tendsto (fun a : ℝ ↦ semiconfinedNu m₀ ω ħ a) atTop atTop := by
  simp only [semiconfinedNu_def, ← sq_oscillatorScale hm₀ hω hħ]
  exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
    (sq_pos_of_pos (oscillatorScale_pos hm₀ hω hħ))

private lemma tendsto_fieldFactor_one (m₀ ω g : ℝ) :
    Tendsto (fun a : ℝ ↦ semiconfinedFieldFactor m₀ ω a g) atTop (𝓝 1) := by
  have h1 : Tendsto (fun a : ℝ ↦ 1 + 2 * (g / (m₀ * ω ^ 2)) / a) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := 2 * (g / (m₀ * ω ^ 2)))).div_atTop tendsto_id)
  simpa [Function.comp_def, semiconfinedFieldFactor_def] using
    (Real.continuous_sqrt.tendsto 1).comp h1

private lemma tendsto_mul_fieldFactor_sub_one (m₀ ω g : ℝ) :
    Tendsto (fun a : ℝ ↦ a * (semiconfinedFieldFactor m₀ ω a g - 1))
      atTop (𝓝 (fieldShift m₀ ω g)) := by
  set x₀ := fieldShift m₀ ω g
  have hg₀ := tendsto_fieldFactor_one m₀ ω g
  have hdiv : Tendsto (fun a : ℝ ↦ 2 * x₀ / (semiconfinedFieldFactor m₀ ω a g + 1))
      atTop (𝓝 (2 * x₀ / (1 + 1))) :=
    (tendsto_const_nhds (x := 2 * x₀)).div (hg₀.add (tendsto_const_nhds (x := (1 : ℝ))))
      (by norm_num)
  have hq : Tendsto (fun a : ℝ ↦ 2 * x₀ / (semiconfinedFieldFactor m₀ ω a g + 1))
      atTop (𝓝 x₀) := by
    simpa [show 2 * x₀ / (1 + 1) = x₀ by ring] using hdiv
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-2 * x₀))] with a ha
  have ha0 : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
  have hrad : 0 < 1 + 2 * x₀ / a := by
    have h2 : -2 * x₀ < a := lt_of_le_of_lt (le_max_right _ _) ha
    rw [← mul_pos_iff_of_pos_left ha0]
    linarith [show a * (1 + 2 * x₀ / a) = a + 2 * x₀ by field_simp [ha0.ne']]
  have hsqrt : semiconfinedFieldFactor m₀ ω a g ^ 2 = 1 + 2 * x₀ / a := by
    rw [semiconfinedFieldFactor_def, ← fieldShift_def, Real.sq_sqrt hrad.le]
  have hden : 0 < semiconfinedFieldFactor m₀ ω a g + 1 := by
    rw [semiconfinedFieldFactor_def]; positivity
  rw [div_eq_iff hden.ne', eq_comm]
  calc a * (semiconfinedFieldFactor m₀ ω a g - 1) * (semiconfinedFieldFactor m₀ ω a g + 1)
      = a * (semiconfinedFieldFactor m₀ ω a g ^ 2 - 1) := by ring
    _ = a * (2 * x₀ / a) := by rw [hsqrt]; ring
    _ = 2 * x₀ := by field_simp [ha0.ne']

private lemma ascPochhammer_eval_pos_of_pos (k : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < (_root_.ascPochhammer ℝ k).eval t := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [_root_.ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    exact mul_pos ih (by positivity)

private lemma tendsto_pow_div_ascPochhammer (n : ℕ) {α : ℝ → ℝ}
    (hα : Tendsto α atTop atTop) :
    Tendsto (fun a : ℝ ↦ α a ^ n / (_root_.ascPochhammer ℝ n).eval (α a + 1))
      atTop (𝓝 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hlin : Tendsto (fun a : ℝ ↦ α a / (α a + ((k : ℝ) + 1))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun a : ℝ ↦ (1 + ((k : ℝ) + 1) / α a)⁻¹) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := ((k : ℝ) + 1))).div_atTop hα)).inv₀ (by norm_num)
      refine h1.congr' <| (hα.eventually (eventually_gt_atTop 0)).mono fun a ha ↦ ?_
      have hden : α a + ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [ha.ne', hden]
    have hmul : Tendsto (fun a : ℝ ↦
        (α a ^ k / (_root_.ascPochhammer ℝ k).eval (α a + 1)) *
          (α a / (α a + ((k : ℝ) + 1)))) atTop (𝓝 1) := by
      simpa using ih.mul hlin
    refine hmul.congr' <| (hα.eventually (eventually_gt_atTop 0)).mono fun a ha ↦ ?_
    dsimp only
    rw [_root_.ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, pow_succ]
    have hpk : (_root_.ascPochhammer ℝ k).eval (α a + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos k (by positivity)).ne'
    have hden : α a + 1 + (k : ℝ) ≠ 0 := by positivity
    field_simp [hpk, hden]
    ring

private lemma natDegree_genLaguerre_le (α : ℝ) (n : ℕ) :
    (Polynomial.genLaguerre ℝ α n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hi ↦
    Polynomial.coeff_genLaguerre_of_lt (K := ℝ) α hi

private lemma tendsto_finset_sum_aux {ι κ M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {F : Filter ι} (s : Finset κ) {f : κ → ι → M} {g : κ → M}
    (hf : ∀ k ∈ s, Tendsto (f k) F (𝓝 (g k))) :
    Tendsto (fun i ↦ ∑ k ∈ s, f k i) F (𝓝 (∑ k ∈ s, g k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Unconditional continuum limit `(\ref{wfn-lim})` of the arbitrary `n`-th excited semiconfined
harmonic oscillator Wigner distribution: for all `0 < m₀, ω, ħ`, any external homogeneous field
`g : ℝ`, any quantum number `n : ℕ`, and every phase-space point `(p, x) ∈ ℝ²`,
`lim_{a → ∞} W_n^g(p, x) = W_{Nn}^g(p, x)`. -/
theorem tendsto_semiconfinedWigner {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
    (g : ℝ) (n : ℕ) (p x : ℝ) :
    Tendsto (fun a : ℝ ↦ semiconfinedWigner m₀ ω ħ a g n p x) atTop
      (𝓝 (wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g n y : ℂ)) p x)) := by
  set lam := oscillatorScale m₀ ω ħ
  have hlam : 0 < lam := oscillatorScale_pos hm₀ hω hħ
  set x₀ := fieldShift m₀ ω g
  let L_real : ℝ → ℝ[X] := fun a ↦
    (lam * a)⁻¹ ^ n • (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).comp
      (C (2 * lam ^ 2 * a ^ 2) + C (2 * lam * a) * X)
  let H_real : ℝ[X] := ((-1 : ℝ) ^ n / (n.factorial : ℝ)) •
    (physicistsHermite n).map (Int.castRingHom ℝ)
  have hL_deg : ∀ a : ℝ, (L_real a).natDegree ≤ n := fun a ↦ by
    dsimp only [L_real]
    rw [Polynomial.smul_eq_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_comp_le.trans ?_
    have hlin : (C (2 * lam ^ 2 * a ^ 2) + C (2 * lam * a) * X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp only [Polynomial.natDegree_C,
        zero_le]) (Polynomial.natDegree_mul_le.trans (by simp only [Polynomial.natDegree_C,
        Polynomial.natDegree_X, zero_add, le_refl])))
    exact (Nat.mul_le_mul (natDegree_genLaguerre_le _ n) hlin).trans (by simp)
  have hH_deg : H_real.natDegree ≤ n := by
    dsimp only [H_real]
    rw [Polynomial.smul_eq_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    simp only [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_map_le).trans (natDegree_physicistsHermite n).le
  have hν_top := tendsto_semiconfinedNu_atTop hm₀ hω hħ
  have h2ν_top : Tendsto (fun a : ℝ ↦ 2 * semiconfinedNu m₀ ω ħ a) atTop atTop :=
    hν_top.const_mul_atTop two_pos
  have hL_eval (z₀ : ℝ) : Tendsto (fun a : ℝ ↦ (L_real a).eval z₀) atTop (𝓝 (H_real.eval z₀)) := by
    have hlim := Polynomial.tendsto_genLaguerre_to_physicistsHermite n h2ν_top
      (tendsto_const_nhds (x := z₀))
    rw [show ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * Polynomial.aeval z₀
        (physicistsHermite n) = H_real.eval z₀ by
      dsimp only [H_real]
      rw [Polynomial.eval_smul, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def,
        smul_eq_mul]] at hlim
    refine hlim.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun a ha ↦ ?_
    have hα_eq : 2 * semiconfinedNu m₀ ω ħ a = 2 * lam ^ 2 * a ^ 2 := by
      rw [semiconfinedNu_def, ← sq_oscillatorScale hm₀ hω hħ]; ring
    have hsqrt : Real.sqrt (2 * (2 * semiconfinedNu m₀ ω ħ a)) = 2 * lam * a := by
      rw [hα_eq, show 2 * (2 * lam ^ 2 * a ^ 2) = (2 * lam * a) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hrpow : (2 / (2 * semiconfinedNu m₀ ω ħ a)) ^ ((n : ℝ) / 2) = (lam * a)⁻¹ ^ n := by
      rw [hα_eq, show 2 / (2 * lam ^ 2 * a ^ 2) = ((lam * a)⁻¹) ^ 2 by
        field_simp [hlam.ne', ha.ne'],
        ← Real.rpow_natCast ((lam * a)⁻¹) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]
    dsimp only [L_real]
    simp only [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, smul_eq_mul]
    rw [hrpow, hsqrt, hα_eq]
  let s_real : Finset ℝ := (Finset.range (n + 1)).image (Nat.cast : ℕ → ℝ)
  have hs_real : s_real.card = n + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hL_coeff (k : ℕ) : Tendsto (fun a : ℝ ↦ (L_real a).coeff k) atTop (𝓝 (H_real.coeff k)) :=
    Polynomial.tendsto_coeff_of_tendsto_eval (.of_forall hL_deg) hH_deg hs_real
      (fun z _ ↦ hL_eval z) k
  let P_plus : ℝ → ℂ[X] := fun a ↦
    ((lam * a)⁻¹ ^ n : ℂ) • semiconfinedDiffPolyPlus m₀ ω ħ a g x n
  let P_minus : ℝ → ℂ[X] := fun a ↦
    ((lam * a)⁻¹ ^ n : ℂ) • semiconfinedDiffPolyMinus m₀ ω ħ a g x n
  let Q_plus : ℂ[X] :=
    ((((-1 : ℝ) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) • canonicalDiffPolyPlus m₀ ω ħ g x n
  let Q_minus : ℂ[X] :=
    ((((-1 : ℝ) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) • canonicalDiffPolyMinus m₀ ω ħ g x n
  have hre_coeff (a : ℝ) :
      2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g * (x + a) =
        2 * lam ^ 2 * a ^ 2 +
          2 * lam * a *
            (lam * a * (semiconfinedFieldFactor m₀ ω a g - 1) +
              lam * semiconfinedFieldFactor m₀ ω a g * x) := by
    rw [semiconfinedScale_def, ← sq_oscillatorScale hm₀ hω hħ]
    change 2 * (lam ^ 2 * a) * semiconfinedFieldFactor m₀ ω a g * (x + a) = _
    ring
  have him_coeff (a : ℝ) :
      2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g * (ħ / 2) =
        2 * lam * a * (lam * semiconfinedFieldFactor m₀ ω a g * ħ / 2) := by
    rw [semiconfinedScale_def, ← sq_oscillatorScale hm₀ hω hħ]
    change 2 * (lam ^ 2 * a) * semiconfinedFieldFactor m₀ ω a g * (ħ / 2) = _
    ring
  have hL_map_eq (a : ℝ) :
      ((L_real a).map (algebraMap ℝ ℂ)) =
        ((lam * a)⁻¹ ^ n : ℂ) •
          ((Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).map
            (algebraMap ℝ ℂ)).comp
            (C ((2 * lam ^ 2 * a ^ 2 : ℝ) : ℂ) + C ((2 * lam * a : ℝ) : ℂ) * X) := by
    dsimp only [L_real]
    rw [Polynomial.map_smul, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, Complex.coe_algebraMap,
      ← Complex.ofReal_pow]
  have hP_plus_eq (a : ℝ) (_ha : 0 < a) : P_plus a =
      ((L_real a).map (algebraMap ℝ ℂ)).comp
        (C ((lam * a * (semiconfinedFieldFactor m₀ ω a g - 1) +
            lam * semiconfinedFieldFactor m₀ ω a g * x : ℝ) : ℂ) +
          C (Complex.I * ((lam * semiconfinedFieldFactor m₀ ω a g * ħ / 2 : ℝ) : ℂ)) * X) := by
    dsimp only [P_plus, semiconfinedDiffPolyPlus]
    rw [hL_map_eq a, Polynomial.smul_comp, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    congr 2
    simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← add_assoc, ← Polynomial.C_add]
    congr 1
    · apply congrArg C
      norm_cast
      rw [hre_coeff a]
    · congr 1
      apply congrArg C
      calc ((2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g : ℝ) : ℂ) *
            (Complex.I * (ħ : ℂ) / 2)
          = Complex.I * ((2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g *
              (ħ / 2) : ℝ) : ℂ) := by push_cast; ring
        _ = Complex.I * ((2 * lam * a *
              (lam * semiconfinedFieldFactor m₀ ω a g * ħ / 2) : ℝ) : ℂ) := by rw [him_coeff a]
        _ = ((2 * lam * a : ℝ) : ℂ) * Complex.I *
              ((lam * semiconfinedFieldFactor m₀ ω a g * ħ / 2 : ℝ) : ℂ) := by
            push_cast; ring
  have hP_minus_eq (a : ℝ) (_ha : 0 < a) : P_minus a =
      ((L_real a).map (algebraMap ℝ ℂ)).comp
        (C ((lam * a * (semiconfinedFieldFactor m₀ ω a g - 1) +
            lam * semiconfinedFieldFactor m₀ ω a g * x : ℝ) : ℂ) -
          C (Complex.I * ((lam * semiconfinedFieldFactor m₀ ω a g * ħ / 2 : ℝ) : ℂ)) * X) := by
    dsimp only [P_minus, semiconfinedDiffPolyMinus]
    rw [hL_map_eq a, Polynomial.smul_comp, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    congr 2
    simp only [mul_sub, ← mul_assoc, ← Polynomial.C_mul, ← add_sub_assoc, ← Polynomial.C_add]
    congr 1
    · apply congrArg C
      norm_cast
      rw [hre_coeff a]
      ring
    · congr 1
      apply congrArg C
      calc ((2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g : ℝ) : ℂ) *
            (Complex.I * (ħ : ℂ) / 2)
          = Complex.I * ((2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g *
              (ħ / 2) : ℝ) : ℂ) := by push_cast; ring
        _ = Complex.I * ((2 * lam * a *
              (lam * semiconfinedFieldFactor m₀ ω a g * ħ / 2) : ℝ) : ℂ) := by rw [him_coeff a]
        _ = ((2 * lam * a : ℝ) : ℂ) * Complex.I *
              ((lam * semiconfinedFieldFactor m₀ ω a g * ħ / 2 : ℝ) : ℂ) := by
            push_cast; ring
  have hQ_plus_eq : Q_plus =
      (H_real.map (algebraMap ℝ ℂ)).comp
        (C ((lam * (x + x₀) : ℝ) : ℂ) + C (Complex.I * ((lam * ħ / 2 : ℝ) : ℂ)) * X) := by
    dsimp only [Q_plus, H_real]
    rw [canonicalDiffPolyPlus_def, Polynomial.map_smul, Polynomial.smul_comp]
    congr 2
    · ext k; simp
    · simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]
      congr 1
      · congr 1; simp only [lam, x₀]; push_cast; ring
      · congr 1; apply congrArg C; simp only [lam]; push_cast; ring
  have hQ_minus_eq : Q_minus =
      (H_real.map (algebraMap ℝ ℂ)).comp
        (C ((lam * (x + x₀) : ℝ) : ℂ) - C (Complex.I * ((lam * ħ / 2 : ℝ) : ℂ)) * X) := by
    dsimp only [Q_minus, H_real]
    rw [canonicalDiffPolyMinus_def, Polynomial.map_smul, Polynomial.smul_comp]
    congr 2
    · ext k; simp
    · simp only [mul_sub, ← mul_assoc, ← Polynomial.C_mul]
      congr 1
      · congr 1; simp only [lam, x₀]; push_cast; ring
      · congr 1; apply congrArg C; simp only [lam]; push_cast; ring
  have hmap_eval {w : ℝ → ℂ} {w₀ : ℂ} (hw : Tendsto w atTop (𝓝 w₀)) :
      Tendsto (fun a : ℝ ↦ ((L_real a).map (algebraMap ℝ ℂ)).eval (w a))
        atTop (𝓝 ((H_real.map (algebraMap ℝ ℂ)).eval w₀)) := by
    have hsum : Tendsto (fun a : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((L_real a).coeff k : ℂ) * (w a) ^ k) atTop
        (𝓝 (∑ k ∈ Finset.range (n + 1), (H_real.coeff k : ℂ) * w₀ ^ k)) := by
      refine tendsto_finset_sum_aux _ fun k _ ↦ ?_
      exact ((Complex.continuous_ofReal.tendsto _).comp (hL_coeff k)).mul (hw.pow k)
    rw [Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le ((Polynomial.natDegree_map_le).trans hH_deg))]
    simp only [Polynomial.coeff_map, Complex.coe_algebraMap] at hsum ⊢
    refine hsum.congr fun a ↦ ?_
    rw [Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le ((Polynomial.natDegree_map_le).trans (hL_deg a)))]
    simp only [Polynomial.coeff_map, Complex.coe_algebraMap]
  have hg₀_lim := tendsto_fieldFactor_one m₀ ω g
  have hag_lim := tendsto_mul_fieldFactor_sub_one m₀ ω g
  let s_cplx : Finset ℂ := (Finset.range (n + 1)).image (Nat.cast : ℕ → ℂ)
  have hs_cplx : s_cplx.card = n + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hlin_deg_add : ∀ (a b : ℂ), (C a + C b * X : ℂ[X]).natDegree ≤ 1 := fun a b ↦
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hlin_deg_sub : ∀ (a b : ℂ), (C a - C b * X : ℂ[X]).natDegree ≤ 1 := fun a b ↦
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hP_plus_deg : ∀ᶠ a in atTop, (P_plus a).natDegree ≤ n :=
    (eventually_gt_atTop (0 : ℝ)).mono fun a ha ↦ by
      rw [hP_plus_eq a ha]
      exact (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul
        ((Polynomial.natDegree_map_le).trans (hL_deg a)) (hlin_deg_add _ _))).trans (by simp)
  have hP_minus_deg : ∀ᶠ a in atTop, (P_minus a).natDegree ≤ n :=
    (eventually_gt_atTop (0 : ℝ)).mono fun a ha ↦ by
      rw [hP_minus_eq a ha]
      exact (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul
        ((Polynomial.natDegree_map_le).trans (hL_deg a)) (hlin_deg_sub _ _))).trans (by simp)
  have hQ_plus_deg : Q_plus.natDegree ≤ n := by
    rw [hQ_plus_eq]
    exact (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul
      ((Polynomial.natDegree_map_le).trans hH_deg) (hlin_deg_add _ _))).trans (by simp)
  have hQ_minus_deg : Q_minus.natDegree ≤ n := by
    rw [hQ_minus_eq]
    exact (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul
      ((Polynomial.natDegree_map_le).trans hH_deg) (hlin_deg_sub _ _))).trans (by simp)
  have hP_plus_coeff (j : ℕ) :
      Tendsto (fun a : ℝ ↦ (P_plus a).coeff j) atTop (𝓝 (Q_plus.coeff j)) := by
    refine Polynomial.tendsto_coeff_of_tendsto_eval hP_plus_deg hQ_plus_deg hs_cplx
      (fun z _ ↦ ?_) j
    have hw : Tendsto (fun a : ℝ ↦
        ((lam * a * (semiconfinedFieldFactor m₀ ω a g - 1) +
            lam * semiconfinedFieldFactor m₀ ω a g * x : ℝ) : ℂ) +
          Complex.I * ((lam * semiconfinedFieldFactor m₀ ω a g * ħ / 2 : ℝ) : ℂ) * z) atTop
        (𝓝 (((lam * (x + x₀) : ℝ) : ℂ) +
          Complex.I * ((lam * ħ / 2 : ℝ) : ℂ) * z)) := by
      have hre0 := (hag_lim.const_mul lam).add ((hg₀_lim.const_mul lam).mul_const x)
      rw [show lam * x₀ + lam * 1 * x = lam * (x + x₀) by ring] at hre0
      have hre : Tendsto (fun a : ℝ ↦ lam * a * (semiconfinedFieldFactor m₀ ω a g - 1) +
          lam * semiconfinedFieldFactor m₀ ω a g * x) atTop (𝓝 (lam * (x + x₀))) :=
        hre0.congr fun a ↦ by ring
      have him : Tendsto (fun a : ℝ ↦ lam * semiconfinedFieldFactor m₀ ω a g * ħ / 2) atTop
          (𝓝 (lam * ħ / 2)) := by
        simpa using ((hg₀_lim.const_mul lam).mul_const ħ).div_const 2
      exact ((Complex.continuous_ofReal.tendsto _).comp hre).add
        ((tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp him)).mul_const z)
    rw [hQ_plus_eq, Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact (hmap_eval hw).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun a ha ↦ by
        change _ = (P_plus a).eval z
        rw [hP_plus_eq a ha, Polynomial.eval_comp]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X])
  have hP_minus_coeff (j : ℕ) :
      Tendsto (fun a : ℝ ↦ (P_minus a).coeff j) atTop (𝓝 (Q_minus.coeff j)) := by
    refine Polynomial.tendsto_coeff_of_tendsto_eval hP_minus_deg hQ_minus_deg hs_cplx
      (fun z _ ↦ ?_) j
    have hw : Tendsto (fun a : ℝ ↦
        ((lam * a * (semiconfinedFieldFactor m₀ ω a g - 1) +
            lam * semiconfinedFieldFactor m₀ ω a g * x : ℝ) : ℂ) -
          Complex.I * ((lam * semiconfinedFieldFactor m₀ ω a g * ħ / 2 : ℝ) : ℂ) * z) atTop
        (𝓝 (((lam * (x + x₀) : ℝ) : ℂ) -
          Complex.I * ((lam * ħ / 2 : ℝ) : ℂ) * z)) := by
      have hre0 := (hag_lim.const_mul lam).add ((hg₀_lim.const_mul lam).mul_const x)
      rw [show lam * x₀ + lam * 1 * x = lam * (x + x₀) by ring] at hre0
      have hre : Tendsto (fun a : ℝ ↦ lam * a * (semiconfinedFieldFactor m₀ ω a g - 1) +
          lam * semiconfinedFieldFactor m₀ ω a g * x) atTop (𝓝 (lam * (x + x₀))) :=
        hre0.congr fun a ↦ by ring
      have him : Tendsto (fun a : ℝ ↦ lam * semiconfinedFieldFactor m₀ ω a g * ħ / 2) atTop
          (𝓝 (lam * ħ / 2)) := by
        simpa using ((hg₀_lim.const_mul lam).mul_const ħ).div_const 2
      exact ((Complex.continuous_ofReal.tendsto _).comp hre).sub
        ((tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp him)).mul_const z)
    rw [hQ_minus_eq, Polynomial.eval_comp]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact (hmap_eval hw).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun a ha ↦ by
        change _ = (P_minus a).eval z
        rw [hP_minus_eq a ha, Polynomial.eval_comp]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X])
  have hProd_deg : ∀ᶠ a in atTop, (P_minus a * P_plus a).natDegree ≤ 2 * n := by
    filter_upwards [hP_minus_deg, hP_plus_deg] with a hm hp
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hQProd_deg : (Q_minus * Q_plus).natDegree ≤ 2 * n :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have hProd_coeff (j : ℕ) :
      Tendsto (fun a : ℝ ↦ (P_minus a * P_plus a).coeff j) atTop
        (𝓝 ((Q_minus * Q_plus).coeff j)) := by
    simp only [Polynomial.coeff_mul]
    exact tendsto_finset_sum_aux _ fun kl _ ↦ (hP_minus_coeff kl.1).mul (hP_plus_coeff kl.2)
  have heval_lim := Polynomial.tendsto_evalDiffOp_of_natDegree_le hProd_deg hQProd_deg
    (fun j _ ↦ hProd_coeff j)
    (fun j _ ↦ tendsto_iteratedDeriv_semiconfinedWigner_zero_p hm₀ hω hħ g j p x)
  have hpoch_lim := tendsto_pow_div_ascPochhammer n h2ν_top
  have hpref_lim : Tendsto (fun a : ℝ ↦
      (((n.factorial : ℝ) / (_root_.ascPochhammer ℝ n).eval
          (2 * semiconfinedNu m₀ ω ħ a + 1) * (lam * a) ^ (2 * n) : ℝ) : ℂ))
      atTop (𝓝 ((((n.factorial : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ))) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    have hmul : Tendsto (fun a : ℝ ↦ ((n.factorial : ℝ) / (2 : ℝ) ^ n) *
        ((2 * semiconfinedNu m₀ ω ħ a) ^ n /
          (_root_.ascPochhammer ℝ n).eval (2 * semiconfinedNu m₀ ω ħ a + 1)))
        atTop (𝓝 ((n.factorial : ℝ) / (2 : ℝ) ^ n)) := by
      simpa using hpoch_lim.const_mul ((n.factorial : ℝ) / (2 : ℝ) ^ n)
    refine hmul.congr fun a ↦ ?_
    rw [semiconfinedNu_def, ← sq_oscillatorScale hm₀ hω hħ,
      show 2 * (lam ^ 2 * a ^ 2) = 2 * (lam * a) ^ 2 by ring, mul_pow, ← pow_mul]
    field_simp
  have htotal := hpref_lim.mul heval_lim
  have hQ_eq : Q_minus * Q_plus =
      (((((-1 : ℝ) ^ n / (n.factorial : ℝ)) ^ 2 : ℝ) : ℂ)) •
        (canonicalDiffPolyMinus m₀ ω ħ g x n * canonicalDiffPolyPlus m₀ ω ħ g x n) := by
    dsimp only [Q_minus, Q_plus]
    rw [smul_mul_smul_comm]
    congr 1
    push_cast
    ring
  rw [hQ_eq, Polynomial.evalDiffOp_smul, ← mul_assoc, ← Complex.ofReal_mul,
    show ((n.factorial : ℝ) / (2 : ℝ) ^ n) * (((-1 : ℝ) ^ n / (n.factorial : ℝ)) ^ 2) =
      (2 ^ n * (n.factorial : ℝ))⁻¹ by
      have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, h1]
      field_simp [hn], Complex.ofReal_inv] at htotal
  rw [wignerFunction_canonicalWavefun_eq_evalDiffOp hm₀ hω hħ g n p x,
    ← Polynomial.evalDiffOp_mul (contDiff_wignerFunction_canonicalGroundState_p hm₀ hω hħ g x)]
  push_cast at htotal ⊢
  refine htotal.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-x))] with a ha
  have ha0 : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
  have hxa : -a < x := by linarith [lt_of_le_of_lt (le_max_right _ _) ha]
  have hP_eq : P_minus a * P_plus a =
      ((((lam * a)⁻¹ ^ (2 * n) : ℝ) : ℂ)) •
        (semiconfinedDiffPolyMinus m₀ ω ħ a g x n * semiconfinedDiffPolyPlus m₀ ω ħ a g x n) := by
    dsimp only [P_minus, P_plus]
    rw [smul_mul_smul_comm]
    congr 1
    push_cast
    rw [← pow_add, two_mul]
  rw [hP_eq, Polynomial.evalDiffOp_smul, ← mul_assoc,
    semiconfinedWigner_eq_evalDiffOp hm₀ hω hħ ha0 g n p hxa,
    ← Polynomial.evalDiffOp_mul (contDiff_semiconfinedWigner_zero_p hm₀ hω hħ ha0 g x)]
  push_cast
  congr 1
  have hla : (lam : ℂ) * (a : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hlam.ne' ha0.ne'
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hla, one_pow, mul_one]

/-- Zero-field (`g = 0`) continuum limit `lim_{a → ∞} W_n^0(p, x) = W_{Nn}^0(p, x)` for all
`n : ℕ` and `(p, x) ∈ ℝ²`. -/
theorem tendsto_semiconfinedWigner_zeroField {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (n : ℕ) (p x : ℝ) :
    Tendsto (fun a : ℝ ↦ semiconfinedWigner m₀ ω ħ a 0 n p x) atTop
      (𝓝 (wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ 0 n y : ℂ)) p x)) :=
  tendsto_semiconfinedWigner hm₀ hω hħ 0 n p x

/-! ### 3. Concrete Non-Degenerate Unit-Parameter Witnesses (`m₀ = ω = ħ = 1, n = 1`) -/

/-- Non-vacuity witness for `(\ref{wfc-fd})` at `m₀ = ω = ħ = 1`, `a = 2`, `g = 0`, `n = 1`:
both the differential-operator formula and the explicit Bessel–Laguerre formula hold at `x > -2`. -/
theorem semiconfinedWigner_unit_one_evalDiffOp {p x : ℝ} (hp : 0 < p) (hx : -2 < x) :
    semiconfinedWigner 1 1 1 2 0 1 p x =
        (((1 : ℝ) / 9 : ℝ) : ℂ) *
          Polynomial.evalDiffOp (semiconfinedDiffPolyMinus 1 1 1 2 0 x 1)
            (Polynomial.evalDiffOp (semiconfinedDiffPolyPlus 1 1 1 2 0 x 1)
              (fun t : ℝ ↦ semiconfinedWigner 1 1 1 2 0 0 t x)) p ∧
      semiconfinedWigner 1 1 1 2 0 1 p x =
        ((2 * ((2 : ℝ) ^ (9 : ℝ) / Real.Gamma (9 / 2)) * Real.exp (-4 * (x + 2)) *
            ((x + 2) / p) ^ (9 / 2 : ℝ) *
            ((9 - 8 * (x + 2)) * Real.besselJ (9 / 2) (2 * p * (x + 2)) +
              80 / 9 * ((x + 2) / p) * Real.besselJ (11 / 2) (2 * p * (x + 2))) : ℝ) : ℂ) := by
  refine ⟨?_, (semiconfinedWigner_witness_one hp hx).1⟩
  have h := semiconfinedWigner_zeroField_eq_evalDiffOp one_pos one_pos one_pos two_pos 1 p hx
  have hnu : 2 * semiconfinedNu 1 1 1 2 + 1 = 9 := by
    rw [semiconfinedNu_def]; norm_num
  rw [hnu] at h
  simpa using h

/-- Non-vacuity witness for `(\ref{wfn-lim})` at `m₀ = ω = ħ = 1, g = 0, n = 1`:
`W_1^0(p, x) → -π⁻¹ exp(-(x² + p²)) (1 - 2(x² + p²))` as `a → ∞` for all `(p, x) ∈ ℝ²`. -/
theorem tendsto_semiconfinedWigner_unit_one (p x : ℝ) :
    Tendsto (fun a : ℝ ↦ semiconfinedWigner 1 1 1 a 0 1 p x) atTop
      (𝓝 ((-Real.pi⁻¹ * Real.exp (-(x ^ 2 + p ^ 2)) *
        (1 - 2 * (x ^ 2 + p ^ 2)) : ℝ) : ℂ)) := by
  rw [← (wignerFunction_canonicalWavefun_unit_one p x).1]
  exact tendsto_semiconfinedWigner_zeroField one_pos one_pos one_pos 1 p x

end

end Papers.arxiv_2302_12673

end
