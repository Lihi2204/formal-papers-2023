module

/- Source paper attribution (adapted work):
   Adapted from: Wlodzimierz Bryc and Yizao Wang, "Limit theorems for random Motzkin paths near
   boundary", arXiv:2304.00924 (https://arxiv.org/abs/2304.00924), Bernoulli (2024),
   DOI: https://doi.org/10.3150/23-bej1669. Copyright (c) 2023 Wlodzimierz Bryc and Yizao Wang.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2304_00924.Defs
public import Papers.arxiv_2304_00924.Appendix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

/-!
# Viennot's Formula, Chebyshev Polynomials, and Joint Endpoint Generating Functions

Formalization of Figure 1, Proposition 2.1 (Viennot's orthogonal-polynomial moment identity and
generating-series extension), and Lemma 3.1 (specialization to Chebyshev polynomials of the second
kind and joint endpoint probability generating function under the semicircle law) from Bryc and
Wang, *Limit theorems for random Motzkin paths near boundary* (`arXiv:2304.00924`).

## Main declarations

- Figure 1 (`\label{Fig1}`): `fig1MotzkinPath`, `fig1MotzkinPath_height`,
  `motzkinPathWeight₃_fig1MotzkinPath`, `motzkinPathMeasure_real_fig1MotzkinPath`.
- Proposition 2.1 (`\label{prop:Viennot}`, `\label{Viennot5}`):
  `integral_orthogonal_mul_pow_eq_motzkinWeightSum₃`,
  `integral_orthogonal_series_mul_pow_eq_motzkinNormConst`.
- Chebyshev polynomials & Lemma 3.1 (`\label{Viennot5+}`, `\label{Ends-g}`, `\label{ZL-g}`):
  `abs_chebyshev_S_eval_le`, `integral_chebyshev_S_mul_semicircleReal`,
  `integral_chebyshev_S_mul_add_pow_semicircleReal`, `intervalIntegral_chebyshev_S_mul_add_pow`,
  `chebyshevGeneratingPhi`, `motzkinGeneratingM`, `motzkinGeneratingM_eq_tsum`,
  `motzkinConstNormConst_eq_motzkinGeneratingM`,
  `integral_endpoints_zpow_eq_div_motzkinGeneratingM`,
  `eventually_integral_endpoints_zpow_eq_div_motzkinGeneratingM`.

## Source correspondence (`arXiv:2304.00924v3`)

- Section 1.1, Figure 1 (`\label{Fig1}`): `fig1MotzkinPath`,
  `motzkinPathWeight₃_fig1MotzkinPath`, `motzkinPathMeasure_real_fig1MotzkinPath`.
- Section 2, Proposition 2.1 (`\label{prop:Viennot}`, `\label{Viennot5}`, `\label{Phi}`,
  `\label{A-2}`): `integral_orthogonal_mul_pow_eq_motzkinWeightSum₃`,
  `integral_orthogonal_series_mul_pow_eq_motzkinNormConst`.
- Section 3, Lemma 3.1 (`\label{Viennot5+}`, `\label{Ends-g}`, `\label{ZL-g}`):
  `abs_chebyshev_S_eval_le`, `integral_chebyshev_S_mul_semicircleReal`,
  `integral_chebyshev_S_mul_add_pow_semicircleReal`, `intervalIntegral_chebyshev_S_mul_add_pow`,
  `chebyshevGeneratingPhi`, `motzkinGeneratingM`, `motzkinGeneratingM_eq_tsum`,
  `motzkinConstNormConst_eq_motzkinGeneratingM`,
  `integral_endpoints_zpow_eq_div_motzkinGeneratingM`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Combinatorics
open scoped ENNReal Topology

namespace Papers.arxiv_2304_00924

/-! ### Figure 1 Benchmark -/

/-- The length-`9` Motzkin path `γ = (2, 1, 1, 0, 1, 1, 2, 1, 0, 1)` depicted in Figure 1. -/
def fig1MotzkinPath : MotzkinPath 9 2 1 :=
  .cons .down (MotzkinStep.nextHeight?_down_succ 1) <|
  .cons .level (MotzkinStep.nextHeight?_level 1) <|
  .cons .down (MotzkinStep.nextHeight?_down_succ 0) <|
  .cons .up (MotzkinStep.nextHeight?_up 0) <|
  .cons .level (MotzkinStep.nextHeight?_level 1) <|
  .cons .up (MotzkinStep.nextHeight?_up 1) <|
  .cons .down (MotzkinStep.nextHeight?_down_succ 1) <|
  .cons .down (MotzkinStep.nextHeight?_down_succ 0) <|
  .cons .up (MotzkinStep.nextHeight?_up 0) <|
  .nil 1

/-- The altitude profile of `fig1MotzkinPath` is `(2, 1, 1, 0, 1, 1, 2, 1, 0, 1)`. -/
theorem fig1MotzkinPath_height (t : Fin 10) :
    fig1MotzkinPath.height t = [2, 1, 1, 0, 1, 1, 2, 1, 0, 1][t] := by
  fin_cases t <;> rfl

/-- Edge-weight product `w(γ) = b_1^2 a_0^2 a_1 c_1^2 c_2^2` for the Figure 1 Motzkin path. -/
theorem motzkinPathWeight₃_fig1MotzkinPath (a b c : ℕ → ℝ) :
    motzkinPathWeight₃ a b c fig1MotzkinPath =
      b 1 ^ 2 * a 0 ^ 2 * a 1 * c 1 ^ 2 * c 2 ^ 2 := by
  dsimp [fig1MotzkinPath]
  ring

/-- Singleton probability `Pr_9(γ) = (α_2 β_1 / C_{α,β,9}) b_1^2 a_0^2 a_1 c_1^2 c_2^2` of the
Figure 1 Motzkin path. -/
theorem motzkinPathMeasure_real_fig1MotzkinPath {a b c α β : ℕ → ℝ}
    (hnn : ∀ γ : MotzkinPathSpace 9, 0 ≤ α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1)
    (hpos : 0 < motzkinNormConst a b c α β 9)
    (hs : Summable (fun γ : MotzkinPathSpace 9 ↦
      α γ.1 * motzkinPathWeight₃ a b c γ.2.2 * β γ.2.1)) :
    let γ₀ : MotzkinPathSpace 9 := ⟨2, 1, fig1MotzkinPath⟩
    (motzkinPathMeasure a b c α β 9).real {γ₀} =
      (α 2 * β 1 / motzkinNormConst a b c α β 9) *
        (b 1 ^ 2 * a 0 ^ 2 * a 1 * c 1 ^ 2 * c 2 ^ 2) := by
  intro γ₀
  rw [motzkinPathMeasure_real_singleton hnn hpos hs γ₀]
  dsimp [γ₀]
  rw [motzkinPathWeight₃_fig1MotzkinPath]
  ring

/-! ### Section 2: Viennot's Formula (Proposition 2.1) -/

/-- **Viennot's formula** (Proposition 2.1, `\eqref{Viennot5}`): if `{p_n}_{n ≥ 0}` satisfies the
three-term recurrence `x p_n(x) = a_n p_{n+1}(x) + b_n p_n(x) + c_n p_{n-1}(x)` with `p_0 = 1`,
`p_1(x) = (x - b_0) / a_0`, and is orthogonal with respect to `ν` with squared norms
`‖p_n‖_2^2 = ∏_{k=1}^n (c_k / a_{k-1})`, then
`∫ x, p_m(x) p_n(x) x^L dν(x) = (∏_{k=1}^n c_k / a_{k-1}) * W^{(L)}_{m,n}(a, b, c)`. -/
theorem integral_orthogonal_mul_pow_eq_motzkinWeightSum₃
    {a b c : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (p : ℕ → Polynomial ℝ)
    (hp0 : p 0 = 1) (hp1 : p 1 = (Polynomial.X - Polynomial.C (b 0)) * Polynomial.C (a 0)⁻¹)
    (hrec : ∀ n, Polynomial.X * p (n + 1) =
      Polynomial.C (a (n + 1)) * p (n + 2) + Polynomial.C (b (n + 1)) * p (n + 1) +
        Polynomial.C (c (n + 1)) * p n)
    {ν : Measure ℝ}
    (horth : ∀ m n, ∫ x, (p m).eval x * (p n).eval x ∂ν =
      if m = n then ∏ k ∈ Finset.Icc 1 n, c k / a (k - 1) else 0)
    (hint : ∀ L m n, Integrable (fun x ↦ (p m).eval x * (p n).eval x * x ^ L) ν)
    (L m n : ℕ) :
    ∫ x, (p m).eval x * (p n).eval x * x ^ L ∂ν =
      (∏ k ∈ Finset.Icc 1 n, c k / a (k - 1)) * motzkinWeightSum₃ a b c L m n := by
  induction L generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, horth m n, motzkinWeightSum₃_zero]
    split_ifs with h <;> simp
  | succ L ih =>
    rw [motzkinWeightSum₃_succ_left]
    cases m with
    | zero =>
      have hpoint : (fun x ↦ (p 0).eval x * (p n).eval x * x ^ (L + 1)) =
          fun x ↦ a 0 * ((p 1).eval x * (p n).eval x * x ^ L) +
            b 0 * ((p 0).eval x * (p n).eval x * x ^ L) := by
        ext x
        have hx : (p 0).eval x * x = a 0 * (p 1).eval x + b 0 * (p 0).eval x := by
          simp only [hp0, hp1, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          field_simp [ha 0]
          ring
        calc (p 0).eval x * (p n).eval x * x ^ (L + 1)
            = ((p 0).eval x * x) * ((p n).eval x * x ^ L) := by rw [pow_succ']; ring
          _ = (a 0 * (p 1).eval x + b 0 * (p 0).eval x) * ((p n).eval x * x ^ L) := by rw [hx]
          _ = a 0 * ((p 1).eval x * (p n).eval x * x ^ L) +
                b 0 * ((p 0).eval x * (p n).eval x * x ^ L) := by ring
      rw [hpoint, integral_add ((hint L 1 n).const_mul (a 0)) ((hint L 0 n).const_mul (b 0)),
        integral_const_mul, integral_const_mul, ih 1, ih 0, add_zero]
      ring
    | succ m' =>
      have hpoint : (fun x ↦ (p (m' + 1)).eval x * (p n).eval x * x ^ (L + 1)) =
          fun x ↦ a (m' + 1) * ((p (m' + 2)).eval x * (p n).eval x * x ^ L) +
            b (m' + 1) * ((p (m' + 1)).eval x * (p n).eval x * x ^ L) +
            c (m' + 1) * ((p m').eval x * (p n).eval x * x ^ L) := by
        ext x
        have hx := congrArg (fun q : Polynomial ℝ ↦ q.eval x) (hrec m')
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C] at hx
        calc (p (m' + 1)).eval x * (p n).eval x * x ^ (L + 1)
            = (x * (p (m' + 1)).eval x) * ((p n).eval x * x ^ L) := by rw [pow_succ']; ring
          _ = (a (m' + 1) * (p (m' + 2)).eval x + b (m' + 1) * (p (m' + 1)).eval x +
                c (m' + 1) * (p m').eval x) * ((p n).eval x * x ^ L) := by rw [hx]
          _ = a (m' + 1) * ((p (m' + 2)).eval x * (p n).eval x * x ^ L) +
                b (m' + 1) * ((p (m' + 1)).eval x * (p n).eval x * x ^ L) +
                c (m' + 1) * ((p m').eval x * (p n).eval x * x ^ L) := by ring
      have hadd1 := integral_add ((hint L (m' + 2) n).const_mul (a (m' + 1)))
        ((hint L (m' + 1) n).const_mul (b (m' + 1)))
      have hadd2 := integral_add (((hint L (m' + 2) n).const_mul (a (m' + 1))).add
        ((hint L (m' + 1) n).const_mul (b (m' + 1)))) ((hint L m' n).const_mul (c (m' + 1)))
      simp only [Pi.add_apply] at hadd2
      rw [hpoint, hadd2, hadd1, integral_const_mul, integral_const_mul, integral_const_mul,
        ih (m' + 2), ih (m' + 1), ih m']
      ring

/-- Generating-series form of Proposition 2.1 (`\eqref{Phi}` + `\eqref{A-2}`): under `ν`-a.e.
absolute convergence of `φ_α(x, 1)` and `ψ_β(x, 1)` and `ν`-integrability of the majorant series,
`∫ x, x^L φ_α(x, 1) ψ_β(x, 1) dν(x) = C_{a,b,c,α,β,L}`. -/
theorem integral_orthogonal_series_mul_pow_eq_motzkinNormConst
    {a b c : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (hc : ∀ k, 1 ≤ k → c k ≠ 0) (p : ℕ → Polynomial ℝ)
    (hp0 : p 0 = 1) (hp1 : p 1 = (Polynomial.X - Polynomial.C (b 0)) * Polynomial.C (a 0)⁻¹)
    (hrec : ∀ n, Polynomial.X * p (n + 1) =
      Polynomial.C (a (n + 1)) * p (n + 2) + Polynomial.C (b (n + 1)) * p (n + 1) +
        Polynomial.C (c (n + 1)) * p n)
    {ν : Measure ℝ}
    (horth : ∀ m n, ∫ x, (p m).eval x * (p n).eval x ∂ν =
      if m = n then ∏ k ∈ Finset.Icc 1 n, c k / a (k - 1) else 0)
    (hint : ∀ L m n, Integrable (fun x ↦ (p m).eval x * (p n).eval x * x ^ L) ν)
    {α β : ℕ → ℝ} (L : ℕ)
    (hsum_α : ∀ᵐ x ∂ν, Summable (fun n ↦ |α n * (p n).eval x|))
    (hsum_β : ∀ᵐ x ∂ν,
      Summable (fun m ↦ |(β m / ∏ k ∈ Finset.Icc 1 m, c k / a (k - 1)) * (p m).eval x|))
    (hdom : Integrable (fun x ↦ ∑' q : ℕ × ℕ,
      |α q.1 * (β q.2 / ∏ k ∈ Finset.Icc 1 q.2, c k / a (k - 1)) *
        (x ^ L * (p q.1).eval x * (p q.2).eval x)|) ν) :
    ∫ x, x ^ L * (∑' n, α n * (p n).eval x) *
        (∑' m, (β m / ∏ k ∈ Finset.Icc 1 m, c k / a (k - 1)) * (p m).eval x) ∂ν =
      motzkinNormConst a b c α β L := by
  let normSq : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.Icc 1 n, c k / a (k - 1)
  let F : ℕ × ℕ → ℝ → ℝ := fun q x ↦
    α q.1 * (β q.2 / normSq q.2) * (x ^ L * (p q.1).eval x * (p q.2).eval x)
  have hnormSq_ne : ∀ n, normSq n ≠ 0 := fun n ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦
    div_ne_zero (hc k (Finset.mem_Icc.mp hk).1) (ha (k - 1))
  have hae_point : ∀ᵐ x ∂ν, x ^ L * (∑' n, α n * (p n).eval x) *
      (∑' m, (β m / normSq m) * (p m).eval x) = ∑' q : ℕ × ℕ, F q x := by
    filter_upwards [hsum_α, hsum_β] with x h1 h2
    change Summable (fun m ↦ |(β m / normSq m) * (p m).eval x|) at h2
    have hprod : Summable (fun q : ℕ × ℕ ↦
        (α q.1 * (p q.1).eval x) * ((β q.2 / normSq q.2) * (p q.2).eval x)) :=
      Summable.of_abs ((h1.mul_of_nonneg h2 (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).congr
        fun q ↦ (abs_mul _ _).symm)
    rw [mul_assoc (x ^ L), (Summable.of_abs h1).tsum_mul_tsum (Summable.of_abs h2) hprod,
      ← tsum_mul_left]
    exact tsum_congr fun q ↦ by dsimp [F]; ring
  have hF_int : ∀ q : ℕ × ℕ, Integrable (F q) ν := fun q ↦ by
    have h := (hint L q.1 q.2).const_mul (α q.1 * (β q.2 / normSq q.2))
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [F]
    ring
  have hae_enorm : ∀ᵐ x ∂ν, ∑' q : ℕ × ℕ, ‖F q x‖ₑ = ENNReal.ofReal (∑' q : ℕ × ℕ, |F q x|) := by
    filter_upwards [hsum_α, hsum_β] with x h1 h2
    change Summable (fun m ↦ |(β m / normSq m) * (p m).eval x|) at h2
    have hprod_abs : Summable (fun q : ℕ × ℕ ↦ |F q x|) := by
      have hmul := (h1.mul_of_nonneg h2 (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).mul_left
        |x ^ L|
      refine hmul.congr fun q ↦ ?_
      dsimp [F]
      simp only [abs_mul]
      ring
    simp_rw [Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hprod_abs).symm
  have h_sum_lt : ∑' q : ℕ × ℕ, ∫⁻ x, ‖F q x‖ₑ ∂ν < ∞ := by
    rw [← lintegral_tsum (fun q ↦ (hF_int q).1.eNorm), lintegral_congr_ae hae_enorm]
    have hfin := hdom.hasFiniteIntegral
    simp only [HasFiniteIntegral,
      Real.eNorm_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hfin
    exact hfin
  rw [integral_congr_ae hae_point, integral_tsum (fun q ↦ (hF_int q).1) h_sum_lt.ne,
    motzkinNormConst_def]
  refine tsum_congr fun q ↦ ?_
  have hq : ∫ x, F q x ∂ν = α q.1 * (β q.2 / normSq q.2) *
      ∫ x, (p q.1).eval x * (p q.2).eval x * x ^ L ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [F]
    ring
  rw [hq, integral_orthogonal_mul_pow_eq_motzkinWeightSum₃ ha p hp0 hp1 hrec horth hint L q.1 q.2]
  change α q.1 * (β q.2 / normSq q.2) * (normSq q.2 * motzkinWeightSum₃ a b c L q.1 q.2) = _
  rw [← mul_assoc, mul_assoc (α q.1), div_mul_cancel₀ _ (hnormSq_ne q.2)]
  ring

/-! ### Section 3: Chebyshev Polynomials and Lemma 3.1 -/

private lemma integral_semicircleReal_zero_one_eq_mul_sqrt (g : ℝ → ℝ) :
    ∫ x, g x ∂(TauCeti.Probability.semicircleReal 0 1) =
      (2 * Real.pi)⁻¹ * ∫ x in (-2 : ℝ)..2, g x * √(4 - x ^ 2) := by
  rw [integral_semicircleReal_zero_one_eq_intervalIntegral, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

private lemma abs_sin_nat_mul_le {θ : ℝ} (hsin : 0 ≤ Real.sin θ) (k : ℕ) :
    |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * Real.sin θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    rw [hadd, Real.sin_add]
    have h1 : |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| ≤ ((k : ℝ) * Real.sin θ) * 1 :=
      mul_le_mul ih (Real.abs_cos_le_one _) (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg k) hsin)
    have h2 : |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| ≤ 1 * Real.sin θ := by
      rw [abs_of_nonneg hsin]
      exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hsin
    calc |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| +
            |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by
          simpa only [abs_mul] using
            abs_add_le (Real.sin ((k : ℝ) * θ) * Real.cos θ) (Real.cos ((k : ℝ) * θ) * Real.sin θ)
      _ ≤ ((k : ℝ) * Real.sin θ) * 1 + 1 * Real.sin θ := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * Real.sin θ := by push_cast; ring

/-- Uniform bound `|S_n(x)| ≤ n + 1` on `[-2, 2]` for the monic Chebyshev polynomials of the
second kind. -/
theorem abs_chebyshev_S_eval_le {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) (n : ℕ) :
    |(Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x| ≤ (n : ℝ) + 1 := by
  set θ : ℝ := Real.arccos (x / 2)
  have hcos : 2 * Real.cos θ = x := by
    rw [Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])]
    ring
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  rcases eq_or_lt_of_le hsin_nn with hsin0 | hsin_pos
  · have hcos_sq : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hx_end : x = 2 ∨ x = -2 := by
      rcases sq_eq_one_iff.mp hcos_sq with h1 | hm1
      · left; linarith
      · right; linarith
    rcases hx_end with rfl | rfl
    · rw [Polynomial.Chebyshev.S_eval_two, abs_of_nonneg (by positivity)]
      norm_cast
    · rw [Polynomial.Chebyshev.S_eval_neg_two, abs_mul]
      have hpow : |((n : ℤ).negOnePow : ℝ)| = 1 := by
        rw [Int.negOnePow_def]
        simp [abs_pow]
      rw [hpow, one_mul, abs_of_nonneg (by positivity)]
      norm_cast
  · have hS := congrArg abs (Polynomial.Chebyshev.S_two_mul_real_cos (n : ℤ) (θ := θ))
    rw [hcos, abs_mul, abs_of_pos hsin_pos] at hS
    have hcast : (((n : ℤ) + 1) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    rw [hcast] at hS
    have hle := hS.trans_le (abs_sin_nat_mul_le hsin_nn (n + 1))
    rw [Nat.cast_add, Nat.cast_one] at hle
    have hdiv := (le_div_iff₀ hsin_pos).mpr hle
    rwa [mul_div_cancel_right₀ _ hsin_pos.ne'] at hdiv

private lemma one_sub_X_sq_mul_U_eq (m n : ℕ) :
    (1 - Polynomial.X ^ 2) * Polynomial.Chebyshev.U ℝ m * Polynomial.Chebyshev.U ℝ n =
      (Polynomial.Chebyshev.T ℝ ((m : ℤ) - (n : ℤ)) -
        Polynomial.Chebyshev.T ℝ ((m : ℤ) + (n : ℤ) + 2)) * Polynomial.C (1 / 2 : ℝ) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_)
  intro u hu
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  set θ : ℝ := Real.arccos u
  have hu_eq : Real.cos θ = u := Real.cos_arccos hu.1 hu.2
  rw [← hu_eq]
  simp only [Polynomial.Chebyshev.T_real_cos]
  have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hU1 := Polynomial.Chebyshev.U_real_cos (n := (m : ℤ)) (θ := θ)
  have hU2 := Polynomial.Chebyshev.U_real_cos (n := (n : ℤ)) (θ := θ)
  have htrig : Real.sin (((m : ℤ) + 1) * θ) * Real.sin (((n : ℤ) + 1) * θ) =
      (Real.cos (((m : ℤ) - (n : ℤ)) * θ) -
        Real.cos (((m : ℤ) + (n : ℤ) + 2) * θ)) * (1 / 2) := by
    have hsub : ((m : ℤ) - (n : ℤ)) * θ = (((m : ℤ) + 1) * θ) - (((n : ℤ) + 1) * θ) := by ring
    have hadd : ((m : ℤ) + (n : ℤ) + 2) * θ = (((m : ℤ) + 1) * θ) + (((n : ℤ) + 1) * θ) := by
      ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  calc (1 - Real.cos θ ^ 2) * (Polynomial.Chebyshev.U ℝ m).eval (Real.cos θ) *
          (Polynomial.Chebyshev.U ℝ n).eval (Real.cos θ)
      = ((Polynomial.Chebyshev.U ℝ m).eval (Real.cos θ) * Real.sin θ) *
          ((Polynomial.Chebyshev.U ℝ n).eval (Real.cos θ) * Real.sin θ) := by rw [h1]; ring
    _ = Real.sin (((m : ℤ) + 1) * θ) * Real.sin (((n : ℤ) + 1) * θ) := by rw [hU1, hU2]
    _ = (Real.cos ((((m : ℤ) - (n : ℤ)) : ℤ) * θ) -
          Real.cos ((((m : ℤ) + (n : ℤ) + 2) : ℤ) * θ)) * (1 / 2) := by simpa using htrig

/-- Orthonormality of the monic Chebyshev polynomials of the second kind `S_n` with respect to the
radius-two semicircle law `semicircleReal 0 1`. -/
theorem integral_chebyshev_S_mul_semicircleReal (m n : ℕ) :
    ∫ x, (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x
      ∂(TauCeti.Probability.semicircleReal 0 1) =
      if m = n then 1 else 0 := by
  rw [integral_semicircleReal_zero_one_eq_mul_sqrt]
  have hcomp : ∫ x in (-2 : ℝ)..2,
      (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x *
        √(4 - x ^ 2) =
      4 * ∫ u in (-1 : ℝ)..1,
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval u * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval u *
          √(1 - u ^ 2) := by
    have hmul := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
      (f := fun x ↦ (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x *
        (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x * √(4 - x ^ 2)) (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at hmul
    have hmul' : ∫ x in (-2 : ℝ)..2,
        (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x *
          √(4 - x ^ 2) =
        ∫ u in (-1 : ℝ)..1, (2 : ℝ) *
          ((Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (2 * u) *
            (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (2 * u) * √(4 - (2 * u) ^ 2)) := by
      rw [intervalIntegral.integral_const_mul]
      linarith
    rw [hmul', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hSm : (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (2 * u) =
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval u := by
      simpa [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using
        congrArg (fun p : Polynomial ℝ ↦ p.eval u)
          (Polynomial.Chebyshev.S_comp_two_mul_X (R := ℝ) (m : ℤ))
    have hSn : (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (2 * u) =
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval u := by
      simpa [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using
        congrArg (fun p : Polynomial ℝ ↦ p.eval u)
          (Polynomial.Chebyshev.S_comp_two_mul_X (R := ℝ) (n : ℤ))
    have hsq : √(4 - (2 * u) ^ 2) = 2 * √(1 - u ^ 2) := by
      rw [show 4 - (2 * u) ^ 2 = 4 * (1 - u ^ 2) by ring, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hSm, hSn, hsq]
    ring
  have hae_Ioo : ∀ᵐ u ∂volume, u ∈ Set.uIoc (-1 : ℝ) 1 → u ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.uIoc_of_le (by norm_num)]
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := MeasureTheory.measure_singleton (1 : ℝ)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩
  have hrewrite : ∫ u in (-1 : ℝ)..1,
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval u * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval u *
        √(1 - u ^ 2) =
      ∫ u in (-1 : ℝ)..1,
        (((Polynomial.Chebyshev.T ℝ ((m : ℤ) - (n : ℤ))).eval u -
          (Polynomial.Chebyshev.T ℝ ((m : ℤ) + (n : ℤ) + 2)).eval u) * (1 / 2)) *
          √((1 - u ^ 2)⁻¹) := by
    refine intervalIntegral.integral_congr_ae (hae_Ioo.mono fun u hu hmem ↦ ?_)
    have hIoo := hu hmem
    have hpos : 0 < 1 - u ^ 2 := by nlinarith [hIoo.1, hIoo.2]
    have hsqrt_ne : √(1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsqrt_eq : √(1 - u ^ 2) = (1 - u ^ 2) * (√(1 - u ^ 2))⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff hsqrt_ne, Real.mul_self_sqrt hpos.le]
    have hpoly := congrArg (fun p : Polynomial ℝ ↦ p.eval u) (one_sub_X_sq_mul_U_eq m n)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hpoly
    rw [Real.sqrt_inv]
    calc (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval u *
            (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval u * √(1 - u ^ 2)
        = ((1 - u ^ 2) * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval u *
            (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval u) * (√(1 - u ^ 2))⁻¹ := by
          conv_lhs => rw [hsqrt_eq]
          ring
      _ = (((Polynomial.Chebyshev.T ℝ ((m : ℤ) - (n : ℤ))).eval u -
            (Polynomial.Chebyshev.T ℝ ((m : ℤ) + (n : ℤ) + 2)).eval u) * (1 / 2)) *
            (√(1 - u ^ 2))⁻¹ := by rw [hpoly]
  rw [hcomp, hrewrite, ← Polynomial.Chebyshev.integral_measureT]
  have hTm : Integrable (fun u ↦ (Polynomial.Chebyshev.T ℝ ((m : ℤ) - (n : ℤ))).eval u)
      Polynomial.Chebyshev.measureT :=
    Polynomial.Chebyshev.integrable_measureT (Polynomial.continuous _).continuousOn
  have hTp : Integrable (fun u ↦ (Polynomial.Chebyshev.T ℝ ((m : ℤ) + (n : ℤ) + 2)).eval u)
      Polynomial.Chebyshev.measureT :=
    Polynomial.Chebyshev.integrable_measureT (Polynomial.continuous _).continuousOn
  have hpos_idx : (m : ℤ) + (n : ℤ) + 2 ≠ 0 := by positivity
  rw [integral_mul_const, integral_sub hTm hTp,
    Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero hpos_idx]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, ↓reduceIte, Polynomial.Chebyshev.integral_eval_T_real_measureT_zero,
      sub_zero]
    field_simp [Real.pi_ne_zero]
    ring
  · have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [hmn, Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero hne]

/-- **Lemma 3.1(a)** (`\eqref{Viennot5+}`): shifted semicircle moments of Chebyshev polynomials of
the second kind equal constant-weight Motzkin path sums:
`∫ x, S_m(x) S_n(x) (x + σ)^L d(semicircleReal 0 1)(x) = W^{(L)}_{m,n}(1, σ, 1)`. -/
theorem integral_chebyshev_S_mul_add_pow_semicircleReal (σ : ℝ) (L m n : ℕ) :
    ∫ x, (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x *
        (x + σ) ^ L ∂(TauCeti.Probability.semicircleReal 0 1) =
      motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n := by
  let p : ℕ → Polynomial ℝ := fun k ↦
    (Polynomial.Chebyshev.S ℝ (k : ℤ)).comp (Polynomial.X - Polynomial.C σ)
  let ν : Measure ℝ := (TauCeti.Probability.semicircleReal 0 1).map (fun x : ℝ ↦ x + σ)
  have hν_eq : ν = TauCeti.Probability.semicircleReal σ 1 := by
    have hfn : (fun x : ℝ ↦ x + σ) = fun x : ℝ ↦ σ + 1 * x := funext fun x ↦ by ring
    dsimp [ν]
    rw [hfn, TauCeti.Probability.map_affine_semicircleReal]
    norm_num
  have hp0 : p 0 = 1 := by simp [p]
  have hp1 : p 1 = (Polynomial.X - Polynomial.C σ) * Polynomial.C (1 : ℝ)⁻¹ := by simp [p]
  have hrec : ∀ k, Polynomial.X * p (k + 1) =
      Polynomial.C (1 : ℝ) * p (k + 2) + Polynomial.C σ * p (k + 1) +
        Polynomial.C (1 : ℝ) * p k := by
    intro k
    have hs := congrArg (fun q : Polynomial ℝ ↦ q.comp (Polynomial.X - Polynomial.C σ))
      (Polynomial.Chebyshev.S_add_two ℝ (k : ℤ))
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp] at hs
    have hk2 : ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) := by omega
    have hk1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [hk2, hk1] at hs
    change p (k + 2) = (Polynomial.X - Polynomial.C σ) * p (k + 1) - p k at hs
    simp only [map_one, one_mul]
    linear_combination -hs
  have horth : ∀ i j, ∫ y, (p i).eval y * (p j).eval y ∂ν =
      if i = j then ∏ k ∈ Finset.Icc 1 j, (1 : ℝ) / 1 else 0 := by
    intro i j
    dsimp [ν]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [p, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      add_sub_cancel_right, div_one, Finset.prod_const_one]
    exact integral_chebyshev_S_mul_semicircleReal i j
  have hint : ∀ K i j, Integrable (fun y ↦ (p i).eval y * (p j).eval y * y ^ K) ν := by
    intro K i j
    rw [hν_eq]
    have hsupp : (TauCeti.Probability.semicircleReal σ 1).support ⊆ Set.Icc (σ - 2) (σ + 2) := by
      simp [TauCeti.Probability.support_semicircleReal]
    have hae : ∀ᵐ y ∂(TauCeti.Probability.semicircleReal σ 1), y ∈ Set.Icc (σ - 2) (σ + 2) :=
      (ae_iff.mpr Measure.measure_compl_support).mono fun _ hy ↦ hsupp hy
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact (by fun_prop : Continuous fun y ↦
      (p i).eval y * (p j).eval y * y ^ K).continuousOn.integrableOn_Icc
  have hv := integral_orthogonal_mul_pow_eq_motzkinWeightSum₃ (a := fun _ ↦ 1) (b := fun _ ↦ σ)
    (c := fun _ ↦ 1) (fun _ ↦ one_ne_zero) p hp0 hp1 hrec horth hint L m n
  dsimp [ν] at hv
  rw [integral_map (by fun_prop) (by fun_prop)] at hv
  simp only [p, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    add_sub_cancel_right, div_one, Finset.prod_const_one, one_mul,
    motzkinWeightSum₃_const_eq] at hv
  exact hv

/-- Interval-integral form of Lemma 3.1(a) (`\eqref{Viennot5+}`):
`(2π)⁻¹ ∫_{-2}^2 S_m(x) S_n(x) (x + σ)^L √(4 - x^2) dx = W^{(L)}_{m,n}(1, σ, 1)`. -/
theorem intervalIntegral_chebyshev_S_mul_add_pow (σ : ℝ) (L m n : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ x in (-2 : ℝ)..2,
        (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x *
          (x + σ) ^ L * √(4 - x ^ 2) =
      motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n := by
  rw [← integral_semicircleReal_zero_one_eq_mul_sqrt]
  exact integral_chebyshev_S_mul_add_pow_semicircleReal σ L m n

/-- Chebyshev generating series `Φ_α(z, x) = ∑' n, α_n z^n S_n(x)` (`\eqref{Phi-alpha}`). -/
@[expose] def chebyshevGeneratingPhi (α : ℕ → ℝ) (z x : ℝ) : ℝ :=
  ∑' n : ℕ, α n * z ^ n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x

theorem chebyshevGeneratingPhi_def (α : ℕ → ℝ) (z x : ℝ) :
    chebyshevGeneratingPhi α z x =
      ∑' n : ℕ, α n * z ^ n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x := rfl

/-- Integral generating function `M_{α,β,L}(z₀, z₁)` for the joint endpoint distribution of a
random Motzkin path (`\eqref{ZL-g}`). -/
@[expose] def motzkinGeneratingM (α β : ℕ → ℝ) (σ : ℝ) (L : ℕ) (z₀ z₁ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ x in (-2 : ℝ)..2,
    chebyshevGeneratingPhi α z₀ x * chebyshevGeneratingPhi β z₁ x * (x + σ) ^ L * √(4 - x ^ 2)

theorem motzkinGeneratingM_def (α β : ℕ → ℝ) (σ : ℝ) (L : ℕ) (z₀ z₁ : ℝ) :
    motzkinGeneratingM α β σ L z₀ z₁ =
      (2 * Real.pi)⁻¹ * ∫ x in (-2 : ℝ)..2,
        chebyshevGeneratingPhi α z₀ x * chebyshevGeneratingPhi β z₁ x *
          (x + σ) ^ L * √(4 - x ^ 2) :=
  rfl

/-- Semicircle expectation representation of `motzkinGeneratingM`. -/
theorem motzkinGeneratingM_eq_integral_semicircleReal
    (α β : ℕ → ℝ) (σ : ℝ) (L : ℕ) (z₀ z₁ : ℝ) :
    motzkinGeneratingM α β σ L z₀ z₁ =
      ∫ x, chebyshevGeneratingPhi α z₀ x * chebyshevGeneratingPhi β z₁ x * (x + σ) ^ L
        ∂(TauCeti.Probability.semicircleReal 0 1) :=
  (integral_semicircleReal_zero_one_eq_mul_sqrt _).symm

private lemma summable_of_summable_nat_mul {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n)) : Summable α := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n : ℕ ↦ hα (n + 1)) (fun n : ℕ ↦ ?_)
    ((summable_nat_add_iff 1).mpr hs)
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hαn : 0 ≤ α (n + 1) := hα (n + 1)
  nlinarith

private lemma summable_mul_add_one {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n)) :
    Summable (fun n : ℕ ↦ α n * ((n : ℝ) + 1)) := by
  have hsum : (fun n : ℕ ↦ α n * ((n : ℝ) + 1)) = fun n : ℕ ↦ (n : ℝ) * α n + α n :=
    funext fun n : ℕ ↦ by ring
  rw [hsum]
  exact hs.add (summable_of_summable_nat_mul hα hs)

private lemma summable_chebyshev_term {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n)) {z x : ℝ} (hz : |z| ≤ 1)
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    Summable (fun n : ℕ ↦ |α n * z ^ n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n : ℕ ↦ ?_)
    (summable_mul_add_one hα hs)
  rw [abs_mul, abs_mul, abs_of_nonneg (hα n), abs_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg z) hz) (hα n))
    (abs_chebyshev_S_eval_le hx n) (abs_nonneg _) (mul_nonneg (hα n) zero_le_one)).trans
    (le_of_eq (by ring))

/-- Series expansion `M_{α,β,L}(z₀, z₁) = ∑' (m, n), α_m z₀^m W^{(L)}_{m,n} β_n z₁^n`. -/
theorem motzkinGeneratingM_eq_tsum {σ : ℝ} (hσ : 0 ≤ σ) {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n)) (hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n))
    (L : ℕ) {z₀ z₁ : ℝ} (hz₀ : |z₀| ≤ 1) (hz₁ : |z₁| ≤ 1) :
    motzkinGeneratingM α β σ L z₀ z₁ =
      ∑' p : ℕ × ℕ, (α p.1 * z₀ ^ p.1) *
        motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L p.1 p.2 * (β p.2 * z₁ ^ p.2) := by
  rw [motzkinGeneratingM_eq_integral_semicircleReal]
  let μ : Measure ℝ := TauCeti.Probability.semicircleReal 0 1
  let F : ℕ × ℕ → ℝ → ℝ := fun q x ↦
    (α q.1 * z₀ ^ q.1 * (β q.2 * z₁ ^ q.2)) *
      ((Polynomial.Chebyshev.S ℝ (q.1 : ℤ)).eval x *
        (Polynomial.Chebyshev.S ℝ (q.2 : ℤ)).eval x * (x + σ) ^ L)
  have hae_Icc : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2 := by
    simpa [μ] using TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1
  have hae_eq : ∀ᵐ x ∂μ, chebyshevGeneratingPhi α z₀ x * chebyshevGeneratingPhi β z₁ x *
      (x + σ) ^ L = ∑' q : ℕ × ℕ, F q x := by
    filter_upwards [hae_Icc] with x hx
    have h1 := summable_chebyshev_term hα hsα hz₀ hx
    have h2 := summable_chebyshev_term hβ hsβ hz₁ hx
    have hprod : Summable (fun q : ℕ × ℕ ↦
        (α q.1 * z₀ ^ q.1 * (Polynomial.Chebyshev.S ℝ (q.1 : ℤ)).eval x) *
          (β q.2 * z₁ ^ q.2 * (Polynomial.Chebyshev.S ℝ (q.2 : ℤ)).eval x)) :=
      Summable.of_abs ((h1.mul_of_nonneg h2 (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).congr
        fun q ↦ (abs_mul _ _).symm)
    rw [chebyshevGeneratingPhi_def, chebyshevGeneratingPhi_def,
      (Summable.of_abs h1).tsum_mul_tsum (Summable.of_abs h2) hprod, ← tsum_mul_right]
    exact tsum_congr fun q ↦ by dsimp [F]; ring
  have hF_int : ∀ q : ℕ × ℕ, Integrable (F q) μ := fun q ↦ by
    have hsupp : μ.support ⊆ Set.Icc (-2) 2 := by
      simp [μ, TauCeti.Probability.support_semicircleReal]
    have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2) 2 :=
      (ae_iff.mpr Measure.measure_compl_support).mono fun _ hx ↦ hsupp hx
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact (by dsimp [F]; fun_prop : Continuous (F q)).continuousOn.integrableOn_Icc
  let M : ℝ := (2 + σ) ^ L *
    ((∑' n : ℕ, α n * ((n : ℝ) + 1)) * (∑' m : ℕ, β m * ((m : ℝ) + 1)))
  have hmaj : Summable (fun q : ℕ × ℕ ↦
      (2 + σ) ^ L * ((α q.1 * ((q.1 : ℝ) + 1)) * (β q.2 * ((q.2 : ℝ) + 1)))) :=
    ((summable_mul_add_one hα hsα).mul_of_nonneg (summable_mul_add_one hβ hsβ)
      (fun n : ℕ ↦ mul_nonneg (hα n) (by positivity))
      (fun m : ℕ ↦ mul_nonneg (hβ m) (by positivity))).mul_left ((2 + σ) ^ L)
  have h_lt : ∑' q : ℕ × ℕ, ∫⁻ x, ‖F q x‖ₑ ∂μ < ∞ := by
    rw [← lintegral_tsum (fun q ↦ (hF_int q).1.eNorm)]
    have hae_bd : ∀ᵐ x ∂μ, ∑' q : ℕ × ℕ, ‖F q x‖ₑ ≤ ENNReal.ofReal M := by
      filter_upwards [hae_Icc] with x hx
      simp_rw [Real.eNorm_eq_ofReal_abs]
      have hterm : ∀ q : ℕ × ℕ, |F q x| ≤
          (2 + σ) ^ L * ((α q.1 * ((q.1 : ℝ) + 1)) * (β q.2 * ((q.2 : ℝ) + 1))) := by
        intro q
        dsimp [F]
        simp only [abs_mul, abs_of_nonneg (hα q.1), abs_of_nonneg (hβ q.2), abs_pow]
        have hxσ : |x + σ| ≤ 2 + σ := by
          rw [abs_le]
          constructor <;> linarith [hx.1, hx.2]
        have h1 : α q.1 * |z₀| ^ q.1 * |(Polynomial.Chebyshev.S ℝ (q.1 : ℤ)).eval x| ≤
            α q.1 * ((q.1 : ℝ) + 1) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg z₀) hz₀) (hα q.1))
            (abs_chebyshev_S_eval_le hx q.1) (abs_nonneg _)
            (mul_nonneg (hα q.1) zero_le_one)).trans (le_of_eq (by ring))
        have h2 : β q.2 * |z₁| ^ q.2 * |(Polynomial.Chebyshev.S ℝ (q.2 : ℤ)).eval x| ≤
            β q.2 * ((q.2 : ℝ) + 1) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg z₁) hz₁) (hβ q.2))
            (abs_chebyshev_S_eval_le hx q.2) (abs_nonneg _)
            (mul_nonneg (hβ q.2) zero_le_one)).trans (le_of_eq (by ring))
        have h12 : (α q.1 * |z₀| ^ q.1 * |(Polynomial.Chebyshev.S ℝ (q.1 : ℤ)).eval x|) *
            (β q.2 * |z₁| ^ q.2 * |(Polynomial.Chebyshev.S ℝ (q.2 : ℤ)).eval x|) ≤
            (α q.1 * ((q.1 : ℝ) + 1)) * (β q.2 * ((q.2 : ℝ) + 1)) :=
          mul_le_mul h1 h2
            (mul_nonneg (mul_nonneg (hβ q.2) (pow_nonneg (abs_nonneg z₁) _)) (abs_nonneg _))
            (mul_nonneg (hα q.1) (by positivity))
        calc α q.1 * |z₀| ^ q.1 * (β q.2 * |z₁| ^ q.2) *
              (|(Polynomial.Chebyshev.S ℝ (q.1 : ℤ)).eval x| *
                |(Polynomial.Chebyshev.S ℝ (q.2 : ℤ)).eval x| * |x + σ| ^ L)
            = |x + σ| ^ L *
                ((α q.1 * |z₀| ^ q.1 * |(Polynomial.Chebyshev.S ℝ (q.1 : ℤ)).eval x|) *
                  (β q.2 * |z₁| ^ q.2 * |(Polynomial.Chebyshev.S ℝ (q.2 : ℤ)).eval x|)) := by ring
          _ ≤ (2 + σ) ^ L * ((α q.1 * ((q.1 : ℝ) + 1)) * (β q.2 * ((q.2 : ℝ) + 1))) :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxσ L) h12
                (mul_nonneg
                  (mul_nonneg (mul_nonneg (hα q.1) (pow_nonneg (abs_nonneg z₀) _)) (abs_nonneg _))
                  (mul_nonneg (mul_nonneg (hβ q.2) (pow_nonneg (abs_nonneg z₁) _)) (abs_nonneg _)))
                (pow_nonneg (by linarith) L)
      have habs_sum : Summable (fun q : ℕ × ℕ ↦ |F q x|) :=
        Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm hmaj
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) habs_sum]
      refine ENNReal.ofReal_le_ofReal ((habs_sum.tsum_le_tsum hterm hmaj).trans_eq ?_)
      rw [tsum_mul_left, ← (summable_mul_add_one hα hsα).tsum_mul_tsum
        (summable_mul_add_one hβ hsβ) ((summable_mul_add_one hα hsα).mul_of_nonneg
          (summable_mul_add_one hβ hsβ) (fun n : ℕ ↦ mul_nonneg (hα n) (by positivity))
          (fun m : ℕ ↦ mul_nonneg (hβ m) (by positivity)))]
    exact (lintegral_mono_ae hae_bd).trans_lt (by simp)
  rw [integral_congr_ae hae_eq, integral_tsum (fun q ↦ (hF_int q).1) h_lt.ne]
  refine tsum_congr fun q ↦ ?_
  dsimp [F]
  rw [integral_const_mul, integral_chebyshev_S_mul_add_pow_semicircleReal]
  ring

/-- Equality `C_{α,β,L} = M_{α,β,L}(1, 1)` between the constant-weight Motzkin partition function
and the integral generating function evaluated at `(1, 1)`. -/
theorem motzkinConstNormConst_eq_motzkinGeneratingM {σ : ℝ} (hσ : 0 ≤ σ) {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n)) (hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n))
    (L : ℕ) :
    motzkinConstNormConst α β σ L = motzkinGeneratingM α β σ L 1 1 := by
  rw [motzkinGeneratingM_eq_tsum hσ hα hβ hsα hsβ L (by norm_num) (by norm_num),
    motzkinConstNormConst_def]
  exact tsum_congr fun p ↦ by simp

/-- **Lemma 3.1(b)** (`\eqref{Ends-g}`): joint probability generating function of the endpoints
`(γ_0^{(L)}, γ_L^{(L)})` of a constant-weight random Motzkin path:
`E[z₀^{γ_0^{(L)}} z₁^{γ_L^{(L)}}] = M_{α,β,L}(z₀, z₁) / M_{α,β,L}(1, 1)`. -/
theorem integral_endpoints_zpow_eq_div_motzkinGeneratingM {σ : ℝ} (hσ : 0 < σ) {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n)) (hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n))
    {L m₀ n₀ : ℕ} (hα0 : 0 < α m₀) (hβ0 : 0 < β n₀)
    (hle : Int.natAbs ((m₀ : ℤ) - n₀) ≤ L) {z₀ z₁ : ℝ} (hz₀ : |z₀| ≤ 1) (hz₁ : |z₁| ≤ 1) :
    ∫ γ, z₀ ^ γ.1 * z₁ ^ γ.2.1
        ∂(motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L) =
      motzkinGeneratingM α β σ L z₀ z₁ / motzkinGeneratingM α β σ L 1 1 := by
  have hsα₀ := summable_of_summable_nat_mul hα hsα
  have hsβ₀ := summable_of_summable_nat_mul hβ hsβ
  have hs_pair := summable_motzkinNormConst_of_const hσ.le hα hβ hsα₀ hsβ₀ L
  have hnn : ∀ γ : MotzkinPathSpace L,
      0 ≤ α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) γ.2.2 * β γ.2.1 :=
    fun γ ↦ mul_nonneg (mul_nonneg (hα γ.1)
      (motzkinPathWeight₃_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ.le)
        (fun _ ↦ zero_le_one) γ.2.2)) (hβ γ.2.1)
  have hs_path : Summable (fun γ : MotzkinPathSpace L ↦
      α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) γ.2.2 * β γ.2.1) :=
    summable_motzkinPathSpace_weight_of_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ.le)
      (fun _ ↦ zero_le_one) hα hβ (by simpa only [motzkinWeightSum₃_const_eq] using hs_pair)
  have hpos : 0 < motzkinNormConst (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L :=
    motzkinConstNormConst_pos_of_pos hσ hα hβ hs_pair hα0 hβ0 hle
  have hbdd : ∀ γ : MotzkinPathSpace L, |z₀ ^ γ.1 * z₁ ^ γ.2.1| ≤ 1 := fun γ ↦ by
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg z₀) hz₀) (pow_le_one₀ (abs_nonneg z₁) hz₁)
      (pow_nonneg (abs_nonneg z₁) _) zero_le_one).trans (le_of_eq (mul_one 1))
  have hint : Integrable (fun γ : MotzkinPathSpace L ↦ z₀ ^ γ.1 * z₁ ^ γ.2.1)
      (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L) :=
    integrable_motzkinPathMeasure_of_bdd hnn hpos hs_path (B := 1) hbdd
  have hs_prod : Summable (fun γ : MotzkinPathSpace L ↦
      α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) γ.2.2 * β γ.2.1 *
        (z₀ ^ γ.1 * z₁ ^ γ.2.1)) :=
    Summable.of_norm_bounded hs_path fun γ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn γ)]
      exact mul_le_of_le_one_right (hnn γ) (hbdd γ)
  rw [integral_motzkinPathMeasure hnn hpos hs_path hint,
    tsum_motzkinPathSpace_eq_tsum_prod hs_prod]
  have hnum : (∑' p : ℕ × ℕ, ∑ ω : MotzkinPath L p.1 p.2,
      α p.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) ω * β p.2 *
        (z₀ ^ p.1 * z₁ ^ p.2)) = motzkinGeneratingM α β σ L z₀ z₁ := by
    rw [motzkinGeneratingM_eq_tsum hσ.le hα hβ hsα hsβ L hz₀ hz₁]
    refine tsum_congr fun p ↦ ?_
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, motzkinPathWeight₃_const_eq, motzkinWeightSum_def]
    ring
  rw [hnum, ← motzkinConstNormConst_eq_motzkinGeneratingM hσ.le hα hβ hsα hsβ L]

/-- Eventual (`L → ∞`) form of Lemma 3.1(b) (`\eqref{Ends-g}`). -/
theorem eventually_integral_endpoints_zpow_eq_div_motzkinGeneratingM {σ : ℝ} (hσ : 0 < σ)
    {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hsα : Summable (fun n : ℕ ↦ (n : ℝ) * α n)) (hsβ : Summable (fun n : ℕ ↦ (n : ℝ) * β n))
    (hm₀ : ∃ m₀, 0 < α m₀) (hn₀ : ∃ n₀, 0 < β n₀) {z₀ z₁ : ℝ} (hz₀ : |z₀| ≤ 1) (hz₁ : |z₁| ≤ 1) :
    ∀ᶠ L : ℕ in atTop,
      ∫ γ, z₀ ^ γ.1 * z₁ ^ γ.2.1
          ∂(motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α β L) =
        motzkinGeneratingM α β σ L z₀ z₁ / motzkinGeneratingM α β σ L 1 1 := by
  rcases hm₀, hn₀ with ⟨⟨m₀, hα0⟩, ⟨n₀, hβ0⟩⟩
  exact eventually_atTop.mpr ⟨Int.natAbs ((m₀ : ℤ) - n₀), fun L hL ↦
    integral_endpoints_zpow_eq_div_motzkinGeneratingM hσ hα hβ hsα hsβ hα0 hβ0 hL hz₀ hz₁⟩

end Papers.arxiv_2304_00924

end
