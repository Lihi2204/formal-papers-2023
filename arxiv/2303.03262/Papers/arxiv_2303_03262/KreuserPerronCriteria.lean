module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, "The
   mathematical foundations of the asymptotic iteration method", arXiv:2303.03262 (v1),
   https://arxiv.org/abs/2303.03262, DOI: https://doi.org/10.1002/mma.9154. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03262.ContinuedFractionCriteria
public import PaperLib.Analysis.DifferenceEquation.PoincarePerron

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kreuser–Perron Power-Growth Criteria for Minimal Solutions and AIM Convergence

Formalization of the Kreuser–Perron power-growth criteria in Section 4.2, Case 4 of Davide Batic
and Marek Nowakowski, *The mathematical foundations of the asymptotic iteration method*
(`arXiv:2303.03262`), covering three-term recurrences `x (n + 2) = p n * x (n + 1) + q n * x n`
with asymptotic power-law coefficients `p n / n ^ σ → a` and `q n / n ^ τ → b` (`a ≠ 0`, `b ≠ 0`,
`∀ n, q n ≠ 0`), their pointwise smooth AIM ODE specializations, and verified counterexamples to
the compiled source discrepancies, proved under standard Lean axioms.

## Main declarations

* `tendsto_ratio_div_const_rpow_iff`, `tendsto_succ_ratio_div_rpow`: equivalence between
  `u (n + 1) / (n ^ γ * u n) → c` and normalized ratio convergence
  `(u (n + 1) / u n) / (c * n ^ γ) → 1`, plus index-shift invariance
  `u (n + 2) / (n ^ γ * u (n + 1)) → c`.
* `case_4a_repaired_kreuser_perron`, `case_4a_aim`: repaired super-critical Kreuser–Perron
  criterion (`τ / 2 < σ`), producing a global fundamental basis `(xPlus, xMinus)` with dominant
  limit `+a`, subdominant exponent `τ - σ` and limit `-b / a`, minimality of `xPlus`, and
  Pincherle convergence of `aimApprox p q` and `aimS / aimLambda`.
* `kreuser_char_roots_iff_vieta`, `complex_vieta_norm_ne_iff`, `complex_quad_roots_norm_ne_iff`:
  Vieta equivalence for distinct roots of `r ^ 2 - a * r - b = 0` and real discriminant criterion
  characterizing when the two complex roots have distinct moduli (`0 < a ^ 2 + 4 * b ∧ a ≠ 0`,
  forcing both roots to be real).
* `case_4b_repaired_kreuser_perron`, `case_4b_repaired_complex`, `case_4b_aim`: repaired balanced
  Kreuser–Perron criterion (`σ = τ / 2`) over `ℝ` and `ℂ` and its pointwise smooth AIM ODE
  specialization.
* `aimP_inv_neg_pos`, `aimQ_inv_neg_pos`, `case_4a_erratum_aim_ode_counterexample`: exact smooth
  non-constant AIM ODE witness `lam₀ x = -1 / x`, `s₀ x = 1 / x` on `(0, ∞)` establishing closed
  forms `p_n(x) = -(n + 1) / x`, `q_n(x) = 1 / x` and refuting both the `-a` dominant-sign claim
  and the `σ - τ` subdominant-exponent claim in Case 4(a).
* `case_4b_erratum_counterexample`, `case_4b_erratum_aim_ode_counterexample`: explicit factorial
  power-growth system `p n = n + 2`, `q n = 2 (n + 2) (n + 1)` with global basis `(-1)^n n!`,
  `2^n n!` (plus smooth constant-coefficient AIM ODE companion `lam₀ ≡ 1`, `s₀ ≡ 2`) refuting the
  polynomial `λ ^ 2 + σ * λ + τ = 0`, the exponent `τ` on the second branch, and the minimality
  claim for the larger-modulus root in Case 4(b).

## Source correspondence

- `main.tex`, Section 4.2, Case 4(a) (lines 629–642):
  `tendsto_ratio_div_const_rpow_iff`, `tendsto_succ_ratio_div_rpow`,
  `case_4a_repaired_kreuser_perron`, `case_4a_aim`, `aimP_inv_neg_pos`, `aimQ_inv_neg_pos`,
  `case_4a_erratum_aim_ode_counterexample`.
- `main.tex`, Section 4.2, Case 4(b) (lines 643–650):
  `kreuser_char_roots_iff_vieta`, `complex_vieta_norm_ne_iff`, `complex_quad_roots_norm_ne_iff`,
  `case_4b_repaired_kreuser_perron`, `case_4b_repaired_complex`, `case_4b_aim`,
  `case_4b_erratum_counterexample`, `case_4b_erratum_aim_ode_counterexample`.

## Formalization Notes

- In Section 4.2, Case 4(a) (lines 636–642), for `\ref{3rr}` (`x_{n} - p_n x_{n-1} - q_n x_{n-2}
  = 0`) with `p_n ≈ a n^σ`, `q_n ≈ b n^τ`, and `σ > τ / 2`, line 639 states the dominant ratio
  asymptotic with a minus sign (`-a(x) n^{σ(x)}` instead of `+a(x) n^{σ(x)}`), and line 640 states
  the subdominant exponent with reversed sign (`n^{σ(x) - τ(x)}` instead of `n^{τ(x) - σ(x)}`). On
  the smooth AIM ODE `y'' = (-1 / x) y' + (1 / x) y` on `(0, ∞)`, where `p_n(x) = -(n + 1) / x`
  (`a(x) = -1 / x`, `σ = 1`) and `q_n(x) = 1 / x` (`b(x) = 1 / x`, `τ = 0`), no global solution
  satisfies either displayed limit (`case_4a_erratum_aim_ode_counterexample`), while the repaired
  criterion holds (`case_4a_repaired_kreuser_perron`, `case_4a_aim`).
- In Section 4.2, Case 4(b) (lines 644–649), for `σ(x) = τ(x) / 2`, line 644 defines `r_±(x)` as
  roots of `λ^2 + σ(x) λ + τ(x) = 0` (using the exponents `σ, τ` instead of the asymptotic
  coefficients of `λ^2 - a(x) λ - b(x) = 0`), line 647 assigns growth exponent `τ(x)` instead of
  `σ(x)` to `x_{+,n}`, and line 649 asserts that `x_{+,n}` (ordered with larger modulus
  `|r_+| > |r_-|`) is minimal rather than `x_{-,n}` (smaller modulus). All three statements are
  refuted on `p_n = n + 2`, `q_n = 2(n + 2)(n + 1)` (`a = 1, b = 2, σ = 1, τ = 2`) and on the
  smooth AIM ODE `λ₀ ≡ 1, s₀ ≡ 2` (`case_4b_erratum_counterexample`,
  `case_4b_erratum_aim_ode_counterexample`), while `case_4b_repaired_kreuser_perron`,
  `case_4b_repaired_complex`, and `case_4b_aim` establish the sharp criterion.
-/

public section

namespace Papers.arxiv_2303_03262

open DifferenceEquation Filter Set Topology
open scoped ContDiff

/-! ### 1. Power-Growth Ratio Normalization and Global Basis Extension -/

/-- Equivalence between `u (n + 1) / (n ^ γ * u n) → c` and normalized ratio convergence
`(u (n + 1) / u n) / (c * n ^ γ) → 1` for a nonzero real constant `c`. -/
theorem tendsto_ratio_div_const_rpow_iff {u : ℕ → ℝ} {c γ : ℝ} (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦ (u (n + 1) / u n) / (c * (n : ℝ) ^ γ)) atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ ↦ u (n + 1) / ((n : ℝ) ^ γ * u n)) atTop (𝓝 c) := by
  have hfun : (fun n : ℕ ↦ (u (n + 1) / u n) / (c * (n : ℝ) ^ γ)) =
      fun n : ℕ ↦ (u (n + 1) / ((n : ℝ) ^ γ * u n)) / c := by
    ext n; rw [div_div, div_div, show u n * (c * (n : ℝ) ^ γ) = (n : ℝ) ^ γ * u n * c by ring]
  rw [hfun]
  exact ⟨fun h ↦ by simpa only [one_mul] using (h.mul_const c).congr fun _ ↦ div_mul_cancel₀ _ hc,
    fun h ↦ by simpa only [div_self hc] using h.div_const c⟩

/-- Shifting the numerator and denominator index by `1` preserves power-scaled ratio limits
`u (n + 1) / (n ^ γ * u n) → c`, because `((n + 1) / n) ^ γ → 1`. -/
theorem tendsto_succ_ratio_div_rpow {u : ℕ → ℝ} {c γ : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ u (n + 1) / ((n : ℝ) ^ γ * u n)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ u (n + 2) / ((n : ℝ) ^ γ * u (n + 1))) atTop (𝓝 c) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_one_div_atTop_nhds_zero_nat
  have hrpow : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / (n : ℝ)) ^ γ) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 γ (Or.inl one_ne_zero)).tendsto.comp h1
  have hmul : Tendsto (fun n : ℕ ↦
      (u (n + 2) / (((n + 1 : ℕ) : ℝ) ^ γ * u (n + 1))) * (1 + (1 : ℝ) / (n : ℝ)) ^ γ)
      atTop (𝓝 c) := by
    simpa only [Function.comp_def, mul_one] using (hu.comp (tendsto_add_atTop_nat 1)).mul hrpow
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hratio : 1 + (1 : ℝ) / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    push_cast; field_simp [hn_pos.ne']
  rw [hratio, Real.div_rpow (by positivity) hn_pos.le]
  field_simp [(Real.rpow_pos_of_pos (by positivity) γ).ne', (Real.rpow_pos_of_pos hn_pos γ).ne']

private lemma extend_tail_fundamental_basis {K : Type*} [RCLike K] {p q ψ₀ u₀ : ℕ → K} {N : ℕ}
    (hq_ne : ∀ n : ℕ, q n ≠ 0) (hψ₀ : IsOrderTwoSolFrom p q N ψ₀)
    (hu₀ : IsOrderTwoSolFrom p q N u₀) (hψ₀_nz : ∀ n : ℕ, N ≤ n → ψ₀ n ≠ 0)
    (hu₀_nz : ∀ n : ℕ, N ≤ n → u₀ n ≠ 0)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ₀ n / u₀ n) atTop (𝓝 0)) :
    let ψ := extendFromTail p q N ψ₀
    let u := extendFromTail p q N u₀
    IsOrderTwoSol p q ψ ∧ IsOrderTwoSol p q u ∧ casoratian ψ u 0 ≠ 0 ∧
      (∀ n : ℕ, N ≤ n → ψ n ≠ 0 ∧ u n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ n / u n) atTop (𝓝 0) ∧ IsMinimalSol p q ψ := by
  intro ψ u
  have hψ_sol := isOrderTwoSol_extendFromTail (fun k _ ↦ hq_ne k) hψ₀
  have hu_sol := isOrderTwoSol_extendFromTail (fun k _ ↦ hq_ne k) hu₀
  have h_nz : ∀ n : ℕ, N ≤ n → ψ n ≠ 0 ∧ u n ≠ 0 := fun n hn ↦ by
    dsimp only [ψ, u]
    rw [extendFromTail_eq_of_le p q N ψ₀ hn, extendFromTail_eq_of_le p q N u₀ hn]
    exact ⟨hψ₀_nz n hn, hu₀_nz n hn⟩
  have hdiv_ext : Tendsto (fun n : ℕ ↦ ψ n / u n) atTop (𝓝 0) :=
    hdiv.congr' <| by
      filter_upwards [eventually_ge_atTop N] with n hn
      dsimp only [ψ, u]
      rw [extendFromTail_eq_of_le p q N ψ₀ hn, extendFromTail_eq_of_le p q N u₀ hn]
  have huev : ∀ᶠ n in atTop, u n ≠ 0 := eventually_atTop.mpr ⟨N, fun n hn ↦ (h_nz n hn).2⟩
  exact ⟨hψ_sol, hu_sol,
    casoratian_ne_zero_of_tendsto_div_zero (hψ_sol.isOrderTwoSolFrom 0)
      (hu_sol.isOrderTwoSolFrom 0) ⟨N, Nat.zero_le N, (h_nz N le_rfl).1⟩ huev hdiv_ext,
    h_nz, hdiv_ext,
    isMinimalSol_of_tendsto_div_zero hψ_sol hu_sol ⟨N, (h_nz N le_rfl).1⟩ huev hdiv_ext⟩

private lemma tendsto_extendFromTail_rpow_ratio {K : Type*} [RCLike K] {p q u₀ : ℕ → K} {N : ℕ}
    {c : K} {γ : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ u₀ (n + 1) / ((RCLike.ofReal ((n : ℝ) ^ γ) : K) * u₀ n))
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ extendFromTail p q N u₀ (n + 1) /
      ((RCLike.ofReal ((n : ℝ) ^ γ) : K) * extendFromTail p q N u₀ n)) atTop (𝓝 c) :=
  hu.congr' <| by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [extendFromTail_eq_of_le p q N u₀ hn,
      extendFromTail_eq_of_le p q N u₀ (Nat.le_succ_of_le hn)]

/-! ### 2. Super-Critical Kreuser–Perron Criterion (`τ / 2 < σ`, Case 4(a)) -/

/-- **Super-critical Kreuser–Perron minimal-solution and continued-fraction criterion**: when
`p n / n ^ σ → a ≠ 0`, `q n / n ^ τ → b ≠ 0`, `τ / 2 < σ`, and `q n ≠ 0` for all `n`, the
recurrence `x (n + 2) = p n * x (n + 1) + q n * x n` admits a global fundamental basis
`(xPlus, xMinus)` such that `xMinus (n + 1) / (n ^ σ * xMinus n) → a`,
`xPlus (n + 1) / (n ^ (τ - σ) * xPlus n) → -b / a`, `xPlus` is minimal, and `xPlus 0 ≠ 0` implies
`aimApprox p q → -(xPlus 1 / xPlus 0)`. -/
theorem case_4a_repaired_kreuser_perron {p q : ℕ → ℝ} {a b σ τ : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hστ : τ / 2 < σ)
    (hp : Tendsto (fun n : ℕ ↦ p n / (n : ℝ) ^ σ) atTop (𝓝 a))
    (hq : Tendsto (fun n : ℕ ↦ q n / (n : ℝ) ^ τ) atTop (𝓝 b)) (hq_ne : ∀ n : ℕ, q n ≠ 0) :
    ∃ (N : ℕ) (xPlus xMinus : ℕ → ℝ),
      IsOrderTwoSol p q xPlus ∧ IsOrderTwoSol p q xMinus ∧ casoratian xPlus xMinus 0 ≠ 0 ∧
      (∀ n : ℕ, N ≤ n → xPlus n ≠ 0 ∧ xMinus n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ xMinus (n + 1) / ((n : ℝ) ^ σ * xMinus n)) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ ↦ (xMinus (n + 1) / xMinus n) / (a * (n : ℝ) ^ σ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ xPlus (n + 1) / ((n : ℝ) ^ (τ - σ) * xPlus n)) atTop (𝓝 (-b / a)) ∧
      Tendsto (fun n : ℕ ↦ (xPlus (n + 1) / xPlus n) / ((-b / a) * (n : ℝ) ^ (τ - σ)))
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ xPlus n / xMinus n) atTop (𝓝 0) ∧ IsMinimalSol p q xPlus ∧
      (xPlus 0 ≠ 0 → (∀ᶠ n in atTop, aimPartDen p q n ≠ 0) ∧
        Tendsto (aimApprox p q) atTop (𝓝 (-(xPlus 1 / xPlus 0)))) := by
  obtain ⟨N, ψ₀, u₀, hψ₀, hu₀, hψ₀_nz, hu₀_nz, hψ₀_rat, hu₀_rat, hdiv, _⟩ :=
    exists_kreuser_perron_gt (K := ℝ) ha hb hστ hp hq
  obtain ⟨hPlus_sol, hMinus_sol, hW, h_nz, hdiv_ext, hmin⟩ :=
    extend_tail_fundamental_basis hq_ne hψ₀ hu₀ hψ₀_nz hu₀_nz hdiv
  have hMinus_rat : Tendsto (fun n : ℕ ↦ extendFromTail p q N u₀ (n + 1) /
      ((n : ℝ) ^ σ * extendFromTail p q N u₀ n)) atTop (𝓝 a) := by
    simpa using tendsto_extendFromTail_rpow_ratio (p := p) (q := q) (N := N) hu₀_rat
  have hPlus_rat : Tendsto (fun n : ℕ ↦ extendFromTail p q N ψ₀ (n + 1) /
      ((n : ℝ) ^ (τ - σ) * extendFromTail p q N ψ₀ n)) atTop (𝓝 (-b / a)) := by
    simpa using tendsto_extendFromTail_rpow_ratio (p := p) (q := q) (N := N) hψ₀_rat
  have hba_ne : -b / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  exact ⟨N, _, _, hPlus_sol, hMinus_sol, hW, h_nz, hMinus_rat,
    (tendsto_ratio_div_const_rpow_iff ha).mpr hMinus_rat, hPlus_rat,
    (tendsto_ratio_div_const_rpow_iff hba_ne).mpr hPlus_rat, hdiv_ext, hmin,
    fun hx0 ↦ theorem_4_3_repaired_pincherle hmin hx0⟩

/-- **Pointwise AIM ODE super-critical Kreuser–Perron criterion**: for smooth ODE coefficients
`lam₀, s₀` on an open set `I` with nonvanishing `aimQ` on `I`, if on `ℐ ⊆ I` the elimination
coefficients satisfy `aimP lam₀ s₀ n x / n ^ (σ x) → a x ≠ 0` and
`aimQ lam₀ s₀ n x / n ^ (τ x) → b x ≠ 0` with `τ x / 2 < σ x`, then each `x ∈ ℐ` admits a global
fundamental basis `(xPlus, xMinus)` with `xPlus` minimal and `xPlus 0 ≠ 0` implying
`aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x → -(xPlus 1 / xPlus 0)`. -/
theorem case_4a_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0) {a b σ τ : ℝ → ℝ}
    (ha : ∀ x ∈ ℐ, a x ≠ 0) (hb : ∀ x ∈ ℐ, b x ≠ 0) (hστ : ∀ x ∈ ℐ, τ x / 2 < σ x)
    (hp : ∀ x ∈ ℐ, Tendsto (fun n : ℕ ↦ aimP lam₀ s₀ n x / (n : ℝ) ^ (σ x)) atTop (𝓝 (a x)))
    (hq : ∀ x ∈ ℐ, Tendsto (fun n : ℕ ↦ aimQ lam₀ s₀ n x / (n : ℝ) ^ (τ x)) atTop (𝓝 (b x))) :
    ∀ x ∈ ℐ, ∃ (N : ℕ) (xPlus xMinus : ℕ → ℝ),
      IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) xPlus ∧
      IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) xMinus ∧
      casoratian xPlus xMinus 0 ≠ 0 ∧ (∀ n : ℕ, N ≤ n → xPlus n ≠ 0 ∧ xMinus n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ xMinus (n + 1) / ((n : ℝ) ^ (σ x) * xMinus n)) atTop (𝓝 (a x)) ∧
      Tendsto (fun n : ℕ ↦ xPlus (n + 1) / ((n : ℝ) ^ (τ x - σ x) * xPlus n))
        atTop (𝓝 (-b x / a x)) ∧
      Tendsto (fun n : ℕ ↦ xPlus n / xMinus n) atTop (𝓝 0) ∧
      IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) xPlus ∧
      (xPlus 0 ≠ 0 → (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(xPlus 1 / xPlus 0)))) := by
  intro x hx
  have hxI : x ∈ I := hℐ hx
  obtain ⟨N, xPlus, xMinus, hP, hM, hW, hnz, hM_rat, _, hP_rat, _, hdiv, hmin, _⟩ :=
    case_4a_repaired_kreuser_perron (ha x hx) (hb x hx) (hστ x hx) (hp x hx) (hq x hx)
      (fun n ↦ hq_ne n x hxI)
  exact ⟨N, xPlus, xMinus, hP, hM, hW, hnz, hM_rat, hP_rat, hdiv, hmin, fun hx0 ↦
    theorem_4_3_repaired_aim hI (singleton_subset_iff.mpr hxI) hlam hs hq_ne
      (ψ := fun _ ↦ xPlus) (fun _ ht ↦ ht.symm ▸ hmin) (fun _ _ ↦ hx0) x rfl⟩

/-! ### 3. Balanced Kreuser–Perron Criterion (`σ = τ / 2`, Case 4(b)) and Discriminant Analysis -/

/-- Over any field, two distinct elements `r₁ ≠ r₂` satisfy `r ^ 2 - a * r - b = 0` if and only if
they satisfy the Vieta relations `r₁ + r₂ = a` and `-(r₁ * r₂) = b`. -/
theorem kreuser_char_roots_iff_vieta {F : Type*} [Field F] {a b r₁ r₂ : F} (hne : r₁ ≠ r₂) :
    (r₁ ^ 2 - a * r₁ - b = 0 ∧ r₂ ^ 2 - a * r₂ - b = 0) ↔
      (r₁ + r₂ = a ∧ -(r₁ * r₂) = b) := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨hsum, hprod⟩ ↦ by subst hsum hprod; exact ⟨by ring, by ring⟩⟩
  have hfac : (r₁ - r₂) * (r₁ + r₂ - a) = 0 := by
    calc (r₁ - r₂) * (r₁ + r₂ - a) = (r₁ ^ 2 - a * r₁ - b) - (r₂ ^ 2 - a * r₂ - b) := by ring
      _ = 0 := by rw [h₁, h₂, sub_self]
  have hsum : r₁ + r₂ = a := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
    (sub_ne_zero.mpr hne))
  refine ⟨hsum, sub_eq_zero.mp ?_⟩
  calc -(r₁ * r₂) - b = r₁ ^ 2 - (r₁ + r₂) * r₁ - b := by ring
    _ = 0 := by rw [hsum, h₁]

/-- For real coefficients `a, b` and complex Vieta roots `z₁ + z₂ = a`, `-(z₁ * z₂) = b` of
`z ^ 2 - a * z - b = 0`, positive discriminant `0 < a ^ 2 + 4 * b` forces both roots to be real,
and `‖z₁‖ ≠ ‖z₂‖` holds if and only if `0 < a ^ 2 + 4 * b ∧ a ≠ 0`. -/
theorem complex_vieta_norm_ne_iff {a b : ℝ} {z₁ z₂ : ℂ}
    (hsum : z₁ + z₂ = (a : ℂ)) (hprod : -(z₁ * z₂) = (b : ℂ)) :
    (‖z₁‖ ≠ ‖z₂‖ ↔ 0 < a ^ 2 + 4 * b ∧ a ≠ 0) ∧
      (0 < a ^ 2 + 4 * b → z₁.im = 0 ∧ z₂.im = 0) := by
  have hx_sum : z₁.re + z₂.re = a := by simpa using congrArg Complex.re hsum
  have hy2 : z₂.im = -z₁.im :=
    eq_neg_of_add_eq_zero_right (by simpa using congrArg Complex.im hsum)
  have hx_prod : -(z₁.re * z₂.re - z₁.im * z₂.im) = b := by
    simpa [Complex.mul_re] using congrArg Complex.re hprod
  have hy_prod : -(z₁.re * z₂.im + z₁.im * z₂.re) = 0 := by
    simpa [Complex.mul_im] using congrArg Complex.im hprod
  have hy_orth : z₁.im * (z₁.re - z₂.re) = 0 := by rw [hy2] at hy_prod; linarith
  have hdisc : a ^ 2 + 4 * b = (z₁.re - z₂.re) ^ 2 - 4 * z₁.im ^ 2 := by
    rw [← hx_sum, ← hx_prod, hy2]; ring
  have hreal : 0 < a ^ 2 + 4 * b → z₁.im = 0 ∧ z₂.im = 0 := fun hpos ↦ by
    have hne : z₁.re - z₂.re ≠ 0 := fun h0 ↦ by
      rw [hdisc, h0] at hpos; nlinarith [sq_nonneg z₁.im]
    have hy1 : z₁.im = 0 := (mul_eq_zero.mp hy_orth).resolve_right hne
    exact ⟨hy1, by rw [hy2, hy1, neg_zero]⟩
  have hnorm_diff : ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 = (z₁.re - z₂.re) * a := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hy2,
      ← hx_sum]; ring
  refine ⟨?_, hreal⟩
  rw [ne_eq, not_congr (sq_eq_sq₀ (norm_nonneg z₁) (norm_nonneg z₂)).symm, ← ne_eq,
    ← sub_ne_zero, hnorm_diff, mul_ne_zero_iff]
  refine and_congr_left fun _ ↦ ⟨fun hne ↦ ?_, fun hpos h0 ↦ ?_⟩
  · rw [hdisc, (mul_eq_zero.mp hy_orth).resolve_right hne]
    linarith [sq_pos_of_ne_zero hne]
  · rw [hdisc, h0] at hpos; nlinarith [sq_nonneg z₁.im]

/-- For real coefficients `a, b`, two distinct complex roots `z₁ ≠ z₂` of
`z ^ 2 - a * z - b = 0` satisfy `‖z₁‖ ≠ ‖z₂‖` if and only if `0 < a ^ 2 + 4 * b ∧ a ≠ 0`, in
which case both roots are real (`z₁.im = 0 ∧ z₂.im = 0`). -/
theorem complex_quad_roots_norm_ne_iff {a b : ℝ} {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂)
    (hz₁ : z₁ ^ 2 - (a : ℂ) * z₁ - (b : ℂ) = 0)
    (hz₂ : z₂ ^ 2 - (a : ℂ) * z₂ - (b : ℂ) = 0) :
    (‖z₁‖ ≠ ‖z₂‖ ↔ 0 < a ^ 2 + 4 * b ∧ a ≠ 0) ∧
      (‖z₁‖ ≠ ‖z₂‖ → z₁.im = 0 ∧ z₂.im = 0) := by
  obtain ⟨hsum, hprod⟩ := (kreuser_char_roots_iff_vieta hne).mp ⟨hz₁, hz₂⟩
  obtain ⟨hiff, hreal⟩ := complex_vieta_norm_ne_iff hsum hprod
  exact ⟨hiff, fun hnorm ↦ hreal (hiff.mp hnorm).1⟩

/-- **Balanced Kreuser–Perron minimal-solution and continued-fraction criterion over `ℝ`**: when
`p n / n ^ σ → a`, `q n / n ^ τ → b ≠ 0`, `σ = τ / 2`, `q n ≠ 0` for all `n`, and the
characteristic equation `r ^ 2 - a * r - b = 0` has real roots `r₁, r₂` (`r₁ + r₂ = a`,
`-(r₁ * r₂) = b`) with `|r₁| < |r₂|`, there exists a global fundamental basis `(xSub, xDom)` with
`xSub (n + 1) / (n ^ σ * xSub n) → r₁`, `xDom (n + 1) / (n ^ σ * xDom n) → r₂`, `xSub` minimal,
and `xSub 0 ≠ 0` implying `aimApprox p q → -(xSub 1 / xSub 0)`. -/
theorem case_4b_repaired_kreuser_perron {p q : ℕ → ℝ} {a b r₁ r₂ σ τ : ℝ}
    (hb : b ≠ 0) (hστ : σ = τ / 2)
    (hsum : r₁ + r₂ = a) (hprod : -(r₁ * r₂) = b) (hr : |r₁| < |r₂|)
    (hp : Tendsto (fun n : ℕ ↦ p n / (n : ℝ) ^ σ) atTop (𝓝 a))
    (hq : Tendsto (fun n : ℕ ↦ q n / (n : ℝ) ^ τ) atTop (𝓝 b)) (hq_ne : ∀ n : ℕ, q n ≠ 0) :
    ∃ (N : ℕ) (xSub xDom : ℕ → ℝ),
      IsOrderTwoSol p q xSub ∧ IsOrderTwoSol p q xDom ∧ casoratian xSub xDom 0 ≠ 0 ∧
      (∀ n : ℕ, N ≤ n → xSub n ≠ 0 ∧ xDom n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ xSub (n + 1) / ((n : ℝ) ^ σ * xSub n)) atTop (𝓝 r₁) ∧
      Tendsto (fun n : ℕ ↦ (xSub (n + 1) / xSub n) / (r₁ * (n : ℝ) ^ σ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ xDom (n + 1) / ((n : ℝ) ^ σ * xDom n)) atTop (𝓝 r₂) ∧
      Tendsto (fun n : ℕ ↦ (xDom (n + 1) / xDom n) / (r₂ * (n : ℝ) ^ σ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ xSub n / xDom n) atTop (𝓝 0) ∧ IsMinimalSol p q xSub ∧
      (xSub 0 ≠ 0 → (∀ᶠ n in atTop, aimPartDen p q n ≠ 0) ∧
        Tendsto (aimApprox p q) atTop (𝓝 (-(xSub 1 / xSub 0)))) := by
  have hr_norm : ‖r₁‖ < ‖r₂‖ := by simpa only [Real.norm_eq_abs] using hr
  obtain ⟨N, ψ₀, u₀, hψ₀, hu₀, hψ₀_nz, hu₀_nz, hψ₀_rat, hu₀_rat, hdiv, _⟩ :=
    exists_kreuser_perron_eq (K := ℝ) hb hστ hsum hprod hr_norm hp hq
  obtain ⟨hSub_sol, hDom_sol, hW, h_nz, hdiv_ext, hmin⟩ :=
    extend_tail_fundamental_basis hq_ne hψ₀ hu₀ hψ₀_nz hu₀_nz hdiv
  have hSub_rat : Tendsto (fun n : ℕ ↦ extendFromTail p q N ψ₀ (n + 1) /
      ((n : ℝ) ^ σ * extendFromTail p q N ψ₀ n)) atTop (𝓝 r₁) := by
    simpa using tendsto_extendFromTail_rpow_ratio (p := p) (q := q) (N := N) hψ₀_rat
  have hDom_rat : Tendsto (fun n : ℕ ↦ extendFromTail p q N u₀ (n + 1) /
      ((n : ℝ) ^ σ * extendFromTail p q N u₀ n)) atTop (𝓝 r₂) := by
    simpa using tendsto_extendFromTail_rpow_ratio (p := p) (q := q) (N := N) hu₀_rat
  have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ hb (by rw [← hprod, h0, zero_mul, neg_zero])
  have hr₂_ne : r₂ ≠ 0 := fun h0 ↦ hb (by rw [← hprod, h0, mul_zero, neg_zero])
  exact ⟨N, _, _, hSub_sol, hDom_sol, hW, h_nz, hSub_rat,
    (tendsto_ratio_div_const_rpow_iff hr₁_ne).mpr hSub_rat, hDom_rat,
    (tendsto_ratio_div_const_rpow_iff hr₂_ne).mpr hDom_rat, hdiv_ext, hmin,
    fun hx0 ↦ theorem_4_3_repaired_pincherle hmin hx0⟩

/-- **Balanced Kreuser–Perron minimal-solution criterion over `ℂ`**: when
`p n / n ^ σ → a`, `q n / n ^ τ → b ≠ 0`, `σ = τ / 2`, `q n ≠ 0` for all `n`, and `r₁ + r₂ = a`,
`-(r₁ * r₂) = b` with `‖r₁‖ < ‖r₂‖`, there exists a global complex fundamental basis
`(xSub, xDom)` with `xSub` minimal and continuant ratio convergence whenever `xSub 0 ≠ 0`. -/
theorem case_4b_repaired_complex {p q : ℕ → ℂ} {a b r₁ r₂ : ℂ} {σ τ : ℝ}
    (hb : b ≠ 0) (hστ : σ = τ / 2)
    (hsum : r₁ + r₂ = a) (hprod : -(r₁ * r₂) = b) (hr : ‖r₁‖ < ‖r₂‖)
    (hp : Tendsto (fun n : ℕ ↦ p n / (((n : ℝ) ^ σ : ℝ) : ℂ)) atTop (𝓝 a))
    (hq : Tendsto (fun n : ℕ ↦ q n / (((n : ℝ) ^ τ : ℝ) : ℂ)) atTop (𝓝 b))
    (hq_ne : ∀ n : ℕ, q n ≠ 0) :
    ∃ (N : ℕ) (xSub xDom : ℕ → ℂ),
      IsOrderTwoSol p q xSub ∧ IsOrderTwoSol p q xDom ∧ casoratian xSub xDom 0 ≠ 0 ∧
      (∀ n : ℕ, N ≤ n → xSub n ≠ 0 ∧ xDom n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ xSub (n + 1) / ((((n : ℝ) ^ σ : ℝ) : ℂ) * xSub n)) atTop (𝓝 r₁) ∧
      Tendsto (fun n : ℕ ↦ xDom (n + 1) / ((((n : ℝ) ^ σ : ℝ) : ℂ) * xDom n)) atTop (𝓝 r₂) ∧
      Tendsto (fun n : ℕ ↦ xSub n / xDom n) atTop (𝓝 0) ∧ IsMinimalSol p q xSub ∧
      (xSub 0 ≠ 0 → (∀ᶠ n in atTop, cfDen p q n ≠ 0) ∧
        Tendsto (fun n : ℕ ↦ cfNum p q (n + 2) / cfDen p q (n + 2))
          atTop (𝓝 (-(xSub 1 / xSub 0)))) := by
  obtain ⟨N, ψ₀, u₀, hψ₀, hu₀, hψ₀_nz, hu₀_nz, hψ₀_rat, hu₀_rat, hdiv, _⟩ :=
    exists_kreuser_perron_eq (K := ℂ) hb hστ hsum hprod hr hp hq
  obtain ⟨hSub_sol, hDom_sol, hW, h_nz, hdiv_ext, hmin⟩ :=
    extend_tail_fundamental_basis hq_ne hψ₀ hu₀ hψ₀_nz hu₀_nz hdiv
  exact ⟨N, _, _, hSub_sol, hDom_sol, hW, h_nz,
    by simpa using tendsto_extendFromTail_rpow_ratio (p := p) (q := q) (N := N) hψ₀_rat,
    by simpa using tendsto_extendFromTail_rpow_ratio (p := p) (q := q) (N := N) hu₀_rat,
    hdiv_ext, hmin, fun hx0 ↦ pincherle_tendsto_cf hmin hx0⟩

/-- **Pointwise AIM ODE balanced Kreuser–Perron criterion**: for smooth ODE coefficients
`lam₀, s₀` on an open set `I` with nonvanishing `aimQ` on `I`, if on `ℐ ⊆ I` we have
`σ x = τ x / 2`, `aimP lam₀ s₀ n x / n ^ (σ x) → a x`, `aimQ lam₀ s₀ n x / n ^ (τ x) → b x ≠ 0`,
and `r₁ x + r₂ x = a x`, `-(r₁ x * r₂ x) = b x` with `|r₁ x| < |r₂ x|`, then each `x ∈ ℐ` admits a
global fundamental basis `(xSub, xDom)` with `xSub` minimal and `xSub 0 ≠ 0` implying
`aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x → -(xSub 1 / xSub 0)`. -/
theorem case_4b_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0) {a b r₁ r₂ σ τ : ℝ → ℝ}
    (hb : ∀ x ∈ ℐ, b x ≠ 0) (hστ : ∀ x ∈ ℐ, σ x = τ x / 2)
    (hsum : ∀ x ∈ ℐ, r₁ x + r₂ x = a x) (hprod : ∀ x ∈ ℐ, -(r₁ x * r₂ x) = b x)
    (hr : ∀ x ∈ ℐ, |r₁ x| < |r₂ x|)
    (hp : ∀ x ∈ ℐ, Tendsto (fun n : ℕ ↦ aimP lam₀ s₀ n x / (n : ℝ) ^ (σ x)) atTop (𝓝 (a x)))
    (hq : ∀ x ∈ ℐ, Tendsto (fun n : ℕ ↦ aimQ lam₀ s₀ n x / (n : ℝ) ^ (τ x)) atTop (𝓝 (b x))) :
    ∀ x ∈ ℐ, ∃ (N : ℕ) (xSub xDom : ℕ → ℝ),
      IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) xSub ∧
      IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) xDom ∧
      casoratian xSub xDom 0 ≠ 0 ∧ (∀ n : ℕ, N ≤ n → xSub n ≠ 0 ∧ xDom n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ xSub (n + 1) / ((n : ℝ) ^ (σ x) * xSub n)) atTop (𝓝 (r₁ x)) ∧
      Tendsto (fun n : ℕ ↦ xDom (n + 1) / ((n : ℝ) ^ (σ x) * xDom n)) atTop (𝓝 (r₂ x)) ∧
      Tendsto (fun n : ℕ ↦ xSub n / xDom n) atTop (𝓝 0) ∧
      IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) xSub ∧
      (xSub 0 ≠ 0 → (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(xSub 1 / xSub 0)))) := by
  intro x hx
  have hxI : x ∈ I := hℐ hx
  obtain ⟨N, xSub, xDom, hS, hD, hW, hnz, hS_rat, _, hD_rat, _, hdiv, hmin, _⟩ :=
    case_4b_repaired_kreuser_perron (hb x hx) (hστ x hx) (hsum x hx) (hprod x hx) (hr x hx)
      (hp x hx) (hq x hx) (fun n ↦ hq_ne n x hxI)
  exact ⟨N, xSub, xDom, hS, hD, hW, hnz, hS_rat, hD_rat, hdiv, hmin, fun hx0 ↦
    theorem_4_3_repaired_aim hI (singleton_subset_iff.mpr hxI) hlam hs hq_ne
      (ψ := fun _ ↦ xSub) (fun _ ht ↦ ht.symm ▸ hmin) (fun _ _ ↦ hx0) x rfl⟩

/-! ### 4. Smooth Non-Constant AIM ODE Witness and Case 4(a) Erratum Counterexample -/

private lemma aimPQ_inv_neg_pos_aux :
    ∀ (n : ℕ) {x : ℝ}, 0 < x →
      aimP (fun t ↦ -1 / t) (fun t ↦ 1 / t) n x = -(((n : ℝ) + 1) / x) ∧
        aimQ (fun t ↦ -1 / t) (fun t ↦ 1 / t) n x = 1 / x
  | 0, x, _ => by rw [aimP_zero, aimQ_zero]; push_cast; exact ⟨by ring, rfl⟩
  | n + 1, x, hx => by
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
    have hevP : aimP (fun t ↦ -1 / t) (fun t ↦ 1 / t) n =ᶠ[𝓝 x]
        fun t ↦ -((n : ℝ) + 1) * t⁻¹ := by
      filter_upwards [hmem] with t ht; rw [(aimPQ_inv_neg_pos_aux n ht).1]; ring
    have hevQ : aimQ (fun t ↦ -1 / t) (fun t ↦ 1 / t) n =ᶠ[𝓝 x] fun t ↦ t⁻¹ := by
      filter_upwards [hmem] with t ht; rw [(aimPQ_inv_neg_pos_aux n ht).2, one_div]
    have hdP : deriv (aimP (fun t ↦ -1 / t) (fun t ↦ 1 / t) n) x = ((n : ℝ) + 1) / x ^ 2 := by
      rw [hevP.deriv_eq, ((hasDerivAt_inv hx.ne').const_mul (-((n : ℝ) + 1))).deriv]; ring
    have hdQ : deriv (aimQ (fun t ↦ -1 / t) (fun t ↦ 1 / t) n) x = -1 / x ^ 2 := by
      rw [hevQ.deriv_eq, (hasDerivAt_inv hx.ne').deriv]; ring
    obtain ⟨ihP, ihQ⟩ := aimPQ_inv_neg_pos_aux n hx
    rw [aimP_succ_apply, aimQ_succ_apply, ihP, ihQ, hdP, hdQ]; push_cast
    constructor <;> · field_simp [hx.ne']; ring

/-- Closed-form elimination sequence `aimP (fun t ↦ -1 / t) (fun t ↦ 1 / t) n x = -((n + 1) / x)`
on `(0, ∞)`. -/
theorem aimP_inv_neg_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    aimP (fun t ↦ -1 / t) (fun t ↦ 1 / t) n x = -(((n : ℝ) + 1) / x) :=
  (aimPQ_inv_neg_pos_aux n hx).1

/-- Closed-form elimination sequence `aimQ (fun t ↦ -1 / t) (fun t ↦ 1 / t) n x = 1 / x` on
`(0, ∞)`. -/
theorem aimQ_inv_neg_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    aimQ (fun t ↦ -1 / t) (fun t ↦ 1 / t) n x = 1 / x :=
  (aimPQ_inv_neg_pos_aux n hx).2

private lemma not_tendsto_pos_linear_ratio_of_inv_aim {x c : ℝ} (hx : 0 < x) (hc : 0 < c)
    {u : ℕ → ℝ} (hu : IsOrderTwoSol (fun n ↦ -(((n : ℝ) + 1) / x)) (fun _ ↦ 1 / x) u) :
    ¬ Tendsto (fun n : ℕ ↦ u (n + 1) / ((n : ℝ) ^ (1 : ℝ) * u n)) atTop (𝓝 c) := by
  intro hlim
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_ne hc.ne')
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : Tendsto (fun n : ℕ ↦ (1 / x) * (1 / ((n : ℝ) + 1)) * (1 / (n : ℝ)) /
      (u (n + 1) / ((n : ℝ) ^ (1 : ℝ) * u n))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ ↦ (1 / x) * (1 / ((n : ℝ) + 1)) * (1 / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using (h1.const_mul (1 / x)).mul tendsto_one_div_atTop_nhds_zero_nat
    simpa only [Pi.div_def, zero_div] using hnum.div hlim hc.ne'
  have hrhs : Tendsto (fun n : ℕ ↦ -1 / x +
      (1 / x) * (1 / ((n : ℝ) + 1)) * (1 / (n : ℝ)) /
        (u (n + 1) / ((n : ℝ) ^ (1 : ℝ) * u n))) atTop (𝓝 (-1 / x)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := -1 / x)).add h0
  have hev : (fun n : ℕ ↦ u (n + 2) / (((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) * u (n + 1))) =ᶠ[atTop]
      fun n : ℕ ↦ -1 / x + (1 / x) * (1 / ((n : ℝ) + 1)) * (1 / (n : ℝ)) /
        (u (n + 1) / ((n : ℝ) ^ (1 : ℝ) * u n)) := by
    filter_upwards [eventually_ge_atTop (max M 1)] with n hn
    have hrat_ne := hM n (le_trans (le_max_left M 1) hn)
    have hun1_ne : u (n + 1) ≠ 0 := fun h0 ↦ hrat_ne (by rw [h0, zero_div])
    have hun_ne : u n ≠ 0 := fun h0 ↦ hrat_ne (by rw [h0, mul_zero, div_zero])
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (le_trans (le_max_right M 1) hn)).ne'
    have hn1_cast_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Real.rpow_one, Nat.cast_add, Nat.cast_one, isOrderTwoSol_iff.mp hu n]
    field_simp [hx.ne', hun1_ne, hun_ne, hn_ne, hn1_cast_ne]
  have heq : c = -1 / x :=
    tendsto_nhds_unique (hlim.comp (tendsto_add_atTop_nat 1)) (hrhs.congr' hev.symm)
  have hneg : -1 / x < 0 := by rw [neg_div]; exact neg_neg_of_pos (one_div_pos.mpr hx)
  linarith

/-- **Smooth non-constant AIM ODE witness and counterexample**: for `lam₀ x = -1 / x` and
`s₀ x = 1 / x` on `I = (0, ∞)`, `aimP lam₀ s₀ n x = -(n + 1) / x` (`a(x) = -1 / x ≠ 0, σ = 1`) and
`aimQ lam₀ s₀ n x = 1 / x` (`b(x) = 1 / x ≠ 0, τ = 0, τ / 2 < σ`), admitting at `x = 1` a global
minimal solution `xPlus` with `xPlus (n + 1) / (n ^ (-1) * xPlus n) → 1` and dominant solution
`xMinus` with `xMinus (n + 1) / (n ^ 1 * xMinus n) → -1`, whereas no global solution satisfies
either the sign-flipped limit `-a(1) = 1` or the exponent-flipped limit `n ^ (σ - τ)` with `1`. -/
theorem case_4a_erratum_aim_ode_counterexample :
    let I : Set ℝ := Set.Ioi 0
    let lam₀ : ℝ → ℝ := fun x ↦ -1 / x
    let s₀ : ℝ → ℝ := fun x ↦ 1 / x
    let p : ℕ → ℝ := fun n ↦ aimP lam₀ s₀ n 1
    let q : ℕ → ℝ := fun n ↦ aimQ lam₀ s₀ n 1
    IsOpen I ∧ ContDiffOn ℝ ∞ lam₀ I ∧ ContDiffOn ℝ ∞ s₀ I ∧
      (∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0) ∧
      (∀ n : ℕ, ∀ x ∈ I, aimP lam₀ s₀ n x = -(((n : ℝ) + 1) / x) ∧
        aimQ lam₀ s₀ n x = 1 / x) ∧
      Tendsto (fun n : ℕ ↦ p n / (n : ℝ) ^ (1 : ℝ)) atTop (𝓝 (-1 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ q n / (n : ℝ) ^ (0 : ℝ)) atTop (𝓝 (1 : ℝ)) ∧
      (∃ xPlus xMinus : ℕ → ℝ,
        IsMinimalSol p q xPlus ∧ IsOrderTwoSol p q xMinus ∧ casoratian xPlus xMinus 0 ≠ 0 ∧
        Tendsto (fun n : ℕ ↦ xMinus (n + 1) / ((n : ℝ) ^ (1 : ℝ) * xMinus n))
          atTop (𝓝 (-1 : ℝ)) ∧
        Tendsto (fun n : ℕ ↦ xPlus (n + 1) / ((n : ℝ) ^ (-1 : ℝ) * xPlus n))
          atTop (𝓝 (1 : ℝ))) ∧
      (¬ ∃ u : ℕ → ℝ, IsOrderTwoSol p q u ∧
        Tendsto (fun n : ℕ ↦ u (n + 1) / ((n : ℝ) ^ (1 : ℝ) * u n))
          atTop (𝓝 (-(-1 : ℝ)))) ∧
      (¬ ∃ v : ℕ → ℝ, IsOrderTwoSol p q v ∧
        Tendsto (fun n : ℕ ↦ v (n + 1) / ((n : ℝ) ^ ((1 : ℝ) - 0) * v n))
          atTop (𝓝 (-(1 : ℝ) / (-1 : ℝ)))) := by
  intro I lam₀ s₀ p q
  have hcd_lam : ContDiffOn ℝ ∞ lam₀ I :=
    contDiffOn_const.div contDiffOn_id fun _ (ht : 0 < _) ↦ ht.ne'
  have hcd_s : ContDiffOn ℝ ∞ s₀ I :=
    contDiffOn_const.div contDiffOn_id fun _ (ht : 0 < _) ↦ ht.ne'
  have hp_eq : p = fun n : ℕ ↦ -(((n : ℝ) + 1) / 1) := funext fun n ↦ aimP_inv_neg_pos n one_pos
  have hq_eq : q = fun _ : ℕ ↦ (1 : ℝ) / 1 := funext fun n ↦ aimQ_inv_neg_pos n one_pos
  have hp_lim : Tendsto (fun n : ℕ ↦ p n / (n : ℝ) ^ (1 : ℝ)) atTop (𝓝 (-1 : ℝ)) := by
    have hbase : Tendsto (fun n : ℕ ↦ -1 - (1 : ℝ) / (n : ℝ)) atTop (𝓝 (-1 : ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (-1 : ℝ))).sub
        tendsto_one_div_atTop_nhds_zero_nat
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [hp_eq]; simp only [Real.rpow_one, div_one]; field_simp [hn_ne]; ring
  have hq_lim : Tendsto (fun n : ℕ ↦ q n / (n : ℝ) ^ (0 : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    rw [hq_eq]; simpa only [Real.rpow_zero, div_one] using (tendsto_const_nhds (x := (1 : ℝ)))
  obtain ⟨_, xPlus, xMinus, _, hMinus_sol, hW, _, hMinus_rat, _, hPlus_rat, _, _, hmin, _⟩ :=
    case_4a_repaired_kreuser_perron (by norm_num : (-1 : ℝ) ≠ 0) one_ne_zero (by norm_num)
      hp_lim hq_lim (fun _ ↦ by rw [hq_eq]; norm_num)
  have hrefute : ¬ ∃ u : ℕ → ℝ, IsOrderTwoSol p q u ∧
      Tendsto (fun n : ℕ ↦ u (n + 1) / ((n : ℝ) ^ (1 : ℝ) * u n)) atTop (𝓝 (1 : ℝ)) := by
    rintro ⟨u, hu, hlim⟩; rw [hp_eq, hq_eq] at hu
    exact not_tendsto_pos_linear_ratio_of_inv_aim one_pos one_pos hu hlim
  refine ⟨isOpen_Ioi, hcd_lam, hcd_s,
    fun k _ (ht : 0 < _) ↦ by rw [aimQ_inv_neg_pos k ht]; exact one_div_ne_zero ht.ne',
    fun n _ hx ↦ aimPQ_inv_neg_pos_aux n hx, hp_lim, hq_lim,
    ⟨xPlus, xMinus, hmin, hMinus_sol, hW, hMinus_rat,
      by simpa only [zero_sub, neg_div_neg_eq, div_one] using hPlus_rat⟩,
    by simpa only [neg_neg] using hrefute,
    by simpa only [sub_zero, neg_div_neg_eq, div_one] using hrefute⟩

/-! ### 5. Balanced-Growth Factorial Witness and Case 4(b) Erratum Counterexamples -/

private lemma complex_norm_eq_sqrt_two_of_quad {z : ℂ} (hz : z ^ 2 + z + 2 = 0) :
    ‖z‖ = Real.sqrt 2 := by
  have hre : z.re ^ 2 - z.im ^ 2 + z.re + 2 = 0 := by
    have h := congrArg Complex.re hz
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.zero_re] at h
    norm_num at h; linarith
  have him : z.im * (2 * z.re + 1) = 0 := by
    have h := congrArg Complex.im hz
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.zero_im] at h
    norm_num at h; linarith
  have hy_ne : z.im ≠ 0 := fun hy0 ↦ by rw [hy0] at hre; nlinarith [sq_nonneg (z.re + 1 / 2)]
  have hx : z.re = -1 / 2 := by linarith [(mul_eq_zero.mp him).resolve_left hy_ne]
  have hnorm_sq : ‖z‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; rw [hx] at hre ⊢; nlinarith
  rw [← Real.sqrt_sq (norm_nonneg z), hnorm_sq]

/-- **Factorial balanced-growth witness and counterexample**: for `p n = n + 2` and
`q n = 2 (n + 2) (n + 1)` (`a = 1, b = 2, σ = 1, τ = 2`, so `σ = τ / 2` and `p n > 0, q n > 0`),
`x₁ n = (-1) ^ n * n!` and `x₂ n = 2 ^ n * n!` form a global fundamental basis with `x₁` minimal
(`|-1| < |2|`), `x₁ (n + 1) / (n ^ 1 * x₁ n) → -1`, and `x₂ (n + 1) / (n ^ 1 * x₂ n) → 2`, while:
1. the exponent polynomial `λ ^ 2 + σ * λ + τ = λ ^ 2 + λ + 2` has no real roots and every complex
   root satisfies `‖z‖ = √2` (so no pair of roots has distinct moduli),
2. the larger-modulus solution `x₂` (`|2| > |-1|`) is not minimal (`¬ IsMinimalSol p q x₂`), and
3. no global solution satisfies the `τ`-exponent ratio limit `v (n + 1) / (n ^ 2 * v n) → 2`. -/
theorem case_4b_erratum_counterexample :
    let p : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
    let q : ℕ → ℝ := fun n ↦ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1)
    let x₁ : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (Nat.factorial n : ℝ)
    let x₂ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n * (Nat.factorial n : ℝ)
    (∀ n : ℕ, 0 < p n ∧ 0 < q n) ∧
      Tendsto (fun n : ℕ ↦ p n / (n : ℝ) ^ (1 : ℝ)) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ q n / (n : ℝ) ^ (2 : ℝ)) atTop (𝓝 (2 : ℝ)) ∧
      IsOrderTwoSol p q x₁ ∧ IsOrderTwoSol p q x₂ ∧ casoratian x₁ x₂ 0 = 3 ∧
      IsMinimalSol p q x₁ ∧ ¬ IsMinimalSol p q x₂ ∧
      Tendsto (fun n : ℕ ↦ x₁ (n + 1) / ((n : ℝ) ^ (1 : ℝ) * x₁ n)) atTop (𝓝 (-1 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ x₂ (n + 1) / ((n : ℝ) ^ (1 : ℝ) * x₂ n)) atTop (𝓝 (2 : ℝ)) ∧
      (∀ r : ℝ, r ^ 2 + 1 * r + 2 ≠ 0) ∧
      (∀ z₁ z₂ : ℂ, z₁ ^ 2 + z₁ + 2 = 0 → z₂ ^ 2 + z₂ + 2 = 0 →
        ‖z₁‖ = Real.sqrt 2 ∧ ‖z₁‖ = ‖z₂‖) ∧
      (¬ ∃ v : ℕ → ℝ, IsOrderTwoSol p q v ∧
        Tendsto (fun n : ℕ ↦ v (n + 1) / ((n : ℝ) ^ (2 : ℝ) * v n)) atTop (𝓝 (2 : ℝ))) := by
  intro p q x₁ x₂
  have h1_div : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hf1 : Tendsto (fun n : ℕ ↦ 1 + 2 * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (h1_div.const_mul 2)
  have hf2 : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h1_div
  have hp_lim : Tendsto (fun n : ℕ ↦ p n / (n : ℝ) ^ (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
    hf1.congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [p]; rw [Real.rpow_one]; field_simp [(Nat.cast_pos.mpr hn).ne']
  have hq_lim : Tendsto (fun n : ℕ ↦ q n / (n : ℝ) ^ (2 : ℝ)) atTop (𝓝 (2 : ℝ)) :=
    (by simpa using (hf1.const_mul 2).mul hf2 :
      Tendsto (fun n : ℕ ↦ 2 * (1 + 2 * ((1 : ℝ) / (n : ℝ))) * (1 + (1 : ℝ) / (n : ℝ)))
        atTop (𝓝 2)).congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [q]; rw [Real.rpow_two]; field_simp [(Nat.cast_pos.mpr hn).ne']
  have hx₁_sol : IsOrderTwoSol p q x₁ := isOrderTwoSol_iff.mpr fun n ↦ by
    dsimp only [x₁, p, q]
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, pow_succ, pow_succ]; push_cast; ring
  have hx₂_sol : IsOrderTwoSol p q x₂ := isOrderTwoSol_iff.mpr fun n ↦ by
    dsimp only [x₂, p, q]
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, pow_succ, pow_succ]; push_cast; ring
  have hfact_ne : ∀ n : ℕ, (Nat.factorial n : ℝ) ≠ 0 :=
    fun n ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hdiv : Tendsto (fun n : ℕ ↦ x₁ n / x₂ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_iff.mpr (by norm_num : |-(1 / 2 : ℝ)| < 1)).congr fun n ↦ by
      dsimp only [x₁, x₂]; rw [mul_div_mul_right _ _ (hfact_ne n), ← div_pow]; ring_nf
  have hx₁_min : IsMinimalSol p q x₁ :=
    isMinimalSol_of_tendsto_div_zero hx₁_sol hx₂_sol ⟨0, by dsimp [x₁]; norm_num⟩
      (Eventually.of_forall fun n ↦ mul_ne_zero (pow_ne_zero n two_ne_zero) (hfact_ne n)) hdiv
  have hx₂_not_min : ¬ IsMinimalSol p q x₂ := fun hx₂_min ↦ by
    obtain ⟨c, _, hceq⟩ := hx₂_min.unique_up_to_const hx₁_min
    have h0 := congrFun hceq 0; have h1 := congrFun hceq 1
    dsimp [x₁, x₂] at h0 h1; norm_num at h0 h1; linarith
  have hx₁_rat : Tendsto (fun n : ℕ ↦ x₁ (n + 1) / ((n : ℝ) ^ (1 : ℝ) * x₁ n))
      atTop (𝓝 (-1 : ℝ)) :=
    hf2.neg.congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hp1_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)
      dsimp only [x₁]; rw [Real.rpow_one, pow_succ, Nat.factorial_succ]; push_cast
      field_simp [(Nat.cast_pos.mpr hn).ne', hp1_ne, hfact_ne n]
  have hx₂_rat : Tendsto (fun n : ℕ ↦ x₂ (n + 1) / ((n : ℝ) ^ (1 : ℝ) * x₂ n))
      atTop (𝓝 (2 : ℝ)) :=
    (by simpa using hf2.const_mul 2 :
      Tendsto (fun n : ℕ ↦ 2 * (1 + (1 : ℝ) / (n : ℝ))) atTop (𝓝 2)).congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [x₂]; rw [Real.rpow_one, pow_succ, Nat.factorial_succ]; push_cast
      field_simp [(Nat.cast_pos.mpr hn).ne', pow_ne_zero n two_ne_zero, hfact_ne n]
  have hno_tau_sol : ¬ ∃ v : ℕ → ℝ, IsOrderTwoSol p q v ∧
      Tendsto (fun n : ℕ ↦ v (n + 1) / ((n : ℝ) ^ (2 : ℝ) * v n)) atTop (𝓝 (2 : ℝ)) := by
    rintro ⟨v, hv, hlim⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_ne two_ne_zero)
    have hn1_inv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht1 : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
      by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hn1_inv).mul hn1_inv
    have ht2_num : Tendsto (fun n : ℕ ↦ 2 * (1 + 2 * ((1 : ℝ) / (n : ℝ))) *
        (1 / ((n : ℝ) + 1)) * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using ((hf1.const_mul 2).mul hn1_inv).mul h1_div
    have hrhs : Tendsto (fun n : ℕ ↦
        (1 + 1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) +
          (2 * (1 + 2 * ((1 : ℝ) / (n : ℝ))) * (1 / ((n : ℝ) + 1)) * ((1 : ℝ) / (n : ℝ))) /
            (v (n + 1) / ((n : ℝ) ^ (2 : ℝ) * v n))) atTop (𝓝 0) := by
      simpa only [Pi.div_apply, zero_div, add_zero] using ht1.add (ht2_num.div hlim two_ne_zero)
    have hev : (fun n : ℕ ↦ v (n + 2) / (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) * v (n + 1))) =ᶠ[atTop]
        fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) +
          (2 * (1 + 2 * ((1 : ℝ) / (n : ℝ))) * (1 / ((n : ℝ) + 1)) * ((1 : ℝ) / (n : ℝ))) /
            (v (n + 1) / ((n : ℝ) ^ (2 : ℝ) * v n)) := by
      filter_upwards [eventually_ge_atTop (max M 1)] with n hn
      have hrat_ne := hM n (le_trans (le_max_left M 1) hn)
      have hvn1_ne : v (n + 1) ≠ 0 := fun h0 ↦ hrat_ne (by rw [h0, zero_div])
      have hvn_ne : v n ≠ 0 := fun h0 ↦ hrat_ne (by rw [h0, mul_zero, div_zero])
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (le_trans (le_max_right M 1) hn)).ne'
      have hn1_cast_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      have hrec := isOrderTwoSol_iff.mp hv n
      dsimp only [p, q] at hrec
      simp only [Real.rpow_two, Nat.cast_add, Nat.cast_one]
      rw [hrec]; field_simp [hvn1_ne, hvn_ne, hn_ne, hn1_cast_ne]; ring
    exact two_ne_zero
      (tendsto_nhds_unique (hlim.comp (tendsto_add_atTop_nat 1)) (hrhs.congr' hev.symm))
  refine ⟨fun n ↦ ⟨by dsimp [p]; positivity, by dsimp [q]; positivity⟩,
    hp_lim, hq_lim, hx₁_sol, hx₂_sol,
    by rw [casoratian_apply]; dsimp [x₁, x₂]; norm_num,
    hx₁_min, hx₂_not_min, hx₁_rat, hx₂_rat,
    fun r _ ↦ by nlinarith [sq_nonneg (r + 1 / 2)],
    fun z₁ z₂ hz₁ hz₂ ↦ ⟨complex_norm_eq_sqrt_two_of_quad hz₁,
      (complex_norm_eq_sqrt_two_of_quad hz₁).trans (complex_norm_eq_sqrt_two_of_quad hz₂).symm⟩,
    hno_tau_sol⟩

private lemma aimPQ_const_one_two :
    ∀ n : ℕ, aimP (fun _ ↦ 1) (fun _ ↦ 2) n = (fun _ ↦ 1) ∧
      aimQ (fun _ ↦ 1) (fun _ ↦ 2) n = (fun _ ↦ 2)
  | 0 => ⟨aimP_zero _ _, aimQ_zero _ _⟩
  | n + 1 => by
    obtain ⟨ihp, ihq⟩ := aimPQ_const_one_two n
    exact ⟨by ext x; simp [ihp, ihq], by ext x; simp [ihp, ihq]⟩

/-- **Smooth constant-coefficient AIM ODE companion witness**: for `lam₀ ≡ 1` and `s₀ ≡ 2` on `ℝ`,
`aimP lam₀ s₀ n ≡ 1` and `aimQ lam₀ s₀ n ≡ 2` (`σ = 0, τ = 0, a = 1, b = 2`), so the exponent
polynomial `λ ^ 2 + σ * λ + τ = 0` collapses to `λ = 0`, whereas `r ^ 2 - r - 2 = 0` has distinct
modulus roots `-1, 2` and `aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x → 1` at every `x : ℝ`. -/
theorem case_4b_erratum_aim_ode_counterexample :
    let lam₀ : ℝ → ℝ := fun _ ↦ 1
    let s₀ : ℝ → ℝ := fun _ ↦ 2
    ContDiffOn ℝ ∞ lam₀ Set.univ ∧ ContDiffOn ℝ ∞ s₀ Set.univ ∧
      (∀ n : ℕ, aimP lam₀ s₀ n = (fun _ ↦ 1) ∧ aimQ lam₀ s₀ n = (fun _ ↦ 2)) ∧
      (∀ z : ℂ, z ^ 2 + (0 : ℂ) * z + 0 = 0 ↔ z = 0) ∧
      (∀ x : ℝ, (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) atTop (𝓝 (1 : ℝ))) := by
  intro lam₀ s₀
  have hmin_pow : IsMinimalSol (fun _ : ℕ ↦ (1 : ℝ)) (fun _ : ℕ ↦ (2 : ℝ))
      (fun n : ℕ ↦ (-1 : ℝ) ^ n) :=
    isMinimalSol_of_tendsto_div_zero (u := fun n : ℕ ↦ (2 : ℝ) ^ n)
      (isOrderTwoSol_iff.mpr fun n ↦ by simp only [pow_succ]; ring)
      (isOrderTwoSol_iff.mpr fun n ↦ by simp only [pow_succ]; ring)
      ⟨0, by norm_num⟩ (Eventually.of_forall fun n ↦ pow_ne_zero n two_ne_zero)
      ((tendsto_pow_atTop_nhds_zero_iff.mpr (by norm_num : |-(1 / 2 : ℝ)| < 1)).congr fun n ↦ by
        rw [← div_pow]; ring_nf)
  have haim := theorem_4_3_repaired_aim isOpen_univ Subset.rfl contDiffOn_const contDiffOn_const
    (lam₀ := lam₀) (s₀ := s₀) (fun k _ _ ↦ by rw [(aimPQ_const_one_two k).2]; norm_num)
    (ψ := fun _ n ↦ (-1 : ℝ) ^ n)
    (fun x _ ↦ by
      rw [show (fun k ↦ aimP lam₀ s₀ k x) = fun _ ↦ (1 : ℝ) from
            funext fun k ↦ congrFun (aimPQ_const_one_two k).1 x,
          show (fun k ↦ aimQ lam₀ s₀ k x) = fun _ ↦ (2 : ℝ) from
            funext fun k ↦ congrFun (aimPQ_const_one_two k).2 x]
      exact hmin_pow)
    (fun _ _ ↦ by norm_num)
  exact ⟨contDiffOn_const, contDiffOn_const, aimPQ_const_one_two, fun z ↦ by simp,
    fun x ↦ by simpa using haim x (mem_univ x)⟩

end Papers.arxiv_2303_03262
