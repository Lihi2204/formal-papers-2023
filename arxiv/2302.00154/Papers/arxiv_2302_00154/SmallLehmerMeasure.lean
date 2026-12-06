module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armengol Gasull, Florian Luca, Juan L.
   Varona, "Three essays on Machin's type formulas", arXiv:2302.00154 (v2),
   https://arxiv.org/abs/2302.00154, DOI: https://doi.org/10.1016/j.indag.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Papers.arxiv_2302_00154.MachinMachine

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Machin-Like Identities with Arbitrarily Small Lehmer Measure

Section 3.5 of Gasull, Luca, and Varona, *Three essays on Machin's type formulas*
(`arXiv:2302.00154v2`), proved under standard Lean axioms: continued-fraction convergent error
bounds and Fibonacci/golden-ratio denominator growth, the interval identity
`n * arctan x - arctan (R_3(n, x)) = π / 4`, two-term Machin-like formulas with arbitrarily small
Lehmer measure, cubic arctangent splitting and its `N`-term corollary (`N ≥ 2`), and the dyadic
continued-fraction family for `π / 2^{m+2}`.

## Source correspondence (`Machin-three-issues-final.tex`, Section 3.5)

* `\label{eq:cotapkqk}`, L1216–1220: `abs_sub_convergent_le_one_div_den_sq`,
  `abs_sub_convs_le_one_div_dens_sq`, `fib_succ_le_gcf_dens_of_irrational`,
  `fib_succ_le_convergent_den_of_irrational`, `goldenRatio_pow_le_convergent_den_of_irrational`,
  `pi_convergent_bounds`.
* `\label{eq:ctepi/4}`, L1187–1206: `hasDerivAt_mul_arctan_sub_arctan_machinR_three`,
  `machinR_three_zero`, `machinR_three_interval_pi_div_four`,
  `machinR_three_linear_interval_pi_div_four`, `machinRat_three_one_div_four_mul_ne_zero`.
* `\label{theo:mLeps}`, `\label{eq:mLeps}`, `\label{tab:Machineps}`:
  `exists_two_term_machin_lehmerMeasure_lt`, `pi_convergent_one_machin_formula`.
* Corollary (L1222–1237): `arctan_eq_two_mul_arctan_two_mul_sub_cubic`,
  `exists_n_term_machin_lehmerMeasure_lt`.
* `\label{tab:Machin2m}`, L1307–1449: `dyadic_convergent_machin_formula`,
  `dyadic_convergent_five_one`.
-/

public section

namespace Papers.arxiv_2302_00154

open Real Polynomial

/-! ### Continued-fraction convergent bounds and Fibonacci denominator growth -/

/-- For every `x : ℝ` and `k : ℕ`, `|x - convergent x k| ≤ 1 / (convergent x k).den ^ 2`. -/
theorem abs_sub_convergent_le_one_div_den_sq (x : ℝ) (k : ℕ) :
    |x - (convergent x k : ℝ)| ≤ 1 / ((convergent x k).den : ℝ) ^ 2 := by
  have hpos : (0 : ℝ) < ((convergent x k).den : ℝ) := Nat.cast_pos.mpr (convergent x k).pos
  have hmono : ((convergent x k).den : ℝ) ≤ ((convergent x (k + 1)).den : ℝ) :=
    Nat.cast_le.mpr (Real.monotone_den_convergent x k.le_succ)
  rw [sq]; exact (Real.abs_sub_convergent_le x k).trans (one_div_le_one_div_of_le
    (mul_pos hpos hpos) (mul_le_mul_of_nonneg_left hmono hpos.le))

/-- `GenContFract.of` form of the quadratic convergent error bound. -/
theorem abs_sub_convs_le_one_div_dens_sq (x : ℝ) (k : ℕ) :
    |x - (GenContFract.of x).convs k| ≤ 1 / ((GenContFract.of x).dens k) ^ 2 := by
  rw [Real.convs_eq_convergent, ← Real.den_convergent]
  exact abs_sub_convergent_le_one_div_den_sq x k

/-- For irrational `x`, `(GenContFract.of x).dens k` is bounded below by `Nat.fib (k + 1)`. -/
theorem fib_succ_le_gcf_dens_of_irrational {x : ℝ} (hx : Irrational x) (k : ℕ) :
    (Nat.fib (k + 1) : ℝ) ≤ (GenContFract.of x).dens k := by
  rw [← Real.den_convergent]; exact_mod_cast Real.fib_succ_le_den_convergent hx k

/-- For irrational `x`, `(convergent x k).den` is bounded below by `Nat.fib (k + 1)`. -/
theorem fib_succ_le_convergent_den_of_irrational {x : ℝ} (hx : Irrational x) (k : ℕ) :
    Nat.fib (k + 1) ≤ (convergent x k).den := Real.fib_succ_le_den_convergent hx k

private lemma goldenRatio_pow_le_fib_succ (k : ℕ) :
    goldenRatio ^ (k - 1) ≤ (Nat.fib (k + 1) : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · simp
    · simp
    · simpa [Nat.fib_add_two] using goldenRatio_lt_two.le
    · have hm1 : goldenRatio ^ (m + 1) ≤ (Nat.fib (m + 3) : ℝ) := by
        simpa using ih (m + 2) (by omega)
      have hm0 : goldenRatio ^ m ≤ (Nat.fib (m + 2) : ℝ) := by simpa using ih (m + 1) (by omega)
      have hpow : goldenRatio ^ (m + 2) = goldenRatio ^ (m + 1) + goldenRatio ^ m := by
        linear_combination goldenRatio ^ m * goldenRatio_sq
      have hfib : (Nat.fib (m + 4) : ℝ) = (Nat.fib (m + 2) : ℝ) + (Nat.fib (m + 3) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := m + 2)
      simp only [Nat.add_sub_cancel]; linarith

/-- For irrational `x` and `k : ℕ`, `(convergent x k).den` is at least `goldenRatio ^ (k - 2)`. -/
theorem goldenRatio_pow_le_convergent_den_of_irrational {x : ℝ} (hx : Irrational x) (k : ℕ) :
    goldenRatio ^ (k - 2) ≤ ((convergent x k).den : ℝ) :=
  (pow_le_pow_right₀ one_lt_goldenRatio.le (by omega)).trans
    ((goldenRatio_pow_le_fib_succ k).trans (by exact_mod_cast Real.fib_succ_le_den_convergent hx k))

private lemma convergent_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) : ∀ k : ℕ, 0 ≤ convergent ξ k
  | 0 => by simpa using Int.floor_nonneg.mpr hξ
  | k + 1 => by
    rw [Real.convergent_succ]; exact add_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hξ)
      (inv_nonneg.mpr (convergent_nonneg (inv_nonneg.mpr (Int.fract_nonneg ξ)) k))

private lemma int_le_convergent {ξ : ℝ} {m : ℤ} (hm : (m : ℝ) ≤ ξ) (k : ℕ) :
    (m : ℚ) ≤ convergent ξ k := by
  have hfl : (m : ℚ) ≤ (⌊ξ⌋ : ℚ) := by exact_mod_cast Int.le_floor.mpr hm
  rcases k with _ | k
  · simpa using hfl
  · rw [Real.convergent_succ]
    linarith [inv_nonneg.mpr (convergent_nonneg (inv_nonneg.mpr (Int.fract_nonneg ξ)) k)]

private lemma pi_floor_eq_three : ⌊π⌋ = 3 :=
  Int.floor_eq_iff.mpr ⟨by norm_num; exact pi_gt_three.le, by norm_num; exact pi_lt_four⟩

private lemma pi_convergent_mem_Icc (k : ℕ) : (3 : ℚ) ≤ convergent π k ∧ convergent π k ≤ 4 := by
  refine ⟨int_le_convergent (m := 3) (by norm_num; exact pi_gt_three.le) k, ?_⟩
  rcases k with _ | k
  · rw [Real.convergent_zero, pi_floor_eq_three]; norm_num
  · rw [Real.convergent_succ, pi_floor_eq_three]
    have hfr : 0 < Int.fract π := by
      rw [Int.fract, pi_floor_eq_three]; push_cast; linarith [pi_gt_three]
    have h1 : (1 : ℝ) ≤ (Int.fract π)⁻¹ := (one_le_inv₀ hfr).mpr (Int.fract_lt_one π).le
    have hge : (1 : ℚ) ≤ convergent (Int.fract π)⁻¹ k := by
      simpa using int_le_convergent (m := 1) (by simpa using h1) k
    push_cast; linarith [inv_le_one_of_one_le₀ hge]

/-- Natural numerator and denominator bounds for the continued-fraction convergents of `π`:
for `p_k = (convergent π k).num.toNat` and `q_k = (convergent π k).den`, one has
`3 * q_k ≤ p_k ≤ 4 * q_k`, `Nat.fib (k + 1) ≤ q_k`, `(GenContFract.of π).convs k = p_k / q_k`,
and `|π - p_k / q_k| ≤ 1 / q_k ^ 2`. -/
theorem pi_convergent_bounds (k : ℕ) :
    let p := (convergent π k).num.toNat; let q := (convergent π k).den
    1 ≤ p ∧ 3 * q ≤ p ∧ p ≤ 4 * q ∧ Nat.fib (k + 1) ≤ q ∧
      (GenContFract.of π).convs k = (p : ℝ) / (q : ℝ) ∧
      |π - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
  intro p q; obtain ⟨hlo, hhi⟩ := pi_convergent_mem_Icc k
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (convergent π k).pos
  rw [← (convergent π k).num_div_den] at hlo hhi
  have hloZ : 3 * (q : ℤ) ≤ (convergent π k).num := by exact_mod_cast (le_div_iff₀ hq_pos).mp hlo
  have hhiZ : (convergent π k).num ≤ 4 * (q : ℤ) := by exact_mod_cast (div_le_iff₀ hq_pos).mp hhi
  have hp : (p : ℤ) = (convergent π k).num :=
    Int.toNat_of_nonneg (by linarith [Nat.cast_nonneg (α := ℤ) q])
  have hq1 : 1 ≤ q := (convergent π k).pos
  have hconv : (GenContFract.of π).convs k = (p : ℝ) / (q : ℝ) := by
    rw [Real.convs_eq_convergent, ← (convergent π k).num_div_den, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_natCast, ← hp, Int.cast_natCast]
  refine ⟨by zify at *; omega, by zify; linarith, by zify; linarith,
    Real.fib_succ_le_den_convergent irrational_pi k, hconv, ?_⟩
  rw [← hconv, Real.convs_eq_convergent]; exact abs_sub_convergent_le_one_div_den_sq π k

/-! ### Small-angle interval identity for `n * arctan x - arctan (R_3(n, x))` -/

/-- Away from poles of `R_3(n, x)`, `t ↦ n * arctan t - arctan (R_3(n, t))` has derivative `0`. -/
theorem hasDerivAt_mul_arctan_sub_arctan_machinR_three {n : ℕ} {x : ℝ}
    (hx : aeval x (machinRDenPoly 3 n) ≠ 0) :
    HasDerivAt (fun t ↦ (n : ℝ) * arctan t - arctan (machinR 3 n t)) 0 x := by
  have h1 : HasDerivAt (fun t ↦ (n : ℝ) * arctan t) ((n : ℝ) / (1 + x ^ 2)) x := by
    simpa only [mul_one_div] using (hasDerivAt_arctan x).const_mul (n : ℝ)
  simpa only [sub_self] using h1.fun_sub (hasDerivAt_arctan_machinR hx)

/-- At `x = 0`, `R_3(n, 0)` has nonzero denominator and evaluates to `-1` for every `n : ℕ`. -/
theorem machinR_three_zero (n : ℕ) :
    aeval (0 : ℝ) (machinRDenPoly 3 n) ≠ 0 ∧ machinR 3 n 0 = -1 := by
  have hang : (n : ℝ) * arctan 0 + ((3 : Fin 4) : ℕ) * π / 4 = -(π / 4) + π := by
    rw [arctan_zero]; norm_num; ring
  have hcos : cos ((n : ℝ) * arctan 0 + ((3 : Fin 4) : ℕ) * π / 4) ≠ 0 := by
    rw [hang, cos_add_pi, cos_neg, cos_pi_div_four]; norm_num
  have hden := mt (aeval_machinRDenPoly_eq_zero_iff_cos_eq_zero 3 n 0).mp hcos
  exact ⟨hden, by rw [(machinR_eq_tan hden).2, hang, tan_add_pi, tan_neg, tan_pi_div_four]⟩

/-- Angular interval formula: whenever `-(π / 4) < n * arctan x < 3 * π / 4`, the denominator of
`R_3(n, x)` is nonzero and `n * arctan x - arctan (R_3(n, x)) = π / 4`. -/
theorem machinR_three_interval_pi_div_four {n : ℕ} {x : ℝ}
    (hlo : -(π / 4) < (n : ℝ) * arctan x) (hhi : (n : ℝ) * arctan x < 3 * π / 4) :
    aeval x (machinRDenPoly 3 n) ≠ 0 ∧
      (n : ℝ) * arctan x - arctan (machinR 3 n x) = π / 4 := by
  set φ : ℝ := (n : ℝ) * arctan x - π / 4
  have hφ : φ ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  have hang : (n : ℝ) * arctan x + ((3 : Fin 4) : ℕ) * π / 4 = φ + π := by dsimp [φ]; ring
  have hcos : cos ((n : ℝ) * arctan x + ((3 : Fin 4) : ℕ) * π / 4) ≠ 0 := by
    rw [hang, cos_add_pi]; linarith [cos_pos_of_mem_Ioo hφ]
  have hden := mt (aeval_machinRDenPoly_eq_zero_iff_cos_eq_zero 3 n x).mp hcos
  refine ⟨hden, ?_⟩
  rw [(machinR_eq_tan hden).2, hang, tan_add_pi, arctan_tan hφ.1 hφ.2]; dsimp [φ]; ring

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ x := by
  have hmono : MonotoneOn (fun t : ℝ ↦ t - arctan t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub continuous_arctan).continuousOn
      (differentiable_id.sub differentiable_arctan).differentiableOn fun t _ ↦ ?_
    have hd : HasDerivAt (fun u : ℝ ↦ u - arctan u) (1 - 1 / (1 + t ^ 2)) t := by
      simpa only [one_div] using (hasDerivAt_id' t).fun_sub (hasDerivAt_arctan t)
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    rw [hd.deriv, show 1 - 1 / (1 + t ^ 2) = t ^ 2 / (1 + t ^ 2) by field_simp [hpos]; ring]
    positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [arctan_zero, sub_zero] at h0; linarith

/-- Linear sufficient condition: whenever `-(π / 5) < n * x < 3 * π / 5`, one has
`-(π / 4) < n * arctan x < 3 * π / 4`, `aeval x (machinRDenPoly 3 n) ≠ 0`, and
`n * arctan x - arctan (R_3(n, x)) = π / 4`. -/
theorem machinR_three_linear_interval_pi_div_four {n : ℕ} {x : ℝ}
    (hlo : -(π / 5) < (n : ℝ) * x) (hhi : (n : ℝ) * x < 3 * π / 5) :
    (-(π / 4) < (n : ℝ) * arctan x ∧ (n : ℝ) * arctan x < 3 * π / 4) ∧
      aeval x (machinRDenPoly 3 n) ≠ 0 ∧
      (n : ℝ) * arctan x - arctan (machinR 3 n x) = π / 4 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpi : 0 < π := pi_pos
  have hang : -(π / 4) < (n : ℝ) * arctan x ∧ (n : ℝ) * arctan x < 3 * π / 4 := by
    rcases le_or_gt 0 x with hx | hx
    · have ha0 : 0 ≤ arctan x := by simpa using arctan_mono hx
      exact ⟨by linarith [mul_nonneg hn ha0],
        by linarith [mul_le_mul_of_nonneg_left (arctan_le_self_of_nonneg hx) hn]⟩
    · have ha0 : arctan x ≤ 0 := by simpa using arctan_mono hx.le
      have hneg : x ≤ arctan x := by
        have h := arctan_le_self_of_nonneg (neg_nonneg.mpr hx.le); rw [arctan_neg] at h; linarith
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hneg hn],
        by linarith [mul_nonpos_of_nonneg_of_nonpos hn ha0]⟩
  exact ⟨hang, machinR_three_interval_pi_div_four hang.1 hang.2⟩

/-- For `1 ≤ n` and `1 ≤ q`, the rational evaluation `machinRat 3 n (1 / (4 * q))` is nonzero. -/
theorem machinRat_three_one_div_four_mul_ne_zero {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    machinRat 3 n (1 / (4 * (q : ℚ))) ≠ 0 := fun h0 ↦ by
  have hmem := machinRat_eq_zero_mem hn h0
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hq4 : (4 : ℚ) ≤ 4 * (q : ℚ) := by exact_mod_cast Nat.mul_le_mul_left 4 hq
  have hpos : (0 : ℚ) < 1 / (4 * (q : ℚ)) := one_div_pos.mpr (by linarith)
  have hlt1 : (1 / (4 * (q : ℚ)) : ℚ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rcases hmem with heq | heq | heq <;> linarith

/-! ### Two-term Machin-like formulas with arbitrarily small Lehmer measure -/

private lemma abs_arctan_sub_self_le_cube {t : ℝ} (ht : 0 ≤ t) : |arctan t - t| ≤ t ^ 3 := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith [arctan_le_self_of_nonneg ht])]
  have hpos : 1 + t ^ 2 ≠ 0 := by positivity
  have hdiff : t - t / (1 + t ^ 2) = t ^ 3 / (1 + t ^ 2) := by field_simp [hpos]; ring
  linarith [div_one_add_sq_le_arctan ht,
    div_le_self (by positivity : 0 ≤ t ^ 3) (by nlinarith : 1 ≤ 1 + t ^ 2)]

private lemma abs_lt_one_and_le_two_mul_abs_arctan {u : ℝ} (hu : |arctan u| < π / 4) :
    |u| < 1 ∧ |u| ≤ 2 * |arctan u| := by
  have hlt := abs_lt.mp hu
  have habs_lt : |u| < 1 := abs_lt.mpr
    ⟨arctan_strictMono.lt_iff_lt.mp (by linarith [hlt.1, arctan_neg (1 : ℝ), arctan_one]),
      arctan_strictMono.lt_iff_lt.mp (by linarith [hlt.2, arctan_one])⟩
  have harctan_abs : arctan |u| = |arctan u| := by
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (by simpa using arctan_mono h0)]
    · rw [abs_of_neg h0, arctan_neg, abs_of_neg (by simpa using arctan_strictMono h0)]
  have hsq : |u| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg u) habs_lt.le
  have hdiv : |u| / 2 ≤ |u| / (1 + |u| ^ 2) :=
    div_le_div_of_nonneg_left (abs_nonneg u) (by positivity) (by linarith)
  have hbound : |u| / (1 + |u| ^ 2) ≤ |arctan u| := by
    rw [← harctan_abs]; exact div_one_add_sq_le_arctan (abs_nonneg u)
  exact ⟨habs_lt, by linarith⟩

private lemma abs_mul_arctan_sub_pi_div_four_le {n : ℕ} {t δ₁ δ₂ : ℝ} (ht : 0 ≤ t)
    (h1 : (n : ℝ) * t ^ 3 ≤ δ₁) (h2 : |(n : ℝ) * t - π / 4| ≤ δ₂) :
    |(n : ℝ) * arctan t - π / 4| ≤ δ₁ + δ₂ := by
  have harc : |(n : ℝ) * arctan t - (n : ℝ) * t| ≤ δ₁ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact (mul_le_mul_of_nonneg_left (abs_arctan_sub_self_le_cube ht) (Nat.cast_nonneg n)).trans h1
  have htri : |(n : ℝ) * arctan t - π / 4| ≤
      |(n : ℝ) * arctan t - (n : ℝ) * t| + |(n : ℝ) * t - π / 4| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le ((n : ℝ) * arctan t - (n : ℝ) * t) ((n : ℝ) * t - π / 4)
  exact htri.trans (add_le_add harc h2)

private lemma two_term_machin_of_approx {n b₁ : ℕ} {a₁ : ℤ} {B : ℝ}
    (hn : 1 ≤ n) (hb₁ : 1 ≤ b₁) (ha₁_pos : 0 < a₁) (ha₁_lt : a₁ < (b₁ : ℤ))
    (hB : B ≤ 5 / 16) (herr : |(n : ℝ) * arctan ((a₁ : ℝ) / (b₁ : ℝ)) - π / 4| ≤ B) :
    let y : ℚ := machinRat 3 n ((a₁ : ℚ) / (b₁ : ℚ))
    0 < |y.num| ∧ |y.num| < (y.den : ℤ) ∧ |(y : ℝ)| ≤ 2 * B ∧
      (n : ℝ) * arctan ((a₁ : ℝ) / (b₁ : ℝ)) - arctan ((y.num : ℝ) / (y.den : ℝ)) = π / 4 ∧
      IsRationalMachinFormula ![(n : ℚ), -1] ![a₁, y.num] ![b₁, y.den] := by
  intro y; set x : ℚ := (a₁ : ℚ) / (b₁ : ℚ)
  have hxR : (x : ℝ) = (a₁ : ℝ) / (b₁ : ℝ) := by dsimp [x]; push_cast; rfl
  have hx_pos : 0 < x := div_pos (Int.cast_pos.mpr ha₁_pos) (Nat.cast_pos.mpr hb₁)
  have hx_lt1 : x < 1 := (div_lt_one (Nat.cast_pos.mpr hb₁)).mpr (by exact_mod_cast ha₁_lt)
  have hbounds := abs_le.mp herr
  obtain ⟨-, hident⟩ := machinR_three_interval_pi_div_four (n := n) (x := (x : ℝ))
    (by rw [hxR]; linarith [pi_gt_three]) (by rw [hxR]; linarith [pi_gt_three])
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hmem := machinRat_eq_zero_mem hn hy0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | h1 | hm1 <;> linarith
  have harc_y : arctan (y : ℝ) = (n : ℝ) * arctan ((a₁ : ℝ) / (b₁ : ℝ)) - π / 4 := by
    rw [cast_machinRat, ← hxR]; linarith [hident]
  obtain ⟨hy_lt1, hy_le2⟩ := abs_lt_one_and_le_two_mul_abs_arctan (u := (y : ℝ))
    (by rw [harc_y]; linarith [pi_gt_three])
  have hy_divR : (y.num : ℝ) / (y.den : ℝ) = (y : ℝ) := by exact_mod_cast y.num_div_den
  have hy_num_lt : |y.num| < (y.den : ℤ) := by
    have hyden : (0 : ℝ) < (y.den : ℝ) := Nat.cast_pos.mpr y.pos
    have h1 := hy_lt1; rw [← hy_divR, abs_div, abs_of_pos hyden, div_lt_one hyden] at h1
    exact_mod_cast h1
  have heq_main :
      (n : ℝ) * arctan ((a₁ : ℝ) / (b₁ : ℝ)) - arctan ((y.num : ℝ) / (y.den : ℝ)) = π / 4 := by
    rw [← hxR, hy_divR, cast_machinRat]; exact hident
  refine ⟨abs_pos.mpr (Rat.num_ne_zero.mpr hy_ne), hy_num_lt, by rw [harc_y] at hy_le2; linarith,
    heq_main, isRationalMachinFormula_iff.mpr ⟨fun i ↦ ?_, ?_⟩⟩
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact ⟨hb₁, by rw [← hxR, abs_of_pos (by exact_mod_cast hx_pos)]; exact_mod_cast hx_lt1⟩
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨y.pos, by rwa [hy_divR]⟩
  · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Rat.cast_natCast, Rat.cast_neg, Rat.cast_one]
    linarith [heq_main]

private lemma le_fib_add_two : ∀ r : ℕ, r ≤ Nat.fib (r + 2)
  | 0 => by simp
  | r + 1 => by
    have hpos : 1 ≤ Nat.fib (r + 1) := Nat.fib_pos.mpr (by omega)
    have hih := le_fib_add_two r
    have hrec : Nat.fib (r + 1 + 2) = Nat.fib (r + 1) + Nat.fib (r + 2) :=
      Nat.fib_add_two (n := r + 1)
    omega

private lemma one_div_logb_ten_inv_lt {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < |u|)
    (hu : |u| < 1 / (10 : ℝ) ^ m) : 1 / logb 10 (1 / |u|) < 1 / (m : ℝ) := by
  have hw : (10 : ℝ) ^ m < 1 / |u| := by
    simpa only [one_div_one_div] using one_div_lt_one_div_of_lt hu0 hu
  have hlog : logb 10 ((10 : ℝ) ^ m) = (m : ℝ) := by
    rw [logb_pow, logb_self_eq_one (by norm_num), mul_one]
  exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hm)
    (hlog ▸ logb_lt_logb (by norm_num) (by positivity) hw)

private lemma exists_two_term_machin_pow_ten_lt {m : ℕ} (hm : 1 ≤ m) :
    ∃ (n b₁ b₂ : ℕ) (a₂ : ℤ),
      1 ≤ n ∧ 1 ≤ b₁ ∧ 1 ≤ b₂ ∧ 0 < |a₂| ∧ |a₂| < (b₂ : ℤ) ∧
        1 / (b₁ : ℝ) < 1 / (10 : ℝ) ^ m ∧ |(a₂ : ℝ) / (b₂ : ℝ)| < 1 / (10 : ℝ) ^ m ∧
        (n : ℝ) * arctan (1 / (b₁ : ℝ)) - arctan ((a₂ : ℝ) / (b₂ : ℝ)) = π / 4 ∧
        IsRationalMachinFormula ![(n : ℚ), -1] ![1, a₂] ![b₁, b₂] := by
  set k : ℕ := 10 ^ m + 1; obtain ⟨hn1, _, hn4q, hfib, -, herr⟩ := pi_convergent_bounds k
  set n : ℕ := (convergent π k).num.toNat; set q : ℕ := (convergent π k).den
  have h10m_le_q : 10 ^ m ≤ q := (le_fib_add_two (10 ^ m)).trans hfib
  have hq1 : 1 ≤ q := (Nat.one_le_pow m 10 (by decide)).trans h10m_le_q
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  set b₁ : ℕ := 4 * q
  have hξ_eq : ((1 : ℤ) : ℝ) / (b₁ : ℝ) = 1 / (4 * (q : ℝ)) := by dsimp [b₁]; push_cast; rfl
  have hn_le : (n : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast hn4q
  have hnξ_err : |(n : ℝ) * (1 / (4 * (q : ℝ))) - π / 4| ≤ 1 / (4 * (q : ℝ) ^ 2) := by
    rw [show (n : ℝ) * (1 / (4 * (q : ℝ))) - π / 4 = -((π - (n : ℝ) / (q : ℝ)) / 4) by
      field_simp [hq_pos.ne']; ring, abs_neg, abs_div, show |(4 : ℝ)| = 4 by norm_num]
    simpa only [div_div, mul_comm ((q : ℝ) ^ 2) 4] using
      div_le_div_of_nonneg_right herr (by norm_num : (0 : ℝ) ≤ 4)
  have hcube_err : (n : ℝ) * (1 / (4 * (q : ℝ))) ^ 3 ≤ 1 / (16 * (q : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_right hn_le (by positivity)).trans_eq (by field_simp [hq_pos.ne']; ring)
  have htot_err : |(n : ℝ) * arctan (((1 : ℤ) : ℝ) / (b₁ : ℝ)) - π / 4| ≤
      5 / (16 * (q : ℝ) ^ 2) := by
    rw [hξ_eq]
    refine (abs_mul_arctan_sub_pi_div_four_le (by positivity) hcube_err hnξ_err).trans_eq ?_
    field_simp [hq_pos.ne']; ring
  have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hB5 : 5 / (16 * (q : ℝ) ^ 2) ≤ 5 / 16 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  let y : ℚ := machinRat 3 n (((1 : ℤ) : ℚ) / (b₁ : ℚ))
  obtain ⟨ha₂_pos, ha₂_lt, hy_le, heq_main, hmachin⟩ :
      0 < |y.num| ∧ |y.num| < (y.den : ℤ) ∧ |(y : ℝ)| ≤ 2 * (5 / (16 * (q : ℝ) ^ 2)) ∧
        (n : ℝ) * arctan (((1 : ℤ) : ℝ) / (b₁ : ℝ)) - arctan ((y.num : ℝ) / (y.den : ℝ)) = π / 4 ∧
        IsRationalMachinFormula ![(n : ℚ), -1] ![1, y.num] ![b₁, y.den] :=
    two_term_machin_of_approx hn1 (by dsimp [b₁]; omega) zero_lt_one (by dsimp [b₁]; omega) hB5
      htot_err
  have hq_ge : (10 : ℝ) ^ m ≤ (q : ℝ) := by exact_mod_cast h10m_le_q
  have hb₁_small : 1 / (b₁ : ℝ) < 1 / (10 : ℝ) ^ m := one_div_lt_one_div_of_lt (by positivity)
    (by rw [show (b₁ : ℝ) = 4 * (q : ℝ) by dsimp [b₁]; push_cast; rfl]; linarith)
  have hy_small : |(y.num : ℝ) / (y.den : ℝ)| < 1 / (10 : ℝ) ^ m := by
    rw [show (y.num : ℝ) / (y.den : ℝ) = (y : ℝ) by exact_mod_cast y.num_div_den]
    have hy_bd : |(y : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := hy_le.trans (by
      rw [show 2 * (5 / (16 * (q : ℝ) ^ 2)) = (5 / 8) * (1 / (q : ℝ) ^ 2) by ring]
      exact mul_le_of_le_one_left (by positivity) (by norm_num))
    have h10_gt1 : (1 : ℝ) < (10 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
    exact hy_bd.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by nlinarith))
  exact ⟨n, b₁, y.den, y.num, hn1, by dsimp [b₁]; omega, y.pos, ha₂_pos, ha₂_lt, hb₁_small,
    hy_small, by simpa only [Int.cast_one] using heq_main, hmachin⟩

/-- For every `ε > 0`, there exist positive natural numbers `n, b₁, b₂` and an integer `a₂` with
`0 < |a₂| < b₂` such that `n * arctan (1 / b₁) - arctan (a₂ / b₂) = π / 4`, the tuple defines a
valid `IsRationalMachinFormula`, and its Lehmer measure is strictly less than `ε`. -/
theorem exists_two_term_machin_lehmerMeasure_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (n b₁ b₂ : ℕ) (a₂ : ℤ),
      1 ≤ n ∧ 1 ≤ b₁ ∧ 1 ≤ b₂ ∧ 0 < |a₂| ∧ |a₂| < (b₂ : ℤ) ∧
        (n : ℝ) * arctan (1 / (b₁ : ℝ)) - arctan ((a₂ : ℝ) / (b₂ : ℝ)) = π / 4 ∧
        IsRationalMachinFormula ![(n : ℚ), -1] ![1, a₂] ![b₁, b₂] ∧
        lehmerMeasure ![1, a₂] ![b₁, b₂] < ε := by
  set m : ℕ := ⌈2 / ε⌉₊ + 1; have hm1 : 1 ≤ m := Nat.succ_pos _
  have hm_gt : 2 / ε < (m : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨n, b₁, b₂, a₂, hn1, hb₁1, hb₂1, ha₂_pos, ha₂_lt, hb₁_small, hy_small, heq_main,
    hmachin⟩ := exists_two_term_machin_pow_ten_lt hm1
  refine ⟨n, b₁, b₂, a₂, hn1, hb₁1, hb₂1, ha₂_pos, ha₂_lt, heq_main, hmachin, ?_⟩
  rw [lehmerMeasure_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_one, div_one]
  have hb₁_pos : (0 : ℝ) < (b₁ : ℝ) := Nat.cast_pos.mpr hb₁1
  have hy_pos : (0 : ℝ) < |(a₂ : ℝ) / (b₂ : ℝ)| := abs_pos.mpr
    (div_ne_zero (Int.cast_ne_zero.mpr (abs_pos.mp ha₂_pos)) (Nat.cast_pos.mpr hb₂1).ne')
  have h1 : 1 / logb 10 |(b₁ : ℝ)| < 1 / (m : ℝ) := by
    simpa [abs_of_pos hb₁_pos] using one_div_logb_ten_inv_lt hm1 (u := 1 / (b₁ : ℝ))
      (by positivity) (by rwa [abs_of_pos (one_div_pos.mpr hb₁_pos)])
  have h2 : 1 / logb 10 |(b₂ : ℝ) / (a₂ : ℝ)| < 1 / (m : ℝ) := by
    rw [show |(b₂ : ℝ) / (a₂ : ℝ)| = 1 / |(a₂ : ℝ) / (b₂ : ℝ)| by
      rw [abs_div, abs_div, one_div_div]]
    exact one_div_logb_ten_inv_lt hm1 hy_pos hy_small
  have htwo_div : 2 / (m : ℝ) < ε :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hm1)).mpr (by have := (div_lt_iff₀ hε).mp hm_gt; linarith)
  linarith [show 1 / (m : ℝ) + 1 / (m : ℝ) = 2 / (m : ℝ) by ring]

/-- Explicit first-convergent (`k = 1`, `p₁ / q₁ = 22 / 7`, `b₁ = 28`) instance of the
continued-fraction Machin formula. -/
theorem pi_convergent_one_machin_formula :
    convergent π 1 = 22 / 7 ∧
      22 * arctan (1 / 28 : ℝ) - arctan (machinRat 3 22 (1 / 28) : ℝ) = π / 4 := by
  have hc1 : convergent π 1 = 22 / 7 := by
    rw [Real.convergent_succ, Real.convergent_zero, pi_floor_eq_three]
    have hfr : Int.fract π = π - 3 := by rw [Int.fract, pi_floor_eq_three]; norm_num
    have hpos : 0 < π - 3 := by linarith [pi_gt_d4]
    have hfl7 : ⌊(Int.fract π)⁻¹⌋ = 7 := by
      rw [hfr, Int.floor_eq_iff]
      exact ⟨(le_inv_comm₀ (by norm_num) hpos).mpr (by norm_num; linarith [pi_lt_d4]),
        (inv_lt_comm₀ hpos (by norm_num)).mpr (by norm_num; linarith [pi_gt_d4])⟩
    rw [hfl7]; norm_num
  refine ⟨hc1, ?_⟩; rw [cast_machinRat]
  simpa using (machinR_three_linear_interval_pi_div_four (n := 22) (x := (1 / 28 : ℝ))
    (by linarith [pi_gt_three]) (by linarith [pi_gt_three])).2.2

/-! ### Cubic arctangent splitting identity and `N`-term small-Lehmer-measure corollary -/

/-- Exact cubic arctangent splitting identity valid for all `x : ℝ`:
`arctan x = 2 * arctan (2 * x) - arctan (4 * x ^ 3 + 3 * x)`. -/
theorem arctan_eq_two_mul_arctan_two_mul_sub_cubic (x : ℝ) :
    arctan x = 2 * arctan (2 * x) - arctan (4 * x ^ 3 + 3 * x) := by
  let f : ℝ → ℝ := fun t ↦ 2 * arctan (2 * t) - arctan (4 * t ^ 3 + 3 * t) - arctan t
  have hderiv : ∀ t : ℝ, HasDerivAt f 0 t := fun t ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ 2 * arctan (2 * u)) (2 * (2 / (1 + (2 * t) ^ 2))) t := by
      simpa only [id_eq, mul_one, one_div, inv_mul_eq_div] using
        (((hasDerivAt_id t).const_mul (2 : ℝ)).arctan).const_mul (2 : ℝ)
    have hpoly : HasDerivAt (fun u : ℝ ↦ 4 * u ^ 3 + 3 * u) (12 * t ^ 2 + 3) t := by
      convert ((hasDerivAt_pow 3 t).const_mul (4 : ℝ)).fun_add
        ((hasDerivAt_id' t).const_mul (3 : ℝ)) using 1
      simp; ring
    have hd2 : HasDerivAt (fun u : ℝ ↦ arctan (4 * u ^ 3 + 3 * u))
        ((12 * t ^ 2 + 3) / (1 + (4 * t ^ 3 + 3 * t) ^ 2)) t := by
      simpa only [one_div, inv_mul_eq_div] using hpoly.arctan
    have hd3 : HasDerivAt arctan (1 / (1 + t ^ 2)) t := by simpa [one_div] using hasDerivAt_arctan t
    convert (hd1.fun_sub hd2).fun_sub hd3 using 1
    have hp1 : 1 + (2 * t) ^ 2 ≠ 0 := by positivity
    have hp2 : 1 + (4 * t ^ 3 + 3 * t) ^ 2 ≠ 0 := by positivity
    have hp3 : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hp1, hp2, hp3]; ring
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) x 0
  have hf0 : f 0 = 0 := by simp [f]
  linarith

private lemma forall_snoc₂ {n : ℕ} {α : Type*} (P : α → Prop) {f : Fin n → α} {a b : α}
    (hf : ∀ i, P (f i)) (ha : P a) (hb : P b) (k : Fin (n + 2)) :
    P (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) f a) b k) :=
  Fin.lastCases (by simpa using hb)
    (fun j ↦ by simpa using Fin.lastCases (by simpa using ha) (fun i ↦ by simpa using hf i) j) k

private lemma strictMono_snoc {n : ℕ} {f : Fin (n + 1) → ℚ} (hf : StrictMono f) {a : ℚ}
    (ha : f (Fin.last n) < a) : StrictMono (Fin.snoc (α := fun _ ↦ ℚ) f a) := by
  intro i j
  refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · exact fun h ↦ absurd h (lt_irrefl _)
  · exact fun _ ↦ by simpa using (hf.monotone (Fin.le_last i₀)).trans_lt ha
  · exact fun h ↦ absurd h (not_lt_of_ge (Fin.le_last _))
  · exact fun h ↦ by simpa using hf (Fin.castSucc_lt_castSucc_iff.mp h)

private def IsSmallMachinTuple (d : ℕ) (B : ℝ) (r : Fin (d + 2) → ℤ) (z : Fin (d + 2) → ℚ) :
    Prop :=
  (∀ k, r k ≠ 0) ∧ (∀ k, 0 < z k) ∧ StrictMono z ∧ (∀ k, (z k : ℝ) < B) ∧
    ∑ k : Fin (d + 2), (r k : ℝ) * arctan (z k : ℝ) = π / 4

private lemma split_step {d : ℕ} {B : ℝ} (hB : 4 * B ≤ 1 / 2)
    {r : Fin (d + 2) → ℤ} {z : Fin (d + 2) → ℚ} (h : IsSmallMachinTuple d B r z) :
    ∃ r' z', IsSmallMachinTuple (d + 1) (4 * B) r' z' := by
  obtain ⟨hr, hz_pos, hz_mono, hz_lt, hsum⟩ := h
  set u : ℚ := z (Fin.last (d + 1)); set w : ℤ := r (Fin.last (d + 1))
  have hu_pos : 0 < u := hz_pos _; have huR_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have huR_lt : (u : ℝ) < B := hz_lt _; have hw_ne : w ≠ 0 := hr _
  let r' : Fin (d + 3) → ℤ :=
    Fin.snoc (Fin.snoc (fun i : Fin (d + 1) ↦ r i.castSucc) (2 * w)) (-w)
  let z' : Fin (d + 3) → ℚ :=
    Fin.snoc (Fin.snoc (fun i : Fin (d + 1) ↦ z i.castSucc) (2 * u)) (4 * u ^ 3 + 3 * u)
  have hz_pre : StrictMono (fun i : Fin (d + 1) ↦ z i.castSucc) :=
    fun _ _ hlt ↦ hz_mono (Fin.castSucc_lt_castSucc_iff.mpr hlt)
  have hz_mid := strictMono_snoc hz_pre (a := 2 * u)
    ((hz_mono.monotone (Fin.le_last _)).trans_lt (by linarith))
  have hcub_gt : (Fin.snoc (α := fun _ ↦ ℚ) (fun i : Fin (d + 1) ↦ z i.castSucc) (2 * u))
      (Fin.last (d + 1)) < 4 * u ^ 3 + 3 * u := by
    rw [Fin.snoc_last]; have : 0 < 4 * u ^ 3 + u := by positivity
    linarith
  have hcub_lt : ((4 * u ^ 3 + 3 * u : ℚ) : ℝ) < 4 * B := by
    push_cast; have : (u : ℝ) ^ 2 ≤ 1 / 4 := by nlinarith
    have : 4 * (u : ℝ) ^ 3 ≤ (u : ℝ) := by nlinarith
    linarith
  refine ⟨r', z',
    forall_snoc₂ (fun x : ℤ ↦ x ≠ 0) (fun i ↦ hr i.castSucc)
      (mul_ne_zero (by decide) hw_ne) (neg_ne_zero.mpr hw_ne),
    forall_snoc₂ (fun x : ℚ ↦ 0 < x) (fun i ↦ hz_pos i.castSucc) (by linarith) (by positivity),
    strictMono_snoc hz_mid hcub_gt,
    forall_snoc₂ (fun x : ℚ ↦ (x : ℝ) < 4 * B)
      (fun i ↦ (hz_lt i.castSucc).trans (by linarith)) (by push_cast; linarith) hcub_lt, ?_⟩
  dsimp only [r', z']; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [Fin.sum_univ_castSucc] at hsum; push_cast
  have htail :
      2 * (w : ℝ) * arctan (2 * (u : ℝ)) + -(w : ℝ) * arctan (4 * (u : ℝ) ^ 3 + 3 * (u : ℝ)) =
        (w : ℝ) * arctan (u : ℝ) := by
    rw [arctan_eq_two_mul_arctan_two_mul_sub_cubic (u : ℝ)]; ring
  change (∑ i : Fin (d + 1), (r i.castSucc : ℝ) * arctan (z i.castSucc : ℝ)) +
    (w : ℝ) * arctan (u : ℝ) = π / 4 at hsum
  linarith

private lemma pair_base {L : ℕ} {w₁ w₂ : ℤ} {u₁ u₂ : ℚ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hlt : u₁ < u₂)
    (h1 : (u₁ : ℝ) < 1 / (10 : ℝ) ^ L) (h2 : (u₂ : ℝ) < 1 / (10 : ℝ) ^ L)
    (hsum : (w₁ : ℝ) * arctan (u₁ : ℝ) + (w₂ : ℝ) * arctan (u₂ : ℝ) = π / 4) :
    ∃ r₀ z₀, IsSmallMachinTuple 0 ((4 : ℝ) ^ 0 / (10 : ℝ) ^ L) r₀ z₀ := by
  refine ⟨![w₁, w₂], ![u₁, u₂], fun k ↦ by fin_cases k <;> [exact hw₁; exact hw₂],
    fun k ↦ by fin_cases k <;> [exact hu₁; exact hu₂], fun i j hij ↦ ?_,
    fun k ↦ by fin_cases k <;> [simpa using h1; simpa using h2],
    by simpa [Fin.sum_univ_two] using hsum⟩
  fin_cases i <;> fin_cases j
  exacts [absurd hij (lt_irrefl _), hlt, absurd hij (by decide), absurd hij (lt_irrefl _)]

/-- For every `N ≥ 2` and every `ε > 0`, there exists an `N`-term rational Machin-like formula
`∑ k, (r k / n k) * arctan (a k / b k) = π / 4` with `1 ≤ n k`, `∏ k, r k ≠ 0`, nonzero proper
fractions `0 < |a k| < b k`, pairwise distinct rational arguments `a k / b k`, and Lehmer measure
strictly less than `ε`. -/
theorem exists_n_term_machin_lehmerMeasure_lt {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : Fin N → ℤ) (n : Fin N → ℕ) (a : Fin N → ℤ) (b : Fin N → ℕ),
      (∀ k, 1 ≤ n k) ∧ (∏ k, r k ≠ 0) ∧
        (∀ k, 0 < |a k| ∧ |a k| < (b k : ℤ)) ∧
        Function.Injective (fun k ↦ (a k : ℚ) / (b k : ℚ)) ∧
        (∑ k : Fin N, ((r k : ℝ) / (n k : ℝ)) * arctan ((a k : ℝ) / (b k : ℝ)) = π / 4) ∧
        IsRationalMachinFormula (fun k ↦ (r k : ℚ) / (n k : ℚ)) a b ∧
        lehmerMeasure a b < ε := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hN
  set m : ℕ := ⌈((D + 2 : ℕ) : ℝ) / ε⌉₊ + 1; have hm1 : 1 ≤ m := Nat.succ_pos _
  have hm_gt : ((D + 2 : ℕ) : ℝ) / ε < (m : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  set L : ℕ := D + m + 1
  obtain ⟨n₀, b₁, b₂, a₂, hn₀, hb₁1, hb₂1, ha₂_pos, _, hu₁_lt, hu₂_abs_lt, heq2, -⟩ :=
    exists_two_term_machin_pow_ten_lt (m := L) (by dsimp [L]; omega)
  set u₁ : ℚ := 1 / (b₁ : ℚ); set w₁ : ℤ := (n₀ : ℤ)
  set u₂ : ℚ := ((|a₂| : ℤ) : ℚ) / (b₂ : ℚ); set w₂ : ℤ := if 0 < a₂ then -1 else 1
  have hu₁_pos : 0 < u₁ := one_div_pos.mpr (Nat.cast_pos.mpr hb₁1)
  have hu₂_pos : 0 < u₂ := div_pos (by exact_mod_cast ha₂_pos) (Nat.cast_pos.mpr hb₂1)
  have hw₁_ne : w₁ ≠ 0 := by dsimp [w₁]; omega
  have hw₂_ne : w₂ ≠ 0 := by dsimp [w₂]; split_ifs <;> decide
  have hsum_u : (w₁ : ℝ) * arctan (u₁ : ℝ) + (w₂ : ℝ) * arctan (u₂ : ℝ) = π / 4 := by
    have h1 : (w₁ : ℝ) * arctan (u₁ : ℝ) = (n₀ : ℝ) * arctan (1 / (b₁ : ℝ)) := by
      dsimp [w₁, u₁]; push_cast; rfl
    have h2 : (w₂ : ℝ) * arctan (u₂ : ℝ) = -arctan ((a₂ : ℝ) / (b₂ : ℝ)) := by
      dsimp [w₂, u₂]; split_ifs with hpos
      · rw [abs_of_pos hpos]; push_cast; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) (abs_pos.mp ha₂_pos))]
        push_cast; rw [neg_div, arctan_neg]; ring
    linarith [heq2]
  have hu₁R_lt : (u₁ : ℝ) < 1 / (10 : ℝ) ^ L := by simpa [u₁] using hu₁_lt
  have hu₂R_lt : (u₂ : ℝ) < 1 / (10 : ℝ) ^ L := by
    rw [abs_div, show |(b₂ : ℝ)| = (b₂ : ℝ) from abs_of_nonneg (Nat.cast_nonneg b₂)] at hu₂_abs_lt
    simpa [u₂, Rat.cast_div, Rat.cast_intCast, Int.cast_abs, Rat.cast_natCast] using hu₂_abs_lt
  have h10L_gt1 : (1 : ℝ) < (10 : ℝ) ^ L := one_lt_pow₀ (by norm_num) (by dsimp [L]; omega)
  have hu₁_ne_u₂ : u₁ ≠ u₂ := fun heq ↦ by
    rw [← heq, ← add_mul] at hsum_u
    by_cases hsumw : w₁ + w₂ = 0
    · rw [show (w₁ : ℝ) + (w₂ : ℝ) = 0 by exact_mod_cast hsumw, zero_mul] at hsum_u
      linarith [pi_pos]
    · have hwR_ne : (w₁ : ℝ) + (w₂ : ℝ) ≠ 0 := by exact_mod_cast hsumw
      have hmem := arctan_rat_eq_rat_mul_pi_iff.mp ⟨1 / (4 * (w₁ + w₂ : ℚ)), by
        push_cast; field_simp [hwR_ne]; linarith⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      have hu₁_lt1 : u₁ < 1 := by
        exact_mod_cast hu₁R_lt.trans ((div_lt_one (by positivity)).mpr h10L_gt1)
      rcases hmem with h0 | h1 | hm1' <;> linarith
  have hind : ∀ d : ℕ, d ≤ D →
      ∃ r_d z_d, IsSmallMachinTuple d ((4 : ℝ) ^ d / (10 : ℝ) ^ L) r_d z_d := by
    intro d hd; induction d with
    | zero =>
      rcases lt_or_gt_of_ne hu₁_ne_u₂ with hlt | hgt
      · exact pair_base hw₁_ne hw₂_ne hu₁_pos hu₂_pos hlt hu₁R_lt hu₂R_lt hsum_u
      · exact pair_base hw₂_ne hw₁_ne hu₂_pos hu₁_pos hgt hu₂R_lt hu₁R_lt (by linarith [hsum_u])
    | succ d ih =>
      obtain ⟨r_d, z_d, hstep⟩ := ih (by omega)
      have hB : 4 * ((4 : ℝ) ^ d / (10 : ℝ) ^ L) ≤ 1 / 2 := by
        have h4le10 : (4 : ℝ) ^ (d + 1) ≤ (10 : ℝ) ^ D :=
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
            (pow_le_pow_right₀ (by norm_num) hd)
        have h10m1 : (100 : ℝ) ≤ (10 : ℝ) ^ (m + 1) := by
          calc (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
            _ ≤ (10 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [show 4 * ((4 : ℝ) ^ d / (10 : ℝ) ^ L) = (4 : ℝ) ^ (d + 1) / (10 : ℝ) ^ L by ring,
          show (10 : ℝ) ^ L = (10 : ℝ) ^ D * (10 : ℝ) ^ (m + 1) by
            dsimp [L]; rw [add_assoc, pow_add], div_le_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) < (10 : ℝ) ^ D by positivity]
      obtain ⟨r', z', h'⟩ := split_step hB hstep
      exact ⟨r', z', by rwa [show (4 : ℝ) ^ (d + 1) / (10 : ℝ) ^ L =
        4 * ((4 : ℝ) ^ d / (10 : ℝ) ^ L) by ring]⟩
  obtain ⟨r, z, hr, hz_pos, hz_mono, hz_lt, hz_sum⟩ := hind D le_rfl
  let n : Fin (D + 2) → ℕ := fun _ ↦ 1
  let a : Fin (D + 2) → ℤ := fun k ↦ (z k).num; let b : Fin (D + 2) → ℕ := fun k ↦ (z k).den
  have hz_bound : ∀ k : Fin (D + 2), (z k : ℝ) < 1 / (10 : ℝ) ^ m := fun k ↦
    (hz_lt k).trans (by
      have h4le10 : (4 : ℝ) ^ D ≤ (10 : ℝ) ^ D := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rw [show (10 : ℝ) ^ L = (10 : ℝ) ^ D * (10 : ℝ) ^ m * 10 by
        dsimp [L]; rw [pow_add, pow_add, pow_one], div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpos : (0 : ℝ) < (10 : ℝ) ^ D * (10 : ℝ) ^ m := by positivity
      linarith [mul_le_mul_of_nonneg_right h4le10 (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ m)])
  have hab_divR : ∀ k, (a k : ℝ) / (b k : ℝ) = (z k : ℝ) := fun k ↦ by
    exact_mod_cast (z k).num_div_den
  have hab_lt1 : ∀ k, |(a k : ℝ) / (b k : ℝ)| < 1 := fun k ↦ by
    rw [hab_divR k, abs_of_pos (by exact_mod_cast hz_pos k)]
    exact (hz_bound k).trans
      ((div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega)))
  have hab_bounds : ∀ k, 0 < |a k| ∧ |a k| < (b k : ℤ) := fun k ↦ by
    have hb_posR : (0 : ℝ) < (b k : ℝ) := Nat.cast_pos.mpr (z k).pos
    have h := hab_lt1 k; rw [abs_div, abs_of_pos hb_posR, div_lt_one hb_posR] at h
    exact ⟨abs_pos.mpr (Rat.num_pos.mpr (hz_pos k)).ne', by exact_mod_cast h⟩
  have hinj : Function.Injective (fun k ↦ (a k : ℚ) / (b k : ℚ)) := by
    simpa only [show ∀ k, (a k : ℚ) / (b k : ℚ) = z k from fun k ↦ (z k).num_div_den] using
      hz_mono.injective
  have hsumN :
      ∑ k : Fin (D + 2), ((r k : ℝ) / (n k : ℝ)) * arctan ((a k : ℝ) / (b k : ℝ)) = π / 4 := by
    simpa only [n, Nat.cast_one, div_one, hab_divR] using hz_sum
  have hmachinN : IsRationalMachinFormula (fun k ↦ (r k : ℚ) / (n k : ℚ)) a b :=
    isRationalMachinFormula_iff.mpr ⟨fun k ↦ ⟨(z k).pos, hab_lt1 k⟩,
      by simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hsumN⟩
  refine ⟨r, n, a, b, fun _ ↦ le_rfl, Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr k,
    hab_bounds, hinj, hsumN, hmachinN, ?_⟩
  rw [show lehmerMeasure a b = lehmerMeasureRat z from lehmerMeasure_num_den_eq_lehmerMeasureRat z,
    lehmerMeasureRat_def]
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (D + 2))),
      1 / logb 10 |1 / (z k : ℝ)| < 1 / (m : ℝ) := fun k _ ↦ by
    have hzk_pos : (0 : ℝ) < (z k : ℝ) := by exact_mod_cast hz_pos k
    simpa only [abs_div, abs_one] using one_div_logb_ten_inv_lt hm1 (u := (z k : ℝ))
      (abs_pos_of_pos hzk_pos) (by rw [abs_of_pos hzk_pos]; exact hz_bound k)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hterm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    at hsum_lt
  exact hsum_lt.trans ((div_lt_iff₀ (Nat.cast_pos.mpr hm1)).mpr
    (by have := (div_lt_iff₀ hε).mp hm_gt; linarith))

/-! ### Dyadic continued-fraction family associated with `π / 2^{m + 2}` -/

private lemma dyadic_convergent_succ {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    convergent (π / (2 : ℝ) ^ (m + 2)) (j + 1) =
      (convergent ((2 : ℝ) ^ (m + 2) / π) j)⁻¹ := by
  set α : ℝ := π / (2 : ℝ) ^ (m + 2)
  have h4 : (16 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt1 : α < 1 := (div_lt_one (by positivity)).mpr (by linarith [pi_lt_four])
  have hfl : ⌊α⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp [hα_pos.le], by simpa using hα_lt1⟩
  rw [Real.convergent_succ, hfl, show Int.fract α = α by rw [Int.fract, hfl]; simp]
  simp [α, inv_div]

/-- For every `m ≥ 2` and positive convergent index `k ≥ 1`, letting
`x = convergent (π / 2 ^ (m + 2)) k` and `y = machinRat 3 (2 ^ m) x`, both `x` and `y` are
nonzero proper fractions in `(-1, 1)`, `2 ^ m * arctan x - arctan y = π / 4`, and their reduced
numerators and denominators form a two-term `IsRationalMachinFormula`. -/
theorem dyadic_convergent_machin_formula {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    let x : ℚ := convergent (π / (2 : ℝ) ^ (m + 2)) k
    let y : ℚ := machinRat 3 (2 ^ m) x
    0 < x ∧ x < 1 ∧ 0 < |y.num| ∧ |y.num| < (y.den : ℤ) ∧
      ((2 ^ m : ℕ) : ℝ) * arctan (x : ℝ) - arctan (y : ℝ) = π / 4 ∧
      IsRationalMachinFormula ![((2 ^ m : ℕ) : ℚ), -1] ![x.num, y.num] ![x.den, y.den] := by
  intro x y; set α : ℝ := π / (2 : ℝ) ^ (m + 2)
  have h2m_ge4 : 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have h2mR_ge4 : (4 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h2m_ge4
  have hpow_split : (2 : ℝ) ^ (m + 2) = ((2 ^ m : ℕ) : ℝ) * 4 := by push_cast; ring
  have hinv_ge : ((2 ^ m : ℕ) : ℝ) < (2 : ℝ) ^ (m + 2) / π := by
    rw [lt_div_iff₀ pi_pos, hpow_split]; nlinarith [pi_lt_four]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hx_inv : x = (convergent ((2 : ℝ) ^ (m + 2) / π) j)⁻¹ := dyadic_convergent_succ hm j
  have hconv_ge : ((2 ^ m : ℕ) : ℚ) ≤ convergent ((2 : ℝ) ^ (m + 2) / π) j := by
    simpa using int_le_convergent (m := (2 ^ m : ℕ)) (by exact_mod_cast hinv_ge.le) j
  have h2mQ_ge4 : (4 : ℚ) ≤ ((2 ^ m : ℕ) : ℚ) := by exact_mod_cast h2m_ge4
  have hx_pos : 0 < x := by rw [hx_inv]; exact inv_pos.mpr (by linarith)
  have hx_le : x ≤ 1 / ((2 ^ m : ℕ) : ℚ) := by
    rw [hx_inv, one_div]; exact inv_anti₀ (by positivity) hconv_ge
  have hx_lt1 : x < 1 := hx_le.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hden_ge : 2 ^ m ≤ x.den := by
    have hnum1 : (1 : ℚ) ≤ (x.num : ℚ) := by exact_mod_cast Rat.num_pos.mpr hx_pos
    have hcross := (div_le_div_iff₀ (Nat.cast_pos.mpr x.pos) (by positivity)).mp
      (x.num_div_den.symm ▸ hx_le)
    exact_mod_cast (by nlinarith : ((2 ^ m : ℕ) : ℚ) ≤ (x.den : ℚ))
  have hxR_err : |(x : ℝ) - α| ≤ 1 / ((2 ^ m : ℕ) : ℝ) ^ 2 := by
    rw [abs_sub_comm]; have hc := abs_sub_convergent_le_one_div_den_sq α (j + 1)
    change |α - (x : ℝ)| ≤ 1 / (x.den : ℝ) ^ 2 at hc
    exact hc.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hden_ge) 2))
  have hlin_err : |((2 ^ m : ℕ) : ℝ) * (x : ℝ) - π / 4| ≤ 1 / 4 := by
    have hmul_α : ((2 ^ m : ℕ) : ℝ) * α = π / 4 := by
      dsimp [α]; rw [hpow_split]; field_simp [show ((2 ^ m : ℕ) : ℝ) ≠ 0 by positivity]
    rw [← hmul_α, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hxR_err (by positivity)).trans
      ((by field_simp [show ((2 ^ m : ℕ) : ℝ) ≠ 0 by positivity] :
        ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ) ^ 2) = 1 / ((2 ^ m : ℕ) : ℝ)).trans_le
        (one_div_le_one_div_of_le (by norm_num) h2mR_ge4))
  have hxR_nonneg : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_pos.le
  have hxR_le : (x : ℝ) ≤ 1 / ((2 ^ m : ℕ) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hx_le
  have hcube_err : ((2 ^ m : ℕ) : ℝ) * (x : ℝ) ^ 3 ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxR_nonneg hxR_le 3) (by positivity)).trans
      ((by field_simp [show ((2 ^ m : ℕ) : ℝ) ≠ 0 by positivity] :
        ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ)) ^ 3 = 1 / ((2 ^ m : ℕ) : ℝ) ^ 2).trans_le
        (one_div_le_one_div_of_le (by norm_num) (by nlinarith)))
  have hx_divR : (x.num : ℝ) / (x.den : ℝ) = (x : ℝ) := by exact_mod_cast x.num_div_den
  have htot_err : |((2 ^ m : ℕ) : ℝ) * arctan ((x.num : ℝ) / (x.den : ℝ)) - π / 4| ≤ 5 / 16 := by
    rw [hx_divR]
    exact (abs_mul_arctan_sub_pi_div_four_le hxR_nonneg hcube_err hlin_err).trans_eq (by norm_num)
  have hx_num_lt : x.num < (x.den : ℤ) := by
    have h : (x.num : ℝ) < (x.den : ℝ) :=
      (div_lt_one (Nat.cast_pos.mpr x.pos)).mp (by rw [hx_divR]; exact_mod_cast hx_lt1)
    exact_mod_cast h
  obtain ⟨hy_pos, hy_lt, -, heq_main, hmachin⟩ :=
    two_term_machin_of_approx (n := 2 ^ m) (b₁ := x.den) (a₁ := x.num) (B := 5 / 16)
      (by omega) x.pos (Rat.num_pos.mpr hx_pos) hx_num_lt le_rfl htot_err
  rw [show machinRat 3 (2 ^ m) ((x.num : ℚ) / (x.den : ℚ)) = y by rw [x.num_div_den]]
    at hy_pos hy_lt heq_main hmachin
  have hy_divR : (y.num : ℝ) / (y.den : ℝ) = (y : ℝ) := by exact_mod_cast y.num_div_den
  rw [hx_divR, hy_divR] at heq_main
  exact ⟨hx_pos, hx_lt1, hy_pos, hy_lt, heq_main, hmachin⟩

/-- At `m = 5` and `k = 1`, the first positive convergent of `π / 2 ^ 7 = π / 128` is `1 / 40`,
yielding `32 * arctan (1 / 40) - arctan (machinRat 3 32 (1 / 40)) = π / 4`. -/
theorem dyadic_convergent_five_one :
    convergent (π / (2 : ℝ) ^ 7) 1 = 1 / 40 ∧
      32 * arctan (1 / 40 : ℝ) - arctan (machinRat 3 32 (1 / 40) : ℝ) = π / 4 := by
  have hc1 : convergent (π / (2 : ℝ) ^ 7) 1 = 1 / 40 := by
    rw [show (7 : ℕ) = 5 + 2 from rfl, dyadic_convergent_succ (by decide) 0, Real.convergent_zero]
    have hfl40 : ⌊(2 : ℝ) ^ (5 + 2) / π⌋ = 40 := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ pi_pos).mpr (by norm_num; linarith [pi_lt_d4]),
        (div_lt_iff₀ pi_pos).mpr (by norm_num; linarith [pi_gt_d4])⟩
    rw [hfl40]; norm_num
  refine ⟨hc1, ?_⟩; rw [cast_machinRat]
  simpa using (machinR_three_linear_interval_pi_div_four (n := 32) (x := (1 / 40 : ℝ))
    (by linarith [pi_gt_three]) (by linarith [pi_gt_three])).2.2

end Papers.arxiv_2302_00154
