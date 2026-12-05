module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wu, Guangwu Xu, "Qin's Algorithm,
   Continued Fractions and 2-dimensional Lattices", arXiv:2310.09103,
   https://arxiv.org/abs/2310.09103v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Intermediate
public import Papers.arxiv_2310_09103.ContinuedFractions
public import Papers.arxiv_2310_09103.Lattice

import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shortest Vectors from Qin's Algorithm

Formalization of Lemma 4.1 and Theorem 4.2 of
Han Wu and Guangwu Xu, *Qin's Algorithm, Continued Fractions and 2-dimensional Lattices*
(`arXiv:2310.09103v3`), under standard Lean axioms.

## Main declarations

- **Diophantine approximation criteria (Lemma 4.1)**: `legendre_div_eq_convergent`,
  `fatou_khinchin_lang_div`, and sharpness counterexamples `not_lem_lang_part1_le_counterexample`,
  `not_lem_lang_part2_le_counterexample`, `not_lem_lang_part2_one_le_index_counterexample`.
- **Shortest vector from an s-state (Theorem 4.2)**: `exists_sState_shortestVector`.

## Source correspondence

From `QinAlgoirthmAndConsequences.tex` (`arXiv:2310.09103v3`),
Section 4:
- **Lemma 4.1** (`\label{lem:lang}`, lines 1088–1122): `legendre_div_eq_convergent` (part 1,
  sharp strict form), `fatou_khinchin_lang_div` (part 2, sharp strict form with the `j = 0` term),
  and counterexamples `not_lem_lang_part1_le_counterexample`,
  `not_lem_lang_part2_le_counterexample`, `not_lem_lang_part2_one_le_index_counterexample`.
- **Theorem 4.2** (`\label{thm:sv}`, lines 1064–1084): `exists_sState_shortestVector`.

## Formalization notes

In Lemma 4.1 (`\label{lem:lang}`, lines 1088–1122):
1. Part 1 states the non-strict inequality `|λ - u / v| ≤ 1 / (2 v²)`, which fails at
   `λ = 1 / 2`, `u = 1`, `v = 1` (`not_lem_lang_part1_le_counterexample`). The sharp strict form
   `legendre_div_eq_convergent` holds and suffices for the proof of Theorem 4.2.
2. Part 2 states the non-strict inequality `|λ - u / v| ≤ 1 / v²` and omits the `j = 0` extreme
   intermediate fraction `(⌊λ⌋ + 1) / 1` (corresponding to `(\alpha_{-1}, \beta_{-1}) = (1, 0)`).
   The non-strict bound fails at `λ = 1 / 4`, `u = 1`, `v = 2`
   (`not_lem_lang_part2_le_counterexample`), and restricting to `1 ≤ j` fails at `λ = 1 / 3`,
   `u = 1`, `v = 1` (`not_lem_lang_part2_one_le_index_counterexample`). The sharp strict form
   `fatou_khinchin_lang_div` (and its reduced integer-pair form) holds and suffices for
   Theorem 4.2.
-/

public section

namespace Papers.arxiv_2310_09103

/-! ### 1. Legendre and Fatou–Khinchin–Lang criteria and sharpness counterexamples -/

/-- Legendre's theorem in unreduced rational form: if `1 ≤ v` and
`|ξ - u / v| < 1 / (2 v²)`, then `u / v` equals a regular continued-fraction convergent
`ξ.convergent j` for some `j : ℕ`. -/
theorem legendre_div_eq_convergent {ξ : ℝ} {u : ℤ} {v : ℕ} (hv : 1 ≤ v)
    (herr : |ξ - (u : ℝ) / v| < 1 / (2 * (v : ℝ) ^ 2)) :
    ∃ j : ℕ, (u : ℚ) / v = ξ.convergent j := by
  set r : ℚ := (u : ℚ) / v
  have hdvd : r.den ∣ v := by
    simpa [r, div_eq_mul_inv, Rat.inv_natCast_den_of_pos hv] using
      Rat.mul_den_dvd (u : ℚ) (v : ℚ)⁻¹
  have hden_le : (r.den : ℝ) ≤ v := by exact_mod_cast Nat.le_of_dvd hv hdvd
  have hr_pos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have herr_r : |ξ - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    have hcast : (r : ℝ) = (u : ℝ) / v := by simp [r]
    rw [hcast]
    refine herr.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith
  exact Real.exists_rat_eq_convergent herr_r

/-- Counterexample showing that replacing `<` by `≤` in Legendre's criterion fails at
`ξ = 1 / 2`, `u = 1`, `v = 1`. -/
theorem not_lem_lang_part1_le_counterexample :
    ∃ (ξ : ℝ) (u : ℤ) (v : ℕ), 1 ≤ v ∧
      |ξ - (u : ℝ) / v| ≤ 1 / (2 * (v : ℝ) ^ 2) ∧
      ∀ j : ℕ, (u : ℚ) / v ≠ ξ.convergent j :=
  ⟨1 / 2, 1, 1, le_rfl, Real.not_legendre_le_half_witness⟩

/-- Fatou–Khinchin–Lang theorem in unreduced rational form: if `1 ≤ v` and
`|ξ - u / v| < 1 / v²`, then `u / v` equals a regular continued-fraction convergent
`ξ.convergent j`, the `0`-th intermediate sum `(⌊ξ⌋ + 1) / 1`, or an adjacent intermediate
fraction `(p_{j+1} - p_j) / (q_{j+1} - q_j)` or `(p_j + p_{j-1}) / (q_j + q_{j-1})` (`1 ≤ j`)
at some non-terminated step `j`. -/
theorem fatou_khinchin_lang_div {ξ : ℝ} {u : ℤ} {v : ℕ} (hv : 1 ≤ v)
    (herr : |ξ - (u : ℝ) / v| < 1 / (v : ℝ) ^ 2) :
    (∃ j : ℕ, (u : ℚ) / v = ξ.convergent j) ∨
    ((u : ℚ) / v = ((ξ.convergent 0).num + 1 : ℤ)) ∨
    (∃ j : ℕ, ¬ (GenContFract.of ξ).TerminatedAt j ∧
      ((u : ℚ) / v = (((ξ.convergent (j + 1)).num - (ξ.convergent j).num : ℤ) : ℚ) /
          (((ξ.convergent (j + 1)).den : ℤ) - (ξ.convergent j).den) ∨
        (1 ≤ j ∧
          (u : ℚ) / v = (((ξ.convergent j).num + (ξ.convergent (j - 1)).num : ℤ) : ℚ) /
            (((ξ.convergent j).den : ℤ) + (ξ.convergent (j - 1)).den)))) :=
  Real.exists_rat_convergent_or_intermediate_of_abs_sub_div_lt_inv_sq hv herr

/-- Counterexample showing that replacing `<` by `≤` in the Fatou–Khinchin–Lang criterion fails at
`ξ = 1 / 4`, `u = 1`, `v = 2`. -/
theorem not_lem_lang_part2_le_counterexample :
    ∃ (ξ : ℝ) (u : ℤ) (v : ℕ), 1 ≤ v ∧
      |ξ - (u : ℝ) / v| ≤ 1 / (v : ℝ) ^ 2 ∧
      (∀ j : ℕ, (u : ℚ) / v ≠ ξ.convergent j) ∧
      (u : ℚ) / v ≠ ((ξ.convergent 0).num + 1 : ℤ) ∧
      (u : ℚ) / v ≠ ((ξ.convergent 0).num - 1 : ℤ) ∧
      (∀ j : ℕ, 1 ≤ j →
        (u : ℚ) / v ≠ (((ξ.convergent j).num + (ξ.convergent (j - 1)).num : ℤ) : ℚ) /
          (((ξ.convergent j).den : ℤ) + (ξ.convergent (j - 1)).den) ∧
        (u : ℚ) / v ≠ (((ξ.convergent j).num - (ξ.convergent (j - 1)).num : ℤ) : ℚ) /
          (((ξ.convergent j).den : ℤ) - (ξ.convergent (j - 1)).den)) :=
  ⟨1 / 4, 1, 2, by decide, Real.not_fatou_khinchin_lang_le_witness⟩

/-- Counterexample showing that omitting the `j = 0` intermediate fraction `(⌊ξ⌋ + 1) / 1` fails
at `ξ = 1 / 3`, `u = 1`, `v = 1`. -/
theorem not_lem_lang_part2_one_le_index_counterexample :
    ∃ (ξ : ℝ) (u : ℤ) (v : ℕ), 1 ≤ v ∧
      |ξ - (u : ℝ) / v| < 1 / (v : ℝ) ^ 2 ∧
      (∀ j : ℕ, (u : ℚ) / v ≠ ξ.convergent j) ∧
      (∀ j : ℕ, 1 ≤ j →
        (u : ℚ) / v ≠ (((ξ.convergent j).num + (ξ.convergent (j - 1)).num : ℤ) : ℚ) /
          (((ξ.convergent j).den : ℤ) + (ξ.convergent (j - 1)).den) ∧
        (u : ℚ) / v ≠ (((ξ.convergent j).num - (ξ.convergent (j - 1)).num : ℤ) : ℚ) /
          (((ξ.convergent j).den : ℤ) - (ξ.convergent (j - 1)).den)) :=
  ⟨1 / 3, 1, 1, le_rfl, Real.not_fatou_khinchin_lang_one_le_index_witness⟩

/-! ### 2. Shortest vector from an s-state -/

private def convVec (a m j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  intVec2 (qinConvDen a m j : ℤ)
    ((m : ℤ) * qinConvNum a m j - (a : ℤ) * qinConvDen a m j)

private theorem sStateVec_eq_convVec {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    (Odd k → sStateVec1 a m k = convVec a m (k - 1) ∧ sStateVec2 a m k = convVec a m k) ∧
    (Even k → sStateVec1 a m k = convVec a m k ∧ sStateVec2 a m k = convVec a m (k - 1)) := by
  obtain ⟨ho, he⟩ := qinState_row_eq_conv ha hm hcop hk1 hkN
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · obtain ⟨h00, h01, h10, h11⟩ := ho hodd
    constructor
    · rw [sStateVec1_def, convVec, h00, h01]
    · rw [sStateVec2_def, convVec, h10, h11]
  · obtain ⟨h00, h01, h10, h11⟩ := he heven
    constructor
    · rw [sStateVec1_def, convVec, h00, h01]
    · rw [sStateVec2_def, convVec, h10, h11]

private theorem euclidSteps_le_qinSteps {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) :
    euclidSteps a m ha hcop ≤ qinSteps a m ha hm hcop := by
  obtain ⟨_, he, ho⟩ := qinQuot_eq_euclidQuot ha hm hcop
  rcases Nat.even_or_odd (euclidSteps a m ha hcop) with h | h
  · rw [(he h).1]
  · rw [(ho h).1]; omega

private theorem realConvergent_eq_final_of_ge {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {j : ℕ} (hj : euclidSteps a m ha hcop + 1 ≤ j) :
    Real.convergent ((a : ℝ) / m) j = (a : ℚ) / m := by
  obtain ⟨hterm, _, hconv, _, _⟩ := realConvergent_terminatedAt_euclidSteps_succ ha hm hcop
  have hstab : Real.convergent ((a : ℝ) / m) j =
      Real.convergent ((a : ℝ) / m) (euclidSteps a m ha hcop + 1) := by
    apply Rat.cast_injective (α := ℝ)
    rw [← Real.convs_eq_convergent, ← Real.convs_eq_convergent]
    exact GenContFract.convs_stable_of_terminated hj hterm
  exact hstab.trans hconv

private theorem not_terminatedAt_le_euclidSteps {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {j : ℕ}
    (ht : ¬ (GenContFract.of ((a : ℝ) / m)).TerminatedAt j) :
    j ≤ euclidSteps a m ha hcop := by
  by_contra hgt
  have hge : euclidSteps a m ha hcop + 1 ≤ j := by omega
  have hterm := (realConvergent_terminatedAt_euclidSteps_succ ha hm hcop).1
  exact ht (GenContFract.terminated_stable hge hterm)

private theorem qinConv_prev_row_bound {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    ∃ r : ℕ,
      (∃ w ∈ qinLattice a m, w ≠ 0 ∧
        ‖w‖ ^ 2 = (qinConvDen a m (k - 1) : ℝ) ^ 2 + (r : ℝ) ^ 2) ∧
      qinConvDen a m k * r < m := by
  have hinv := qinInvariant ha hm hcop hkN
  have hpos := qinState_pos_entries ha hm hcop hkN
  have hrow := qinState_row_eq_conv ha hm hcop hk1 hkN
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨h00, _, h10, _⟩ := hrow.2 he
    refine ⟨qinState a m k 1 1,
      ⟨sStateVec2 a m k, sStateVec2_mem_qinLattice ha hm hcop hkN,
        sStateVec2_ne_zero ha hm hcop hkN, ?_⟩, ?_⟩
    · rw [norm_sStateVec2_sq, h10]
    · have hx21 : 1 ≤ qinState a m k 1 0 := hpos.2.2.2 hk1
      have hx12 : 1 ≤ qinState a m k 0 1 := hpos.2.1
      rw [← h00]
      nlinarith
  · obtain ⟨h00, _, h10, _⟩ := hrow.1 ho
    refine ⟨qinState a m k 0 1,
      ⟨sStateVec1 a m k, sStateVec1_mem_qinLattice ha hm hcop hkN,
        sStateVec1_ne_zero ha hm hcop hkN, ?_⟩, ?_⟩
    · rw [norm_sStateVec1_sq, h00]
    · have hx11 : 1 ≤ qinState a m k 0 0 := hpos.1
      have hx22 : 1 ≤ qinState a m k 1 1 := hpos.2.2.1
      rw [← h10]
      nlinarith

private theorem sq_norm_le_of_isShortestVector {a m : ℕ} (hm : 0 < m)
    {v w : EuclideanSpace ℝ (Fin 2)} (hv : IsShortestVector a m v)
    (hw : w ∈ qinLattice a m) (hw0 : w ≠ 0) :
    ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have hle := ((isShortestVector_iff_forall_le hm).mp hv).2.2 w hw hw0
  nlinarith [norm_nonneg v, norm_nonneg w]

private theorem coprime_of_shortestVector_abs_sub_lt {a m : ℕ} (hm0 : 0 < m)
    {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hv₀ : IsShortestVector a m (intVec2 (q : ℤ) ((m : ℤ) * p - (a : ℤ) * q)))
    (herr : |(a : ℝ) / m - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2) :
    Nat.Coprime p.natAbs q := by
  by_contra hncop
  set d := Nat.gcd p.natAbs q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right p.natAbs hq
  have hd_ge2 : 2 ≤ d := by
    have hd_ne1 : d ≠ 1 := fun h1 ↦ hncop (Nat.coprime_iff_gcd_eq_one.mpr h1)
    omega
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right p.natAbs q
  have hd_dvd_p : (d : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left p.natAbs q)
  set q' := q / d
  set p' : ℤ := p / (d : ℤ)
  have hq_mul : d * q' = q := Nat.mul_div_cancel' hd_dvd_q
  have hp_mul : (d : ℤ) * p' = p := Int.mul_ediv_cancel' hd_dvd_p
  have hq'_pos : 1 ≤ q' := by nlinarith
  have hcop' : Nat.Coprime p'.natAbs q' := by
    have hnat : p'.natAbs = p.natAbs / d := by
      have h2 : d * p'.natAbs = p.natAbs := by
        simpa [Int.natAbs_mul] using congrArg Int.natAbs hp_mul
      exact Nat.eq_div_of_mul_eq_right hd_pos.ne' h2
    rw [hnat]
    exact Nat.coprime_div_gcd_div_gcd hd_pos
  have hq'R_pos : (0 : ℝ) < q' := by exact_mod_cast hq'_pos
  have hdR_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
  have hfrac_eq : (p : ℝ) / q = (p' : ℝ) / q' := by
    have hpR : (p : ℝ) = (d : ℝ) * p' := by exact_mod_cast hp_mul.symm
    have hqR : (q : ℝ) = (d : ℝ) * q' := by exact_mod_cast hq_mul.symm
    rw [hpR, hqR]
    field_simp
  have herr_half : |(a : ℝ) / m - (p' : ℝ) / q'| < 1 / (2 * (q' : ℝ) ^ 2) := by
    rw [← hfrac_eq]
    refine herr.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    have hqR : (q : ℝ) = (d : ℝ) * q' := by exact_mod_cast hq_mul.symm
    rw [hqR, mul_pow]
    have hd_sq : (2 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hd_sq (sq_nonneg _)
  obtain ⟨j, hj_conv⟩ := legendre_div_eq_convergent hq'_pos herr_half
  set r := ((a : ℝ) / m).convergent j
  have hq'Z : (0 : ℤ) < q' := by exact_mod_cast hq'_pos
  have hp'_eq : p' = r.num := by
    have hnum : ((p' : ℚ) / q').num = p' := by
      simpa using Rat.num_div_eq_of_coprime hq'Z hcop'
    rw [← hnum, hj_conv]
  have hq'_eq : q' = r.den := by
    have hden : ((p' : ℚ) / q').den = q' := by
      simpa using Rat.den_div_eq_of_coprime hq'Z hcop'
    rw [← hden, hj_conv]
  set y' : ℤ := (m : ℤ) * r.num - (a : ℤ) * r.den
  have hw'_mem : intVec2 (r.den : ℤ) y' ∈ qinLattice a m := by
    rw [intVec2_mem_qinLattice_iff]
    exact ⟨r.num, by simp only [y']; ring⟩
  have hw'_ne : intVec2 (r.den : ℤ) y' ≠ 0 :=
    intVec2_ne_zero_iff.mpr (Or.inl (by exact_mod_cast r.pos.ne'))
  have hsq_red := sq_norm_le_of_isShortestVector hm0 hv₀ hw'_mem hw'_ne
  rw [norm_intVec2_sq, norm_intVec2_sq] at hsq_red
  have hx_factor : (q : ℝ) = (d : ℝ) * r.den := by
    rw [← hq'_eq]; exact_mod_cast hq_mul.symm
  have hy_factor : ((m : ℤ) * p - (a : ℤ) * q : ℝ) = (d : ℝ) * y' := by
    have hyZ : (m : ℤ) * p - (a : ℤ) * q = (d : ℤ) * y' := by
      rw [← hp_mul, ← hq_mul, hp'_eq, hq'_eq]
      push_cast
      simp only [y']
      ring
    exact_mod_cast hyZ
  have hnorm_pos : (0 : ℝ) < (r.den : ℝ) ^ 2 + (y' : ℝ) ^ 2 := by
    have hr_pos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    positivity
  have hd_sq_gt1 : (1 : ℝ) < (d : ℝ) ^ 2 := by nlinarith
  have hscale : (q : ℝ) ^ 2 + ((m : ℤ) * p - (a : ℤ) * q : ℝ) ^ 2 =
      (d : ℝ) ^ 2 * ((r.den : ℝ) ^ 2 + (y' : ℝ) ^ 2) := by
    rw [hy_factor, hx_factor]; ring
  have hgt : (r.den : ℝ) ^ 2 + (y' : ℝ) ^ 2 <
      (q : ℝ) ^ 2 + ((m : ℤ) * p - (a : ℤ) * q : ℝ) ^ 2 := by
    rw [hscale]
    nlinarith
  push_cast at hsq_red hgt
  linarith

private theorem shortestVector_eq_sStateVec1_final_of_ge {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {q : ℕ} {y₀ : ℤ}
    (hv₀ : IsShortestVector a m (intVec2 (q : ℤ) y₀))
    (hq_ge : qinConvDen a m (qinSteps a m ha hm hcop) ≤ q) :
    intVec2 (q : ℤ) y₀ = sStateVec1 a m (qinSteps a m ha hm hcop) := by
  set N := qinSteps a m ha hm hcop
  have hm0 : 0 < m := by omega
  have hβN_eq : qinConvDen a m N = qinInverse a m ha hm hcop :=
    qinConvDen_final_eq_qinInverse ha hm hcop
  have hβN_pos : 1 ≤ qinConvDen a m N := hβN_eq ▸ qinInverse_pos ha hm hcop
  have hβN_lt_m : qinConvDen a m N < m := hβN_eq ▸ qinInverse_lt ha hm hcop
  have hfin_eq : sStateVec1 a m N = intVec2 (qinConvDen a m N : ℤ) (-1) := by
    rw [sStateVec1_final ha hm hcop, ← hβN_eq]
  have hdvd : (m : ℤ) ∣ (a : ℤ) * (q : ℤ) + y₀ :=
    intVec2_mem_qinLattice_iff.mp ((isShortestVector_iff_forall_le hm0).mp hv₀).1
  have hsq_le : ‖intVec2 (q : ℤ) y₀‖ ^ 2 ≤ ‖sStateVec1 a m N‖ ^ 2 :=
    sq_norm_le_of_isShortestVector hm0 hv₀
      (sStateVec1_mem_qinLattice ha hm hcop le_rfl) (sStateVec1_ne_zero ha hm hcop le_rfl)
  rw [hfin_eq, norm_intVec2_sq, norm_intVec2_sq] at hsq_le
  have hsqZ : (q : ℤ) ^ 2 + y₀ ^ 2 ≤ (qinConvDen a m N : ℤ) ^ 2 + 1 := by
    have hreal : ((q : ℤ) ^ 2 + y₀ ^ 2 : ℝ) ≤ ((qinConvDen a m N : ℤ) ^ 2 + 1 : ℝ) := by
      push_cast at hsq_le ⊢
      linarith
    exact_mod_cast hreal
  have hq_eq : q = qinConvDen a m N := by
    by_contra hne
    have hq_gtZ : (qinConvDen a m N : ℤ) + 1 ≤ (q : ℤ) := by exact_mod_cast (by omega : _ ≤ q)
    have hβN_posZ : (1 : ℤ) ≤ (qinConvDen a m N : ℤ) := by exact_mod_cast hβN_pos
    nlinarith [sq_nonneg y₀]
  have hy_sq_le : y₀ ^ 2 ≤ 1 := by
    rw [hq_eq] at hsqZ
    linarith
  have hy_ne0 : y₀ ≠ 0 := by
    intro hy0
    have h1 : (m : ℤ) ∣ (a : ℤ) * (qinConvDen a m N : ℤ) := by
      simpa [hq_eq, hy0] using hdvd
    have hdvd_nat : m ∣ a * qinConvDen a m N :=
      Int.ofNat_dvd.mp (by simpa [Nat.cast_mul] using h1)
    have hm_dvd_βN : m ∣ qinConvDen a m N := hcop.symm.dvd_of_dvd_mul_left hdvd_nat
    have := Nat.le_of_dvd hβN_pos hm_dvd_βN
    omega
  have hy_ne1 : y₀ ≠ 1 := by
    intro hy1
    have hdvd_plus : (m : ℤ) ∣ (a : ℤ) * qinConvDen a m N + 1 := by
      simpa [hq_eq, hy1] using hdvd
    have hdvd_minus : (m : ℤ) ∣ (a : ℤ) * qinConvDen a m N - 1 := by
      have hmem := sStateVec1_mem_qinLattice ha hm hcop (k := N) le_rfl
      rw [hfin_eq, intVec2_mem_qinLattice_iff] at hmem
      simpa [sub_eq_add_neg] using hmem
    have hdvd2 : (m : ℤ) ∣ 2 := by
      have hdiff : ((a : ℤ) * qinConvDen a m N + 1) - ((a : ℤ) * qinConvDen a m N - 1) = 2 := by
        ring
      rw [← hdiff]
      exact dvd_sub hdvd_plus hdvd_minus
    have : m ∣ 2 := Int.ofNat_dvd.mp hdvd2
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  have hy_neg1 : y₀ = -1 := by
    have hle1 : y₀ ≤ 1 := by nlinarith
    have hge1 : -1 ≤ y₀ := by nlinarith
    omega
  rw [hfin_eq, hq_eq, hy_neg1]

private theorem exists_sState_shortestVector_of_pos {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {x₀ y₀ : ℤ} (hx₀ : 0 < x₀)
    (hv₀ : IsShortestVector a m (intVec2 x₀ y₀)) :
    ∃ k ≤ qinSteps a m ha hm hcop,
      ∃ v ∈ ({sStateVec1 a m k, sStateVec2 a m k,
        sStateVec1 a m k + sStateVec2 a m k,
        sStateVec1 a m k - sStateVec2 a m k} : Set (EuclideanSpace ℝ (Fin 2))),
        IsShortestVector a m v := by
  classical
  set N := qinSteps a m ha hm hcop
  set n := euclidSteps a m ha hcop
  have hm0 : 0 < m := by omega
  have hn_le_N : n ≤ N := euclidSteps_le_qinSteps ha hm hcop
  have hβN_lt_m : qinConvDen a m N < m :=
    (qinConvDen_final_eq_qinInverse ha hm hcop) ▸ qinInverse_lt ha hm hcop
  set q : ℕ := x₀.toNat
  have hq_cast : (q : ℤ) = x₀ := Int.toNat_of_nonneg hx₀.le
  have hq_pos : 1 ≤ q := by omega
  have hv₀' : IsShortestVector a m (intVec2 (q : ℤ) y₀) := hq_cast.symm ▸ hv₀
  -- Case 1: `β_N ≤ q`, handled directly against the final s-state vector `(β_N, -1)`.
  by_cases hq_ge : qinConvDen a m N ≤ q
  · refine ⟨N, le_rfl, sStateVec1 a m N, by simp, ?_⟩
    rw [← shortestVector_eq_sStateVec1_final_of_ge ha hm hcop hv₀' hq_ge]
    exact hv₀'
  -- Case 2: `1 ≤ q < β_N`. Choose the minimal `k` with `β_{k-1} ≤ q < β_k`.
  have hdvd : (m : ℤ) ∣ (a : ℤ) * (q : ℤ) + y₀ :=
    intVec2_mem_qinLattice_iff.mp ((isShortestVector_iff_forall_le hm0).mp hv₀').1
  obtain ⟨p, hp_eq⟩ := hdvd
  have hy₀_eq : y₀ = (m : ℤ) * p - (a : ℤ) * q := by linarith
  have hq_lt_N : q < qinConvDen a m N := Nat.lt_of_not_ge hq_ge
  have hex : ∃ k : ℕ, q < qinConvDen a m k := ⟨N, hq_lt_N⟩
  let k := Nat.find hex
  have hq_lt_k : q < qinConvDen a m k := Nat.find_spec hex
  have hk_le_N : k ≤ N := Nat.find_min' hex hq_lt_N
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, qinConvDen_zero] at hq_lt_k
    omega
  have hk_prev_le : qinConvDen a m (k - 1) ≤ q :=
    Nat.le_of_not_lt (Nat.find_min hex (by omega : k - 1 < k))
  -- Bound `q * |y₀| < m` via Qin's invariant at step `k`.
  obtain ⟨r, ⟨w, hw_mem, hw_ne, hw_norm⟩, hinv_lt⟩ :=
    qinConv_prev_row_bound ha hm hcop hk_pos hk_le_N
  have hsq_prev := sq_norm_le_of_isShortestVector hm0 hv₀' hw_mem hw_ne
  rw [norm_intVec2_sq, hw_norm] at hsq_prev
  have hsq_prevZ : (q : ℤ) ^ 2 + y₀ ^ 2 ≤ (qinConvDen a m (k - 1) : ℤ) ^ 2 + (r : ℤ) ^ 2 := by
    have hreal : ((q : ℤ) ^ 2 + y₀ ^ 2 : ℝ) ≤
        ((qinConvDen a m (k - 1) : ℤ) ^ 2 + (r : ℤ) ^ 2 : ℝ) := by
      push_cast at hsq_prev ⊢
      linarith
    exact_mod_cast hreal
  have hy_abs_le : |y₀| ≤ (r : ℤ) := by
    have hβ_leZ : (qinConvDen a m (k - 1) : ℤ) ≤ (q : ℤ) := by exact_mod_cast hk_prev_le
    have hy_sq : |y₀| ^ 2 ≤ (r : ℤ) ^ 2 := by
      rw [sq_abs]
      nlinarith
    have hr_nonneg : (0 : ℤ) ≤ r := Nat.cast_nonneg r
    nlinarith [abs_nonneg y₀]
  have hxy_lt_m : (q : ℤ) * |y₀| < (m : ℤ) := by
    have hq_le_kZ : (q : ℤ) ≤ (qinConvDen a m k : ℤ) := by exact_mod_cast hq_lt_k.le
    have hinv_ltZ : (qinConvDen a m k : ℤ) * (r : ℤ) < (m : ℤ) := by exact_mod_cast hinv_lt
    nlinarith [abs_nonneg y₀]
  -- Derive `|a / m - p / q| < 1 / q²`.
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  have herr : |(a : ℝ) / m - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2 := by
    have hsub : (a : ℝ) / m - (p : ℝ) / q = -(y₀ : ℝ) / ((m : ℝ) * q) := by
      have hyR : (y₀ : ℝ) = (m : ℝ) * p - (a : ℝ) * q := by exact_mod_cast hy₀_eq
      rw [hyR]
      field_simp
      ring
    rw [hsub, abs_div, abs_neg, abs_of_pos (mul_pos hmR_pos hqR_pos),
      div_lt_div_iff₀ (mul_pos hmR_pos hqR_pos) (by positivity)]
    have hxyR : (q : ℝ) * |(y₀ : ℝ)| < (m : ℝ) := by exact_mod_cast hxy_lt_m
    nlinarith
  -- Rule out `d = gcd(|p|, q) > 1` using Legendre's criterion.
  have hcop_pq : Nat.Coprime p.natAbs q :=
    coprime_of_shortestVector_abs_sub_lt hm0 hq_pos (hy₀_eq ▸ hv₀') herr
  -- Apply Fatou–Khinchin–Lang to the reduced fraction `p / q`.
  rcases Real.exists_convergent_or_intermediate_of_abs_sub_lt_inv_sq hq_pos hcop_pq herr with
    ⟨j, hpj, hqj⟩ | ⟨hp0, hq1⟩ | ⟨j, htj, ⟨hpj, hqj⟩ | ⟨hj1, hpj, hqj⟩⟩
  · -- Case A: `(p, q)` is a convergent `(α_j, β_j)`.
    have hjn : j ≤ n := by
      by_contra hgt
      have hconv_j := realConvergent_eq_final_of_ge ha hm hcop (by omega : n + 1 ≤ j)
      have hden_m : (((a : ℝ) / m).convergent j).den = m := by
        rw [hconv_j]
        have h := (realConvergent_terminatedAt_euclidSteps_succ ha hm hcop).2.2.2.2
        rwa [(realConvergent_terminatedAt_euclidSteps_succ ha hm hcop).2.2.1] at h
      omega
    obtain ⟨hnum_j, hden_j⟩ := realConvergent_eq_qinConv_of_le ha hm hcop hjn
    have hv_eq : intVec2 (q : ℤ) y₀ = convVec a m j := by
      rw [convVec, hy₀_eq, hpj, hqj, hnum_j, hden_j]
    rcases eq_or_ne j 0 with rfl | hj0
    · refine ⟨0, Nat.zero_le N, sStateVec1 a m 0, by simp, ?_⟩
      rw [sStateVec1_init]
      have h0 : convVec a m 0 = intVec2 1 (-(a : ℤ)) := by simp [convVec]
      rwa [← h0, ← hv_eq]
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hjN : j ≤ N := hjn.trans hn_le_N
      obtain ⟨ho, he⟩ := sStateVec_eq_convVec ha hm hcop hj1 hjN
      rcases Nat.even_or_odd j with hj_e | hj_o
      · refine ⟨j, hjN, sStateVec1 a m j, by simp, ?_⟩
        rw [(he hj_e).1, ← hv_eq]
        exact hv₀'
      · refine ⟨j, hjN, sStateVec2 a m j, by simp, ?_⟩
        rw [(ho hj_o).2, ← hv_eq]
        exact hv₀'
  · -- Case B: `(p, q) = (⌊a / m⌋ + 1, 1) = (1, 1)`, matching `v₁^(0) + v₂^(0)`.
    have hnum0 : (((a : ℝ) / m).convergent 0).num = 0 := by
      have h := (realConvergent_eq_qinConv_of_le ha hm hcop (Nat.zero_le n)).1
      simpa using h
    refine ⟨0, Nat.zero_le N, sStateVec1 a m 0 + sStateVec2 a m 0, by simp, ?_⟩
    have hsum0 : sStateVec1 a m 0 + sStateVec2 a m 0 = intVec2 (q : ℤ) y₀ := by
      rw [sStateVec1_init, sStateVec2_init, intVec2_add, hy₀_eq, hp0, hnum0, hq1]
      simp [sub_eq_add_neg, add_comm]
    rwa [hsum0]
  · -- Case C: `(p, q) = (num_{j+1} - num_j, den_{j+1} - den_j)` with `¬ TerminatedAt j`.
    have hjn : j ≤ n := not_terminatedAt_le_euclidSteps ha hm hcop htj
    rcases eq_or_lt_of_le hjn with rfl | hj_lt
    · -- Subcase `j = n`: impossible since `q < β_N`.
      have hden_n := (realConvergent_eq_qinConv_of_le ha hm hcop le_rfl).2
      have hden_n1 := (realConvergent_terminatedAt_euclidSteps_succ ha hm hcop).2.2.2.2
      rw [hden_n, hden_n1] at hqj
      rcases Nat.even_or_odd n with hn_e | hn_o
      · obtain ⟨hN_eq, _, _, hx22_ge2⟩ := (qinQuot_eq_euclidQuot ha hm hcop).2.1 hn_e
        have hN_eq' : N = n := hN_eq
        have hfinal : qinState a m N 1 1 * qinConvDen a m N + qinConvDen a m (N - 1) = m :=
          (qinConv_final ha hm hcop).2
        have hprev_pos : 1 ≤ qinConvDen a m (N - 1) :=
          one_le_qinConvDen ha hm hcop (by omega)
        have hx22_N : 2 ≤ qinState a m N 1 1 := hN_eq'.symm ▸ hx22_ge2
        have hmul : 2 * qinConvDen a m N ≤ qinState a m N 1 1 * qinConvDen a m N :=
          Nat.mul_le_mul_right _ hx22_N
        have hq_eq : q = m - qinConvDen a m N := by
          simpa [N, n, hN_eq'] using hqj
        omega
      · obtain ⟨hN_eq, _, _, _, _⟩ := (qinQuot_eq_euclidQuot ha hm hcop).2.2 hn_o
        have hN_eq' : N = n + 1 := hN_eq
        have hodd_sub : qinConvDen a m N = m - qinConvDen a m (N - 1) :=
          (qinConv_odd_final_eq_sub ha hm hcop hn_o).2
        have hN_sub : N - 1 = n := by omega
        rw [hN_sub] at hodd_sub
        have hq_eq : q = m - qinConvDen a m n := by simpa [n] using hqj
        omega
    · -- Subcase `j < n`: realized by `±(v₁^(j+1) - v₂^(j+1))` at step `j + 1 ≤ N`.
      have hj1_le_n : j + 1 ≤ n := hj_lt
      have hj1_le_N : j + 1 ≤ N := hj1_le_n.trans hn_le_N
      obtain ⟨hnum_j, hden_j⟩ := realConvergent_eq_qinConv_of_le ha hm hcop hjn
      obtain ⟨hnum_j1, hden_j1⟩ := realConvergent_eq_qinConv_of_le ha hm hcop hj1_le_n
      have hden_le : qinConvDen a m j ≤ qinConvDen a m (j + 1) :=
        qinConvDen_le_succ ha hm hcop (by omega)
      have hv_eq : intVec2 (q : ℤ) y₀ = convVec a m (j + 1) - convVec a m j := by
        rw [convVec, convVec, intVec2_sub, hy₀_eq, hpj, hqj,
          hnum_j, hden_j, hnum_j1, hden_j1]
        congr 1
        · omega
        · push_cast [hden_le]; ring
      obtain ⟨ho, he⟩ := sStateVec_eq_convVec ha hm hcop (by omega : 1 ≤ j + 1) hj1_le_N
      refine ⟨j + 1, hj1_le_N, sStateVec1 a m (j + 1) - sStateVec2 a m (j + 1), by simp, ?_⟩
      rcases Nat.even_or_odd (j + 1) with he1 | ho1
      · obtain ⟨hs1, hs2⟩ := he he1
        rw [hs1, hs2, Nat.add_sub_cancel, ← hv_eq]
        exact hv₀'
      · obtain ⟨hs1, hs2⟩ := ho ho1
        rw [hs1, hs2, Nat.add_sub_cancel, ← neg_sub, ← hv_eq]
        exact isShortestVector_neg_iff.mpr hv₀'
  · -- Case D: `(p, q) = (num_j + num_{j-1}, den_j + den_{j-1})` with `1 ≤ j ≤ n`.
    have hjn : j ≤ n := not_terminatedAt_le_euclidSteps ha hm hcop htj
    have hjN : j ≤ N := hjn.trans hn_le_N
    obtain ⟨hnum_j, hden_j⟩ := realConvergent_eq_qinConv_of_le ha hm hcop hjn
    obtain ⟨hnum_jm, hden_jm⟩ := realConvergent_eq_qinConv_of_le ha hm hcop (by omega : j - 1 ≤ n)
    have hv_eq : intVec2 (q : ℤ) y₀ = convVec a m j + convVec a m (j - 1) := by
      rw [convVec, convVec, intVec2_add, hy₀_eq, hpj, hqj,
        hnum_j, hden_j, hnum_jm, hden_jm]
      congr 1
      push_cast
      ring
    obtain ⟨ho, he⟩ := sStateVec_eq_convVec ha hm hcop hj1 hjN
    refine ⟨j, hjN, sStateVec1 a m j + sStateVec2 a m j, by simp, ?_⟩
    rcases Nat.even_or_odd j with hj_e | hj_o
    · obtain ⟨hs1, hs2⟩ := he hj_e
      rw [hs1, hs2, ← hv_eq]
      exact hv₀'
    · obtain ⟨hs1, hs2⟩ := ho hj_o
      rw [hs1, hs2, add_comm, ← hv_eq]
      exact hv₀'

/-- Existence of a shortest vector of $\Lambda(a, m)$ among the four vectors
$\{\widehat{v_1}^{(k)}, \widehat{v_2}^{(k)}, \widehat{v_1}^{(k)} + \widehat{v_2}^{(k)},
\widehat{v_1}^{(k)} - \widehat{v_2}^{(k)}\}$ for some s-state $k \le N$. -/
theorem exists_sState_shortestVector {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) :
    ∃ k ≤ qinSteps a m ha hm hcop,
      ∃ v ∈ ({sStateVec1 a m k, sStateVec2 a m k,
        sStateVec1 a m k + sStateVec2 a m k,
        sStateVec1 a m k - sStateVec2 a m k} : Set (EuclideanSpace ℝ (Fin 2))),
        IsShortestVector a m v := by
  have hm0 : 0 < m := by omega
  obtain ⟨v₀, hv₀⟩ := exists_isShortestVector (a := a) hm0
  obtain ⟨hv₀_mem, hv₀_ne, _⟩ := (isShortestVector_iff_forall_le hm0).mp hv₀
  obtain ⟨x₀, y₀, rfl, hdvd⟩ := mem_qinLattice_iff.mp hv₀_mem
  have hx₀_ne : x₀ ≠ 0 := by
    intro hx0
    subst hx0
    have hy₀_ne : y₀ ≠ 0 := (intVec2_ne_zero_iff.mp hv₀_ne).resolve_left (not_not.mpr rfl)
    have hm_dvd_y : (m : ℤ) ∣ y₀ := by simpa using hdvd
    have hm_le_nat : m ≤ y₀.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hy₀_ne) (Int.natCast_dvd.mp hm_dvd_y)
    have hsq_le := sq_norm_le_of_isShortestVector hm0 hv₀
      (sStateVec1_mem_qinLattice ha hm hcop (Nat.zero_le _))
      (sStateVec1_ne_zero ha hm hcop (Nat.zero_le _))
    rw [sStateVec1_init, norm_intVec2_sq, norm_intVec2_sq] at hsq_le
    have hsqZ : y₀ ^ 2 ≤ 1 + (a : ℤ) ^ 2 := by
      have hreal : (y₀ ^ 2 : ℝ) ≤ (1 + (a : ℤ) ^ 2 : ℝ) := by
        push_cast at hsq_le ⊢
        linarith
      exact_mod_cast hreal
    have hmsq_le_ysq : (m : ℤ) ^ 2 ≤ y₀ ^ 2 := by
      have hnat : m ^ 2 ≤ y₀.natAbs ^ 2 := Nat.pow_le_pow_left hm_le_nat 2
      rw [← Int.natAbs_sq y₀]
      exact_mod_cast hnat
    have ha_le : (a : ℤ) ≤ (m : ℤ) - 1 := by omega
    have hm_ge3 : (3 : ℤ) ≤ m := by omega
    have ha_nonneg : (0 : ℤ) ≤ a := Nat.cast_nonneg a
    nlinarith
  rcases lt_or_gt_of_ne hx₀_ne with hx_neg | hx_pos
  · have hv₀_neg : IsShortestVector a m (intVec2 (-x₀) (-y₀)) := by
      rw [← intVec2_neg]
      exact isShortestVector_neg_iff.mpr hv₀
    exact exists_sState_shortestVector_of_pos ha hm hcop (by omega) hv₀_neg
  · exact exists_sState_shortestVector_of_pos ha hm hcop hx_pos hv₀

end Papers.arxiv_2310_09103
