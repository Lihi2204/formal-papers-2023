module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. T. Aliev, U. A. Rozikov, "Dynamical systems of Möbius transformation: real, p-adic and
complex variables", arXiv:2304.04001, https://arxiv.org/abs/2304.04001. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_04001.PadicDynamics
public import Papers.arxiv_2304_04001.RealDynamics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Counterexamples and Refutations for Statement Discrepancies in arXiv:2304.04001

Compiling Lean 4 counterexamples, formal universal refutations, and standing-hypothesis
non-vacuity witnesses on the genuine real carrier `ℝ` and complex `p`-adic carrier `ℂ_[p]`,
satisfying all standing assumptions of `AR-p-adic_2.tex`, for the
statement discrepancies documented in `Papers/arxiv_2304_04001/README.md`
(`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_2304_04001.erratum_lemma2_part1_counterexample`,
  `Papers.arxiv_2304_04001.erratum_lemma2_part1_not_periodic`,
  `Papers.arxiv_2304_04001.erratum_lemma2_part2_counterexample`,
  `Papers.arxiv_2304_04001.refuted_lemma2_part1`,
  `Papers.arxiv_2304_04001.refuted_lemma2_part2`: counterexamples and formal universal
  refutations for Lemma 2 (`\label{bt}`, parts 1 and 2).
* `Papers.arxiv_2304_04001.erratum_theorem6_counterexample`,
  `Papers.arxiv_2304_04001.refuted_theorem6`: counterexample and formal universal refutation
  for Theorem 6.
* `Papers.arxiv_2304_04001.erratum_lemma3_at_alpha_counterexample`,
  `Papers.arxiv_2304_04001.erratum_lemma3_above_alpha_counterexample`,
  `Papers.arxiv_2304_04001.refuted_lemma3`: counterexamples and formal universal refutation for
  Lemma 3.
* `Papers.arxiv_2304_04001.erratum_lemma5_critical_sphere_counterexample`,
  `Papers.arxiv_2304_04001.erratum_lemma5_repelling_pole_counterexample`,
  `Papers.arxiv_2304_04001.refuted_lemma5`: counterexamples and formal universal refutation for
  Lemma 5.
* `Papers.arxiv_2304_04001.erratum_lemma6_zero_counterexample`,
  `Papers.arxiv_2304_04001.erratum_lemma6_boundary_counterexample`,
  `Papers.arxiv_2304_04001.refuted_lemma6_part2`: counterexamples and formal universal refutation
  for Lemma 6 (`\label{sistemalemma}`, part 2).
* `Papers.arxiv_2304_04001.erratum_theorem8_part2_counterexample`,
  `Papers.arxiv_2304_04001.refuted_theorem8_part2`: counterexample and formal universal
  refutation for Theorem 8 (`\label{thm2}`, part 2).
* `Papers.arxiv_2304_04001.erratum_theorem10a_indifferent_counterexample`,
  `Papers.arxiv_2304_04001.refuted_theorem10a`,
  `Papers.arxiv_2304_04001.erratum_theorem10b_counterexample`,
  `Papers.arxiv_2304_04001.theorem10b_hypotheses_nonvacuous`,
  `Papers.arxiv_2304_04001.refuted_theorem10b`: counterexamples, standing-hypothesis non-vacuity
  witness, and formal universal refutations for Theorem 10(a) and Theorem 10(b).

## Source correspondence

* `Papers/arxiv_2304_04001/README.md` (`## Formalization Notes`) and
  `AR-p-adic_2.tex`.
-/

public section

namespace Papers.arxiv_2304_04001

open Filter Metric
open scoped Topology

section Helpers

private lemma norm_intCast_padicComplex {p : ℕ} [Fact p.Prime] (k : ℤ) :
    ‖(k : ℂ_[p])‖ = ‖(k : ℚ_[p])‖ := by
  have h1 : (k : ℂ_[p]) =
      ((algebraMap ℚ_[p] (PadicAlgCl p) (k : ℚ_[p]) : PadicAlgCl p) : ℂ_[p]) := by
    rw [map_intCast]
    exact (map_intCast (algebraMap (PadicAlgCl p) ℂ_[p]) k).symm
  rw [h1, PadicComplex.norm_extends, PadicAlgCl.norm_extends]

private lemma norm_three_eq : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
  have h : (3 : ℂ_[3]) = ((3 : ℤ) : ℂ_[3]) := by norm_num
  rw [h, norm_intCast_padicComplex]
  simpa using (Padic.norm_p (p := 3))

private lemma norm_int_coprime_three {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) :
    ‖(k : ℂ_[3])‖ = 1 := by
  rw [norm_intCast_padicComplex]
  have hle : ‖(k : ℚ_[3])‖ ≤ 1 := Padic.norm_int_le_one k
  have hlt : ¬ ‖(k : ℚ_[3])‖ < 1 := by rwa [Padic.norm_intCast_lt_one_iff]
  linarith

private lemma norm_two_eq : ‖(2 : ℂ_[3])‖ = 1 := by
  have h : (2 : ℂ_[3]) = ((2 : ℤ) : ℂ_[3]) := by norm_num
  rw [h]
  exact norm_int_coprime_three (k := 2) (by decide)

private lemma norm_of_three_div_den (a b : ℤ) (ha : ¬ (3 : ℤ) ∣ a) (hb : ¬ (3 : ℤ) ∣ b) :
    ‖((a : ℂ_[3]) / (3 * (b : ℂ_[3])))‖ = 3 := by
  rw [norm_div, norm_mul, norm_int_coprime_three ha, norm_three_eq,
    norm_int_coprime_three hb, mul_one, div_inv_eq_mul, one_mul]

private lemma norm_of_twentyseven_div_den (a b : ℤ) (ha : ¬ (3 : ℤ) ∣ a)
    (hb : ¬ (3 : ℤ) ∣ b) :
    ‖((a : ℂ_[3]) / ((3 : ℂ_[3]) ^ 3 * (b : ℂ_[3])))‖ = 27 := by
  rw [norm_div, norm_mul, norm_pow, norm_int_coprime_three ha, norm_three_eq,
    norm_int_coprime_three hb, mul_one, inv_pow, div_inv_eq_mul, one_mul]
  norm_num

private lemma padicComplex_three_prime : Fact (Nat.Prime 3) := ⟨by decide⟩

attribute [local instance] padicComplex_three_prime

private lemma norm_add_eq_left_of_lt {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]} (h : ‖y‖ < ‖x‖) :
    ‖x + y‖ = ‖x‖ := by
  have hne : dist x 0 ≠ dist 0 (-y) := by
    simpa only [dist_zero_right, dist_zero_left, norm_neg] using h.ne'
  have hmax := IsUltrametricDist.dist_eq_max_of_dist_ne_dist x 0 (-y) hne
  simp only [dist_eq_norm, sub_zero, sub_neg_eq_add, zero_add] at hmax
  rw [hmax, max_eq_left h.le]

private lemma padic_linear_natCast_ne_zero (u v : ℕ) (hu : 0 < u) (n : ℕ) :
    ((u : ℂ_[3]) + (v : ℂ_[3]) * (n : ℂ_[3])) ≠ 0 := by
  have hnat : ((u + v * n : ℕ) : ℂ_[3]) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    omega
  simpa only [Nat.cast_add, Nat.cast_mul] using hnat

private lemma sin_natCast_ne_zero {d : ℕ} (hd : 0 < d) : Real.sin (d : ℝ) ≠ 0 := by
  intro hsin
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h0'
    rw [h0', zero_mul] at hk
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    linarith
  refine irrational_pi ⟨(d : ℤ) / k, ?_⟩
  push_cast
  rw [div_eq_iff hk0, mul_comm Real.pi]
  exact hk.symm

end Helpers

section RealErrata

/-- Counterexample to Lemma 2, part 1 at `θ = 1 = 1 / 1 ∈ ℚ`:
`tan (2 * 1) ≠ tan (1 * 1)`. -/
theorem erratum_lemma2_part1_counterexample :
    Real.tan (((1 + 1 : ℕ) : ℝ) * 1) ≠ Real.tan ((1 : ℝ) * 1) := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h1_pos : 0 < Real.tan ((1 : ℝ) * 1) := by
    rw [one_mul]
    exact Real.tan_pos_of_pos_of_lt_pi_div_two zero_lt_one (by linarith)
  have h2_neg : Real.tan (((1 + 1 : ℕ) : ℝ) * 1) < 0 := by
    norm_num
    rw [Real.tan_eq_sin_div_cos]
    refine div_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)) ?_
    rw [show (2 : ℝ) = Real.pi - (Real.pi - 2) by ring, Real.cos_pi_sub, neg_lt_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  linarith

/-- Strong form of the counterexample to Lemma 2, part 1: the sequence
`n ↦ Real.tan (n * 1)` is not periodic of any positive period `d ≥ 1`. -/
theorem erratum_lemma2_part1_not_periodic (d : ℕ) (hd : 0 < d) :
    ¬ ∀ n : ℕ, Real.tan (((n + d : ℕ) : ℝ) * 1) = Real.tan ((n : ℝ) * 1) := by
  intro hper
  have h0 : Real.tan ((d : ℝ) * 1) = 0 := by
    simpa only [Nat.zero_add, Nat.cast_zero, zero_mul, Real.tan_zero] using hper 0
  have hcos_ne : Real.cos ((d : ℝ) * 1) ≠ 0 := by
    intro hcos
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
    rw [mul_one] at hk
    have h2 : (2 : ℝ) * d = Real.pi * ((2 * k + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    refine irrational_pi ⟨(2 * d : ℤ) / (2 * k + 1 : ℤ), ?_⟩
    have h2k0 : ((2 * k + 1 : ℤ) : ℝ) ≠ 0 := by
      intro h0'
      have hZ : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h0'
      omega
    push_cast at h2k0 ⊢
    rw [div_eq_iff h2k0]
    push_cast at h2
    exact h2
  rw [Real.tan_eq_sin_div_cos] at h0
  have hsin : Real.sin (d : ℝ) = 0 := by
    simpa only [mul_one] using (div_eq_zero_iff.mp h0).resolve_right hcos_ne
  exact sin_natCast_ne_zero hd hsin

/-- Counterexample to Lemma 2, part 2 at `θ = π`: `π` is irrational yet
`n ↦ Real.tan ((n + 1) * π)` is identically zero and therefore not dense in `ℝ`. -/
theorem erratum_lemma2_part2_counterexample :
    Irrational Real.pi ∧ ¬ DenseRange (fun n : ℕ ↦ Real.tan (((n + 1 : ℕ) : ℝ) * Real.pi)) := by
  refine ⟨irrational_pi, fun hd ↦ ?_⟩
  have h0 : (fun n : ℕ ↦ Real.tan (((n + 1 : ℕ) : ℝ) * Real.pi)) = fun _ ↦ 0 := by
    ext n
    have harg : (((n + 1 : ℕ) : ℝ) * Real.pi) = (((n + 1 : ℕ) : ℤ) : ℝ) * Real.pi := by
      push_cast; rfl
    rw [harg]
    exact Real.tan_int_mul_pi ((n + 1 : ℕ) : ℤ)
  rw [h0] at hd
  obtain ⟨_, hmem⟩ := Metric.denseRange_iff.mp hd 1 1 zero_lt_one
  rw [Real.dist_eq, abs_of_pos (by norm_num)] at hmem
  linarith

/-- Formal universal refutation of un-repaired Lemma 2, part 1: rationality of
`θ` does not imply that `n ↦ Real.tan (n * θ)` (`n ≥ 1`) is periodic of any positive period. -/
theorem refuted_lemma2_part1 :
    ¬ ∀ θ : ℝ, ¬ Irrational θ →
      ∃ d : ℕ, 0 < d ∧
        ∀ n ≥ 1, Real.tan (((n + d : ℕ) : ℝ) * θ) = Real.tan ((n : ℝ) * θ) := by
  intro h
  obtain ⟨d, hd, hper⟩ := h 1 fun hirr ↦ hirr ⟨1, Rat.cast_one⟩
  have h1 := hper 1 le_rfl
  rw [mul_one, mul_one, Nat.cast_one] at h1
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have htan1_pos : 0 < Real.tan 1 :=
    Real.tan_pos_of_pos_of_lt_pi_div_two zero_lt_one (by linarith)
  have hcos1_ne : Real.cos 1 ≠ 0 := by
    intro hcos
    rw [Real.tan_eq_sin_div_cos, hcos, div_zero] at htan1_pos
    exact lt_irrefl 0 htan1_pos
  have hcosd_ne : Real.cos ((1 + d : ℕ) : ℝ) ≠ 0 := by
    intro hcos
    rw [Real.tan_eq_sin_div_cos, hcos, div_zero] at h1
    rw [← h1] at htan1_pos
    exact lt_irrefl 0 htan1_pos
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_eq_div_iff hcosd_ne hcos1_ne] at h1
  have hsin_sub : Real.sin (((1 + d : ℕ) : ℝ) - 1) = 0 := by
    rw [Real.sin_sub]
    linear_combination h1
  have harg : (((1 + d : ℕ) : ℝ) - 1) = (d : ℝ) := by
    push_cast
    ring
  rw [harg] at hsin_sub
  exact sin_natCast_ne_zero hd hsin_sub

/-- Formal universal refutation of un-repaired Lemma 2, part 2: irrationality of
`θ` does not imply that `n ↦ Real.tan ((n + 1) * θ)` has dense range in `ℝ`. -/
theorem refuted_lemma2_part2 :
    ¬ ∀ θ : ℝ, Irrational θ →
      DenseRange (fun n : ℕ ↦ Real.tan (((n + 1 : ℕ) : ℝ) * θ)) := by
  intro h
  exact erratum_lemma2_part2_counterexample.2 (h Real.pi erratum_lemma2_part2_counterexample.1)

end RealErrata

section PadicErrata

/-- Counterexample to Theorem 6: for `p = 3` and `(a, b, c) = (0, 3, 3)`,
condition `\label{c2}` holds at `x₁ = -2/3` (`x₂ = 0`, `x̂ = -1`), and `x = -3/4` avoids
`{x̂, x₂}` yet hits the pole at step 1, satisfies `f^[n](-3/4) = 0 = x₂` for `n ≥ 2` under
totalized division, lies outside `mobiusAttractorBasin 0 3 3 x₁`, and does not converge to `x₁`. -/
theorem erratum_theorem6_counterexample :
    let a : ℂ_[3] := 0
    let b : ℂ_[3] := 3
    let c : ℂ_[3] := 3
    let dDisc : ℂ_[3] := -2
    let x₁ := (1 - c + dDisc) / (2 * b)
    let x₂ := (1 - c - dDisc) / (2 * b)
    let x : ℂ_[3] := (-3 : ℂ_[3]) / 4
    b ≠ 0 ∧ c ≠ a * b ∧ dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b ∧
      ‖(c - a * b) / (b * x₁ + c) ^ 2‖ < 1 ∧ ‖b / (b * x₁ + c)‖ < 1 ∧
      x ≠ -c / b ∧ x ≠ x₂ ∧
      mobiusFun a b c x = -c / b ∧ (∀ n ≥ 2, (mobiusFun a b c)^[n] x = x₂) ∧
      x ∈ mobiusBadSet a b c ∧ x ∉ mobiusAttractorBasin a b c x₁ ∧
      x₁ ≠ x₂ ∧ ¬ Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₁) := by
  intro a b c dDisc x₁ x₂ x
  have hb : b ≠ 0 := by norm_num [b]
  have hc : c ≠ a * b := by norm_num [a, b, c]
  have hdDisc : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b := by norm_num [a, b, c, dDisc]
  have hx₁_eq : x₁ = (-2 : ℂ_[3]) / 3 := by dsimp [x₁, c, dDisc, b]; ring
  have hx₂_eq : x₂ = 0 := by dsimp [x₂, c, dDisc, b]; ring
  have hpole_eq : -c / b = (-1 : ℂ_[3]) := by dsimp [b, c]; ring
  have hden₁ : b * x₁ + c = 1 := by rw [hx₁_eq]; dsimp [b, c]; ring
  have hc2_1 : ‖(c - a * b) / (b * x₁ + c) ^ 2‖ < 1 := by
    rw [hden₁, one_pow, div_one]
    have hnum : c - a * b = 3 := by dsimp [a, b, c]; ring
    rw [hnum, norm_three_eq]
    norm_num
  have hc2_2 : ‖b / (b * x₁ + c)‖ < 1 := by
    rw [hden₁, div_one]
    dsimp [b]
    rw [norm_three_eq]
    norm_num
  have hx_ne_pole : x ≠ -c / b := by
    rw [hpole_eq]
    intro h0
    dsimp [x] at h0
    have h4 : (1 : ℂ_[3]) = 0 := by linear_combination 4 * h0
    norm_num at h4
  have hx_ne_x₂ : x ≠ x₂ := by
    rw [hx₂_eq]
    dsimp [x]
    norm_num
  have hfx_pole : mobiusFun a b c x = -c / b := by
    rw [hpole_eq]
    dsimp [a, b, c, x]
    rw [mobiusFun_apply]
    norm_num
  have hstep2 : (mobiusFun a b c)^[2] x = x₂ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hfx_pole, hpole_eq, hx₂_eq]
    dsimp [a, b, c]
    rw [mobiusFun_apply]
    norm_num
  have hiter_ge2 : ∀ n ≥ 2, (mobiusFun a b c)^[n] x = x₂ := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Function.iterate_add_apply, hstep2, hx₂_eq]
    have hfix0 : Function.IsFixedPt (mobiusFun a b c) (0 : ℂ_[3]) := by
      rw [Function.IsFixedPt, mobiusFun_apply]
      dsimp [a]
      norm_num
    exact hfix0.iterate k
  have hx_bad : x ∈ mobiusBadSet a b c :=
    mem_mobiusBadSet_iff.mpr ⟨1, by simpa only [Function.iterate_one] using hfx_pole⟩
  have hx_not_basin : x ∉ mobiusAttractorBasin a b c x₁ :=
    fun h ↦ (mem_mobiusAttractorBasin_iff.mp h).1 hx_bad
  have hx₁₂_ne : x₁ ≠ x₂ := by
    rw [hx₁_eq, hx₂_eq]
    norm_num
  have hnot_tend : ¬ Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₁) := by
    intro hlim
    have hev : Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₂) :=
      tendsto_atTop_of_eventually_const (i₀ := 2) hiter_ge2
    exact hx₁₂_ne (tendsto_nhds_unique hlim hev)
  exact ⟨hb, hc, hdDisc, hc2_1, hc2_2, hx_ne_pole, hx_ne_x₂, hfx_pole, hiter_ge2, hx_bad,
    hx_not_basin, hx₁₂_ne, hnot_tend⟩

/-- Formal universal refutation of un-repaired Theorem 6: under condition
`\label{c2}`, `mobiusAttractorBasin a b c x₁` need not equal `({-c / b, x₂} : Set ℂ_[p])ᶜ`, as
backward pole preimages in `mobiusBadSet a b c \ {-c / b}` fail to converge to `x₁`. -/
theorem refuted_theorem6 :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (a b c dDisc : ℂ_[p]),
      b ≠ 0 → c ≠ a * b → dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b → dDisc ≠ 0 →
      let x₁ := (1 - c + dDisc) / (2 * b)
      let x₂ := (1 - c - dDisc) / (2 * b)
      ‖(c - a * b) / (b * x₁ + c) ^ 2‖ < 1 → ‖b / (b * x₁ + c)‖ < 1 →
      mobiusAttractorBasin a b c x₁ = ({-c / b, x₂} : Set ℂ_[p])ᶜ := by
  intro h
  obtain ⟨hb, hc, hdDisc, hc2_1, hc2_2, hx_ne_pole, hx_ne_x₂, _, _, _, hx_not_basin, _, _⟩ :=
    erratum_theorem6_counterexample
  have heq := h 3 0 3 3 (-2) hb hc hdDisc (by norm_num) hc2_1 hc2_2
  have hx_mem :
      ((-3 : ℂ_[3]) / 4) ∈ ({-(3 : ℂ_[3]) / 3, (1 - 3 - (-2)) / (2 * 3)} : Set ℂ_[3])ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hx_ne_pole, hx_ne_x₂⟩
  rw [← heq] at hx_mem
  exact hx_not_basin hx_mem

/-- Counterexamples to Lemma 3 in the parabolic case `(a, b, c) = (0, 1, 1)` over
`ℂ_[3]` (`x₀ = 0`, `α = 1`):
1. At `r = α = 1`, taking `x = 1 ∈ S_1(0) \ 𝒫_3` forces `α* = ‖f(1)‖ = 1`, yet
   `‖f^[2] 1‖ = 3 ≠ 1 = (psiAlpha 1 αStar)^[2] 1` for every `αStar ≥ 1`.
2. Even above `α`, taking `x = 1/27 ∈ S_{27}(0) \ 𝒫_3` satisfies the formula at `n = 1, 2`
   (forcing `α* = 1`), yet fails at `n = 3` (`‖f^[3] (1/27)‖ = 3 ≠ 1`). -/
theorem erratum_lemma3_at_alpha_counterexample :
    let a : ℂ_[3] := 0
    let b : ℂ_[3] := 1
    let c : ℂ_[3] := 1
    let x₀ := (1 - c) / (2 * b)
    let α := ‖(c + 1) / (2 * b)‖
    let x : ℂ_[3] := 1
    b ≠ 0 ∧ c ≠ a * b ∧ (c - 1) ^ 2 + 4 * a * b = 0 ∧
      x ∈ sphere x₀ α ∧ x ∉ mobiusBadSet a b c ∧
      ‖mobiusFun a b c x - x₀‖ = 1 ∧ ‖(mobiusFun a b c)^[2] x - x₀‖ = 3 ∧
      ∀ αStar : ℝ, α ≤ αStar →
        ¬ (∀ n ≥ 1, ‖(mobiusFun a b c)^[n] x - x₀‖ = (psiAlpha α αStar)^[n] α) := by
  intro a b c x₀ α x
  have hb : b ≠ 0 := one_ne_zero
  have hc : c ≠ a * b := by norm_num [a, b, c]
  have hd : (c - 1) ^ 2 + 4 * a * b = 0 := by norm_num [a, b, c]
  have hx₀_eq : x₀ = 0 := by dsimp [x₀, b, c]; ring
  have hα_eq : α = 1 := by
    dsimp [α, b, c]
    norm_num
  have hx_sph : x ∈ sphere x₀ α := by
    rw [mem_sphere, dist_eq_norm, hx₀_eq, hα_eq, sub_zero]
    simp [x]
  have hnorm_pos (n : ℕ) : (1 : ℂ_[3]) + (n : ℂ_[3]) ≠ 0 := by
    simpa only [Nat.cast_one, one_mul] using padic_linear_natCast_ne_zero 1 1 one_pos n
  have hiter_eq (n : ℕ) : (mobiusFun a b c)^[n] x = 1 / (1 + (n : ℂ_[3])) := by
    induction n with
    | zero => simp [x]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, mobiusFun_apply]
      dsimp [a, b, c]
      have hden := hnorm_pos n
      push_cast
      field_simp [hden]
      ring
  have hx_bad : x ∉ mobiusBadSet a b c := by
    rw [notMem_mobiusBadSet_iff]
    intro n heq
    rw [hiter_eq n] at heq
    have hpole : -c / b = (-1 : ℂ_[3]) := by dsimp [b, c]; ring
    rw [hpole] at heq
    have hden := hnorm_pos n
    rw [div_eq_iff hden, neg_one_mul] at heq
    refine padic_linear_natCast_ne_zero 2 1 (by omega) n ?_
    push_cast
    linear_combination heq
  have h1_val : (mobiusFun a b c)^[1] x - x₀ = (2 : ℂ_[3])⁻¹ := by
    rw [hiter_eq 1, hx₀_eq, sub_zero]
    norm_num
  have h1_norm : ‖mobiusFun a b c x - x₀‖ = 1 := by
    rw [← Function.iterate_one (mobiusFun a b c), h1_val, norm_inv, norm_two_eq, inv_one]
  have h2_val : (mobiusFun a b c)^[2] x - x₀ = (3 : ℂ_[3])⁻¹ := by
    rw [hiter_eq 2, hx₀_eq, sub_zero]
    norm_num
  have h2_norm : ‖(mobiusFun a b c)^[2] x - x₀‖ = 3 := by
    rw [h2_val, norm_inv, norm_three_eq, inv_inv]
  refine ⟨hb, hc, hd, hx_sph, hx_bad, h1_norm, h2_norm, fun αStar _ hall ↦ ?_⟩
  have hn1 := hall 1 le_rfl
  rw [Function.iterate_one, Function.iterate_one, h1_norm, hα_eq, psiAlpha_self] at hn1
  have hStar1 : αStar = 1 := hn1.symm
  have hn2 := hall 2 (by omega)
  rw [h2_norm, hα_eq, Function.iterate_succ_apply', Function.iterate_one,
    psiAlpha_self, hStar1, psiAlpha_self] at hn2
  linarith

/-- Above-`α` counterexample to Lemma 3: for `p = 3`, `(a, b, c) = (0, 1, 1)`,
and `x = 1/27 ∈ S_{27}(0) \ 𝒫_3`, `‖f(x)‖ = 1` and `‖f^[2] x‖ = 1` (forcing `α* = 1`), yet
`‖f^[3] x‖ = ‖1/30‖_3 = 3 ≠ 1 = (psiAlpha 1 αStar)^[3] 27`. -/
theorem erratum_lemma3_above_alpha_counterexample :
    let a : ℂ_[3] := 0
    let b : ℂ_[3] := 1
    let c : ℂ_[3] := 1
    let x₀ := (1 - c) / (2 * b)
    let α := ‖(c + 1) / (2 * b)‖
    let x : ℂ_[3] := 1 / 27
    b ≠ 0 ∧ c ≠ a * b ∧ (c - 1) ^ 2 + 4 * a * b = 0 ∧
      x ∈ sphere x₀ 27 ∧ x ∉ mobiusBadSet a b c ∧
      ‖mobiusFun a b c x - x₀‖ = 1 ∧ ‖(mobiusFun a b c)^[2] x - x₀‖ = 1 ∧
      ‖(mobiusFun a b c)^[3] x - x₀‖ = 3 ∧
      ∀ αStar : ℝ, α ≤ αStar →
        ¬ (∀ n ≥ 1, ‖(mobiusFun a b c)^[n] x - x₀‖ = (psiAlpha α αStar)^[n] 27) := by
  intro a b c x₀ α x
  have hb : b ≠ 0 := one_ne_zero
  have hc : c ≠ a * b := by norm_num [a, b, c]
  have hd : (c - 1) ^ 2 + 4 * a * b = 0 := by norm_num [a, b, c]
  have hx₀_eq : x₀ = 0 := by dsimp [x₀, b, c]; ring
  have hα_eq : α = 1 := by
    dsimp [α, b, c]
    norm_num
  have hx_sph : x ∈ sphere x₀ 27 := by
    rw [mem_sphere, dist_eq_norm, hx₀_eq, sub_zero]
    have h27 : x = ((1 : ℤ) : ℂ_[3]) / ((3 : ℂ_[3]) ^ 3 * ((1 : ℤ) : ℂ_[3])) := by
      dsimp [x]
      norm_num
    rw [h27]
    exact norm_of_twentyseven_div_den 1 1 (by decide) (by decide)
  have hden_ne (n : ℕ) : (27 : ℂ_[3]) + n ≠ 0 := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul] using
      padic_linear_natCast_ne_zero 27 1 (by omega) n
  have hiter_eq (n : ℕ) : (mobiusFun a b c)^[n] x = 1 / (27 + (n : ℂ_[3])) := by
    induction n with
    | zero => dsimp [x]; norm_num
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, mobiusFun_apply]
      dsimp [a, b, c]
      have hden := hden_ne n
      push_cast
      field_simp [hden]
      ring
  have hx_bad : x ∉ mobiusBadSet a b c := by
    rw [notMem_mobiusBadSet_iff]
    intro n heq
    rw [hiter_eq n] at heq
    have hpole : -c / b = (-1 : ℂ_[3]) := by dsimp [b, c]; ring
    rw [hpole] at heq
    have hden := hden_ne n
    rw [div_eq_iff hden, neg_one_mul] at heq
    refine padic_linear_natCast_ne_zero 28 1 (by omega) n ?_
    push_cast
    linear_combination heq
  have h1_norm : ‖mobiusFun a b c x - x₀‖ = 1 := by
    rw [← Function.iterate_one (mobiusFun a b c), hiter_eq 1, hx₀_eq, sub_zero]
    have h28 : (1 : ℂ_[3]) / (27 + ((1 : ℕ) : ℂ_[3])) =
        ((1 : ℤ) : ℂ_[3]) / ((28 : ℤ) : ℂ_[3]) := by
      norm_num
    rw [h28, norm_div, norm_int_coprime_three (k := 1) (by decide),
      norm_int_coprime_three (k := 28) (by decide), div_one]
  have h2_norm : ‖(mobiusFun a b c)^[2] x - x₀‖ = 1 := by
    rw [hiter_eq 2, hx₀_eq, sub_zero]
    have h29 : (1 : ℂ_[3]) / (27 + ((2 : ℕ) : ℂ_[3])) =
        ((1 : ℤ) : ℂ_[3]) / ((29 : ℤ) : ℂ_[3]) := by
      norm_num
    rw [h29, norm_div, norm_int_coprime_three (k := 1) (by decide),
      norm_int_coprime_three (k := 29) (by decide), div_one]
  have h3_norm : ‖(mobiusFun a b c)^[3] x - x₀‖ = 3 := by
    rw [hiter_eq 3, hx₀_eq, sub_zero]
    have h30 : (1 : ℂ_[3]) / (27 + ((3 : ℕ) : ℂ_[3])) =
        ((1 : ℤ) : ℂ_[3]) / (3 * ((10 : ℤ) : ℂ_[3])) := by
      norm_num
    rw [h30]
    exact norm_of_three_div_den 1 10 (by decide) (by decide)
  refine ⟨hb, hc, hd, hx_sph, hx_bad, h1_norm, h2_norm, h3_norm, fun αStar _ hall ↦ ?_⟩
  have h1_psi : psiAlpha 1 αStar 27 = 1 := psiAlpha_of_gt (by norm_num)
  have h2_psi : (psiAlpha 1 αStar)^[2] 27 = αStar := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1_psi, psiAlpha_self]
  have h3_psi : (psiAlpha 1 αStar)^[3] 27 = psiAlpha 1 αStar αStar := by
    rw [Function.iterate_succ_apply', h2_psi]
  have hn2 := hall 2 (by omega)
  rw [h2_norm, hα_eq, h2_psi] at hn2
  have hStar1 : αStar = 1 := hn2.symm
  have hn3 := hall 3 (by omega)
  rw [h3_norm, hα_eq, h3_psi, hStar1, psiAlpha_self] at hn3
  linarith

/-- Formal universal refutation of un-repaired Lemma 3: in the parabolic regime
`D = 0`, `x ∈ sphere x₀ r \ mobiusBadSet a b c` does not guarantee an all-`n ≥ 1` radial
transition identity `‖(mobiusFun a b c)^[n] x - x₀‖ = (psiAlpha α αStar)^[n] r` for some
`αStar ≥ α`. -/
theorem refuted_lemma3 :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (a b c x : ℂ_[p]) (r : ℝ),
      b ≠ 0 → c ≠ a * b → (c - 1) ^ 2 + 4 * a * b = 0 →
      let x₀ := (1 - c) / (2 * b)
      let α := ‖(c + 1) / (2 * b)‖
      0 < r → x ∈ sphere x₀ r → x ∉ mobiusBadSet a b c →
      ∃ αStar : ℝ, 0 < αStar ∧ α ≤ αStar ∧
        ∀ n ≥ 1, ‖(mobiusFun a b c)^[n] x - x₀‖ = (psiAlpha α αStar)^[n] r := by
  intro h
  obtain ⟨hb, hc, hd, hx_sph, hx_bad, _, _, hnot⟩ := erratum_lemma3_at_alpha_counterexample
  obtain ⟨αStar, _, hStar, hall⟩ :=
    h 3 0 1 1 1 ‖((1 : ℂ_[3]) + 1) / (2 * 1)‖ hb hc hd (by norm_num) hx_sph hx_bad
  exact hnot αStar hStar hall

/-- Counterexample to Lemma 5 on the critical sphere `r = β₁` when `α₁ < β₁`:
for `p = 3`, `(a, b, c) = (0, 3, 3)`, `x₁ = -2/3` (`α₁ = 1 < β₁ = 3`), the point
`x = -6/5 ∈ S_3(x₁) \ 𝒫_3` satisfies `‖f(x) - x₁‖ = 3` (forcing `β* = 3`), yet
`‖f^[2] x - x₁‖ = 9 ≠ 3 = (phiAlphaBeta 1 3 βStar)^[2] 3` for every `βStar ≥ 1`. -/
theorem erratum_lemma5_critical_sphere_counterexample :
    let a : ℂ_[3] := 0
    let b : ℂ_[3] := 3
    let c : ℂ_[3] := 3
    let x₁ : ℂ_[3] := (-2 : ℂ_[3]) / 3
    let α₁ := ‖(1 - b * x₁) / b‖
    let β₁ := ‖(b * x₁ + c) / b‖
    let x : ℂ_[3] := (-6 : ℂ_[3]) / 5
    b ≠ 0 ∧ c ≠ a * b ∧ x₁ ∈ mobiusFixedPts a b c ∧ (c - 1) ^ 2 + 4 * a * b ≠ 0 ∧
      α₁ = 1 ∧ β₁ = 3 ∧ x ∈ sphere x₁ β₁ ∧ x ∉ mobiusBadSet a b c ∧
      ‖mobiusFun a b c x - x₁‖ = 3 ∧ ‖(mobiusFun a b c)^[2] x - x₁‖ = 9 ∧
      ∀ βStar : ℝ, α₁ ≤ βStar →
        ¬ (∀ n ≥ 1, ‖(mobiusFun a b c)^[n] x - x₁‖ = (phiAlphaBeta α₁ β₁ βStar)^[n] β₁) := by
  intro a b c x₁ α₁ β₁ x
  have hb : b ≠ 0 := by norm_num [b]
  have hc : c ≠ a * b := by norm_num [a, b, c]
  have hd : (c - 1) ^ 2 + 4 * a * b ≠ 0 := by norm_num [a, b, c]
  have hx₁_mem : x₁ ∈ mobiusFixedPts a b c := by
    rw [mem_mobiusFixedPts_iff_poly hb hc]
    dsimp [a, b, c, x₁]
    ring
  have hα₁ : α₁ = 1 := by
    dsimp [α₁, b, x₁]
    have h1 : (1 - (3 : ℂ_[3]) * (-2 / 3)) / 3 = 1 := by ring
    rw [h1, norm_one]
  have hβ₁ : β₁ = 3 := by
    dsimp [β₁, b, c, x₁]
    have h1 : ((3 : ℂ_[3]) * (-2 / 3) + 3) / 3 =
        ((1 : ℤ) : ℂ_[3]) / (3 * ((1 : ℤ) : ℂ_[3])) := by
      ring
    rw [h1]
    exact norm_of_three_div_den 1 1 (by decide) (by decide)
  have hx_sub : x - x₁ = (-8 : ℂ_[3]) / (3 * 5) := by
    dsimp [x, x₁]
    ring
  have hx_sph : x ∈ sphere x₁ β₁ := by
    rw [mem_sphere, dist_eq_norm, hx_sub, hβ₁]
    have h8 : ((-8 : ℂ_[3]) / (3 * 5)) =
        ((-8 : ℤ) : ℂ_[3]) / (3 * ((5 : ℤ) : ℂ_[3])) := by
      norm_num
    rw [h8]
    exact norm_of_three_div_den (-8) 5 (by decide) (by decide)
  have hfx_eq : mobiusFun a b c x = 2 := by
    rw [mobiusFun_apply]
    dsimp [a, b, c, x]
    norm_num
  have hf2_eq : (mobiusFun a b c)^[2] x = 2 / 9 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hfx_eq, mobiusFun_apply]
    dsimp [a, b, c]
    norm_num
  have h13 : ‖(1 : ℂ_[3]) / 3‖ = 3 := by
    have h1 : (1 : ℂ_[3]) / 3 = ((1 : ℤ) : ℂ_[3]) / (3 * ((1 : ℤ) : ℂ_[3])) := by ring
    rw [h1]
    exact norm_of_three_div_den 1 1 (by decide) (by decide)
  have hpole_dist : ‖(-1 : ℂ_[3]) - x₁‖ = 3 := by
    have hsub : (-1 : ℂ_[3]) - x₁ = ((-1 : ℤ) : ℂ_[3]) / (3 * ((1 : ℤ) : ℂ_[3])) := by
      dsimp [x₁]
      ring
    rw [hsub]
    exact norm_of_three_div_den (-1) 1 (by decide) (by decide)
  have hx_bad : x ∉ mobiusBadSet a b c := by
    rw [notMem_mobiusBadSet_iff]
    intro n
    have hpole : -c / b = (-1 : ℂ_[3]) := by dsimp [b, c]; ring
    rw [hpole]
    cases n with
    | zero =>
      dsimp [x]
      intro h0
      have h5 : (1 : ℂ_[3]) = 0 := by linear_combination -5 * h0
      norm_num at h5
    | succ n =>
      rcases n with _ | n
      · rw [Function.iterate_one, hfx_eq]
        norm_num
      · have hfn : (mobiusFun a b c)^[n + 2] x = (mobiusFun a b c)^[n] (2 / 9) := by
          rw [Function.iterate_add_apply, hf2_eq]
        rw [hfn]
        have hstep_gt (y : ℂ_[3]) (hy : 3 < ‖y - x₁‖) :
            y ≠ -c / b ∧ ‖mobiusFun a b c y - x₁‖ = 1 := by
          have hy_pole : y ≠ -c / b := by
            intro heq
            have hdist : ‖y - x₁‖ = 3 := by
              rw [heq, hpole]
              exact hpole_dist
            exact hy.ne' hdist
          have hsub := mobiusFun_sub_fixed_eq hb hc hx₁_mem hy_pole
          have hden_eq : (b * x₁ + c) / b + (y - x₁) = (y - x₁) + 1 / 3 := by
            dsimp [b, c, x₁]; ring
          have hden_norm : ‖(b * x₁ + c) / b + (y - x₁)‖ = ‖y - x₁‖ := by
            rw [hden_eq]
            exact norm_add_eq_left_of_lt (by rwa [h13])
          have hnum1 : ‖(1 - b * x₁) / b‖ = 1 := hα₁
          refine ⟨hy_pole, ?_⟩
          rw [hsub, norm_div, norm_mul, hnum1, mul_one, hden_norm, div_self (by positivity)]
        have hinv (m : ℕ) : ‖(mobiusFun a b c)^[m] (2 / 9) - x₁‖ < 3 ∨
            3 < ‖(mobiusFun a b c)^[m] (2 / 9) - x₁‖ := by
          induction m with
          | zero =>
            right
            have h29 : (2 : ℂ_[3]) / 9 - x₁ =
                ((8 : ℤ) : ℂ_[3]) / ((3 : ℂ_[3]) ^ 2 * ((1 : ℤ) : ℂ_[3])) := by
              dsimp [x₁]; ring
            rw [Function.iterate_zero_apply, h29, norm_div, norm_mul, norm_pow,
              norm_int_coprime_three (k := 8) (by decide), norm_three_eq,
              norm_int_coprime_three (k := 1) (by decide), mul_one, inv_pow, div_inv_eq_mul,
              one_mul]
            norm_num
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            rcases ihm with hlt | hgt
            · left
              have hm_pole : (mobiusFun a b c)^[m] (2 / 9) ≠ -c / b := by
                intro heq
                have hdist : ‖(mobiusFun a b c)^[m] (2 / 9) - x₁‖ = 3 := by
                  rw [heq, hpole]
                  exact hpole_dist
                exact hlt.ne hdist
              have hstep := mobiusFun_sub_fixed_eq hb hc hx₁_mem hm_pole
              have hden_eq : (b * x₁ + c) / b + ((mobiusFun a b c)^[m] (2 / 9) - x₁) =
                  1 / 3 + ((mobiusFun a b c)^[m] (2 / 9) - x₁) := by
                dsimp [b, c, x₁]; ring
              have hden_norm : ‖(b * x₁ + c) / b + ((mobiusFun a b c)^[m] (2 / 9) - x₁)‖ = 3 := by
                rw [hden_eq, ← h13]
                exact norm_add_eq_left_of_lt (by rwa [h13])
              rw [hstep, norm_div, norm_mul, show ‖(1 - b * x₁) / b‖ = 1 from hα₁, mul_one,
                hden_norm]
              linarith
            · left
              rw [(hstep_gt _ hgt).2]
              norm_num
        intro heq
        rcases hinv n with hlt | hgt
        · have hdist : ‖(mobiusFun a b c)^[n] (2 / 9) - x₁‖ = 3 := by
            rw [heq]
            exact hpole_dist
          exact hlt.ne hdist
        · exact (hstep_gt _ hgt).1 (by rwa [hpole])
  have h1_norm : ‖mobiusFun a b c x - x₁‖ = 3 := by
    rw [hfx_eq]
    have hsub : (2 : ℂ_[3]) - x₁ = ((8 : ℤ) : ℂ_[3]) / (3 * ((1 : ℤ) : ℂ_[3])) := by
      dsimp [x₁]; ring
    rw [hsub]
    exact norm_of_three_div_den 8 1 (by decide) (by decide)
  have h2_norm : ‖(mobiusFun a b c)^[2] x - x₁‖ = 9 := by
    rw [hf2_eq]
    have hsub : (2 : ℂ_[3]) / 9 - x₁ =
        ((8 : ℤ) : ℂ_[3]) / ((3 : ℂ_[3]) ^ 2 * ((1 : ℤ) : ℂ_[3])) := by
      dsimp [x₁]; ring
    rw [hsub, norm_div, norm_mul, norm_pow, norm_int_coprime_three (k := 8) (by decide),
      norm_three_eq, norm_int_coprime_three (k := 1) (by decide), mul_one, inv_pow,
      div_inv_eq_mul, one_mul]
    norm_num
  refine ⟨hb, hc, hx₁_mem, hd, hα₁, hβ₁, hx_sph, hx_bad, h1_norm, h2_norm, ?_⟩
  intro βStar _ hall
  have hn1 := hall 1 le_rfl
  rw [Function.iterate_one, Function.iterate_one, h1_norm, hβ₁, phiAlphaBeta_self] at hn1
  have hStar3 : βStar = 3 := hn1.symm
  have hn2 := hall 2 (by omega)
  rw [h2_norm, hβ₁, Function.iterate_succ_apply', Function.iterate_one,
    phiAlphaBeta_self, hStar3, phiAlphaBeta_self] at hn2
  linarith

/-- Repelling-pole counterexample to Lemma 5 when `α₂ > β₂`: for `p = 3`,
`(a, b, c) = (0, 3, 3)`, at `x₂ = 0` (`α₂ = 3 > β₂ = 1`), `x = -3/4 ∈ S_{1/3}(0)` satisfies
`f(-3/4) = -1 = x̂` and hits the pole on step 2 (giving
`‖f^[2] x - 0‖ = 0 ≠ (phiAlphaBeta 3 1 βStar)^[2] (1/3)`). -/
theorem erratum_lemma5_repelling_pole_counterexample :
    let a : ℂ_[3] := 0
    let b : ℂ_[3] := 3
    let c : ℂ_[3] := 3
    let x₂ : ℂ_[3] := 0
    let α₂ := ‖(1 - b * x₂) / b‖
    let β₂ := ‖(b * x₂ + c) / b‖
    let x : ℂ_[3] := (-3 : ℂ_[3]) / 4
    b ≠ 0 ∧ c ≠ a * b ∧ x₂ ∈ mobiusFixedPts a b c ∧ (c - 1) ^ 2 + 4 * a * b ≠ 0 ∧
      α₂ = 3 ∧ β₂ = 1 ∧ x ∈ sphere x₂ (3 : ℝ)⁻¹ ∧
      mobiusFun a b c x = -c / b ∧ ‖(mobiusFun a b c)^[2] x - x₂‖ = 0 ∧
      ∀ βStar : ℝ, α₂ ≤ βStar →
        ‖(mobiusFun a b c)^[2] x - x₂‖ ≠ (phiAlphaBeta α₂ β₂ βStar)^[2] (3 : ℝ)⁻¹ := by
  intro a b c x₂ α₂ β₂ x
  have hb : b ≠ 0 := by norm_num [b]
  have hc : c ≠ a * b := by norm_num [a, b, c]
  have hd : (c - 1) ^ 2 + 4 * a * b ≠ 0 := by norm_num [a, b, c]
  have hx₂_mem : x₂ ∈ mobiusFixedPts a b c := by
    rw [mem_mobiusFixedPts_iff_poly hb hc]
    dsimp [a, b, c, x₂]
    ring
  have hα₂ : α₂ = 3 := by
    dsimp [α₂, b, x₂]
    have h1 : (1 - (3 : ℂ_[3]) * 0) / 3 = ((1 : ℤ) : ℂ_[3]) / (3 * ((1 : ℤ) : ℂ_[3])) := by ring
    rw [h1]
    exact norm_of_three_div_den 1 1 (by decide) (by decide)
  have hβ₂ : β₂ = 1 := by
    dsimp [β₂, b, c, x₂]
    norm_num
  have hx_sph : x ∈ sphere x₂ (3 : ℝ)⁻¹ := by
    rw [mem_sphere, dist_eq_norm]
    dsimp [x, x₂]
    rw [sub_zero, norm_div, norm_neg, norm_three_eq]
    have h4 : ‖(4 : ℂ_[3])‖ = 1 := by
      have h : (4 : ℂ_[3]) = ((4 : ℤ) : ℂ_[3]) := by norm_num
      rw [h]
      exact norm_int_coprime_three (k := 4) (by decide)
    rw [h4, div_one]
  have hpole : mobiusFun a b c x = -c / b := by
    rw [mobiusFun_apply]
    dsimp [a, b, c, x]
    norm_num
  have hf2_zero : (mobiusFun a b c)^[2] x = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hpole, mobiusFun_apply]
    dsimp [a, b, c]
    norm_num
  have hf2_norm : ‖(mobiusFun a b c)^[2] x - x₂‖ = 0 := by
    rw [hf2_zero]
    simp [x₂]
  refine ⟨hb, hc, hx₂_mem, hd, hα₂, hβ₂, hx_sph, hpole, hf2_norm, fun βStar hStar heq ↦ ?_⟩
  have h1_phi : phiAlphaBeta 3 1 βStar (3 : ℝ)⁻¹ = 1 := by
    rw [phiAlphaBeta_of_lt (by norm_num)]
    norm_num
  have h2_phi : (phiAlphaBeta 3 1 βStar)^[2] (3 : ℝ)⁻¹ = βStar := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1_phi, phiAlphaBeta_self]
  rw [hf2_norm, hα₂, hβ₂, h2_phi] at heq
  linarith

/-- Formal universal refutation of un-repaired Lemma 5: when `D ≠ 0`,
even away from `mobiusBadSet a b c`, `x ∈ sphere xᵢ r` does not guarantee an all-`n ≥ 1`
radial transition identity `‖(mobiusFun a b c)^[n] x - xᵢ‖ = (phiAlphaBeta αᵢ βᵢ βStar)^[n] r`
for some `βStar ≥ αᵢ`. -/
theorem refuted_lemma5 :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (a b c xᵢ x : ℂ_[p]) (r : ℝ),
      b ≠ 0 → c ≠ a * b → xᵢ ∈ mobiusFixedPts a b c →
      (c - 1) ^ 2 + 4 * a * b ≠ 0 →
      x ∈ sphere xᵢ r → x ∉ mobiusBadSet a b c →
      let αᵢ := ‖(1 - b * xᵢ) / b‖
      let βᵢ := ‖(b * xᵢ + c) / b‖
      ∃ βStar : ℝ, 0 < βStar ∧ αᵢ ≤ βStar ∧
        ∀ n ≥ 1, ‖(mobiusFun a b c)^[n] x - xᵢ‖ = (phiAlphaBeta αᵢ βᵢ βStar)^[n] r := by
  intro h
  obtain ⟨hb, hc, hx₁_mem, hd, _, hβ₁, hx_sph, hx_bad, _, _, hnot⟩ :=
    erratum_lemma5_critical_sphere_counterexample
  have hx_sph' : (-6 : ℂ_[3]) / 5 ∈ sphere ((-2 : ℂ_[3]) / 3) 3 := by
    simpa [hβ₁] using hx_sph
  obtain ⟨βStar, _, hStar, hall⟩ :=
    h 3 0 3 3 ((-2 : ℂ_[3]) / 3) ((-6 : ℂ_[3]) / 5) 3 hb hc hx₁_mem hd hx_sph' hx_bad
  exact hnot βStar hStar (by simpa [hβ₁] using hall)

/-- Counterexample to Lemma 6, part 2 (`α > β`): at `r = 0` with
`α = 3, β = 1, βStar = 3`, `(phiAlphaBeta 3 1 3)^[n] 0 = 0`, so it does not converge to `α = 3`. -/
theorem erratum_lemma6_zero_counterexample :
    ¬ Tendsto (fun n : ℕ ↦ (phiAlphaBeta 3 1 3)^[n] 0) atTop (𝓝 3) := by
  have hconst : (fun n : ℕ ↦ (phiAlphaBeta 3 1 3)^[n] 0) = fun _ ↦ 0 := by
    ext n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, phiAlphaBeta_of_lt zero_lt_one, mul_zero]
  rw [hconst]
  intro hlim
  have h03 : (0 : ℝ) = 3 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h03

/-- Counterexample to Lemma 6, part 2 (`α < β`): at `r = β = 3` with
`α = 1, β = 3, βStar = 3`, `(phiAlphaBeta 1 3 3)^[n] 3 = 3`, so it does not converge to `0`. -/
theorem erratum_lemma6_boundary_counterexample :
    ¬ Tendsto (fun n : ℕ ↦ (phiAlphaBeta 1 3 3)^[n] 3) atTop (𝓝 0) := by
  have hconst : (fun n : ℕ ↦ (phiAlphaBeta 1 3 3)^[n] 3) = fun _ ↦ 3 := by
    ext n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, phiAlphaBeta_self]
  rw [hconst]
  intro hlim
  have h30 : (3 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h30

/-- Formal universal refutation of un-repaired Lemma 6, part 2:
`(phiAlphaBeta α β βStar)^[n] r` need not converge to `0` for all `r ≥ 0` when `α < β` (failing
at `r = β` when `βStar = β`) nor to `α` for all `r ≥ 0` when `β < α` (failing at `r = 0`). -/
theorem refuted_lemma6_part2 :
    ¬ ∀ (α β βStar r : ℝ), 0 < α → 0 < β → 0 < βStar → α ≤ βStar → 0 ≤ r →
      (α < β → Tendsto (fun n : ℕ ↦ (phiAlphaBeta α β βStar)^[n] r) atTop (𝓝 0)) ∧
      (β < α → Tendsto (fun n : ℕ ↦ (phiAlphaBeta α β βStar)^[n] r) atTop (𝓝 α)) := by
  intro h
  exact erratum_lemma6_zero_counterexample
    ((h 3 1 3 0 (by norm_num) one_pos (by norm_num) le_rfl le_rfl).2 (by norm_num))

/-- Counterexample to Theorem 8, part 2 when `α₁ > β₁`: for `p = 3`,
`(a, b, c) = (0, 3, 3)` with `dDisc = 2` (`x₁ = 0`, `x₂ = -2/3`, `α₁ = 3 > β₁ = 1`), taking
`x = x₁ = 0 ∈ ℂ_3 \ (𝒫_3 ∪ {x₂})` gives `f^[n](x₁) = x₁ → x₁ ∉ S_{α₁}(x₁)`. -/
theorem erratum_theorem8_part2_counterexample :
    let a : ℂ_[3] := 0
    let b : ℂ_[3] := 3
    let c : ℂ_[3] := 3
    let dDisc : ℂ_[3] := 2
    let x₁ := (1 - c + dDisc) / (2 * b)
    let x₂ := (1 - c - dDisc) / (2 * b)
    let α₁ := ‖(1 - b * x₁) / b‖
    let β₁ := ‖(b * x₁ + c) / b‖
    b ≠ 0 ∧ c ≠ a * b ∧ dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b ∧ β₁ < α₁ ∧
      x₁ ∉ mobiusBadSet a b c ∪ {x₂} ∧
      Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x₁) atTop (𝓝 x₁) ∧
      x₁ ∉ sphere x₁ α₁ := by
  intro a b c dDisc x₁ x₂ α₁ β₁
  have hb : b ≠ 0 := by norm_num [b]
  have hc : c ≠ a * b := by norm_num [a, b, c]
  have hd : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b := by norm_num [a, b, c, dDisc]
  have hx₁_eq : x₁ = 0 := by dsimp [x₁, b, c, dDisc]; ring
  have hx₂_eq : x₂ = (-2 : ℂ_[3]) / 3 := by dsimp [x₂, b, c, dDisc]; ring
  have hα₁ : α₁ = 3 := by
    dsimp [α₁, b]
    rw [hx₁_eq]
    have h1 : (1 - (3 : ℂ_[3]) * 0) / 3 = ((1 : ℤ) : ℂ_[3]) / (3 * ((1 : ℤ) : ℂ_[3])) := by ring
    rw [h1]
    exact norm_of_three_div_den 1 1 (by decide) (by decide)
  have hβ₁ : β₁ = 1 := by
    dsimp [β₁, b, c]
    rw [hx₁_eq]
    norm_num
  have h2C : (2 : ℂ_[3]) ≠ 0 := by norm_num
  have hpair := mobiusFixedPts_eq_pair_of_sq h2C hb hc hd
  have hx₁_mem : x₁ ∈ mobiusFixedPts a b c := by rw [hpair]; exact Or.inl rfl
  have hx₁_bad : x₁ ∉ mobiusBadSet a b c :=
    mobiusFixedPts_subset_compl_mobiusBadSet a b c hx₁_mem
  have hx₁₂_ne : x₁ ≠ x₂ := by
    rw [hx₁_eq, hx₂_eq]
    intro h0
    have h2 : (2 : ℂ_[3]) = 0 := by linear_combination 3 * h0
    norm_num at h2
  have hnot : x₁ ∉ mobiusBadSet a b c ∪ {x₂} := by
    rintro (h | h)
    · exact hx₁_bad h
    · exact hx₁₂_ne h
  have hconst : (fun n : ℕ ↦ (mobiusFun a b c)^[n] x₁) = fun _ ↦ x₁ :=
    funext fun n ↦ (mem_mobiusFixedPts_iff.mp hx₁_mem).2.iterate n
  have hlim : Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x₁) atTop (𝓝 x₁) := by
    rw [hconst]
    exact tendsto_const_nhds
  have hnot_sph : x₁ ∉ sphere x₁ α₁ := by
    rw [mem_sphere, dist_self, hα₁]
    norm_num
  exact ⟨hb, hc, hd, by linarith, hnot, hlim, hnot_sph⟩

/-- Formal universal refutation of un-repaired Theorem 8, part 2: when
`β₁ < α₁`, `x ∉ mobiusBadSet a b c ∪ {x₂}` does not imply that `(mobiusFun a b c)^[n] x`
converges to a point on `sphere x₁ α₁` (failing at `x = x₁`, whose constant orbit converges
to `x₁ ∉ sphere x₁ α₁`). -/
theorem refuted_theorem8_part2 :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (a b c dDisc x : ℂ_[p]),
      b ≠ 0 → c ≠ a * b → dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b → dDisc ≠ 0 →
      let x₁ := (1 - c + dDisc) / (2 * b)
      let x₂ := (1 - c - dDisc) / (2 * b)
      let α₁ := ‖(1 - b * x₁) / b‖
      let β₁ := ‖(b * x₁ + c) / b‖
      β₁ < α₁ → x ∉ mobiusBadSet a b c ∪ {x₂} →
      ∃ y ∈ sphere x₁ α₁, Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 y) := by
  intro h
  obtain ⟨hb, hc, hd, hβα, hnot, hlim, hnot_sph⟩ := erratum_theorem8_part2_counterexample
  obtain ⟨y, hy_sph, hy_lim⟩ :=
    h 3 0 3 3 2 ((1 - 3 + 2) / (2 * 3)) hb hc hd (by norm_num) hβα hnot
  have hy_eq : y = (1 - (3 : ℂ_[3]) + 2) / (2 * 3) := tendsto_nhds_unique hy_lim hlim
  rw [hy_eq] at hy_sph
  exact hnot_sph hy_sph

/-- Counterexample to Theorem 10(a) in the indifferent `D ≠ 0`, `‖α / β‖ = 1` case: for `p = 3`,
`(a, b, c) = (0, 3, 2) ∈ 𝕂^{(3)}` with `dDisc = 1`, `‖α / β‖ = ‖2 / 1‖ = 1`, and
`x = 1 ∉ Fix(f) ∪ 𝒫_3` fails to converge to either fixed point `x₁ = 0` or `x₂ = -1/3`. -/
theorem erratum_theorem10a_indifferent_counterexample :
    let a : ℂ_[3] := 0
    let b : ℂ_[3] := 3
    let c : ℂ_[3] := 2
    let dDisc : ℂ_[3] := 1
    let x₁ := (1 - c + dDisc) / (2 * b)
    let x₂ := (1 - c - dDisc) / (2 * b)
    let α := (1 + c + dDisc) / 2
    let β := (1 + c - dDisc) / 2
    let x : ℂ_[3] := 1
    b ≠ 0 ∧ c ≠ a * b ∧ (a, b, c) ∈ mobiusPadicSetK 3 ∧
      dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b ∧ dDisc ≠ 0 ∧
      ‖α / β‖ = 1 ∧ x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c ∧
      ¬ Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₁) ∧
      ¬ Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 x₂) := by
  intro a b c dDisc x₁ x₂ α β x
  have hb : b ≠ 0 := by norm_num [b]
  have hc : c ≠ a * b := by norm_num [a, b, c]
  have hK : (a, b, c) ∈ mobiusPadicSetK 3 := by
    rw [mem_mobiusPadicSetK_iff]
    intro q hq heq
    have hZ : mobiusK (0 : ℤ) 3 2 q = (2 : ℤ) ^ q - 1 := by
      have hpow := mul_mobiusK_eq_pow_sub_pow (a := (0 : ℤ)) (b := 3) (c := 2)
        (α := (2 : ℤ)) (β := 1) (by norm_num) (by norm_num) q
      simpa using hpow
    have hmap := map_mobiusK (Int.castRingHom ℂ_[3]) 0 3 2 q
    simp only [eq_intCast, Int.cast_zero, Int.cast_ofNat] at hmap
    change ((mobiusK (0 : ℤ) 3 2 q : ℤ) : ℂ_[3]) = mobiusK a b c q at hmap
    rw [hZ, heq] at hmap
    have hZ0 : (2 : ℤ) ^ q - 1 = 0 := Int.cast_eq_zero.mp hmap
    have hgt : (1 : ℤ) < 2 ^ q := one_lt_pow₀ (by norm_num) (by omega)
    omega
  have hd : dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b := by norm_num [a, b, c, dDisc]
  have hd0 : dDisc ≠ 0 := one_ne_zero
  have hα_eq : α = 2 := by dsimp [α, c, dDisc]; norm_num
  have hβ_eq : β = 1 := by dsimp [β, c, dDisc]; norm_num
  have hratio : ‖α / β‖ = 1 := by
    rw [hα_eq, hβ_eq, div_one, norm_two_eq]
  have hx_not_fix : x ∉ mobiusFixedPts a b c := by
    intro hmem
    have hpoly := (mem_mobiusFixedPts_iff_poly hb hc).mp hmem
    dsimp [a, b, c, x] at hpoly
    norm_num at hpoly
  have hx_not_bad : x ∉ mobiusBadSet a b c := by
    have hnorm_inv (n : ℕ) :
        ‖(mobiusFun a b c)^[n] x - 0‖ = 1 ∧ (mobiusFun a b c)^[n] x ≠ -c / b := by
      induction n with
      | zero =>
        refine ⟨by simp [x], ?_⟩
        intro h0
        dsimp [x, c, b] at h0
        have h5 : (5 : ℂ_[3]) = 0 := by linear_combination 3 * h0
        norm_num at h5
      | succ n ih =>
        obtain ⟨ihn_norm, _⟩ := ih
        rw [Function.iterate_succ_apply']
        have hden_eq : b * (mobiusFun a b c)^[n] x + c =
            2 + 3 * (mobiusFun a b c)^[n] x := by
          dsimp [b, c]; ring
        have hn_norm : ‖(mobiusFun a b c)^[n] x‖ = 1 := by simpa using ihn_norm
        have hstep_norm : ‖mobiusFun a b c ((mobiusFun a b c)^[n] x) - 0‖ = 1 := by
          rw [mobiusFun_apply]
          dsimp [a]
          rw [sub_zero, add_zero, hden_eq, norm_div]
          have hlt3 : ‖3 * (mobiusFun a b c)^[n] x‖ < ‖(2 : ℂ_[3])‖ := by
            rw [norm_mul, norm_three_eq, hn_norm, norm_two_eq]
            norm_num
          have hden_norm : ‖(2 : ℂ_[3]) + 3 * (mobiusFun a b c)^[n] x‖ = 1 := by
            rw [norm_add_eq_left_of_lt hlt3, norm_two_eq]
          rw [hden_norm, div_one, hn_norm]
        refine ⟨hstep_norm, ?_⟩
        intro heq
        have hpole_norm : ‖-c / b‖ = 3 := by
          dsimp [b, c]
          rw [norm_div, norm_neg, norm_two_eq, norm_three_eq, div_inv_eq_mul, one_mul]
        rw [heq, sub_zero, hpole_norm] at hstep_norm
        norm_num at hstep_norm
    exact notMem_mobiusBadSet_iff.mpr fun n ↦ (hnorm_inv n).2
  have hx_not_mem : x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c :=
    fun h ↦ h.elim hx_not_fix hx_not_bad
  have hmain :=
    (tendsto_iterate_mobiusFun_padic_of_disc_ne_zero hb hc hd hd0 hx_not_mem).2.2 hratio
  exact ⟨hb, hc, hK, hd, hd0, hratio, hx_not_mem, hmain.2.1, hmain.2.2⟩

/-- Formal universal refutation of un-repaired Theorem 10(a): for `(a, b, c) ∈ mobiusPadicSetK p`
with `(c - 1) ^ 2 + 4 * a * b ≠ 0`, `‖α / β‖` need not satisfy `‖α / β‖ < 1 ∨ 1 < ‖α / β‖` (the
indifferent case `‖α / β‖ = 1` also occurs, where orbits outside `Fix(f) ∪ 𝒫_p` diverge). -/
theorem refuted_theorem10a :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (a b c dDisc : ℂ_[p]),
      b ≠ 0 → c ≠ a * b → (a, b, c) ∈ mobiusPadicSetK p →
      dDisc ^ 2 = (c - 1) ^ 2 + 4 * a * b → dDisc ≠ 0 →
      let α := (1 + c + dDisc) / 2
      let β := (1 + c - dDisc) / 2
      ‖α / β‖ < 1 ∨ 1 < ‖α / β‖ := by
  intro h
  obtain ⟨hb, hc, hK, hd, hd0, hratio, _, _, _⟩ := erratum_theorem10a_indifferent_counterexample
  rcases h 3 0 3 2 1 hb hc hK hd hd0 with hlt | hgt <;> linarith

/-- Counterexample to Theorem 10(b) when `D = 0`: for `p = 3`, `(a, b, c) = (0, 1, 1) ∈ 𝕂^{(3)}`
(where `D = 0`, unique fixed point `x₀ = 0`), the point `x = 3 ∉ Fix(f) ∪ 𝒫_3` satisfies
`‖f^[n] 3 - 0‖ ≥ 1/3` for every `n : ℕ` and does not converge to `0`. -/
theorem erratum_theorem10b_counterexample :
    let a : ℂ_[3] := 0
    let b : ℂ_[3] := 1
    let c : ℂ_[3] := 1
    let x : ℂ_[3] := 3
    b ≠ 0 ∧ c ≠ a * b ∧ (a, b, c) ∈ mobiusPadicSetK 3 ∧
      (c - 1) ^ 2 + 4 * a * b = 0 ∧ x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c ∧
      (∀ n : ℕ, (3 : ℝ)⁻¹ ≤ ‖(mobiusFun a b c)^[n] x - (1 - c) / (2 * b)‖) ∧
      ¬ Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 ((1 - c) / (2 * b))) := by
  intro a b c x
  have hb : b ≠ 0 := one_ne_zero
  have hc : c ≠ a * b := by norm_num [a, b, c]
  have hd : (c - 1) ^ 2 + 4 * a * b = 0 := by norm_num [a, b, c]
  have hK : (a, b, c) ∈ mobiusPadicSetK 3 := by
    rw [mem_mobiusPadicSetK_iff]
    intro q hq heq
    have hZ : mobiusK (0 : ℤ) 1 1 q = q := by
      have hrep := mobiusK_eq_natCast_mul_pow (a := (0 : ℤ)) (b := 1) (c := 1) (α := 1)
        (by norm_num) (by norm_num) q
      simpa using hrep
    have hmap := map_mobiusK (Int.castRingHom ℂ_[3]) 0 1 1 q
    simp only [eq_intCast, Int.cast_zero, Int.cast_one] at hmap
    change ((mobiusK (0 : ℤ) 1 1 q : ℤ) : ℂ_[3]) = mobiusK a b c q at hmap
    rw [hZ, heq] at hmap
    have hq0 : (q : ℤ) = 0 := by
      have h' : ((q : ℤ) : ℂ_[3]) = 0 := by exact hmap
      exact Int.cast_eq_zero.mp h'
    omega
  have hx_not_fix : x ∉ mobiusFixedPts a b c := by
    intro hmem
    have hpoly := (mem_mobiusFixedPts_iff_poly hb hc).mp hmem
    dsimp [a, b, c, x] at hpoly
    norm_num at hpoly
  have hden (n : ℕ) : (1 : ℂ_[3]) + 3 * (n : ℂ_[3]) ≠ 0 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using padic_linear_natCast_ne_zero 1 3 one_pos n
  have hiter_eq (n : ℕ) : (mobiusFun a b c)^[n] x = 3 / (1 + 3 * (n : ℂ_[3])) := by
    induction n with
    | zero => dsimp [x]; norm_num
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, mobiusFun_apply]
      dsimp [a, b, c]
      have hden_n := hden n
      push_cast
      field_simp [hden_n]
      ring
  have hx_not_bad : x ∉ mobiusBadSet a b c := by
    rw [notMem_mobiusBadSet_iff]
    intro n heq
    rw [hiter_eq n] at heq
    have hpole : -c / b = (-1 : ℂ_[3]) := by dsimp [b, c]; ring
    rw [hpole] at heq
    have hden_n := hden n
    rw [div_eq_iff hden_n, neg_one_mul] at heq
    refine padic_linear_natCast_ne_zero 4 3 (by omega) n ?_
    push_cast
    linear_combination heq
  have hx_mem : x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c :=
    fun h ↦ h.elim hx_not_fix hx_not_bad
  have hge (n : ℕ) : (3 : ℝ)⁻¹ ≤ ‖(mobiusFun a b c)^[n] x - (1 - c) / (2 * b)‖ := by
    have hlower := (norm_iterate_mobiusFun_sub_parabolic_ge hb hc hd hx_mem n).2
    have hw_norm : ‖(c + 1) / (2 * b)‖ = 1 := by
      dsimp [b, c]
      norm_num
    have hx_norm : ‖x - (1 - c) / (2 * b)‖ = (3 : ℝ)⁻¹ := by
      dsimp [x, b, c]
      rw [sub_self, zero_div, sub_zero, norm_three_eq]
    rw [hw_norm, hx_norm, min_eq_right (by norm_num)] at hlower
    exact hlower
  exact ⟨hb, hc, hK, hd, hx_mem, hge,
    not_tendsto_iterate_mobiusFun_padic_of_disc_eq_zero hb hc hd hx_mem⟩

/-- Joint non-vacuity of all standing and local hypotheses of Theorem 10(b)
(`AR-p-adic_2.tex:753-755`) over `ℂ_[3]`. -/
theorem theorem10b_hypotheses_nonvacuous :
    ∃ (a b c x : ℂ_[3]),
      b ≠ 0 ∧ c ≠ a * b ∧ (a, b, c) ∈ mobiusPadicSetK 3 ∧
        (c - 1) ^ 2 + 4 * a * b = 0 ∧ x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c := by
  obtain ⟨hb, hc, hK, hd, hx_mem, _, _⟩ := erratum_theorem10b_counterexample
  exact ⟨0, 1, 1, 3, hb, hc, hK, hd, hx_mem⟩

/-- Formal universal refutation of Theorem 10(b) (`AR-p-adic_2.tex:753-755`) under all standing
and local hypotheses: in the parabolic case `(c - 1) ^ 2 + 4 * a * b = 0` on
`mobiusPadicSetK p`, orbits outside `mobiusFixedPts a b c ∪ mobiusBadSet a b c` do not
converge to `(1 - c) / (2 * b)`. -/
theorem refuted_theorem10b :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (a b c x : ℂ_[p]),
      b ≠ 0 → c ≠ a * b → (a, b, c) ∈ mobiusPadicSetK p →
      (c - 1) ^ 2 + 4 * a * b = 0 →
      x ∉ mobiusFixedPts a b c ∪ mobiusBadSet a b c →
      Tendsto (fun n : ℕ ↦ (mobiusFun a b c)^[n] x) atTop (𝓝 ((1 - c) / (2 * b))) := by
  intro h
  obtain ⟨hb, hc, hK, hd, hx_mem, _, hnot⟩ := erratum_theorem10b_counterexample
  exact hnot (h 3 0 1 1 3 hb hc hK hd hx_mem)

end PadicErrata

end Papers.arxiv_2304_04001
