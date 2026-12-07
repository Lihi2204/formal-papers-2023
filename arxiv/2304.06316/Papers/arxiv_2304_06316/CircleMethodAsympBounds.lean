module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2304_06316.CircleMethodDecomposition

import Papers.arxiv_2304_06316.AnalyticSeries
import Papers.arxiv_2304_06316.CircleMethodExplicitBounds
import Papers.arxiv_2304_06316.CircleMethodSalieBounds
import Papers.arxiv_2304_06316.GeneratingSeries
import Papers.arxiv_2304_06316.ParameterBounds
import Papers.arxiv_2304_06316.SalieBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Asymptotic $O(n^\varepsilon)$ Circle-Method Bounds and Proposition 3.2

Completes the unconditional $O(n^\varepsilon)$ remainder bounds on `crankS2` and `crankTerr` for
all `1 ≤ k ≤ 12` (extending `CircleMethodExplicitBounds` to `k = 1` via incomplete Salié sums and
Farey denominator splitting) and assembles Proposition 3.2 (`main.tex:517–525`,
`arXiv:2304.06316v1`) under standard Lean axioms: `norm_crankS2_le_rpow`, `norm_crankTerr_le_rpow`,
`kCrankRootCoeff_asymp_bound`, `kCrankRootCoeff_asymp`.
-/

public section

namespace Papers.arxiv_2304_06316

open Asymptotics Combinatorics Complex Filter Finset MeasureTheory
open scoped BigOperators Real Topology

/-! ### 1. Farey-Arc Chord Bound and `tsum` Salié-Sum Engine for `k = 1` -/

private noncomputable def fareyArcL (p h n : ℕ) : ℝ :=
  1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p (Nat.sqrt n) : ℝ) + (p : ℝ)))

private noncomputable def fareyArcR (p h n : ℕ) : ℝ :=
  1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p (Nat.sqrt n) : ℝ) + (p : ℝ)))

private lemma norm_add_six_le (z1 z2 z3 z4 z5 z6 : ℂ) :
    ‖z1 + z2 + z3 + z4 + z5 + z6‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ + ‖z5‖ + ‖z6‖ := by
  linarith [norm_add_le (z1 + z2 + z3 + z4 + z5) z6, norm_add_le (z1 + z2 + z3 + z4) z5,
    norm_add_le (z1 + z2 + z3) z4, norm_add_le (z1 + z2) z3, norm_add_le z1 z2]

private lemma fareyArc_mem_bound {p n h : ℕ} (hp1 : 1 ≤ p) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Icc (-fareyArcL p h n) (fareyArcR p h n)) :
    |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h1 : fareyArcL p h n ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.succ_le_of_lt (lt_fareyLeftDenom_add (h : ℤ) (N := Nat.sqrt n) hp1))
      hp_pos.le)
  have h2 : fareyArcR p h n ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.succ_le_of_lt (lt_fareyRightDenom_add (h : ℤ) (N := Nat.sqrt n) hp1))
      hp_pos.le)
  exact abs_le.mpr ⟨by linarith [hΦ.1], by linarith [hΦ.2]⟩

private lemma norm_chordMainIntegrand_one_nonpos_le {p n : ℕ} (hp1 : 1 ≤ p) (hn : 1 ≤ n)
    (hpN : p ≤ Nat.sqrt n) {Φ δ : ℝ}
    (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) (hδ : δ ≤ 0) :
    ‖chordMainIntegrand 1 p n δ Φ‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) *
      Real.exp (2 * Real.pi) * Real.exp (Real.pi * δ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzC := chordZ_ne_zero hp1 hn Φ
  have hsplit : 2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - ((1 : ℕ) : ℂ) / 24) +
        (δ : ℂ) / chordZ p n Φ) =
      2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - ((1 : ℕ) : ℂ) / 24)) +
        2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (δ : ℂ) := by field_simp [hpC, hzC]
  have hre_tail : (2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (δ : ℂ)).re ≤ Real.pi * δ := by
    rw [show 2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (δ : ℂ) =
        (((2 * Real.pi / (p : ℝ) * δ : ℝ) : ℂ)) * ((1 : ℂ) / chordZ p n Φ) by push_cast; ring,
      Complex.re_ofReal_mul]
    have hfac : 2 * Real.pi / (p : ℝ) * δ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by positivity) hp_pos.le) hδ
    exact (mul_le_mul_of_nonpos_left (re_inv_chordZ_ge_half_mul hp1 hn hpN hΦ) hfac).trans_eq
      (by field_simp [hp_pos.ne'])
  rw [chordMainIntegrand_def, hsplit, Complex.exp_add, norm_mul, norm_mul]
  simpa [mul_assoc] using mul_le_mul (mul_le_mul (norm_chordZ_cpow_one_le hp1 hn Φ)
    (norm_exp_chord_main_mul_le 1 hp1 hn Φ) (norm_nonneg _) (by positivity))
    (by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hre_tail) (norm_nonneg _) (by positivity)

private lemma sum_Ico_sub_inv_mul_le {p n : ℕ} (hp1 : 1 ≤ p) (hn : 1 ≤ n) :
    ∑ ℓ ∈ Finset.Ico (Nat.sqrt n + 1) (Nat.sqrt n + p),
        (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) ≤
      2 / ((p : ℝ) * Real.sqrt (n : ℝ)) := by
  set N : ℕ := Nat.sqrt n
  have htele : ∀ m : ℕ, ∑ ℓ ∈ Finset.Ico (N + 1) (N + 1 + m),
        (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) =
      1 / ((p : ℝ) * ((N + 1 : ℕ) : ℝ)) - 1 / ((p : ℝ) * ((N + 1 + m : ℕ) : ℝ)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + 1 + (m + 1) = (N + 1 + m) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : N + 1 ≤ N + 1 + m), ih]; push_cast; ring
  have heq : N + p = N + 1 + (p - 1) := by omega
  rw [heq, htele (p - 1), ← heq]; push_cast; exact sub_inv_mul_tail_le_two_div_mul_sqrt hn hp1

private lemma norm_integral_chord_subinterval_le {p n : ℕ} (hp1 : 1 ≤ p) (hn : 1 ≤ n)
    (hpN : p ≤ Nat.sqrt n) {δ u v : ℝ} (hδ : δ ≤ 0) (huv : u ≤ v)
    (hu : -(1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) ≤ u)
    (hv : v ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) :
    ‖∫ Φ in u..v, chordMainIntegrand 1 p n δ Φ‖ ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ)) *
      (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (2 * Real.pi) * Real.exp (Real.pi * δ)) * (v - u) :=
  (intervalIntegral.norm_integral_le_of_norm_le_const fun Φ hΦ ↦ by
    rw [Set.uIoc_of_le huv] at hΦ
    exact norm_chordMainIntegrand_one_nonpos_le hp1 hn hpN
      (abs_le.mpr ⟨by linarith [hΦ.1], by linarith [hΦ.2]⟩) hδ).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr huv)])

private lemma norm_sum_coprimeResidues_fareyArc_chord_le {p n : ℕ}
    (hp1 : 1 ≤ p) (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n) {δ : ℝ} (hδ : δ ≤ 0)
    {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B) (hfull : ‖∑ h ∈ coprimeResidues p, f h‖ ≤ B)
    (hL : ∀ ℓ : ℕ, ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        fareyLeftDenom (h : ℤ) p (Nat.sqrt n) + p ≤ ℓ), f h‖ ≤ 2 * B)
    (hR : ∀ ℓ : ℕ, ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        fareyRightDenom (h : ℤ) p (Nat.sqrt n) + p ≤ ℓ), f h‖ ≤ 2 * B) :
    ‖∑ h ∈ coprimeResidues p, f h *
        ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), chordMainIntegrand 1 p n δ Φ‖ ≤
      10 * Real.exp (2 * Real.pi) * Real.exp (Real.pi * δ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) * B := by
  set N : ℕ := Nat.sqrt n; have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcont := continuous_chordMainIntegrand 1 p n hp1 hn δ
  set M_pt : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (2 * Real.pi) *
    Real.exp (Real.pi * δ)
  have hM_pt_nn : 0 ≤ M_pt := by dsimp [M_pt]; positivity
  set c0 : ℝ := 1 / ((p : ℝ) * ((N : ℝ) + (p : ℝ)))
  have hc0_nn : 0 ≤ c0 := by dsimp [c0]; positivity
  let IC : ℂ := ∫ Φ in (-c0)..c0, chordMainIntegrand 1 p n δ Φ
  let IL : ℕ → ℂ := fun ℓ ↦
    ∫ Φ in (-(1 / ((p : ℝ) * (ℓ : ℝ))))..(-(1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)))),
      chordMainIntegrand 1 p n δ Φ
  let IR : ℕ → ℂ := fun ℓ ↦
    ∫ Φ in (1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)))..(1 / ((p : ℝ) * (ℓ : ℝ))),
      chordMainIntegrand 1 p n δ Φ
  have hIC_bd : ‖IC‖ ≤ M_pt * (2 / ((p : ℝ) * Real.sqrt (n : ℝ))) := by
    have hc0_le : c0 ≤ 1 / ((p : ℝ) * ((N : ℝ) + 1)) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_left hp1 N) hp_pos.le)
    have hsq_le : Real.sqrt (n : ℝ) ≤ (N : ℝ) + (p : ℝ) := by
      have hlt : (n : ℝ) < ((N : ℝ) + 1) ^ 2 := by
        exact_mod_cast (by simpa [Nat.succ_eq_add_one, sq] using Nat.lt_succ_sqrt n :
          n < (N + 1) ^ 2)
      have h1 := Real.sqrt_le_iff.mpr ⟨by positivity, hlt.le⟩
      have hpR : (1 : ℝ) ≤ (p : ℝ) := mod_cast hp1; linarith
    have hc0_sq : c0 ≤ 1 / ((p : ℝ) * Real.sqrt (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq_le hp_pos.le)
    exact (norm_integral_chord_subinterval_le hp1 hn hpN hδ (by linarith) (by linarith)
      hc0_le).trans (mul_le_mul_of_nonneg_left
        (by linarith [show 2 * (1 / ((p : ℝ) * Real.sqrt (n : ℝ))) =
          2 / ((p : ℝ) * Real.sqrt (n : ℝ)) by ring]) hM_pt_nn)
  have hseg_bd : ∀ ℓ ∈ Finset.Ico (N + 1) (N + p),
      ‖IL ℓ‖ ≤ M_pt * (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) ∧
      ‖IR ℓ‖ ≤ M_pt * (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) := fun ℓ hℓ ↦ by
    have hℓ_ge : N + 1 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1; have hℓ1 : 1 ≤ ℓ := by omega
    have h2 : 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)) ≤ 1 / ((p : ℝ) * (ℓ : ℝ)) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ ℓ) hp_pos.le)
    have h1 : 1 / ((p : ℝ) * (ℓ : ℝ)) ≤ 1 / ((p : ℝ) * ((N : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ_ge) hp_pos.le)
    have h3 : 0 ≤ 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)) := by positivity
    have h4 : 0 ≤ 1 / ((p : ℝ) * ((N : ℝ) + 1)) := by positivity
    exact ⟨(norm_integral_chord_subinterval_le hp1 hn hpN hδ (by linarith) (by linarith)
        (by linarith)).trans_eq (by ring),
      norm_integral_chord_subinterval_le hp1 hn hpN hδ h2 (by linarith) h1⟩
  set zC : ℂ := (∑ h ∈ coprimeResidues p, f h) * IC
  set zL : ℂ := ∑ ℓ ∈ Finset.Ico (N + 1) (N + p),
    (∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦ fareyLeftDenom (h : ℤ) p N + p ≤ ℓ), f h) * IL ℓ
  set zR : ℂ := ∑ ℓ ∈ Finset.Ico (N + 1) (N + p),
    (∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦ fareyRightDenom (h : ℤ) p N + p ≤ ℓ), f h) * IR ℓ
  have hsplit_sum :
      (∑ h ∈ coprimeResidues p, f h *
          ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), chordMainIntegrand 1 p n δ Φ) =
        zC + zL + zR := by
    have hsub : ∀ d : ℕ, N + 1 ≤ d → d ≤ N + p →
        Finset.Ico d (N + p) = (Finset.Ico (N + 1) (N + p)).filter (fun ℓ ↦ d ≤ ℓ) :=
      fun d _ _ ↦ by ext ℓ; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
    have hterm : ∀ h ∈ coprimeResidues p,
        f h * (∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), chordMainIntegrand 1 p n δ Φ) =
          f h * IC + (∑ ℓ ∈ Finset.Ico (N + 1) (N + p),
              if fareyLeftDenom (h : ℤ) p N + p ≤ ℓ then f h * IL ℓ else 0) +
            (∑ ℓ ∈ Finset.Ico (N + 1) (N + p),
              if fareyRightDenom (h : ℤ) p N + p ≤ ℓ then f h * IR ℓ else 0) := fun h _ ↦ by
      have hL_ge := lt_fareyLeftDenom_add (h : ℤ) (N := N) hp1
      have hL_le := Nat.add_le_add_right (fareyLeftDenom_le (h : ℤ) p N) p
      have hR_ge := lt_fareyRightDenom_add (h : ℤ) (N := N) hp1
      have hR_le := Nat.add_le_add_right (fareyRightDenom_le (h : ℤ) p N) p
      have hL_int := integral_neg_inv_mul_eq_sum_Ico (g := chordMainIntegrand 1 p n δ) hp1
        (by omega : 1 ≤ fareyLeftDenom (h : ℤ) p N + p) hL_le (hcont.intervalIntegrable _ _)
      have hR_int := integral_inv_mul_eq_sum_Ico (g := chordMainIntegrand 1 p n δ) hp1
        (by omega : 1 ≤ fareyRightDenom (h : ℤ) p N + p) hR_le (hcont.intervalIntegrable _ _)
      push_cast at hL_int hR_int
      rw [integral_neg_pos_split _ hcont (fareyArcL p h n) (fareyArcR p h n) c0, mul_add, mul_add]
      congr 1
      · congr 1; dsimp only [fareyArcL, c0]
        rw [hL_int, hsub _ hL_ge hL_le, Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by dsimp only [IL]; simp [Nat.cast_add]
      · dsimp only [fareyArcR, c0]
        rw [hR_int, hsub _ hR_ge hR_le, Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by dsimp only [IR]; simp [Nat.cast_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul]; congr 1
    · congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [← Finset.sum_filter, Finset.sum_mul]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [← Finset.sum_filter, Finset.sum_mul]
  have hside_bd : ∀ {I : ℕ → ℂ} {P : ℕ → ℕ → Prop} [∀ ℓ, DecidablePred (P ℓ)],
      (∀ ℓ ∈ Finset.Ico (N + 1) (N + p),
        ‖I ℓ‖ ≤ M_pt * (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ)))) →
      (∀ ℓ : ℕ, ‖∑ h ∈ (coprimeResidues p).filter (P ℓ), f h‖ ≤ 2 * B) →
      ‖∑ ℓ ∈ Finset.Ico (N + 1) (N + p), (∑ h ∈ (coprimeResidues p).filter (P ℓ), f h) * I ℓ‖ ≤
        4 * B * M_pt / ((p : ℝ) * Real.sqrt (n : ℝ)) := fun {I P _} hI hP ↦ by
    have h1 : ‖∑ ℓ ∈ Finset.Ico (N + 1) (N + p),
          (∑ h ∈ (coprimeResidues p).filter (P ℓ), f h) * I ℓ‖ ≤
        (2 * B * M_pt) * ∑ ℓ ∈ Finset.Ico (N + 1) (N + p),
          (1 / ((p : ℝ) * (ℓ : ℝ)) - 1 / ((p : ℝ) * ((ℓ + 1 : ℕ) : ℝ))) := by
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦ by
        rw [norm_mul]; exact (mul_le_mul (hP ℓ) (hI ℓ hℓ) (norm_nonneg _) (by positivity)).trans_eq
          (by ring))
    exact (h1.trans (mul_le_mul_of_nonneg_left (sum_Ico_sub_inv_mul_le hp1 hn)
      (by positivity))).trans_eq (by ring)
  have hzC : ‖zC‖ ≤ 2 * B * M_pt / ((p : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [show zC = (∑ h ∈ coprimeResidues p, f h) * IC from rfl, norm_mul]
    exact (mul_le_mul hfull hIC_bd (norm_nonneg _) hB).trans_eq (by ring)
  have hzL : ‖zL‖ ≤ 4 * B * M_pt / ((p : ℝ) * Real.sqrt (n : ℝ)) :=
    hside_bd (fun ℓ hℓ ↦ (hseg_bd ℓ hℓ).1) hL
  have hzR : ‖zR‖ ≤ 4 * B * M_pt / ((p : ℝ) * Real.sqrt (n : ℝ)) :=
    hside_bd (fun ℓ hℓ ↦ (hseg_bd ℓ hℓ).2) hR
  have hsimp_rhs : 10 * B * M_pt / ((p : ℝ) * Real.sqrt (n : ℝ)) =
      10 * Real.exp (2 * Real.pi) * Real.exp (Real.pi * δ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) * B := by
    dsimp only [M_pt]; rw [Real.sqrt_eq_rpow]
    have hp_pow : (p : ℝ) ^ (-(1 / 2 : ℝ)) / (p : ℝ) = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]; congr 1; norm_num
    have hn_ne : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have h1 : 10 * B * ((p : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (2 * Real.pi) *
          Real.exp (Real.pi * δ)) / ((p : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) =
        10 * Real.exp (2 * Real.pi) * Real.exp (Real.pi * δ) * ((p : ℝ) ^ (-(1 / 2 : ℝ)) / (p : ℝ))
          * B * ((n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
    rw [h1, hp_pow, div_self hn_ne, mul_one]
  rw [hsplit_sum]
  exact (((norm_add_le (zC + zL) zR).trans (add_le_add ((norm_add_le zC zL).trans
    (add_le_add hzC hzL)) hzR)).trans_eq (by ring)).trans_eq hsimp_rhs

private lemma norm_sum_coprimeResidues_integral_tsum_le {ι : Type*} [Countable ι]
    {p n : ℕ} (hp1 : 1 ≤ p) (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n)
    {coeff : ι → ℂ} {δ : ι → ℝ} {kern : ι → ℕ → ℂ} {F : ℕ → ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hδ : ∀ i, δ i ≤ 0) (hsum : Summable fun i ↦ ‖coeff i‖ * Real.exp (Real.pi * δ i))
    (hkern_bd : ∀ h ∈ coprimeResidues p, ∃ Kh ≥ (0 : ℝ), ∀ i, ‖kern i h‖ ≤ Kh)
    (hfull : ∀ i, ‖∑ h ∈ coprimeResidues p, kern i h‖ ≤ B)
    (hL : ∀ i ℓ, ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        fareyLeftDenom (h : ℤ) p (Nat.sqrt n) + p ≤ ℓ), kern i h‖ ≤ 2 * B)
    (hR : ∀ i ℓ, ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        fareyRightDenom (h : ℤ) p (Nat.sqrt n) + p ≤ ℓ), kern i h‖ ≤ 2 * B)
    (hF : ∀ h ∈ coprimeResidues p, ∀ Φ : ℝ, |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)) →
      HasSum (fun i ↦ coeff i * kern i h * chordMainIntegrand 1 p n (δ i) Φ) (F h Φ)) :
    (∀ h ∈ coprimeResidues p,
      IntervalIntegrable (F h) volume (-fareyArcL p h n) (fareyArcR p h n)) ∧
    ‖∑ h ∈ coprimeResidues p, ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), F h Φ‖ ≤
      10 * Real.exp (2 * Real.pi) * (p : ℝ) ^ (-(3 / 2 : ℝ)) * B *
        ∑' i, ‖coeff i‖ * Real.exp (Real.pi * δ i) := by
  let termH : ℕ → ι → ℂ := fun h i ↦ coeff i * kern i h *
    ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), chordMainIntegrand 1 p n (δ i) Φ
  have hterm_h : ∀ h ∈ coprimeResidues p,
      IntervalIntegrable (F h) volume (-fareyArcL p h n) (fareyArcR p h n) ∧
      (∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), F h Φ) = ∑' i, termH h i ∧
      Summable (termH h) := fun h hh ↦ by
    obtain ⟨Kh, hKh, hKbd⟩ := hkern_bd h hh
    have hab : -fareyArcL p h n ≤ fareyArcR p h n := by
      have : 0 ≤ fareyArcL p h n := by dsimp [fareyArcL]; positivity
      have : 0 ≤ fareyArcR p h n := by dsimp [fareyArcR]; positivity
      linarith
    let K : TopologicalSpace.Compacts ℝ :=
      ⟨Set.uIcc (-fareyArcL p h n) (fareyArcR p h n), isCompact_uIcc⟩
    let f : ι → C(ℝ, ℂ) := fun i ↦
      ⟨fun Φ ↦ coeff i * kern i h * chordMainIntegrand 1 p n (δ i) Φ,
        continuous_const.mul (continuous_chordMainIntegrand 1 p n hp1 hn (δ i))⟩
    have hf_sum : Summable fun i : ι ↦ ‖(f i).restrict K‖ := by
      refine (hsum.mul_left (Kh * (p : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (2 * Real.pi))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦
          (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
      have hx : x.1 ∈ Set.Icc (-fareyArcL p h n) (fareyArcR p h n) := by
        simpa [K, Set.uIcc_of_le hab] using x.2
      change ‖coeff i * kern i h * chordMainIntegrand 1 p n (δ i) x.1‖ ≤ _
      rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hKbd i) (norm_nonneg _))
        (norm_chordMainIntegrand_one_nonpos_le hp1 hn hpN (fareyArc_mem_bound hp1 hx) (hδ i))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hint_F : IntervalIntegrable (F h) volume (-fareyArcL p h n) (fareyArcR p h n) := by
      let g : C(K, ℂ) := ∑' i : ι, (f i).restrict K
      have hg_cont : ContinuousOn (fun Φ : ℝ ↦ ∑' i : ι, f i Φ)
          (Set.uIcc (-fareyArcL p h n) (fareyArcR p h n)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact g.continuous.congr fun x ↦ (ContinuousMap.tsum_apply hf_sum.of_norm x).symm
      exact hg_cont.intervalIntegrable.congr fun Φ hΦ ↦
        (hF h hh Φ (fareyArc_mem_bound hp1 (by
          simpa [Set.uIcc_of_le hab] using Set.uIoc_subset_uIcc hΦ))).tsum_eq
    have hhs := intervalIntegral.hasSum_intervalIntegral_of_summable_norm
      (a := -fareyArcL p h n) (b := fareyArcR p h n) hf_sum
    have hcongr : (∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), F h Φ) =
        ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), ∑' i, f i Φ :=
      intervalIntegral.integral_congr fun Φ hΦ ↦
        (hF h hh Φ (fareyArc_mem_bound hp1 (by simpa [Set.uIcc_of_le hab] using hΦ))).tsum_eq.symm
    have hhs' : HasSum (termH h) (∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), F h Φ) := by
      rw [hcongr]; exact hhs.congr_fun fun i ↦ (intervalIntegral.integral_const_mul _ _).symm
    exact ⟨hint_F, hhs'.tsum_eq.symm, hhs'.summable⟩
  refine ⟨fun h hh ↦ (hterm_h h hh).1, ?_⟩
  let G : ι → ℂ := fun i ↦ coeff i * ∑ h ∈ coprimeResidues p, kern i h *
    ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), chordMainIntegrand 1 p n (δ i) Φ
  have hswap : (∑ h ∈ coprimeResidues p, ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), F h Φ) =
      ∑' i, G i := by
    rw [Finset.sum_congr rfl fun h hh ↦ (hterm_h h hh).2.1,
      ← Summable.tsum_finsetSum (fun h hh ↦ (hterm_h h hh).2.2)]
    exact tsum_congr fun i ↦ by
      dsimp only [termH, G]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by ring
  have hG_bd : ∀ i, ‖G i‖ ≤ (10 * Real.exp (2 * Real.pi) * (p : ℝ) ^ (-(3 / 2 : ℝ)) * B) *
      (‖coeff i‖ * Real.exp (Real.pi * δ i)) := fun i ↦ by
    dsimp only [G]; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_sum_coprimeResidues_fareyArc_chord_le hp1 hn hpN
      (hδ i) hB (hfull i) (hL i) (hR i)) (norm_nonneg _)).trans_eq (by ring)
  have hdom := hsum.mul_left (10 * Real.exp (2 * Real.pi) * (p : ℝ) ^ (-(3 / 2 : ℝ)) * B)
  have hsn : Summable fun i ↦ ‖G i‖ := hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hG_bd
  rw [hswap]
  exact ((norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum hG_bd hsn hdom)).trans_eq
    tsum_mul_left

private lemma rpow_neg_one_divisor_finish {n : ℕ} {ε A X : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hA : 0 ≤ A)
    (hX : X ≤ A * ∑ p ∈ Finset.Icc 1 (Nat.sqrt n),
      Real.sqrt (Nat.gcd (24 * (n : ℤ) - (1 : ℤ)).natAbs p) * (p : ℝ) ^ (-1 + ε / 2)) :
    X ≤ A * ((1 + 2 / ε) * Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2)) *
      (n : ℝ) ^ ε := by
  set N : ℕ := Nat.sqrt n; set M : ℕ := (24 * (n : ℤ) - (1 : ℤ)).natAbs
  have hN1 : 1 ≤ N := Nat.sqrt_pos.mpr hn; have hN1R : (1 : ℝ) ≤ (N : ℝ) := mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hr_pos : 0 < ε / 2 := half_pos hε
  have hdiv := sum_Icc_gcd_sqrt_mul_rpow_neg_one_le hM1 hN1 hr_pos
  have hlog_le : 1 + Real.log (N : ℝ) ≤ (1 + 2 / ε) * (N : ℝ) ^ (ε / 2) := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (ε / 2))
    rw [Real.log_rpow hN_pos] at hlog
    have h2 := mul_le_mul_of_nonneg_left
      (show (ε / 2) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (ε / 2) by linarith) (by positivity : 0 ≤ 2 / ε)
    have : (2 / ε) * ((ε / 2) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by field_simp [hε.ne']
    linarith [Real.one_le_rpow hN1R hr_pos.le]
  have hM_le : (M : ℝ) ^ (ε / 2) ≤ (24 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show M ≤ 24 * n by dsimp [M]; omega))
      hr_pos.le).trans_eq (Real.mul_rpow (by norm_num) hn_pos.le)
  have hN_le : (N : ℝ) ^ ε ≤ (n : ℝ) ^ (ε / 2) := by
    have hsq : (N : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le
        (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : N ^ 2 ≤ n))
    exact (Real.rpow_le_rpow (by positivity) hsq hε.le).trans_eq
      (by rw [← Real.rpow_mul hn_pos.le]; congr 1; ring)
  have hN2 : (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) = (N : ℝ) ^ ε := by
    rw [← Real.rpow_add hN_pos, add_halves]
  have hn2 : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hn_pos, add_halves]
  have hprod : (1 + Real.log (N : ℝ)) * (M : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) ≤
      (1 + 2 / ε) * (24 : ℝ) ^ (ε / 2) * (n : ℝ) ^ ε :=
    calc
      (1 + Real.log (N : ℝ)) * (M : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)
        ≤ ((1 + 2 / ε) * (N : ℝ) ^ (ε / 2)) * (M : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by gcongr
      _ = (1 + 2 / ε) * (M : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε := by rw [← hN2]; ring
      _ ≤ (1 + 2 / ε) * ((24 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ (ε / 2) := by gcongr
      _ = (1 + 2 / ε) * (24 : ℝ) ^ (ε / 2) * (n : ℝ) ^ ε := by rw [← hn2]; ring
  have hdiv_pos := Nat.divisorRpowBoundConst_pos hr_pos
  have h1 : X ≤ A * Nat.divisorRpowBoundConst (ε / 2) *
      ((1 + Real.log (N : ℝ)) * (M : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) := by
    linarith [hX.trans (mul_le_mul_of_nonneg_left hdiv hA)]
  exact (h1.trans (mul_le_mul_of_nonneg_left hprod (mul_nonneg hA hdiv_pos.le))).trans_eq (by ring)

private lemma norm_sum_filter_Icc_le_mul {N : ℕ} (P : ℕ → Prop) [DecidablePred P]
    {g : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A) {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hp : ∀ p ∈ (Finset.Icc 1 N).filter P, ‖g p‖ ≤ A * w p) :
    ‖∑ p ∈ (Finset.Icc 1 N).filter P, g p‖ ≤ A * ∑ p ∈ Finset.Icc 1 N, w p :=
  ((norm_sum_le _ _).trans ((Finset.sum_le_sum hp).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ ↦ mul_nonneg hA (hw p))))).trans_eq (by rw [← Finset.mul_sum])

private lemma filter_modNegInv_full_eq {p : ℕ} (hp : 1 ≤ p) (D : ℤ) :
    (coprimeResidues p).filter (fun h : ℕ ↦ (0 : ℤ) ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧
        (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ (p : ℤ) - 1) = coprimeResidues p := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  exact Finset.filter_true_of_mem fun h _ ↦
    ⟨Int.emod_nonneg _ hpZ.ne', by have := Int.emod_lt_of_pos (D * modNegInv (h : ℤ) p) hpZ; omega⟩

/-! ### 2. Unconditional $O(n^\varepsilon)$ Bound on `crankS2` (`1 ≤ k ≤ 12`) -/

private def HasSumBSalieBound (C₂ ε : ℝ) (c : ℕ) : Prop :=
  ∀ (k : ℕ) (a n m : ℤ) (p : ℕ), 1 ≤ p → c ∣ p → ∀ (D σ₁ σ₂ : ℤ),
    ‖(-1 : ℂ) ^ (a * (p : ℤ) + 1) * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
        ∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
            σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧ (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂),
          (dedekindOmega (h : ℤ) p ^ k /
              (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
            Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
              (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
      C₂ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε)

private lemma norm_sum_filter_sigmaOnePrefactor_shift_le {C₂ ε : ℝ} {c : ℕ}
    (hsalie : HasSumBSalieBound C₂ ε c) {k a p n : ℕ} (hp1 : 1 ≤ p) (hcp : c ∣ p)
    (m D σ₁ σ₂ : ℤ) :
    ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧ (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂),
        sigmaOnePrefactor k a c p h n *
          Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
            ((m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
      C₂ * Real.sqrt (Nat.gcd (24 * (n : ℤ) - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε) := by
  let S := (coprimeResidues p).filter (fun h : ℕ ↦
    σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧ (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂)
  have hrew : (∑ h ∈ S, sigmaOnePrefactor k a c p h n *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))) =
      Complex.I * ((-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + 1) *
        (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
        ∑ h ∈ S, (dedekindOmega (h : ℤ) p ^ k /
              (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
            Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
              (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [sigmaOnePrefactor_def]; simp only [Int.cast_natCast]
    have hexp : Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * ((-(n : ℂ)) * (h : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * ((m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((-(n : ℂ)) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination (Complex.I * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
      (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + 1) * (dedekindOmega (h : ℤ) p ^ k /
        (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
      Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
        (modNegInv (h : ℤ) p : ℂ) / (c : ℂ))) * hexp
  rw [hrew, norm_mul, Complex.norm_I, one_mul]; exact hsalie k (a : ℤ) (n : ℤ) m p hp1 hcp D σ₁ σ₂

private lemma lt_natAbs_of_not_mem_Icc {r : ℕ} {m : ℤ}
    (hm : m ∉ Finset.Icc (-(r : ℤ)) (r : ℤ)) : r < m.natAbs := by
  rw [Finset.mem_Icc] at hm
  rcases le_or_gt 0 m with hm0 | hm0
  · have : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm0; omega
  · have : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm0.le; omega

/-- Unconditional $O(n^\varepsilon)$ bound on `crankS2` for all `1 ≤ k ≤ 12`
(`main.tex:574–645`). -/
theorem norm_crankS2_le_rpow {k a c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ‖crankS2 k a c n‖ ≤ C * (n : ℝ) ^ ε := by
  have hc : 0 < c := hodd.pos
  by_cases hk2 : 2 ≤ k
  · have hc3 : 3 ≤ c := by obtain ⟨m, rfl⟩ := hodd; omega
    have hlog_pos : 0 < 1 + Real.log (((c : ℝ) - 1) / 2) := by
      have hcR : (3 : ℝ) ≤ (c : ℝ) := mod_cast hc3
      linarith [Real.log_nonneg (by linarith : 1 ≤ ((c : ℝ) - 1) / 2)]
    have hden_pos := mul_pos Real.pi_pos one_sub_pi_sq_div_24_pos
    have hc1_nn := constC1_nonneg k; have hc2_nn := constC2_nonneg
    set Ck : ℝ := constC1 k + 2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) * (1 + constC1 k) * constC2
    let C : ℝ := (2 : ℝ) ^ (((k : ℝ) + 6) / 4) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
      (Ck + 1) * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24))
    refine ⟨C, by dsimp [C, Ck]; positivity, fun n hn ↦ ?_⟩
    have hexp_le : (n : ℝ) ^ ((2 - (k : ℝ)) / 4) ≤ (n : ℝ) ^ ε := by
      have hkR : (2 : ℝ) ≤ (k : ℝ) := mod_cast hk2
      exact Real.rpow_le_rpow_of_exponent_le (mod_cast hn) (by linarith)
    refine (norm_crankS2_le hk2 hk12 hodd ha0 hac hcop hn).trans ?_
    rw [explicitErrT4_def, show (2 : ℝ) ^ (((k : ℝ) + 6) / 4) *
        Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) * Ck *
        (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) =
      ((2 : ℝ) ^ (((k : ℝ) + 6) / 4) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) * Ck *
        (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24))) *
        (n : ℝ) ^ ((2 - (k : ℝ)) / 4) by ring]
    gcongr; dsimp only [C]; gcongr; linarith
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    obtain ⟨C₂, hC₂, hsalie⟩ := norm_incomplete_sumB_kernel_le (half_pos hε) hodd
    have hdiv_pos := Nat.divisorRpowBoundConst_pos (half_pos hε); have hc1_5_nn := constC1_nonneg 5
    let S_coeff : ℝ := Real.exp (Real.pi / 24) * constC1 5 + 1
    let A : ℝ := 10 * Real.exp (2 * Real.pi) * C₂ * S_coeff
    have hA_pos : 0 < A := by dsimp [A, S_coeff]; positivity
    let C : ℝ := A * ((1 + 2 / ε) * Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2))
    refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
    set N : ℕ := Nat.sqrt n; set M : ℕ := (24 * (n : ℤ) - (1 : ℤ)).natAbs
    have hp_bd : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
        ‖∑ h ∈ coprimeResidues p, sigmaOnePrefactor 1 a c p h n *
            ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n),
              chordMainIntegrand 1 p n (((1 : ℕ) : ℝ) / 24) Φ *
                (kCrankGenSeries 1 (Complex.exp (2 * Real.pi * Complex.I *
                    ((a : ℂ) * (modNegInv (h : ℤ) p : ℂ) / (c : ℂ))))
                  (Complex.exp (2 * Real.pi * Complex.I *
                    tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))) - 1)‖ ≤
          A * (Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (-1 + ε / 2)) := fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp; rcases hp with ⟨⟨hp1, hpN⟩, hcp⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
      let coeff : ℕ × ℤ → ℂ := fun rm ↦ (kCrankCount 1 rm.2 (rm.1 + 1) : ℂ)
      let δ : ℕ × ℤ → ℝ := fun rm ↦ (1 : ℝ) / 24 - ((rm.1 + 1 : ℕ) : ℝ)
      let shiftM : ℕ × ℤ → ℤ := fun rm ↦ ((p / c : ℕ) : ℤ) * (a : ℤ) * rm.2 + ((rm.1 + 1 : ℕ) : ℤ)
      let kern : ℕ × ℤ → ℕ → ℂ := fun rm h ↦ sigmaOnePrefactor 1 a c p h n *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((shiftM rm : ℂ) * (modNegInv (h : ℤ) p : ℂ)))
      let F : ℕ → ℝ → ℂ := fun h Φ ↦ sigmaOnePrefactor 1 a c p h n *
        (chordMainIntegrand 1 p n (((1 : ℕ) : ℝ) / 24) Φ *
          (kCrankGenSeries 1 (Complex.exp (2 * Real.pi * Complex.I *
              ((a : ℂ) * (modNegInv (h : ℤ) p : ℂ) / (c : ℂ))))
            (Complex.exp (2 * Real.pi * Complex.I *
              tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))) - 1))
      have hδ_le : ∀ rm : ℕ × ℤ, δ rm ≤ 0 := fun rm ↦ by dsimp only [δ]; push_cast; linarith
      have houter_le : ∀ r : ℕ, (∑' m : ℤ, ‖coeff (r, m)‖ * Real.exp (Real.pi * δ (r, m))) ≤
          Real.exp (Real.pi / 24) *
            ((coloredPartitionCount 5 (r + 1) : ℝ) * Real.exp (-Real.pi * ((r : ℝ) + 1))) :=
        fun r ↦ by
          rw [tsum_eq_sum (s := Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ))]
          · have hsum_abs : (∑ m ∈ Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ),
                (|kCrankCount 1 m (r + 1)| : ℝ)) ≤ (coloredPartitionCount 5 (r + 1) : ℝ) := by
              exact_mod_cast sum_Icc_abs_kCrankCount_le 1 (r + 1)
            have hexp : Real.exp (Real.pi * ((1 : ℝ) / 24 - ((r + 1 : ℕ) : ℝ))) =
                Real.exp (Real.pi / 24) * Real.exp (-Real.pi * ((r : ℝ) + 1)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            have hrew : (∑ m ∈ Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ),
                ‖coeff (r, m)‖ * Real.exp (Real.pi * δ (r, m))) =
                (∑ m ∈ Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ),
                  (|kCrankCount 1 m (r + 1)| : ℝ)) *
                  Real.exp (Real.pi * ((1 : ℝ) / 24 - ((r + 1 : ℕ) : ℝ))) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by
                dsimp only [coeff, δ]; rw [Complex.norm_intCast]
            rw [hrew, hexp]
            exact (mul_le_mul_of_nonneg_right hsum_abs (by positivity)).trans_eq (by ring)
          · intro m hm; dsimp only [coeff]
            simp [kCrankCount_eq_zero_of_lt_natAbs (lt_natAbs_of_not_mem_Icc hm)]
      have hrow_sum : ∀ r : ℕ,
          Summable fun m : ℤ ↦ ‖coeff (r, m)‖ * Real.exp (Real.pi * δ (r, m)) := fun r ↦
        summable_of_ne_finset_zero (s := Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ))
          fun m hm ↦ by
            dsimp only [coeff]
            simp [kCrankCount_eq_zero_of_lt_natAbs (lt_natAbs_of_not_mem_Icc hm)]
      have houter_sum : Summable fun r : ℕ ↦
          ∑' m : ℤ, ‖coeff (r, m)‖ * Real.exp (Real.pi * δ (r, m)) :=
        ((summable_constC1 5).mul_left (Real.exp (Real.pi / 24))).of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) houter_le
      have hsum : Summable fun rm : ℕ × ℤ ↦ ‖coeff rm‖ * Real.exp (Real.pi * δ rm) :=
        (summable_prod_of_nonneg fun _ ↦ by positivity).mpr ⟨hrow_sum, houter_sum⟩
      have htsum_le : (∑' rm : ℕ × ℤ, ‖coeff rm‖ * Real.exp (Real.pi * δ rm)) ≤ S_coeff := by
        rw [hsum.tsum_prod' hrow_sum]
        refine (Summable.tsum_le_tsum houter_le houter_sum ((summable_constC1 5).mul_left _)).trans
          (by rw [tsum_mul_left, ← constC1_def]; dsimp [S_coeff]; linarith)
      have hkern_bd : ∀ h ∈ coprimeResidues p, ∃ Kh ≥ (0 : ℝ), ∀ rm : ℕ × ℤ, ‖kern rm h‖ ≤ Kh :=
        fun h _ ↦ ⟨‖sigmaOnePrefactor 1 a c p h n‖, norm_nonneg _, fun rm ↦ by
          dsimp only [kern]
          rw [norm_mul, show 2 * Real.pi * Complex.I / (p : ℂ) *
              ((shiftM rm : ℂ) * (modNegInv (h : ℤ) p : ℂ)) =
              (((2 * Real.pi / (p : ℝ) *
                ((shiftM rm : ℝ) * (modNegInv (h : ℤ) p : ℝ)) : ℝ) : ℂ)) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]⟩
      set B₀ : ℝ := C₂ * Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (1 / 2 + ε / 2)
      have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
      have hfull : ∀ rm : ℕ × ℤ, ‖∑ h ∈ coprimeResidues p, kern rm h‖ ≤ B₀ := fun rm ↦ by
        simpa only [filter_modNegInv_full_eq hp1, Nat.cast_one] using
          norm_sum_filter_sigmaOnePrefactor_shift_le (k := 1) (a := a) (n := n)
            hsalie hp1 hcp (shiftM rm) 1 0 ((p : ℤ) - 1)
      have hL : ∀ (rm : ℕ × ℤ) (ℓ : ℕ), ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          fareyLeftDenom (h : ℤ) p N + p ≤ ℓ), kern rm h‖ ≤ 2 * B₀ := fun rm ℓ ↦
        salie_filter_fareyLeft_le_sum_le hB₀_nn fun σ₁ σ₂ ↦ by
          simpa only [Nat.cast_one] using norm_sum_filter_sigmaOnePrefactor_shift_le
            (k := 1) (a := a) (n := n) hsalie hp1 hcp (shiftM rm) (-1) σ₁ σ₂
      have hR : ∀ (rm : ℕ × ℤ) (ℓ : ℕ), ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          fareyRightDenom (h : ℤ) p N + p ≤ ℓ), kern rm h‖ ≤ 2 * B₀ := fun rm ℓ ↦
        salie_filter_fareyRight_le_sum_le hB₀_nn fun σ₁ σ₂ ↦ by
          simpa only [Nat.cast_one] using norm_sum_filter_sigmaOnePrefactor_shift_le
            (k := 1) (a := a) (n := n) hsalie hp1 hcp (shiftM rm) 1 σ₁ σ₂
      have hF_hs : ∀ h ∈ coprimeResidues p, ∀ Φ : ℝ, |Φ| ≤ 1 / ((p : ℝ) * ((N : ℝ) + 1)) →
          HasSum (fun rm : ℕ × ℤ ↦ coeff rm * kern rm h * chordMainIntegrand 1 p n (δ rm) Φ)
            (F h Φ) := fun h hh Φ hΦ_bd ↦ by
        set h' : ℤ := modNegInv (h : ℤ) p; set z : ℂ := chordZ p n Φ
        set q₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z)
        have hzC : z ≠ 0 := chordZ_ne_zero hp1 hn Φ
        have hq1_lt : ‖q₁‖ < 1 := lt_of_le_of_lt (by
          dsimp only [q₁]; rw [tauTwo_def]; exact norm_q1_le_exp_neg_pi h' hp1 hn hpN hΦ_bd)
          (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
        have hhs_shift : HasSum (fun r : ℕ ↦
            kCrankRootCoeff 1 ((a : ℝ) * (h' : ℝ) / (c : ℝ)) (r + 1) * q₁ ^ (r + 1))
            (kCrankGenSeries 1 (Complex.exp (2 * Real.pi * Complex.I *
              ((a : ℂ) * (h' : ℂ) / (c : ℂ)))) q₁ - 1) := by
          simpa [Finset.sum_range_one, Complex.ofReal_div, Complex.ofReal_mul,
            Complex.ofReal_natCast, Complex.ofReal_intCast] using (hasSum_nat_add_iff' 1).mpr
              (hasSum_kCrankRootCoeff_mul_pow 1 ((a : ℝ) * (h' : ℝ) / (c : ℝ)) hq1_lt)
        have hhs_F := (hhs_shift.mul_left (chordMainIntegrand 1 p n (((1 : ℕ) : ℝ) / 24) Φ)
          ).mul_left (sigmaOnePrefactor 1 a c p h n)
        have hterm_eq : ∀ rm : ℕ × ℤ, coeff rm * kern rm h * chordMainIntegrand 1 p n (δ rm) Φ =
            sigmaOnePrefactor 1 a c p h n * (chordMainIntegrand 1 p n (((1 : ℕ) : ℝ) / 24) Φ *
              ((kCrankCount 1 rm.2 (rm.1 + 1) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
                (((a : ℝ) * (h' : ℝ) / (c : ℝ) : ℝ) : ℂ) * (rm.2 : ℂ)) * q₁ ^ (rm.1 + 1))) :=
          fun rm ↦ by
            dsimp only [coeff, kern, shiftM, δ, q₁, z, h']
            rw [chordMainIntegrand_def, chordMainIntegrand_def, tauTwo_def, ← Complex.exp_nat_mul]
            have hpc : ((p / c : ℕ) : ℂ) = (p : ℂ) / (c : ℂ) := by
              rw [eq_div_iff hcC]; exact_mod_cast Nat.div_mul_cancel hcp
            have hexp : Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                    (((((p / c : ℕ) : ℤ) * (a : ℤ) * rm.2 + ((rm.1 + 1 : ℕ) : ℤ) : ℤ) : ℂ) *
                      (modNegInv (h : ℤ) p : ℂ))) *
                  Complex.exp (2 * Real.pi / (p : ℂ) *
                    (chordZ p n Φ * ((n : ℂ) - ((1 : ℕ) : ℂ) / 24) +
                      ((((1 : ℝ) / 24 - ((rm.1 + 1 : ℕ) : ℝ) : ℝ) : ℂ)) / chordZ p n Φ)) =
                Complex.exp (2 * Real.pi / (p : ℂ) *
                    (chordZ p n Φ * ((n : ℂ) - ((1 : ℕ) : ℂ) / 24) +
                      ((((1 : ℕ) : ℝ) / 24 : ℝ) : ℂ) / chordZ p n Φ)) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    (((a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ) : ℝ) : ℂ) * (rm.2 : ℂ)) *
                  Complex.exp (((rm.1 + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I *
                    (((modNegInv (h : ℤ) p : ℂ) + Complex.I / chordZ p n Φ) / (p : ℂ)))) := by
              rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
              rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, hpc]
              push_cast; field_simp [hpC, hcC, hzC]; ring_nf; rw [Complex.I_sq]; ring
            linear_combination ((kCrankCount 1 rm.2 (rm.1 + 1) : ℂ) *
              sigmaOnePrefactor 1 a c p h n * chordZ p n Φ ^ (((1 : ℕ) : ℂ) / 2 - 1)) * hexp
        obtain ⟨Kh, hKh, hKbd⟩ := hkern_bd h hh
        have hsumm_rm : Summable fun rm : ℕ × ℤ ↦
            coeff rm * kern rm h * chordMainIntegrand 1 p n (δ rm) Φ := by
          refine Summable.of_norm ((hsum.mul_left (Kh * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
            (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (2 * Real.pi))).of_nonneg_of_le
            (fun _ ↦ norm_nonneg _) fun rm ↦ ?_)
          rw [norm_mul, norm_mul]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (hKbd rm) (norm_nonneg _))
            (norm_chordMainIntegrand_one_nonpos_le hp1 hn hpN hΦ_bd (hδ_le rm))
            (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have htsum_eq : (∑' rm : ℕ × ℤ, coeff rm * kern rm h * chordMainIntegrand 1 p n (δ rm) Φ) =
            F h Φ := by
          rw [hsumm_rm.tsum_prod' (fun r ↦ hsumm_rm.comp_injective fun _ _ heq ↦
            (Prod.mk.inj heq).2)]
          dsimp only [F]; rw [← hhs_F.tsum_eq]
          refine tsum_congr fun r ↦ ?_
          rw [tsum_eq_sum (s := Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ))]
          · simp_rw [hterm_eq]
            rw [kCrankRootCoeff_def, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          · intro m hm; dsimp only [coeff]
            simp [kCrankCount_eq_zero_of_lt_natAbs (lt_natAbs_of_not_mem_Icc hm)]
        exact htsum_eq ▸ hsumm_rm.hasSum
      rw [Finset.sum_congr rfl fun h _ ↦ (intervalIntegral.integral_const_mul _ _).symm]
      have hmain := (norm_sum_coprimeResidues_integral_tsum_le hp1 hn hpN hB₀_nn hδ_le hsum
        hkern_bd hfull hL hR hF_hs).2
      have hp_pow : (p : ℝ) ^ (-(3 / 2 : ℝ)) * (p : ℝ) ^ (1 / 2 + ε / 2) = (p : ℝ) ^ (-1 + ε / 2) :=
        by rw [← Real.rpow_add hp_pos]; congr 1; ring
      exact (hmain.trans (mul_le_mul_of_nonneg_left htsum_le (by positivity))).trans_eq
        (by rw [← hp_pow]; dsimp only [A, B₀]; ring)
    exact rpow_neg_one_divisor_finish hn hε hA_pos.le (by
      rw [crankS2_def]
      exact norm_sum_filter_Icc_le_mul (fun p ↦ c ∣ p) hA_pos.le (fun _ ↦ by positivity) hp_bd)

/-! ### 3. Unconditional $O(n^\varepsilon)$ Bound on `crankTerr` (`1 ≤ k ≤ 12`) -/

private noncomputable def sigmaTwoPre (a c p h n : ℕ) (Φ : ℝ) : ℂ :=
  let h' : ℤ := modNegInv (h : ℤ) p; let z : ℂ := chordZ p n Φ
  let l : ℤ := paramL (a : ℤ) p c; let c₁ : ℕ := reducedC1 p c; let p₁ : ℕ := reducedP1 p c
  2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
    (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + l) * dedekindOmega (h : ℤ) p ^ 1 *
    z ^ (((1 : ℕ) : ℂ) / 2 - 1) *
    Complex.exp (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - ((1 : ℕ) : ℂ) / 24))) *
    Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) -
      Real.pi * Complex.I * (a : ℂ) ^ 2 * (p₁ : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) +
      2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) -
      2 * Real.pi * Complex.I * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2)) * ((h' : ℂ) / (p : ℂ)) +
      2 * Real.pi / ((p : ℂ) * z) * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2) + ((1 : ℕ) : ℂ) / 24))

private noncomputable def terrPiece12 (a c p n : ℕ) (mFn : ℕ → ℤ) (δFn : ℕ → ℝ) (h : ℕ) (Φ : ℝ) :
    ℂ :=
  ∑' s : ℕ, sigmaTwoBranchKernel 1 a c p h n (mFn s) * chordMainIntegrand 1 p n (δFn s) Φ

private noncomputable def terrPiece34 (a c p n : ℕ) (s1 s2 α1 α2 : ℝ) (h : ℕ) (Φ : ℝ) : ℂ :=
  let h' : ℤ := modNegInv (h : ℤ) p; let τ₂ : ℂ := tauTwo h' p (chordZ p n Φ)
  let q₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ₂)
  let w : ℂ := Complex.exp ((s2 : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (α2 : ℂ) * τ₂)
  sigmaTwoPre a c p h n Φ * (((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ 1 - 1) *
    (Complex.exp ((s1 : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (α1 : ℂ) * τ₂) / (1 - w)))

private noncomputable def terrPiece56 (a c p n : ℕ) (triFn : ℕ → ℕ) (s1 s2 α1 α2 : ℝ)
    (h : ℕ) (Φ : ℝ) : ℂ :=
  let h' : ℤ := modNegInv (h : ℤ) p; let τ₂ : ℂ := tauTwo h' p (chordZ p n Φ)
  let q₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ₂)
  sigmaTwoPre a c p h n Φ * ((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ 1 *
    ∑' s : ℕ, (-1 : ℂ) ^ (s + 1) *
      Complex.exp ((s1 : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((triFn s : ℂ) + (α1 : ℂ)) * τ₂) /
      (1 - Complex.exp ((s2 : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((s : ℂ) + 1 + (α2 : ℂ)) * τ₂)))

private def HasDedekindSalieBound (C₁ ε : ℝ) : Prop :=
  ∀ (k : ℕ) (n m : ℤ) (p : ℕ), 1 ≤ p → ∀ (D σ₁ σ₂ : ℤ),
    ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧ (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂),
        dedekindOmega (h : ℤ) p ^ k * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
      C₁ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε)

private lemma norm_sum_filter_sigmaTwoBranchKernel_le {C₁ ε : ℝ}
    (hsalie : HasDedekindSalieBound C₁ ε) {k a c p n : ℕ} (hp1 : 1 ≤ p) (m D σ₁ σ₂ : ℤ) :
    ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧ (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂),
        sigmaTwoBranchKernel k a c p h n m‖ ≤
      2 * C₁ * Real.sqrt (Nat.gcd (24 * (n : ℤ) - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε) := by
  let S := (coprimeResidues p).filter (fun h : ℕ ↦
    σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧ (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂)
  have hrew : ∑ h ∈ S, sigmaTwoBranchKernel k a c p h n m =
      (2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
        (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + paramL (a : ℤ) p c)) *
        ∑ h ∈ S, dedekindOmega (h : ℤ) p ^ k * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by
      rw [sigmaTwoBranchKernel_def]; simp only [Int.cast_natCast]; ring
  have hpre : ‖2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
      (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + paramL (a : ℤ) p c)‖ ≤ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      norm_zpow, norm_neg, norm_one, one_zpow, mul_one]
    linarith [Real.abs_sin_le_one (Real.pi * (a : ℝ) / (c : ℝ))]
  rw [hrew, norm_mul]
  exact (mul_le_mul hpre (hsalie k (n : ℤ) m p hp1 D σ₁ σ₂) (norm_nonneg _) zero_le_two).trans_eq
    (by ring)

private lemma norm_sigmaTwoBranchKernel_le_two (k a c p h n : ℕ) (m : ℤ) :
    ‖sigmaTwoBranchKernel k a c p h n m‖ ≤ 2 := by
  rw [sigmaTwoBranchKernel_def, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, norm_zpow, norm_neg, norm_one, one_zpow, mul_one,
    norm_pow, norm_dedekindOmega, one_pow, mul_one, show 2 * Real.pi * Complex.I / (p : ℂ) *
      ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)) =
      (((2 * Real.pi / (p : ℝ) *
        ((-(n : ℝ)) * (h : ℝ) + (m : ℝ) * (modNegInv (h : ℤ) p : ℝ)) : ℝ) : ℂ)) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  linarith [Real.abs_sin_le_one (Real.pi * (a : ℝ) / (c : ℝ))]

private lemma summable_branch_term {ι : Type*} {a c p h n : ℕ} (hp1 : 1 ≤ p) (hn : 1 ≤ n)
    (hpN : p ≤ Nat.sqrt n) {Φ : ℝ} (hΦ_bd : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)))
    {coeff : ι → ℂ} {δ : ι → ℝ} {mIdx : ι → ℤ} (hδ : ∀ i, δ i ≤ 0)
    (hsum : Summable fun i ↦ ‖coeff i‖ * Real.exp (Real.pi * δ i)) :
    Summable fun i ↦ coeff i * sigmaTwoBranchKernel 1 a c p h n (mIdx i) *
      chordMainIntegrand 1 p n (δ i) Φ := by
  refine Summable.of_norm ((hsum.mul_left (2 * (p : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) *
    Real.exp (2 * Real.pi))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_)
  rw [norm_mul, norm_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (norm_sigmaTwoBranchKernel_le_two 1 a c p h n _)
    (norm_nonneg _)) (norm_chordMainIntegrand_one_nonpos_le hp1 hn hpN hΦ_bd (hδ i))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma sigmaTwoBranchKernel_mul_chordMainIntegrand_mul_q1_pow
    (a c p h n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) (m : ℤ) (δ : ℝ) (j : ℕ) (Φ : ℝ) :
    sigmaTwoBranchKernel 1 a c p h n m * chordMainIntegrand 1 p n δ Φ *
        Complex.exp (2 * Real.pi * Complex.I * tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ)) ^ j =
      sigmaTwoBranchKernel 1 a c p h n (m + (j : ℤ)) *
        chordMainIntegrand 1 p n (δ - (j : ℝ)) Φ := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hzC := chordZ_ne_zero hp hn Φ
  rw [sigmaTwoBranchKernel_def, sigmaTwoBranchKernel_def, chordMainIntegrand_def,
    chordMainIntegrand_def, tauTwo_def, ← Complex.exp_nat_mul]
  have hexp : Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) *
        Complex.exp (2 * Real.pi / (p : ℂ) *
          (chordZ p n Φ * ((n : ℂ) - ((1 : ℕ) : ℂ) / 24) + (δ : ℂ) / chordZ p n Φ)) *
        Complex.exp ((j : ℂ) * (2 * Real.pi * Complex.I *
          (((modNegInv (h : ℤ) p : ℂ) + Complex.I / chordZ p n Φ) / (p : ℂ)))) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((-(n : ℤ) : ℂ) * (h : ℂ) + ((m + (j : ℤ) : ℤ) : ℂ) * (modNegInv (h : ℤ) p : ℂ))) *
        Complex.exp (2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - ((1 : ℕ) : ℂ) / 24) +
          ((δ - (j : ℝ) : ℝ) : ℂ) / chordZ p n Φ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hpC, hzC]; ring_nf; rw [Complex.I_sq]; ring
  linear_combination (2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
    (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + paramL (a : ℤ) p c) * dedekindOmega (h : ℤ) p ^ 1 *
    chordZ p n Φ ^ (((1 : ℕ) : ℂ) / 2 - 1)) * hexp

private lemma sigmaTwoPre_mul_exp_eq (a c p h n : ℕ) (Φ : ℝ) (m : ℤ) (δ : ℝ) (E : ℂ)
    (hE : Complex.exp (2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - ((1 : ℕ) : ℂ) / 24))) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) -
          Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (modNegInv (h : ℤ) p : ℂ) /
            ((c : ℂ) * (reducedC1 p c : ℂ)) +
          2 * Real.pi * Complex.I * (a : ℂ) * (paramL (a : ℤ) p c : ℂ) *
            (modNegInv (h : ℤ) p : ℂ) / ((c : ℂ) * (reducedC1 p c : ℂ)) -
          2 * Real.pi * Complex.I * ((paramL (a : ℤ) p c : ℂ) ^ 2 / (2 * (reducedC1 p c : ℂ) ^ 2)) *
            ((modNegInv (h : ℤ) p : ℂ) / (p : ℂ)) +
          2 * Real.pi / ((p : ℂ) * chordZ p n Φ) *
            ((paramL (a : ℤ) p c : ℂ) ^ 2 / (2 * (reducedC1 p c : ℂ) ^ 2) + ((1 : ℕ) : ℂ) / 24)) *
        E = Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) *
        Complex.exp (2 * Real.pi / (p : ℂ) *
          (chordZ p n Φ * ((n : ℂ) - ((1 : ℕ) : ℂ) / 24) + (δ : ℂ) / chordZ p n Φ))) :
    sigmaTwoPre a c p h n Φ * E =
      sigmaTwoBranchKernel 1 a c p h n m * chordMainIntegrand 1 p n δ Φ := by
  rw [sigmaTwoPre, sigmaTwoBranchKernel_def, chordMainIntegrand_def]
  linear_combination (2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
    (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + paramL (a : ℤ) p c) * dedekindOmega (h : ℤ) p ^ 1 *
    chordZ p n Φ ^ (((1 : ℕ) : ℂ) / 2 - 1)) * hE

private lemma sigmaTwoPre_mul_m0_eq (a c p h n r : ℕ) (hc : 0 < c) (hp : 1 ≤ p) (hn : 1 ≤ n)
    (Φ : ℝ) :
    let h' : ℤ := modNegInv (h : ℤ) p; let τ₂ : ℂ := tauTwo h' p (chordZ p n Φ)
    let l : ℤ := paramL (a : ℤ) p c; let c₁ : ℕ := reducedC1 p c
    sigmaTwoPre a c p h n Φ *
      (Complex.exp (((-1 : ℝ) : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((l : ℝ) / (2 * (c₁ : ℝ)) : ℝ) : ℂ) * τ₂) *
        (Complex.exp (((-2 : ℝ) : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((l : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) * τ₂)) ^ r) =
      sigmaTwoBranchKernel 1 a c p h n (mPlus (a : ℤ) c p r) *
        chordMainIntegrand 1 p n (deltaPlus (a : ℤ) c p r 1) Φ := by
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc10 : (reducedC1 p c : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := (reducedC1_pos_and_le (p := p) hc).1; omega)
  have hz0 := chordZ_ne_zero hp hn Φ
  have hm := congrArg (Complex.ofReal : ℝ → ℂ) (cast_mPlus_eq (a : ℤ) hc p r); push_cast at hm
  refine sigmaTwoPre_mul_exp_eq a c p h n Φ _ _ _ ?_
  simp only [← Complex.exp_add, ← Complex.exp_nat_mul]
  rw [hm, deltaPlus_def]; congr 1; rw [tauTwo_def]; push_cast
  field_simp [hc0, hp0, hc10, hz0]; ring_nf; rw [Complex.I_sq]; ring

private lemma sigmaTwoPre_mul_mneg1_eq (a c p h n r : ℕ) (hc : 0 < c) (hp : 1 ≤ p) (hn : 1 ≤ n)
    (Φ : ℝ) :
    let h' : ℤ := modNegInv (h : ℤ) p; let τ₂ : ℂ := tauTwo h' p (chordZ p n Φ)
    let l : ℤ := paramL (a : ℤ) p c; let c₁ : ℕ := reducedC1 p c
    sigmaTwoPre a c p h n Φ *
      (Complex.exp (((1 : ℝ) : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((1 - (l : ℝ) / (2 * (c₁ : ℝ)) : ℝ) : ℂ) * τ₂) *
        (Complex.exp (((2 : ℝ) : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((1 - (l : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) * τ₂)) ^ r) =
      sigmaTwoBranchKernel 1 a c p h n (mMinus (a : ℤ) c p r) *
        chordMainIntegrand 1 p n (deltaMinus (a : ℤ) c p r 1) Φ := by
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc10 : (reducedC1 p c : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := (reducedC1_pos_and_le (p := p) hc).1; omega)
  have hz0 := chordZ_ne_zero hp hn Φ
  have hm := congrArg (Complex.ofReal : ℝ → ℂ) (cast_mMinus_eq (a : ℤ) hc p r); push_cast at hm
  refine sigmaTwoPre_mul_exp_eq a c p h n Φ _ _ _ ?_
  simp only [← Complex.exp_add, ← Complex.exp_nat_mul]
  rw [hm, deltaMinus_def]; congr 1; rw [tauTwo_def]; push_cast
  field_simp [hc0, hp0, hc10, hz0]; ring_nf; rw [Complex.I_sq]; ring

private lemma delta_r0_nonpos {B : ℕ} {δ : ℕ → ℝ}
    (hanti : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → δ r₂ ≤ δ r₁) (hlt : ∀ {r : ℕ}, 0 < δ r → r < B) :
    δ ((Finset.range B).filter (fun r ↦ 0 < δ r)).card ≤ 0 := by
  set r₀ := ((Finset.range B).filter (fun r ↦ 0 < δ r)).card
  by_contra hpos; push Not at hpos; have hr₀_lt : r₀ < B := hlt hpos
  have hsub : Finset.range (r₀ + 1) ⊆ (Finset.range B).filter (fun r ↦ 0 < δ r) := fun r hr ↦ by
    rw [Finset.mem_range] at hr; rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, lt_of_lt_of_le hpos (hanti (by omega))⟩
  have hcard := Finset.card_le_card hsub; rw [Finset.card_range] at hcard; omega

private lemma norm_exp_phase_mul_tauTwo_lt_one (s : ℝ) {a c p : ℕ} (h' : ℤ) {α : ℝ}
    (hα : 0 < α) (hp : 1 ≤ p) {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.exp ((s : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * tauTwo h' p z)‖ < 1 := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hinv_re : 0 < ((1 : ℂ) / z).re := by
    rw [one_div, Complex.inv_re]; exact div_pos hz (Complex.normSq_pos.mpr hz0)
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  rw [norm_mul, show (s : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ) =
      (((s * Real.pi * ((a : ℝ) * (h' : ℝ)) / (c : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp, Real.exp_lt_one_iff]
  have hsplit : 2 * Real.pi * Complex.I * (α : ℂ) * tauTwo h' p z =
      ((2 * Real.pi * α * (h' : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I -
        ((2 * Real.pi / (p : ℝ) * α : ℝ) : ℂ) * ((1 : ℂ) / z) := by
    rw [tauTwo_def]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hsplit, sub_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, zero_sub,
    Complex.re_ofReal_mul]
  exact neg_neg_of_pos (by positivity)

private lemma norm_crankTerr_piece_branch_le {ι : Type*} [Countable ι]
    {a c p n : ℕ} {C₁ ε : ℝ} (hC₁ : 0 < C₁) (hp1 : 1 ≤ p) (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n)
    (hsalie : HasDedekindSalieBound C₁ (ε / 2))
    {coeff : ι → ℂ} {δ : ι → ℝ} {mIdx : ι → ℤ} {F : ℕ → ℝ → ℂ} {S : ℝ}
    (hδ : ∀ i, δ i ≤ 0) (hsum : Summable fun i ↦ ‖coeff i‖ * Real.exp (Real.pi * δ i))
    (hS : (∑' i, ‖coeff i‖ * Real.exp (Real.pi * δ i)) ≤ S)
    (hF : ∀ h ∈ coprimeResidues p, ∀ Φ : ℝ, |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)) →
      HasSum (fun i ↦ coeff i * sigmaTwoBranchKernel 1 a c p h n (mIdx i) *
        chordMainIntegrand 1 p n (δ i) Φ) (F h Φ)) :
    (∀ h ∈ coprimeResidues p,
      IntervalIntegrable (F h) volume (-fareyArcL p h n) (fareyArcR p h n)) ∧
    ‖∑ h ∈ coprimeResidues p, ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), F h Φ‖ ≤
      20 * Real.exp (2 * Real.pi) * C₁ * S *
        (Real.sqrt (Nat.gcd (24 * (n : ℤ) - (1 : ℤ)).natAbs p) * (p : ℝ) ^ (-1 + ε / 2)) := by
  set M : ℕ := (24 * (n : ℤ) - (1 : ℤ)).natAbs
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  set B₀ : ℝ := 2 * C₁ * Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (1 / 2 + ε / 2)
  have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hmain := norm_sum_coprimeResidues_integral_tsum_le hp1 hn hpN hB₀_nn hδ hsum
    (kern := fun i h ↦ sigmaTwoBranchKernel 1 a c p h n (mIdx i))
    (fun h _ ↦ ⟨2, zero_le_two, fun i ↦ norm_sigmaTwoBranchKernel_le_two 1 a c p h n (mIdx i)⟩)
    (fun i ↦ by
      simpa only [filter_modNegInv_full_eq hp1, Nat.cast_one] using
        norm_sum_filter_sigmaTwoBranchKernel_le (k := 1) (a := a) (c := c) (n := n)
          hsalie hp1 (mIdx i) 1 0 ((p : ℤ) - 1))
    (fun i ℓ ↦ salie_filter_fareyLeft_le_sum_le hB₀_nn fun σ₁ σ₂ ↦ by
      simpa only [Nat.cast_one] using norm_sum_filter_sigmaTwoBranchKernel_le
        (k := 1) (a := a) (c := c) (n := n) hsalie hp1 (mIdx i) (-1) σ₁ σ₂)
    (fun i ℓ ↦ salie_filter_fareyRight_le_sum_le hB₀_nn fun σ₁ σ₂ ↦ by
      simpa only [Nat.cast_one] using norm_sum_filter_sigmaTwoBranchKernel_le
        (k := 1) (a := a) (c := c) (n := n) hsalie hp1 (mIdx i) 1 σ₁ σ₂) hF
  refine ⟨hmain.1, (hmain.2.trans (mul_le_mul_of_nonneg_left hS (by positivity))).trans_eq ?_⟩
  have hp_pow : (p : ℝ) ^ (-(3 / 2 : ℝ)) * (p : ℝ) ^ (1 / 2 + ε / 2) = (p : ℝ) ^ (-1 + ε / 2) := by
    rw [← Real.rpow_add hp_pos]; congr 1; ring
  rw [← hp_pow]; dsimp only [B₀]; ring

private lemma crankTerr_piece12_le {a c p n : ℕ} {C₁ ε : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁)
    (hp1 : 1 ≤ p) (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n) (hsalie : HasDedekindSalieBound C₁ (ε / 2))
    (mFn : ℕ → ℤ) (δFn : ℕ → ℝ) (hδ_le : ∀ s : ℕ, δFn s ≤ -(s : ℝ) / (c : ℝ)) :
    (∀ h ∈ coprimeResidues p,
      IntervalIntegrable (terrPiece12 a c p n mFn δFn h) volume
        (-fareyArcL p h n) (fareyArcR p h n)) ∧
    ‖∑ h ∈ coprimeResidues p,
        ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), terrPiece12 a c p n mFn δFn h Φ‖ ≤
      20 * Real.exp (2 * Real.pi) * C₁ * (1 - Real.exp (-Real.pi / (c : ℝ)))⁻¹ *
        (Real.sqrt (Nat.gcd (24 * (n : ℤ) - (1 : ℤ)).natAbs p) * (p : ℝ) ^ (-1 + ε / 2)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hgc_lt : Real.exp (-Real.pi / (c : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hc_pos)
  have hgeom_c := summable_geometric_of_lt_one (Real.exp_pos _).le hgc_lt
  have hδ_nonpos : ∀ s : ℕ, δFn s ≤ 0 := fun s ↦
    (hδ_le s).trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg s)) hc_pos.le)
  have hterm_le : ∀ s : ℕ, ‖(1 : ℂ)‖ * Real.exp (Real.pi * δFn s) ≤
      Real.exp (-Real.pi / (c : ℝ)) ^ s := fun s ↦ by
    rw [norm_one, one_mul, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left (hδ_le s) Real.pi_pos.le
      linarith [show (s : ℝ) * (-Real.pi / (c : ℝ)) = Real.pi * (-(s : ℝ) / (c : ℝ)) by ring])
  have hsum := hgeom_c.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
  have hS_le : (∑' s : ℕ, ‖(1 : ℂ)‖ * Real.exp (Real.pi * δFn s)) ≤
      (1 - Real.exp (-Real.pi / (c : ℝ)))⁻¹ :=
    (Summable.tsum_le_tsum hterm_le hsum hgeom_c).trans_eq
      (tsum_geometric_of_lt_one (Real.exp_pos _).le hgc_lt)
  exact norm_crankTerr_piece_branch_le (a := a) (c := c) hC₁ hp1 hn hpN hsalie
    (coeff := fun _ : ℕ ↦ (1 : ℂ)) (δ := δFn) (mIdx := mFn) (F := terrPiece12 a c p n mFn δFn)
    hδ_nonpos hsum hS_le fun h _ Φ hΦ_bd ↦ by
      have hs := summable_branch_term (a := a) (c := c) (h := h) (mIdx := mFn)
        hp1 hn hpN hΦ_bd hδ_nonpos hsum
      simpa only [terrPiece12, one_mul] using hs.hasSum

private def HasSigmaTwoPreMul (a c p h n : ℕ) (mFn : ℕ → ℤ) (δFn : ℕ → ℝ)
    (s1 s2 α1 α2 : ℝ) : Prop :=
  ∀ (r : ℕ) (Φ : ℝ),
    let h' : ℤ := modNegInv (h : ℤ) p; let τ₂ : ℂ := tauTwo h' p (chordZ p n Φ)
    sigmaTwoPre a c p h n Φ *
      (Complex.exp ((s1 : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (α1 : ℂ) * τ₂) *
        (Complex.exp ((s2 : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (α2 : ℂ) * τ₂)) ^ r) =
      sigmaTwoBranchKernel 1 a c p h n (mFn r) * chordMainIntegrand 1 p n (δFn r) Φ

private lemma crankTerr_piece34_le {a c p n : ℕ} {C₁ ε : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁)
    (hp1 : 1 ≤ p) (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n) (hsalie : HasDedekindSalieBound C₁ (ε / 2))
    (mFn : ℕ → ℤ) (δFn : ℕ → ℝ) (s1 s2 α1 α2 : ℝ) (hα2 : 0 < α2)
    (hδ_le : ∀ r : ℕ, δFn r ≤ 1 / 24 - (r : ℝ) / (c : ℝ))
    (hPreMul : ∀ h : ℕ, HasSigmaTwoPreMul a c p h n mFn δFn s1 s2 α1 α2) :
    (∀ h ∈ coprimeResidues p,
      IntervalIntegrable (terrPiece34 a c p n s1 s2 α1 α2 h) volume
        (-fareyArcL p h n) (fareyArcR p h n)) ∧
    ‖∑ h ∈ coprimeResidues p,
        ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), terrPiece34 a c p n s1 s2 α1 α2 h Φ‖ ≤
      20 * Real.exp (2 * Real.pi) * C₁ *
        (Real.exp (Real.pi / 24) * constC1 1 * (1 - Real.exp (-Real.pi / (c : ℝ)))⁻¹) *
        (Real.sqrt (Nat.gcd (24 * (n : ℤ) - (1 : ℤ)).natAbs p) * (p : ℝ) ^ (-1 + ε / 2)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hgc_lt : Real.exp (-Real.pi / (c : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hc_pos)
  have hgp_lt : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hgeom_c := summable_geometric_of_lt_one (Real.exp_pos _).le hgc_lt
  let δ : ℕ × ℕ → ℝ := fun ur ↦ δFn ur.2 - ((ur.1 + 1 : ℕ) : ℝ)
  have hδ_nonpos : ∀ ur : ℕ × ℕ, δ ur ≤ 0 := fun ur ↦ by
    dsimp only [δ]; have h1 := hδ_le ur.2; have h2 : (0 : ℝ) ≤ (ur.2 : ℝ) / (c : ℝ) := by positivity
    have h3 : (1 : ℝ) ≤ ((ur.1 + 1 : ℕ) : ℝ) := mod_cast Nat.succ_pos ur.1; linarith
  have hdom_sum : Summable fun ur : ℕ × ℕ ↦
      Real.exp (Real.pi / 24) * ((coloredPartitionCount 1 (ur.1 + 1) : ℝ) *
        Real.exp (-Real.pi * ((ur.1 : ℝ) + 1))) * Real.exp (-Real.pi / (c : ℝ)) ^ ur.2 :=
    ((summable_constC1 1).mul_left (Real.exp (Real.pi / 24))).mul_of_nonneg hgeom_c
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hterm_le : ∀ ur : ℕ × ℕ,
      ‖(coloredPartitionCount 1 (ur.1 + 1) : ℂ)‖ * Real.exp (Real.pi * δ ur) ≤
        Real.exp (Real.pi / 24) * ((coloredPartitionCount 1 (ur.1 + 1) : ℝ) *
          Real.exp (-Real.pi * ((ur.1 : ℝ) + 1))) * Real.exp (-Real.pi / (c : ℝ)) ^ ur.2 :=
    fun ur ↦ by
      rw [Complex.norm_natCast]
      have hexp : Real.exp (Real.pi * δ ur) ≤ Real.exp (Real.pi / 24) *
          Real.exp (-Real.pi * ((ur.1 : ℝ) + 1)) * Real.exp (-Real.pi / (c : ℝ)) ^ ur.2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        dsimp only [δ]; have h1 := hδ_le ur.2
        have := mul_le_mul_of_nonneg_left (show δFn ur.2 - ((ur.1 + 1 : ℕ) : ℝ) ≤
          1 / 24 - (ur.2 : ℝ) / (c : ℝ) - ((ur.1 : ℝ) + 1) by push_cast; linarith) Real.pi_pos.le
        linarith [show Real.pi / 24 + -Real.pi * ((ur.1 : ℝ) + 1) +
          (ur.2 : ℝ) * (-Real.pi / (c : ℝ)) =
          Real.pi * (1 / 24 - (ur.2 : ℝ) / (c : ℝ) - ((ur.1 : ℝ) + 1)) by ring]
      exact (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)).trans_eq (by ring)
  have hsum := hdom_sum.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
  have hS_le : (∑' ur : ℕ × ℕ,
      ‖(coloredPartitionCount 1 (ur.1 + 1) : ℂ)‖ * Real.exp (Real.pi * δ ur)) ≤
      Real.exp (Real.pi / 24) * constC1 1 * (1 - Real.exp (-Real.pi / (c : ℝ)))⁻¹ := by
    refine (Summable.tsum_le_tsum hterm_le hsum hdom_sum).trans_eq ?_
    rw [hdom_sum.tsum_prod' (fun u ↦ by dsimp only; exact hgeom_c.mul_left _)]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right, tsum_mul_left, ← constC1_def,
      tsum_geometric_of_lt_one (Real.exp_pos _).le hgc_lt]
  exact norm_crankTerr_piece_branch_le (a := a) (c := c) hC₁ hp1 hn hpN hsalie
    (coeff := fun ur : ℕ × ℕ ↦ (coloredPartitionCount 1 (ur.1 + 1) : ℂ)) (δ := δ)
    (mIdx := fun ur : ℕ × ℕ ↦ mFn ur.2 + ((ur.1 + 1 : ℕ) : ℤ))
    (F := terrPiece34 a c p n s1 s2 α1 α2) hδ_nonpos hsum hS_le fun h _ Φ hΦ_bd ↦ by
      set h' : ℤ := modNegInv (h : ℤ) p; set z : ℂ := chordZ p n Φ
      set τ₂ : ℂ := tauTwo h' p z; set q₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ₂)
      set w : ℂ := Complex.exp ((s2 : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (α2 : ℂ) * τ₂)
      set base : ℂ :=
        Complex.exp ((s1 : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (α1 : ℂ) * τ₂)
      have hz_re : 0 < z.re := by dsimp [z]; rw [chordZ_re]; positivity
      have hq1_lt : ‖q₁‖ < 1 := lt_of_le_of_lt (by
        dsimp only [q₁, τ₂]; rw [tauTwo_def]
        exact norm_q1_le_exp_neg_pi h' hp1 hn hpN hΦ_bd) hgp_lt
      have hw_lt : ‖w‖ < 1 :=
        norm_exp_phase_mul_tauTwo_lt_one s2 (a := a) (c := c) h' hα2 hp1 hz_re
      have hP_hs : HasSum (fun u : ℕ ↦ (coloredPartitionCount 1 (u + 1) : ℂ) * q₁ ^ (u + 1))
          ((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ 1 - 1) := by
        simpa [Finset.sum_range_one] using
          (hasSum_nat_add_iff' 1).mpr (hasSum_coloredPartitionCount_mul_pow 1 hq1_lt)
      have hsumm_ur := summable_branch_term (a := a) (c := c) (h := h) hp1 hn hpN hΦ_bd
        hδ_nonpos hsum (mIdx := fun ur : ℕ × ℕ ↦ mFn ur.2 + ((ur.1 + 1 : ℕ) : ℤ))
      have hterm_ur : ∀ ur : ℕ × ℕ,
          (coloredPartitionCount 1 (ur.1 + 1) : ℂ) *
            sigmaTwoBranchKernel 1 a c p h n (mFn ur.2 + ((ur.1 + 1 : ℕ) : ℤ)) *
            chordMainIntegrand 1 p n (δ ur) Φ =
          ((coloredPartitionCount 1 (ur.1 + 1) : ℂ) * q₁ ^ (ur.1 + 1)) *
            (sigmaTwoPre a c p h n Φ * base * w ^ ur.2) := fun ur ↦ by
        have h1 := hPreMul h ur.2 Φ
        have h2 := sigmaTwoBranchKernel_mul_chordMainIntegrand_mul_q1_pow a c p h n hp1 hn
          (mFn ur.2) (δFn ur.2) (ur.1 + 1) Φ
        dsimp only [δ, q₁, w, base, τ₂, z, h'] at h1 h2 ⊢; rw [mul_assoc, ← h2, ← h1]; ring
      have htsum_eq : (∑' ur : ℕ × ℕ, (coloredPartitionCount 1 (ur.1 + 1) : ℂ) *
          sigmaTwoBranchKernel 1 a c p h n (mFn ur.2 + ((ur.1 + 1 : ℕ) : ℤ)) *
          chordMainIntegrand 1 p n (δ ur) Φ) = terrPiece34 a c p n s1 s2 α1 α2 h Φ := by
        rw [hsumm_ur.tsum_prod' (fun u ↦ hsumm_ur.comp_injective fun _ _ heq ↦ (Prod.mk.inj heq).2)]
        have hinner : ∀ u : ℕ, (∑' r : ℕ, (coloredPartitionCount 1 (u + 1) : ℂ) *
              sigmaTwoBranchKernel 1 a c p h n (mFn r + ((u + 1 : ℕ) : ℤ)) *
              chordMainIntegrand 1 p n (δ (u, r)) Φ) =
            ((coloredPartitionCount 1 (u + 1) : ℂ) * q₁ ^ (u + 1)) *
              (sigmaTwoPre a c p h n Φ * (base / (1 - w))) := fun u ↦ by
          have hrew : ∀ r : ℕ, (coloredPartitionCount 1 (u + 1) : ℂ) *
              sigmaTwoBranchKernel 1 a c p h n (mFn r + ((u + 1 : ℕ) : ℤ)) *
              chordMainIntegrand 1 p n (δ (u, r)) Φ =
              (((coloredPartitionCount 1 (u + 1) : ℂ) * q₁ ^ (u + 1)) *
                (sigmaTwoPre a c p h n Φ * base)) * w ^ r := fun r ↦ by rw [hterm_ur (u, r)]; ring
          simp_rw [hrew, tsum_mul_left, (hasSum_geometric_of_norm_lt_one hw_lt).tsum_eq,
            div_eq_mul_inv]; ring
        simp_rw [hinner, tsum_mul_right, hP_hs.tsum_eq]
        dsimp only [terrPiece34, q₁, w, base, τ₂, z, h']; ring
      exact htsum_eq ▸ hsumm_ur.hasSum

private lemma crankTerr_piece56_sum_le (δFn : ℕ → ℝ) (triFn : ℕ → ℕ)
    (hδ_le : ∀ r : ℕ, δFn r ≤ 1 / 24) (htri : ∀ s : ℕ, s + 1 ≤ triFn s) :
    let jFn : ℕ × (ℕ × ℕ) → ℕ := fun usr ↦ usr.1 + triFn usr.2.1 + usr.2.2 * (usr.2.1 + 1)
    let δ : ℕ × (ℕ × ℕ) → ℝ := fun usr ↦ δFn usr.2.2 - (jFn usr : ℝ)
    (∀ usr, δ usr ≤ 0) ∧
    (Summable fun usr : ℕ × (ℕ × ℕ) ↦
      ‖(-1 : ℂ) ^ (usr.2.1 + 1) * (coloredPartitionCount 1 usr.1 : ℂ)‖ *
        Real.exp (Real.pi * δ usr)) ∧
    (∑' usr : ℕ × (ℕ × ℕ), ‖(-1 : ℂ) ^ (usr.2.1 + 1) * (coloredPartitionCount 1 usr.1 : ℂ)‖ *
        Real.exp (Real.pi * δ usr)) ≤
      Real.exp (Real.pi / 24) * (1 + constC1 1) *
        (Real.exp (-Real.pi) * (1 - Real.exp (-Real.pi))⁻¹) * (1 - Real.exp (-Real.pi))⁻¹ := by
  intro jFn δ
  have hgp_lt : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hgeom_p := summable_geometric_of_lt_one (Real.exp_pos _).le hgp_lt
  have hpart0_sum :
      Summable (fun u : ℕ ↦ (coloredPartitionCount 1 u : ℝ) * Real.exp (-Real.pi) ^ u) := by
    simpa only [← coloredPartitionCount_eq_weightedPartitionCount] using
      summable_real_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const 1)
        (q := Real.exp (-Real.pi)) (by rwa [abs_of_pos (Real.exp_pos _)])
  have hpart0_tsum : (∑' u : ℕ, (coloredPartitionCount 1 u : ℝ) * Real.exp (-Real.pi) ^ u) =
      1 + constC1 1 := by
    rw [hpart0_sum.tsum_eq_zero_add]
    simp only [coloredPartitionCount_zero_right, Nat.cast_one, pow_zero, mul_one, constC1_def]
    congr 1; exact tsum_congr fun u ↦ by rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hsr_dom : Summable fun sr : ℕ × ℕ ↦
      (Real.exp (-Real.pi) * Real.exp (-Real.pi) ^ sr.1) * Real.exp (-Real.pi) ^ sr.2 :=
    (hgeom_p.mul_left _).mul_of_nonneg hgeom_p (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hdom_sum : Summable fun usr : ℕ × (ℕ × ℕ) ↦ Real.exp (Real.pi / 24) *
      ((coloredPartitionCount 1 usr.1 : ℝ) * Real.exp (-Real.pi) ^ usr.1) *
      ((Real.exp (-Real.pi) * Real.exp (-Real.pi) ^ usr.2.1) * Real.exp (-Real.pi) ^ usr.2.2) :=
    (hpart0_sum.mul_left (Real.exp (Real.pi / 24))).mul_of_nonneg hsr_dom
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hj_ge : ∀ usr : ℕ × (ℕ × ℕ), usr.1 + (usr.2.1 + 1) + usr.2.2 ≤ jFn usr := fun usr ↦ by
    dsimp only [jFn]; have h1 := htri usr.2.1
    have h2 : usr.2.2 ≤ usr.2.2 * (usr.2.1 + 1) := Nat.le_mul_of_pos_right usr.2.2 (by omega)
    omega
  have hδ_nonpos : ∀ usr : ℕ × (ℕ × ℕ), δ usr ≤ 0 := fun usr ↦ by
    dsimp only [δ]; have h1 := hδ_le usr.2.2; have hju := hj_ge usr
    have h2 : (1 : ℝ) ≤ (jFn usr : ℝ) := mod_cast (show 1 ≤ jFn usr by omega); linarith
  have hterm_le : ∀ usr : ℕ × (ℕ × ℕ),
      ‖(-1 : ℂ) ^ (usr.2.1 + 1) * (coloredPartitionCount 1 usr.1 : ℂ)‖ *
          Real.exp (Real.pi * δ usr) ≤
        Real.exp (Real.pi / 24) *
          ((coloredPartitionCount 1 usr.1 : ℝ) * Real.exp (-Real.pi) ^ usr.1) *
          ((Real.exp (-Real.pi) * Real.exp (-Real.pi) ^ usr.2.1) *
            Real.exp (-Real.pi) ^ usr.2.2) := fun usr ↦ by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
    have hexp : Real.exp (Real.pi * δ usr) ≤ Real.exp (Real.pi / 24) * Real.exp (-Real.pi) ^ usr.1 *
        (Real.exp (-Real.pi) * Real.exp (-Real.pi) ^ usr.2.1) * Real.exp (-Real.pi) ^ usr.2.2 := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 := hδ_le usr.2.2
      have hj : ((usr.1 : ℝ) + ((usr.2.1 : ℝ) + 1) + (usr.2.2 : ℝ)) ≤ (jFn usr : ℝ) := by
        exact_mod_cast hj_ge usr
      dsimp only [δ]; nlinarith [Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)).trans_eq (by ring)
  have hsum := hdom_sum.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
  refine ⟨hδ_nonpos, hsum, (Summable.tsum_le_tsum hterm_le hsum hdom_sum).trans_eq ?_⟩
  rw [hdom_sum.tsum_prod' (fun u ↦ by dsimp only; exact hsr_dom.mul_left _)]
  simp_rw [tsum_mul_left]
  have hinner : (∑' sr : ℕ × ℕ,
      (Real.exp (-Real.pi) * Real.exp (-Real.pi) ^ sr.1) * Real.exp (-Real.pi) ^ sr.2) =
      (Real.exp (-Real.pi) * (1 - Real.exp (-Real.pi))⁻¹) * (1 - Real.exp (-Real.pi))⁻¹ := by
    rw [hsr_dom.tsum_prod' (fun s ↦ by dsimp only; exact hgeom_p.mul_left _)]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgp_lt]
  rw [hinner, tsum_mul_right, tsum_mul_left, hpart0_tsum]; ring

private lemma piece56_alg_factor (sgn cU pre ph1 e1 w0 qj qu eTri ws : ℂ)
    (hq : qj * (e1 * w0) = qu * eTri * ws) :
    sgn * cU * (pre * (ph1 * e1 * w0) * qj) = (cU * qu * pre) * (sgn * ph1 * eTri) * ws := by
  calc
    sgn * cU * (pre * (ph1 * e1 * w0) * qj) = sgn * cU * pre * ph1 * (qj * (e1 * w0)) := by ring
    _ = sgn * cU * pre * ph1 * (qu * eTri * ws) := by rw [hq]
    _ = (cU * qu * pre) * (sgn * ph1 * eTri) * ws := by ring

private lemma crankTerr_piece56_hasSum {a c p h n : ℕ} (hp1 : 1 ≤ p) (hn : 1 ≤ n)
    (hpN : p ≤ Nat.sqrt n) (mFn : ℕ → ℤ) (δFn : ℕ → ℝ) (triFn : ℕ → ℕ)
    (s1 s2 α1 α2 : ℝ) (hα2 : 0 < α2) (hPreMul : HasSigmaTwoPreMul a c p h n mFn δFn s1 s2 α1 α2)
    {Φ : ℝ} (hΦ_bd : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)))
    (hδ_nonpos : ∀ usr : ℕ × (ℕ × ℕ), δFn usr.2.2 - ((usr.1 + triFn usr.2.1 +
      usr.2.2 * (usr.2.1 + 1) : ℕ) : ℝ) ≤ 0)
    (hsum : Summable fun usr : ℕ × (ℕ × ℕ) ↦
      ‖(-1 : ℂ) ^ (usr.2.1 + 1) * (coloredPartitionCount 1 usr.1 : ℂ)‖ *
        Real.exp (Real.pi * (δFn usr.2.2 - ((usr.1 + triFn usr.2.1 +
          usr.2.2 * (usr.2.1 + 1) : ℕ) : ℝ)))) :
    HasSum (fun usr : ℕ × (ℕ × ℕ) ↦
        (-1 : ℂ) ^ (usr.2.1 + 1) * (coloredPartitionCount 1 usr.1 : ℂ) *
          sigmaTwoBranchKernel 1 a c p h n
            (mFn usr.2.2 + ((usr.1 + triFn usr.2.1 + usr.2.2 * (usr.2.1 + 1) : ℕ) : ℤ)) *
          chordMainIntegrand 1 p n
            (δFn usr.2.2 - ((usr.1 + triFn usr.2.1 + usr.2.2 * (usr.2.1 + 1) : ℕ) : ℝ)) Φ)
      (terrPiece56 a c p n triFn s1 s2 α1 α2 h Φ) := by
  let h' : ℤ := modNegInv (h : ℤ) p; let τ₂ : ℂ := tauTwo h' p (chordZ p n Φ)
  let q₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ₂)
  let ph1 : ℂ := Complex.exp ((s1 : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ))
  let ph2 : ℂ := Complex.exp ((s2 : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ))
  let ws : ℕ → ℂ := fun s ↦ ph2 * Complex.exp (2 * Real.pi * Complex.I *
    ((s : ℂ) + 1 + (α2 : ℂ)) * τ₂)
  let term : ℕ × (ℕ × ℕ) → ℂ := fun usr ↦
    (-1 : ℂ) ^ (usr.2.1 + 1) * (coloredPartitionCount 1 usr.1 : ℂ) *
      sigmaTwoBranchKernel 1 a c p h n
        (mFn usr.2.2 + ((usr.1 + triFn usr.2.1 + usr.2.2 * (usr.2.1 + 1) : ℕ) : ℤ)) *
      chordMainIntegrand 1 p n
        (δFn usr.2.2 - ((usr.1 + triFn usr.2.1 + usr.2.2 * (usr.2.1 + 1) : ℕ) : ℝ)) Φ
  have hz_re : 0 < (chordZ p n Φ).re := by rw [chordZ_re]; positivity
  have hq1_lt : ‖q₁‖ < 1 := lt_of_le_of_lt (by
    dsimp only [q₁, τ₂]; rw [tauTwo_def]; exact norm_q1_le_exp_neg_pi h' hp1 hn hpN hΦ_bd)
    (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hP_hs := hasSum_coloredPartitionCount_mul_pow 1 hq1_lt
  have hsumm_usr : Summable term := summable_branch_term (a := a) (c := c) (h := h) hp1 hn hpN
    hΦ_bd hδ_nonpos hsum (mIdx := fun usr : ℕ × (ℕ × ℕ) ↦
      mFn usr.2.2 + ((usr.1 + triFn usr.2.1 + usr.2.2 * (usr.2.1 + 1) : ℕ) : ℤ))
  have hterm_usr : ∀ u s r : ℕ, term (u, (s, r)) =
      (((coloredPartitionCount 1 u : ℂ) * q₁ ^ u * sigmaTwoPre a c p h n Φ) *
        ((-1 : ℂ) ^ (s + 1) * ph1 *
          Complex.exp (2 * Real.pi * Complex.I * ((triFn s : ℂ) + (α1 : ℂ)) * τ₂))) *
        ws s ^ r := fun u s r ↦ by
    dsimp only [term]
    have h1 := hPreMul r Φ
    have h2 := sigmaTwoBranchKernel_mul_chordMainIntegrand_mul_q1_pow a c p h n hp1 hn
      (mFn r) (δFn r) (u + triFn s + r * (s + 1)) Φ
    have hq_split : q₁ ^ (u + triFn s + r * (s + 1)) *
        (Complex.exp (2 * Real.pi * Complex.I * (α1 : ℂ) * τ₂) *
          (ph2 * Complex.exp (2 * Real.pi * Complex.I * (α2 : ℂ) * τ₂)) ^ r) =
        q₁ ^ u * Complex.exp (2 * Real.pi * Complex.I * ((triFn s : ℂ) + (α1 : ℂ)) * τ₂) *
          ws s ^ r := by
      dsimp only [q₁, ph2, ws]; simp only [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [mul_assoc, ← h2, ← h1]
    exact piece56_alg_factor _ _ _ _ _ _ _ _ _ _ hq_split
  have hsr_sum : ∀ u : ℕ, Summable fun sr : ℕ × ℕ ↦ term (u, sr) := fun u ↦
    hsumm_usr.comp_injective fun _ _ heq ↦ (Prod.mk.inj heq).2
  have htsum_eq : (∑' usr : ℕ × (ℕ × ℕ), term usr) = terrPiece56 a c p n triFn s1 s2 α1 α2 h Φ := by
    rw [hsumm_usr.tsum_prod' hsr_sum]
    have hstep : ∀ u : ℕ, (∑' sr : ℕ × ℕ, term (u, sr)) =
        ((coloredPartitionCount 1 u : ℂ) * q₁ ^ u) *
          (sigmaTwoPre a c p h n Φ * ∑' s : ℕ, (-1 : ℂ) ^ (s + 1) * ph1 *
            Complex.exp (2 * Real.pi * Complex.I * ((triFn s : ℂ) + (α1 : ℂ)) * τ₂) /
            (1 - ws s)) := fun u ↦ by
      rw [(hsr_sum u).tsum_prod' (fun s ↦ (hsr_sum u).comp_injective fun _ _ heq ↦
        (Prod.mk.inj heq).2)]
      have hinner_s : ∀ s : ℕ, (∑' r : ℕ, term (u, (s, r))) =
          ((coloredPartitionCount 1 u : ℂ) * q₁ ^ u * sigmaTwoPre a c p h n Φ) *
            ((-1 : ℂ) ^ (s + 1) * ph1 *
              Complex.exp (2 * Real.pi * Complex.I * ((triFn s : ℂ) + (α1 : ℂ)) * τ₂) /
              (1 - ws s)) := fun s ↦ by
        have hws_lt : ‖ws s‖ < 1 := by
          simpa [ws, ph2, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast] using
            norm_exp_phase_mul_tauTwo_lt_one s2 (a := a) (c := c) h'
              (by linarith [show (0 : ℝ) ≤ (s : ℝ) by positivity] : 0 < (s : ℝ) + 1 + α2)
              hp1 hz_re
        simp_rw [hterm_usr u s, tsum_mul_left, (hasSum_geometric_of_norm_lt_one hws_lt).tsum_eq,
          div_eq_mul_inv, mul_assoc]
      simp_rw [hinner_s, tsum_mul_left, mul_assoc]
    simp_rw [hstep, tsum_mul_right, hP_hs.tsum_eq]; rw [mul_left_comm]; rfl
  exact htsum_eq ▸ hsumm_usr.hasSum

private lemma crankTerr_piece56_le {a c p n : ℕ} {C₁ ε : ℝ} (hC₁ : 0 < C₁)
    (hp1 : 1 ≤ p) (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n) (hsalie : HasDedekindSalieBound C₁ (ε / 2))
    (mFn : ℕ → ℤ) (δFn : ℕ → ℝ) (triFn : ℕ → ℕ) (s1 s2 α1 α2 : ℝ) (hα2 : 0 < α2)
    (hδ_le : ∀ r : ℕ, δFn r ≤ 1 / 24) (htri : ∀ s : ℕ, s + 1 ≤ triFn s)
    (hPreMul : ∀ h : ℕ, HasSigmaTwoPreMul a c p h n mFn δFn s1 s2 α1 α2) :
    (∀ h ∈ coprimeResidues p,
      IntervalIntegrable (terrPiece56 a c p n triFn s1 s2 α1 α2 h) volume
        (-fareyArcL p h n) (fareyArcR p h n)) ∧
    ‖∑ h ∈ coprimeResidues p, ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n),
          terrPiece56 a c p n triFn s1 s2 α1 α2 h Φ‖ ≤
      20 * Real.exp (2 * Real.pi) * C₁ * (Real.exp (Real.pi / 24) * (1 + constC1 1) *
          (Real.exp (-Real.pi) * (1 - Real.exp (-Real.pi))⁻¹) * (1 - Real.exp (-Real.pi))⁻¹) *
        (Real.sqrt (Nat.gcd (24 * (n : ℤ) - (1 : ℤ)).natAbs p) * (p : ℝ) ^ (-1 + ε / 2)) := by
  obtain ⟨hδ_nonpos, hsum, hS_le⟩ := crankTerr_piece56_sum_le δFn triFn hδ_le htri
  exact norm_crankTerr_piece_branch_le (a := a) (c := c) hC₁ hp1 hn hpN hsalie
    (coeff := fun usr : ℕ × (ℕ × ℕ) ↦
      (-1 : ℂ) ^ (usr.2.1 + 1) * (coloredPartitionCount 1 usr.1 : ℂ))
    (δ := fun usr ↦ δFn usr.2.2 - ((usr.1 + triFn usr.2.1 + usr.2.2 * (usr.2.1 + 1) : ℕ) : ℝ))
    (mIdx := fun usr ↦ mFn usr.2.2 + ((usr.1 + triFn usr.2.1 + usr.2.2 * (usr.2.1 + 1) : ℕ) : ℤ))
    (F := terrPiece56 a c p n triFn s1 s2 α1 α2) hδ_nonpos hsum hS_le
    fun h _ Φ hΦ_bd ↦ crankTerr_piece56_hasSum hp1 hn hpN mFn δFn triFn s1 s2 α1 α2 hα2
      (hPreMul h) hΦ_bd hδ_nonpos hsum

/-- Unconditional $O(n^\varepsilon)$ bound on `crankTerr` for all `1 ≤ k ≤ 12`
(`main.tex:671–736`). -/
theorem norm_crankTerr_le_rpow {k a c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ‖crankTerr k a c n‖ ≤ C * (n : ℝ) ^ ε := by
  have hc : 0 < c := hodd.pos; have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  by_cases hk2 : 2 ≤ k
  · have herr_nn : 0 ≤ errFuncGen k c := errFuncGen_nonneg hc
    let C : ℝ := 8 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) * (errFuncGen k c + 1)
    refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
    have hexp_le : (n : ℝ) ^ ((2 - (k : ℝ)) / 4) ≤ (n : ℝ) ^ ε := by
      have hkR : (2 : ℝ) ≤ (k : ℝ) := mod_cast hk2
      exact Real.rpow_le_rpow_of_exponent_le (mod_cast hn) (by linarith)
    refine (norm_crankTerr_le hk2 hk12 hodd ha0 hac hcop hn).trans ?_
    rw [explicitErrT5_def, show 8 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) *
        (n : ℝ) ^ ((2 - (k : ℝ)) / 4) * errFuncGen k c =
      (8 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) * errFuncGen k c) *
        (n : ℝ) ^ ((2 - (k : ℝ)) / 4) by ring]
    gcongr; dsimp only [C]; gcongr; linarith
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    obtain ⟨C₁, hC₁, hsalie⟩ := norm_incomplete_dedekindOmega_sum_le (half_pos hε)
    have hcopZ : Int.gcd (a : ℤ) c = 1 := by simpa using hcop.gcd_eq_one
    have hdiv_pos := Nat.divisorRpowBoundConst_pos (half_pos hε); have hc1_1_nn := constC1_nonneg 1
    have hgc_pos : 0 < 1 - Real.exp (-Real.pi / (c : ℝ)) := sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hc_pos))
    have hgp_pos : 0 < 1 - Real.exp (-Real.pi) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
    let S₁ : ℝ := (1 - Real.exp (-Real.pi / (c : ℝ)))⁻¹
    let S₃ : ℝ := Real.exp (Real.pi / 24) * constC1 1 * (1 - Real.exp (-Real.pi / (c : ℝ)))⁻¹
    let S₅ : ℝ := Real.exp (Real.pi / 24) * (1 + constC1 1) *
      (Real.exp (-Real.pi) * (1 - Real.exp (-Real.pi))⁻¹) * (1 - Real.exp (-Real.pi))⁻¹
    let S_tot : ℝ := 2 * S₁ + 2 * S₃ + 2 * S₅
    let A : ℝ := 20 * Real.exp (2 * Real.pi) * C₁ * S_tot
    have hA_pos : 0 < A := by dsimp [A, S_tot, S₁, S₃, S₅]; positivity
    let C : ℝ := A * ((1 + 2 / ε) * Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2))
    refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
    set N : ℕ := Nat.sqrt n; set M : ℕ := (24 * (n : ℤ) - (1 : ℤ)).natAbs
    have hp_bd : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
        ‖∑ h ∈ coprimeResidues p,
            ∫ Φ in (-fareyArcL p h n)..(fareyArcR p h n), sigmaTwoErrIntegrand 1 a c p h n Φ‖ ≤
          A * (Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (-1 + ε / 2)) := fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp; rcases hp with ⟨⟨hp1, hpN⟩, hndvd⟩
      obtain ⟨hl_pos, hl_lt⟩ := paramL_pos_and_lt hc hndvd hcopZ
      have hc1_pos : 0 < reducedC1 p c := (reducedC1_pos_and_le hc).1
      have hc1_le : reducedC1 p c ≤ c := (reducedC1_pos_and_le hc).2
      have hc1_posR : (0 : ℝ) < (reducedC1 p c : ℝ) := by positivity
      set l : ℤ := paramL (a : ℤ) p c; set c₁ : ℕ := reducedC1 p c
      have hratio_l : 1 / (c : ℝ) ≤ (l : ℝ) / (c₁ : ℝ) :=
        (one_div_le_one_div_of_le hc1_posR (by exact_mod_cast hc1_le)).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ l)) hc1_posR.le)
      have hratio_1l : 1 / (c : ℝ) ≤ 1 - (l : ℝ) / (c₁ : ℝ) := by
        rw [show 1 - (l : ℝ) / (c₁ : ℝ) = ((c₁ : ℝ) - (l : ℝ)) / (c₁ : ℝ) by
          field_simp [hc1_posR.ne']]
        exact (one_div_le_one_div_of_le hc1_posR (by exact_mod_cast hc1_le)).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ (c₁ : ℤ) - l)) hc1_posR.le)
      set r₀Plus : ℕ :=
        ((Finset.range (c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r 1)).card
      set r₀Minus : ℕ :=
        ((Finset.range (c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r 1)).card
      have hαp : 0 < (l : ℝ) / (c₁ : ℝ) := div_pos (by exact_mod_cast hl_pos) hc1_posR
      have hαm : 0 < 1 - (l : ℝ) / (c₁ : ℝ) := by
        linarith [(div_lt_one hc1_posR).mpr (by exact_mod_cast hl_lt : (l : ℝ) < (c₁ : ℝ))]
      have hr0p : deltaPlus (a : ℤ) c p r₀Plus 1 ≤ 0 :=
        delta_r0_nonpos (fun hle ↦ deltaPlus_antitone_r hl_pos hc1_pos hle) fun {r} hr ↦ by
          have := lt_kc_div_of_deltaPlus_pos hl_pos hl_lt hr
          have : (c₁ : ℝ) ≤ (c : ℝ) := mod_cast hc1_le
          exact_mod_cast (show (r : ℝ) < (c + 1 : ℕ) by push_cast; linarith)
      have hr0m : deltaMinus (a : ℤ) c p r₀Minus 1 ≤ 0 :=
        delta_r0_nonpos (fun hle ↦ deltaMinus_antitone_r hl_lt hc1_pos hle) fun {r} hr ↦ by
          have := lt_kc_div_of_deltaMinus_pos hl_pos hl_lt hr
          have : (c₁ : ℝ) ≤ (c : ℝ) := mod_cast hc1_le
          exact_mod_cast (show (r : ℝ) < (c + 1 : ℕ) by push_cast; linarith)
      have hdp_step : ∀ r₀ s : ℕ, deltaPlus (a : ℤ) c p (r₀ + s) 1 ≤
          deltaPlus (a : ℤ) c p r₀ 1 - (s : ℝ) / (c : ℝ) := fun r₀ s ↦ by
        have h1 : deltaPlus (a : ℤ) c p (r₀ + s) 1 =
            deltaPlus (a : ℤ) c p r₀ 1 - (s : ℝ) * ((l : ℝ) / (c₁ : ℝ)) := by
          rw [deltaPlus_def, deltaPlus_def]; push_cast; ring
        have h2 : (s : ℝ) / (c : ℝ) ≤ (s : ℝ) * ((l : ℝ) / (c₁ : ℝ)) := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hratio_l (Nat.cast_nonneg s)
        linarith
      have hdm_step : ∀ r₀ s : ℕ, deltaMinus (a : ℤ) c p (r₀ + s) 1 ≤
          deltaMinus (a : ℤ) c p r₀ 1 - (s : ℝ) / (c : ℝ) := fun r₀ s ↦ by
        have h1 : deltaMinus (a : ℤ) c p (r₀ + s) 1 =
            deltaMinus (a : ℤ) c p r₀ 1 - (s : ℝ) * (1 - (l : ℝ) / (c₁ : ℝ)) := by
          rw [deltaMinus_def, deltaMinus_def]; push_cast; ring
        have h2 : (s : ℝ) / (c : ℝ) ≤ (s : ℝ) * (1 - (l : ℝ) / (c₁ : ℝ)) := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hratio_1l (Nat.cast_nonneg s)
        linarith
      have hdp_le : ∀ r : ℕ, deltaPlus (a : ℤ) c p r 1 ≤ 1 / 24 - (r : ℝ) / (c : ℝ) := fun r ↦ by
        have h0 : deltaPlus (a : ℤ) c p 0 1 ≤ 1 / 24 := by
          simpa using deltaPlus_le_k_div (a := (a : ℤ)) (c := c) (p := p) (r := 0) (k := 1)
            hl_pos hl_lt
        linarith [show deltaPlus (a : ℤ) c p r 1 ≤ _ by simpa using hdp_step 0 r]
      have hdm_le : ∀ r : ℕ, deltaMinus (a : ℤ) c p r 1 ≤ 1 / 24 - (r : ℝ) / (c : ℝ) := fun r ↦ by
        have h0 : deltaMinus (a : ℤ) c p 0 1 ≤ 1 / 24 := by
          simpa using (deltaMinus_lt_k_div (a := (a : ℤ)) (c := c) (p := p) (r := 0) (k := 1)
            hl_pos hl_lt).le
        linarith [show deltaMinus (a : ℤ) c p r 1 ≤ _ by simpa using hdm_step 0 r]
      have hP1 := crankTerr_piece12_le (a := a) (c := c) hc hC₁ hp1 hn hpN hsalie
        (fun s ↦ mPlus (a : ℤ) c p (r₀Plus + s)) (fun s ↦ deltaPlus (a : ℤ) c p (r₀Plus + s) 1)
        fun s ↦ by linarith [hdp_step r₀Plus s, neg_div (c : ℝ) (s : ℝ)]
      have hP2 := crankTerr_piece12_le (a := a) (c := c) hc hC₁ hp1 hn hpN hsalie
        (fun s ↦ mMinus (a : ℤ) c p (r₀Minus + s)) (fun s ↦ deltaMinus (a : ℤ) c p (r₀Minus + s) 1)
        fun s ↦ by linarith [hdm_step r₀Minus s, neg_div (c : ℝ) (s : ℝ)]
      have hP3 := crankTerr_piece34_le (a := a) (c := c) hc hC₁ hp1 hn hpN hsalie
        (fun r ↦ mPlus (a : ℤ) c p r) (fun r ↦ deltaPlus (a : ℤ) c p r 1)
        (-1) (-2) ((l : ℝ) / (2 * (c₁ : ℝ))) ((l : ℝ) / (c₁ : ℝ)) hαp hdp_le
        (fun h r Φ ↦ sigmaTwoPre_mul_m0_eq a c p h n r hc hp1 hn Φ)
      have hP4 := crankTerr_piece34_le (a := a) (c := c) hc hC₁ hp1 hn hpN hsalie
        (fun r ↦ mMinus (a : ℤ) c p r) (fun r ↦ deltaMinus (a : ℤ) c p r 1)
        1 2 (1 - (l : ℝ) / (2 * (c₁ : ℝ))) (1 - (l : ℝ) / (c₁ : ℝ)) hαm hdm_le
        (fun h r Φ ↦ sigmaTwoPre_mul_mneg1_eq a c p h n r hc hp1 hn Φ)
      have hP5 := crankTerr_piece56_le (a := a) (c := c) hC₁ hp1 hn hpN hsalie
        (fun r ↦ mPlus (a : ℤ) c p r) (fun r ↦ deltaPlus (a : ℤ) c p r 1)
        (fun s ↦ (s + 1) * (s + 2) / 2) (-1) (-2) ((l : ℝ) / (2 * (c₁ : ℝ))) ((l : ℝ) / (c₁ : ℝ))
        hαp (fun r ↦ by linarith [hdp_le r, show (0 : ℝ) ≤ (r : ℝ) / (c : ℝ) by positivity])
        (fun s ↦ (Nat.le_div_iff_mul_le zero_lt_two).mpr (by nlinarith))
        (fun h r Φ ↦ sigmaTwoPre_mul_m0_eq a c p h n r hc hp1 hn Φ)
      have hP6 := crankTerr_piece56_le (a := a) (c := c) hC₁ hp1 hn hpN hsalie
        (fun r ↦ mMinus (a : ℤ) c p r) (fun r ↦ deltaMinus (a : ℤ) c p r 1)
        (fun s ↦ (s + 2) * (s + 3) / 2 - 1) 1 2 (1 - (l : ℝ) / (2 * (c₁ : ℝ)))
        (1 - (l : ℝ) / (c₁ : ℝ)) hαm
        (fun r ↦ by linarith [hdm_le r, show (0 : ℝ) ≤ (r : ℝ) / (c : ℝ) by positivity])
        (fun s ↦ Nat.le_sub_of_add_le ((Nat.le_div_iff_mul_le zero_lt_two).mpr (by nlinarith)))
        (fun h r Φ ↦ sigmaTwoPre_mul_mneg1_eq a c p h n r hc hp1 hn Φ)
      have hdecomp : ∀ h ∈ coprimeResidues p, ∀ Φ : ℝ, sigmaTwoErrIntegrand 1 a c p h n Φ =
          terrPiece12 a c p n (fun s ↦ mPlus (a : ℤ) c p (r₀Plus + s))
            (fun s ↦ deltaPlus (a : ℤ) c p (r₀Plus + s) 1) h Φ +
          terrPiece12 a c p n (fun s ↦ mMinus (a : ℤ) c p (r₀Minus + s))
            (fun s ↦ deltaMinus (a : ℤ) c p (r₀Minus + s) 1) h Φ +
          terrPiece34 a c p n (-1) (-2) ((l : ℝ) / (2 * (c₁ : ℝ))) ((l : ℝ) / (c₁ : ℝ)) h Φ +
          terrPiece34 a c p n 1 2 (1 - (l : ℝ) / (2 * (c₁ : ℝ))) (1 - (l : ℝ) / (c₁ : ℝ)) h Φ +
          terrPiece56 a c p n (fun s ↦ (s + 1) * (s + 2) / 2) (-1) (-2)
            ((l : ℝ) / (2 * (c₁ : ℝ))) ((l : ℝ) / (c₁ : ℝ)) h Φ +
          terrPiece56 a c p n (fun s ↦ (s + 2) * (s + 3) / 2 - 1) 1 2
            (1 - (l : ℝ) / (2 * (c₁ : ℝ))) (1 - (l : ℝ) / (c₁ : ℝ)) h Φ := fun h hh Φ ↦ by
        rw [sigmaTwoErrIntegrand_eq_expansion 1 hodd hcop hp1 hndvd hn hh Φ,
          sigmaTwoErrIntegrandExpansion_def]
        dsimp only [terrPiece12, terrPiece34, terrPiece56, sigmaTwoPre]
        have htri : ∀ m : ℕ, (((m * (m + 1) / 2 : ℕ) : ℂ)) = (m : ℂ) * ((m : ℂ) + 1) / 2 :=
          fun m ↦ by
            have hC : (2 : ℂ) * (((m * (m + 1) / 2 : ℕ) : ℂ)) = (m : ℂ) * ((m : ℂ) + 1) := by
              exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
            linear_combination hC / 2
        have htri1 : ∀ s : ℕ, ((((s + 1) * (s + 2) / 2 : ℕ) : ℂ)) =
            ((s : ℂ) + 1) * ((s : ℂ) + 2) / 2 := fun s ↦ by
          have := htri (s + 1); push_cast at this; linear_combination this
        have htri2 : ∀ s : ℕ, ((((s + 2) * (s + 3) / 2 - 1 : ℕ) : ℂ)) =
            ((s : ℂ) + 2) * ((s : ℂ) + 3) / 2 - 1 := fun s ↦ by
          rw [Nat.cast_sub (Nat.div_pos (by nlinarith) zero_lt_two), Nat.cast_one]
          have := htri (s + 2); push_cast at this; linear_combination this
        simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
          Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast,
          Complex.ofReal_natCast, one_mul, neg_mul, htri1, htri2]
        congr 3; refine tsum_congr fun s ↦ ?_; dsimp only [l, c₁]
        rw [show ((s : ℂ) + 2) * ((s : ℂ) + 3) / 2 -
            (paramL (a : ℤ) p c : ℂ) / (2 * (reducedC1 p c : ℂ)) =
            ((s : ℂ) + 2) * ((s : ℂ) + 3) / 2 - 1 +
              (1 - (paramL (a : ℤ) p c : ℂ) / (2 * (reducedC1 p c : ℂ))) by ring,
          show (s : ℂ) + 2 - (paramL (a : ℤ) p c : ℂ) / (reducedC1 p c : ℂ) =
            (s : ℂ) + 1 + (1 - (paramL (a : ℤ) p c : ℂ) / (reducedC1 p c : ℂ)) by ring]
      rw [Finset.sum_congr rfl fun h hh ↦ by
        have h1 := hP1.1 h hh; have h2 := hP2.1 h hh; have h3 := hP3.1 h hh
        have h4 := hP4.1 h hh; have h5 := hP5.1 h hh; have h6 := hP6.1 h hh
        rw [intervalIntegral.integral_congr fun Φ _ ↦ hdecomp h hh Φ,
          intervalIntegral.integral_add ((((h1.add h2).add h3).add h4).add h5) h6,
          intervalIntegral.integral_add (((h1.add h2).add h3).add h4) h5,
          intervalIntegral.integral_add ((h1.add h2).add h3) h4,
          intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2]]
      simp only [Finset.sum_add_distrib]
      exact (norm_add_six_le _ _ _ _ _ _).trans
        ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          hP1.2 hP2.2) hP3.2) hP4.2) hP5.2) hP6.2).trans_eq
          (by dsimp only [A, S_tot, S₁, S₃, S₅]; ring))
    have hsum_le : ‖crankTerr 1 a c n‖ ≤
        A * ∑ p ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd M p) * (p : ℝ) ^ (-1 + ε / 2) := by
      rw [crankTerr_def]
      exact norm_sum_filter_Icc_le_mul (fun p ↦ ¬ c ∣ p) hA_pos.le (fun _ ↦ by positivity) hp_bd
    exact rpow_neg_one_divisor_finish hn hε hA_pos.le hsum_le

/-! ### 4. Proposition 3.2 (`main.tex:517–525`) -/

/-- Quantitative Proposition 3.2 (`main.tex:517–525`): for `1 ≤ k ≤ 12`, odd `c`,
`0 < a < c` coprime, and `ε > 0`, there exists `C > 0` such that
`‖A_k(a/c; n) - (rootSigmaOneMain k a c n + rootSigmaTwoMain k a c n)‖ ≤ C * n^ε` for all
`n ≥ 1`. -/
theorem kCrankRootCoeff_asymp_bound {k a c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ‖kCrankRootCoeff k ((a : ℝ) / (c : ℝ)) n -
          (rootSigmaOneMain k a c n + rootSigmaTwoMain k a c n)‖ ≤
        C * (n : ℝ) ^ ε := by
  obtain ⟨C1, hC1, h1⟩ := norm_crankS2_le_rpow hk1 hk12 hodd ha0 hac hcop hε
  obtain ⟨C2, hC2, h2⟩ := norm_crankTerr_le_rpow hk1 hk12 hodd ha0 hac hcop hε
  obtain ⟨C3, hC3, h3⟩ := norm_crankS1Tail_le_rpow hk1 hk12 hodd ha0 hac hcop hε
  obtain ⟨C4, hC4, h4⟩ := norm_crankS2Tail_le_rpow hk1 hk12 hodd ha0 hac hcop hε
  obtain ⟨C5, hC5, h5⟩ := norm_crankHatS1Err_le_rpow hk1 hk12 hodd ha0 hac hcop hε
  obtain ⟨C6, hC6, h6⟩ := norm_crankHatS2Err_le_rpow hk1 hk12 hodd ha0 hac hcop hε
  refine ⟨C1 + C2 + C3 + C4 + C5 + C6, by positivity, fun n hn ↦ ?_⟩
  rw [show kCrankRootCoeff k ((a : ℝ) / (c : ℝ)) n -
        (rootSigmaOneMain k a c n + rootSigmaTwoMain k a c n) =
      crankS2 k a c n + crankTerr k a c n + crankS1Tail k a c n +
        crankS2Tail k a c n + crankHatS1Err k a c n + crankHatS2Err k a c n by
      linear_combination kCrankRootCoeff_eq_decomp (k := k) hodd ha0 hac hn]
  have := norm_add_six_le (crankS2 k a c n) (crankTerr k a c n) (crankS1Tail k a c n)
    (crankS2Tail k a c n) (crankHatS1Err k a c n) (crankHatS2Err k a c n)
  linarith [h1 n hn, h2 n hn, h3 n hn, h4 n hn, h5 n hn, h6 n hn]

/-- Verbatim Proposition 3.2 (`main.tex:517–525`): asymptotic Bessel-sum expansion of
$A_k(a/c; n)$ with $O(n^\varepsilon)$ error for `1 ≤ k ≤ 12`, odd `c`, `0 < a < c` coprime, and
`ε > 0`. -/
theorem kCrankRootCoeff_asymp {k a c : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦
      kCrankRootCoeff k ((a : ℝ) / (c : ℝ)) n -
        (2 * Real.pi * Complex.I *
            ((((k : ℝ) / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
          ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p),
            (sumB (a : ℤ) c p k (-n) 0 / (p : ℂ)) *
              (Real.besselI ((k : ℝ) / 2)
                (Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) /
                  (6 * (p : ℝ))) : ℂ) +
        ((4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) /
            (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
          ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p),
            ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
                ((deltaPlus (a : ℤ) c p r k ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                  sumD (a : ℤ) c p k (-n) (mPlus (a : ℤ) c p r) / (p : ℂ) *
                  (Real.besselI ((k : ℝ) / 2)
                    (Real.pi / (p : ℝ) * Real.sqrt
                      (2 * deltaPlus (a : ℤ) c p r k *
                        (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ)) +
             (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
                ((deltaMinus (a : ℤ) c p r k ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                  sumD (a : ℤ) c p k (-n) (mMinus (a : ℤ) c p r) / (p : ℂ) *
                  (Real.besselI ((k : ℝ) / 2)
                    (Real.pi / (p : ℝ) * Real.sqrt
                      (2 * deltaMinus (a : ℤ) c p r k *
                        (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ))))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ε := by
  obtain ⟨C, _, hbd⟩ := kCrankRootCoeff_asymp_bound hk1 hk12 hodd ha0 hac hcop hε
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← rootSigmaOneMain_eq_besselSum hk12 hn, ← rootSigmaTwoMain_eq_besselSum hk12 hn,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ε)]
  exact hbd n hn

end Papers.arxiv_2304_06316
