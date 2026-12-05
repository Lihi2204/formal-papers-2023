module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Hegselmann-Krause and Cucker-Smale type models with attractive-repulsive interaction",
   arXiv:2311.13238, https://arxiv.org/abs/2311.13238, DOI:
   https://doi.org/10.4310/CMS.250607103236. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2311_13238.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2311_13238.GeneralHKPrelim
import Papers.arxiv_2311_13238.IntervalBounds

/-!
# General Hegselmann--Krause Model: Counterexamples

Explicit counterexamples on genuine trajectories and admissible switching sequences for the
attractive--repulsive Hegselmann--Krause opinion-formation model with a general positive bounded
continuous influence kernel $\psi : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$.

## Main declarations

* `counterexample_hk_prop_3_8_single_K`: two-agent one-dimensional trajectory satisfying every
  hypothesis of the general Hegselmann--Krause consensus theorem on which both the single-$K$
  uniform trajectory bound $M^0$ and the single-$K$ influence lower bound $\psi_0$ fail at
  $s = t_2$.
* `counterexample_remark_2_3_strict_log`: constant positive bounded continuous influence kernel
  $\psi \equiv 1$ for which $\ln(1 + K/\psi_0) = \ln 2$ holds with equality rather than strict
  inequality.
* `counterexample_remark_2_3_bad_interval_bound`: positive bounded continuous influence kernel and
  admissible switching sequence with uniformly bounded repulsive interval lengths
  $t_{2n+2} - t_{2n+1} \le T$ and $t_{2n+1} - t_{2n} > \frac{1}{K}\ln(1 + K/\psi_0)$ for which
  $\sum_{p=0}^\infty \ln(1 - e^{-K(t_{2p+1} - t_{2p})})$ converges rather than diverging to
  $-\infty$.

## Source correspondence

* `main.tex` (`arXiv:2311.13238v1`):
  - Section 2, Remark 2.3 (`\label{boundpsi}`, lines 147--157):
    `counterexample_remark_2_3_strict_log`, `counterexample_remark_2_3_bad_interval_bound`.
  - Section 3, Proposition 3.8 (`\label{14nov}`, `\eqref{unifboundsol}`, `\eqref{min}`,
    lines 320--375): `counterexample_hk_prop_3_8_single_K`.

## Formalization Notes

* **Proposition 3.8 (`\label{14nov}`, lines 320--375 of `main.tex`, `arXiv:2311.13238v1`)**:
  Line 359 drops the term $m_{t_{2n+2}}(1 - e^{K(t_{2n+2} - t_{2n+1})})$ as nonpositive, which holds
  only when $m_{t_{2n+2}} \ge 0$. On signed configurations ($N = 2, d = 1$), both the single-$K$
  radius bound $\max_i \|x_i(s)\| \le M^0$ (`\eqref{unifboundsol}`) and the single-$K$ lower bound
  $\psi(x_i(s), x_j(s)) \ge \psi_0$ (`\eqref{min}`) can fail simultaneously under all hypotheses of
  Theorem 2.1 (`counterexample_hk_prop_3_8_single_K`).
* **Remark 2.3 (`\label{boundpsi}`, lines 149 and 155 of `main.tex`, `arXiv:2311.13238v1`)**:
  For constant $\psi$, $\psi_0 = K$ gives equality $\ln(1 + K/\psi_0) = \ln 2$ rather than strict
  inequality (`counterexample_remark_2_3_strict_log`), and bounding the repulsive lengths
  $t_{2n+2} - t_{2n+1} \le T$ instead of the attractive lengths $t_{2n+1} - t_{2n} \le T$ does not
  force `\eqref{aut}` to diverge to $-\infty$ (`counterexample_remark_2_3_bad_interval_bound`).
-/

public section

namespace Papers.arxiv_2311_13238

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

/-! ### 1. Single-`K` Trajectory Radius and Influence Minimum Counterexample -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have h2 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_half : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact Real.exp_lt_exp.mp (by simpa [Real.exp_log zero_lt_two] using hexp_half)

private noncomputable def ceStep : ℕ → ℝ
  | 0 => 1 / 100
  | 1 => 1 / 2
  | m + 2 =>
    if Even m then 2 else (1 / 100) * (1 / 2) ^ ((m + 1) / 2)

private noncomputable def ceSeq (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ceStep k

private lemma ceStep_pos (k : ℕ) : 0 < ceStep k := by
  match k with
  | 0 => norm_num [ceStep]
  | 1 => norm_num [ceStep]
  | m + 2 =>
    dsimp [ceStep]
    split_ifs <;> positivity

private lemma ceSeq_sub (n : ℕ) : ceSeq (n + 1) - ceSeq n = ceStep n := by
  simp [ceSeq, Finset.sum_range_succ]

private lemma ceSeq_bad_tail (q : ℕ) :
    ceSeq (2 * (q + 1) + 2) - ceSeq (2 * (q + 1) + 1) = (1 / 200) * (1 / 2) ^ q := by
  have hidx : 2 * (q + 1) + 2 = (2 * q + 1 + 2) + 1 := by omega
  have hidx2 : 2 * (q + 1) + 1 = 2 * q + 1 + 2 := by omega
  rw [hidx, hidx2, ceSeq_sub]
  have hodd : ¬ Even (2 * q + 1) := by simp
  have hdiv : (2 * q + 1 + 1) / 2 = q + 1 := by omega
  simp only [ceStep, hodd, ↓reduceIte, hdiv, pow_succ]
  ring

private lemma ceSeq_bad_lt_log_two (n : ℕ) :
    ceSeq (2 * n + 2) - ceSeq (2 * n + 1) < Real.log 2 := by
  rcases n with _ | q
  · rw [show 2 * 0 + 2 = 1 + 1 by rfl, show 2 * 0 + 1 = 1 by rfl, ceSeq_sub]
    simpa [ceStep] using half_lt_log_two
  · rw [ceSeq_bad_tail q]
    have hpow : ((1 / 2 : ℝ) ^ q) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [half_lt_log_two]

private lemma ceSeq_bad_summable : Summable fun p : ℕ ↦ ceSeq (2 * p + 2) - ceSeq (2 * p + 1) := by
  rw [← summable_nat_add_iff 1]
  refine ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_left (1 / 200)).congr fun q ↦ (ceSeq_bad_tail q).symm

private lemma isSwitchingSeq_ceSeq : IsSwitchingSeq ceSeq := by
  rw [isSwitchingSeq_iff]
  have hsm : StrictMono ceSeq :=
    strictMono_nat_of_lt_succ fun n ↦ by linarith [ceSeq_sub n, ceStep_pos n]
  refine ⟨by simp [ceSeq], hsm, ?_⟩
  have hge : ∀ m : ℕ, 2 * (m : ℝ) ≤ ceSeq (2 * m + 2) := by
    intro m
    induction m with
    | zero =>
      have h0 := ceStep_pos 0
      have h1 := ceStep_pos 1
      simp only [zero_add, Nat.cast_zero, mul_zero, ceSeq, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty]
      linarith
    | succ m ih =>
      have h1 : ceSeq (2 * m + 3) - ceSeq (2 * m + 2) = 2 := by
        rw [ceSeq_sub]
        have hev : Even (2 * m) := ⟨m, by ring⟩
        simp [ceStep, hev]
      have h2 : 0 < ceSeq (2 * m + 4) - ceSeq (2 * m + 3) := by
        rw [ceSeq_sub]; exact ceStep_pos (2 * m + 3)
      have hidx : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
      rw [hidx, Nat.cast_add, Nat.cast_one]
      linarith
  refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (B / 2)
  refine ⟨2 * m + 2, fun n hn ↦ ?_⟩
  calc B ≤ 2 * (m : ℝ) := by linarith
    _ ≤ ceSeq (2 * m + 2) := hge m
    _ ≤ ceSeq n := hsm.monotone hn

private noncomputable def cePsi
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (max 1 ((‖p.1‖ + ‖p.2‖) / 2))⁻¹

private lemma cePsi_props :
    (∀ p, 0 < cePsi p) ∧ Bornology.IsBounded (Set.range cePsi) ∧
      Continuous cePsi ∧ influenceSupNorm cePsi = 1 := by
  have hge1 : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      1 ≤ max 1 ((‖p.1‖ + ‖p.2‖) / 2) := fun _ ↦ le_max_left _ _
  have hpos : ∀ p, 0 < cePsi p := fun p ↦ inv_pos.mpr (zero_lt_one.trans_le (hge1 p))
  have hle1 : ∀ p, cePsi p ≤ 1 := fun p ↦ inv_le_one_of_one_le₀ (hge1 p)
  have hbdd : Bornology.IsBounded (Set.range cePsi) := by
    refine Metric.isBounded_Icc (0 : ℝ) 1 |>.subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨(hpos p).le, hle1 p⟩
  have hcont : Continuous cePsi := by
    refine Continuous.inv₀ ?_ fun p ↦ (zero_lt_one.trans_le (hge1 p)).ne'
    exact continuous_const.max ((continuous_fst.norm.add continuous_snd.norm).div_const 2)
  have hsup : influenceSupNorm cePsi = 1 := by
    refine le_antisymm ?_ ?_
    · rw [influenceSupNorm_def]
      refine csSup_le ⟨|cePsi (0, 0)|, ⟨(0, 0), rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [abs_of_pos (hpos p)]
      exact hle1 p
    · have h0 : cePsi (0, 0) = 1 := by simp [cePsi]
      simpa [h0] using le_influenceSupNorm hbdd (0, 0)
  exact ⟨hpos, hbdd, hcont, hsup⟩

private noncomputable def ceRadius (s : ℝ) : ℝ :=
  if s ≤ 1 / 100 then Real.exp (-2 * s)
  else if s ≤ 1 / 50 then Real.exp (2 * s - 1 / 25)
  else if s ≤ 51 / 100 then 2 * s + 24 / 25
  else if s ≤ 1 then 3 - 2 * s
  else Real.exp (-2 * ∫ u in (1 : ℝ)..s, switchingWeight ceSeq u)

private lemma ceRadius_eq1 {s : ℝ} (hs : s ≤ 1 / 100) : ceRadius s = Real.exp (-2 * s) := by
  unfold ceRadius; split_ifs <;> rfl

private lemma ceRadius_eq2 {s : ℝ} (hs : s ∈ Set.Icc (1 / 100) (1 / 50)) :
    ceRadius s = Real.exp (2 * s - 1 / 25) := by
  unfold ceRadius
  split_ifs with h1 h2
  · have heq : s = 1 / 100 := le_antisymm h1 hs.1
    rw [heq]; congr 1; norm_num
  · rfl
  all_goals linarith [hs.2]

private lemma ceRadius_eq3 {s : ℝ} (hs : s ∈ Set.Icc (1 / 50) (51 / 100)) :
    ceRadius s = 2 * s + 24 / 25 := by
  unfold ceRadius
  split_ifs with h1 h2 h3
  · linarith [hs.1]
  · have heq : s = 1 / 50 := le_antisymm h2 hs.1
    rw [heq, show (2 : ℝ) * (1 / 50) - 1 / 25 = 0 by norm_num, Real.exp_zero]; norm_num
  · rfl
  all_goals linarith [hs.2]

private lemma ceRadius_eq4 {s : ℝ} (hs : s ∈ Set.Icc (51 / 100) 1) :
    ceRadius s = 3 - 2 * s := by
  unfold ceRadius
  split_ifs with h1 h2 h3 h4
  · linarith [hs.1]
  · linarith [hs.1]
  · have heq : s = 51 / 100 := le_antisymm h3 hs.1
    rw [heq]; norm_num
  · rfl
  · linarith [hs.2]

private lemma ceRadius_eq5 {s : ℝ} (hs : 1 ≤ s) :
    ceRadius s = Real.exp (-2 * ∫ u in (1 : ℝ)..s, switchingWeight ceSeq u) := by
  unfold ceRadius
  split_ifs with h1 h2 h3 h4
  · linarith
  · linarith
  · linarith
  · have heq : s = 1 := le_antisymm h4 hs
    rw [heq, intervalIntegral.integral_same, mul_zero, Real.exp_zero]; norm_num
  · rfl

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' a : ℝ}
    (hL : HasDerivWithinAt f f' (Set.Iic a) a) (hR : HasDerivWithinAt f f' (Set.Ici a) a) :
    HasDerivAt f f' a := by
  have h := hL.union hR
  rw [Set.Iic_union_Ici] at h
  exact hasDerivWithinAt_univ.mp h

private lemma ceCumul_pos {s : ℝ} (hs : 1 < s) :
    0 < ∫ u in (1 : ℝ)..s, switchingWeight ceSeq u := by
  have ht := isSwitchingSeq_ceSeq
  have ht2 : ceSeq 2 = 51 / 100 := by simp [ceSeq, Finset.sum_range_succ, ceStep]; norm_num
  have ht3 : ceSeq 3 = 251 / 100 := by
    have h2 : ceSeq 3 - ceSeq 2 = 2 := by rw [ceSeq_sub]; norm_num [ceStep]
    linarith
  rcases le_or_gt s (ceSeq 3) with hs3 | hs3
  · have h := integral_switchingWeight_subinterval ht (n := 2)
      (by linarith : ceSeq 2 ≤ 1) hs.le hs3
    linarith [show (-1 : ℝ) ^ 2 = 1 by norm_num]
  · have hgrid : ∀ n ≥ 3, 1 ≤ ∫ u in (1 : ℝ)..(ceSeq n), switchingWeight ceSeq u := by
      have hbase3 : ∫ u in (1 : ℝ)..(ceSeq 3), switchingWeight ceSeq u = 151 / 100 := by
        have h := integral_switchingWeight_subinterval ht (n := 2)
          (by linarith : ceSeq 2 ≤ 1) (by linarith) le_rfl
        rw [h, ht3]; norm_num
      have hstep_int : ∀ m : ℕ, ∫ u in (1 : ℝ)..(ceSeq (m + 1)), switchingWeight ceSeq u =
          (∫ u in (1 : ℝ)..(ceSeq m), switchingWeight ceSeq u) +
            (-1 : ℝ) ^ m * ceStep m := by
        intro m
        have h1 := intervalIntegrable_switchingWeight ht zero_le_one (ht.nonneg m)
        have h2 := intervalIntegrable_switchingWeight ht (ht.nonneg m) (ht.nonneg (m + 1))
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
          integral_switchingWeight_subinterval ht le_rfl
            (ht.strictMono (Nat.lt_succ_self m)).le le_rfl, ceSeq_sub]
      have hbase4 : ∫ u in (1 : ℝ)..(ceSeq 4), switchingWeight ceSeq u = 301 / 200 := by
        rw [hstep_int 3, hbase3]; norm_num [ceStep]
      have heven : ∀ p ≥ 2, 301 / 200 ≤
          ∫ u in (1 : ℝ)..(ceSeq (2 * p)), switchingWeight ceSeq u := by
        intro p hp
        induction p, hp using Nat.le_induction with
        | base => linarith [hbase4]
        | succ p hp ih =>
          have h_odd : ∫ u in (1 : ℝ)..(ceSeq (2 * p + 1)), switchingWeight ceSeq u =
              (∫ u in (1 : ℝ)..(ceSeq (2 * p)), switchingWeight ceSeq u) + 2 := by
            rw [hstep_int (2 * p)]
            obtain ⟨k, hk⟩ : ∃ k, 2 * p = k + 2 := ⟨2 * p - 2, by omega⟩
            have hevk : Even k := ⟨p - 1, by omega⟩
            have hcs : ceStep (2 * p) = 2 := by simp [hk, ceStep, hevk]
            rw [hcs, pow_mul, neg_one_sq, one_pow, one_mul]
          have h_ev : ∫ u in (1 : ℝ)..(ceSeq (2 * (p + 1))), switchingWeight ceSeq u =
              (∫ u in (1 : ℝ)..(ceSeq (2 * p + 1)), switchingWeight ceSeq u) -
                ceStep (2 * p + 1) := by
            have hidx : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
            rw [hidx, hstep_int (2 * p + 1), pow_add, pow_mul, neg_one_sq, one_pow, pow_one]
            ring
          have hle_bad : ceStep (2 * p + 1) ≤ 1 / 100 := by
            obtain ⟨k, hk⟩ : ∃ k, 2 * p + 1 = k + 2 := ⟨2 * p - 1, by omega⟩
            have hoddk : ¬ Even k := by rintro ⟨m, hm⟩; omega
            simp only [hk, ceStep, hoddk, ↓reduceIte]
            have hpow : ((1 / 2 : ℝ) ^ ((k + 1) / 2)) ≤ 1 :=
              pow_le_one₀ (by norm_num) (by norm_num)
            nlinarith
          linarith
      intro n hn
      rcases eq_or_lt_of_le hn with rfl | hn4
      · linarith [hbase3]
      · rcases Nat.even_or_odd' n with ⟨p, rfl | rfl⟩
        · linarith [heven p (by omega)]
        · have hp2 : 2 ≤ p := by omega
          have h1 := heven p hp2
          rw [hstep_int (2 * p)]
          obtain ⟨k, hk⟩ : ∃ k, 2 * p = k + 2 := ⟨2 * p - 2, by omega⟩
          have hevk : Even k := ⟨p - 1, by omega⟩
          have hcs : ceStep (2 * p) = 2 := by simp [hk, ceStep, hevk]
          rw [hcs, pow_mul, neg_one_sq, one_pow, one_mul]
          linarith
    obtain ⟨n, htn, hs_lt⟩ := ht.exists_mem_Ico_step (zero_le_one.trans hs.le)
    have hn3 : 3 ≤ n := by
      by_contra hlt
      have hle3 : n + 1 ≤ 3 := by omega
      linarith [hs_lt.trans_le (ht.strictMono.monotone hle3)]
    have h1 := intervalIntegrable_switchingWeight ht zero_le_one (ht.nonneg n)
    have h2 := intervalIntegrable_switchingWeight ht (ht.nonneg n) (zero_le_one.trans hs.le)
    have h3 := intervalIntegrable_switchingWeight ht (zero_le_one.trans hs.le) (ht.nonneg (n + 1))
    have h_a := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have h_b := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
    have hsub1 := integral_switchingWeight_subinterval ht le_rfl htn hs_lt.le
    have hsub2 := integral_switchingWeight_subinterval ht htn hs_lt.le le_rfl
    have hg1 := hgrid n hn3
    have hg2 := hgrid (n + 1) (by omega)
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hp : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      rw [hp] at hsub1; linarith
    · have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      rw [hp] at hsub2; linarith

private lemma ceRadius_cont_and_deriv :
    ContinuousOn ceRadius (Set.Ici 0) ∧ ceRadius 0 = 1 ∧ (∀ s ≥ 0, 0 < ceRadius s) ∧
      (∀ n : ℕ, ∀ s ∈ Set.Ioo (ceSeq n) (ceSeq (n + 1)),
        HasDerivAt ceRadius (-2 * switchingWeight ceSeq s * min (ceRadius s) 1) s) := by
  have ht := isSwitchingSeq_ceSeq
  have ht0 : ceSeq 0 = 0 := ht.zero
  have ht1 : ceSeq 1 = 1 / 100 := by simp [ceSeq, ceStep]
  have ht2 : ceSeq 2 = 51 / 100 := by simp [ceSeq, Finset.sum_range_succ, ceStep]; norm_num
  have ht3 : ceSeq 3 = 251 / 100 := by
    have h2 : ceSeq 3 - ceSeq 2 = 2 := by rw [ceSeq_sub]; norm_num [ceStep]
    linarith
  have hc1 : ContinuousOn ceRadius (Set.Icc 0 (1 / 100)) :=
    (by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.exp (-2 * s)) _).congr fun _ hs ↦
      ceRadius_eq1 hs.2
  have hc2 : ContinuousOn ceRadius (Set.Icc (1 / 100) (1 / 50)) :=
    (by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.exp (2 * s - 1 / 25)) _).congr fun _ hs ↦
      ceRadius_eq2 hs
  have hc3 : ContinuousOn ceRadius (Set.Icc (1 / 50) (51 / 100)) :=
    (by fun_prop : ContinuousOn (fun s : ℝ ↦ 2 * s + 24 / 25) _).congr fun _ hs ↦ ceRadius_eq3 hs
  have hc4 : ContinuousOn ceRadius (Set.Icc (51 / 100) 1) :=
    (by fun_prop : ContinuousOn (fun s : ℝ ↦ 3 - 2 * s) _).congr fun _ hs ↦ ceRadius_eq4 hs
  have hc5 : ContinuousOn ceRadius (Set.Ici 1) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((continuousOn_integral_switchingWeight ht zero_le_one).mono
        (Set.Ici_subset_Ici.mpr zero_le_one)))).congr fun _ hs ↦ ceRadius_eq5 hs
  have hc12 : ContinuousOn ceRadius (Set.Icc 0 (1 / 50)) := by
    rw [← Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num : (1 / 100 : ℝ) ≤ 1 / 50)]
    exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  have hc13 : ContinuousOn ceRadius (Set.Icc 0 (51 / 100)) := by
    rw [← Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num : (1 / 50 : ℝ) ≤ 51 / 100)]
    exact hc12.union_of_isClosed hc3 isClosed_Icc isClosed_Icc
  have hc14 : ContinuousOn ceRadius (Set.Icc 0 1) := by
    rw [← Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num : (51 / 100 : ℝ) ≤ 1)]
    exact hc13.union_of_isClosed hc4 isClosed_Icc isClosed_Icc
  have hcont : ContinuousOn ceRadius (Set.Ici 0) := by
    rw [← Set.Icc_union_Ici_eq_Ici zero_le_one]
    exact hc14.union_of_isClosed hc5 isClosed_Icc isClosed_Ici
  have hpos_r : ∀ s ≥ 0, 0 < ceRadius s := by
    intro s _
    unfold ceRadius
    split_ifs <;> first | exact Real.exp_pos _ | linarith
  refine ⟨hcont, by rw [ceRadius_eq1 (by norm_num)]; norm_num, hpos_r, fun n s hs ↦ ?_⟩
  match n with
  | 0 =>
    have hsw : switchingWeight ceSeq s = 1 := switchingWeight_of_mem_good ht (n := 0) hs
    rw [ht0, ht1] at hs
    have hrs := ceRadius_eq1 hs.2.le
    have hmin : min (ceRadius s) 1 = Real.exp (-2 * s) := by
      rw [hrs, min_eq_left (Real.exp_lt_one_iff.mpr (by linarith [hs.1])).le]
    rw [hsw, hmin]
    have hd : HasDerivAt (fun u ↦ Real.exp (-2 * u)) (-2 * 1 * Real.exp (-2 * s)) s :=
      (((hasDerivAt_id' s).const_mul (-2 : ℝ)).exp).congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun u hu ↦ ceRadius_eq1 hu.2.le)
  | 1 =>
    have hsw : switchingWeight ceSeq s = -1 :=
      switchingWeight_of_mem_bad (n := 0) ⟨hs.1.le, hs.2.le⟩
    rw [ht1, ht2] at hs
    rw [hsw]
    rcases lt_trichotomy s (1 / 50) with hlt | rfl | hgt
    · have hrs := ceRadius_eq2 ⟨hs.1.le, hlt.le⟩
      have hmin : min (ceRadius s) 1 = Real.exp (2 * s - 1 / 25) := by
        rw [hrs, min_eq_left (Real.exp_lt_one_iff.mpr (by linarith)).le]
      rw [hmin]
      have hd : HasDerivAt (fun u ↦ Real.exp (2 * u - 1 / 25))
          (-2 * -1 * Real.exp (2 * s - 1 / 25)) s :=
        ((((hasDerivAt_id' s).const_mul (2 : ℝ)).sub_const (1 / 25 : ℝ)).exp).congr_deriv (by ring)
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hlt) fun u hu ↦
          ceRadius_eq2 ⟨hu.1.le, hu.2.le⟩)
    · have hrs : ceRadius (1 / 50) = 1 := by rw [ceRadius_eq3 ⟨le_rfl, by norm_num⟩]; norm_num
      rw [hrs, min_self, show (-2 : ℝ) * -1 * 1 = 2 by norm_num]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hd1 : HasDerivWithinAt (fun u ↦ Real.exp (2 * u - 1 / 25)) 2
            (Set.Iic (1 / 50)) (1 / 50) :=
          (((((hasDerivAt_id' (1 / 50 : ℝ)).const_mul (2 : ℝ)).sub_const
            (1 / 25 : ℝ)).exp).congr_deriv (by
              rw [show (2 : ℝ) * (1 / 50) - 1 / 25 = 0 by norm_num, Real.exp_zero]; norm_num
            )).hasDerivWithinAt
        refine hd1.congr_of_eventuallyEq_of_mem ?_ le_rfl
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 100 : ℝ) < 1 / 50)),
          self_mem_nhdsWithin] with u hu1 hu2
        exact ceRadius_eq2 ⟨le_of_lt hu1, hu2⟩
      · have hd2_at : HasDerivAt (fun u : ℝ ↦ 2 * u + 24 / 25) 2 (1 / 50) :=
          (((hasDerivAt_id' (1 / 50 : ℝ)).const_mul (2 : ℝ)).add_const
            (24 / 25 : ℝ)).congr_deriv (by ring)
        refine hd2_at.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ le_rfl
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 / 50 : ℝ) < 51 / 100)),
          self_mem_nhdsWithin] with u hu1 hu2
        exact ceRadius_eq3 ⟨hu2, le_of_lt hu1⟩
    · have hrs := ceRadius_eq3 ⟨hgt.le, hs.2.le⟩
      have hmin : min (ceRadius s) 1 = 1 := by rw [hrs, min_eq_right (by linarith)]
      rw [hmin]
      have hd : HasDerivAt (fun u ↦ 2 * u + 24 / 25) (-2 * -1 * 1) s :=
        (((hasDerivAt_id' s).const_mul (2 : ℝ)).add_const (24 / 25 : ℝ)).congr_deriv (by ring)
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt hs.2) fun u hu ↦
          ceRadius_eq3 ⟨hu.1.le, hu.2.le⟩)
  | 2 =>
    have hsw : switchingWeight ceSeq s = 1 := switchingWeight_of_mem_good ht (n := 1) hs
    have hs_orig := hs
    rw [ht2, ht3] at hs
    rw [hsw]
    rcases lt_trichotomy s 1 with hlt | rfl | hgt
    · have hrs := ceRadius_eq4 ⟨hs.1.le, hlt.le⟩
      have hmin : min (ceRadius s) 1 = 1 := by rw [hrs, min_eq_right (by linarith)]
      rw [hmin]
      have hd : HasDerivAt (fun u ↦ 3 - 2 * u) (-2 * 1 * 1) s :=
        ((hasDerivAt_const s (3 : ℝ)).sub
          ((hasDerivAt_id' s).const_mul (2 : ℝ))).congr_deriv (by ring)
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hlt) fun u hu ↦
          ceRadius_eq4 ⟨hu.1.le, hu.2.le⟩)
    · have hrs : ceRadius 1 = 1 := by rw [ceRadius_eq4 ⟨by norm_num, le_rfl⟩]; norm_num
      rw [hrs, min_self, show (-2 : ℝ) * 1 * 1 = -2 by norm_num]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hd1_at : HasDerivAt (fun u : ℝ ↦ 3 - 2 * u) (-2 : ℝ) (1 : ℝ) :=
          ((hasDerivAt_const (1 : ℝ) (3 : ℝ)).sub
            ((hasDerivAt_id' (1 : ℝ)).const_mul (2 : ℝ))).congr_deriv (by ring)
        refine hd1_at.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ le_rfl
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (51 / 100 : ℝ) < 1)),
          self_mem_nhdsWithin] with u hu1 hu2
        exact ceRadius_eq4 ⟨le_of_lt hu1, hu2⟩
      · have hd2_at : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * (u - 1))) (-2 : ℝ) (1 : ℝ) :=
          ((((hasDerivAt_id' (1 : ℝ)).sub_const (1 : ℝ)).const_mul
            (-2 : ℝ)).exp).congr_deriv (by
              rw [show (-2 : ℝ) * (1 - 1) = 0 by norm_num, Real.exp_zero]; norm_num)
        refine hd2_at.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ le_rfl
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 251 / 100)),
          self_mem_nhdsWithin] with u hu1 hu2
        have hu1' : u < 251 / 100 := hu1
        have hu2' : 1 ≤ u := hu2
        have hint := integral_switchingWeight_subinterval ht (n := 2)
          (by linarith : ceSeq 2 ≤ 1) hu2' (by linarith : u ≤ ceSeq 3)
        rw [ceRadius_eq5 hu2', hint]
        congr 1; ring
    · have hrs := ceRadius_eq5 hgt.le
      have hmin : min (ceRadius s) 1 = ceRadius s := by
        rw [hrs, min_eq_left (Real.exp_lt_one_iff.mpr (by linarith [ceCumul_pos hgt])).le]
      rw [hmin, hrs]
      have hd_int := hasDerivAt_integral_switchingWeight ht zero_le_one hs_orig
      rw [hsw] at hd_int
      have hd_exp : HasDerivAt
          (fun r ↦ Real.exp (-2 * ∫ u in (1 : ℝ)..r, switchingWeight ceSeq u))
          (-2 * 1 * Real.exp (-2 * ∫ u in (1 : ℝ)..s, switchingWeight ceSeq u)) s :=
        ((hd_int.const_mul (-2 : ℝ)).exp).congr_deriv (by ring)
      exact hd_exp.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt hs.2) fun u hu ↦ ceRadius_eq5 hu.1.le)
  | m + 3 =>
    have hs_gt1 : 1 < s := by
      have ht_ge : ceSeq 3 ≤ ceSeq (m + 3) := ht.strictMono.monotone (by omega)
      linarith [hs.1]
    have hrs := ceRadius_eq5 hs_gt1.le
    have hmin : min (ceRadius s) 1 = ceRadius s := by
      rw [hrs, min_eq_left (Real.exp_lt_one_iff.mpr (by linarith [ceCumul_pos hs_gt1])).le]
    rw [hmin, hrs]
    have hd_int := hasDerivAt_integral_switchingWeight ht zero_le_one hs
    have hd_exp : HasDerivAt
        (fun r ↦ Real.exp (-2 * ∫ u in (1 : ℝ)..r, switchingWeight ceSeq u))
        (-2 * switchingWeight ceSeq s *
          Real.exp (-2 * ∫ u in (1 : ℝ)..s, switchingWeight ceSeq u)) s :=
      ((hd_int.const_mul (-2 : ℝ)).exp).congr_deriv (by ring)
    exact hd_exp.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hs_gt1) fun u (hu : 1 < u) ↦ ceRadius_eq5 hu.le)

/-- Explicit two-agent one-dimensional trajectory satisfying every hypothesis of the general
Hegselmann--Krause consensus theorem for which both the single-`K` uniform trajectory bound
`hkRadiusBound (influenceSupNorm ψ) t x₀` and the single-`K` lower bound
`hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) t x₀)` are violated at `s = t 2`. -/
theorem counterexample_hk_prop_3_8_single_K :
    ∃ (ψ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (t : ℕ → ℝ) (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ p, 0 < ψ p) ∧
      Bornology.IsBounded (Set.range ψ) ∧
      Continuous ψ ∧
      IsSwitchingSeq t ∧
      (∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ) ∧
      Summable (fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p)) ∧
      Summable (fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ∑ p ∈ Finset.range n,
          Real.log (hkContractionFactor (influenceSupNorm ψ)
            (hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) t x₀)) t p))
        Filter.atTop Filter.atBot ∧
      IsHKSolution t ψ x₀ x ∧
      hkRadiusBound (influenceSupNorm ψ) t x₀ < ensembleMaxNorm x (t 2) ∧
      ψ (x 0 (t 2), x 1 (t 2)) <
        hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) t x₀) := by
  obtain ⟨hpos, hbdd, hcont, hK⟩ := cePsi_props
  have ht := isSwitchingSeq_ceSeq
  obtain ⟨hr_cont, hr0, hr_pos, hr_deriv⟩ := ceRadius_cont_and_deriv
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then e₀ else -e₀
  let x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) := fun i s ↦
    if i = 0 then ceRadius s • e₀ else (-ceRadius s) • e₀
  have htn : ∀ n : ℕ, ceSeq (2 * n + 2) - ceSeq (2 * n + 1) <
      Real.log 2 / influenceSupNorm cePsi := by
    rw [hK, div_one]; exact ceSeq_bad_lt_log_two
  have hbad := ceSeq_bad_summable
  have hsum1 : Summable (fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm cePsi) ceSeq p)) :=
    summable_log_badGrowthFactor_of_summable_bad (by rw [hK]; exact zero_lt_one) ht hbad
  have hgood_bounds : ∀ n : ℕ,
      1 / 100 ≤ ceSeq (2 * n + 1) - ceSeq (2 * n) ∧ ceSeq (2 * n + 1) - ceSeq (2 * n) ≤ 2 := by
    intro n
    rcases n with _ | q
    · rw [show 2 * 0 + 1 = 0 + 1 by rfl, show 2 * 0 = 0 by rfl, ceSeq_sub]
      norm_num [ceStep]
    · have hidx : 2 * (q + 1) + 1 = (2 * q + 2) + 1 := by omega
      have hidx2 : 2 * (q + 1) = 2 * q + 2 := by omega
      rw [hidx, hidx2, ceSeq_sub]
      have hev : Even (2 * q) := ⟨q, by ring⟩
      simp only [ceStep, hev, ↓reduceIte]
      norm_num
  set M₀ := hkRadiusBound (influenceSupNorm cePsi) ceSeq x₀
  set ψ₀ := hkPsiMin cePsi M₀
  have hM0_rad : M₀ = Real.exp (51 / 100) := by
    have htsum : (∑' p : ℕ, (ceSeq (2 * p + 2) - ceSeq (2 * p + 1))) = 51 / 100 := by
      rw [hbad.tsum_eq_zero_add]
      have hb0 : ceSeq 2 - ceSeq 1 = 1 / 2 := by rw [ceSeq_sub 1]; rfl
      have htail_eq : (∑' q : ℕ, (ceSeq (2 * (q + 1) + 2) - ceSeq (2 * (q + 1) + 1))) =
          ∑' q : ℕ, (1 / 200 : ℝ) * (1 / 2) ^ q := tsum_congr ceSeq_bad_tail
      rw [hb0, htail_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hx0_max : configMaxNorm x₀ = 1 := by
      refine le_antisymm ((configMaxNorm_le_iff zero_le_one).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [x₀, he₀_norm]
      · simpa [x₀, he₀_norm] using norm_le_configMaxNorm x₀ 0
    dsimp only [M₀]
    rw [hkRadiusBound_def, ← configMaxNorm_def, hK, htsum, hx0_max, one_mul, mul_one]
  have hψ₀_pos : 0 < ψ₀ := hkPsiMin_pos (hkRadiusBound_nonneg _ _ _) hpos hcont
  have hψ₀_le : ψ₀ ≤ influenceSupNorm cePsi :=
    hkPsiMin_le_influenceSupNorm (hkRadiusBound_nonneg _ _ _) hpos hbdd hcont
  have hsum2 : Filter.Tendsto
      (fun n : ℕ ↦ ∑ p ∈ Finset.range n,
        Real.log (hkContractionFactor (influenceSupNorm cePsi) ψ₀ ceSeq p))
      Filter.atTop Filter.atBot := by
    rw [tendsto_sum_log_hkContractionFactor_iff (by rw [hK]; exact zero_lt_one)
      hψ₀_pos hψ₀_le zero_lt_one (by rw [hK]) ht]
    let q : ℝ := max (1 - Real.exp (-2)) (Real.exp (-1 / 100))
    have hq_pos : 0 < q := lt_max_of_lt_right (Real.exp_pos _)
    have hq_lt1 : q < 1 := max_lt (by linarith [Real.exp_pos (-2 : ℝ)])
      (Real.exp_lt_one_iff.mpr (by norm_num))
    have hle_q : ∀ p : ℕ, hkContractionFactor (influenceSupNorm cePsi) 1 ceSeq p ≤ q := by
      intro p
      rw [hkContractionFactor_def, hK, div_one, one_mul, sub_sub_cancel]
      refine max_le_max ?_ ?_
      · have hexp := Real.exp_le_exp.mpr (by linarith [(hgood_bounds p).2] :
            -2 ≤ -1 * (ceSeq (2 * p + 1) - ceSeq (2 * p)))
        linarith
      · exact Real.exp_le_exp.mpr (by linarith [(hgood_bounds p).1])
    refine Filter.tendsto_atBot_mono (fun n ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (Real.log_neg hq_pos hq_lt1))
    calc ∑ p ∈ Finset.range n, Real.log (hkContractionFactor (influenceSupNorm cePsi) 1 ceSeq p)
      _ ≤ ∑ _ ∈ Finset.range n, Real.log q := Finset.sum_le_sum fun p _ ↦
        Real.log_le_log (hkContractionFactor_pos zero_lt_one (by rw [hK]) (ht.good_pos p)) (hle_q p)
      _ = (n : ℝ) * Real.log q := by simp
  have hr_psi : ∀ (i j : Fin 2) (s : ℝ), 0 ≤ s →
      ceRadius s * cePsi (x i s, x j s) = min (ceRadius s) 1 := by
    intro i j s hs
    have hrp := hr_pos s hs
    have hn1 : ‖x i s‖ = ceRadius s := by
      fin_cases i <;> simp [x, norm_smul, abs_of_pos hrp, he₀_norm]
    have hn2 : ‖x j s‖ = ceRadius s := by
      fin_cases j <;> simp [x, norm_smul, abs_of_pos hrp, he₀_norm]
    have hpsi : cePsi (x i s, x j s) = (max 1 (ceRadius s))⁻¹ := by simp [cePsi, hn1, hn2]
    rw [hpsi]
    rcases le_total (ceRadius s) 1 with hle | hge
    · rw [max_eq_left hle, min_eq_left hle, inv_one, mul_one]
    · rw [max_eq_right hge, min_eq_right hge, mul_inv_cancel₀ hrp.ne']
  have hsol : IsHKSolution ceSeq cePsi x₀ x := by
    rw [isHKSolution_iff]
    intro i
    have hx0_fn : x 0 = fun s ↦ ceRadius s • e₀ := rfl
    have hx1_fn : x 1 = fun s ↦ (-ceRadius s) • e₀ := rfl
    fin_cases i
    · change ContinuousOn (x 0) (Set.Ici 0) ∧ x 0 0 = x₀ 0 ∧
        ∀ n : ℕ, ∀ s ∈ Set.Ioo (ceSeq n) (ceSeq (n + 1)),
          HasDerivAt (x 0) (hkRHS ceSeq cePsi x 0 s) s
      refine ⟨hx0_fn ▸ hr_cont.smul continuousOn_const, by simp [x, x₀, hr0], fun n s hs ↦ ?_⟩
      have hs0 : 0 ≤ s := (ht.nonneg n).trans hs.1.le
      have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      have hsub0 : x 1 s - x 0 s = (-2 * ceRadius s) • e₀ := by
        dsimp [x]; rw [← sub_smul]; congr 1; ring
      have hrhs : hkRHS ceSeq cePsi x 0 s =
          (-2 * switchingWeight ceSeq s * min (ceRadius s) 1) • e₀ := by
        rw [hkRHS_apply, herase, Finset.sum_singleton, hkRate_apply, hsub0, smul_smul]
        congr 1
        calc switchingWeight ceSeq s * (1 / (((2 : ℕ) : ℝ) - 1) * cePsi (x 0 s, x 1 s)) *
              (-2 * ceRadius s)
          _ = -2 * switchingWeight ceSeq s * (ceRadius s * cePsi (x 0 s, x 1 s)) := by
              push_cast; ring
          _ = -2 * switchingWeight ceSeq s * min (ceRadius s) 1 := by rw [hr_psi 0 1 s hs0]
      rw [hrhs, hx0_fn]
      exact (hr_deriv n s hs).smul_const e₀
    · change ContinuousOn (x 1) (Set.Ici 0) ∧ x 1 0 = x₀ 1 ∧
        ∀ n : ℕ, ∀ s ∈ Set.Ioo (ceSeq n) (ceSeq (n + 1)),
          HasDerivAt (x 1) (hkRHS ceSeq cePsi x 1 s) s
      refine ⟨hx1_fn ▸ hr_cont.neg.smul continuousOn_const, by simp [x, x₀, hr0],
        fun n s hs ↦ ?_⟩
      have hs0 : 0 ≤ s := (ht.nonneg n).trans hs.1.le
      have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      have hsub1 : x 0 s - x 1 s = (2 * ceRadius s) • e₀ := by
        dsimp [x]; rw [← sub_smul]; congr 1; ring
      have hrhs : hkRHS ceSeq cePsi x 1 s =
          (2 * switchingWeight ceSeq s * min (ceRadius s) 1) • e₀ := by
        rw [hkRHS_apply, herase, Finset.sum_singleton, hkRate_apply, hsub1, smul_smul]
        congr 1
        calc switchingWeight ceSeq s * (1 / (((2 : ℕ) : ℝ) - 1) * cePsi (x 1 s, x 0 s)) *
              (2 * ceRadius s)
          _ = 2 * switchingWeight ceSeq s * (ceRadius s * cePsi (x 1 s, x 0 s)) := by
              push_cast; ring
          _ = 2 * switchingWeight ceSeq s * min (ceRadius s) 1 := by rw [hr_psi 1 0 s hs0]
      rw [hrhs, hx1_fn]
      exact (((hr_deriv n s hs).neg).smul_const e₀).congr_deriv (by congr 1; ring)
  have ht2_eq : ceSeq 2 = 51 / 100 := by simp [ceSeq, Finset.sum_range_succ, ceStep]; norm_num
  have hr_t2 : ceRadius (ceSeq 2) = 99 / 50 := by
    rw [ht2_eq, ceRadius_eq3 ⟨by norm_num, le_rfl⟩]; norm_num
  have hM0_lt : M₀ < 99 / 50 := by
    rw [hM0_rad]
    have h1 : 149 / 200 ≤ Real.exp (-51 / 200) := by
      linarith [Real.add_one_le_exp (-51 / 200 : ℝ)]
    have h2 : (149 / 200 : ℝ) ^ 2 ≤ Real.exp (-51 / 100) := by
      calc (149 / 200 : ℝ) ^ 2 = (149 / 200) * (149 / 200) := sq _
        _ ≤ Real.exp (-51 / 200) * Real.exp (-51 / 200) := by nlinarith
        _ = Real.exp (-51 / 100) := by rw [← Real.exp_add]; norm_num
    have hprod : Real.exp (51 / 100) * Real.exp (-51 / 100) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (51 / 100 : ℝ)]
  have hmax_t2 : ensembleMaxNorm x (ceSeq 2) = 99 / 50 := by
    refine le_antisymm ((ensembleMaxNorm_le_iff (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [x, hr_t2, norm_smul, he₀_norm]
    · simpa [x, hr_t2, norm_smul, he₀_norm] using norm_le_ensembleMaxNorm x 0 (ceSeq 2)
  have hM0_gt1 : 1 < M₀ := by
    rw [hM0_rad]
    exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hψ₀_eq : ψ₀ = M₀⁻¹ := by
    refine le_antisymm ?_ ?_
    · have hnorm_M : ‖M₀ • e₀‖ ≤ M₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hM0_gt1), he₀_norm, mul_one]
      have hle := hkPsiMin_le hcont hnorm_M hnorm_M
      have heval : cePsi (M₀ • e₀, M₀ • e₀) = M₀⁻¹ := by
        simp only [cePsi, norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hM0_gt1),
          he₀_norm, mul_one]
        rw [show (M₀ + M₀) / 2 = M₀ by ring, max_eq_right hM0_gt1.le]
      exact hle.trans_eq heval
    · dsimp only [ψ₀]
      rw [hkPsiMin_def]
      refine le_csInf ⟨cePsi (0, 0), (0, 0), ⟨by simp [(zero_lt_one.trans hM0_gt1).le],
          by simp [(zero_lt_one.trans hM0_gt1).le]⟩, rfl⟩ ?_
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      exact inv_anti₀ (zero_lt_one.trans_le (le_max_left 1 _)) (max_le hM0_gt1.le (by linarith))
  have hpsi_t2 : cePsi (x 0 (ceSeq 2), x 1 (ceSeq 2)) = (99 / 50 : ℝ)⁻¹ := by
    simp only [cePsi, x, Fin.isValue, ↓reduceIte, one_ne_zero, hr_t2, norm_smul, he₀_norm]
    norm_num
  refine ⟨cePsi, ceSeq, x₀, x, hpos, hbdd, hcont, ht, htn, hsum1, hbad, hsum2, hsol, ?_, ?_⟩
  · change M₀ < ensembleMaxNorm x (ceSeq 2)
    linarith [hmax_t2]
  · change cePsi (x 0 (ceSeq 2), x 1 (ceSeq 2)) < ψ₀
    rw [hpsi_t2, hψ₀_eq]
    exact inv_strictAnti₀ (zero_lt_one.trans hM0_gt1) hM0_lt

/-! ### 2. Constant-Kernel Equality and Repulsive-Interval Bound Counterexamples -/

/-- Explicit constant positive bounded continuous influence kernel `ψ ≡ 1` showing that equality
`Real.log (1 + influenceSupNorm ψ / ψ₀) = Real.log 2` holds (refuting strict inequality `>`). -/
theorem counterexample_remark_2_3_strict_log :
    ∃ (ψ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (t : ℕ → ℝ) (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      (∀ p, 0 < ψ p) ∧
      Bornology.IsBounded (Set.range ψ) ∧
      Continuous ψ ∧
      IsSwitchingSeq t ∧
      (∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ) ∧
      Summable (fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1)) ∧
      Real.log (1 + influenceSupNorm ψ /
        hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) t x₀)) = Real.log 2 := by
  let ψ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
  have hK : influenceSupNorm ψ = 1 := by simp [ψ]
  have ht := isSwitchingSeq_ceSeq
  have htn : ∀ n : ℕ, ceSeq (2 * n + 2) - ceSeq (2 * n + 1) < Real.log 2 / influenceSupNorm ψ := by
    rw [hK, div_one]; exact ceSeq_bad_lt_log_two
  have hmin : hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) ceSeq x₀) = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [ψ] using hkPsiMin_le continuous_const (y := 0) (z := 0) (by simp) (by simp)
    · rw [hkPsiMin_def]
      refine le_csInf ⟨1, (0, 0), ⟨by simp, by simp⟩, rfl⟩ ?_
      rintro _ ⟨_, _, rfl⟩
      exact le_rfl
  refine ⟨ψ, ceSeq, x₀, fun _ ↦ zero_lt_one, ?_, continuous_const, ht, htn, ceSeq_bad_summable, ?_⟩
  · rw [Set.range_const]; exact Bornology.isBounded_singleton
  · rw [hmin, hK]; norm_num

private noncomputable def remStep (m : ℕ) : ℝ :=
  if Even m then (((m / 2 : ℕ) : ℝ) + 2) * Real.log 3
  else (1 / 4) * (1 / 2) ^ (m / 2)

private noncomputable def remSeq (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, remStep k

private lemma remSeq_props :
    IsSwitchingSeq remSeq ∧
      (∀ n : ℕ, remSeq (2 * n + 1) - remSeq (2 * n) = ((n : ℝ) + 2) * Real.log 3) ∧
      (∀ n : ℕ, remSeq (2 * n + 2) - remSeq (2 * n + 1) = (1 / 4) * (1 / 2) ^ n) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpos : ∀ k : ℕ, 0 < remStep k := fun k ↦ by
    dsimp [remStep]; split_ifs <;> positivity
  have hsub : ∀ n : ℕ, remSeq (n + 1) - remSeq n = remStep n := fun n ↦ by
    simp [remSeq, Finset.sum_range_succ]
  have hgood : ∀ n : ℕ, remSeq (2 * n + 1) - remSeq (2 * n) = ((n : ℝ) + 2) * Real.log 3 := by
    intro n
    rw [hsub (2 * n)]
    have hev : Even (2 * n) := ⟨n, by ring⟩
    have hdiv : 2 * n / 2 = n := by omega
    simp [remStep, hev, hdiv]
  have hbad : ∀ n : ℕ, remSeq (2 * n + 2) - remSeq (2 * n + 1) = (1 / 4) * (1 / 2) ^ n := by
    intro n
    have hidx : 2 * n + 2 = (2 * n + 1) + 1 := by omega
    rw [hidx, hsub (2 * n + 1)]
    have hodd : ¬ Even (2 * n + 1) := by simp
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [remStep, hodd, hdiv]
  have hsm : StrictMono remSeq := strictMono_nat_of_lt_succ fun n ↦ by linarith [hsub n, hpos n]
  refine ⟨isSwitchingSeq_iff.mpr ⟨by simp [remSeq], hsm, ?_⟩, hgood, hbad⟩
  have hge : ∀ m : ℕ, (m : ℝ) * Real.log 3 ≤ remSeq (2 * m) := by
    intro m
    induction m with
    | zero => simp [remSeq]
    | succ m ih =>
      have hg := hgood m
      have hb : 0 < remSeq (2 * m + 2) - remSeq (2 * m + 1) := by rw [hbad m]; positivity
      have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hidx, Nat.cast_add, Nat.cast_one]
      nlinarith
  refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (B / Real.log 3)
  refine ⟨2 * m, fun n hn ↦ ?_⟩
  have hBm : B ≤ (m : ℝ) * Real.log 3 := by linarith [(div_lt_iff₀ hlog3).mp hm]
  exact hBm.trans ((hge m).trans (hsm.monotone hn))

/-- Explicit influence kernel `ψ`, configuration `x₀`, bound `T > 0`, and admissible switching
sequence `t` satisfying `t (2 * n + 1) - t (2 * n) > Real.log (1 + K / ψ₀) / K` and
`t (2 * n + 2) - t (2 * n + 1) ≤ T` (as well as `< Real.log 2 / K` and summable repulsive lengths)
for which `∑ p < n, Real.log (1 - Real.exp (-K * (t (2 * p + 1) - t (2 * p))))` does not diverge to
`-∞`. -/
theorem counterexample_remark_2_3_bad_interval_bound :
    ∃ (ψ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (t : ℕ → ℝ) (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (T : ℝ),
      0 < T ∧
      (∀ p, 0 < ψ p) ∧
      Bornology.IsBounded (Set.range ψ) ∧
      Continuous ψ ∧
      IsSwitchingSeq t ∧
      (∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ) ∧
      Summable (fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1)) ∧
      (∀ n : ℕ,
        Real.log (1 + influenceSupNorm ψ /
          hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) t x₀)) / influenceSupNorm ψ <
          t (2 * n + 1) - t (2 * n)) ∧
      (∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) ≤ T) ∧
      ¬ Filter.Tendsto
        (fun n : ℕ ↦ ∑ p ∈ Finset.range n,
          Real.log (1 - Real.exp (-influenceSupNorm ψ * (t (2 * p + 1) - t (2 * p)))))
        Filter.atTop Filter.atBot := by
  obtain ⟨ht, hgood, hbad_eq⟩ := remSeq_props
  let ψ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun p ↦ max (1 / 2) (1 - ‖p.1‖)
  have hpos : ∀ p, 0 < ψ p := fun p ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
  have hle1 : ∀ p, ψ p ≤ 1 := fun p ↦ max_le (by norm_num) (by linarith [norm_nonneg p.1])
  have hbdd : Bornology.IsBounded (Set.range ψ) := by
    refine Metric.isBounded_Icc (0 : ℝ) 1 |>.subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨(hpos p).le, hle1 p⟩
  have hcont : Continuous ψ :=
    continuous_const.max (continuous_const.sub continuous_fst.norm)
  have hK : influenceSupNorm ψ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [influenceSupNorm_def]
      refine csSup_le ⟨|ψ (0, 0)|, ⟨(0, 0), rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [abs_of_pos (hpos p)]
      exact hle1 p
    · have h0 : ψ (0, 0) = 1 := by simp [ψ]; norm_num
      simpa [h0] using le_influenceSupNorm hbdd (0, 0)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  have hbad_sum : Summable (fun p : ℕ ↦ remSeq (2 * p + 2) - remSeq (2 * p + 1)) :=
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_left (1 / 4 : ℝ)).congr fun p ↦ (hbad_eq p).symm
  have hM0_ge1 : 1 ≤ hkRadiusBound (influenceSupNorm ψ) remSeq x₀ := by
    rw [hkRadiusBound_def, hK, one_mul]
    have hx0_max : (((Finset.univ.sup fun i : Fin 2 ↦ ‖x₀ i‖₊) : ℝ≥0) : ℝ) = 1 := by
      rw [← configMaxNorm_def]
      refine le_antisymm ((configMaxNorm_le_iff zero_le_one).mpr fun _ ↦ by simp [x₀, he₀_norm]) ?_
      simpa [x₀, he₀_norm] using norm_le_configMaxNorm x₀ 0
    rw [hx0_max, mul_one]
    exact Real.one_le_exp (tsum_nonneg fun p ↦ (ht.bad_pos p).le)
  have hψ₀_eq : hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) remSeq x₀) = 1 / 2 := by
    set M₀ := hkRadiusBound (influenceSupNorm ψ) remSeq x₀
    refine le_antisymm ?_ ?_
    · have h1 := hkPsiMin_le hcont (y := e₀) (z := 0)
        (he₀_norm.trans_le hM0_ge1) (by simp [zero_le_one.trans hM0_ge1])
      have heval : ψ (e₀, 0) = 1 / 2 := by simp [ψ, he₀_norm]
      exact h1.trans_eq heval
    · rw [hkPsiMin_def]
      refine le_csInf ⟨ψ (0, 0), (0, 0), ⟨by simp [zero_le_one.trans hM0_ge1],
          by simp [zero_le_one.trans hM0_ge1]⟩, rfl⟩ ?_
      rintro _ ⟨p, _, rfl⟩
      exact le_max_left _ _
  have htn : ∀ n : ℕ, remSeq (2 * n + 2) - remSeq (2 * n + 1) <
      Real.log 2 / influenceSupNorm ψ := by
    intro n
    rw [hbad_eq n, hK, div_one]
    have hpow : ((1 / 2 : ℝ) ^ n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [half_lt_log_two]
  refine ⟨ψ, remSeq, x₀, Real.log 2, Real.log_pos one_lt_two, hpos, hbdd, hcont, ht, htn,
    hbad_sum, ?_, fun n ↦ (htn n).le.trans_eq (by rw [hK, div_one]), ?_⟩
  · intro n
    rw [hψ₀_eq, hK, hgood n]
    have h3 : (1 : ℝ) + 1 / (1 / 2) = 3 := by norm_num
    rw [h3, div_one]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    nlinarith
  · intro hbot
    have hbound : ∀ n : ℕ, -1 / 3 ≤ ∑ p ∈ Finset.range n,
        Real.log (1 - Real.exp (-influenceSupNorm ψ * (remSeq (2 * p + 1) - remSeq (2 * p)))) := by
      intro n
      have hterm : ∀ p : ℕ, -2 * ((1 / 9 : ℝ) * (1 / 3) ^ p) ≤
          Real.log (1 - Real.exp (-influenceSupNorm ψ *
            (remSeq (2 * p + 1) - remSeq (2 * p)))) := by
        intro p
        rw [hK, hgood p]
        have hexp_eq : Real.exp (-1 * (((p : ℝ) + 2) * Real.log 3)) =
            (1 / 9 : ℝ) * (1 / 3) ^ p := by
          have hcast : -1 * (((p : ℝ) + 2) * Real.log 3) =
              -(((p + 2 : ℕ) : ℝ) * Real.log 3) := by push_cast; ring
          rw [hcast, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
            ← inv_pow, pow_add]
          ring
        rw [hexp_eq]
        let w : ℝ := (1 / 9) * (1 / 3) ^ p
        change -2 * w ≤ Real.log (1 - w)
        have hw_nn : 0 ≤ w := by dsimp [w]; positivity
        have hw_le : w ≤ 1 / 9 := by
          dsimp [w]
          have hp1 : ((1 / 3 : ℝ) ^ p) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        have h1w : 0 < 1 - w := by linarith
        have hinv : (1 - w)⁻¹ - 1 ≤ 2 * w := by
          rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ h1w]
          nlinarith
        have hlog_inv : -Real.log (1 - w) ≤ 2 * w := by
          rw [← Real.log_inv]
          exact (Real.log_le_sub_one_of_pos (inv_pos.mpr h1w)).trans hinv
        linarith
      have hgeom : ∑ p ∈ Finset.range n, ((1 / 9 : ℝ) * (1 / 3) ^ p) ≤ 1 / 6 := by
        have hsum_geom : Summable (fun p : ℕ ↦ (1 / 9 : ℝ) * (1 / 3) ^ p) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 9)
        calc ∑ p ∈ Finset.range n, ((1 / 9 : ℝ) * (1 / 3) ^ p)
          _ ≤ ∑' p : ℕ, ((1 / 9 : ℝ) * (1 / 3) ^ p) :=
            hsum_geom.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity
          _ = 1 / 6 := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            norm_num
      have hsum_ge : ∑ p ∈ Finset.range n, (-2 * ((1 / 9 : ℝ) * (1 / 3) ^ p)) ≤
          ∑ p ∈ Finset.range n, Real.log (1 - Real.exp (-influenceSupNorm ψ *
            (remSeq (2 * p + 1) - remSeq (2 * p)))) :=
        Finset.sum_le_sum fun p _ ↦ hterm p
      rw [← Finset.mul_sum] at hsum_ge
      linarith
    obtain ⟨N, hN⟩ := (Filter.tendsto_atBot.mp hbot (-1)).exists
    linarith [hbound N]

end Papers.arxiv_2311_13238
