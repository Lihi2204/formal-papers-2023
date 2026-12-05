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

public import Papers.arxiv_2304_06316.ThreeColorPartitionBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Units

/-!
# Explicit $k = 3$ Sine Cancellation and Main Bessel-Sum Bounds (`\ref{lem-bound-G}`)

This module establishes the $p = 1$ sine-cancellation inequality (`p1_sine_cancellation_lt`),
the $k = 3$ Kloosterman-type sum $B$ bound (`norm_sumB_three_le`), and the repaired Lemma
`\ref{lem-bound-G}` bounds on `crankThreeG1`, `crankThreeG1Coprime`, `crankThreeG2`, and
`crankThreeG1 + crankThreeG2` in Section 5 (`L1218--1285`) of
`main.tex` (`arXiv:2304.06316v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».p1_sine_cancellation_lt`
- `Papers.«arxiv-2304.06316».norm_sumB_three_le`
- `Papers.«arxiv-2304.06316».norm_crankThreeG1Coprime_le`
- `Papers.«arxiv-2304.06316».norm_crankThreeG1_le_of_prime`
- `Papers.«arxiv-2304.06316».norm_crankThreeG2_le`
- `Papers.«arxiv-2304.06316».norm_crankThreeG1_add_crankThreeG2_le`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Lemma `\ref{lem-bound-G}` (`L1230--1285`):
    `Papers.«arxiv-2304.06316».norm_sumB_three_le`,
    `Papers.«arxiv-2304.06316».norm_crankThreeG1Coprime_le`,
    `Papers.«arxiv-2304.06316».norm_crankThreeG1_le_of_prime`,
    `Papers.«arxiv-2304.06316».norm_crankThreeG2_le`,
    `Papers.«arxiv-2304.06316».norm_crankThreeG1_add_crankThreeG2_le`.

## Formalization notes

- In `main.tex` (`\eqref{M3-formula}`, `L1220`, and Lemma `\ref{lem-bound-G}`, `L1233`), for
  composite odd moduli $c$ (e.g. $c = 9$), terms with $\gcd(\beta, c) > 1$ reduce to modulus
  $c_1 = c / \gcd(\beta, c)$ with Bessel argument $\mu(n)/c_1 > \mu(n)/c$. Thus the literal
  bound holds individually for `crankThreeG1Coprime`, for `crankThreeG1` when $c$ is prime, and
  unconditionally for `crankThreeG1 + crankThreeG2` as well as for `crankThreeG2`.
-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Complex Filter Finset
open scoped BigOperators Nat Real Topology

private lemma muThree_pos {n : ℕ} (hn : 1 ≤ n) : 0 < muThree n := by
  rw [muThree_def]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hrad : 0 < 2 * (n : ℝ) - 1 / 4 := by linarith
  positivity

private lemma besselI_three_halves_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.besselI (3 / 2) x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.besselI_zero]
  · exact (Real.besselI_pos (by norm_num) hx_pos).le

/-! ### 3. $p = 1$ Sine-Cancellation Inequality and $k = 3$ Kloosterman Sum $B$ Bound -/

private noncomputable def p1BranchP (x : ℝ) (r : ℕ) : ℝ :=
  x ^ 2 / 2 + 1 / 8 - ((r : ℝ) + 1 / 2) * x

private noncomputable def p1BranchQ (x : ℝ) (r : ℕ) : ℝ :=
  x ^ 2 / 2 + 1 / 8 - 1 - (r : ℝ) * (1 - x) + x / 2

private lemma p1BranchP_eq (x : ℝ) (r : ℕ) :
    p1BranchP x r = (1 - 2 * x) ^ 2 / 8 - (r : ℝ) * x := by rw [p1BranchP]; ring

private lemma p1BranchQ_eq (x : ℝ) (r : ℕ) :
    p1BranchQ x r = p1BranchP (1 - x) (r + 1) := by rw [p1BranchQ, p1BranchP]; push_cast; ring

private lemma p1BranchP_le_zero_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x < 1)
    {r : ℕ} (hr : 1 ≤ r) : p1BranchP x r ≤ 0 := by
  rw [p1BranchP_eq]; have : (1 : ℝ) ≤ (r : ℝ) := mod_cast hr; nlinarith

private lemma four_sin_one_sub_two_lt {x : ℝ} (hx0 : 0 < x) (hx_half : x ≤ 1 / 2) :
    4 * Real.sin (Real.pi * x) * (1 - 2 * x) < 1.5 := by
  have hpi_lb := Real.pi_gt_d4; have hpi_ub := Real.pi_lt_d4
  by_cases hx18 : x ≤ 0.18
  · have := Real.sin_le (by positivity : 0 ≤ Real.pi * x)
    have : x * (1 - 2 * x) ≤ 0.1152 := by nlinarith
    nlinarith
  · by_cases hx32 : 0.32 ≤ x
    · have := Real.sin_le_one (Real.pi * x); nlinarith
    · let u : ℝ := 1 / 2 - x; let t : ℝ := Real.pi * u / 2
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have ht_pos : 0 < t := by dsimp [t]; positivity
      have ht_ub : t < 0.5027 := by dsimp [t, u]; nlinarith
      have ht_lb : 1.57075 * u ≤ t := by dsimp [t, u]; nlinarith
      have h1t : 0.9578 < 1 - t ^ 2 / 6 := by nlinarith
      have hsin_t : 1.5 * u ≤ Real.sin t := by
        have hcube := Real.sin_ge_sub_cube ht_pos.le
        have hfac : t - t ^ 3 / 6 = t * (1 - t ^ 2 / 6) := by ring
        nlinarith
      have hcos_eq : Real.cos (Real.pi * u) = 1 - 2 * Real.sin t ^ 2 := by
        have hsq := Real.sin_sq_eq_half_sub t
        rw [show 2 * t = Real.pi * u by dsimp [t]; ring] at hsq; linarith
      have hcos_le : Real.cos (Real.pi * u) ≤ 1 - 4.5 * u ^ 2 := by nlinarith
      have hsin_eq : Real.sin (Real.pi * x) = Real.cos (Real.pi * u) := by
        rw [show Real.pi * x = Real.pi / 2 - Real.pi * u by dsimp [u]; ring,
          Real.sin_pi_div_two_sub]
      have hpoly : 0 < 36 * u ^ 3 - 8 * u + 3 / 2 := by
        have heq : 36 * u ^ 3 - 8 * u + 3 / 2 =
            36 * (u - 11 / 40) ^ 2 * (u + 11 / 20) + 67 / 400 * u + 21 / 8000 := by ring
        rw [heq]; nlinarith [sq_nonneg (u - 11 / 40)]
      have h4 : 4 * Real.sin (Real.pi * x) * (1 - 2 * x) = 8 * u * Real.cos (Real.pi * u) := by
        rw [hsin_eq]; dsimp [u]; ring
      nlinarith

private lemma p1_sine_half_lt {x : ℝ} (hx0 : 0 < x) (hx_half : x ≤ 1 / 2) (M : ℕ) :
    8 * Real.sqrt 2 * Real.sin (Real.pi * x) *
      (∑ r ∈ (Finset.range M).filter (fun r ↦ 0 < p1BranchP x r),
        Real.sqrt (p1BranchP x r)) < 1.5 := by
  have hpi_ub := Real.pi_lt_d4
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  let S := (Finset.range M).filter (fun r ↦ 0 < p1BranchP x r)
  have hsq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
  by_cases hp1 : p1BranchP x 1 ≤ 0
  · have hsub : S ⊆ {0} := fun r hr ↦ Finset.mem_singleton.mpr (by
      by_contra hr0
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := mod_cast Nat.pos_of_ne_zero hr0
      have hpr := (Finset.mem_filter.mp hr).2
      rw [p1BranchP_eq] at hpr hp1; nlinarith)
    have hsum_le : ∑ r ∈ S, Real.sqrt (p1BranchP x r) ≤ (1 - 2 * x) / (2 * Real.sqrt 2) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.sqrt_nonneg _).trans_eq (by
        rw [Finset.sum_singleton, p1BranchP_eq, Nat.cast_zero, zero_mul, sub_zero,
          Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith), hsq8])
    calc _ ≤ 8 * Real.sqrt 2 * Real.sin (Real.pi * x) * ((1 - 2 * x) / (2 * Real.sqrt 2)) := by
          gcongr
      _ = 4 * Real.sin (Real.pi * x) * (1 - 2 * x) := by
          field_simp [(Real.sqrt_pos.mpr two_pos).ne']; ring
      _ < 1.5 := four_sin_one_sub_two_lt hx0 hx_half
  · push Not at hp1
    have hx086 : x < 0.086 := by
      rw [p1BranchP_eq] at hp1; by_contra hge; push Not at hge; nlinarith
    rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
    · change 8 * Real.sqrt 2 * Real.sin (Real.pi * x) * (∑ r ∈ S, Real.sqrt (p1BranchP x r)) < 1.5
      rw [hS_emp, Finset.sum_empty, mul_zero]; norm_num
    · have h12x : 0 < 1 - 2 * x := by linarith
      let A : ℝ := (1 - 2 * x) ^ 2 / 8; let R : ℕ := S.max' hS_ne
      have hA : 0 < A := by dsimp [A]; positivity
      have hR_pos : 0 < A - (R : ℝ) * x := by
        have := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2; rwa [p1BranchP_eq] at this
      let F : ℝ → ℝ := fun t ↦ -(2 / (3 * x)) * (A - t * x) ^ (3 / 2 : ℝ)
      have hstep : ∀ k ∈ Finset.range R,
          Real.sqrt (A - ((k : ℝ) + 1) * x) ≤ F ((k : ℝ) + 1) - F (k : ℝ) := fun k hk ↦ by
        have hkR : (k : ℝ) + 1 ≤ (R : ℝ) := mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        have hderiv : ∀ t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
            HasDerivAt F (Real.sqrt (A - t * x)) t := fun t ht ↦ by
          have hpos : 0 < A - t * x := by nlinarith [ht.2]
          have h2 := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hpos.ne')).comp t
            (by simpa using ((hasDerivAt_id t).mul_const x).const_sub A)
          refine (h2.const_mul (-(2 / (3 * x)))).congr_deriv ?_
          rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
          field_simp [hx0.ne']
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F (fun t ↦ Real.sqrt (A - t * x))
          (by linarith : (k : ℝ) < (k : ℝ) + 1)
          (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
        rw [show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, div_one] at hslope
        rw [← hslope]; exact Real.sqrt_le_sqrt (by nlinarith [hξ.2])
      have hsum_A : ∑ r ∈ S, Real.sqrt (p1BranchP x r) ≤
          Real.sqrt A + 2 / (3 * x) * A ^ (3 / 2 : ℝ) := by
        have htele : ∑ k ∈ Finset.range R, Real.sqrt (A - ((k : ℝ) + 1) * x) ≤
            2 / (3 * x) * A ^ (3 / 2 : ℝ) := by
          calc _ ≤ ∑ k ∈ Finset.range R, (F ((k + 1 : ℕ) : ℝ) - F (k : ℝ)) :=
                Finset.sum_le_sum fun k hk ↦ by push_cast; exact hstep k hk
            _ = F (R : ℝ) - F 0 := by simpa using Finset.sum_range_sub (fun k : ℕ ↦ F (k : ℝ)) R
            _ ≤ -F 0 := by
                have hFR : F (R : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
                  (neg_nonpos.mpr (by positivity)) (by positivity)
                linarith
            _ = 2 / (3 * x) * A ^ (3 / 2 : ℝ) := by dsimp [F]; simp
        calc ∑ r ∈ S, Real.sqrt (p1BranchP x r)
            ≤ ∑ r ∈ Finset.range (R + 1), Real.sqrt (p1BranchP x r) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun r hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S r hr)))
                fun _ _ _ ↦ Real.sqrt_nonneg _
          _ = (∑ k ∈ Finset.range R, Real.sqrt (A - ((k : ℝ) + 1) * x)) +
                Real.sqrt (A - (0 : ℕ) * x) := by
              rw [Finset.sum_range_succ']; simp_rw [p1BranchP_eq]; push_cast; rfl
          _ ≤ _ := by simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith
      have hsqA : Real.sqrt A = (1 - 2 * x) / (2 * Real.sqrt 2) := by
        dsimp [A]; rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith), hsq8]
      have hA32 : A ^ (3 / 2 : ℝ) = A * Real.sqrt A := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hA, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      have hprod_eq : 8 * Real.sqrt 2 * (Real.pi * x) *
            (Real.sqrt A + 2 / (3 * x) * A ^ (3 / 2 : ℝ)) =
          Real.pi * (1 / 3 + (2 * x - 4 * x ^ 2) - 8 / 3 * x ^ 3) := by
        rw [hA32, hsqA]; dsimp [A]; field_simp [hx0.ne', (Real.sqrt_pos.mpr two_pos).ne']; ring
      have hsin_le := Real.sin_le (by positivity : 0 ≤ Real.pi * x)
      have hpoly : 2 * x - 4 * x ^ 2 < 0.142416 := by nlinarith
      have hx3 : 0 < 8 / 3 * x ^ 3 := by positivity
      calc _ ≤ 8 * Real.sqrt 2 * (Real.pi * x) * (Real.sqrt A + 2 / (3 * x) * A ^ (3 / 2 : ℝ)) := by
            gcongr
        _ = Real.pi * (1 / 3 + (2 * x - 4 * x ^ 2) - 8 / 3 * x ^ 3) := hprod_eq
        _ < 3.1416 * (1 / 3 + 0.142416) := by nlinarith [Real.pi_pos]
        _ < 1.5 := by norm_num

/-- Key $p = 1$ sine-cancellation bound for the $k = 3$ second main Bessel sum (`\ref{lem-bound-G}`
repaired): for every $0 < x < 1$ and $M \in \mathbb{N}$,
$8\sqrt{2}\sin(\pi x)\bigl(\sum_{\delta^+ > 0} \sqrt{\delta^+} +
\sum_{\delta^- > 0} \sqrt{\delta^-}\bigr) < 1.5$. -/
theorem p1_sine_cancellation_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (M : ℕ) :
    8 * Real.sqrt 2 * Real.sin (Real.pi * x) *
      ((∑ r ∈ (Finset.range M).filter
          (fun r : ℕ ↦ 0 < x ^ 2 / 2 + 1 / 8 - ((r : ℝ) + 1 / 2) * x),
          Real.sqrt (x ^ 2 / 2 + 1 / 8 - ((r : ℝ) + 1 / 2) * x)) +
       (∑ r ∈ (Finset.range M).filter
          (fun r : ℕ ↦ 0 < x ^ 2 / 2 + 1 / 8 - 1 - (r : ℝ) * (1 - x) + x / 2),
          Real.sqrt (x ^ 2 / 2 + 1 / 8 - 1 - (r : ℝ) * (1 - x) + x / 2))) < 1.5 := by
  change 8 * Real.sqrt 2 * Real.sin (Real.pi * x) *
      ((∑ r ∈ (Finset.range M).filter (fun r ↦ 0 < p1BranchP x r), Real.sqrt (p1BranchP x r)) +
       (∑ r ∈ (Finset.range M).filter (fun r ↦ 0 < p1BranchQ x r), Real.sqrt (p1BranchQ x r))) <
    1.5
  by_cases hx_half : x ≤ 1 / 2
  · have hQ_empty : (Finset.range M).filter (fun r ↦ 0 < p1BranchQ x r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r _ ↦ by
        rw [p1BranchQ_eq]
        exact not_lt.mpr (p1BranchP_le_zero_of_half_le (by linarith) (by linarith) (by omega))
    rw [hQ_empty, Finset.sum_empty, add_zero]; exact p1_sine_half_lt hx0 hx_half M
  · push Not at hx_half
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp; norm_num
    · let y : ℝ := 1 - x
      have hy0 : 0 < y := by dsimp [y]; linarith
      have hy_half : y ≤ 1 / 2 := by dsimp [y]; linarith
      have hsin_sym : Real.sin (Real.pi * x) = Real.sin (Real.pi * y) := by
        rw [show Real.pi * x = Real.pi - Real.pi * y by dsimp [y]; ring, Real.sin_pi_sub]
      let T := (Finset.range (M + 1)).filter (fun r ↦ 0 < p1BranchP y r)
      have h0_mem : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        rw [p1BranchP_eq]; simp only [Nat.cast_zero, zero_mul, sub_zero]
        have : 1 - 2 * y ≠ 0 := by dsimp [y]; linarith
        positivity⟩
      have hP_sub : (Finset.range M).filter (fun r ↦ 0 < p1BranchP x r) ⊆ {0} := fun r hr ↦
        Finset.mem_singleton.mpr (by
          by_contra hr0
          linarith [p1BranchP_le_zero_of_half_le hx_half.le hx1 (Nat.pos_of_ne_zero hr0),
            (Finset.mem_filter.mp hr).2])
      have hP_le : (∑ r ∈ (Finset.range M).filter (fun r ↦ 0 < p1BranchP x r),
            Real.sqrt (p1BranchP x r)) ≤ Real.sqrt (p1BranchP y 0) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ Real.sqrt_nonneg _).trans_eq (by
          rw [Finset.sum_singleton, p1BranchP_eq, p1BranchP_eq]
          simp only [Nat.cast_zero, zero_mul, sub_zero]; congr 1; dsimp [y]; ring)
      have hQ_le : (∑ r ∈ (Finset.range M).filter (fun r ↦ 0 < p1BranchQ x r),
            Real.sqrt (p1BranchQ x r)) ≤ ∑ r ∈ T.erase 0, Real.sqrt (p1BranchP y r) := by
        have hrew : (∑ r ∈ (Finset.range M).filter (fun r ↦ 0 < p1BranchQ x r),
              Real.sqrt (p1BranchQ x r)) =
            ∑ r ∈ ((Finset.range M).filter (fun r ↦ 0 < p1BranchP y (r + 1))).image (· + 1),
              Real.sqrt (p1BranchP y r) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
          exact Finset.sum_congr (Finset.filter_congr fun r _ ↦ by rw [p1BranchQ_eq])
            fun r _ ↦ by rw [p1BranchQ_eq]
        rw [hrew]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) fun _ _ _ ↦ Real.sqrt_nonneg _
        rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
        rw [Finset.mem_filter, Finset.mem_range] at hk
        exact Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk.2⟩⟩
      have hsum_comb :
          (∑ r ∈ (Finset.range M).filter (fun r ↦ 0 < p1BranchP x r), Real.sqrt (p1BranchP x r)) +
          (∑ r ∈ (Finset.range M).filter (fun r ↦ 0 < p1BranchQ x r), Real.sqrt (p1BranchQ x r)) ≤
          ∑ r ∈ T, Real.sqrt (p1BranchP y r) := by
        linarith [Finset.add_sum_erase T (fun r ↦ Real.sqrt (p1BranchP y r)) h0_mem]
      have hsin_nn : 0 ≤ Real.sin (Real.pi * y) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      calc 8 * Real.sqrt 2 * Real.sin (Real.pi * x) * _
          ≤ 8 * Real.sqrt 2 * Real.sin (Real.pi * y) * ∑ r ∈ T, Real.sqrt (p1BranchP y r) := by
            rw [hsin_sym]; gcongr
        _ < 1.5 := p1_sine_half_lt hy0 hy_half (M + 1)

private lemma sum_coprimeResidues_eq_sum_units_real {p : ℕ} [NeZero p] (f : ℕ → ℝ) :
    ∑ h ∈ coprimeResidues p, f h = ∑ w : (ZMod p)ˣ, f (w : ZMod p).val := by
  symm
  refine Finset.sum_bij (fun (w : (ZMod p)ˣ) _ ↦ (w : ZMod p).val) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro w _; rw [coprimeResidues_def, Finset.mem_filter, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime w⟩
  · intro w₁ _ w₂ _ heq; exact Units.ext (ZMod.val_injective p heq)
  · intro h hh; rw [coprimeResidues_def, Finset.mem_filter, Finset.mem_range] at hh
    refine ⟨ZMod.unitOfCoprime h hh.2, Finset.mem_univ _, ?_⟩
    change (h : ZMod p).val = h; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hh.1]

/-- Kloosterman-type sum $B$ bound (`\ref{lem-bound-G}`, `L1250–1268`): for odd $c_1 \ge 3$,
$\gcd(\beta_1, c_1) = 1$, and $c_1 \mid p$ with $1 \le p$,
$\|B_{\beta_1, c_1, p, 3}(-n, 0)\| \le 0.5408 \, p \, c_1$. -/
theorem norm_sumB_three_le {β₁ c₁ p n : ℕ} (hc₁_odd : Odd c₁) (hc₁ : 3 ≤ c₁)
    (hcop : Nat.Coprime β₁ c₁) (hcp : c₁ ∣ p) (hp : 1 ≤ p) :
    ‖sumB (β₁ : ℤ) c₁ p 3 (-n) 0‖ ≤ 0.5408 * (p : ℝ) * (c₁ : ℝ) := by
  have : NeZero p := ⟨by omega⟩; have : NeZero c₁ := ⟨by omega⟩
  have hnorm_le : ‖sumB (β₁ : ℤ) c₁ p 3 (-n) 0‖ ≤
      ∑ h ∈ coprimeResidues p,
        (|Real.sin (Real.pi * (β₁ : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c₁ : ℝ))|)⁻¹ := by
    rw [sumB_def, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hsin1 : |Real.sin (Real.pi * ((β₁ : ℤ) : ℝ) / (c₁ : ℝ))| ≤ 1 :=
      Real.abs_sin_le_one _
    calc _ ≤ 1 * ‖∑ h ∈ coprimeResidues p, _‖ := by gcongr
      _ = ‖∑ h ∈ coprimeResidues p, _‖ := one_mul _
      _ ≤ ∑ h ∈ coprimeResidues p, _ := norm_sum_le _ _
      _ = ∑ h ∈ coprimeResidues p, _ := Finset.sum_congr rfl fun h _ ↦ by
          rw [norm_mul, norm_mul, norm_div, norm_pow, norm_dedekindOmega, one_pow,
            Complex.norm_real, Real.norm_eq_abs, one_div]
          have he1 : ‖Complex.exp (-Real.pi * Complex.I * ((β₁ : ℤ) : ℂ) ^ 2 *
                (reducedP1 p c₁ : ℂ) * (modNegInv (h : ℤ) p : ℂ) / (c₁ : ℂ))‖ = 1 := by
            rw [show -Real.pi * Complex.I * ((β₁ : ℤ) : ℂ) ^ 2 * (reducedP1 p c₁ : ℂ) *
                (modNegInv (h : ℤ) p : ℂ) / (c₁ : ℂ) = (((-Real.pi * (β₁ : ℝ) ^ 2 *
                (reducedP1 p c₁ : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c₁ : ℝ) : ℝ)) : ℂ) *
                Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
          have he2 : ‖Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                (((-n : ℤ) : ℂ) * (h : ℂ) + ((0 : ℤ) : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ =
                1 := by
            rw [show 2 * Real.pi * Complex.I / (p : ℂ) *
                (((-n : ℤ) : ℂ) * (h : ℂ) + ((0 : ℤ) : ℂ) * (modNegInv (h : ℤ) p : ℂ)) =
                (((2 * Real.pi / (p : ℝ) * ((-n : ℝ) * (h : ℝ)) : ℝ) : ℂ)) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I]
          rw [he1, he2, mul_one, mul_one]; simp only [Int.cast_natCast]
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hcp (ZMod.unitOfCoprime β₁ hcop)
  have hinv_inv : ∀ w : (ZMod p)ˣ, (-u) * ((-u) * w⁻¹)⁻¹ = w := fun w ↦ by
    rw [mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel, mul_one]
  let e : (ZMod p)ˣ ≃ (ZMod p)ˣ :=
    { toFun := fun w ↦ (-u) * w⁻¹, invFun := fun w ↦ (-u) * w⁻¹,
      left_inv := hinv_inv, right_inv := hinv_inv }
  let psi : ZMod p →+* ZMod c₁ := ZMod.castHom hcp (ZMod c₁)
  have hpsi_u : psi (u : ZMod p) = (β₁ : ZMod c₁) := by
    have h1 := congrArg (fun x : (ZMod c₁)ˣ ↦ (x : ZMod c₁)) hu
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at h1
    simpa [psi, ZMod.castHom_apply] using h1
  have hc1R : (c₁ : ℝ) ≠ 0 := by positivity
  have hsum_eq :
      (∑ h ∈ coprimeResidues p,
          (|Real.sin (Real.pi * (β₁ : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c₁ : ℝ))|)⁻¹) =
        ∑ h ∈ coprimeResidues p, (|Real.sin (Real.pi * (h : ℝ) / (c₁ : ℝ))|)⁻¹ := by
    rw [sum_coprimeResidues_eq_sum_units_real, sum_coprimeResidues_eq_sum_units_real,
      ← Fintype.sum_equiv e _ (fun w ↦ (|Real.sin (Real.pi * ((w : ZMod p).val : ℝ) /
        (c₁ : ℝ))|)⁻¹) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    let h : ℕ := (w : ZMod p).val
    let h₂ : ℕ := ((e w : (ZMod p)ˣ) : ZMod p).val
    have hmod_c : (h : ℤ) * modNegInv (h : ℤ) p ≡ -1 [ZMOD (c₁ : ℤ)] :=
      (mul_modNegInv_modEq_neg_one
        (by simpa [Int.gcd_def] using (ZMod.val_coe_unit_coprime w).gcd_eq_one)).of_dvd
        (Int.ofNat_dvd.mpr hcp)
    have hcast_prod : (h : ZMod c₁) * (modNegInv (h : ℤ) p : ZMod c₁) = -1 := by
      simpa using (ZMod.intCast_eq_intCast_iff (h * modNegInv (h : ℤ) p) (-1) c₁).mpr hmod_c
    have hpsi_val : ∀ x : (ZMod p)ˣ, ((x : ZMod p).val : ZMod c₁) = psi (x : ZMod p) :=
      fun x ↦ by rw [← map_natCast psi, ZMod.natCast_zmod_val]
    let w₁ : ZMod c₁ := psi (w : ZMod p)
    let w₁' : ZMod c₁ := psi ((w⁻¹ : (ZMod p)ˣ) : ZMod p)
    have hw_prod : w₁' * w₁ = 1 := by
      dsimp [w₁, w₁']; rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have hw_c : (h : ZMod c₁) = w₁ := hpsi_val w
    have hw₂_c : (h₂ : ZMod c₁) = -((β₁ : ZMod c₁) * w₁') := by
      rw [hpsi_val (e w)]
      change psi (((-u) * w⁻¹ : (ZMod p)ˣ) : ZMod p) = -((β₁ : ZMod c₁) * w₁')
      rw [Units.val_mul, Units.val_neg, map_mul, map_neg, hpsi_u, neg_mul]
    have hinv_c : (modNegInv (h : ℤ) p : ZMod c₁) = -w₁' := by
      rw [hw_c] at hcast_prod
      calc (modNegInv (h : ℤ) p : ZMod c₁)
          = (w₁' * w₁) * (modNegInv (h : ℤ) p : ZMod c₁) := by rw [hw_prod, one_mul]
        _ = w₁' * (w₁ * (modNegInv (h : ℤ) p : ZMod c₁)) := by rw [mul_assoc]
        _ = -w₁' := by rw [hcast_prod, mul_neg, mul_one]
    have hcongr_c : ((β₁ : ℤ) * modNegInv (h : ℤ) p : ℤ) ≡ (h₂ : ℤ) [ZMOD (c₁ : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rw [hinv_c, hw₂_c]; ring
    obtain ⟨k, hk⟩ := hcongr_c.symm.dvd
    have hkR : (β₁ : ℝ) * (modNegInv (h : ℤ) p : ℝ) - (h₂ : ℝ) = (c₁ : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    have harg : Real.pi * (β₁ : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c₁ : ℝ) =
        Real.pi * (h₂ : ℝ) / (c₁ : ℝ) + (k : ℝ) * Real.pi := by
      field_simp [hc1R]; linarith
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hciol := sum_inv_abs_sin_le (by omega : 0 < p) hc₁_odd hc₁ hcp
  have hlog := one_add_log_div_pi_lt (by exact_mod_cast hc₁ : (3 : ℝ) ≤ (c₁ : ℝ))
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
  calc ‖sumB (β₁ : ℤ) c₁ p 3 (-n) 0‖
      ≤ ∑ h ∈ coprimeResidues p, (|Real.sin (Real.pi * (h : ℝ) / (c₁ : ℝ))|)⁻¹ := hsum_eq ▸ hnorm_le
    _ ≤ 2 * (p : ℝ) * ((1 + Real.log (((c₁ : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24))) :=
        hciol.trans_eq (by ring)
    _ ≤ 2 * (p : ℝ) * (0.2704 * (c₁ : ℝ)) := by gcongr
    _ = 0.5408 * (p : ℝ) * (c₁ : ℝ) := by ring

/-! ### 4. Repaired Lemma `\ref{lem-bound-G}` for $G_1$ and $G_2$ -/

private lemma norm_cexp_phase (a β c : ℕ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ))‖ = 1 := by
  rw [show -2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ) =
      (((-2 * Real.pi * (a : ℝ) * (β : ℝ) / (c : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_sumD_le (a : ℤ) (c p k : ℕ) (n m : ℤ) : ‖sumD a c p k n m‖ ≤ (p : ℝ) := by
  rw [sumD_def, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ h ∈ coprimeResidues p,
      ‖dedekindOmega (h : ℤ) p ^ k * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ = 1 := fun h _ ↦ by
    rw [norm_mul, norm_pow, norm_dedekindOmega, one_pow, one_mul,
      show 2 * Real.pi * Complex.I / (p : ℂ) *
          ((n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)) =
          (((2 * Real.pi / (p : ℝ) * ((n : ℝ) * (h : ℝ) +
            (m : ℝ) * (modNegInv (h : ℤ) p : ℝ)) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, coprimeResidues_def]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range p)

private lemma deltaZero_three_pos {c : ℕ} (hc : 3 ≤ c) : 0 < deltaZero c 3 := by
  rcases eq_or_lt_of_le hc with rfl | hc4
  · rw [deltaZero_def]; norm_num
  · exact deltaZero_pos (Or.inr ⟨hc4, le_rfl⟩)

private lemma rpow_three_quarter_mul_quarter_inv {x : ℝ} (hx : 0 < x) :
    (x ^ (3 / 4 : ℝ))⁻¹ * (x ^ (1 / 4 : ℝ))⁻¹ = x⁻¹ := by
  rw [← Real.inv_rpow hx.le, ← Real.inv_rpow hx.le, ← Real.rpow_add (inv_pos.mpr hx)]; norm_num

private lemma gcd_reduced_odd_ge_three {β c : ℕ} (hc_odd : Odd c) (hβ1 : 1 ≤ β) (hβc : β < c) :
    let g := Nat.gcd β c
    let c₁ := c / g
    1 < c₁ ∧ Odd c₁ ∧ 3 ≤ c₁ ∧ c₁ ≤ c := by
  intro g c₁
  have h1 : c₁ * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right β c)
  have hgb : g ≤ β := Nat.le_of_dvd hβ1 (Nat.gcd_dvd_left β c)
  have hc1_gt1 : 1 < c₁ := by
    by_contra hle1
    have hc1_le1 : c₁ ≤ 1 := not_lt.mp hle1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1_le1 with hc0 | hc1
    · rw [hc0, zero_mul] at h1; omega
    · rw [hc1, one_mul] at h1; omega
  have hc1_odd : Odd c₁ := (Nat.odd_mul.mp (h1.symm ▸ hc_odd)).1
  have hc1_ge3 : 3 ≤ c₁ := by obtain ⟨k, hk⟩ := hc1_odd; omega
  exact ⟨hc1_gt1, hc1_odd, hc1_ge3, Nat.div_le_self c g⟩

private lemma norm_rootSigmaOneMain_three_le {β₁ c₁ n : ℕ} (hc₁_odd : Odd c₁) (hc₁ : 3 ≤ c₁)
    (hcop : Nat.Coprime β₁ c₁) (hn : 1 ≤ n) :
    ‖rootSigmaOneMain 3 β₁ c₁ n‖ ≤
      1.0816 * Real.sqrt (c₁ : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
        Real.exp (muThree n / (c₁ : ℝ)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have h8n1 : (0 : ℝ) < 8 * (n : ℝ) - 1 := by linarith
  have h24n : 0 < 24 * (n : ℝ) - 3 := by linarith
  have hμ : 0 < muThree n := muThree_pos hn
  have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := by positivity
  let S := (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c₁ ∣ p)
  rw [rootSigmaOneMain_eq_besselSum (by decide : 3 ≤ 12) hn]
  simp only [Nat.cast_ofNat]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have hpref : |((3 : ℝ) / (24 * (n : ℝ) - 3)) ^ ((3 : ℝ) / 4)| =
      ((8 * (n : ℝ) - 1) ^ (3 / 4 : ℝ))⁻¹ := by
    have hdiv : (3 : ℝ) / (24 * (n : ℝ) - 3) = (8 * (n : ℝ) - 1)⁻¹ := by
      rw [show 24 * (n : ℝ) - 3 = 3 * (8 * (n : ℝ) - 1) by ring,
        div_mul_cancel_left₀ (by norm_num : (3 : ℝ) ≠ 0)]
    rw [abs_of_nonneg (Real.rpow_nonneg (div_nonneg (by norm_num) h24n.le) _), hdiv,
      Real.inv_rpow h8n1.le]
  have hI_ub : Real.besselI (3 / 2) (muThree n / (c₁ : ℝ)) ≤
      Real.exp (muThree n / (c₁ : ℝ)) * Real.sqrt (c₁ : ℝ) /
        (Real.pi * (8 * (n : ℝ) - 1) ^ (1 / 4 : ℝ)) := by
    refine (besselI_three_halves_le (div_pos hμ hc1_pos)).trans_eq ?_
    have hrad : 2 * Real.pi * (muThree n / (c₁ : ℝ)) =
        Real.pi ^ 2 * Real.sqrt (8 * (n : ℝ) - 1) / (c₁ : ℝ) := by
      rw [muThree_def, show 2 * (n : ℝ) - 1 / 4 = (8 * (n : ℝ) - 1) * (1 / 2 : ℝ) ^ 2 by ring,
        Real.sqrt_mul h8n1.le, Real.sqrt_sq (by norm_num)]; ring
    have hsq : Real.sqrt (2 * Real.pi * (muThree n / (c₁ : ℝ))) =
        Real.pi * (8 * (n : ℝ) - 1) ^ (1 / 4 : ℝ) / Real.sqrt (c₁ : ℝ) := by
      rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg Real.pi),
        Real.sqrt_sq Real.pi_pos.le, Real.sqrt_eq_rpow (8 * (n : ℝ) - 1),
        Real.sqrt_eq_rpow ((8 * (n : ℝ) - 1) ^ (1 / 2 : ℝ)), ← Real.rpow_mul h8n1.le]; norm_num
    rw [hsq, div_div_eq_mul_div]
  have hterm : ∀ p ∈ S,
      ‖sumB (β₁ : ℤ) c₁ p 3 (-n) 0 / (p : ℂ) *
          (Real.besselI ((3 : ℝ) / 2)
            (Real.pi * Real.sqrt (3 * (24 * (n : ℝ) - 3)) / (6 * (p : ℝ))) : ℂ)‖ ≤
        0.5408 * (c₁ : ℝ) * (Real.exp (muThree n / (c₁ : ℝ)) * Real.sqrt (c₁ : ℝ) /
          (Real.pi * (8 * (n : ℝ) - 1) ^ (1 / 4 : ℝ))) := fun p hp ↦ by
    have hp_mem := Finset.mem_filter.mp hp
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_mem.1).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have harg_eq : Real.pi * Real.sqrt (3 * (24 * (n : ℝ) - 3)) / (6 * (p : ℝ)) =
        muThree n / (p : ℝ) := by
      rw [muThree_def, show (3 : ℝ) * (24 * (n : ℝ) - 3) = 36 * (2 * (n : ℝ) - 1 / 4) by ring,
        Real.sqrt_mul (by norm_num),
        show Real.sqrt 36 = 6 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    have hI_mono : Real.besselI (3 / 2) (muThree n / (p : ℝ)) ≤
        Real.besselI (3 / 2) (muThree n / (c₁ : ℝ)) :=
      (strictMonoOn_besselI (by norm_num : (0 : ℝ) ≤ 3 / 2)).monotoneOn
        (Set.mem_Ioi.mpr (div_pos hμ hp_pos)) (Set.mem_Ioi.mpr (div_pos hμ hc1_pos))
        (div_le_div_of_nonneg_left hμ.le hc1_pos (mod_cast Nat.le_of_dvd hp1 hp_mem.2))
    have hB_le : ‖sumB (β₁ : ℤ) c₁ p 3 (-n) 0 / (p : ℂ)‖ ≤ 0.5408 * (c₁ : ℝ) := by
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hp_pos]
      exact (norm_sumB_three_le hc₁_odd hc₁ hcop hp_mem.2 hp1).trans_eq (by ring)
    have hIp_nn : 0 ≤ Real.besselI (3 / 2) (muThree n / (p : ℝ)) :=
      (Real.besselI_pos (x := muThree n / (p : ℝ)) (by norm_num) (div_pos hμ hp_pos)).le
    rw [norm_mul, harg_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hIp_nn]
    calc _ ≤ (0.5408 * (c₁ : ℝ)) * Real.besselI (3 / 2) (muThree n / (c₁ : ℝ)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hI_ub (by positivity)
  have hcard : (S.card : ℝ) ≤ Real.sqrt (n : ℝ) / (c₁ : ℝ) := by
    have hsub : S ⊆ (Finset.Icc 1 (Nat.sqrt n / c₁)).image (c₁ * ·) := fun p hp ↦ by
      rcases (Finset.mem_filter.mp hp).2 with ⟨q, rfl⟩
      have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hq0; have : q = 0 := by omega
        subst this; omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hpI.2)
    have hcard_nat : S.card ≤ Nat.sqrt n / c₁ :=
      (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
    have hdiv_le : ((Nat.sqrt n / c₁ : ℕ) : ℝ) ≤ (Nat.sqrt n : ℝ) / (c₁ : ℝ) :=
      (le_div_iff₀ hc1_pos).mpr (mod_cast Nat.div_mul_le_self (Nat.sqrt n) c₁)
    exact (mod_cast hcard_nat : (S.card : ℝ) ≤ _).trans
      (hdiv_le.trans (div_le_div_of_nonneg_right
        (Real.le_sqrt_of_sq_le (by exact_mod_cast (show Nat.sqrt n ^ 2 ≤ n by
          simpa [sq] using Nat.sqrt_le n))) hc1_pos.le))
  calc _ ≤ 2 * Real.pi * ((8 * (n : ℝ) - 1) ^ (3 / 4 : ℝ))⁻¹ *
        ((Real.sqrt (n : ℝ) / (c₁ : ℝ)) * (0.5408 * (c₁ : ℝ) *
          (Real.exp (muThree n / (c₁ : ℝ)) * Real.sqrt (c₁ : ℝ) /
            (Real.pi * (8 * (n : ℝ) - 1) ^ (1 / 4 : ℝ))))) := by
        rw [hpref]; gcongr
        calc ‖∑ p ∈ S, _‖ ≤ ∑ p ∈ S, _ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ S, _ := Finset.sum_le_sum hterm
          _ = (S.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 1.0816 * Real.sqrt (c₁ : ℝ) * Real.sqrt (n : ℝ) *
          (((8 * (n : ℝ) - 1) ^ (3 / 4 : ℝ))⁻¹ * ((8 * (n : ℝ) - 1) ^ (1 / 4 : ℝ))⁻¹) *
          Real.exp (muThree n / (c₁ : ℝ)) := by field_simp [Real.pi_pos.ne', hc1_pos.ne']; ring
    _ = 1.0816 * Real.sqrt (c₁ : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
          Real.exp (muThree n / (c₁ : ℝ)) := by
        rw [rpow_three_quarter_mul_quarter_inv h8n1, div_eq_mul_inv]; ring

/-- Coprime-part bound for `crankThreeG1` (`\ref{lem-bound-G}`, `L1233`) for all odd `3 ≤ c` and
all `1 ≤ n`. -/
theorem norm_crankThreeG1Coprime_le (a : ℕ) {c n : ℕ} (hc_odd : Odd c) (hc : 3 ≤ c)
    (hn : 1 ≤ n) :
    ‖crankThreeG1Coprime a c n‖ ≤
      1.0816 * (c : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
        Real.exp (muThree n / (c : ℝ)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have h8n1 : 0 < 8 * (n : ℝ) - 1 := by linarith
  have hterm : ∀ β ∈ (Finset.Ico 1 c).filter (fun β ↦ Nat.Coprime β c),
      ‖Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          rootSigmaOneMain 3 β c n‖ ≤
        1.0816 * Real.sqrt (c : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
          Real.exp (muThree n / (c : ℝ)) := fun β hβ ↦ by
    rw [norm_mul, norm_cexp_phase, one_mul]
    exact norm_rootSigmaOneMain_three_le hc_odd hc (Finset.mem_filter.mp hβ).2 hn
  have hcard : (((Finset.Ico 1 c).filter (fun β ↦ Nat.Coprime β c)).card : ℝ) ≤ (c : ℝ) :=
    mod_cast ((Finset.card_filter_le _ _).trans (by simp))
  have hc12_le : Real.sqrt (c : ℝ) ≤ (c : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (mod_cast (by omega : 1 ≤ c)) (by norm_num)
  let B : ℝ := 1.0816 * Real.sqrt (c : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
    Real.exp (muThree n / (c : ℝ))
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  rw [crankThreeG1Coprime_def, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (c : ℝ)) * ‖∑ β ∈ _, _‖
      ≤ (1 / (c : ℝ)) * ∑ β ∈ _, _ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (c : ℝ)) * ∑ _β ∈ _, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (((Finset.Ico 1 c).filter (fun β ↦ Nat.Coprime β c)).card : ℝ) / (c : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right ((div_le_one hc_pos).mpr hcard) hB_nn
    _ ≤ _ := by rw [one_mul]; dsimp [B]; gcongr

/-- Literal Lemma `\ref{lem-bound-G}` $G_1$ bound (`L1233`) whenever `c` is an odd prime. -/
theorem norm_crankThreeG1_le_of_prime (a : ℕ) {c n : ℕ} (hc_odd : Odd c) (hc_prime : Nat.Prime c)
    (hn : 1 ≤ n) :
    ‖crankThreeG1 a c n‖ ≤
      1.0816 * (c : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
        Real.exp (muThree n / (c : ℝ)) := by
  have hc3 : 3 ≤ c := by
    have := hc_prime.two_le
    have : c ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hc_odd
    omega
  have heq : crankThreeG1 a c n = crankThreeG1Coprime a c n := by
    rw [crankThreeG1_def, crankThreeG1Coprime_def]
    have hcop : ∀ β ∈ Finset.Ico 1 c, Nat.Coprime β c := fun β hβ ↦
      (hc_prime.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp hβ).1 (Finset.mem_Ico.mp hβ).2)).symm
    rw [Finset.filter_eq_self.mpr hcop]
    congr 1; refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [(hcop β hβ).gcd_eq_one, Nat.div_one, Nat.div_one]
  exact heq ▸ norm_crankThreeG1Coprime_le a hc_odd hc3 hn

private noncomputable def crankG2AbsP (β₁ c₁ p n : ℕ) : ℝ :=
  (∑ r ∈ (Finset.range (3 * c₁ + 1)).filter (fun r ↦ 0 < deltaPlus (β₁ : ℤ) c₁ p r 3),
    deltaPlus (β₁ : ℤ) c₁ p r 3 ^ (3 / 4 : ℝ) *
      Real.besselI (3 / 2)
        (2 * Real.sqrt (2 * deltaPlus (β₁ : ℤ) c₁ p r 3) * muThree n / (p : ℝ))) +
  (∑ r ∈ (Finset.range (3 * c₁ + 1)).filter (fun r ↦ 0 < deltaMinus (β₁ : ℤ) c₁ p r 3),
    deltaMinus (β₁ : ℤ) c₁ p r 3 ^ (3 / 4 : ℝ) *
      Real.besselI (3 / 2)
        (2 * Real.sqrt (2 * deltaMinus (β₁ : ℤ) c₁ p r 3) * muThree n / (p : ℝ)))

private lemma crankG2AbsP_nonneg (β₁ c₁ p n : ℕ) : 0 ≤ crankG2AbsP β₁ c₁ p n := by
  have hterm : ∀ {δ : ℝ}, 0 < δ → 0 ≤ δ ^ (3 / 4 : ℝ) *
      Real.besselI (3 / 2) (2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ)) := fun {δ} hδ ↦ by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · exact mul_nonneg (by positivity)
        (besselI_three_halves_nonneg (by
          have : 0 ≤ muThree n := by rw [muThree_def]; positivity
          positivity))
  exact add_nonneg (Finset.sum_nonneg fun r hr ↦ hterm (Finset.mem_filter.mp hr).2)
    (Finset.sum_nonneg fun r hr ↦ hterm (Finset.mem_filter.mp hr).2)

private lemma norm_crankG2_branch_le (β₁ : ℤ) (c₁ p n : ℕ) (m : ℤ) {δ : ℝ} (hp : 1 ≤ p)
    (hn : 1 ≤ n) (hδ : 0 < δ) :
    ‖((δ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * sumD β₁ c₁ p 3 (-n) m / (p : ℂ) *
        (Real.besselI (3 / 2) (2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ)) : ℂ)‖ ≤
      δ ^ (3 / 4 : ℝ) * Real.besselI (3 / 2) (2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hμ := muThree_pos hn
  have hI_nn := besselI_three_halves_nonneg (by positivity :
    0 ≤ 2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ))
  rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hI_nn]
  have hD : ‖sumD β₁ c₁ p 3 (-n) m‖ / (p : ℝ) ≤ 1 :=
    (div_le_one hp_pos).mpr (norm_sumD_le _ _ _ _ _ _)
  calc δ ^ (3 / 4 : ℝ) * ‖sumD β₁ c₁ p 3 (-n) m‖ / (p : ℝ) *
        Real.besselI (3 / 2) (2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ))
      = δ ^ (3 / 4 : ℝ) * (‖sumD β₁ c₁ p 3 (-n) m‖ / (p : ℝ)) *
          Real.besselI (3 / 2) (2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ)) := by ring
    _ ≤ δ ^ (3 / 4 : ℝ) * 1 *
          Real.besselI (3 / 2) (2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ)) := by gcongr
    _ = _ := by rw [mul_one]

private lemma besselI_three_halves_two_sqrt_le {δ : ℝ} {n : ℕ} (hδ : 0 < δ) (hn : 1 ≤ n) :
    Real.besselI (3 / 2) (2 * Real.sqrt (2 * δ) * muThree n) ≤
      Real.exp (2 * Real.sqrt (2 * δ) * muThree n) /
        (2 * Real.sqrt 2 * Real.pi * δ ^ (1 / 4 : ℝ) * ((n : ℝ) - 1 / 8) ^ (1 / 4 : ℝ)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hn8 : (0 : ℝ) < (n : ℝ) - 1 / 8 := by linarith
  have hμ : 0 < muThree n := muThree_pos hn
  have hI := besselI_three_halves_le (by positivity : 0 < 2 * Real.sqrt (2 * δ) * muThree n)
  have hmu : muThree n = Real.pi * Real.sqrt 2 * ((n : ℝ) - 1 / 8) ^ (1 / 2 : ℝ) := by
    rw [muThree_def, show 2 * (n : ℝ) - 1 / 4 = 2 * ((n : ℝ) - 1 / 8) by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow ((n : ℝ) - 1 / 8)]; ring
  have hsq_rad : 2 * Real.pi * (2 * Real.sqrt (2 * δ) * muThree n) =
      8 * Real.pi ^ 2 * Real.sqrt δ * Real.sqrt ((n : ℝ) - 1 / 8) := by
    rw [hmu, Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow ((n : ℝ) - 1 / 8),
      ← Real.sqrt_eq_rpow]; ring_nf; rw [Real.sq_sqrt zero_le_two]; ring
  have hsq_eq : Real.sqrt (2 * Real.pi * (2 * Real.sqrt (2 * δ) * muThree n)) =
      2 * Real.sqrt 2 * Real.pi * δ ^ (1 / 4 : ℝ) * ((n : ℝ) - 1 / 8) ^ (1 / 4 : ℝ) := by
    rw [hsq_rad, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity),
      show Real.sqrt 8 = 2 * Real.sqrt 2 by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq zero_le_two],
      Real.sqrt_sq Real.pi_pos.le,
      Real.sqrt_eq_rpow (Real.sqrt δ), Real.sqrt_eq_rpow δ, ← Real.rpow_mul hδ.le,
      Real.sqrt_eq_rpow (Real.sqrt ((n : ℝ) - 1 / 8)), Real.sqrt_eq_rpow ((n : ℝ) - 1 / 8),
      ← Real.rpow_mul hn8.le]; norm_num
  exact hsq_eq ▸ hI

private lemma crankG2_p1_term_le {x δ δ₀ : ℝ} {n : ℕ} (hsin : 0 ≤ Real.sin (Real.pi * x))
    (hδ : 0 < δ) (hδ0 : δ ≤ δ₀) (hn : 1 ≤ n) :
    4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
        (δ ^ (3 / 4 : ℝ) * Real.besselI (3 / 2) (2 * Real.sqrt (2 * δ) * muThree n)) ≤
      (8 * Real.sqrt 2 * Real.sin (Real.pi * x) * Real.sqrt δ) / (8 * (n : ℝ) - 1) *
        Real.exp (2 * Real.sqrt (2 * δ₀) * muThree n) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hn8 : (0 : ℝ) < (n : ℝ) - 1 / 8 := by linarith
  have h8n1 : (0 : ℝ) < 8 * (n : ℝ) - 1 := by linarith
  have hμ := muThree_pos hn
  have hexp_le : Real.exp (2 * Real.sqrt (2 * δ) * muThree n) ≤
      Real.exp (2 * Real.sqrt (2 * δ₀) * muThree n) := Real.exp_le_exp.mpr (by gcongr)
  have hI2 := (besselI_three_halves_two_sqrt_le hδ hn).trans
    (div_le_div_of_nonneg_right hexp_le (by positivity))
  have hδ_pow : δ ^ (3 / 4 : ℝ) / δ ^ (1 / 4 : ℝ) = Real.sqrt δ := by
    rw [← Real.rpow_sub hδ, Real.sqrt_eq_rpow]; norm_num
  have hn_pow : (((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ))⁻¹ *
      (((n : ℝ) - 1 / 8) ^ (1 / 4 : ℝ))⁻¹ = 8 / (8 * (n : ℝ) - 1) := by
    rw [rpow_three_quarter_mul_quarter_inv hn8]; field_simp [hn8.ne', h8n1.ne']
  have hsq2 : (4 : ℝ) / (2 * Real.sqrt 2) = Real.sqrt 2 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']; nlinarith
  have hpi0 := Real.pi_pos.ne'
  have hsq20 := (Real.sqrt_pos.mpr two_pos).ne'
  have hδ14 := (Real.rpow_pos_of_pos hδ (1 / 4 : ℝ)).ne'
  have hn34 := (Real.rpow_pos_of_pos hn8 (3 / 4 : ℝ)).ne'
  have hn14 := (Real.rpow_pos_of_pos hn8 (1 / 4 : ℝ)).ne'
  calc _ ≤ 4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
          (δ ^ (3 / 4 : ℝ) * (Real.exp (2 * Real.sqrt (2 * δ₀) * muThree n) /
            (2 * Real.sqrt 2 * Real.pi * δ ^ (1 / 4 : ℝ) * ((n : ℝ) - 1 / 8) ^ (1 / 4 : ℝ)))) := by
        gcongr
    _ = 4 / (2 * Real.sqrt 2) * Real.sin (Real.pi * x) * (δ ^ (3 / 4 : ℝ) / δ ^ (1 / 4 : ℝ)) *
          ((((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ))⁻¹ * (((n : ℝ) - 1 / 8) ^ (1 / 4 : ℝ))⁻¹) *
          Real.exp (2 * Real.sqrt (2 * δ₀) * muThree n) := by
        field_simp [hpi0, hsq20, hδ14, hn34, hn14]
    _ = _ := by rw [hsq2, hδ_pow, hn_pow]; ring

private lemma crankG2_ge2_term_le {x δ δ₀ : ℝ} {p n : ℕ} (_hsin : 0 ≤ Real.sin (Real.pi * x))
    (hδ : 0 < δ) (hδ0 : δ ≤ δ₀) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
        (δ ^ (3 / 4 : ℝ) *
          Real.besselI (3 / 2) (2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ))) ≤
      16 * Real.sqrt δ₀ * Real.exp (-(Real.sqrt (2 * δ₀) * muThree n)) / (8 * (n : ℝ) - 1) *
        Real.exp (2 * Real.sqrt (2 * δ₀) * muThree n) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hn8 : (0 : ℝ) < (n : ℝ) - 1 / 8 := by linarith
  have h8n1 : (0 : ℝ) < 8 * (n : ℝ) - 1 := by linarith
  have hδ0_pos : 0 < δ₀ := hδ.trans_le hδ0
  have hμ := muThree_pos hn
  have hp2R : (2 : ℝ) ≤ (p : ℝ) := mod_cast hp
  let y₀ : ℝ := Real.sqrt (2 * δ₀) * muThree n
  have hy0_pos : 0 < y₀ := by dsimp [y₀]; positivity
  have harg_le : 2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ) ≤ y₀ := by
    have hsq := Real.sqrt_le_sqrt (by linarith : 2 * δ ≤ 2 * δ₀)
    calc 2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ)
        ≤ 2 * Real.sqrt (2 * δ₀) * muThree n / 2 :=
          div_le_div₀ (by positivity) (by gcongr) two_pos hp2R
      _ = y₀ := by dsimp [y₀]; ring
  have hI_mono : Real.besselI (3 / 2) (2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ)) ≤
      Real.besselI (3 / 2) y₀ :=
    (strictMonoOn_besselI (by norm_num : (0 : ℝ) ≤ 3 / 2)).monotoneOn
      (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr hy0_pos) harg_le
  have hI_y0 : Real.besselI (3 / 2) y₀ ≤
      Real.exp y₀ / (2 * Real.pi * δ₀ ^ (1 / 4 : ℝ) * ((n : ℝ) - 1 / 8) ^ (1 / 4 : ℝ)) := by
    have h4 := besselI_three_halves_two_sqrt_le (div_pos hδ0_pos (by norm_num : (0 : ℝ) < 4)) hn
    have harg : 2 * Real.sqrt (2 * (δ₀ / 4)) * muThree n = y₀ := by
      dsimp [y₀]; rw [show 2 * (δ₀ / 4) = 2 * δ₀ * (1 / 2) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
    have hden :
        2 * Real.sqrt 2 * Real.pi * (δ₀ / 4) ^ (1 / 4 : ℝ) = 2 * Real.pi * δ₀ ^ (1 / 4 : ℝ) := by
      have h4_14 : (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_eq_rpow, ← Real.rpow_natCast 2 2,
          ← Real.rpow_mul zero_le_two]; norm_num
      rw [Real.div_rpow hδ0_pos.le (by norm_num), h4_14]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    rwa [harg, hden] at h4
  have hexp_y0 : Real.exp y₀ = Real.exp (-y₀) * Real.exp (2 * y₀) := by
    rw [← Real.exp_add]; congr 1; ring
  have hδ0_pow : δ₀ ^ (3 / 4 : ℝ) / δ₀ ^ (1 / 4 : ℝ) = Real.sqrt δ₀ := by
    rw [← Real.rpow_sub hδ0_pos, Real.sqrt_eq_rpow]; norm_num
  have hn_pow : (((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ))⁻¹ *
      (((n : ℝ) - 1 / 8) ^ (1 / 4 : ℝ))⁻¹ = 8 / (8 * (n : ℝ) - 1) := by
    rw [rpow_three_quarter_mul_quarter_inv hn8]; field_simp [hn8.ne', h8n1.ne']
  have hδ_pow : δ ^ (3 / 4 : ℝ) ≤ δ₀ ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hδ.le hδ0 (by norm_num)
  have hsin1 := Real.sin_le_one (Real.pi * x)
  have hI_nn := besselI_three_halves_nonneg
    (by positivity : 0 ≤ 2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ))
  have hpi0 := Real.pi_pos.ne'
  have hδ014 := (Real.rpow_pos_of_pos hδ0_pos (1 / 4 : ℝ)).ne'
  have hn34 := (Real.rpow_pos_of_pos hn8 (3 / 4 : ℝ)).ne'
  have hn14 := (Real.rpow_pos_of_pos hn8 (1 / 4 : ℝ)).ne'
  calc _ ≤ 4 * Real.pi * 1 / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
          (δ₀ ^ (3 / 4 : ℝ) * Real.besselI (3 / 2) y₀) := by gcongr
    _ ≤ 4 * Real.pi * 1 / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
          (δ₀ ^ (3 / 4 : ℝ) * (Real.exp y₀ /
            (2 * Real.pi * δ₀ ^ (1 / 4 : ℝ) * ((n : ℝ) - 1 / 8) ^ (1 / 4 : ℝ)))) := by gcongr
    _ = 2 * (δ₀ ^ (3 / 4 : ℝ) / δ₀ ^ (1 / 4 : ℝ)) *
          ((((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ))⁻¹ * (((n : ℝ) - 1 / 8) ^ (1 / 4 : ℝ))⁻¹) *
          Real.exp y₀ := by field_simp [hpi0, hδ014, hn34, hn14]; ring
    _ = 16 * Real.sqrt δ₀ * Real.exp (-y₀) / (8 * (n : ℝ) - 1) * Real.exp (2 * y₀) := by
        rw [hδ0_pow, hn_pow, hexp_y0]; ring
    _ = _ := by dsimp [y₀]; ring

private lemma deltaZero_three_mono {c₁ c : ℕ} (hc1 : 2 ≤ c₁) (hle : c₁ ≤ c) :
    deltaZero c₁ 3 ≤ deltaZero c 3 := by
  have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := mod_cast (by omega : 0 < c₁)
  have hc_pos : (0 : ℝ) < (c : ℝ) := mod_cast (by omega : 0 < c)
  have hc1R : (2 : ℝ) ≤ (c₁ : ℝ) := mod_cast hc1
  have hleR : (c₁ : ℝ) ≤ (c : ℝ) := mod_cast hle
  have hdiff : deltaZero c 3 - deltaZero c₁ 3 =
      ((c : ℝ) - (c₁ : ℝ)) * ((c : ℝ) * (c₁ : ℝ) - (c : ℝ) - (c₁ : ℝ)) /
        (2 * (c : ℝ) ^ 2 * (c₁ : ℝ) ^ 2) := by
    rw [deltaZero_def, deltaZero_def]; field_simp [hc_pos.ne', hc1_pos.ne']; ring
  have hnn : 0 ≤ deltaZero c 3 - deltaZero c₁ 3 := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  linarith

private lemma norm_rootSigmaTwoMain_three_le {β₁ c₁ c n : ℕ} (hc1 : 3 ≤ c₁) (hc1_le : c₁ ≤ c)
    (hβ1 : 1 ≤ β₁) (hβc : β₁ < c₁) (hcop : Nat.Coprime β₁ c₁) (hn : 1 ≤ n) :
    ‖rootSigmaTwoMain 3 β₁ c₁ n‖ ≤
      1.5 / (8 * (n : ℝ) - 1) * Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) +
        if 4 ≤ n then
          16 * Real.sqrt (deltaZero c 3) * (2 * (Nat.ceil ((c : ℝ) / 8) : ℝ)) *
            (if c = 3 ∧ n < 9 then (1 : ℝ) else Real.sqrt (n : ℝ)) *
            Real.exp (-(Real.sqrt (2 * deltaZero c 3) * muThree n)) / (8 * (n : ℝ) - 1) *
            Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n)
        else 0 := by
  have hc : 3 ≤ c := hc1.trans hc1_le
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hn8 : (0 : ℝ) < (n : ℝ) - 1 / 8 := by linarith
  have h8n1 : (0 : ℝ) < 8 * (n : ℝ) - 1 := by linarith
  have hμ := muThree_pos hn
  have hd0_pos := deltaZero_three_pos hc
  let x : ℝ := (β₁ : ℝ) / (c₁ : ℝ)
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := (div_lt_one (by positivity)).mpr (mod_cast hβc)
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (mul_le_of_le_one_right Real.pi_pos.le hx1.le)
  have hpref_nn : 0 ≤ 4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) := by
    positivity
  have h24 : (24 : ℝ) ^ ((3 : ℝ) / 4) / (24 * (n : ℝ) - (3 : ℝ)) ^ ((3 : ℝ) / 4) =
      (((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ))⁻¹ := by
    have hdiv : (24 : ℝ) / (24 * (n : ℝ) - 3) = ((n : ℝ) - 1 / 8)⁻¹ := by
      rw [show 24 * (n : ℝ) - 3 = 24 * ((n : ℝ) - 1 / 8) by ring,
        div_mul_cancel_left₀ (by norm_num : (24 : ℝ) ≠ 0), one_div]
    rw [← Real.div_rpow (by norm_num) (by linarith), hdiv, Real.inv_rpow hn8.le]
  have harg : ∀ (δ : ℝ) (p : ℕ), 0 < δ →
      Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (3 : ℝ)) / 3) =
        2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ) := fun δ p hδ ↦ by
    rw [muThree_def,
      show 2 * δ * (24 * (n : ℝ) - 3) / 3 = 4 * (2 * δ) * (2 * (n : ℝ) - 1 / 4) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    ring
  rw [rootSigmaTwoMain_eq_besselSum (by decide : 3 ≤ 12) hn]
  simp only [Nat.cast_ofNat]
  have hpref_eq : ‖((4 * (24 : ℝ) ^ ((3 : ℝ) / 4) * Real.pi *
        Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ)) /
        (24 * (n : ℝ) - 3) ^ ((3 : ℝ) / 4) : ℝ) : ℂ)‖ =
      4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hlhs : 4 * (24 : ℝ) ^ ((3 : ℝ) / 4) * Real.pi * Real.sin (Real.pi * (β₁ : ℝ) / (c₁ : ℝ)) /
          (24 * (n : ℝ) - 3) ^ ((3 : ℝ) / 4) =
        4 * Real.pi * Real.sin (Real.pi * x) *
          ((24 : ℝ) ^ ((3 : ℝ) / 4) / (24 * (n : ℝ) - 3) ^ ((3 : ℝ) / 4)) := by
      dsimp [x]; rw [mul_div_assoc]; ring
    rw [hlhs, h24, ← div_eq_mul_inv,
      abs_of_nonneg (div_nonneg (by positivity) (Real.rpow_nonneg hn8.le _))]
  have hnorm_sum :
      ‖∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p),
          ((∑ r ∈ (Finset.range (3 * c₁ + 1)).filter (fun r ↦ 0 < deltaPlus (β₁ : ℤ) c₁ p r 3),
              ((deltaPlus (β₁ : ℤ) c₁ p r 3 ^ ((3 : ℝ) / 4) : ℝ) : ℂ) *
                sumD (β₁ : ℤ) c₁ p 3 (-n) (mPlus (β₁ : ℤ) c₁ p r) / (p : ℂ) *
                (Real.besselI ((3 : ℝ) / 2)
                  (Real.pi / (p : ℝ) * Real.sqrt
                    (2 * deltaPlus (β₁ : ℤ) c₁ p r 3 * (24 * (n : ℝ) - 3) / 3)) : ℂ)) +
           (∑ r ∈ (Finset.range (3 * c₁ + 1)).filter (fun r ↦ 0 < deltaMinus (β₁ : ℤ) c₁ p r 3),
              ((deltaMinus (β₁ : ℤ) c₁ p r 3 ^ ((3 : ℝ) / 4) : ℝ) : ℂ) *
                sumD (β₁ : ℤ) c₁ p 3 (-n) (mMinus (β₁ : ℤ) c₁ p r) / (p : ℂ) *
                (Real.besselI ((3 : ℝ) / 2)
                  (Real.pi / (p : ℝ) * Real.sqrt
                    (2 * deltaMinus (β₁ : ℤ) c₁ p r 3 * (24 * (n : ℝ) - 3) / 3)) : ℂ)))‖ ≤
        ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p), crankG2AbsP β₁ c₁ p n := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      have hδ := (Finset.mem_filter.mp hr).2
      rw [harg _ p hδ, show ((3 : ℝ) / 4) = (3 / 4 : ℝ) by norm_num,
        show ((3 : ℝ) / 2) = (3 / 2 : ℝ) by norm_num]
      exact norm_crankG2_branch_le (β₁ : ℤ) c₁ p n (mPlus (β₁ : ℤ) c₁ p r) hp1 hn hδ
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      have hδ := (Finset.mem_filter.mp hr).2
      rw [harg _ p hδ, show ((3 : ℝ) / 4) = (3 / 4 : ℝ) by norm_num,
        show ((3 : ℝ) / 2) = (3 / 2 : ℝ) by norm_num]
      exact norm_crankG2_branch_le (β₁ : ℤ) c₁ p n (mMinus (β₁ : ℤ) c₁ p r) hp1 hn hδ
  have hP1 : 4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
        crankG2AbsP β₁ c₁ 1 n ≤
      1.5 / (8 * (n : ℝ) - 1) * Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := by
    have hL1 : paramL (β₁ : ℤ) 1 c₁ = (β₁ : ℤ) := by
      rw [paramL_def, reducedP1_def, reducedC1_def, Nat.gcd_one_left, Nat.div_one, Nat.div_one]
      simpa using Int.emod_eq_of_lt (by positivity) (mod_cast hβc)
    have hrc1 : reducedC1 1 c₁ = c₁ := by rw [reducedC1_def, Nat.gcd_one_left, Nat.div_one]
    have hl_pos : 0 < paramL (β₁ : ℤ) 1 c₁ := by rw [hL1]; exact_mod_cast hβ1
    have hl_lt : paramL (β₁ : ℤ) 1 c₁ < (reducedC1 1 c₁ : ℤ) := by
      rw [hL1, hrc1]; exact_mod_cast hβc
    have hdP1 : ∀ r : ℕ, deltaPlus (β₁ : ℤ) c₁ 1 r 3 =
        x ^ 2 / 2 + 1 / 8 - ((r : ℝ) + 1 / 2) * x := fun r ↦ by
      rw [deltaPlus_def, hL1, hrc1]; dsimp [x]; push_cast; ring
    have hdM1 : ∀ r : ℕ, deltaMinus (β₁ : ℤ) c₁ 1 r 3 =
        x ^ 2 / 2 + 1 / 8 - 1 - (r : ℝ) * (1 - x) + x / 2 := fun r ↦ by
      rw [deltaMinus_def, hL1, hrc1]; dsimp [x]; push_cast; ring
    have hd0_mono : deltaZero c₁ 3 ≤ deltaZero c 3 := deltaZero_three_mono (by omega) hc1_le
    rw [crankG2AbsP, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hS1 :
        (∑ r ∈ (Finset.range (3 * c₁ + 1)).filter (fun r ↦ 0 < deltaPlus (β₁ : ℤ) c₁ 1 r 3),
          4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
            (deltaPlus (β₁ : ℤ) c₁ 1 r 3 ^ (3 / 4 : ℝ) *
              Real.besselI (3 / 2) (2 * Real.sqrt (2 * deltaPlus (β₁ : ℤ) c₁ 1 r 3) *
                muThree n / (1 : ℕ)))) ≤
          ∑ r ∈ (Finset.range (3 * c₁ + 1)).filter (fun r ↦ 0 < deltaPlus (β₁ : ℤ) c₁ 1 r 3),
            8 * Real.sqrt 2 * Real.sin (Real.pi * x) *
              Real.sqrt (deltaPlus (β₁ : ℤ) c₁ 1 r 3) / (8 * (n : ℝ) - 1) *
              Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) :=
      Finset.sum_le_sum fun r hr ↦ by
        simpa only [Nat.cast_one, div_one] using crankG2_p1_term_le hsin_nn
          (Finset.mem_filter.mp hr).2
          ((deltaPlus_le_deltaZero hl_pos hl_lt hrc1.le).trans hd0_mono) hn
    have hS2 :
        (∑ r ∈ (Finset.range (3 * c₁ + 1)).filter (fun r ↦ 0 < deltaMinus (β₁ : ℤ) c₁ 1 r 3),
          4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
            (deltaMinus (β₁ : ℤ) c₁ 1 r 3 ^ (3 / 4 : ℝ) *
              Real.besselI (3 / 2) (2 * Real.sqrt (2 * deltaMinus (β₁ : ℤ) c₁ 1 r 3) *
                muThree n / (1 : ℕ)))) ≤
          ∑ r ∈ (Finset.range (3 * c₁ + 1)).filter (fun r ↦ 0 < deltaMinus (β₁ : ℤ) c₁ 1 r 3),
            8 * Real.sqrt 2 * Real.sin (Real.pi * x) *
              Real.sqrt (deltaMinus (β₁ : ℤ) c₁ 1 r 3) / (8 * (n : ℝ) - 1) *
              Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) :=
      Finset.sum_le_sum fun r hr ↦ by
        simpa only [Nat.cast_one, div_one] using crankG2_p1_term_le hsin_nn
          (Finset.mem_filter.mp hr).2
          ((deltaMinus_lt_deltaZero hl_pos hl_lt hrc1.le).le.trans hd0_mono) hn
    have hcan := p1_sine_cancellation_lt hx0 hx1 (3 * c₁ + 1)
    calc _ ≤ _ := add_le_add hS1 hS2
      _ = 8 * Real.sqrt 2 * Real.sin (Real.pi * x) *
            ((∑ r ∈ (Finset.range (3 * c₁ + 1)).filter
                (fun r : ℕ ↦ 0 < x ^ 2 / 2 + 1 / 8 - ((r : ℝ) + 1 / 2) * x),
                Real.sqrt (x ^ 2 / 2 + 1 / 8 - ((r : ℝ) + 1 / 2) * x)) +
             (∑ r ∈ (Finset.range (3 * c₁ + 1)).filter
                (fun r : ℕ ↦ 0 < x ^ 2 / 2 + 1 / 8 - 1 - (r : ℝ) * (1 - x) + x / 2),
                Real.sqrt (x ^ 2 / 2 + 1 / 8 - 1 - (r : ℝ) * (1 - x) + x / 2))) /
            (8 * (n : ℝ) - 1) * Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := by
          simp_rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, hdP1, hdM1]; ring
      _ ≤ 1.5 / (8 * (n : ℝ) - 1) * Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := by
          gcongr
  have hP2 : ∀ hn4 : 4 ≤ n,
      4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
          (∑ p ∈ (Finset.Icc 2 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p), crankG2AbsP β₁ c₁ p n) ≤
        16 * Real.sqrt (deltaZero c 3) * (2 * (Nat.ceil ((c : ℝ) / 8) : ℝ)) *
          (if c = 3 ∧ n < 9 then (1 : ℝ) else Real.sqrt (n : ℝ)) *
          Real.exp (-(Real.sqrt (2 * deltaZero c 3) * muThree n)) / (8 * (n : ℝ) - 1) *
          Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := fun hn4 ↦ by
    have hcopZ : Int.gcd (β₁ : ℤ) c₁ = 1 := by simpa [Int.gcd_natCast_natCast] using hcop
    let C₀ := 16 * Real.sqrt (deltaZero c 3) *
      Real.exp (-(Real.sqrt (2 * deltaZero c 3) * muThree n)) / (8 * (n : ℝ) - 1) *
      Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n)
    have hC0_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have hd0_mono : deltaZero c₁ 3 ≤ deltaZero c 3 := deltaZero_three_mono (by omega) hc1_le
    have hp_each : ∀ p ∈ (Finset.Icc 2 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p),
        4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
          crankG2AbsP β₁ c₁ p n ≤ (2 * (Nat.ceil ((c : ℝ) / 8) : ℝ)) * C₀ := fun p hp ↦ by
      have hpm := Finset.mem_filter.mp hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hpm.1).1
      obtain ⟨hl_pos, hl_lt⟩ := paramL_pos_and_lt (by omega : 0 < c₁) hpm.2 hcopZ
      have hrc1_le : reducedC1 p c₁ ≤ c₁ := (reducedC1_pos_and_le (by omega)).2
      have hrc_le : reducedC1 p c₁ ≤ c := hrc1_le.trans hc1_le
      have hceil_le : Nat.ceil ((3 : ℝ) * (reducedC1 p c₁ : ℝ) / 24) ≤ Nat.ceil ((c : ℝ) / 8) :=
        Nat.ceil_mono (by have : (reducedC1 p c₁ : ℝ) ≤ (c : ℝ) := mod_cast hrc_le; linarith)
      let sP := (Finset.range (3 * c₁ + 1)).filter (fun r ↦ 0 < deltaPlus (β₁ : ℤ) c₁ p r 3)
      let sM := (Finset.range (3 * c₁ + 1)).filter (fun r ↦ 0 < deltaMinus (β₁ : ℤ) c₁ p r 3)
      have hcardP : (sP.card : ℝ) ≤ (Nat.ceil ((c : ℝ) / 8) : ℝ) :=
        mod_cast (card_filter_deltaPlus_pos_le (3 * c₁ + 1) hl_pos hl_lt).trans hceil_le
      have hcardM : (sM.card : ℝ) ≤ (Nat.ceil ((c : ℝ) / 8) : ℝ) :=
        mod_cast (card_filter_deltaMinus_pos_le (3 * c₁ + 1) hl_pos hl_lt).trans hceil_le
      rw [crankG2AbsP, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hS1 : (∑ r ∈ sP,
          4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
            (deltaPlus (β₁ : ℤ) c₁ p r 3 ^ (3 / 4 : ℝ) *
              Real.besselI (3 / 2)
                (2 * Real.sqrt (2 * deltaPlus (β₁ : ℤ) c₁ p r 3) * muThree n / (p : ℝ)))) ≤
          (Nat.ceil ((c : ℝ) / 8) : ℝ) * C₀ := by
        calc _ ≤ ∑ _r ∈ sP, C₀ := Finset.sum_le_sum fun r hr ↦ crankG2_ge2_term_le hsin_nn
                (Finset.mem_filter.mp hr).2
                ((deltaPlus_le_deltaZero hl_pos hl_lt hrc1_le).trans hd0_mono) hp2 hn
          _ = (sP.card : ℝ) * C₀ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hcardP hC0_nn
      have hS2 : (∑ r ∈ sM,
          4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
            (deltaMinus (β₁ : ℤ) c₁ p r 3 ^ (3 / 4 : ℝ) *
              Real.besselI (3 / 2)
                (2 * Real.sqrt (2 * deltaMinus (β₁ : ℤ) c₁ p r 3) * muThree n / (p : ℝ)))) ≤
          (Nat.ceil ((c : ℝ) / 8) : ℝ) * C₀ := by
        calc _ ≤ ∑ _r ∈ sM, C₀ := Finset.sum_le_sum fun r hr ↦ crankG2_ge2_term_le hsin_nn
                (Finset.mem_filter.mp hr).2
                ((deltaMinus_lt_deltaZero hl_pos hl_lt hrc1_le).le.trans hd0_mono) hp2 hn
          _ = (sM.card : ℝ) * C₀ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hcardM hC0_nn
      linarith
    have hcard_p : (((Finset.Icc 2 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p)).card : ℝ) ≤
        if c = 3 ∧ n < 9 then (1 : ℝ) else Real.sqrt (n : ℝ) := by
      split_ifs with hc39
      · have hsq2 : Nat.sqrt n ≤ 2 := by
          have := Nat.sqrt_lt'.mpr (by omega : n < 3 ^ 2); omega
        exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      · have h1 : ((Finset.Icc 2 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p)).card ≤ Nat.sqrt n :=
          (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
        exact (mod_cast h1 : (_ : ℝ) ≤ (Nat.sqrt n : ℝ)).trans
          (Real.le_sqrt_of_sq_le (by exact_mod_cast (show Nat.sqrt n ^ 2 ≤ n by
            simpa [sq] using Nat.sqrt_le n)))
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _p ∈ (Finset.Icc 2 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p),
            ((2 * (Nat.ceil ((c : ℝ) / 8) : ℝ)) * C₀) := Finset.sum_le_sum hp_each
      _ = (((Finset.Icc 2 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p)).card : ℝ) *
            ((2 * (Nat.ceil ((c : ℝ) / 8) : ℝ)) * C₀) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (if c = 3 ∧ n < 9 then (1 : ℝ) else Real.sqrt (n : ℝ)) *
            ((2 * (Nat.ceil ((c : ℝ) / 8) : ℝ)) * C₀) :=
          mul_le_mul_of_nonneg_right hcard_p (by positivity)
      _ = _ := by dsimp [C₀]; ring
  have hp_split :
      (∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p), crankG2AbsP β₁ c₁ p n) ≤
        crankG2AbsP β₁ c₁ 1 n + if 4 ≤ n then
          ∑ p ∈ (Finset.Icc 2 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p), crankG2AbsP β₁ c₁ p n
        else 0 := by
    by_cases hn4 : 4 ≤ n
    · rw [ite_eq_left hn4]
      have hsub : (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p) ⊆
          insert 1 ((Finset.Icc 2 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p)) := fun p hp ↦ by
        have hpm := Finset.mem_filter.mp hp; have hpI := Finset.mem_Icc.mp hpm.1
        rcases eq_or_lt_of_le hpI.1 with rfl | hp2
        · exact Finset.mem_insert_self 1 _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hpI.2⟩,
            hpm.2⟩)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        crankG2AbsP_nonneg _ _ _ _).trans_eq (Finset.sum_insert (by simp))
    · rw [ite_eq_right hn4, add_zero]
      have hsq1 : Nat.sqrt n = 1 := by
        have := Nat.sqrt_lt'.mpr (by omega : n < 2 ^ 2); have := Nat.sqrt_pos.mpr hn; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; rw [Finset.mem_singleton]; omega)
        fun _ _ _ ↦ crankG2AbsP_nonneg _ _ _ _).trans_eq (Finset.sum_singleton _ _)
  rw [norm_mul, hpref_eq]
  calc _ ≤ 4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
          ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p), crankG2AbsP β₁ c₁ p n :=
        mul_le_mul_of_nonneg_left hnorm_sum hpref_nn
    _ ≤ 4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
          (crankG2AbsP β₁ c₁ 1 n + if 4 ≤ n then
            ∑ p ∈ (Finset.Icc 2 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p), crankG2AbsP β₁ c₁ p n
          else 0) := mul_le_mul_of_nonneg_left hp_split hpref_nn
    _ = 4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
          crankG2AbsP β₁ c₁ 1 n +
          if 4 ≤ n then 4 * Real.pi * Real.sin (Real.pi * x) / ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) *
            ∑ p ∈ (Finset.Icc 2 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p), crankG2AbsP β₁ c₁ p n
          else 0 := by split_ifs <;> ring
    _ ≤ _ := by
        refine add_le_add hP1 ?_
        by_cases hn4 : 4 ≤ n
        · rw [ite_eq_left hn4, ite_eq_left hn4]
          refine (hP2 hn4).trans_eq ?_
          split_ifs <;> ring
        · rw [ite_eq_right hn4, ite_eq_right hn4]

private lemma exp_muThree_four_div_six_gt {n : ℕ} (hn : 4 ≤ n) :
    8 * Real.sqrt 2 / 3 < Real.exp (muThree n / 6) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hsq : 2.78 < Real.sqrt (2 * (n : ℝ) - 1 / 4) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hμ_gt : 1.455 < muThree n / 6 := by rw [muThree_def]; nlinarith [Real.pi_gt_d4]
  have hexp : 4.2 < Real.exp 1.455 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1.455 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hs
    linarith
  have hsq2 : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact (show 8 * Real.sqrt 2 / 3 < 4.2 by linarith).trans
    (hexp.trans (Real.exp_lt_exp.mpr hμ_gt))

private lemma exp_point_three_muThree_four_gt {n : ℕ} (hn : 4 ≤ n) :
    13.6 < Real.exp (0.3 * muThree n) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hsq : 2.783 < Real.sqrt (2 * (n : ℝ) - 1 / 4) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hμ_gt : 2.62 < 0.3 * muThree n := by rw [muThree_def]; nlinarith [Real.pi_gt_d4]
  have he2 : 7.388 < Real.exp 2 := by
    have he1 : 2.7182 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
  have he62 : 1.858 < Real.exp 0.62 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (0.62 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hs
    linarith
  have he262 : 13.6 < Real.exp 2.62 := by
    rw [show Real.exp 2.62 = Real.exp 2 * Real.exp 0.62 by rw [← Real.exp_add]; congr 1; norm_num]
    nlinarith [Real.exp_pos (2 : ℝ), Real.exp_pos (0.62 : ℝ)]
  exact he262.trans (Real.exp_lt_exp.mpr hμ_gt)

private lemma norm_crankThreeG2_tight (a : ℕ) {c n : ℕ} (hc_odd : Odd c) (hc : 3 ≤ c)
    (hn : 1 ≤ n) :
    ‖crankThreeG2 a c n‖ ≤
      (if c = 3 then (3 : ℝ) / 2 else 0.40 * (c : ℝ)) * Real.sqrt (n : ℝ) /
        (8 * (n : ℝ) - 1) * Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := by
  have hc_pos : 0 < c := by omega
  have hcR : (3 : ℝ) ≤ (c : ℝ) := mod_cast hc
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have h8n1 : (0 : ℝ) < 8 * (n : ℝ) - 1 := by linarith
  have hμ := muThree_pos hn
  have hd0_pos := deltaZero_three_pos hc
  have hd0_le := deltaZero_three_le (by omega : 1 ≤ c)
  let E : ℝ := Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n)
  let bound_β : ℝ :=
    1.5 / (8 * (n : ℝ) - 1) * E +
      if 4 ≤ n then
        16 * Real.sqrt (deltaZero c 3) * (2 * (Nat.ceil ((c : ℝ) / 8) : ℝ)) *
          (if c = 3 ∧ n < 9 then (1 : ℝ) else Real.sqrt (n : ℝ)) *
          Real.exp (-(Real.sqrt (2 * deltaZero c 3) * muThree n)) / (8 * (n : ℝ) - 1) * E
      else 0
  have hβ_le : ∀ β ∈ Finset.Ico 1 c,
      ‖Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          rootSigmaTwoMain 3 (β / Nat.gcd β c) (c / Nat.gcd β c) n‖ ≤ bound_β := fun β hβ ↦ by
    have hbI := Finset.mem_Ico.mp hβ
    set g := Nat.gcd β c
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right β hc_pos
    have hred := gcd_reduced_odd_ge_three hc_odd hbI.1 hbI.2
    have hβ1 : 1 ≤ β / g := Nat.div_pos (Nat.le_of_dvd hbI.1 (Nat.gcd_dvd_left β c)) hg_pos
    have hβc : β / g < c / g := by
      have h1 : (β / g) * g = β := Nat.div_mul_cancel (Nat.gcd_dvd_left β c)
      have h2 : (c / g) * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right β c)
      nlinarith
    rw [norm_mul, norm_cexp_phase, one_mul]
    exact norm_rootSigmaTwoMain_three_le hred.2.2.1 hred.2.2.2 hβ1 hβc
      (Nat.coprime_div_gcd_div_gcd hg_pos) hn
  have hG2_bd : ‖crankThreeG2 a c n‖ ≤ bound_β := by
    rw [crankThreeG2_def, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hcard : ((Finset.Ico 1 c).card : ℝ) ≤ (c : ℝ) := by
      simp only [Nat.card_Ico]; exact_mod_cast (by omega : c - 1 ≤ c)
    have hbd_nn : 0 ≤ bound_β := by dsimp [bound_β, E]; split_ifs <;> positivity
    calc (1 / (c : ℝ)) * ‖∑ β ∈ Finset.Ico 1 c, _‖
        ≤ (1 / (c : ℝ)) * ∑ β ∈ Finset.Ico 1 c, _ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (c : ℝ)) * ∑ _β ∈ Finset.Ico 1 c, bound_β :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hβ_le) (by positivity)
      _ = ((Finset.Ico 1 c).card : ℝ) / (c : ℝ) * bound_β := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * bound_β := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) hbd_nn
      _ = bound_β := one_mul _
  refine hG2_bd.trans ?_; dsimp [bound_β]
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  by_cases hn4 : 4 ≤ n
  · rw [ite_eq_left hn4]
    have hsq_n : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn4
    have hcomb : ∀ A B : ℝ, A / (8 * (n : ℝ) - 1) * E + B / (8 * (n : ℝ) - 1) * E =
        (A + B) / (8 * (n : ℝ) - 1) * E := fun A B ↦ by ring
    rw [hcomb]
    by_cases hc3 : c = 3
    · subst hc3
      rw [ite_eq_left rfl, Nat.cast_ofNat]
      have hd3 : deltaZero 3 3 = 1 / 72 := by rw [deltaZero_def]; norm_num
      have hceil3 : (Nat.ceil ((3 : ℝ) / 8) : ℝ) ≤ 1 := by
        exact_mod_cast Nat.ceil_le.mpr (by rw [Nat.cast_one]; norm_num)
      have hsq72 : 16 * Real.sqrt (deltaZero 3 3) * 2 = 8 * Real.sqrt 2 / 3 := by
        rw [hd3, show (1 : ℝ) / 72 = 1 / (6 ^ 2 * 2) by norm_num, Real.sqrt_div (by norm_num),
          Real.sqrt_one, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        field_simp [(Real.sqrt_pos.mpr two_pos).ne']; nlinarith
      have harg3 : Real.sqrt (2 * deltaZero 3 3) * muThree n = muThree n / 6 := by
        rw [hd3, show (2 : ℝ) * (1 / 72) = (1 / 6) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]; ring
      have hexp_lt : (8 * Real.sqrt 2 / 3) * Real.exp (-(muThree n / 6)) < 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
        exact exp_muThree_four_div_six_gt hn4
      by_cases hn9 : n < 9
      · rw [ite_eq_left ⟨rfl, hn9⟩]
        have h_p2 : 16 * Real.sqrt (deltaZero 3 3) * (2 * (Nat.ceil ((3 : ℝ) / 8) : ℝ)) * 1 *
              Real.exp (-(Real.sqrt (2 * deltaZero 3 3) * muThree n)) ≤ 1 := by
          calc _ ≤ 16 * Real.sqrt (deltaZero 3 3) * (2 * 1) * 1 *
                Real.exp (-(Real.sqrt (2 * deltaZero 3 3) * muThree n)) := by gcongr
            _ = (8 * Real.sqrt 2 / 3) * Real.exp (-(muThree n / 6)) := by
                rw [mul_one, mul_one, hsq72, harg3]
            _ ≤ 1 := hexp_lt.le
        have hnum_le : 1.5 + 16 * Real.sqrt (deltaZero 3 3) * (2 * (Nat.ceil ((3 : ℝ) / 8) : ℝ)) *
              1 * Real.exp (-(Real.sqrt (2 * deltaZero 3 3) * muThree n)) ≤
            (3 : ℝ) / 2 * Real.sqrt (n : ℝ) := by linarith
        gcongr
      · rw [ite_eq_right (fun h ↦ hn9 h.2)]
        have hsq3 : (3 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 9 ≤ n)
        have h_p2 : 16 * Real.sqrt (deltaZero 3 3) * (2 * (Nat.ceil ((3 : ℝ) / 8) : ℝ)) *
              Real.sqrt (n : ℝ) * Real.exp (-(Real.sqrt (2 * deltaZero 3 3) * muThree n)) ≤
            Real.sqrt (n : ℝ) := by
          calc _ ≤ 16 * Real.sqrt (deltaZero 3 3) * (2 * 1) * Real.sqrt (n : ℝ) *
                Real.exp (-(Real.sqrt (2 * deltaZero 3 3) * muThree n)) := by gcongr
            _ = (8 * Real.sqrt 2 / 3) * Real.exp (-(muThree n / 6)) * Real.sqrt (n : ℝ) := by
                rw [mul_one, hsq72, harg3]; ring
            _ ≤ 1 * Real.sqrt (n : ℝ) := by gcongr
            _ = Real.sqrt (n : ℝ) := one_mul _
        have hnum_le : 1.5 + 16 * Real.sqrt (deltaZero 3 3) * (2 * (Nat.ceil ((3 : ℝ) / 8) : ℝ)) *
              Real.sqrt (n : ℝ) * Real.exp (-(Real.sqrt (2 * deltaZero 3 3) * muThree n)) ≤
            (3 : ℝ) / 2 * Real.sqrt (n : ℝ) := by linarith
        gcongr
    · rw [ite_eq_right hc3, ite_eq_right (fun h ↦ hc3 h.1)]
      have hc5 : 5 ≤ c := by obtain ⟨k, rfl⟩ := hc_odd; omega
      have hc5R : (5 : ℝ) ≤ (c : ℝ) := mod_cast hc5
      have hcR0 : (c : ℝ) ≠ 0 := by positivity
      have hd_lb : 0.045 ≤ deltaZero c 3 := by
        rw [deltaZero_def]
        have hdiff : 1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) + ((3 : ℕ) : ℝ) / 24 - 0.045 =
            ((8 * (c : ℝ) - 10) * ((c : ℝ) - 5)) / (100 * (c : ℝ) ^ 2) := by
          field_simp [hcR0]; ring
        have hnn : 0 ≤ ((8 * (c : ℝ) - 10) * ((c : ℝ) - 5)) / (100 * (c : ℝ) ^ 2) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
        linarith
      have hsq_lb : 0.3 ≤ Real.sqrt (2 * deltaZero c 3) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      have hexp_lt : Real.exp (-(Real.sqrt (2 * deltaZero c 3) * muThree n)) < 1 / 13.6 := by
        refine (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hsq_lb hμ.le) :
          -(Real.sqrt (2 * deltaZero c 3) * muThree n) ≤ -(0.3 * muThree n))).trans_lt ?_
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) (exp_point_three_muThree_four_gt hn4)
      have hceil_le : (Nat.ceil ((c : ℝ) / 8) : ℝ) ≤ 0.3 * (c : ℝ) := by
        by_cases hc7 : c < 8
        · have : Nat.ceil ((c : ℝ) / 8) ≤ 1 := Nat.ceil_le.mpr (by
            rw [Nat.cast_one]; exact (div_le_one (by norm_num)).mpr (mod_cast (by omega : c ≤ 8)))
          have : (Nat.ceil ((c : ℝ) / 8) : ℝ) ≤ 1 := mod_cast this
          linarith
        · have hc8 : (8 : ℝ) ≤ (c : ℝ) := mod_cast (by omega : 8 ≤ c)
          have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (c : ℝ) / 8)
          linarith
      have hsq_ub : 16 * Real.sqrt (deltaZero c 3) < 5.66 := by
        have h1 := Real.sqrt_le_sqrt hd0_le
        have h2 : 16 * Real.sqrt (1 / 8) < 5.66 := by
          rw [mul_comm, ← lt_div_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      have h_p2 : 16 * Real.sqrt (deltaZero c 3) * (2 * (Nat.ceil ((c : ℝ) / 8) : ℝ)) *
            Real.sqrt (n : ℝ) * Real.exp (-(Real.sqrt (2 * deltaZero c 3) * muThree n)) ≤
          0.25 * (c : ℝ) * Real.sqrt (n : ℝ) := by
        have h1 : 16 * Real.sqrt (deltaZero c 3) * (2 * (Nat.ceil ((c : ℝ) / 8) : ℝ)) ≤
            3.396 * (c : ℝ) := by
          have : 0 ≤ (Nat.ceil ((c : ℝ) / 8) : ℝ) := by positivity
          calc _ ≤ 5.66 * (2 * (0.3 * (c : ℝ))) := by gcongr
            _ = 3.396 * (c : ℝ) := by ring
        calc _ ≤ 3.396 * (c : ℝ) * Real.sqrt (n : ℝ) * (1 / 13.6) := by gcongr
          _ ≤ 0.25 * (c : ℝ) * Real.sqrt (n : ℝ) := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have hnum_le : 1.5 + 16 * Real.sqrt (deltaZero c 3) * (2 * (Nat.ceil ((c : ℝ) / 8) : ℝ)) *
            Real.sqrt (n : ℝ) * Real.exp (-(Real.sqrt (2 * deltaZero c 3) * muThree n)) ≤
          0.40 * (c : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
      gcongr
  · rw [ite_eq_right hn4, add_zero]
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
    split_ifs with hc3
    · subst hc3; have hnum : (1.5 : ℝ) ≤ (3 : ℝ) / 2 * Real.sqrt (n : ℝ) := by nlinarith
      gcongr
    · have hc5 : 5 ≤ c := by obtain ⟨k, rfl⟩ := hc_odd; omega
      have hc5R : (5 : ℝ) ≤ (c : ℝ) := mod_cast hc5
      have hnum : (1.5 : ℝ) ≤ 0.40 * (c : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
      gcongr

/-- Unconditional Lemma `\ref{lem-bound-G}` $G_2$ bound (`L1237`, repaired via $p = 1$ sine
cancellation) for all odd $c \ge 3$ and all $n \ge 1$. -/
theorem norm_crankThreeG2_le (a : ℕ) {c n : ℕ} (hc_odd : Odd c) (hc : 3 ≤ c) (hn : 1 ≤ n) :
    ‖crankThreeG2 a c n‖ ≤
      (c : ℝ) / 2 * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
        Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := by
  refine (norm_crankThreeG2_tight a hc_odd hc hn).trans ?_
  have hcR : (3 : ℝ) ≤ (c : ℝ) := mod_cast hc
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hpref : (if c = 3 then (3 : ℝ) / 2 else 0.40 * (c : ℝ)) ≤ (c : ℝ) / 2 := by
    split_ifs with hc3
    · subst hc3; norm_num
    · linarith
  have h8n1 : 0 < 8 * (n : ℝ) - 1 := by linarith
  have hexp_nn : 0 ≤ Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) :=
    (Real.exp_pos _).le
  gcongr

private noncomputable def crankThreeG1Noncoprime (a c n : ℕ) : ℂ :=
  (1 / (c : ℂ)) * ∑ β ∈ (Finset.Ico 1 c).filter (fun β ↦ ¬ Nat.Coprime β c),
    Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
      rootSigmaOneMain 3 (β / Nat.gcd β c) (c / Nat.gcd β c) n

private lemma crankThreeG1_eq_coprime_add_noncoprime (a c n : ℕ) :
    crankThreeG1 a c n = crankThreeG1Coprime a c n + crankThreeG1Noncoprime a c n := by
  rw [crankThreeG1_def, crankThreeG1Coprime_def, crankThreeG1Noncoprime]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 c) (fun β ↦ Nat.Coprime β c)
    (fun β ↦ Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
      rootSigmaOneMain 3 (β / Nat.gcd β c) (c / Nat.gcd β c) n)
  have hcop_eq :
      (∑ β ∈ (Finset.Ico 1 c).filter (fun β ↦ Nat.Coprime β c),
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
            rootSigmaOneMain 3 (β / Nat.gcd β c) (c / Nat.gcd β c) n) =
        ∑ β ∈ (Finset.Ico 1 c).filter (fun β ↦ Nat.Coprime β c),
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
            rootSigmaOneMain 3 β c n := by
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [(Finset.mem_filter.mp hβ).2.gcd_eq_one, Nat.div_one, Nat.div_one]
  rw [← hsplit, hcop_eq, mul_add]

/-- Unconditional repaired Lemma `\ref{lem-bound-G}` combined bound (`L1233`, `L1237`) for
`crankThreeG1 a c n + crankThreeG2 a c n` for all odd $c \ge 3$ and all $n \ge 1$ (valid even for
composite odd $c$). -/
theorem norm_crankThreeG1_add_crankThreeG2_le (a : ℕ) {c n : ℕ} (hc_odd : Odd c) (hc : 3 ≤ c)
    (hn : 1 ≤ n) :
    ‖crankThreeG1 a c n + crankThreeG2 a c n‖ ≤
      1.0816 * (c : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
          Real.exp (muThree n / (c : ℝ)) +
        (c : ℝ) / 2 * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
          Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := by
  rw [crankThreeG1_eq_coprime_add_noncoprime, add_assoc]
  refine (norm_add_le _ _).trans (add_le_add (norm_crankThreeG1Coprime_le a hc_odd hc hn) ?_)
  refine (norm_add_le _ _).trans ?_
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have h8n1 : 0 < 8 * (n : ℝ) - 1 := by linarith
  have hexp_nn : 0 ≤ Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) :=
    (Real.exp_pos _).le
  by_cases hc_prime : Nat.Prime c
  · have hnoncop0 : crankThreeG1Noncoprime a c n = 0 := by
      rw [crankThreeG1Noncoprime, Finset.filter_eq_empty_iff.mpr (fun β hβ ↦ not_not.mpr
        (hc_prime.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp hβ).1 (Finset.mem_Ico.mp hβ).2)).symm),
        Finset.sum_empty, mul_zero]
    rw [hnoncop0, norm_zero, zero_add]; exact norm_crankThreeG2_le a hc_odd hc hn
  · have hc9 : 9 ≤ c := by
      by_contra hlt
      have : c = 3 ∨ c = 5 ∨ c = 7 := by obtain ⟨k, rfl⟩ := hc_odd; omega
      rcases this with rfl | rfl | rfl <;> exact hc_prime (by decide)
    have hG2 := norm_crankThreeG2_tight a hc_odd hc hn
    rw [ite_eq_right (by omega : c ≠ 3)] at hG2
    have hsqrt_empty : ∀ c₁ m : ℕ, Nat.sqrt m < c₁ →
        (Finset.Icc 1 (Nat.sqrt m)).filter (fun p ↦ c₁ ∣ p) = ∅ := fun c₁ m hlt ↦
      Finset.filter_eq_empty_iff.mpr fun p hp hdvd ↦ by
        have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
        have hp_sq : p ≤ Nat.sqrt m := (Finset.mem_Icc.mp hp).2
        have hc1_le_p : c₁ ≤ p := Nat.le_of_dvd hp1 hdvd
        omega
    by_cases hn9 : n < 9
    · have hnoncop0 : crankThreeG1Noncoprime a c n = 0 := by
        rw [crankThreeG1Noncoprime, Finset.sum_eq_zero (fun β hβ ↦ ?_), mul_zero]
        have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp hβ).1
        have hred := gcd_reduced_odd_ge_three hc_odd hbI.1 hbI.2
        have hsq2 : Nat.sqrt n < c / Nat.gcd β c :=
          (Nat.sqrt_lt'.mpr (by omega : n < 3 ^ 2)).trans_le hred.2.2.1
        rw [rootSigmaOneMain_def, hsqrt_empty _ _ hsq2, Finset.sum_empty, mul_zero, mul_zero]
      rw [hnoncop0, norm_zero, zero_add]
      refine hG2.trans ?_
      have hc_nn : 0 ≤ (c : ℝ) := by positivity
      have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have h04 : 0.40 * (c : ℝ) ≤ (c : ℝ) / 2 := by linarith
      gcongr
    · push Not at hn9
      have hc9R : (9 : ℝ) ≤ (c : ℝ) := mod_cast hc9
      have hn9R : (9 : ℝ) ≤ (n : ℝ) := mod_cast hn9
      have hd_lb : 49 / 648 ≤ deltaZero c 3 := by
        rw [deltaZero_def]
        have hcR0 : (c : ℝ) ≠ 0 := by positivity
        have hdiff : 1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) + ((3 : ℕ) : ℝ) / 24 - 49 / 648 =
            ((c : ℝ) - 9) * (8 * (c : ℝ) - 9) / (162 * (c : ℝ) ^ 2) := by
          field_simp [hcR0]; ring
        have hnn : 0 ≤ ((c : ℝ) - 9) * (8 * (c : ℝ) - 9) / (162 * (c : ℝ) ^ 2) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
        linarith
      have h2d_lb : 7 / 9 ≤ 2 * Real.sqrt (2 * deltaZero c 3) := by
        have : 7 / 18 ≤ Real.sqrt (2 * deltaZero c 3) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
        linarith
      have hexp_ge : 1.23 * (n : ℝ) * Real.sqrt (n : ℝ) < Real.exp ((4 / 9) * muThree n) := by
        have hμ_pos : 0 < muThree n := muThree_pos hn
        have hμ_ge : 1.95 * Real.sqrt (n : ℝ) < (4 / 9) * muThree n := by
          rw [muThree_def]
          have hsq71 : 1.404 * Real.sqrt (n : ℝ) < Real.sqrt (2 * (n : ℝ) - 1 / 4) := by
            rw [Real.lt_sqrt (by positivity)]
            nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))]
          nlinarith [Real.pi_gt_d4, Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ))]
        have hsum := Real.sum_le_exp_of_nonneg (x := (4 / 9) * muThree n) (by positivity) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hsum
        have h3 : ((4 / 9) * muThree n) ^ 3 / 6 < Real.exp ((4 / 9) * muThree n) := by
          have hpos : 0 < (4 / 9) * muThree n := by positivity
          have h01 : 0 < 1 + (4 / 9) * muThree n + ((4 / 9) * muThree n) ^ 2 / 2 := by positivity
          linarith
        have hpow : (1.95 * Real.sqrt (n : ℝ)) ^ 3 / 6 < ((4 / 9) * muThree n) ^ 3 / 6 := by gcongr
        have hcube : (1.95 * Real.sqrt (n : ℝ)) ^ 3 / 6 =
            (1.95 ^ 3 / 6) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [show (1.95 * Real.sqrt (n : ℝ)) ^ 3 / 6 =
              (1.95 ^ 3 / 6) * (Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) by ring,
            Real.sq_sqrt (by positivity)]
        have : 0 < (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
        nlinarith
      have hsq3 : (3 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 3 ^ 2 ≤ n)
      have hterm_nc : ∀ β ∈ (Finset.Ico 1 c).filter (fun β ↦ ¬ Nat.Coprime β c),
          ‖Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
              rootSigmaOneMain 3 (β / Nat.gcd β c) (c / Nat.gcd β c) n‖ ≤
            0.30 / (8 * (n : ℝ) - 1) *
              Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := by
        intro β hβ
        have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp hβ).1
        set g := Nat.gcd β c; set β₁ := β / g; set c₁ := c / g
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right β (by omega)
        have hcop := Nat.coprime_div_gcd_div_gcd hg_pos
        have hred := gcd_reduced_odd_ge_three hc_odd hbI.1 hbI.2
        rw [norm_mul, norm_cexp_phase, one_mul]
        by_cases hc1_le_n : c₁ ≤ Nat.sqrt n
        · have hbd := norm_rootSigmaOneMain_three_le hred.2.1 hred.2.2.1 hcop hn
          have hc1_le_nR : (c₁ : ℝ) ≤ (n : ℝ) :=
            mod_cast hc1_le_n.trans (Nat.sqrt_le_self n)
          have hsq_prod : Real.sqrt (c₁ : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hc1_le_nR)
              (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
          have hc1R : (3 : ℝ) ≤ (c₁ : ℝ) := mod_cast hred.2.2.1
          have hexp_diff : muThree n / (c₁ : ℝ) - 2 * Real.sqrt (2 * deltaZero c 3) * muThree n ≤
              -(4 / 9 * muThree n) := by
            have h1 : muThree n / (c₁ : ℝ) ≤ muThree n / 3 :=
              div_le_div_of_nonneg_left (muThree_pos hn).le (by norm_num) hc1R
            have h2 : 7 / 9 * muThree n ≤ 2 * Real.sqrt (2 * deltaZero c 3) * muThree n :=
              mul_le_mul_of_nonneg_right h2d_lb (muThree_pos hn).le
            linarith
          have hexp_split : Real.exp (muThree n / (c₁ : ℝ)) =
              Real.exp (muThree n / (c₁ : ℝ) - 2 * Real.sqrt (2 * deltaZero c 3) * muThree n) *
                Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := by
            rw [← Real.exp_add]; congr 1; ring
          have hinv_exp : Real.exp (-(4 / 9 * muThree n)) ≤
              (1.23 * (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by
            rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hexp_ge.le
          have hcoeff : 1.0816 * (n : ℝ) * (1.23 * (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ ≤ 0.30 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            have : (n : ℝ) * 1.0816 ≤ (n : ℝ) * (0.30 * 1.23 * Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
            linarith
          calc _ ≤ 1.0816 * (n : ℝ) / (8 * (n : ℝ) - 1) *
                  (Real.exp (-(4 / 9 * muThree n)) *
                    Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n)) := by
                refine hbd.trans ?_; rw [hexp_split]
                have h1 : 1.0816 * Real.sqrt (c₁ : ℝ) * Real.sqrt (n : ℝ) ≤ 1.0816 * (n : ℝ) := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq_prod (by norm_num)
                have h2 := Real.exp_le_exp.mpr hexp_diff
                gcongr
            _ ≤ 1.0816 * (n : ℝ) / (8 * (n : ℝ) - 1) *
                  ((1.23 * (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ *
                    Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n)) := by gcongr
            _ = (1.0816 * (n : ℝ) * (1.23 * (n : ℝ) * Real.sqrt (n : ℝ))⁻¹) /
                  (8 * (n : ℝ) - 1) *
                  Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := by ring
            _ ≤ _ := by gcongr
        · push Not at hc1_le_n
          rw [rootSigmaOneMain_def, hsqrt_empty _ _ hc1_le_n, Finset.sum_empty, mul_zero,
            norm_zero]
          positivity
      have hnc_bd : ‖crankThreeG1Noncoprime a c n‖ ≤
          0.10 * (c : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
            Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := by
        rw [crankThreeG1Noncoprime, norm_mul, norm_div, norm_one, Complex.norm_natCast]
        have hcard : (((Finset.Ico 1 c).filter (fun β ↦ ¬ Nat.Coprime β c)).card : ℝ) ≤ (c : ℝ) :=
          mod_cast ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega))
        have h03 : 0.30 ≤ 0.10 * (c : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
        let M : ℝ := 0.30 / (8 * (n : ℝ) - 1) *
          Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n)
        have hM_nn : 0 ≤ M := by dsimp [M]; positivity
        calc (1 / (c : ℝ)) * ‖∑ β ∈ _, _‖
            ≤ (1 / (c : ℝ)) * ∑ β ∈ _, _ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (1 / (c : ℝ)) * ∑ _β ∈ _, M :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_nc) (by positivity)
          _ = (((Finset.Ico 1 c).filter (fun β ↦ ¬ Nat.Coprime β c)).card : ℝ) / (c : ℝ) * M := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 1 * M := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) hM_nn
          _ ≤ 0.10 * (c : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
                Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := by
              rw [one_mul]; dsimp [M]; gcongr
      calc ‖crankThreeG1Noncoprime a c n‖ + ‖crankThreeG2 a c n‖
          ≤ 0.10 * (c : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
                Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) +
              0.40 * (c : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
                Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := add_le_add hnc_bd hG2
        _ = (c : ℝ) / 2 * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
              Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) := by ring

end Papers.arxiv_2304_06316
