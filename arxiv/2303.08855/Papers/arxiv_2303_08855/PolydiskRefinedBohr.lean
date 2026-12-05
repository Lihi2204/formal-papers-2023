module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "Refined
   Bohr inequality for functions in $\mathbb{C}^n$ and in complex Banach spaces",
   arXiv:2303.08855, https://arxiv.org/abs/2303.08855. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08855.PolydiskBohr

/-!
# Refined Bohr Inequalities on the Open Unit Polydisk in $\mathbb{C}^n$

This module formalizes, under standard Lean axioms, the refined quadratic-weighted Bohr
inequalities for holomorphic mappings on the open unit polydisk $\mathbb{D}^n \subset \mathbb{C}^n$
from Section 2 of Sabir Ahammed and Molla Basir Ahamed (`arXiv:2303.08855v1`), together with
sharpness proofs. Concrete counterexamples and a joint-satisfiability witness documenting the
index-range, coordinate-boundedness, and norm-commutation hypotheses live in
`Papers.arxiv_2303_08855.PolydiskCounterexamples`.

## Main declarations

- **Refined polydisk gap Bohr functionals and inequalities**:
  - `Papers.arxiv_2303_08855.polydiskLiteralGapFunctional`,
    `Papers.arxiv_2303_08855.polydiskRepairedGapFunctional`,
    `Papers.arxiv_2303_08855.polydiskShiftedGapFunctional`,
    `Papers.arxiv_2303_08855.coordRepairedGapFunctional`,
    `Papers.arxiv_2303_08855.coordShiftedGapFunctional`.
  - `Papers.arxiv_2303_08855.polydisk_literal_gap_zero_bohr_le`: unconditional $m = 0$ norm-type
    refined Bohr inequality for `polydiskLiteralGapFunctional 0 N f z` across all $n \ge 1$ and
    $N \ge 1$.
  - `Papers.arxiv_2303_08855.polydisk_coord_shifted_gap_bohr_le`,
    `Papers.arxiv_2303_08855.polydisk_coord_repaired_gap_bohr_le`,
    `Papers.arxiv_2303_08855.polydisk_dominated_shifted_gap_bohr_le`,
    `Papers.arxiv_2303_08855.polydisk_dominated_repaired_gap_bohr_le`,
    `Papers.arxiv_2303_08855.polydisk_gap_radius_one_zero_sharp`,
    `Papers.arxiv_2303_08855.polydisk_gap_radius_two_one_sharp`.
- **Refined polydisk arithmetic-progression Bohr inequalities**:
  - `Papers.arxiv_2303_08855.polydiskApFunctional`,
    `Papers.arxiv_2303_08855.coordApFunctional`,
    `Papers.arxiv_2303_08855.polydisk_coord_ap_refined_bohr_le`,
    `Papers.arxiv_2303_08855.polydisk_dominated_ap_refined_bohr_le`,
    `Papers.arxiv_2303_08855.polydisk_monomial_ap_refined_bohr_le`,
    `Papers.arxiv_2303_08855.polydisk_ap_unrefined_le_polydiskApFunctional`,
    `Papers.arxiv_2303_08855.polydisk_ap_refined_radius_sharp`.
- **Counterexamples and joint-satisfiability witness (in
  `Papers.arxiv_2303_08855.PolydiskCounterexamples`, not this module)**:
  - `Papers.arxiv_2303_08855.errata_literal_gap_includes_m_gt_one`,
    `Papers.arxiv_2303_08855.errata_off_max_coord_unbounded_gt_one`,
    `Papers.arxiv_2303_08855.errata_polydisk_gap_norm_commute_gt_one`,
    `Papers.arxiv_2303_08855.errata_polydisk_ap_norm_commute_gt_one`,
    `Papers.arxiv_2303_08855.errata_polydisk_unref_ap_norm_commute_gt_one`,
    `Papers.arxiv_2303_08855.nonvacuity_polydisk_bidisk_moebius`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.08855v1`):
- `\label{Thm-2.5}` (lines 353–359, 392–451): `polydiskLiteralGapFunctional`,
  `polydiskRepairedGapFunctional`, `polydiskShiftedGapFunctional`,
  `coordRepairedGapFunctional`, `coordShiftedGapFunctional`,
  `polydisk_coord_shifted_gap_bohr_le`, `polydisk_coord_repaired_gap_bohr_le`,
  `polydisk_gap_radius_one_zero_sharp`, `polydisk_gap_radius_two_one_sharp`.
- `\label{Thm-2.6}` (lines 361–367, 452–467): `polydisk_literal_gap_zero_bohr_le`,
  `polydisk_dominated_shifted_gap_bohr_le`, `polydisk_dominated_repaired_gap_bohr_le`.
- `\label{BS-thm-2.7}` (lines 369–379, 468–513): `polydiskApFunctional`, `coordApFunctional`,
  `polydisk_coord_ap_refined_bohr_le`, `polydisk_dominated_ap_refined_bohr_le`,
  `polydisk_ap_refined_radius_sharp`.
- `\label{BS-cor-2.1}` (lines 381–387): `polydisk_monomial_ap_refined_bohr_le`.
- Unlabelled corollary on line 388: `polydisk_ap_unrefined_le_polydiskApFunctional`.

## Formalization notes

- **Quadratic tail index cutoff when $m \ge 1$**: In `\label{Thm-2.5}` and `\label{Thm-2.6}`, the
  printed formulas sum the quadratic tail from $s = \lfloor (N - 1) / 2 \rfloor + 1$ directly on the
  original series rather than on the reduced series $\omega(\lambda) = \lambda^{-m} h(\lambda)$
  (whose tail begins at degree $N - m$). When $m \ge 1$ and $\lfloor (N - 1) / 2 \rfloor + 1 \le m$
  (for instance $m = 1, N = 2$), the index $s = m$ enters the quadratic sum and double-counts the
  leading $m$-th homogeneous term (`PolydiskCounterexamples`:
  `errata_literal_gap_includes_m_gt_one`). Starting the quadratic tail at $s = N$ resolves this
  (`polydiskRepairedGapFunctional`, `polydiskShiftedGapFunctional`), while at $m = 0$ the literal
  and repaired functionals coincide (`polydisk_literal_gap_zero_bohr_le`).
- **Boundedness of off-maximal coordinates**: In `\label{Thm-2.5}`, bounding only a single
  coordinate $f_j$ attaining $|z_j| = \|z\|$ leaves the remaining coordinates $f_l$ ($l \ne j$)
  unconstrained, so the full supremum norm $\|D^s f(0)(z^s)\| / s!$ can be arbitrarily large
  (`PolydiskCounterexamples`: `errata_off_max_coord_unbounded_gt_one`). Either bounding coordinate
  $j$ itself or requiring coordinate $j$ (or all coordinates via
  $f : \mathbb{D}^n \to \overline{\mathbb{D}^n}$) to control the higher-degree terms yields the
  intended bound.
- **Norm-sum commutation for $n \ge 2$**: In `\label{Thm-2.5}`, and `\label{BS-cor-2.1}`,
  passing from coordinatewise slice bounds to
  $\sum_s \|D^s f(0)(z^s) / s!\|$ exchanges $\max_{1 \le l \le n}$ with $\sum_s$ when distinct
  degrees $s$ achieve their maximum modulus at different coordinates $l$ and individual term bounds
  no longer suffice (`PolydiskCounterexamples`: `errata_polydisk_unref_ap_norm_commute_gt_one`,
  `errata_polydisk_gap_norm_commute_gt_one`, `errata_polydisk_ap_norm_commute_gt_one`). Notably,
  the $m = 0$ case of `\label{Thm-2.6}` holds unconditionally for all $n \ge 1$ because Wiener's
  individual bound $|b_s| \le 1 - |b_m|^2$ is uniform in $l$.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2303_08855

/-! ### 1. Refined Polydisk Gap Bohr Functionals and Inequalities -/

section RefinedPolydiskGapBohr

/-- Literal printed quadratic-weighted gap Bohr functional $\mathcal{A}^f_m(z)$ /
$\mathcal{B}^f_m(z)$ from Theorems 2.5 and 2.6 (`arXiv:2303.08855v1`), summing the quadratic tail
starting at `t + 1` (`t = (N - 1) / 2`) directly on `f`. -/
@[expose] noncomputable def polydiskLiteralGapFunctional {n : ℕ} (m N : ℕ)
    (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) : ℝ :=
  let t : ℕ := (N - 1) / 2
  ‖homogTaylorTerm f m z‖ +
    (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z‖) +
    Real.sign (t : ℝ) *
      (∑ s ∈ Finset.Icc 1 t,
        ‖homogTaylorTerm f s z‖ ^ 2 * (‖z‖ ^ ((N : ℤ) - 2 * (s : ℤ)) / (1 - ‖z‖))) +
    (‖z‖ ^ m / (‖z‖ ^ m + ‖homogTaylorTerm f m z‖) + ‖z‖ / (1 - ‖z‖)) *
      (∑' j : ℕ, ‖homogTaylorTerm f (j + t + 1) z‖ ^ 2)

/-- Unfolding formula for `polydiskLiteralGapFunctional`. -/
theorem polydiskLiteralGapFunctional_def {n : ℕ} (m N : ℕ) (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) :
    polydiskLiteralGapFunctional m N f z =
      let t : ℕ := (N - 1) / 2
      ‖homogTaylorTerm f m z‖ +
        (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z‖) +
        Real.sign (t : ℝ) *
          (∑ s ∈ Finset.Icc 1 t,
            ‖homogTaylorTerm f s z‖ ^ 2 * (‖z‖ ^ ((N : ℤ) - 2 * (s : ℤ)) / (1 - ‖z‖))) +
        (‖z‖ ^ m / (‖z‖ ^ m + ‖homogTaylorTerm f m z‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' j : ℕ, ‖homogTaylorTerm f (j + t + 1) z‖ ^ 2) := rfl

/-- Repaired polydisk quadratic-weighted gap Bohr functional starting the quadratic tail at the
true gap degree `N` (matching the proof of Theorem 2.5 via the reduced series `z ↦ ω(z)`). -/
@[expose] noncomputable def polydiskRepairedGapFunctional {n : ℕ} (m N : ℕ)
    (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) : ℝ :=
  ‖homogTaylorTerm f m z‖ +
    (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z‖) +
    (‖z‖ ^ m / (‖z‖ ^ m + ‖homogTaylorTerm f m z‖) + ‖z‖ / (1 - ‖z‖)) *
      (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z‖ ^ 2)

/-- Unfolding formula for `polydiskRepairedGapFunctional`. -/
theorem polydiskRepairedGapFunctional_def {n : ℕ} (m N : ℕ) (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) :
    polydiskRepairedGapFunctional m N f z =
      ‖homogTaylorTerm f m z‖ +
        (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z‖) +
        (‖z‖ ^ m / (‖z‖ ^ m + ‖homogTaylorTerm f m z‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z‖ ^ 2) := rfl

/-- Shifted-cutoff polydisk gap Bohr functional using the reduced series cutoff
`t' = (N - m - 1) / 2` (since the reduced series `ω` has degree `N - m` tail). -/
@[expose] noncomputable def polydiskShiftedGapFunctional {n : ℕ} (m N : ℕ)
    (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) : ℝ :=
  let t' : ℕ := (N - m - 1) / 2
  ‖homogTaylorTerm f m z‖ +
    (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z‖) +
    (‖z‖ ^ m / (‖z‖ ^ m + ‖homogTaylorTerm f m z‖) + ‖z‖ / (1 - ‖z‖)) *
      (∑' k : ℕ, ‖homogTaylorTerm f (k + m + t' + 1) z‖ ^ 2)

/-- Unfolding formula for `polydiskShiftedGapFunctional`. -/
theorem polydiskShiftedGapFunctional_def {n : ℕ} (m N : ℕ) (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) :
    polydiskShiftedGapFunctional m N f z =
      let t' : ℕ := (N - m - 1) / 2
      ‖homogTaylorTerm f m z‖ +
        (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z‖) +
        (‖z‖ ^ m / (‖z‖ ^ m + ‖homogTaylorTerm f m z‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' k : ℕ, ‖homogTaylorTerm f (k + m + t' + 1) z‖ ^ 2) := rfl

/-- Coordinatewise repaired gap Bohr functional on coordinate `l : Fin n`. -/
@[expose] noncomputable def coordRepairedGapFunctional {n : ℕ} (m N : ℕ)
    (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) (l : Fin n) : ℝ :=
  ‖homogTaylorTerm f m z l‖ +
    (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z l‖) +
    (‖z‖ ^ m / (‖z‖ ^ m + ‖homogTaylorTerm f m z l‖) + ‖z‖ / (1 - ‖z‖)) *
      (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z l‖ ^ 2)

/-- Unfolding formula for `coordRepairedGapFunctional`. -/
theorem coordRepairedGapFunctional_def {n : ℕ} (m N : ℕ) (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) (l : Fin n) :
    coordRepairedGapFunctional m N f z l =
      ‖homogTaylorTerm f m z l‖ +
        (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z l‖) +
        (‖z‖ ^ m / (‖z‖ ^ m + ‖homogTaylorTerm f m z l‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z l‖ ^ 2) := rfl

/-- Coordinatewise shifted-cutoff gap Bohr functional on coordinate `l : Fin n`. -/
@[expose] noncomputable def coordShiftedGapFunctional {n : ℕ} (m N : ℕ)
    (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) (l : Fin n) : ℝ :=
  let t' : ℕ := (N - m - 1) / 2
  ‖homogTaylorTerm f m z l‖ +
    (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z l‖) +
    (‖z‖ ^ m / (‖z‖ ^ m + ‖homogTaylorTerm f m z l‖) + ‖z‖ / (1 - ‖z‖)) *
      (∑' k : ℕ, ‖homogTaylorTerm f (k + m + t' + 1) z l‖ ^ 2)

/-- Unfolding formula for `coordShiftedGapFunctional`. -/
theorem coordShiftedGapFunctional_def {n : ℕ} (m N : ℕ) (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) (l : Fin n) :
    coordShiftedGapFunctional m N f z l =
      let t' : ℕ := (N - m - 1) / 2
      ‖homogTaylorTerm f m z l‖ +
        (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z l‖) +
        (‖z‖ ^ m / (‖z‖ ^ m + ‖homogTaylorTerm f m z l‖) + ‖z‖ / (1 - ‖z‖)) *
          (∑' k : ℕ, ‖homogTaylorTerm f (k + m + t' + 1) z l‖ ^ 2) := rfl

/-- For `m + 1 ≤ N` and a function `f` whose Taylor terms vanish for degrees `< N` except `m`,
`polydiskShiftedGapFunctional m N f z = polydiskRepairedGapFunctional m N f z`. -/
theorem polydiskShiftedGapFunctional_eq_repaired {n m N : ℕ} (hN : m + 1 ≤ N)
    {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hvan : ∀ s : ℕ, s < N → s ≠ m → homogTaylorTerm f s = 0) (z : Fin n → ℂ) :
    polydiskShiftedGapFunctional m N f z = polydiskRepairedGapFunctional m N f z := by
  rw [polydiskShiftedGapFunctional_def, polydiskRepairedGapFunctional_def]
  dsimp only
  congr 1
  congr 1
  let t' : ℕ := (N - m - 1) / 2
  let d : ℕ := N - (m + t' + 1)
  have hd : m + t' + 1 + d = N := by dsimp only [d, t']; omega
  by_cases hsum : Summable fun k : ℕ ↦ ‖homogTaylorTerm f (k + m + t' + 1) z‖ ^ 2
  · have hsplit := ((hasSum_nat_add_iff' d).mpr hsum.hasSum).tsum_eq
    have hpref : ∑ i ∈ Finset.range d, ‖homogTaylorTerm f (i + m + t' + 1) z‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hid : i < d := Finset.mem_range.mp hi
        have hlt : i + m + t' + 1 < N := by omega
        have hne : i + m + t' + 1 ≠ m := by omega
        rw [hvan _ hlt hne, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
    rw [hpref, sub_zero] at hsplit
    rw [← hsplit]
    congr 1 with j
    rw [show j + d + m + t' + 1 = j + N by omega]
  · have hsumN : ¬ Summable fun j : ℕ ↦ ‖homogTaylorTerm f (j + N) z‖ ^ 2 := fun hN_sum ↦
      hsum <| ((summable_nat_add_iff d).mp <| by
        simpa only [show ∀ k : ℕ, k + d + m + t' + 1 = k + N by intro k; omega] using hN_sum)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsumN]

private lemma coordShiftedGapFunctional_eq_repaired {n m N : ℕ} (hN : m + 1 ≤ N)
    {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hvan : ∀ s : ℕ, s < N → s ≠ m → homogTaylorTerm f s = 0) (z : Fin n → ℂ) (l : Fin n) :
    coordShiftedGapFunctional m N f z l = coordRepairedGapFunctional m N f z l := by
  rw [coordShiftedGapFunctional_def, coordRepairedGapFunctional_def]
  dsimp only
  congr 1
  congr 1
  let t' : ℕ := (N - m - 1) / 2
  let d : ℕ := N - (m + t' + 1)
  by_cases hsum : Summable fun k : ℕ ↦ ‖homogTaylorTerm f (k + m + t' + 1) z l‖ ^ 2
  · have hsplit := ((hasSum_nat_add_iff' d).mpr hsum.hasSum).tsum_eq
    have hpref : ∑ i ∈ Finset.range d, ‖homogTaylorTerm f (i + m + t' + 1) z l‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hid : i < d := Finset.mem_range.mp hi
        have hlt : i + m + t' + 1 < N := by omega
        have hne : i + m + t' + 1 ≠ m := by omega
        rw [hvan _ hlt hne, Pi.zero_apply, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
    rw [hpref, sub_zero] at hsplit
    rw [← hsplit]
    congr 1 with j
    rw [show j + d + m + t' + 1 = j + N by omega]
  · have hsumN : ¬ Summable fun j : ℕ ↦ ‖homogTaylorTerm f (j + N) z l‖ ^ 2 := fun hN_sum ↦
      hsum <| ((summable_nat_add_iff d).mp <| by
        simpa only [show ∀ k : ℕ, k + d + m + t' + 1 = k + N by intro k; omega] using hN_sum)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsumN]

private lemma polydisk_m0_coord_eq_tail_bound {n N : ℕ} [NeZero n] (hN : 1 ≤ N)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + N) w) (f w - homogTaylorTerm f 0 w))
    (heq0 : ∀ l : Fin n, ‖f 0 l‖ = ‖f 0‖)
    {z : Fin n → ℂ} (hz0 : z ≠ 0) (hz_lt : ‖z‖ < 1) :
    let r : ℝ := ‖z‖
    let a : ℝ := ‖f 0‖
    a ≤ 1 ∧
      (∀ j : ℕ, ‖homogTaylorTerm f (j + N) z‖ ≤ (1 - a ^ 2) * r ^ (j + N)) ∧
      (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z‖) ≤ (1 - a ^ 2) * r ^ N / (1 - r) ∧
      (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z‖ ^ 2) ≤
        ((1 - a ^ 2) * r ^ N) ^ 2 / (1 - r ^ 2) := by
  intro r a
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  have ha_le : a ≤ 1 := mem_closedBall_zero_iff.mp (hmaps h0)
  obtain ⟨z₀, _, _, hz_eq, hmem⟩ := unit_ray_props hz0
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hmaps_coord : ∀ l : Fin n,
      Set.MapsTo (fun ζ : ℂ ↦ f (ζ • z₀) l) (Metric.ball 0 1) (Metric.closedBall 0 1) :=
    fun l ζ hζ ↦ by
      rw [mem_closedBall_zero_iff]
      exact (norm_le_pi_norm (f (ζ • z₀)) l).trans
        (mem_closedBall_zero_iff.mp (hmaps (hmem ζ hζ)))
  have hbm : ∀ l : Fin n, ‖homogTaylorTerm (fun w ↦ f w l) 0 z₀‖ = a := fun l ↦ by
    rw [homogTaylorTerm_zero, heq0 l]
  have hcoeff_le : ∀ j : ℕ, ‖homogTaylorTerm f (j + N) z‖ ≤ (1 - a ^ 2) * r ^ (j + N) :=
    fun j ↦ by
      conv_lhs => rw [hz_eq]
      rw [norm_homogTaylorTerm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        norm_homogTaylorTerm_pi isOpen_ball h0 hf (j + N) z₀, mul_comm (r ^ (j + N))]
      refine mul_le_mul_of_nonneg_right
        ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun l _ ↦ ?_)
        (pow_nonneg hr_pos.le (j + N))
      have hw := (gapSeries_norm_coeff_le hN
        (b := fun d ↦ homogTaylorTerm (fun w ↦ f w l) d z₀) (hmaps_coord l)
        (fun ζ hζ ↦ hasSum_coord_gap_slice hf hsum hmem l hζ) j).2
      rwa [hbm l] at hw
  have htsum_le := unrefined_tail_sum_le_of_coeff_bound N
    (fun d ↦ homogTaylorTerm f d z) hr_pos.le hz_lt hcoeff_le
  have hr2_lt : r ^ 2 < 1 := pow_lt_one₀ hr_pos.le hz_lt two_ne_zero
  have hsq_le : ∀ j : ℕ, ‖homogTaylorTerm f (j + N) z‖ ^ 2 ≤
      ((1 - a ^ 2) * r ^ N) ^ 2 * (r ^ 2) ^ j := fun j ↦ by
    have hnn : 0 ≤ (1 - a ^ 2) * r ^ (j + N) :=
      mul_nonneg (by nlinarith [norm_nonneg (f 0), ha_le]) (pow_nonneg hr_pos.le _)
    refine (pow_le_pow_left₀ (norm_nonneg _) (hcoeff_le j) 2).trans_eq ?_
    rw [mul_pow, mul_pow, pow_add, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    ring
  have hgeom2 : Summable fun j : ℕ ↦ ((1 - a ^ 2) * r ^ N) ^ 2 * (r ^ 2) ^ j :=
    (summable_geometric_of_lt_one (sq_nonneg r) hr2_lt).mul_left (((1 - a ^ 2) * r ^ N) ^ 2)
  have hsumm2 : Summable fun j : ℕ ↦ ‖homogTaylorTerm f (j + N) z‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hsq_le hgeom2
  have htsum2_le : (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z‖ ^ 2) ≤
      ((1 - a ^ 2) * r ^ N) ^ 2 / (1 - r ^ 2) := by
    refine (hsumm2.tsum_le_tsum hsq_le hgeom2).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2_lt, div_eq_mul_inv]
  exact ⟨ha_le, hcoeff_le, htsum_le, htsum2_le⟩

private lemma m0_quad_weight_bound {N : ℕ} (hN : 1 ≤ N) {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hphi : r ≤ bohrPolyRadius N 0) :
    a + (1 - a ^ 2) * r ^ N / (1 - r) +
      (1 / (1 + a) + r / (1 - r)) * (((1 - a ^ 2) * r ^ N) ^ 2 / (1 - r ^ 2)) ≤ 1 := by
  have hR := bohrPolyRadius_mem_Ioo (N := N) (m := 0) hN
  have hr1 : r < 1 := hphi.trans_lt hR.2
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1pr : 0 < 1 + r := by linarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1a : 0 < 1 + a := by linarith
  have hphi_le : 2 * r ^ N ≤ 1 - r := by
    have h1 : phi1 N r ≤ 0 := by
      have hroot : phi1 N (bohrPolyRadius N 0) = 0 :=
        (isGreatest_pos_root_phi1_bohrPolyRadius hN).1.2
      exact ((strictMonoOn_phi1 N).monotoneOn hr0 hR.1.le hphi).trans_eq hroot
    simp only [phi1_apply] at h1
    linarith
  have h1r_lt1 : 1 - r ≤ 1 := by linarith
  have hrN_le_half : r ^ N ≤ 1 / 2 := by linarith
  have hrN2_le : 4 * (r ^ N) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith [pow_nonneg hr0 N]
  have hwt_le : (1 / (1 + a) + r / (1 - r)) * (((1 - a ^ 2) * r ^ N) ^ 2 / (1 - r ^ 2)) ≤
      (1 - a) * (1 - a ^ 2) / 4 := by
    have heq : (1 / (1 + a) + r / (1 - r)) * (((1 - a ^ 2) * r ^ N) ^ 2 / (1 - r ^ 2)) =
        ((1 - a) * (1 - a ^ 2)) * (1 + a * r) * (r ^ N) ^ 2 / ((1 - r) ^ 2 * (1 + r)) := by
      have h1r2_fac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [h1r2_fac]
      field_simp [h1a.ne', h1r.ne', h1pr.ne']
      ring
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum_le : 4 * ((1 - a) * (1 - a ^ 2) * (1 + a * r) * (r ^ N) ^ 2) ≤
        (1 - a) * (1 - a ^ 2) * (1 + r) * (1 - r) ^ 2 := by
      have h4r : 4 * (1 + a * r) * (r ^ N) ^ 2 ≤ (1 + r) * (1 - r) ^ 2 := by
        have har : 1 + a * r ≤ 1 + r := by nlinarith
        nlinarith [sq_nonneg (1 - r)]
      have ha_prod : 0 ≤ (1 - a) * (1 - a ^ 2) := mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    linarith
  have hlin_le : (1 - a ^ 2) * r ^ N / (1 - r) ≤ (1 - a ^ 2) / 2 := by
    rw [div_le_div_iff₀ h1r (by positivity)]
    have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
    nlinarith
  have hsum_le : a + (1 - a ^ 2) / 2 + (1 - a) * (1 - a ^ 2) / 4 ≤ 1 := by
    have hnn : 0 ≤ (1 - a) * (a * (1 - a)) :=
      mul_nonneg (sub_nonneg.mpr ha1) (mul_nonneg ha0 (sub_nonneg.mpr ha1))
    nlinarith [sq_nonneg (1 - a)]
  linarith

/-- **Unconditional $m = 0$ norm-type refined polydisk gap Bohr inequality**: for `n ≥ 1`, `N ≥ 1`,
`f : (Fin n → ℂ) → (Fin n → ℂ)` holomorphic on `Metric.ball 0 1` into `Metric.closedBall 0 1`
with `homogTaylorTerm f s = 0` for `1 ≤ s < N`, and `‖f 0 l‖ = ‖f 0‖` for all `l : Fin n`, the
literal printed functional `polydiskLiteralGapFunctional 0 N f z` (which matches
`polydiskRepairedGapFunctional 0 N f z`) is at most `1` whenever `‖z‖ ≤ bohrPolyRadius N 0`. -/
theorem polydisk_literal_gap_zero_bohr_le {n N : ℕ} [NeZero n] (hN : 1 ≤ N)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hvan : ∀ s : ℕ, 1 ≤ s → s < N → homogTaylorTerm f s = 0)
    (heq0 : ∀ l : Fin n, ‖f 0 l‖ = ‖f 0‖)
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ bohrPolyRadius N 0) :
    polydiskLiteralGapFunctional 0 N f z ≤ 1 := by
  have hR := bohrPolyRadius_mem_Ioo (N := N) (m := 0) hN
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  have hvan' : ∀ s : ℕ, s < N → s ≠ 0 → homogTaylorTerm f s = 0 := fun s hs hne ↦
    hvan s (Nat.one_le_iff_ne_zero.mpr hne) hs
  have hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + N) w) (f w - homogTaylorTerm f 0 w) := by
    intro w hw
    have hfull := hf.hasSum_iteratedFDeriv_ball hw
    have hfull' : HasSum (fun s : ℕ ↦ homogTaylorTerm f s w) (f w) := by
      refine hfull.congr_fun fun s ↦ ?_
      simp only [homogTaylorTerm_apply]
    have htail := (hasSum_nat_add_iff' N).mpr hfull'
    have hpref : ∑ s ∈ Finset.range N, homogTaylorTerm f s w = homogTaylorTerm f 0 w := by
      rw [Finset.sum_eq_single 0]
      · intro s hs hs0
        rw [hvan' s (Finset.mem_range.mp hs) hs0, Pi.zero_apply]
      · intro h0_not
        exact absurd (Finset.mem_range.mpr hN) h0_not
    rwa [hpref] at htail
  have hlit_eq : polydiskLiteralGapFunctional 0 N f z = polydiskRepairedGapFunctional 0 N f z := by
    rw [polydiskLiteralGapFunctional_def, polydiskRepairedGapFunctional_def]
    dsimp only
    let t : ℕ := (N - 1) / 2
    have hfin0 : ∑ s ∈ Finset.Icc 1 t,
        ‖homogTaylorTerm f s z‖ ^ 2 * (‖z‖ ^ ((N : ℤ) - 2 * (s : ℤ)) / (1 - ‖z‖)) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rcases Finset.mem_Icc.mp hs with ⟨hs1, hst⟩
        have hsN : s < N := by dsimp [t] at hst; omega
        rw [hvan s hs1 hsN, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, zero_mul]
    rw [hfin0, mul_zero, add_zero]
    congr 1
    congr 1
    let d : ℕ := N - (t + 1)
    have hd : t + 1 + d = N := by dsimp [t, d]; omega
    by_cases hsum_t : Summable fun j : ℕ ↦ ‖homogTaylorTerm f (j + t + 1) z‖ ^ 2
    · have hsplit := ((hasSum_nat_add_iff' d).mpr hsum_t.hasSum).tsum_eq
      have hpref0 : ∑ i ∈ Finset.range d, ‖homogTaylorTerm f (i + t + 1) z‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hid : i < d := Finset.mem_range.mp hi
          rw [hvan (i + t + 1) (by omega) (by omega), Pi.zero_apply, norm_zero,
            zero_pow two_ne_zero]
      rw [hpref0, sub_zero] at hsplit
      rw [← hsplit]
      congr 1 with j
      rw [show j + d + t + 1 = j + N by omega]
    · have hsum_N : ¬ Summable fun j : ℕ ↦ ‖homogTaylorTerm f (j + N) z‖ ^ 2 := fun hN_s ↦
        hsum_t <| (summable_nat_add_iff d).mp <| by
          simpa only [show ∀ k : ℕ, k + d + t + 1 = k + N by intro k; omega] using hN_s
      rw [tsum_eq_zero_of_not_summable hsum_t, tsum_eq_zero_of_not_summable hsum_N]
  rw [hlit_eq, polydiskRepairedGapFunctional_def]
  by_cases hz0 : z = 0
  · subst hz0
    have htail : ∀ j : ℕ, ‖homogTaylorTerm f (j + N) 0‖ = 0 := fun j ↦ by
      rw [homogTaylorTerm_zero_right f (by omega), norm_zero]
    simp only [htail, tsum_zero, add_zero, zero_pow two_ne_zero, mul_zero]
    rw [homogTaylorTerm_zero]
    exact mem_closedBall_zero_iff.mp (hmaps h0)
  · have hz_lt : ‖z‖ < 1 := hz.trans_lt hR.2
    obtain ⟨ha_le, _, htsum1, htsum2⟩ :=
      polydisk_m0_coord_eq_tail_bound hN hf hmaps hsum heq0 hz0 hz_lt
    have hm0 : ‖homogTaylorTerm f 0 z‖ = ‖f 0‖ := by rw [homogTaylorTerm_zero]
    have hwt_eq : ‖z‖ ^ 0 / (‖z‖ ^ 0 + ‖f 0‖) + ‖z‖ / (1 - ‖z‖) =
        1 / (1 + ‖f 0‖) + ‖z‖ / (1 - ‖z‖) := by
      rw [pow_zero]
    have hwt_nn : 0 ≤ 1 / (1 + ‖f 0‖) + ‖z‖ / (1 - ‖z‖) :=
      add_nonneg (div_nonneg zero_le_one (by positivity))
        (div_nonneg (norm_nonneg z) (sub_pos.mpr hz_lt).le)
    rw [hm0, hwt_eq]
    have hbound := add_le_add (add_le_add_right htsum1 ‖f 0‖)
      (mul_le_mul_of_nonneg_left htsum2 hwt_nn)
    exact hbound.trans (m0_quad_weight_bound hN (norm_nonneg (f 0)) ha_le (norm_nonneg z) hz)

private lemma coordRepairedGapFunctional_le_one {n m N : ℕ} (hN : m + 1 ≤ N)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + N) w) (f w - homogTaylorTerm f m w))
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ bohrPolyRadius N m) (l : Fin n)
    (hmaps_l : Set.MapsTo (fun w ↦ f w l) (Metric.ball 0 1) (Metric.closedBall 0 1)) :
    coordRepairedGapFunctional m N f z l ≤ 1 := by
  have hR := bohrPolyRadius_mem_Ioo (N := N) (m := m) hN
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  rw [coordRepairedGapFunctional_def]
  by_cases hz0 : z = 0
  · subst hz0
    have htail : ∀ j : ℕ, ‖homogTaylorTerm f (j + N) 0 l‖ = 0 := fun j ↦ by
      rw [homogTaylorTerm_zero_right f (by omega), Pi.zero_apply, norm_zero]
    simp only [htail, tsum_zero, add_zero, zero_pow two_ne_zero, mul_zero]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [homogTaylorTerm_zero]
      exact mem_closedBall_zero_iff.mp (hmaps_l h0)
    · rw [homogTaylorTerm_zero_right f (by omega), Pi.zero_apply, norm_zero]
      exact zero_le_one
  · obtain ⟨z₀, _, _, hz_eq, hmem⟩ := unit_ray_props hz0
    let r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz0
    have hr_lt : r < 1 := hz.trans_lt hR.2
    have hmaps_slice : Set.MapsTo (fun ζ : ℂ ↦ f (ζ • z₀) l) (Metric.ball 0 1)
        (Metric.closedBall 0 1) := fun ζ hζ ↦ hmaps_l (hmem ζ hζ)
    let b_m : ℂ := homogTaylorTerm (fun w ↦ f w l) m z₀
    have hbm_le : ‖b_m‖ ≤ 1 :=
      (gapSeries_norm_coeff_le hN (b := fun d ↦ homogTaylorTerm (fun w ↦ f w l) d z₀)
        hmaps_slice (fun ζ hζ ↦ hasSum_coord_gap_slice hf hsum hmem l hζ) 0).1
    have href := gapSeries_refined_bohr_le hN
      (b := fun d ↦ homogTaylorTerm (fun w ↦ f w l) d z₀) hmaps_slice
      (fun ζ hζ ↦ hasSum_coord_gap_slice hf hsum hmem l hζ) (r := r) ⟨hr_pos.le, hr_lt⟩
    have hm_val : ‖homogTaylorTerm f m z l‖ = ‖b_m‖ * r ^ m := by
      conv_lhs => rw [hz_eq]
      rw [norm_coord_taylor_smul hf hr_pos.le m l, mul_comm]
    have hlin_val : (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z l‖) =
        ∑' j : ℕ, ‖homogTaylorTerm (fun w ↦ f w l) (j + N) z₀‖ * r ^ (j + N) := by
      congr 1 with j
      conv_lhs => rw [hz_eq]
      rw [norm_coord_taylor_smul hf hr_pos.le (j + N) l, mul_comm]
    have hwt_eq : r ^ m / (r ^ m + ‖homogTaylorTerm f m z l‖) + r / (1 - r) =
        1 / (1 + ‖b_m‖) + r / (1 - r) := by
      rw [hm_val]
      have hrm_ne : r ^ m ≠ 0 := (pow_pos hr_pos m).ne'
      have hden_ne : r ^ m + ‖b_m‖ * r ^ m ≠ 0 := by
        have : 0 < r ^ m * (1 + ‖b_m‖) := mul_pos (pow_pos hr_pos m) (by positivity)
        linarith [mul_add (r ^ m) 1 ‖b_m‖, mul_comm ‖b_m‖ (r ^ m)]
      have h1b_ne : 1 + ‖b_m‖ ≠ 0 := by positivity
      congr 1
      field_simp [hrm_ne, hden_ne, h1b_ne]
    have hcoeff_ub : ∀ j : ℕ, ‖homogTaylorTerm (fun w ↦ f w l) (j + N) z₀‖ ^ 2 ≤ 1 := fun j ↦ by
      have hw := (gapSeries_norm_coeff_le hN (b := fun d ↦ homogTaylorTerm (fun w ↦ f w l) d z₀)
        hmaps_slice (fun ζ hζ ↦ hasSum_coord_gap_slice hf hsum hmem l hζ) j).2
      have hle1 : ‖homogTaylorTerm (fun w ↦ f w l) (j + N) z₀‖ ≤ 1 := by
        nlinarith [sq_nonneg ‖b_m‖, norm_nonneg (homogTaylorTerm (fun w ↦ f w l) (j + N) z₀)]
      nlinarith [norm_nonneg (homogTaylorTerm (fun w ↦ f w l) (j + N) z₀)]
    have hgeom_v : Summable fun j : ℕ ↦ r ^ (2 * N - m) * (r ^ 2) ^ j :=
      (summable_geometric_of_lt_one (sq_nonneg r)
        (pow_lt_one₀ hr_pos.le hr_lt two_ne_zero)).mul_left _
    have hv_summ : Summable fun j : ℕ ↦
        ‖homogTaylorTerm (fun w ↦ f w l) (j + N) z₀‖ ^ 2 * r ^ (2 * (j + N) - m) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hgeom_v
      have hpow_eq : r ^ (2 * (j + N) - m) = r ^ (2 * N - m) * (r ^ 2) ^ j := by
        rw [← pow_mul, ← pow_add, show 2 * N - m + 2 * j = 2 * (j + N) - m by omega]
      rw [hpow_eq]
      exact mul_le_of_le_one_left
        (mul_nonneg (pow_nonneg hr_pos.le _) (pow_nonneg (sq_nonneg r) j)) (hcoeff_ub j)
    have hsq_le : (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z l‖ ^ 2) ≤
        ∑' j : ℕ, ‖homogTaylorTerm (fun w ↦ f w l) (j + N) z₀‖ ^ 2 * r ^ (2 * (j + N) - m) := by
      have hu_le_v : ∀ j : ℕ, ‖homogTaylorTerm f (j + N) z l‖ ^ 2 ≤
          ‖homogTaylorTerm (fun w ↦ f w l) (j + N) z₀‖ ^ 2 * r ^ (2 * (j + N) - m) := fun j ↦ by
        conv_lhs => rw [hz_eq]
        rw [norm_coord_taylor_smul hf hr_pos.le (j + N) l, mul_pow, ← pow_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hsplit : r ^ ((j + N) * 2) = r ^ m * r ^ (2 * (j + N) - m) := by
          rw [← pow_add, show m + (2 * (j + N) - m) = (j + N) * 2 by omega]
        rw [hsplit]
        exact mul_le_of_le_one_left (pow_nonneg hr_pos.le _) (pow_le_one₀ hr_pos.le hr_lt.le)
      exact (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hu_le_v hv_summ).tsum_le_tsum
        hu_le_v hv_summ
    have hwt_nn : 0 ≤ 1 / (1 + ‖b_m‖) + r / (1 - r) :=
      add_nonneg (div_nonneg zero_le_one (by positivity))
        (div_nonneg hr_pos.le (sub_pos.mpr hr_lt).le)
    change ‖homogTaylorTerm f m z l‖ + (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z l‖) +
      (r ^ m / (r ^ m + ‖homogTaylorTerm f m z l‖) + r / (1 - r)) *
        (∑' j : ℕ, ‖homogTaylorTerm f (j + N) z l‖ ^ 2) ≤ 1
    rw [hwt_eq, hlin_val, hm_val]
    have hquad_le := mul_le_mul_of_nonneg_left hsq_le hwt_nn
    have hmaj := bohrPolyMajorant_le_one hN (norm_nonneg _) hbm_le hr_pos.le hz
    linarith [href, hquad_le, hmaj]

/-- **Coordinatewise and coordinate-dominated refined gap Bohr inequality (Theorem 2.5)**: if
`m + 1 ≤ N`, `homogTaylorTerm f m w l = a l * w l ^ m` with `‖a l‖ = ‖a‖`,
`‖z‖ ≤ bohrPolyRadius N m`, coordinate `j` attains `‖z j‖ = ‖z‖`, and `w ↦ f w j` maps
`Metric.ball 0 1` into `Metric.closedBall 0 1`, then `coordRepairedGapFunctional m N f z j ≤ 1`,
and `polydiskRepairedGapFunctional m N f z ≤ 1` whenever coordinate `j` dominates all
higher-degree Taylor terms at `z`. If moreover `homogTaylorTerm f s = 0` for `s < N`, `s ≠ m`, the
same bounds hold for `coordShiftedGapFunctional` and `polydiskShiftedGapFunctional`. -/
theorem polydisk_coord_repaired_gap_bohr_le {n m N : ℕ} (hN : m + 1 ≤ N)
    {a : Fin n → ℂ} (ha : ∀ l : Fin n, ‖a l‖ = ‖a‖) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hm_eq : ∀ (w : Fin n → ℂ) (l : Fin n), homogTaylorTerm f m w l = a l * w l ^ m)
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun j' : ℕ ↦ homogTaylorTerm f (j' + N) w) (f w - homogTaylorTerm f m w))
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ bohrPolyRadius N m) {j : Fin n} (hzj : ‖z j‖ = ‖z‖)
    (hmaps_j : Set.MapsTo (fun w ↦ f w j) (Metric.ball 0 1) (Metric.closedBall 0 1)) :
    coordRepairedGapFunctional m N f z j ≤ 1 ∧
      ((∀ j' : ℕ, ‖homogTaylorTerm f (j' + N) z‖ = ‖homogTaylorTerm f (j' + N) z j‖) →
        polydiskRepairedGapFunctional m N f z ≤ 1) := by
  have hm_dom : ‖homogTaylorTerm f m z‖ = ‖homogTaylorTerm f m z j‖ := by
    refine le_antisymm ?_ (norm_le_pi_norm (homogTaylorTerm f m z) j)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l ↦ ?_
    rw [hm_eq z l, hm_eq z j, norm_mul, norm_mul, norm_pow, norm_pow, ha l, ha j, hzj]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg (z l)) (norm_le_pi_norm z l) m) (norm_nonneg a)
  have hcoord := coordRepairedGapFunctional_le_one hN hf hsum hz j hmaps_j
  refine ⟨hcoord, fun hdom ↦ ?_⟩
  rw [polydiskRepairedGapFunctional_def, hm_dom]
  simpa only [hdom, coordRepairedGapFunctional_def] using hcoord

/-- Shifted-cutoff variant of `polydisk_coord_repaired_gap_bohr_le`. -/
theorem polydisk_coord_shifted_gap_bohr_le {n m N : ℕ} (hN : m + 1 ≤ N)
    {a : Fin n → ℂ} (ha : ∀ l : Fin n, ‖a l‖ = ‖a‖) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hm_eq : ∀ (w : Fin n → ℂ) (l : Fin n), homogTaylorTerm f m w l = a l * w l ^ m)
    (hvan : ∀ s : ℕ, s < N → s ≠ m → homogTaylorTerm f s = 0)
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun j' : ℕ ↦ homogTaylorTerm f (j' + N) w) (f w - homogTaylorTerm f m w))
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ bohrPolyRadius N m) {j : Fin n} (hzj : ‖z j‖ = ‖z‖)
    (hmaps_j : Set.MapsTo (fun w ↦ f w j) (Metric.ball 0 1) (Metric.closedBall 0 1)) :
    coordShiftedGapFunctional m N f z j ≤ 1 ∧
      ((∀ j' : ℕ, ‖homogTaylorTerm f (j' + N) z‖ = ‖homogTaylorTerm f (j' + N) z j‖) →
        polydiskShiftedGapFunctional m N f z ≤ 1) := by
  have hrep := polydisk_coord_repaired_gap_bohr_le hN ha hf hm_eq hsum hz hzj hmaps_j
  rw [coordShiftedGapFunctional_eq_repaired hN hvan z j,
    polydiskShiftedGapFunctional_eq_repaired hN hvan z]
  exact hrep

/-- **Coordinate-dominated refined gap Bohr inequality (Theorem 2.6)**: for `m + 1 ≤ N`,
`f : (Fin n → ℂ) → (Fin n → ℂ)` holomorphic on `Metric.ball 0 1` into `Metric.closedBall 0 1`
with gap expansion from `N`, every coordinate `l` satisfies
`coordRepairedGapFunctional m N f z l ≤ 1` for `‖z‖ ≤ bohrPolyRadius N m`; and when
`‖homogTaylorTerm f m z l‖ = ‖homogTaylorTerm f m z‖` for all `l` and some coordinate `l₀`
dominates the higher-degree Taylor terms at `z`, `polydiskRepairedGapFunctional m N f z ≤ 1` (and
likewise `polydiskShiftedGapFunctional`). -/
theorem polydisk_dominated_repaired_gap_bohr_le {n m N : ℕ} (hN : m + 1 ≤ N)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + N) w) (f w - homogTaylorTerm f m w))
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ bohrPolyRadius N m) :
    (∀ l : Fin n, coordRepairedGapFunctional m N f z l ≤ 1) ∧
      (∀ (l₀ : Fin n),
        ‖homogTaylorTerm f m z l₀‖ = ‖homogTaylorTerm f m z‖ →
        (∀ j : ℕ, ‖homogTaylorTerm f (j + N) z‖ = ‖homogTaylorTerm f (j + N) z l₀‖) →
        polydiskRepairedGapFunctional m N f z ≤ 1) := by
  have hmaps_l : ∀ l : Fin n,
      Set.MapsTo (fun w ↦ f w l) (Metric.ball 0 1) (Metric.closedBall 0 1) := fun l w hw ↦ by
    rw [mem_closedBall_zero_iff]
    exact (norm_le_pi_norm (f w) l).trans (mem_closedBall_zero_iff.mp (hmaps hw))
  refine ⟨fun l ↦ coordRepairedGapFunctional_le_one hN hf hsum hz l (hmaps_l l),
    fun l₀ hm_dom hdom ↦ ?_⟩
  rw [polydiskRepairedGapFunctional_def, ← hm_dom]
  simpa only [hdom, coordRepairedGapFunctional_def] using
    coordRepairedGapFunctional_le_one hN hf hsum hz l₀ (hmaps_l l₀)

/-- Shifted-cutoff variant of `polydisk_dominated_repaired_gap_bohr_le`. -/
theorem polydisk_dominated_shifted_gap_bohr_le {n m N : ℕ} (hN : m + 1 ≤ N)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hvan : ∀ s : ℕ, s < N → s ≠ m → homogTaylorTerm f s = 0)
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun j : ℕ ↦ homogTaylorTerm f (j + N) w) (f w - homogTaylorTerm f m w))
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ bohrPolyRadius N m) :
    (∀ l : Fin n, coordShiftedGapFunctional m N f z l ≤ 1) ∧
      (∀ (l₀ : Fin n),
        ‖homogTaylorTerm f m z l₀‖ = ‖homogTaylorTerm f m z‖ →
        (∀ j : ℕ, ‖homogTaylorTerm f (j + N) z‖ = ‖homogTaylorTerm f (j + N) z l₀‖) →
        polydiskShiftedGapFunctional m N f z ≤ 1) := by
  have hrep := polydisk_dominated_repaired_gap_bohr_le hN hf hmaps hsum hz
  refine ⟨fun l ↦ ?_, fun l₀ hm_dom hdom ↦ ?_⟩
  · rw [coordShiftedGapFunctional_eq_repaired hN hvan z l]
    exact hrep.1 l
  · rw [polydiskShiftedGapFunctional_eq_repaired hN hvan z]
    exact hrep.2 l₀ hm_dom hdom

/-- **Sharpness of `r_{1,0} = 1 / 3` on the polydisk**: for every `n ≥ 1` and `r ∈ (1 / 3, 1)`,
there exist a holomorphic self-map `f` of `Metric.ball (0 : Fin n → ℂ) 1` and a point `z` with
`‖z‖ = r` such that `1 < polydiskLiteralGapFunctional 0 1 f z` (and hence also
`1 < polydiskRepairedGapFunctional 0 1 f z`). -/
theorem polydisk_gap_radius_one_zero_sharp {n : ℕ} [NeZero n] {r : ℝ}
    (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      (∀ l : Fin n, ‖f 0 l‖ = ‖f 0‖) ∧
      ‖z‖ = r ∧
      1 < polydiskLiteralGapFunctional 0 1 f z := by
  have hR_eq : kpLacunaryRadius 1 0 = 1 / 3 := by
    have h1 := kpLacunaryPoly_kpLacunaryRadius (k := 1) (m := 0) le_rfl (Nat.zero_le 1)
    simp only [kpLacunaryPoly_apply, Nat.sub_zero, pow_one, mul_one] at h1
    have hfac : (9 * kpLacunaryRadius 1 0 ^ 2 - 6 * kpLacunaryRadius 1 0 + 1) =
        (3 * kpLacunaryRadius 1 0 - 1) ^ 2 := by ring
    have hsq0 : (3 * kpLacunaryRadius 1 0 - 1) ^ 2 = 0 := by linarith
    have hlin : 3 * kpLacunaryRadius 1 0 - 1 = 0 := by nlinarith [hsq0]
    linarith
  have hr_kp : r ∈ Set.Ioo (kpLacunaryRadius 1 0) 1 := hR_eq.symm ▸ hr
  have hr_ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨a, ha, hgt⟩ := exists_mem_Ico_kpMoebius_gt_one (k := 1) (m := 0) le_rfl (Nat.zero_le 1)
    hr_kp
  let f := diagLacunaryMoebius n 0 1 a
  let z : Fin n → ℂ := fun _ ↦ (r : ℂ)
  obtain ⟨hf_diff, hf_maps, -, hap_term, -⟩ :=
    diagLacunaryMoebius_props (n := n) (m := 0) le_rfl ha
  obtain ⟨hz_norm, _, hm_norm, _, _, htsum⟩ :=
    diagLacunaryMoebius_const_eval (n := n) (m := 0) (k := 1) le_rfl ha hr_ico
  have heval0 : ∀ l : Fin n, f 0 l = (a : ℂ) := fun l ↦ by
    have h0 := hap_term 0 l 0
    rw [homogTaylorTerm_zero] at h0
    simpa only [zero_mul, zero_add, ↓reduceIte, Pi.zero_apply, pow_zero, mul_one] using h0
  have heq0 : ∀ l : Fin n, ‖f 0 l‖ = ‖f 0‖ := fun l ↦ by
    have hl₀ : Fin n := ⟨0, NeZero.pos n⟩
    have hnrm : ‖f 0‖ = a := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg ha.1).mpr fun l' ↦ ?_) ?_
      · rw [heval0 l', Complex.norm_real, Real.norm_of_nonneg ha.1]
      · simpa [heval0 hl₀, Complex.norm_real, Real.norm_of_nonneg ha.1] using
          norm_le_pi_norm (f 0) hl₀
    rw [heval0 l, Complex.norm_real, Real.norm_of_nonneg ha.1, hnrm]
  refine ⟨f, z, hf_diff, hf_maps, heq0, hz_norm, ?_⟩
  have hlt_un : 1 < ‖homogTaylorTerm f 0 z‖ + ∑' s : ℕ, ‖homogTaylorTerm f (s + 1) z‖ := by
    have hsum_eq : (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) z‖) =
        ∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * 1 + 0) z‖ := by
      congr 1 with s
      simp
    rw [hm_norm, hsum_eq, htsum]
    simpa using hgt
  have htail_nn : 0 ≤ (‖z‖ ^ 0 / (‖z‖ ^ 0 + ‖homogTaylorTerm f 0 z‖) + ‖z‖ / (1 - ‖z‖)) *
      ∑' j : ℕ, ‖homogTaylorTerm f (j + 1) z‖ ^ 2 := by
    have h1r : 0 < 1 - ‖z‖ := by rw [hz_norm]; exact sub_pos.mpr hr.2
    exact mul_nonneg (add_nonneg (div_nonneg (pow_nonneg (norm_nonneg z) 0) (by positivity))
      (div_nonneg (norm_nonneg z) h1r.le)) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hlit_ge : ‖homogTaylorTerm f 0 z‖ + (∑' s : ℕ, ‖homogTaylorTerm f (s + 1) z‖) ≤
      polydiskLiteralGapFunctional 0 1 f z := by
    rw [polydiskLiteralGapFunctional_def]
    simp only [Nat.sub_self, Nat.zero_div, Nat.cast_zero, Real.sign_zero,
      Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero, add_zero]
    linarith [htail_nn]
  exact hlt_un.trans_le hlit_ge

/-- **Sharpness of `3 / 5` for the Ponnusamy–Vijayakumar–Wirths $r$-normalized refined functional
on the polydisk (`m = 1`, `N = 2`)**: for every `n ≥ 1` and `r ∈ (3 / 5, 1)`, using the
$r$-normalized quadratic weight `1 / (r + ‖Df(0)(z)‖) + 1 / (1 - r)` (as in Theorem 3.6 /
Theorem 1.7 of `arXiv:2303.08855v1`), `diagLacunaryMoebius n 1 1 b` at `b = (1 - r) / (2 * r)`
and `z = (r, ..., r)` satisfies the exact algebraic identity `b * r + (1 - b^2) * r^2 / (1 - r)`
and strictly exceeds `1`. -/
theorem polydisk_gap_radius_two_one_sharp {n : ℕ} [NeZero n] {r : ℝ}
    (hr : r ∈ Set.Ioo (3 / 5 : ℝ) 1) :
    ∃ (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      homogTaylorTerm f 0 = 0 ∧
      ‖z‖ = r ∧
      1 < ‖homogTaylorTerm f 1 z‖ + (∑' j : ℕ, ‖homogTaylorTerm f (j + 2) z‖) +
        (1 / (‖z‖ + ‖homogTaylorTerm f 1 z‖) + 1 / (1 - ‖z‖)) *
          (∑' j : ℕ, ‖homogTaylorTerm f (j + 2) z‖ ^ 2) := by
  obtain ⟨b, hb, hgt⟩ := exists_mem_Ioo_zero_sub_majorant_gt_one hr
  have hr_pos : 0 < r := by linarith [hr.1]
  have hr_ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_pos.le, hr.2⟩
  have hb_ico : b ∈ Set.Ico (0 : ℝ) 1 := ⟨hb.1.le, hb.2⟩
  let f := diagLacunaryMoebius n 1 1 b
  let z : Fin n → ℂ := fun _ ↦ (r : ℂ)
  obtain ⟨hf_diff, hf_maps, _, -, hoff⟩ := diagLacunaryMoebius_props (n := n) (m := 1) le_rfl hb_ico
  obtain ⟨hz_norm, _, hm_norm, _, hs_norm, htsum⟩ :=
    diagLacunaryMoebius_const_eval (n := n) (m := 1) (k := 1) le_rfl hb_ico hr_ico
  have hf0 : homogTaylorTerm f 0 = 0 := by
    ext w l
    exact congrFun (hoff w 0 fun s ↦ by omega) l
  refine ⟨f, z, hf_diff, hf_maps, hf0, hz_norm, ?_⟩
  have hlin_sum : (∑' j : ℕ, ‖homogTaylorTerm f (j + 2) z‖) =
      (1 - b ^ 2) * r ^ 2 / (1 - b * r) := by
    have hsum_eq : (∑' j : ℕ, ‖homogTaylorTerm f (j + 2) z‖) =
        ∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * 1 + 1) z‖ := by
      congr 1 with s
      simp [add_assoc]
    rw [hsum_eq, htsum]
    simp only [pow_one]
    ring
  have hb2r2_nn : 0 ≤ b ^ 2 * r ^ 2 := by nlinarith [sq_nonneg b, sq_nonneg r]
  have hb2r2_lt : b ^ 2 * r ^ 2 < 1 := by
    have h1 : b ^ 2 < 1 := by nlinarith [hb.1, hb.2]
    have h2 : r ^ 2 < 1 := by nlinarith [hr_pos, hr.2]
    nlinarith [sq_nonneg b, sq_nonneg r]
  have hsq_sum : (∑' j : ℕ, ‖homogTaylorTerm f (j + 2) z‖ ^ 2) =
      (1 - b ^ 2) ^ 2 * r ^ 4 / (1 - b ^ 2 * r ^ 2) := by
    have hfun : (fun j : ℕ ↦ ‖homogTaylorTerm f (j + 2) z‖ ^ 2) =
        fun j : ℕ ↦ ((1 - b ^ 2) ^ 2 * r ^ 4) * (b ^ 2 * r ^ 2) ^ j := by
      ext j
      have hj := hs_norm j
      rw [show (j + 1) * 1 + 1 = j + 2 by omega] at hj
      rw [hj, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hr_pow : r ^ ((j + 2) * 2) = r ^ 4 * (r ^ 2) ^ j := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      have hb_pow : b ^ (j * 2) = (b ^ 2) ^ j := by rw [← pow_mul, mul_comm j 2]
      rw [hr_pow, hb_pow, mul_pow]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hb2r2_nn hb2r2_lt, div_eq_mul_inv]
  have heval : ‖homogTaylorTerm f 1 z‖ + (∑' j : ℕ, ‖homogTaylorTerm f (j + 2) z‖) +
      (1 / (‖z‖ + ‖homogTaylorTerm f 1 z‖) + 1 / (1 - ‖z‖)) *
        (∑' j : ℕ, ‖homogTaylorTerm f (j + 2) z‖ ^ 2) =
      b * r + (1 - b ^ 2) * r ^ 2 / (1 - r) := by
    rw [hm_norm, hlin_sum, hsq_sum, hz_norm, pow_one]
    have h1b_ne : 1 + b ≠ 0 := by linarith [hb.1]
    have h1r_ne : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
    have hbr_ne : 1 - b * r ≠ 0 := (by nlinarith [hb.1, hb.2, hr_pos, hr.2] : 0 < 1 - b * r).ne'
    have h1pbr_ne : 1 + b * r ≠ 0 := (by nlinarith [hb.1, hr_pos] : 0 < 1 + b * r).ne'
    have hden1 : r + b * r ≠ 0 := by nlinarith [hb.1, hr_pos]
    have hden2 : 1 - b ^ 2 * r ^ 2 = (1 - b * r) * (1 + b * r) := by ring
    rw [hden2]
    field_simp [hr_pos.ne', h1b_ne, h1r_ne, hbr_ne, h1pbr_ne, hden1]
    ring
  rw [heval]
  exact hgt

end RefinedPolydiskGapBohr

/-! ### 2. Refined Polydisk AP Bohr Inequalities (Theorem 2.7 & Corollary 2.1) -/

section RefinedPolydiskApBohr

/-- Norm-type arithmetic-progression refined Bohr functional $\mathcal{C}^f_m(z)$ on the polydisk
from Theorem 2.7 (`arXiv:2303.08855v1`). -/
@[expose] noncomputable def polydiskApFunctional {n : ℕ} (m k : ℕ)
    (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) : ℝ :=
  ‖homogTaylorTerm f m z‖ +
    (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z‖) +
    (1 / (‖z‖ ^ m + ‖homogTaylorTerm f m z‖) + ‖z‖ ^ ((k : ℤ) - (m : ℤ)) / (1 - ‖z‖ ^ k)) *
      (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z‖ ^ 2)

/-- Unfolding formula for `polydiskApFunctional`. -/
theorem polydiskApFunctional_def {n : ℕ} (m k : ℕ) (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) :
    polydiskApFunctional m k f z =
      ‖homogTaylorTerm f m z‖ +
        (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z‖) +
        (1 / (‖z‖ ^ m + ‖homogTaylorTerm f m z‖) +
            ‖z‖ ^ ((k : ℤ) - (m : ℤ)) / (1 - ‖z‖ ^ k)) *
          (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z‖ ^ 2) := rfl

/-- Coordinatewise arithmetic-progression refined Bohr functional on coordinate `l : Fin n`. -/
@[expose] noncomputable def coordApFunctional {n : ℕ} (m k : ℕ)
    (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ) (l : Fin n) : ℝ :=
  ‖homogTaylorTerm f m z l‖ +
    (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z l‖) +
    (1 / (‖z‖ ^ m + ‖homogTaylorTerm f m z l‖) + ‖z‖ ^ ((k : ℤ) - (m : ℤ)) / (1 - ‖z‖ ^ k)) *
      (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z l‖ ^ 2)

/-- Unfolding formula for `coordApFunctional`. -/
theorem coordApFunctional_def {n : ℕ} (m k : ℕ) (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) (l : Fin n) :
    coordApFunctional m k f z l =
      ‖homogTaylorTerm f m z l‖ +
        (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z l‖) +
        (1 / (‖z‖ ^ m + ‖homogTaylorTerm f m z l‖) +
            ‖z‖ ^ ((k : ℤ) - (m : ℤ)) / (1 - ‖z‖ ^ k)) *
          (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z l‖ ^ 2) := rfl

/-- **Coordinatewise refined arithmetic-progression Bohr inequality (Theorem 2.7)**: if `1 ≤ k`,
`m ≤ k`, `f` maps `Metric.ball 0 1` into `Metric.closedBall 0 1` with lacunary series
`∑' s, homogTaylorTerm f (s * k + m) w`, and `z ≠ 0` satisfies
`‖z‖ ≤ refinedLacunaryRadius k m ‖homogTaylorTerm f m ((‖z‖ : ℂ)⁻¹ • z) l‖`
(i.e. `r ≤ R_{k,m}(|c₀|)` for `z₀ = z / ‖z‖`), then `coordApFunctional m k f z l ≤ 1` (and at
`z = 0` it reduces to `‖f 0 l‖ ≤ 1`). -/
theorem polydisk_coord_ap_refined_bohr_le {n m k : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w))
    {z : Fin n → ℂ} (hz_ball : z ∈ Metric.ball (0 : Fin n → ℂ) 1) (l : Fin n)
    (hz : z = 0 ∨
      ‖z‖ ≤ refinedLacunaryRadius k m ‖homogTaylorTerm f m (((‖z‖ : ℝ) : ℂ)⁻¹ • z) l‖) :
    coordApFunctional m k f z l ≤ 1 := by
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  rw [coordApFunctional_def]
  by_cases hz0 : z = 0
  · subst hz0
    have htail : ∀ s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) 0 l‖ = 0 := fun s ↦ by
      have hpos : 1 ≤ (s + 1) * k + m :=
        Nat.le_add_right_of_le (Nat.mul_pos (Nat.succ_pos s) hk)
      rw [homogTaylorTerm_zero_right f hpos, Pi.zero_apply, norm_zero]
    simp only [htail, tsum_zero, add_zero, zero_pow two_ne_zero, mul_zero]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [homogTaylorTerm_zero]
      exact (norm_le_pi_norm (f 0) l).trans (mem_closedBall_zero_iff.mp (hmaps h0))
    · rw [homogTaylorTerm_zero_right f (by omega), Pi.zero_apply, norm_zero]
      exact zero_le_one
  · have hz_rad : ‖z‖ ≤ refinedLacunaryRadius k m
        ‖homogTaylorTerm f m (((‖z‖ : ℝ) : ℂ)⁻¹ • z) l‖ := hz.resolve_left hz0
    obtain ⟨z₀, hz₀_def, _, hz_eq, hmem⟩ := unit_ray_props hz0
    let r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz0
    have hr_lt : r < 1 := mem_ball_zero_iff.mp hz_ball
    let c : ℕ → ℂ := fun s ↦ homogTaylorTerm (fun w ↦ f w l) (s * k + m) z₀
    have hmaps_l : Set.MapsTo (fun ζ : ℂ ↦ f (ζ • z₀) l) (Metric.ball 0 1)
        (Metric.closedBall 0 1) := fun ζ hζ ↦ by
      rw [mem_closedBall_zero_iff]
      exact (norm_le_pi_norm (f (ζ • z₀)) l).trans
        (mem_closedBall_zero_iff.mp (hmaps (hmem ζ hζ)))
    have hsum_l : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun s : ℕ ↦ c s * ζ ^ (s * k + m)) (f (ζ • z₀) l) :=
      fun ζ hζ ↦ hasSum_coord_ap_slice hf hsum hmem l hζ
    obtain ⟨_, _, hc0_le⟩ := norm_ap_initial_le_one hk hmaps_l hsum_l
    have hc0_eq : ‖c 0‖ = ‖homogTaylorTerm f m (((‖z‖ : ℝ) : ℂ)⁻¹ • z) l‖ := by
      dsimp only [c]
      rw [zero_mul, zero_add, hz₀_def, homogTaylorTerm_pi_apply isOpen_ball h0 hf m _ l]
    have hap := apLacunary_refined_bohr_le hk hmaps_l hsum_l (r := r) ⟨hr_pos.le, hr_lt⟩
    have hm_val : ‖homogTaylorTerm f m z l‖ = ‖c 0‖ * r ^ m := by
      conv_lhs => rw [hz_eq]
      rw [norm_coord_taylor_smul hf hr_pos.le m l]
      dsimp only [c]
      rw [zero_mul, zero_add, mul_comm]
    have hlin_val : (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z l‖) =
        ∑' s : ℕ, ‖c (s + 1)‖ * r ^ ((s + 1) * k + m) := by
      congr 1 with s
      conv_lhs => rw [hz_eq]
      rw [norm_coord_taylor_smul hf hr_pos.le ((s + 1) * k + m) l]
      dsimp only [c]
      rw [mul_comm]
    have hsq_val : (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z l‖ ^ 2) =
        r ^ m * ∑' s : ℕ, ‖c (s + 1)‖ ^ 2 * r ^ (2 * (s + 1) * k + m) := by
      rw [← tsum_mul_left]
      congr 1 with s
      conv_lhs => rw [hz_eq]
      rw [norm_coord_taylor_smul hf hr_pos.le ((s + 1) * k + m) l, mul_pow, ← pow_mul,
        mul_left_comm (r ^ m), ← pow_add,
        show m + (2 * (s + 1) * k + m) = 2 * ((s + 1) * k + m) by ring]
      dsimp only [c]
      ring
    have hwt_val : (1 / (r ^ m + ‖homogTaylorTerm f m z l‖) +
          r ^ ((k : ℤ) - (m : ℤ)) / (1 - r ^ k)) *
          (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z l‖ ^ 2) =
        (1 / (1 + ‖c 0‖) + r ^ k / (1 - r ^ k)) *
          ∑' s : ℕ, ‖c (s + 1)‖ ^ 2 * r ^ (2 * (s + 1) * k + m) := by
      rw [hm_val, hsq_val, ← mul_assoc]
      congr 1
      have hrm_ne : r ^ m ≠ 0 := (pow_pos hr_pos m).ne'
      have hden_ne : r ^ m + ‖c 0‖ * r ^ m ≠ 0 := by
        have : 0 < r ^ m * (1 + ‖c 0‖) := mul_pos (pow_pos hr_pos m) (by positivity)
        linarith [mul_add (r ^ m) 1 ‖c 0‖, mul_comm ‖c 0‖ (r ^ m)]
      have h1c_ne : 1 + ‖c 0‖ ≠ 0 := by positivity
      have h1rk_ne : 1 - r ^ k ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt (by omega))).ne'
      have hzpow : r ^ ((k : ℤ) - (m : ℤ)) = r ^ k / r ^ m := by
        rw [zpow_sub₀ hr_pos.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv]
      rw [add_mul]
      congr 1
      · field_simp [hrm_ne, hden_ne, h1c_ne]
      · rw [hzpow]
        field_simp [hrm_ne, h1rk_ne]
    change ‖homogTaylorTerm f m z l‖ + (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z l‖) +
      (1 / (r ^ m + ‖homogTaylorTerm f m z l‖) + r ^ ((k : ℤ) - (m : ℤ)) / (1 - r ^ k)) *
        (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z l‖ ^ 2) ≤ 1
    rw [hwt_val, hlin_val, hm_val]
    have hmaj := refinedLacunaryMajorant_le_one (k := k) (m := m) hk (norm_nonneg (c 0)) hc0_le
      hr_pos.le (hc0_eq.symm ▸ hz_rad)
    linarith [hap, hmaj, mul_comm ‖c 0‖ (r ^ m)]

/-- **Coordinate-dominated refined arithmetic-progression Bohr inequality (Theorem 2.7)**: if
`1 ≤ k`, `m ≤ k`, `f` maps `Metric.ball 0 1` into `Metric.closedBall 0 1` with lacunary series
`∑' s, homogTaylorTerm f (s * k + m) w`, coordinate `l₀` realizes
`‖homogTaylorTerm f m z l₀‖ = ‖homogTaylorTerm f m z‖` and dominates all higher-degree Taylor
terms at `z`, and `z = 0 ∨ ‖z‖ ≤ refinedLacunaryRadius k m ‖homogTaylorTerm f m z₀ l₀‖`, then
`polydiskApFunctional m k f z ≤ 1`. -/
theorem polydisk_dominated_ap_refined_bohr_le {n m k : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w))
    {z : Fin n → ℂ} (hz_ball : z ∈ Metric.ball (0 : Fin n → ℂ) 1) {l₀ : Fin n}
    (hm_dom : ‖homogTaylorTerm f m z l₀‖ = ‖homogTaylorTerm f m z‖)
    (hdom : ∀ s : ℕ,
      ‖homogTaylorTerm f ((s + 1) * k + m) z‖ = ‖homogTaylorTerm f ((s + 1) * k + m) z l₀‖)
    (hz : z = 0 ∨
      ‖z‖ ≤ refinedLacunaryRadius k m ‖homogTaylorTerm f m (((‖z‖ : ℝ) : ℂ)⁻¹ • z) l₀‖) :
    polydiskApFunctional m k f z ≤ 1 := by
  rw [polydiskApFunctional_def, ← hm_dom]
  simpa only [hdom, coordApFunctional_def] using
    polydisk_coord_ap_refined_bohr_le hk hmk hf hmaps hsum hz_ball l₀ hz

/-- **Monomial-leading coordinate-dominated refined arithmetic-progression Bohr inequality
(Corollary 2.1)**: if `1 ≤ k`, `m ≤ k`, `homogTaylorTerm f m w l = a l * w l ^ m` with
`‖a l‖ = ‖a‖` for all `l`, `‖homogTaylorTerm f ((s + 1) * k + m) z‖` is dominated by a
coordinate `l₀` attaining `‖z l₀‖ = ‖z‖`, and `z = 0 ∨ ‖z‖ ≤ refinedLacunaryRadius k m ‖a‖`, then
`polydiskApFunctional m k f z ≤ 1`. -/
theorem polydisk_monomial_ap_refined_bohr_le {n m k : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k)
    {a : Fin n → ℂ} (ha : ∀ l : Fin n, ‖a l‖ = ‖a‖) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hm_eq : ∀ (w : Fin n → ℂ) (l : Fin n), homogTaylorTerm f m w l = a l * w l ^ m)
    (hsum : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
      HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w))
    {z : Fin n → ℂ} (hz_ball : z ∈ Metric.ball (0 : Fin n → ℂ) 1) {l₀ : Fin n}
    (hz_max : ‖z l₀‖ = ‖z‖)
    (hdom : ∀ s : ℕ,
      ‖homogTaylorTerm f ((s + 1) * k + m) z‖ = ‖homogTaylorTerm f ((s + 1) * k + m) z l₀‖)
    (hz : z = 0 ∨ ‖z‖ ≤ refinedLacunaryRadius k m ‖a‖) :
    polydiskApFunctional m k f z ≤ 1 := by
  have hm_dom : ‖homogTaylorTerm f m z l₀‖ = ‖homogTaylorTerm f m z‖ := by
    symm
    refine le_antisymm ?_ (norm_le_pi_norm (homogTaylorTerm f m z) l₀)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l ↦ ?_
    rw [hm_eq z l, hm_eq z l₀, norm_mul, norm_mul, norm_pow, norm_pow, ha l, ha l₀, hz_max]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg (z l)) (norm_le_pi_norm z l) m) (norm_nonneg a)
  refine polydisk_dominated_ap_refined_bohr_le hk hmk hf hmaps hsum hz_ball hm_dom hdom ?_
  rcases hz with rfl | hle
  · exact Or.inl rfl
  · by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hunit : ‖homogTaylorTerm f m (((‖z‖ : ℝ) : ℂ)⁻¹ • z) l₀‖ = ‖a‖ := by
        rw [hm_eq _ l₀, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg hr_pos.le, ha l₀, hz_max,
          inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
      rwa [hunit]

/-- Unlabelled corollary on line 388 of `main.tex`: the unrefined arithmetic-progression Bohr sum is
always bounded above by `polydiskApFunctional m k f z` on `Metric.ball (0 : Fin n → ℂ) 1`. -/
theorem polydisk_ap_unrefined_le_polydiskApFunctional {n : ℕ} (m k : ℕ)
    (f : (Fin n → ℂ) → (Fin n → ℂ)) {z : Fin n → ℂ}
    (hz_ball : z ∈ Metric.ball (0 : Fin n → ℂ) 1) :
    ‖homogTaylorTerm f m z‖ + (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z‖) ≤
      polydiskApFunctional m k f z := by
  rw [polydiskApFunctional_def]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
  have h1r : 0 ≤ 1 - ‖z‖ ^ k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · exact (sub_pos.mpr (pow_lt_one₀ (norm_nonneg z) hz1 hk0)).le
  have hwt_nn : 0 ≤ (1 / (‖z‖ ^ m + ‖homogTaylorTerm f m z‖) +
      ‖z‖ ^ ((k : ℤ) - (m : ℤ)) / (1 - ‖z‖ ^ k)) *
      (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z‖ ^ 2) :=
    mul_nonneg (add_nonneg (div_nonneg zero_le_one (by positivity))
      (div_nonneg (zpow_nonneg (norm_nonneg z) _) h1r)) (tsum_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- **Sharpness of `refinedLacunaryRadius k m a` on the polydisk (Theorem 2.7)**: for `[NeZero n]`,
`1 ≤ k`, `m ≤ k`, `a ∈ [0, 1)`, and every `r ∈ (refinedLacunaryRadius k m a, 1)`,
`diagLacunaryMoebius` at `z = (r, ..., r)` attains `1 < polydiskApFunctional m k f z` while
`‖homogTaylorTerm f m z₀‖ = a`. -/
theorem polydisk_ap_refined_radius_sharp {n m k : ℕ} [NeZero n] (hk : 1 ≤ k) {a r : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ioo (refinedLacunaryRadius k m a) 1) :
    ∃ (f : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
        HasSum (fun s : ℕ ↦ homogTaylorTerm f (s * k + m) w) (f w)) ∧
      ‖z‖ = r ∧
      (∀ l : Fin n, ‖homogTaylorTerm f m (((‖z‖ : ℝ) : ℂ)⁻¹ • z) l‖ = a) ∧
      1 < polydiskApFunctional m k f z := by
  have hR := refinedLacunaryRadius_mem_Ioo (k := k) (m := m) hk ha
  have hr_pos : 0 < r := hR.1.trans hr.1
  have hr_ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_pos.le, hr.2⟩
  let f := diagLacunaryMoebius n m k a
  let z : Fin n → ℂ := fun _ ↦ (r : ℂ)
  obtain ⟨hf_diff, hf_maps, hsum, hap_term, -⟩ := diagLacunaryMoebius_props (n := n) (m := m) hk ha
  obtain ⟨hz_norm, _, hm_norm, _, hs_norm, htsum⟩ :=
    diagLacunaryMoebius_const_eval (n := n) hk ha hr_ico
  have hgt := one_lt_refinedLacunaryMajorant (k := k) (m := m) hk ha hr
  have hunit : ∀ l : Fin n, ‖homogTaylorTerm f m (((‖z‖ : ℝ) : ℂ)⁻¹ • z) l‖ = a := fun l ↦ by
    have hsm : ((‖z‖ : ℝ) : ℂ)⁻¹ • z = fun _ : Fin n ↦ (1 : ℂ) := by
      ext l'
      simp only [z, hz_norm, Pi.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    rw [hsm]
    have h0 := hap_term (fun _ ↦ 1) l 0
    simp only [zero_mul, zero_add, ↓reduceIte, one_pow, mul_one] at h0
    rw [h0, Complex.norm_real, Real.norm_of_nonneg ha.1]
  refine ⟨f, z, hf_diff, hf_maps, hsum, hz_norm, hunit, ?_⟩
  have heval_c : polydiskApFunctional m k f z =
      r ^ m * (a + (1 - a ^ 2) * r ^ k / (1 - r ^ k)) := by
    rw [polydiskApFunctional_def, hm_norm, htsum, hz_norm]
    have hrm_ne : r ^ m ≠ 0 := (pow_pos hr_pos m).ne'
    have h1a : 1 + a ≠ 0 := by linarith [ha.1]
    have hden_ne : r ^ m + a * r ^ m ≠ 0 := by
      have : 0 < r ^ m * (1 + a) := mul_pos (pow_pos hr_pos m) (by linarith [ha.1])
      linarith [mul_add (r ^ m) 1 a, mul_comm a (r ^ m)]
    have h1rk_ne : 1 - r ^ k ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr.2 (by omega))).ne'
    have ha2rk : 0 ≤ a ^ 2 * r ^ (2 * k) := by nlinarith [sq_nonneg a, pow_nonneg hr_pos.le (2 * k)]
    have ha2rk_lt : a ^ 2 * r ^ (2 * k) < 1 := by
      have h1 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
      have h2 : r ^ (2 * k) < 1 := pow_lt_one₀ hr_pos.le hr.2 (by omega)
      nlinarith [sq_nonneg a, pow_nonneg hr_pos.le (2 * k)]
    have h1a2rk_ne : 1 - a ^ 2 * r ^ (2 * k) ≠ 0 := (sub_pos.mpr ha2rk_lt).ne'
    have hsq_sum : (∑' s : ℕ, ‖homogTaylorTerm f ((s + 1) * k + m) z‖ ^ 2) =
        ((1 - a ^ 2) ^ 2 * r ^ (2 * (k + m))) / (1 - a ^ 2 * r ^ (2 * k)) := by
      have hfun : (fun s : ℕ ↦ ‖homogTaylorTerm f ((s + 1) * k + m) z‖ ^ 2) =
          fun s : ℕ ↦ ((1 - a ^ 2) ^ 2 * r ^ (2 * (k + m))) * (a ^ 2 * r ^ (2 * k)) ^ s := by
        ext s
        rw [hs_norm s, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
        have he1 : a ^ (s * 2) = (a ^ 2) ^ s := by rw [← pow_mul, mul_comm s 2]
        have he2 : r ^ (((s + 1) * k + m) * 2) = r ^ (2 * (k + m)) * (r ^ (2 * k)) ^ s := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
        rw [he1, he2]
        ring
      rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one ha2rk ha2rk_lt, div_eq_mul_inv]
    have hzpow : r ^ ((k : ℤ) - (m : ℤ)) = r ^ k / r ^ m := by
      rw [zpow_sub₀ hr_pos.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv]
    have hrm2 : r ^ (2 * (k + m)) = (r ^ k) ^ 2 * (r ^ m) ^ 2 := by
      rw [mul_add, pow_add, ← pow_mul, ← pow_mul, mul_comm 2 k, mul_comm 2 m, pow_mul, pow_mul]
    have hr2k : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [mul_comm, pow_mul]
    have hark_lt : a * r ^ k < 1 := by
      have h2 : r ^ k < 1 := pow_lt_one₀ hr_pos.le hr.2 (by omega)
      nlinarith [ha.1, ha.2, pow_nonneg hr_pos.le k]
    have h1ark_ne : 1 - a * r ^ k ≠ 0 := (sub_pos.mpr hark_lt).ne'
    have h1park : 1 + a * r ^ k ≠ 0 := by
      have : 0 ≤ a * r ^ k := mul_nonneg ha.1 (pow_nonneg hr_pos.le k)
      linarith
    have hwt_sq : (1 / (r ^ m + a * r ^ m) + r ^ ((k : ℤ) - (m : ℤ)) / (1 - r ^ k)) *
          ((1 - a ^ 2) ^ 2 * r ^ (2 * (k + m)) / (1 - a ^ 2 * r ^ (2 * k))) =
        r ^ m * (r ^ k * (1 - a ^ 2) * (1 - a) * r ^ k /
          ((1 - r ^ k) * (1 - a * r ^ k))) := by
      have h1a2 : 1 - a ^ 2 = (1 - a) * (1 + a) := by ring
      have h1a2rk : 1 - a ^ 2 * (r ^ k) ^ 2 = (1 - a * r ^ k) * (1 + a * r ^ k) := by ring
      rw [hzpow, hrm2, hr2k]
      have hden_eq : r ^ m + a * r ^ m = r ^ m * (1 + a) := by ring
      have hfac : ((1 - a ^ 2) ^ 2 * ((r ^ k) ^ 2 * (r ^ m) ^ 2) / (1 - a ^ 2 * (r ^ k) ^ 2)) =
          ((1 - a) * (1 + a) * (1 - a ^ 2) * (r ^ k) ^ 2 * (r ^ m) ^ 2) /
            ((1 - a * r ^ k) * (1 + a * r ^ k)) := by
        rw [← h1a2, ← h1a2rk]; ring
      rw [hden_eq, hfac]
      have h1 : 1 / (r ^ m * (1 + a)) + r ^ k / r ^ m / (1 - r ^ k) =
          (1 + a * r ^ k) / (r ^ m * (1 + a) * (1 - r ^ k)) := by
        field_simp [hrm_ne, h1a, h1rk_ne]
        ring
      rw [h1]
      field_simp [hrm_ne, h1a, h1rk_ne, h1ark_ne, h1park]
    rw [hsq_sum, hwt_sq]
    field_simp [h1rk_ne, h1ark_ne]
    ring
  rw [heval_c]
  exact hgt

end RefinedPolydiskApBohr

end Papers.arxiv_2303_08855
