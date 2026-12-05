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

public import PaperLib.Analysis.BanachHolomorphic.Analyticity
public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
public import PaperLib.Analysis.Complex.BohrPhenomenon.CarlsonCoefficient
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.LocallyConvex.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Unit-Disk Lacunary Slices, Polydisk Projections, and Balanced-Domain Hahn–Banach Bridges

This module develops under standard Lean axioms the complex-analytic slice, lacunary extraction,
coordinate-projection, and balanced-domain Hahn–Banach machinery underlying the refined Bohr
inequalities of Sabir Ahammed and Molla Basir Ahamed on the unit polydisk in $\mathbb{C}^n$ and on
bounded balanced domains in complex Banach spaces.

## Main declarations

- **Classical and refined one-dimensional Bohr inequalities**:
  - `Papers.arxiv_2303_08855.classical_bohr_sup_le`,
    `Papers.arxiv_2303_08855.classical_bohr_radius_optimal`: Harald Bohr's supremum inequality on
    $|z| \le 1 / 3$ for bounded holomorphic functions on the open unit disk, and optimality of the
    radius $1 / 3$.
  - `Papers.arxiv_2303_08855.unitDisk_refined_bohr_tail_closedBall_le`,
    `Papers.arxiv_2303_08855.unitDisk_refined_bohr_tail_le`: the Liu–Liu–Ponnusamy
    $\mathrm{sgn}(t)$-weighted refined Bohr tail inequality on the unit disk.
  - `Papers.arxiv_2303_08855.unitDisk_origin_zero_refined_bohr_closedBall_le`,
    `Papers.arxiv_2303_08855.unitDisk_origin_zero_refined_bohr_le`,
    `Papers.arxiv_2303_08855.unitDisk_origin_zero_refined_bohr_sharp`: the
    Ponnusamy–Vijayakumar–Wirths refined Bohr inequality up to radius $3 / 5$ for unit-disk
    holomorphic self-maps vanishing at the origin, together with Möbius sharpness on $(3 / 5, 1)$.
- **Lacunary power-series extraction and extremal Möbius evaluations**:
  - `Papers.arxiv_2303_08855.gapReducedSeries`,
    `Papers.arxiv_2303_08855.isDiskSchur_gapReducedSeries`,
    `Papers.arxiv_2303_08855.eq_pow_mul_gapReducedSeries`,
    `Papers.arxiv_2303_08855.gapSeries_norm_coeff_le`,
    `Papers.arxiv_2303_08855.gapSeries_refined_bohr_le`,
    `Papers.arxiv_2303_08855.hasSum_gapSeries_of_iteratedDeriv_eq_zero`: monomial factoring
    $h(z) = z^m \omega(z)$, disk Schur membership via the maximum modulus principle, Wiener's
    individual coefficient bound, and the refined Bohr bound for gap power series ($N \ge m + 1$).
  - `Papers.arxiv_2303_08855.apReducedSeries`,
    `Papers.arxiv_2303_08855.hasSum_apReducedSeries`,
    `Papers.arxiv_2303_08855.eq_pow_mul_apReducedSeries`,
    `Papers.arxiv_2303_08855.isDiskSchur_apReducedSeries`,
    `Papers.arxiv_2303_08855.apLacunary_refined_bohr_le`,
    `Papers.arxiv_2303_08855.hasSum_apLacunary_of_iteratedDeriv_eq_zero`: extraction of
    $g(\mu) = \sum_{s=0}^\infty c_s \mu^s$ from arithmetic-progression lacunary series
    $\sum_{s=0}^\infty c_s z^{sk+m}$ ($k \ge 1$) and its refined Bohr bound.
  - `Papers.arxiv_2303_08855.lacunaryMoebius`,
    `Papers.arxiv_2303_08855.mapsTo_ball_lacunaryMoebius`,
    `Papers.arxiv_2303_08855.hasSum_lacunaryMoebius`,
    `Papers.arxiv_2303_08855.iteratedDeriv_lacunaryMoebius_div_factorial`,
    `Papers.arxiv_2303_08855.lacunaryMoebius_refined_bohr_eq`: the lacunary Möbius family
    $W_{m, k, a}(z) = z^m (a - z^k) / (1 - a z^k)$ and exact equality in the refined lacunary Bohr
    functional on $[0, 1)$.
- **Homogeneous Fréchet Taylor terms, polydisk coordinates, and balanced-domain bridges**:
  - `Papers.arxiv_2303_08855.homogTaylorTerm`,
    `Papers.arxiv_2303_08855.homogTaylorTerm_smul`,
    `Papers.arxiv_2303_08855.norm_homogTaylorTerm_smul`,
    `Papers.arxiv_2303_08855.inv_factorial_smul_iteratedDeriv_slice_eq_homogTaylorTerm`,
    `Papers.arxiv_2303_08855.iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm`,
    `Papers.arxiv_2303_08855.hasSum_homogTaylorTerm_slice`,
    `Papers.arxiv_2303_08855.homogTaylorTerm_comp_clm`: normalized homogeneous Fréchet Taylor
    terms $(s!)^{-1} D^s f(0)(x, \dots, x)$ and one-dimensional slice identities.
  - `Papers.arxiv_2303_08855.homogTaylorTerm_pi_apply`,
    `Papers.arxiv_2303_08855.norm_homogTaylorTerm_pi`: coordinatewise compatibility and supremum
    norm formula on $\mathbb{C}^n$.
  - `Papers.arxiv_2303_08855.zero_mem_of_balanced`,
    `Papers.arxiv_2303_08855.smul_mem_of_mem_ball`,
    `Papers.arxiv_2303_08855.norm_homogTaylorTerm_lt_one_of_balanced`,
    `Papers.arxiv_2303_08855.exists_mem_balanced_dual_ray`: balanced-domain membership, strict
    Cauchy bound $\|D^m f(0)(y^m) / m!\| < 1$ on open balanced domains, and the Hahn–Banach
    interior extremal-ray functional on nontrivial bounded open balanced domains.

## Source correspondence

Corresponds to `main.tex`:
- `\label{BS-eq-1.1}`: `classical_bohr_sup_le`, `classical_bohr_radius_optimal`.
- `\label{Lemm-1.2}`: `unitDisk_refined_bohr_tail_closedBall_le`, `unitDisk_refined_bohr_tail_le`.
- `\label{Thmm-3.1}`: `unitDisk_origin_zero_refined_bohr_closedBall_le`,
  `unitDisk_origin_zero_refined_bohr_le`, `unitDisk_origin_zero_refined_bohr_sharp`.
- `\label{BS-eq-2.1}`: `gapReducedSeries`, `isDiskSchur_gapReducedSeries`,
  `eq_pow_mul_gapReducedSeries`, `gapSeries_norm_coeff_le`, `gapSeries_refined_bohr_le`,
  `hasSum_gapSeries_of_iteratedDeriv_eq_zero`, `homogTaylorTerm_pi_apply`,
  `norm_homogTaylorTerm_pi`.
- `\label{BS-eq-2.2}`: `apReducedSeries`, `hasSum_apReducedSeries`,
  `eq_pow_mul_apReducedSeries`, `isDiskSchur_apReducedSeries`, `apLacunary_refined_bohr_le`,
  `hasSum_apLacunary_of_iteratedDeriv_eq_zero`, `lacunaryMoebius`, `mapsTo_ball_lacunaryMoebius`,
  `hasSum_lacunaryMoebius`, `iteratedDeriv_lacunaryMoebius_div_factorial`,
  `lacunaryMoebius_refined_bohr_eq`.
- `\label{BS-eq-3.1}`: `homogTaylorTerm`, `homogTaylorTerm_smul`, `norm_homogTaylorTerm_smul`,
  `inv_factorial_smul_iteratedDeriv_slice_eq_homogTaylorTerm`,
  `iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm`, `hasSum_homogTaylorTerm_slice`,
  `homogTaylorTerm_comp_clm`, `zero_mem_of_balanced`, `smul_mem_of_mem_ball`,
  `norm_homogTaylorTerm_lt_one_of_balanced`, `exists_mem_balanced_dual_ray`.

## Formalization notes

None.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2303_08855

/-! ### 1. Classical 1D Bohr Inequality, Refined Tail Lemma, and Origin-Zero Bohr Theorem -/

section UnitDiskBohr

/-- **Classical Bohr inequality in supremum form**: for every holomorphic function `f : ℂ → ℂ`
whose modulus is bounded above on `Metric.ball (0 : ℂ) 1`, the supremum over
`Metric.closedBall (0 : ℂ) (1 / 3)` of the power-series majorant
`∑' n, ‖f^{(n)}(0) / n! * z ^ n‖` is at most `⨆ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖`. -/
theorem classical_bohr_sup_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbdd : BddAbove ((norm ∘ f) '' Metric.ball (0 : ℂ) 1)) :
    (⨆ z ∈ Metric.closedBall (0 : ℂ) (1 / 3),
        ∑' n : ℕ, ‖iteratedDeriv n f 0 / (n.factorial : ℂ) * z ^ n‖) ≤
      ⨆ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ := by
  let S : ℝ := ⨆ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖
  obtain ⟨M, hM⟩ := hbdd
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM ⟨0, h0_mem, rfl⟩)
  have hbdd_iSup : BddAbove (Set.range fun z : ℂ ↦ ⨆ (_ : z ∈ Metric.ball (0 : ℂ) 1), ‖f z‖) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [ciSup_pos hz]
      exact hM ⟨z, hz, rfl⟩
    · have : IsEmpty (z ∈ Metric.ball (0 : ℂ) 1) := ⟨hz⟩
      rw [Real.iSup_of_isEmpty]
      exact hM0
  have hle_S : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ S := fun z hz ↦ by
    have h : (⨆ (_ : z ∈ Metric.ball (0 : ℂ) 1), ‖f z‖) ≤ S := le_ciSup hbdd_iSup z
    rwa [ciSup_pos hz] at h
  have hS0 : 0 ≤ S := (norm_nonneg (f 0)).trans (hle_S 0 h0_mem)
  have hf_bh : Complex.IsBoundedHolomorphicOn (Metric.ball 0 1) f :=
    Complex.isBoundedHolomorphicOn_iff.mpr ⟨hf, S, hS0, hle_S⟩
  have hsup_le : Complex.BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) f ≤ S :=
    Complex.BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le hS0 hle_S
  change (⨆ z ∈ Metric.closedBall (0 : ℂ) (1 / 3),
      ∑' n : ℕ, ‖iteratedDeriv n f 0 / (n.factorial : ℂ) * z ^ n‖) ≤ S
  refine ciSup_le fun z ↦ ?_
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 3)
  · rw [ciSup_pos hz]
    have hr : ‖z‖ ∈ Set.Icc (0 : ℝ) (1 / 3) := ⟨norm_nonneg z, mem_closedBall_zero_iff.mp hz⟩
    have htsum : (∑' n : ℕ, ‖iteratedDeriv n f 0 / (n.factorial : ℂ) * z ^ n‖) =
        Complex.bohrMajorantSum f ‖z‖ := by
      rw [Complex.bohrMajorantSum_def]
      congr 1 with n
      rw [norm_mul, norm_pow, ← Complex.taylorCoeffZero_def]
    rw [htsum]
    exact (hf_bh.bohrMajorantSum_le_supNorm hr).trans hsup_le
  · have : IsEmpty (z ∈ Metric.closedBall (0 : ℂ) (1 / 3)) := ⟨hz⟩
    rw [Real.iSup_of_isEmpty]
    exact hS0

/-- **Optimality of the classical Bohr radius `1 / 3`**: for every `r ∈ (1 / 3, 1)`, there exists a
holomorphic self-map `f` of `Metric.ball (0 : ℂ) 1` whose power-series majorant supremum on
`Metric.closedBall (0 : ℂ) r` strictly exceeds `⨆ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖`. -/
theorem classical_bohr_radius_optimal {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧
      BddAbove ((norm ∘ f) '' Metric.ball (0 : ℂ) 1) ∧
      (⨆ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖) <
        ⨆ z ∈ Metric.closedBall (0 : ℂ) r,
          ∑' n : ℕ, ‖iteratedDeriv n f 0 / (n.factorial : ℂ) * z ^ n‖ := by
  obtain ⟨a, _, hschur, hmaps, hgt⟩ := Complex.exists_diskMoebiusAdd_one_lt_bohrMajorantSum hr
  let f : ℂ → ℂ := Complex.diskMoebiusAdd a
  have hr_pos : 0 < r := by linarith [hr.1]
  have hbdd_f : BddAbove ((norm ∘ f) '' Metric.ball (0 : ℂ) 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hschur.norm_le_one hz
  have hsup_le_one : (⨆ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖) ≤ 1 := by
    refine ciSup_le fun z ↦ ?_
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [ciSup_pos hz]
      exact hschur.norm_le_one hz
    · have : IsEmpty (z ∈ Metric.ball (0 : ℂ) 1) := ⟨hz⟩
      rw [Real.iSup_of_isEmpty]
      exact zero_le_one
  have hbdd_maj : BddAbove (Set.range fun z : ℂ ↦
      ⨆ (_ : z ∈ Metric.closedBall (0 : ℂ) r),
        ∑' n : ℕ, ‖iteratedDeriv n f 0 / (n.factorial : ℂ) * z ^ n‖) := by
    refine ⟨Complex.bohrMajorantSum f r, ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) r
    · rw [ciSup_pos hz]
      have hz_le : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
      have hsum_z := hschur.summable_norm_taylorCoeffZero_mul_pow
        ⟨norm_nonneg z, hz_le.trans_lt hr.2⟩
      have hsum_r := hschur.summable_norm_taylorCoeffZero_mul_pow ⟨hr_pos.le, hr.2⟩
      have heq : (∑' n : ℕ, ‖iteratedDeriv n f 0 / (n.factorial : ℂ) * z ^ n‖) =
          ∑' n : ℕ, ‖Complex.taylorCoeffZero f n‖ * ‖z‖ ^ n := by
        congr 1 with n
        rw [norm_mul, norm_pow, ← Complex.taylorCoeffZero_def]
      rw [heq, Complex.bohrMajorantSum_def]
      exact hsum_z.tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_le n)
          (norm_nonneg _)) hsum_r
    · have : IsEmpty (z ∈ Metric.closedBall (0 : ℂ) r) := ⟨hz⟩
      rw [Real.iSup_of_isEmpty]
      exact Complex.bohrMajorantSum_nonneg f hr_pos.le
  have hr_mem : (r : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hat_r : Complex.bohrMajorantSum f r ≤
      ⨆ z ∈ Metric.closedBall (0 : ℂ) r,
        ∑' n : ℕ, ‖iteratedDeriv n f 0 / (n.factorial : ℂ) * z ^ n‖ := by
    have hle := le_ciSup hbdd_maj (r : ℂ)
    rw [ciSup_pos hr_mem] at hle
    refine le_trans (le_of_eq ?_) hle
    rw [Complex.bohrMajorantSum_def]
    congr 1 with n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      ← Complex.taylorCoeffZero_def]
  exact ⟨f, hschur.differentiableOn, hmaps, hbdd_f, hsup_le_one.trans_lt (hgt.trans_le hat_r)⟩

/-- **Refined Bohr tail inequality on the closed unit disk**: for `f : ℂ → ℂ` holomorphic on
`Metric.ball (0 : ℂ) 1` and mapping `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`,
every `1 ≤ N`, and every `r ∈ [0, 1)`, the `Real.sign`-weighted quadratic tail bound holds with
cutoff `t = (N - 1) / 2`. -/
theorem unitDisk_refined_bohr_tail_closedBall_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1)) {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖iteratedDeriv (n + N) f 0 / ((n + N).factorial : ℂ)‖ * r ^ (n + N)) +
      Real.sign (((N - 1) / 2 : ℕ) : ℝ) *
        (∑ n ∈ Finset.Icc 1 ((N - 1) / 2),
          ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * (r ^ N / (1 - r))) +
      (1 / (1 + ‖f 0‖) + r / (1 - r)) *
        (∑' n : ℕ,
          ‖iteratedDeriv (n + (N - 1) / 2 + 1) f 0 /
              ((n + (N - 1) / 2 + 1).factorial : ℂ)‖ ^ 2 *
            r ^ (2 * (n + (N - 1) / 2 + 1))) ≤
      (1 - ‖f 0‖ ^ 2) * r ^ N / (1 - r) := by
  have hschur : Complex.IsDiskSchur f :=
    Complex.isDiskSchur_iff.mpr ⟨hf, fun z hz ↦ mem_closedBall_zero_iff.mp (hmaps hz)⟩
  have h := hschur.refined_bohr_tail_sign_le hN hr
  rw [Complex.taylorCoeffZero_zero] at h
  simpa only [Complex.taylorCoeffZero_def] using h

/-- **Refined Bohr tail inequality for open unit-disk self-maps**: for `f : ℂ → ℂ` holomorphic on
`Metric.ball (0 : ℂ) 1` and mapping `Metric.ball (0 : ℂ) 1` into itself, every `1 ≤ N`, and every
`r ∈ [0, 1)`, the `Real.sign`-weighted quadratic tail bound holds with `t = (N - 1) / 2`. -/
theorem unitDisk_refined_bohr_tail_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1)) {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖iteratedDeriv (n + N) f 0 / ((n + N).factorial : ℂ)‖ * r ^ (n + N)) +
      Real.sign (((N - 1) / 2 : ℕ) : ℝ) *
        (∑ n ∈ Finset.Icc 1 ((N - 1) / 2),
          ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * (r ^ N / (1 - r))) +
      (1 / (1 + ‖f 0‖) + r / (1 - r)) *
        (∑' n : ℕ,
          ‖iteratedDeriv (n + (N - 1) / 2 + 1) f 0 /
              ((n + (N - 1) / 2 + 1).factorial : ℂ)‖ ^ 2 *
            r ^ (2 * (n + (N - 1) / 2 + 1))) ≤
      (1 - ‖f 0‖ ^ 2) * r ^ N / (1 - r) :=
  unitDisk_refined_bohr_tail_closedBall_le hf (hmaps.mono_right ball_subset_closedBall) hN hr

private lemma origin_zero_quad_bound {t r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (3 / 5)) :
    t * r + (1 - t ^ 2) * r ^ 2 / (1 - r) ≤ 1 := by
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have hid : 1 - (t * r + (1 - t ^ 2) * r ^ 2 / (1 - r)) =
      ((2 * r * t - (1 - r)) ^ 2 + (3 - 5 * r) * (1 + r)) / (4 * (1 - r)) := by
    field_simp [h1r.ne']
    ring
  have hnn : 0 ≤ ((2 * r * t - (1 - r)) ^ 2 + (3 - 5 * r) * (1 + r)) / (4 * (1 - r)) :=
    div_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg (by linarith [hr.2]) (by linarith [hr.1]))) (by positivity)
  linarith [hid]

/-- **Refined Bohr inequality up to radius `3 / 5` for closed-disk maps vanishing at `0`**: if `f`
is holomorphic on `Metric.ball (0 : ℂ) 1`, maps `Metric.ball (0 : ℂ) 1` into
`Metric.closedBall (0 : ℂ) 1`, and satisfies `f 0 = 0`, then for every `r ∈ [0, 3 / 5]`,
`(∑' n, ‖a_{n+1}‖ r^{n+1}) + (1 / (1 + ‖a_1‖) + r / (1 - r)) ∑' n, ‖a_{n+2}‖^2 r^{2(n+2)-1} ≤ 1`. -/
theorem unitDisk_origin_zero_refined_bohr_closedBall_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (3 / 5)) :
    (∑' n : ℕ, ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ * r ^ (n + 1)) +
      (1 / (1 + ‖iteratedDeriv 1 f 0 / (Nat.factorial 1 : ℂ)‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ ^ 2 *
          r ^ (2 * (n + 2) - 1)) ≤ 1 := by
  have hr_ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
  let ω : ℂ → ℂ := dslope f 0
  have hd : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
  have hmaps_f0 : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
    rwa [hf0]
  have hω : Complex.IsDiskSchur ω := Complex.isDiskSchur_iff.mpr
    ⟨hd, fun z hz ↦ by simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hf hmaps_f0 hz⟩
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else Complex.taylorCoeffZero ω (n - 1)
  have hsum_f : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) :=
    fun z hz ↦ by
      have hmul : z * ω z = f z := by simpa [ω, hf0] using sub_smul_dslope f 0 z
      rw [← hmul]
      refine (hasSum_nat_add_iff' 1).mp ?_
      simp only [c, Finset.sum_range_one, ↓reduceIte, pow_zero, mul_one, sub_zero]
      refine ((Complex.hasSum_taylorCoeffZero_mul_pow hd hz).mul_left z).congr_fun fun k ↦ ?_
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, pow_succ]
      ring
  have htc : ∀ j : ℕ, Complex.taylorCoeffZero ω j = Complex.taylorCoeffZero f (j + 1) := fun j ↦ by
    have h := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum_f (j + 1)
    simpa [c] using h.symm
  have htail := mul_le_mul_of_nonneg_left (hω.refined_bohr_tail_one_le hr_ico) hr.1
  have hlin_sum : Summable fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 1)‖ * r ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (Complex.summable_norm_taylorCoeffZero_mul_pow hf hr_ico)
  have hlin_split : (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 1)‖ * r ^ (n + 1)) =
      ‖Complex.taylorCoeffZero f 1‖ * r +
        r * ∑' n : ℕ, ‖Complex.taylorCoeffZero ω (n + 1)‖ * r ^ (n + 1) := by
    rw [hlin_sum.tsum_eq_zero_add, zero_add, pow_one, ← tsum_mul_left]
    congr 1
    congr 1 with n
    rw [htc (n + 1), pow_succ']
    ring
  have hsq_eq : r * ((1 / (1 + ‖Complex.taylorCoeffZero ω 0‖) + r / (1 - r)) *
        ∑' n : ℕ, ‖Complex.taylorCoeffZero ω (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) =
      (1 / (1 + ‖Complex.taylorCoeffZero f 1‖) + r / (1 - r)) *
        ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2) - 1) := by
    rw [htc 0, ← mul_assoc, mul_comm r _, mul_assoc, ← tsum_mul_left]
    congr 1
    congr 1 with n
    rw [htc (n + 1), show 2 * (n + 2) - 1 = 2 * (n + 1) + 1 by omega, pow_succ']
    ring
  have hrhs_eq : ‖Complex.taylorCoeffZero f 1‖ * r +
      r * ((1 - ‖Complex.taylorCoeffZero ω 0‖ ^ 2) * r / (1 - r)) =
      ‖Complex.taylorCoeffZero f 1‖ * r +
        (1 - ‖Complex.taylorCoeffZero f 1‖ ^ 2) * r ^ 2 / (1 - r) := by
    rw [htc 0]
    ring
  rw [mul_add, hsq_eq] at htail
  have hcombined : (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 1)‖ * r ^ (n + 1)) +
      (1 / (1 + ‖Complex.taylorCoeffZero f 1‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2) - 1)) ≤
      ‖Complex.taylorCoeffZero f 1‖ * r +
        (1 - ‖Complex.taylorCoeffZero f 1‖ ^ 2) * r ^ 2 / (1 - r) := by
    linarith [htail, hlin_split, hrhs_eq]
  have hbound := hcombined.trans (origin_zero_quad_bound hr)
  simpa only [Complex.taylorCoeffZero_def] using hbound

/-- **Refined Bohr inequality up to radius `3 / 5` for open unit-disk self-maps vanishing at `0`**:
if `f` is holomorphic on `Metric.ball (0 : ℂ) 1`, maps `Metric.ball (0 : ℂ) 1` into itself, and
satisfies `f 0 = 0`, then the refined Bohr inequality holds on `[0, 3 / 5]`. -/
theorem unitDisk_origin_zero_refined_bohr_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (3 / 5)) :
    (∑' n : ℕ, ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ * r ^ (n + 1)) +
      (1 / (1 + ‖iteratedDeriv 1 f 0 / (Nat.factorial 1 : ℂ)‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ ^ 2 *
          r ^ (2 * (n + 2) - 1)) ≤ 1 :=
  unitDisk_origin_zero_refined_bohr_closedBall_le hf (hmaps.mono_right ball_subset_closedBall)
    hf0 hr

end UnitDiskBohr

/-! ### 2. 1D Lacunary Power-Series Extraction Bridges and Möbius-Lacunary Extremals -/

section LacunaryExtraction

private lemma le_radius_ofScalars_of_ball_summable {c : ℕ → ℂ}
    (hc : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable fun n : ℕ ↦ c n * z ^ n) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
  have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
    exact_mod_cast hρ
  have hlim : Tendsto (fun n : ℕ ↦ ‖c n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using (hc _ hmem).tendsto_cofinite_zero.norm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
  exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
    simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
      mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)

private lemma differentiableOn_and_taylorCoeffZero_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ n : ℕ, Complex.taylorCoeffZero f n = c n := by
  have hball_eq : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)
  have hfps : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 1 :=
    { r_le := le_radius_ofScalars_of_ball_summable fun _ hz ↦ (hsum _ hz).summable
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        rw [hball_eq] at hy
        rw [zero_add]
        exact (hsum y hy).congr_fun fun n ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  exact ⟨hball_eq ▸ hfps.differentiableOn,
    fun n ↦ Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum n⟩

private lemma isDiskSchur_of_pow_mul_norm_le_one {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (m : ℕ)
    (hbnd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z ^ m * F z‖ ≤ 1) :
    Complex.IsDiskSchur F := by
  refine Complex.isDiskSchur_iff.mpr ⟨hF, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hρ_le : ∀ ρ ∈ Set.Ioo ‖z‖ (1 : ℝ), ‖F z‖ ≤ 1 / ρ ^ m := by
    rintro ρ ⟨hzρ, hρ1⟩
    have hρ_pos : 0 < ρ := (norm_nonneg z).trans_lt hzρ
    have hd : DiffContOnCl ℂ F (Metric.ball 0 ρ) :=
      ⟨hF.mono (ball_subset_ball hρ1.le),
        hF.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ1))⟩
    have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) ρ), ‖F w‖ ≤ 1 / ρ ^ m := by
      intro w hw
      rw [frontier_ball (0 : ℂ) hρ_pos.ne', mem_sphere_zero_iff_norm] at hw
      have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hw]; exact hρ1
      have hmul := hbnd w hw_ball
      rw [norm_mul, norm_pow, hw] at hmul
      rwa [le_div_iff₀' (pow_pos hρ_pos m)]
    have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) ρ) := by
      rw [closure_ball (0 : ℂ) hρ_pos.ne', mem_closedBall_zero_iff]
      exact hzρ.le
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hfront hz_cl
  have htend : Tendsto (fun ρ : ℝ ↦ 1 / ρ ^ m) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun ρ : ℝ ↦ 1 / ρ ^ m) 1 :=
      continuousAt_const.div (continuousAt_id.pow m) (by positivity)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hz1) hρ_le)

/-- Reduced power series $\omega(z) = b_m + \sum_{j=0}^\infty b_{j+N} z^{j+N-m}$ extracted from a
gap series $b_m z^m + \sum_{j=0}^\infty b_{j+N} z^{j+N}$ by factoring out $z^m$. -/
noncomputable def gapReducedSeries (m N : ℕ) (b_m : ℂ) (b : ℕ → ℂ) (z : ℂ) : ℂ :=
  b_m + ∑' j : ℕ, b (j + N) * z ^ (j + N - m)

/-- Function-level formula for `gapReducedSeries`. -/
theorem gapReducedSeries_def (m N : ℕ) (b_m : ℂ) (b : ℕ → ℂ) :
    gapReducedSeries m N b_m b =
      fun z : ℂ ↦ b_m + ∑' j : ℕ, b (j + N) * z ^ (j + N - m) := by rfl

@[simp, grind =]
theorem gapReducedSeries_apply (m N : ℕ) (b_m : ℂ) (b : ℕ → ℂ) (z : ℂ) :
    gapReducedSeries m N b_m b z = b_m + ∑' j : ℕ, b (j + N) * z ^ (j + N - m) := by rfl

private lemma hasSum_gapReducedSeries_tail {m N : ℕ} (hN : m + 1 ≤ N) {h : ℂ → ℂ} {b_m : ℂ}
    {b : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ b (j + N) * z ^ (j + N)) (h z - b_m * z ^ m))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun j : ℕ ↦ b (j + N) * z ^ (j + N - m)) ∧
      h z = z ^ m * gapReducedSeries m N b_m b z := by
  by_cases hz0 : z = 0
  · subst hz0
    have hpow : ∀ j : ℕ, (0 : ℂ) ^ (j + N - m) = 0 := fun j ↦ zero_pow (by omega)
    have hpowN : ∀ j : ℕ, (0 : ℂ) ^ (j + N) = 0 := fun j ↦ zero_pow (by omega)
    have hs0 := hsum 0 hz
    simp only [hpowN, mul_zero] at hs0
    have hval : h 0 - b_m * (0 : ℂ) ^ m = 0 := hs0.unique hasSum_zero
    refine ⟨by simp [hpow], ?_⟩
    simp only [gapReducedSeries_apply, hpow, mul_zero, tsum_zero, add_zero]
    linear_combination hval
  · have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hz0
    have hdiv : HasSum (fun j : ℕ ↦ b (j + N) * z ^ (j + N - m))
        ((h z - b_m * z ^ m) * (z ^ m)⁻¹) := by
      refine ((hsum z hz).mul_right (z ^ m)⁻¹).congr_fun fun j ↦ ?_
      have hsplit : z ^ (j + N) = z ^ (j + N - m) * z ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit]
      field_simp [hzm_ne]
    refine ⟨hdiv.summable, ?_⟩
    rw [gapReducedSeries_apply, hdiv.tsum_eq]
    field_simp [hzm_ne]
    ring

/-- Monomial factorization `h z = z ^ m * gapReducedSeries m N b_m b z` on `Metric.ball (0 : ℂ) 1`
for a gap power series with `m + 1 ≤ N`. -/
theorem eq_pow_mul_gapReducedSeries {m N : ℕ} (hN : m + 1 ≤ N) {h : ℂ → ℂ} {b_m : ℂ} {b : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ b (j + N) * z ^ (j + N)) (h z - b_m * z ^ m))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    h z = z ^ m * gapReducedSeries m N b_m b z :=
  (hasSum_gapReducedSeries_tail hN hsum hz).2

private lemma gapReducedSeries_diff_and_coeff {m N : ℕ} (hN : m + 1 ≤ N) {h : ℂ → ℂ} {b_m : ℂ}
    {b : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ b (j + N) * z ^ (j + N)) (h z - b_m * z ^ m)) :
    let c : ℕ → ℂ := fun k ↦ if k = 0 then b_m else if N - m ≤ k then b (k + m) else 0
    DifferentiableOn ℂ (gapReducedSeries m N b_m b) (Metric.ball 0 1) ∧
      ∀ k : ℕ, Complex.taylorCoeffZero (gapReducedSeries m N b_m b) k = c k := by
  intro c
  refine differentiableOn_and_taylorCoeffZero_of_hasSum fun z hz ↦ ?_
  obtain ⟨hsumm, -⟩ := hasSum_gapReducedSeries_tail hN hsum hz
  refine (hasSum_nat_add_iff' (N - m)).mp ?_
  have hpref : ∑ i ∈ Finset.range (N - m), c i * z ^ i = b_m := by
    rw [Finset.sum_eq_single 0]
    · simp [c]
    · intro i hi hi0
      have hi_lt : i < N - m := Finset.mem_range.mp hi
      dsimp only [c]
      rw [ite_eq_right hi0, ite_eq_right (by omega), zero_mul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega)) h0
  rw [hpref, gapReducedSeries_apply, add_sub_cancel_left]
  refine hsumm.hasSum.congr_fun fun j ↦ ?_
  dsimp only [c]
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show j + (N - m) + m = j + N by omega, show j + (N - m) = j + N - m by omega]

/-- **Maximum-modulus disk Schur extraction for gap power series**: if `h` maps
`Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1` and admits the gap expansion
`h z = b_m * z ^ m + ∑' j, b (j + N) * z ^ (j + N)` with `m + 1 ≤ N`, then
`gapReducedSeries m N b_m b` belongs to `Complex.IsDiskSchur`. -/
theorem isDiskSchur_gapReducedSeries {m N : ℕ} (hN : m + 1 ≤ N) {h : ℂ → ℂ} {b_m : ℂ}
    {b : ℕ → ℂ} (hmaps : Set.MapsTo h (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ b (j + N) * z ^ (j + N)) (h z - b_m * z ^ m)) :
    Complex.IsDiskSchur (gapReducedSeries m N b_m b) := by
  obtain ⟨hdiff, -⟩ := gapReducedSeries_diff_and_coeff hN hsum
  refine isDiskSchur_of_pow_mul_norm_le_one hdiff m fun z hz ↦ ?_
  rw [← eq_pow_mul_gapReducedSeries hN hsum hz]
  exact mem_closedBall_zero_iff.mp (hmaps hz)

/-- **Wiener individual coefficient bound for gap power series**: under the hypotheses of
`isDiskSchur_gapReducedSeries`, `‖b_m‖ ≤ 1` and `‖b (j + N)‖ ≤ 1 - ‖b_m‖ ^ 2` for every `j : ℕ`. -/
theorem gapSeries_norm_coeff_le {m N : ℕ} (hN : m + 1 ≤ N) {h : ℂ → ℂ} {b_m : ℂ} {b : ℕ → ℂ}
    (hmaps : Set.MapsTo h (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ b (j + N) * z ^ (j + N)) (h z - b_m * z ^ m)) (j : ℕ) :
    ‖b_m‖ ≤ 1 ∧ ‖b (j + N)‖ ≤ 1 - ‖b_m‖ ^ 2 := by
  have hω := isDiskSchur_gapReducedSeries hN hmaps hsum
  obtain ⟨-, htc⟩ := gapReducedSeries_diff_and_coeff hN hsum
  have htc0 : Complex.taylorCoeffZero (gapReducedSeries m N b_m b) 0 = b_m := by
    simpa using htc 0
  have htcj : Complex.taylorCoeffZero (gapReducedSeries m N b_m b) (j + (N - m)) = b (j + N) := by
    have h := htc (j + (N - m))
    simp only [show j + (N - m) ≠ 0 by omega, ↓reduceIte, show N - m ≤ j + (N - m) by omega,
      show j + (N - m) + m = j + N by omega] at h
    exact h
  refine ⟨htc0 ▸ hω.norm_taylorCoeffZero_le_one 0, ?_⟩
  simpa [htc0, htcj] using hω.norm_taylorCoeffZero_le (n := j + (N - m)) (by omega)

/-- **Refined Bohr bound for 1D gap power series (`m + 1 ≤ N`)**: if `h` maps
`Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1` and satisfies
`HasSum (fun j ↦ b (j + N) * z ^ (j + N)) (h z - b_m * z ^ m)` on `Metric.ball (0 : ℂ) 1`, then
for every `r ∈ [0, 1)`,
`(∑' j, ‖b (j + N)‖ r^{j + N}) + (1 / (1 + ‖b_m‖) + r / (1 - r)) ∑' j, ‖b (j + N)‖^2 r^{2(j+N)-m}
  ≤ (1 - ‖b_m‖^2) r^N / (1 - r)`. -/
theorem gapSeries_refined_bohr_le {m N : ℕ} (hN : m + 1 ≤ N) {h : ℂ → ℂ} {b_m : ℂ} {b : ℕ → ℂ}
    (hmaps : Set.MapsTo h (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ b (j + N) * z ^ (j + N)) (h z - b_m * z ^ m))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' j : ℕ, ‖b (j + N)‖ * r ^ (j + N)) +
      (1 / (1 + ‖b_m‖) + r / (1 - r)) *
        (∑' j : ℕ, ‖b (j + N)‖ ^ 2 * r ^ (2 * (j + N) - m)) ≤
      (1 - ‖b_m‖ ^ 2) * r ^ N / (1 - r) := by
  let ω := gapReducedSeries m N b_m b
  have hω : Complex.IsDiskSchur ω := isDiskSchur_gapReducedSeries hN hmaps hsum
  obtain ⟨-, htc⟩ := gapReducedSeries_diff_and_coeff hN hsum
  have htc0 : Complex.taylorCoeffZero ω 0 = b_m := by simpa [ω] using htc 0
  have htc_low : ∀ k : ℕ, 1 ≤ k → k < N - m → Complex.taylorCoeffZero ω k = 0 := fun k hk1 hkl ↦ by
    have h := htc k
    simp only [show k ≠ 0 by omega, ↓reduceIte, show ¬ N - m ≤ k by omega] at h
    exact h
  have htc_tail : ∀ j : ℕ, Complex.taylorCoeffZero ω (j + (N - m)) = b (j + N) := fun j ↦ by
    have h := htc (j + (N - m))
    simp only [show j + (N - m) ≠ 0 by omega, ↓reduceIte, show N - m ≤ j + (N - m) by omega,
      show j + (N - m) + m = j + N by omega] at h
    exact h
  let N' : ℕ := N - m
  have hN' : 1 ≤ N' := by omega
  let t' : ℕ := (N' - 1) / 2
  have ht'_le : t' + 1 ≤ N' := by dsimp [t']; omega
  have hllp := mul_le_mul_of_nonneg_left (hω.refined_bohr_tail_le hN' hr) (pow_nonneg hr.1 m)
  have hmid_zero : ∑ n ∈ Finset.Icc 1 t', ‖Complex.taylorCoeffZero ω n‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnt⟩
      rw [htc_low n hn1 (by omega), norm_zero, zero_pow two_ne_zero]
  have hlin_eq : r ^ m * (∑' j : ℕ, ‖Complex.taylorCoeffZero ω (j + N')‖ * r ^ (j + N')) =
      ∑' j : ℕ, ‖b (j + N)‖ * r ^ (j + N) := by
    rw [← tsum_mul_left]
    congr 1 with j
    rw [htc_tail j, mul_left_comm, ← pow_add, show m + (j + N') = j + N by omega]
  let d : ℕ := N' - (t' + 1)
  have hsq_shift : (∑' k : ℕ, ‖Complex.taylorCoeffZero ω (k + t' + 1)‖ ^ 2 *
        r ^ (2 * (k + t' + 1))) =
      ∑' j : ℕ, ‖b (j + N)‖ ^ 2 * r ^ (2 * (j + N')) := by
    have hs : Summable fun k : ℕ ↦
        ‖Complex.taylorCoeffZero ω (k + t' + 1)‖ ^ 2 * r ^ (2 * (k + t' + 1)) := by
      simpa only [add_assoc] using hω.summable_norm_taylorCoeffZero_add_sq_mul_pow hr (t' + 1)
    have hsplit := ((hasSum_nat_add_iff' d).mpr hs.hasSum).tsum_eq
    have hpref0 : ∑ i ∈ Finset.range d,
        ‖Complex.taylorCoeffZero ω (i + t' + 1)‖ ^ 2 * r ^ (2 * (i + t' + 1)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hid : i < d := Finset.mem_range.mp hi
        rw [htc_low (i + t' + 1) (by omega) (by omega), norm_zero, zero_pow two_ne_zero, zero_mul]
    rw [hpref0, sub_zero] at hsplit
    rw [← hsplit]
    congr 1 with j
    have hidx : j + d + t' + 1 = j + N' := by omega
    rw [hidx, htc_tail j]
  have hsq_eq : r ^ m * ((1 / (1 + ‖Complex.taylorCoeffZero ω 0‖) + r / (1 - r)) *
        ∑' k : ℕ, ‖Complex.taylorCoeffZero ω (k + t' + 1)‖ ^ 2 * r ^ (2 * (k + t' + 1))) =
      (1 / (1 + ‖b_m‖) + r / (1 - r)) *
        ∑' j : ℕ, ‖b (j + N)‖ ^ 2 * r ^ (2 * (j + N) - m) := by
    rw [htc0, hsq_shift, ← mul_assoc, mul_comm (r ^ m) _, mul_assoc, ← tsum_mul_left]
    congr 1
    congr 1 with j
    rw [mul_left_comm (r ^ m), ← pow_add, show m + 2 * (j + N') = 2 * (j + N) - m by omega]
  have hrhs_eq : r ^ m * ((1 - ‖Complex.taylorCoeffZero ω 0‖ ^ 2) * r ^ N' / (1 - r)) =
      (1 - ‖b_m‖ ^ 2) * r ^ N / (1 - r) := by
    rw [htc0, mul_div_assoc', mul_left_comm (r ^ m), ← pow_add, show m + N' = N by omega]
  rw [hmid_zero, zero_mul, add_zero, mul_add, hlin_eq, hsq_eq, hrhs_eq] at hllp
  exact hllp

/-- Taylor-vanishing criterion producing the `HasSum` input for `gapSeries_refined_bohr_le`: if `h`
is holomorphic on `Metric.ball (0 : ℂ) 1`, `m + 1 ≤ N`, and `iteratedDeriv s h 0 = 0` whenever
`s < N` and `s ≠ m`, then `h z - (h^{(m)}(0) / m!) z^m` expands as the tail series from `N`. -/
theorem hasSum_gapSeries_of_iteratedDeriv_eq_zero {m N : ℕ} (hN : m + 1 ≤ N) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hgap : ∀ s < N, s ≠ m → iteratedDeriv s h 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun j : ℕ ↦ (iteratedDeriv (j + N) h 0 / ((j + N).factorial : ℂ)) * z ^ (j + N))
      (h z - (iteratedDeriv m h 0 / (m.factorial : ℂ)) * z ^ m) := by
  have hfull := (hasSum_nat_add_iff' N).mpr (Complex.hasSum_taylorCoeffZero_mul_pow hh hz)
  have hpref : ∑ s ∈ Finset.range N, Complex.taylorCoeffZero h s * z ^ s =
      (iteratedDeriv m h 0 / (m.factorial : ℂ)) * z ^ m := by
    rw [Finset.sum_eq_single m]
    · rw [Complex.taylorCoeffZero_def]
    · intro s hs hsm
      rw [Complex.taylorCoeffZero_def, hgap s (Finset.mem_range.mp hs) hsm, zero_div, zero_mul]
    · intro hm
      exact absurd (Finset.mem_range.mpr (by omega)) hm
  rw [hpref] at hfull
  exact hfull.congr_fun fun j ↦ by rw [Complex.taylorCoeffZero_def]

/-- Reduced power series $g(\mu) = \sum_{s=0}^\infty c_s \mu^s$ associated to an
arithmetic-progression lacunary series $\sum_{s=0}^\infty c_s z^{sk+m}$. -/
noncomputable def apReducedSeries (c : ℕ → ℂ) (μ : ℂ) : ℂ :=
  ∑' s : ℕ, c s * μ ^ s

/-- Function-level formula for `apReducedSeries`. -/
theorem apReducedSeries_def (c : ℕ → ℂ) :
    apReducedSeries c = fun μ : ℂ ↦ ∑' s : ℕ, c s * μ ^ s := by rfl

@[simp, grind =]
theorem apReducedSeries_apply (c : ℕ → ℂ) (μ : ℂ) :
    apReducedSeries c μ = ∑' s : ℕ, c s * μ ^ s := by rfl

private lemma exists_mem_ball_pow_eq {k : ℕ} (hk : 1 ≤ k) {μ : ℂ}
    (hμ : μ ∈ Metric.ball (0 : ℂ) 1) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, z ^ k = μ ∧ (μ ≠ 0 → z ≠ 0) := by
  by_cases hμ0 : μ = 0
  · subst hμ0
    exact ⟨0, mem_ball_self one_pos, zero_pow (by omega), fun h ↦ absurd rfl h⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
    have hμ1 : ‖μ‖ < 1 := mem_ball_zero_iff.mp hμ
    let ρ : ℝ := ‖μ‖ ^ ((k : ℝ)⁻¹)
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hμ_pos _
    have hρ_lt : ρ < 1 := Real.rpow_lt_one hμ_pos.le hμ1 (inv_pos.mpr hk_pos)
    let θ : ℝ := Complex.arg μ / (k : ℝ)
    let z : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_norm : ‖z‖ = ρ := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hz_norm]; exact hρ_lt
    have hz_pow : z ^ k = μ := by
      dsimp only [z, θ]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      have hρk : ρ ^ k = ‖μ‖ := by
        dsimp only [ρ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hμ_pos.le, inv_mul_cancel₀ hk_pos.ne',
          Real.rpow_one]
      have harg : (k : ℂ) * (((Complex.arg μ / (k : ℝ) : ℝ) : ℂ) * Complex.I) =
          (Complex.arg μ : ℂ) * Complex.I := by
        have hkne : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
        push_cast
        field_simp [hkne]
      rw [hρk, harg, Complex.norm_mul_exp_arg_mul_I]
    exact ⟨z, hz_ball, hz_pow, fun _ ↦ norm_ne_zero_iff.mp (hz_norm ▸ hρ_pos.ne')⟩

/-- Convergence `HasSum (fun s ↦ c s * μ ^ s) (apReducedSeries c μ)` on `Metric.ball (0 : ℂ) 1`
when `∑' s, c s * z ^ (s * k + m)` converges on `Metric.ball (0 : ℂ) 1` (`1 ≤ k`). -/
theorem hasSum_apReducedSeries {m k : ℕ} (hk : 1 ≤ k) {h : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun s : ℕ ↦ c s * z ^ (s * k + m)) (h z))
    {μ : ℂ} (hμ : μ ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun s : ℕ ↦ c s * μ ^ s) (apReducedSeries c μ) := by
  suffices hsumm : Summable fun s : ℕ ↦ c s * μ ^ s from apReducedSeries_apply c μ ▸ hsumm.hasSum
  by_cases hμ0 : μ = 0
  · subst hμ0
    refine (hasSum_single 0 fun s hs ↦ ?_).summable
    rw [zero_pow hs, mul_zero]
  · obtain ⟨z, hz_ball, hzk, hz_imp⟩ := exists_mem_ball_pow_eq hk hμ
    have hz_ne : z ≠ 0 := hz_imp hμ0
    have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hz_ne
    refine (((hsum z hz_ball).mul_right (z ^ m)⁻¹).congr_fun fun s ↦ ?_).summable
    rw [pow_add, mul_comm s k, pow_mul, hzk]
    field_simp [hzm_ne]

/-- Factorization `h z = z ^ m * apReducedSeries c (z ^ k)` on `Metric.ball (0 : ℂ) 1`. -/
theorem eq_pow_mul_apReducedSeries {m k : ℕ} (hk : 1 ≤ k) {h : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun s : ℕ ↦ c s * z ^ (s * k + m)) (h z))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    h z = z ^ m * apReducedSeries c (z ^ k) := by
  have hzk : z ^ k ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)
  have hg : HasSum (fun s : ℕ ↦ c s * z ^ (s * k + m)) (z ^ m * apReducedSeries c (z ^ k)) :=
    ((hasSum_apReducedSeries hk hsum hzk).mul_left (z ^ m)).congr_fun fun s ↦ by
      rw [← pow_mul, mul_comm k s, mul_left_comm (z ^ m), ← pow_add, add_comm m (s * k)]
  exact (hsum z hz).unique hg

/-- **Maximum-modulus disk Schur extraction for arithmetic-progression lacunary series**: if
`1 ≤ k`, `h` maps `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`, and
`HasSum (fun s ↦ c s * z ^ (s * k + m)) (h z)` on `Metric.ball (0 : ℂ) 1`, then
`apReducedSeries c` belongs to `Complex.IsDiskSchur`. -/
theorem isDiskSchur_apReducedSeries {m k : ℕ} (hk : 1 ≤ k) {h : ℂ → ℂ} {c : ℕ → ℂ}
    (hmaps : Set.MapsTo h (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun s : ℕ ↦ c s * z ^ (s * k + m)) (h z)) :
    Complex.IsDiskSchur (apReducedSeries c) := by
  obtain ⟨hg_diff, -⟩ :=
    differentiableOn_and_taylorCoeffZero_of_hasSum fun μ hμ ↦ hasSum_apReducedSeries hk hsum hμ
  have hcomp_diff : DifferentiableOn ℂ (fun z : ℂ ↦ apReducedSeries c (z ^ k))
      (Metric.ball 0 1) :=
    hg_diff.comp (differentiableOn_id.pow k) fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)
  have hcomp_schur : Complex.IsDiskSchur (fun z : ℂ ↦ apReducedSeries c (z ^ k)) := by
    refine isDiskSchur_of_pow_mul_norm_le_one hcomp_diff m fun z hz ↦ ?_
    rw [← eq_pow_mul_apReducedSeries hk hsum hz]
    exact mem_closedBall_zero_iff.mp (hmaps hz)
  refine Complex.isDiskSchur_iff.mpr ⟨hg_diff, fun μ hμ ↦ ?_⟩
  obtain ⟨z, hz_ball, hzk, -⟩ := exists_mem_ball_pow_eq hk hμ
  simpa [hzk] using hcomp_schur.norm_le_one hz_ball

/-- **Refined Bohr bound for arithmetic-progression lacunary series (`1 ≤ k`)**: if `h` maps
`Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1` and satisfies
`HasSum (fun s ↦ c s * z ^ (s * k + m)) (h z)` on `Metric.ball (0 : ℂ) 1`, then for every
`r ∈ [0, 1)`,
`‖c 0‖ r^m + (∑' s, ‖c (s + 1)‖ r^{(s + 1) k + m}) +
  (1 / (1 + ‖c 0‖) + r^k / (1 - r^k)) ∑' s, ‖c (s + 1)‖^2 r^{2 (s + 1) k + m}
  ≤ r^m (‖c 0‖ + (1 - ‖c 0‖^2) r^k / (1 - r^k))`. -/
theorem apLacunary_refined_bohr_le {m k : ℕ} (hk : 1 ≤ k) {h : ℂ → ℂ} {c : ℕ → ℂ}
    (hmaps : Set.MapsTo h (Metric.ball 0 1) (Metric.closedBall 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun s : ℕ ↦ c s * z ^ (s * k + m)) (h z))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ‖c 0‖ * r ^ m + (∑' s : ℕ, ‖c (s + 1)‖ * r ^ ((s + 1) * k + m)) +
      (1 / (1 + ‖c 0‖) + r ^ k / (1 - r ^ k)) *
        (∑' s : ℕ, ‖c (s + 1)‖ ^ 2 * r ^ (2 * (s + 1) * k + m)) ≤
      r ^ m * (‖c 0‖ + (1 - ‖c 0‖ ^ 2) * r ^ k / (1 - r ^ k)) := by
  have hg := isDiskSchur_apReducedSeries hk hmaps hsum
  obtain ⟨-, htc⟩ :=
    differentiableOn_and_taylorCoeffZero_of_hasSum fun μ hμ ↦ hasSum_apReducedSeries hk hsum hμ
  have hrk : r ^ k ∈ Set.Ico (0 : ℝ) 1 := ⟨pow_nonneg hr.1 k, pow_lt_one₀ hr.1 hr.2 (by omega)⟩
  have htail := mul_le_mul_of_nonneg_left (hg.refined_bohr_tail_one_le hrk) (pow_nonneg hr.1 m)
  have hlin : r ^ m *
        (∑' s : ℕ, ‖Complex.taylorCoeffZero (apReducedSeries c) (s + 1)‖ * (r ^ k) ^ (s + 1)) =
      ∑' s : ℕ, ‖c (s + 1)‖ * r ^ ((s + 1) * k + m) := by
    rw [← tsum_mul_left]
    congr 1 with s
    rw [htc (s + 1), ← pow_mul, mul_comm k (s + 1), mul_left_comm (r ^ m), ← pow_add,
      add_comm m ((s + 1) * k)]
  have hsq : r ^ m *
        ((1 / (1 + ‖Complex.taylorCoeffZero (apReducedSeries c) 0‖) + r ^ k / (1 - r ^ k)) *
          ∑' s : ℕ,
            ‖Complex.taylorCoeffZero (apReducedSeries c) (s + 1)‖ ^ 2 *
              (r ^ k) ^ (2 * (s + 1))) =
      (1 / (1 + ‖c 0‖) + r ^ k / (1 - r ^ k)) *
        ∑' s : ℕ, ‖c (s + 1)‖ ^ 2 * r ^ (2 * (s + 1) * k + m) := by
    rw [htc 0, ← mul_assoc, mul_comm (r ^ m) _, mul_assoc, ← tsum_mul_left]
    congr 1
    congr 1 with s
    rw [htc (s + 1), ← pow_mul, mul_comm k (2 * (s + 1)), mul_left_comm (r ^ m), ← pow_add,
      add_comm m (2 * (s + 1) * k)]
  rw [mul_add, hlin, hsq, htc 0] at htail
  linarith [htail, mul_add (r ^ m) ‖c 0‖ ((1 - ‖c 0‖ ^ 2) * r ^ k / (1 - r ^ k)),
    mul_comm (r ^ m) ‖c 0‖]

/-- Taylor-vanishing criterion producing the `HasSum` input for `apLacunary_refined_bohr_le`: if
`1 ≤ k`, `h` is holomorphic on `Metric.ball (0 : ℂ) 1`, and `iteratedDeriv n h 0 = 0` whenever `n`
is not of the form `s * k + m`, then `h` expands in the arithmetic progression `s * k + m`. -/
theorem hasSum_apLacunary_of_iteratedDeriv_eq_zero {m k : ℕ} (hk : 1 ≤ k) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hlac : ∀ n : ℕ, (∀ s : ℕ, n ≠ s * k + m) → iteratedDeriv n h 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun s : ℕ ↦
        (iteratedDeriv (s * k + m) h 0 / ((s * k + m).factorial : ℂ)) * z ^ (s * k + m))
      (h z) := by
  have hinj : Function.Injective (fun s : ℕ ↦ s * k + m) := fun s₁ s₂ heq ↦
    Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel heq)
  refine (hinj.hasSum_iff ?_).mpr (by
    simpa only [Complex.taylorCoeffZero_def] using Complex.hasSum_taylorCoeffZero_mul_pow hh hz)
  intro n hn
  have hnot : ∀ s : ℕ, n ≠ s * k + m := fun s hns ↦ hn ⟨s, hns.symm⟩
  rw [hlac n hnot, zero_div, zero_mul]

/-- The lacunary Möbius extremal function $W_{m, k, a}(z) = z^m \frac{a - z^k}{1 - a z^k}$ on
$\mathbb{C}$. -/
noncomputable def lacunaryMoebius (m k : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  z ^ m * (((a : ℂ) - z ^ k) / (1 - (a : ℂ) * z ^ k))

/-- Function-level formula for `lacunaryMoebius`. -/
theorem lacunaryMoebius_def (m k : ℕ) (a : ℝ) :
    lacunaryMoebius m k a =
      fun z : ℂ ↦ z ^ m * (((a : ℂ) - z ^ k) / (1 - (a : ℂ) * z ^ k)) := by rfl

@[simp, grind =]
theorem lacunaryMoebius_apply (m k : ℕ) (a : ℝ) (z : ℂ) :
    lacunaryMoebius m k a z = z ^ m * (((a : ℂ) - z ^ k) / (1 - (a : ℂ) * z ^ k)) := by rfl

private lemma lacunaryMoebius_eq_mul_diskMoebiusSub (m k : ℕ) (a : ℝ) (z : ℂ) :
    lacunaryMoebius m k a z = z ^ m * Complex.diskMoebiusSub a (z ^ k) := by
  rw [lacunaryMoebius_apply, Complex.diskMoebiusSub_apply]

/-- For `1 ≤ k` and `a ∈ [-1, 1]`, `lacunaryMoebius m k a` belongs to `Complex.IsDiskSchur` (and
in particular is holomorphic on `Metric.ball (0 : ℂ) 1`). -/
theorem isDiskSchur_lacunaryMoebius (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    Complex.IsDiskSchur (lacunaryMoebius m k a) := by
  have hcomp : Complex.IsDiskSchur (fun z : ℂ ↦ Complex.diskMoebiusSub a (z ^ k)) :=
    (Complex.isDiskSchur_diskMoebiusSub ha).comp_mapsTo (differentiableOn_id.pow k) fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)
  exact ((Complex.isDiskSchur_monomial m).mul hcomp).congr fun z _ ↦
    (lacunaryMoebius_eq_mul_diskMoebiusSub m k a z).symm

/-- For `1 ≤ k` and `a ∈ (-1, 1)` (in particular `a ∈ [0, 1)`), `lacunaryMoebius m k a` maps
`Metric.ball (0 : ℂ) 1` into `Metric.ball (0 : ℂ) 1`. -/
theorem mapsTo_ball_lacunaryMoebius (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : a ∈ Set.Ioo (-1 : ℝ) 1) :
    Set.MapsTo (lacunaryMoebius m k a) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzk : z ^ k ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
  have hmoeb : ‖Complex.diskMoebiusSub a (z ^ k)‖ < 1 :=
    mem_ball_zero_iff.mp (Complex.mapsTo_ball_diskMoebiusSub ha hzk)
  rw [mem_ball_zero_iff, lacunaryMoebius_eq_mul_diskMoebiusSub, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz1.le)).trans_lt hmoeb

/-- Exact lacunary power-series expansion of `lacunaryMoebius m k a` on `Metric.ball (0 : ℂ) 1` for
`1 ≤ k` and `a ∈ (-1, 1)`. -/
theorem hasSum_lacunaryMoebius (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : a ∈ Set.Ioo (-1 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun s : ℕ ↦
        (if s = 0 then (a : ℂ) else -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (s - 1)) *
          z ^ (s * k + m))
      (lacunaryMoebius m k a z) := by
  have hzk : z ^ k ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)
  rw [lacunaryMoebius_eq_mul_diskMoebiusSub]
  refine ((Complex.hasSum_diskMoebiusSub ha hzk).mul_left (z ^ m)).congr_fun fun s ↦ ?_
  rw [← pow_mul, mul_comm k s, pow_add]
  ring

/-- Taylor coefficients of `lacunaryMoebius m k a` along and off the arithmetic progression
`s * k + m` for `1 ≤ k` and `a ∈ (-1, 1)`. -/
theorem iteratedDeriv_lacunaryMoebius_div_factorial (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : a ∈ Set.Ioo (-1 : ℝ) 1) :
    (∀ s : ℕ, iteratedDeriv (s * k + m) (lacunaryMoebius m k a) 0 /
        ((s * k + m).factorial : ℂ) =
      if s = 0 then (a : ℂ) else -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (s - 1)) ∧
      (∀ n : ℕ, (∀ s : ℕ, n ≠ s * k + m) →
        iteratedDeriv n (lacunaryMoebius m k a) 0 = 0) := by
  let coeff : ℕ → ℂ := fun s ↦
    if s = 0 then (a : ℂ) else -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (s - 1)
  let full : ℕ → ℂ := fun n ↦ if m ≤ n ∧ (n - m) % k = 0 then coeff ((n - m) / k) else 0
  have hinj : Function.Injective (fun s : ℕ ↦ s * k + m) := fun s₁ s₂ heq ↦
    Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel heq)
  have hfull_ap : ∀ s : ℕ, full (s * k + m) = coeff s := fun s ↦ by
    dsimp only [full]
    have hdiv : (s * k + m - m) / k = s := by
      rw [Nat.add_sub_cancel]; exact Nat.mul_div_left s (by omega)
    have hmod : (s * k + m - m) % k = 0 := by
      rw [Nat.add_sub_cancel, Nat.mul_mod_left]
    rw [ite_eq_left ⟨by omega, hmod⟩, hdiv]
  have hsum_full : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ full n * z ^ n) (lacunaryMoebius m k a z) := fun z hz ↦ by
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro n hn
      have hnot : ¬ (m ≤ n ∧ (n - m) % k = 0) := by
        rintro ⟨hmn, hmod⟩
        have hdm := Nat.div_add_mod (n - m) k
        rw [hmod, add_zero, mul_comm] at hdm
        exact hn ⟨(n - m) / k, by dsimp only; omega⟩
      dsimp only [full]
      rw [ite_eq_right hnot, zero_mul]
    · exact (hasSum_lacunaryMoebius m hk ha hz).congr_fun fun s ↦ by
        dsimp only [Function.comp_def]
        rw [hfull_ap s]
  obtain ⟨-, htc⟩ := differentiableOn_and_taylorCoeffZero_of_hasSum hsum_full
  refine ⟨fun s ↦ ?_, fun n hn ↦ ?_⟩
  · rw [← Complex.taylorCoeffZero_def, htc (s * k + m), hfull_ap s]
  · have hnot : ¬ (m ≤ n ∧ (n - m) % k = 0) := by
      rintro ⟨hmn, hmod⟩
      have hdm := Nat.div_add_mod (n - m) k
      rw [hmod, add_zero, mul_comm] at hdm
      exact hn ((n - m) / k) (by omega)
    have h0 := htc n
    dsimp only [full] at h0
    rw [Complex.taylorCoeffZero_def, ite_eq_right hnot, div_eq_zero_iff] at h0
    exact h0.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- **Exact evaluation of the refined lacunary Bohr functional on `lacunaryMoebius m k a`**: for
every `a ∈ [0, 1)`, `1 ≤ k`, and `r ∈ [0, 1)`, `lacunaryMoebius m k a` achieves exact equality
`r ^ m * (a + (1 - a ^ 2) * r ^ k / (1 - r ^ k))` in `apLacunary_refined_bohr_le`. -/
theorem lacunaryMoebius_refined_bohr_eq (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {a r : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ‖iteratedDeriv m (lacunaryMoebius m k a) 0 / (m.factorial : ℂ)‖ * r ^ m +
      (∑' s : ℕ,
        ‖iteratedDeriv ((s + 1) * k + m) (lacunaryMoebius m k a) 0 /
            (((s + 1) * k + m).factorial : ℂ)‖ *
          r ^ ((s + 1) * k + m)) +
      (1 / (1 + ‖iteratedDeriv m (lacunaryMoebius m k a) 0 / (m.factorial : ℂ)‖) +
          r ^ k / (1 - r ^ k)) *
        (∑' s : ℕ,
          ‖iteratedDeriv ((s + 1) * k + m) (lacunaryMoebius m k a) 0 /
              (((s + 1) * k + m).factorial : ℂ)‖ ^ 2 *
            r ^ (2 * (s + 1) * k + m)) =
      r ^ m * (a + (1 - a ^ 2) * r ^ k / (1 - r ^ k)) := by
  have ha_ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hrk : r ^ k ∈ Set.Ico (0 : ℝ) 1 := ⟨pow_nonneg hr.1 k, pow_lt_one₀ hr.1 hr.2 (by omega)⟩
  obtain ⟨htc_ap, -⟩ := iteratedDeriv_lacunaryMoebius_div_factorial m hk ha_ioo
  have hmoeb := congrArg (r ^ m * ·) (Complex.refined_bohr_tail_one_diskMoebiusAdd_eq ha hrk)
  have hc0 : ‖iteratedDeriv m (lacunaryMoebius m k a) 0 / (m.factorial : ℂ)‖ = a := by
    have h0 := htc_ap 0
    simp only [zero_mul, zero_add, ↓reduceIte] at h0
    rw [h0, Complex.norm_real, Real.norm_of_nonneg ha.1]
  have hc_succ : ∀ s : ℕ,
      ‖iteratedDeriv ((s + 1) * k + m) (lacunaryMoebius m k a) 0 /
          (((s + 1) * k + m).factorial : ℂ)‖ =
        ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) (s + 1)‖ := fun s ↦ by
    have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
    rw [htc_ap (s + 1), ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel,
      Complex.norm_taylorCoeffZero_diskMoebiusAdd_succ ha_ioo (Nat.le_add_left 1 s),
      Nat.add_sub_cancel, abs_of_nonneg ha.1, norm_mul, norm_neg, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha2, Real.norm_of_nonneg ha.1]
  have htc0 : ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) 0‖ = a := by
    rw [Complex.taylorCoeffZero_diskMoebiusAdd_zero, Complex.norm_real,
      Real.norm_of_nonneg ha.1]
  have hlin : r ^ m *
        (∑' s : ℕ,
          ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) (s + 1)‖ * (r ^ k) ^ (s + 1)) =
      ∑' s : ℕ,
        ‖iteratedDeriv ((s + 1) * k + m) (lacunaryMoebius m k a) 0 /
            (((s + 1) * k + m).factorial : ℂ)‖ *
          r ^ ((s + 1) * k + m) := by
    rw [← tsum_mul_left]
    congr 1 with s
    rw [← hc_succ s, ← pow_mul, mul_comm k (s + 1), mul_left_comm (r ^ m), ← pow_add,
      add_comm m ((s + 1) * k)]
  have hsq : r ^ m *
        ((1 / (1 + ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) 0‖) +
            r ^ k / (1 - r ^ k)) *
          ∑' s : ℕ,
            ‖Complex.taylorCoeffZero (Complex.diskMoebiusAdd a) (s + 1)‖ ^ 2 *
              (r ^ k) ^ (2 * (s + 1))) =
      (1 / (1 + a) + r ^ k / (1 - r ^ k)) *
        ∑' s : ℕ,
          ‖iteratedDeriv ((s + 1) * k + m) (lacunaryMoebius m k a) 0 /
              (((s + 1) * k + m).factorial : ℂ)‖ ^ 2 *
            r ^ (2 * (s + 1) * k + m) := by
    rw [htc0, ← mul_assoc, mul_comm (r ^ m) _, mul_assoc, ← tsum_mul_left]
    congr 1
    congr 1 with s
    rw [← hc_succ s, ← pow_mul, mul_comm k (2 * (s + 1)), mul_left_comm (r ^ m), ← pow_add,
      add_comm m (2 * (s + 1) * k)]
  rw [mul_add, hlin, hsq, htc0] at hmoeb
  rw [hc0]
  linarith [hmoeb, mul_add (r ^ m) a ((1 - a ^ 2) * r ^ k / (1 - r ^ k)), mul_comm (r ^ m) a]

/-- **Sharpness of the radius `3 / 5` for origin-vanishing unit-disk self-maps**: for every
`r ∈ (3 / 5, 1)`, the map `f z = z * ((b - z) / (1 - b z))` with `b = (1 - r) / (2 r) ∈ (0, 1)`
maps `Metric.ball (0 : ℂ) 1` into itself with `f 0 = 0`, and its refined Bohr sum strictly exceeds
`1`. -/
theorem unitDisk_origin_zero_refined_bohr_sharp {r : ℝ} (hr : r ∈ Set.Ioo (3 / 5 : ℝ) 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) ∧ f 0 = 0 ∧
      1 < (∑' n : ℕ, ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ * r ^ (n + 1)) +
        (1 / (1 + ‖iteratedDeriv 1 f 0 / (Nat.factorial 1 : ℂ)‖) + r / (1 - r)) *
          (∑' n : ℕ, ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ ^ 2 *
            r ^ (2 * (n + 2) - 1)) := by
  have hr_pos : 0 < r := by linarith [hr.1]
  let b : ℝ := (1 - r) / (2 * r)
  have hb0 : 0 < b := div_pos (by linarith [hr.2]) (by positivity)
  have hb1 : b < 1 := (div_lt_one (by positivity)).mpr (by linarith [hr.1])
  have hb_ioo : b ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hb1⟩
  have hb_ico : b ∈ Set.Ico (0 : ℝ) 1 := ⟨hb0.le, hb1⟩
  have hr_ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_pos.le, hr.2⟩
  let f : ℂ → ℂ := lacunaryMoebius 1 1 b
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (isDiskSchur_lacunaryMoebius 1 le_rfl ⟨by linarith, hb1.le⟩).differentiableOn
  have hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) :=
    mapsTo_ball_lacunaryMoebius 1 le_rfl hb_ioo
  have hf0 : f 0 = 0 := by simp [f]
  have heval := lacunaryMoebius_refined_bohr_eq 1 le_rfl hb_ico hr_ico
  have hlin_sum : Summable fun n : ℕ ↦
      ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ * r ^ (n + 1) := by
    simpa only [Complex.taylorCoeffZero_def] using
      (summable_nat_add_iff 1).mpr (Complex.summable_norm_taylorCoeffZero_mul_pow hf_diff hr_ico)
  have hlin_merge : (∑' n : ℕ,
        ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ * r ^ (n + 1)) =
      ‖iteratedDeriv 1 f 0 / (Nat.factorial 1 : ℂ)‖ * r ^ 1 +
        ∑' s : ℕ, ‖iteratedDeriv ((s + 1) * 1 + 1) f 0 /
          (((s + 1) * 1 + 1).factorial : ℂ)‖ * r ^ ((s + 1) * 1 + 1) := by
    rw [hlin_sum.tsum_eq_zero_add]
    simp only [zero_add, mul_one]
  have hsq_merge : (∑' s : ℕ,
        ‖iteratedDeriv ((s + 1) * 1 + 1) f 0 / (((s + 1) * 1 + 1).factorial : ℂ)‖ ^ 2 *
          r ^ (2 * (s + 1) * 1 + 1)) =
      ∑' n : ℕ, ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ ^ 2 *
        r ^ (2 * (n + 2) - 1) := by
    congr 1 with n
    rw [mul_one, mul_one, show 2 * (n + 2) - 1 = 2 * (n + 1) + 1 by omega]
  have hlhs_eq : (∑' n : ℕ, ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ * r ^ (n + 1)) +
      (1 / (1 + ‖iteratedDeriv 1 f 0 / (Nat.factorial 1 : ℂ)‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ ^ 2 *
          r ^ (2 * (n + 2) - 1)) =
      r * (b + (1 - b ^ 2) * r / (1 - r)) := by
    dsimp only [f] at hlin_merge hsq_merge ⊢
    rw [hlin_merge, ← hsq_merge]
    simpa only [pow_one] using heval
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have h2rb : 2 * r * b = 1 - r := by
    dsimp only [b]
    field_simp [hr_pos.ne']
  have hdiff_gt : 0 < r * (b + (1 - b ^ 2) * r / (1 - r)) - 1 := by
    have hid : r * (b + (1 - b ^ 2) * r / (1 - r)) - 1 =
        ((5 * r - 3) * (1 + r) - (2 * r * b - (1 - r)) ^ 2) / (4 * (1 - r)) := by
      field_simp [h1r.ne']
      ring
    rw [hid, h2rb, sub_self, zero_pow two_ne_zero, sub_zero]
    exact div_pos (mul_pos (by linarith [hr.1]) (by linarith [hr_pos])) (by positivity)
  exact ⟨f, hf_diff, hf_maps, hf0, by linarith [hlhs_eq, hdiff_gt]⟩

end LacunaryExtraction

/-! ### 3. Homogeneous Fréchet Taylor Terms, Polydisk Coordinates, and Balanced Domains -/

section HomogTaylorAndBalanced

/-- Normalized `s`-th homogeneous Fréchet Taylor term
$(s!)^{-1} D^s f(0)(x, \dots, x)$ of a map `f : E → F` between complex normed spaces at `0`. -/
noncomputable def homogTaylorTerm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (s : ℕ) (x : E) : F :=
  (s.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ s f 0 (fun _ ↦ x)

/-- Function-level formula for `homogTaylorTerm`. -/
theorem homogTaylorTerm_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (s : ℕ) :
    homogTaylorTerm f s = fun x : E ↦ (s.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ s f 0 (fun _ ↦ x) :=
  by rfl

@[simp, grind =]
theorem homogTaylorTerm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (s : ℕ) (x : E) :
    homogTaylorTerm f s x = (s.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ s f 0 (fun _ ↦ x) := by rfl

/-- Zeroth homogeneous Fréchet Taylor term `homogTaylorTerm f 0 x = f 0`. -/
theorem homogTaylorTerm_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (x : E) :
    homogTaylorTerm f 0 x = f 0 := by
  simp [homogTaylorTerm_apply]

/-- First homogeneous Fréchet Taylor term `homogTaylorTerm f 1 x = fderiv ℂ f 0 x`. -/
theorem homogTaylorTerm_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (x : E) :
    homogTaylorTerm f 1 x = fderiv ℂ f 0 x := by
  simp [homogTaylorTerm_apply]

/-- At `x = 0`, every positive-degree `homogTaylorTerm f s 0` (`1 ≤ s`) vanishes. -/
theorem homogTaylorTerm_zero_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) {s : ℕ} (hs : 1 ≤ s) :
    homogTaylorTerm f s 0 = 0 := by
  rw [homogTaylorTerm_apply, (iteratedFDeriv ℂ s f 0).map_coord_zero ⟨0, by omega⟩ rfl, smul_zero]

/-- Complex degree-`s` homogeneity of `homogTaylorTerm`:
`homogTaylorTerm f s (c • x) = c ^ s • homogTaylorTerm f s x`. -/
theorem homogTaylorTerm_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (s : ℕ) (c : ℂ) (x : E) :
    homogTaylorTerm f s (c • x) = c ^ s • homogTaylorTerm f s x := by
  rw [homogTaylorTerm_apply, homogTaylorTerm_apply,
    (iteratedFDeriv ℂ s f 0).map_smul_univ (fun _ : Fin s ↦ c) (fun _ ↦ x),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_comm]

/-- Norm scaling `‖homogTaylorTerm f s (c • x)‖ = ‖c‖ ^ s * ‖homogTaylorTerm f s x‖` under
complex scalar multiplication. -/
theorem norm_homogTaylorTerm_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (s : ℕ) (c : ℂ) (x : E) :
    ‖homogTaylorTerm f s (c • x)‖ = ‖c‖ ^ s * ‖homogTaylorTerm f s x‖ := by
  rw [homogTaylorTerm_smul, norm_smul, norm_pow]

/-- Agreement of `homogTaylorTerm` with `Complex.taylorHomogPoly`. -/
theorem homogTaylorTerm_eq_taylorHomogPoly {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (s : ℕ) (x : E) :
    homogTaylorTerm f s x = Complex.taylorHomogPoly f s x := by
  rw [homogTaylorTerm_apply, Complex.taylorHomogPoly_apply]

/-- **One-dimensional slice derivative identity** on any open neighborhood `U` of `0`: if
`f : E → F` is complex differentiable on `U` (`[CompleteSpace F]`), then
`(s!)⁻¹ • iteratedDeriv s (fun ζ : ℂ ↦ f (ζ • y)) 0 = homogTaylorTerm f s y`. -/
theorem inv_factorial_smul_iteratedDeriv_slice_eq_homogTaylorTerm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) {f : E → F}
    (hf : DifferentiableOn ℂ f U) (y : E) (s : ℕ) :
    (s.factorial : ℂ)⁻¹ • iteratedDeriv s (fun ζ : ℂ ↦ f (ζ • y)) 0 = homogTaylorTerm f s y := by
  have hd := hf.iteratedDeriv_comp_smul_eq_iteratedFDeriv hU h0 y s
  simp only [zero_add] at hd
  rw [homogTaylorTerm_apply, hd]

/-- Scalar-valued slice derivative identity: for `f : E → ℂ` holomorphic on an open set `U`
containing `0`, `iteratedDeriv s (fun ζ : ℂ ↦ f (ζ • y)) 0 / s! = homogTaylorTerm f s y`. -/
theorem iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) {f : E → ℂ}
    (hf : DifferentiableOn ℂ f U) (y : E) (s : ℕ) :
    iteratedDeriv s (fun ζ : ℂ ↦ f (ζ • y)) 0 / (s.factorial : ℂ) = homogTaylorTerm f s y := by
  rw [div_eq_inv_mul, ← smul_eq_mul]
  exact inv_factorial_smul_iteratedDeriv_slice_eq_homogTaylorTerm hU h0 hf y s

/-- Convergent homogeneous Taylor expansion along a unit-disk slice: if `f : E → F`
(`[CompleteSpace F]`) is holomorphic on an open set `U` and `ζ • y ∈ U` for all
`ζ ∈ Metric.ball (0 : ℂ) 1`, then `HasSum (fun s ↦ ζ ^ s • homogTaylorTerm f s y) (f (ζ • y))`
for every `ζ ∈ Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_homogTaylorTerm_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : DifferentiableOn ℂ f U) {y : E}
    (hmem : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ • y ∈ U) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun s : ℕ ↦ ζ ^ s • homogTaylorTerm f s y) (f (ζ • y)) := by
  have h0 : (0 : E) ∈ U := by simpa using hmem 0 (mem_ball_self one_pos)
  have hslice_diff : DifferentiableOn ℂ (fun w : ℂ ↦ f (w • y)) (Metric.ball 0 1) :=
    hf.comp (differentiableOn_id.smul_const y) hmem
  refine (Complex.hasSum_taylorSeries_on_ball hslice_diff hζ).congr_fun fun s ↦ ?_
  simp only [sub_zero]
  rw [smul_comm (s.factorial : ℂ)⁻¹ (ζ ^ s),
    inv_factorial_smul_iteratedDeriv_slice_eq_homogTaylorTerm hU h0 hf y s]

/-- Homogeneous Fréchet Taylor term of `x ↦ g (L x)` for a continuous linear functional
`L : E →L[ℂ] ℂ` and `g : ℂ → ℂ` holomorphic on an open neighborhood `V` of `0`. -/
theorem homogTaylorTerm_comp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set ℂ} (hV : IsOpen V) (h0 : (0 : ℂ) ∈ V) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g V)
    (L : E →L[ℂ] ℂ) (s : ℕ) (z : E) :
    homogTaylorTerm (fun x : E ↦ g (L x)) s z =
      (iteratedDeriv s g 0 / (s.factorial : ℂ)) * (L z) ^ s := by
  let U : Set E := L ⁻¹' V
  have hU_open : IsOpen U := hV.preimage L.continuous
  have h0U : (0 : E) ∈ U := by simpa [U] using h0
  have hcomp_diff : DifferentiableOn ℂ (fun x : E ↦ g (L x)) U :=
    hg.comp L.differentiableOn (mapsTo_preimage L V)
  rw [← iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hU_open h0U hcomp_diff z s]
  have hslice : (fun ζ : ℂ ↦ g (L (ζ • z))) = fun ζ : ℂ ↦ g (ζ * L z) := by
    ext ζ; simp [map_smul, smul_eq_mul]
  rw [hslice]
  let φ : ℂ →L[ℂ] ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight (L z)
  have hW : IsOpen (φ ⁻¹' V) := hV.preimage φ.continuous
  have hφ0 : (0 : ℂ) ∈ φ ⁻¹' V := by simpa [φ] using h0
  have hwithin := φ.iteratedFDerivWithin_comp_right (hg.contDiffOn hV) hV.uniqueDiffOn
    hW.uniqueDiffOn hφ0 (le_top : (s : WithTop ℕ∞) ≤ (⊤ : WithTop ℕ∞))
  rw [iteratedFDerivWithin_of_isOpen s hW hφ0,
    iteratedFDerivWithin_of_isOpen s hV (by simpa [φ] using h0)] at hwithin
  have hcomp_φ : (fun ζ : ℂ ↦ g (ζ * L z)) = g ∘ φ := by ext ζ; simp [φ, smul_eq_mul]
  rw [hcomp_φ, iteratedDeriv_eq_iteratedFDeriv, hwithin,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [φ, map_zero, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    one_smul]
  have hfun1 : (fun _ : Fin s ↦ L z) = fun _ : Fin s ↦ L z • (1 : ℂ) := by ext; simp
  rw [hfun1, (iteratedFDeriv ℂ s g 0).map_smul_univ (fun _ : Fin s ↦ L z) (fun _ ↦ (1 : ℂ)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← iteratedDeriv_eq_iteratedFDeriv,
    smul_eq_mul]
  ring

/-- **Polydisk coordinate compatibility**: for `f : E → (Fin n → ℂ)` complex differentiable on an
open neighborhood `U` of `0`, evaluating `homogTaylorTerm f s z` at coordinate `l` equals
`homogTaylorTerm (fun w ↦ f w l) s z`. -/
theorem homogTaylorTerm_pi_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) {f : E → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f U) (s : ℕ) (z : E) (l : Fin n) :
    homogTaylorTerm f s z l = homogTaylorTerm (fun w : E ↦ f w l) s z := by
  have hf_cd : ContDiffAt ℂ s f 0 :=
    ((hf.contDiffOn_of_completeSpace hU).contDiffAt (hU.mem_nhds h0)).of_le le_top
  let πl : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj l
  have hproj := πl.iteratedFDeriv_comp_left hf_cd le_rfl
  have heval := DFunLike.congr_fun hproj (fun _ : Fin s ↦ z)
  simp only [homogTaylorTerm_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simpa [πl, Function.comp_def] using heval.symm

/-- **Polydisk supremum-norm formula** for `homogTaylorTerm`: when `[NeZero n]` and
`f : E → (Fin n → ℂ)` is complex differentiable on an open neighborhood `U` of `0`,
`‖homogTaylorTerm f s z‖ = sup'_{l} ‖homogTaylorTerm (fun w ↦ f w l) s z‖`. -/
theorem norm_homogTaylorTerm_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    [NeZero n] {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) {f : E → (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f U) (s : ℕ) (z : E) :
    ‖homogTaylorTerm f s z‖ =
      Finset.univ.sup' Finset.univ_nonempty fun l : Fin n ↦
        ‖homogTaylorTerm (fun w : E ↦ f w l) s z‖ := by
  rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  have hcoe := Finset.apply_sup'_eq_sup'_comp (s := (Finset.univ : Finset (Fin n)))
    Finset.univ_nonempty (f := fun l : Fin n ↦ ‖homogTaylorTerm f s z l‖₊)
    (g := ((↑) : ℝ≥0 → ℝ)) (fun _ _ ↦ rfl)
  rw [hcoe]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun l _ ↦ ?_
  simp only [Function.comp_apply, coe_nnNorm, homogTaylorTerm_pi_apply hU h0 hf s z l]

/-- Every nonempty `ℂ`-balanced set contains the origin `0`. -/
theorem zero_mem_of_balanced {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {G : Set X}
    (hG_ne : G.Nonempty) (hG_bal : Balanced ℂ G) : (0 : X) ∈ G := by
  obtain ⟨y, hy⟩ := hG_ne
  simpa using hG_bal.smul_mem (a := (0 : ℂ)) (by simp) hy

/-- If `G` is `ℂ`-balanced, `y ∈ G`, and `z ∈ Metric.ball (0 : ℂ) 1`, then `z • y ∈ G`. -/
theorem smul_mem_of_mem_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {G : Set X}
    (hG_bal : Balanced ℂ G) {y : X} (hy : y ∈ G) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z • y ∈ G :=
  hG_bal.smul_mem (mem_ball_zero_iff.mp hz).le hy

private lemma exists_one_add_pos_smul_mem_of_isOpen {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {G : Set X} (hG_open : IsOpen G) {y : X} (hy : y ∈ G) :
    ∃ ε : ℝ, 0 < ε ∧ ((1 + ε : ℝ) : ℂ) • y ∈ G := by
  have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) • y) :=
    Complex.continuous_ofReal.smul continuous_const
  have hnhds : (fun t : ℝ ↦ (t : ℂ) • y) ⁻¹' G ∈ 𝓝 (1 : ℝ) :=
    (hG_open.preimage hcont).mem_nhds (by simpa using hy)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ / 2, half_pos hδ_pos, hδ_sub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
  exact half_lt_self hδ_pos

/-- **Strict `< 1` Cauchy bound on open balanced domains**: if `G ⊆ X` is open and `ℂ`-balanced,
`y ∈ G`, and `f : X → ℂ` is holomorphic on `G` with `Set.MapsTo f G (Metric.ball (0 : ℂ) 1)`, then
`‖homogTaylorTerm f m y‖ < 1` for every `m : ℕ`. -/
theorem norm_homogTaylorTerm_lt_one_of_balanced {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {G : Set X} (hG_open : IsOpen G) (hG_bal : Balanced ℂ G) {y : X}
    (hy : y ∈ G) {f : X → ℂ} (hf : DifferentiableOn ℂ f G)
    (hmaps : Set.MapsTo f G (Metric.ball (0 : ℂ) 1)) (m : ℕ) :
    ‖homogTaylorTerm f m y‖ < 1 := by
  have h0 : (0 : X) ∈ G := zero_mem_of_balanced ⟨y, hy⟩ hG_bal
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [homogTaylorTerm_zero]
    exact mem_ball_zero_iff.mp (hmaps h0)
  · obtain ⟨ε, hε_pos, hy'⟩ := exists_one_add_pos_smul_mem_of_isOpen hG_open hy
    let y' : X := ((1 + ε : ℝ) : ℂ) • y
    let F : ℂ → ℂ := fun ζ ↦ f (ζ • y')
    have hF : Complex.IsDiskSchur F := Complex.isDiskSchur_iff.mpr
      ⟨hf.comp (differentiableOn_id.smul_const y') fun ζ hζ ↦ smul_mem_of_mem_ball hG_bal hy' hζ,
        fun ζ hζ ↦ (mem_ball_zero_iff.mp (hmaps (smul_mem_of_mem_ball hG_bal hy' hζ))).le⟩
    have hle1 : ‖Complex.taylorCoeffZero F m‖ ≤ 1 := hF.norm_taylorCoeffZero_le_one m
    rw [Complex.taylorCoeffZero_def,
      iteratedDeriv_slice_div_factorial_eq_homogTaylorTerm hG_open h0 hf y' m,
      norm_homogTaylorTerm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 + ε)] at hle1
    have hgt1 : 1 < (1 + ε) ^ m := one_lt_pow₀ (by linarith) hm0
    by_contra! hge1
    have : (1 + ε) ^ m ≤ (1 + ε) ^ m * ‖homogTaylorTerm f m y‖ :=
      le_mul_of_one_le_right (pow_nonneg (by linarith) m) hge1
    linarith

/-- **Hahn–Banach interior extremal-ray lemma on nontrivial bounded open balanced domains**:
given a nonempty bounded open `ℂ`-balanced subset `G` of a nontrivial complex normed space `X` and
radii `0 ≤ R < 1` and `R < r₀`, there exist an interior point `y ∈ G`, a scalar `t ∈ (0, 1)` with
`t * r₀ ∈ (R, 1)`, and a continuous linear functional `L : X →L[ℂ] ℂ` mapping `G` into
`Metric.ball (0 : ℂ) 1` such that `L y = (t : ℂ)` (and hence `(r₀ : ℂ) • y ∈ (r₀ : ℂ) • G` with
`L ((r₀ : ℂ) • y) = ((t * r₀ : ℝ) : ℂ)`). -/
theorem exists_mem_balanced_dual_ray {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] {G : Set X} (hG_open : IsOpen G) (hG_ne : G.Nonempty)
    (hG_bdd : Bornology.IsBounded G) (hG_bal : Balanced ℂ G) {R r₀ : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1) (hRr₀ : R < r₀) :
    ∃ (y : X) (t : ℝ) (L : X →L[ℂ] ℂ),
      y ∈ G ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧ t * r₀ ∈ Set.Ioo R 1 ∧
        Set.MapsTo L G (Metric.ball (0 : ℂ) 1) ∧ L y = (t : ℂ) := by
  have h0G : (0 : X) ∈ G := zero_mem_of_balanced hG_ne hG_bal
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hG_bdd
  have hbdd_norm : BddAbove ((fun x : X ↦ ‖x‖) '' G) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hC x hx
  let M : ℝ := sSup ((fun x : X ↦ ‖x‖) '' G)
  have hM_pos : 0 < M := by
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hG_open 0 h0G
    let w : X := ((δ / (2 * ‖v‖) : ℝ) : ℂ) • v
    have hw_norm : ‖w‖ = δ / 2 := by
      simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity :
        0 ≤ δ / (2 * ‖v‖))]
      field_simp [hv_pos.ne']
    have hwG : w ∈ G := hδ_ball (by
      rw [mem_ball_zero_iff, hw_norm]; exact half_lt_self hδ_pos)
    exact (half_pos hδ_pos).trans_le (hw_norm ▸ le_csSup hbdd_norm ⟨w, hwG, rfl⟩)
  have hnorm_lt_M : ∀ x ∈ G, ‖x‖ < M := fun x hx ↦ by
    by_cases hx0 : x = 0
    · simpa [hx0] using hM_pos
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨ε, hε_pos, hx'⟩ := exists_one_add_pos_smul_mem_of_isOpen hG_open hx
      have hle : ‖((1 + ε : ℝ) : ℂ) • x‖ ≤ M := le_csSup hbdd_norm ⟨_, hx', rfl⟩
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hle
      nlinarith
  have hr₀_pos : 0 < r₀ := hR.trans_lt hRr₀
  let r₁ : ℝ := min r₀ 1
  have hRr₁ : R < r₁ := lt_min hRr₀ hR1
  let u : ℝ := (R + r₁) / 2
  have hu_gt : R < u := by dsimp [u]; linarith
  have hu_lt_r₁ : u < r₁ := by dsimp [u]; linarith
  have hu_pos : 0 < u := hR.trans_lt hu_gt
  have hu_lt_one : u < 1 := hu_lt_r₁.trans_le (min_le_right r₀ 1)
  have hu_lt_r₀ : u < r₀ := hu_lt_r₁.trans_le (min_le_left r₀ 1)
  let t : ℝ := u / r₀
  have ht0 : 0 < t := div_pos hu_pos hr₀_pos
  have ht1 : t < 1 := (div_lt_one hr₀_pos).mpr hu_lt_r₀
  have htr₀ : t * r₀ = u := div_mul_cancel₀ u hr₀_pos.ne'
  have htM_lt : t * M < M := by nlinarith
  obtain ⟨_, ⟨y₁, hy₁G, rfl⟩, hy₁_gt⟩ := (lt_csSup_iff hbdd_norm (hG_ne.image _)).mp htM_lt
  have hy₁_pos : 0 < ‖y₁‖ := (mul_pos ht0 hM_pos).trans hy₁_gt
  obtain ⟨Ψ, hΨ_norm, hΨ_y₁⟩ := exists_dual_vector ℂ y₁ hy₁_pos.ne'
  let L : X →L[ℂ] ℂ := ((M⁻¹ : ℝ) : ℂ) • Ψ
  have hL_maps : Set.MapsTo L G (Metric.ball (0 : ℂ) 1) := fun x hx ↦ by
    rw [mem_ball_zero_iff]
    calc ‖L x‖ = M⁻¹ * ‖Ψ x‖ := by
          dsimp only [L]
          rw [smul_apply, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
      _ ≤ M⁻¹ * (‖Ψ‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (Ψ.le_opNorm x) (inv_nonneg.mpr hM_pos.le)
      _ = ‖x‖ / M := by rw [hΨ_norm, one_mul, inv_mul_eq_div]
      _ < 1 := (div_lt_one hM_pos).mpr (hnorm_lt_M x hx)
  let α : ℝ := t * M / ‖y₁‖
  have hα_pos : 0 < α := div_pos (mul_pos ht0 hM_pos) hy₁_pos
  have hα_lt : α < 1 := (div_lt_one hy₁_pos).mpr hy₁_gt
  let y : X := (α : ℂ) • y₁
  have hyG : y ∈ G := hG_bal.smul_mem (by
    rw [Complex.norm_real, Real.norm_of_nonneg hα_pos.le]; exact hα_lt.le) hy₁G
  have hLy : L y = (t : ℂ) := by
    have hreal : α * (M⁻¹ * ‖y₁‖) = t := by
      dsimp only [α]
      field_simp [hM_pos.ne', hy₁_pos.ne']
    have hΨ_val : Ψ y₁ = ((‖y₁‖ : ℝ) : ℂ) := by simpa using hΨ_y₁
    dsimp only [y, L]
    rw [map_smul, smul_apply, hΨ_val, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, hreal]
  exact ⟨y, t, L, hyG, ⟨ht0, ht1⟩, ⟨htr₀.symm ▸ hu_gt, htr₀.symm ▸ hu_lt_one⟩, hL_maps, hLy⟩

end HomogTaylorAndBalanced

end Papers.arxiv_2303_08855
