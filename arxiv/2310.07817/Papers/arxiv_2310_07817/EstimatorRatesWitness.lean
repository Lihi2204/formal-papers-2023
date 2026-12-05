module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satarupa Bhattacharjee, Bing Li, Lingzhou
   Xue, "Nonlinear global Fréchet regression for random objects via weak conditional
   expectation", arXiv:2310.07817, https://arxiv.org/abs/2310.07817, DOI:
   https://doi.org/10.1214/24-aos2457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_07817/README.md.
-/

public import Papers.arxiv_2310_07817.EstimatorRatesIsometry

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Concrete Non-Degenerate Joint Satisfaction Witness for Theorems 7 & 8

This module provides concrete, non-degenerate joint hypothesis-verification witnesses
`exists_theorem8_joint_satisfaction_witness` and
`exists_theorem8_isometry_joint_satisfaction_witness`
for the consistency and convergence-rate theorems (Theorems 7 and 8, `\label{thm:probConv}` and
`\label{thm:rate}`, `draft3.tex` lines 773–792) of Bhattacharjee, Li, and Xue,
*Nonlinear global Fréchet regression for random objects via weak conditional expectation*.

Specifically, on an i.i.d. Rademacher sequence $\omega : \mathbb{N} \to \mathbb{R}$, infinite-
dimensional predictor space $\Omega_X = \ell^2(\mathbb{N}, \mathbb{R})$ equipped with its linear
reproducing kernel $\kappa_X(x_1, x_2) = \langle x_1, x_2 \rangle_{\ell^2}$, compact metric response
space $\Omega_Y = [-1, 1]$ with $X_i(\omega) = \omega_i e_0$ and $Y_i(\omega) = \frac{1}{2}\omega_i$
(non-constant two-point law on $\{-1/2, 1/2\}$), $\beta = 1$, $\epsilon_n = (n + 1)^{-1/4}$, and
evaluation point $x_0 = e_0 \in \ell^2(\mathbb{N}, \mathbb{R})$ with unique population weak
conditional Fréchet mean $f_\oplus(x_0) = 1/2 \in \Omega_Y$:

* every regularity hypothesis of Theorems 7 & 8 (`iIndepFun`, `IdentDistrib`, fourth-moment kernel
  integrability, `HasFiniteDudleyEntropy Ω_Y`, `HasBoundedLocalDudleyEntropy f_x`,
  `IsLipschitzMercerSourceSmooth`, `IsWellSeparatedMinimizer`, `HasLocalCurvature ... 2`, and
  `Tendsto (tikhonovRate 1 ε) atTop (𝓝 0)`) and of the unconditional Hilbert-isometric theorem
  (`empFrechetEstimator_rate_linear_isometry_isTight` for `ρ = Subtype.val : [-1, 1] → ℝ`) holds
  **jointly**; and
* every empirical Tikhonov weak conditional Fréchet estimator sequence $\hat{f}_n(x_0)$ (constructed
  explicitly on compact $\Omega_Y$) converges in probability to $f_\oplus(x_0)$ (`TendstoInMeasure`)
  and achieves the linear $O_P(\alpha_n) = O_P(n^{-1/4})$ rate (`IsTightFamily`).

## Main declarations

* `exists_theorem8_joint_satisfaction_witness`
* `exists_theorem8_isometry_joint_satisfaction_witness`

## Source correspondence

In `draft3.tex`:
* Section 5.2 Theorems 7 & 8 (`\label{thm:probConv}`, lines 773–792) and
  Appendix A (`\label{ass:exists}`–`\label{ass:curv}`, lines 1153–1175):
  `exists_theorem8_joint_satisfaction_witness`,
  `exists_theorem8_isometry_joint_satisfaction_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2310_07817

/-! ### 1. Covering-Number and Local Dudley Entropy Helpers on `[-1, 1]` -/

section EntropyHelpers

private lemma coveringNumber_ne_top_of_tb {T : Type*} [PseudoMetricSpace T] {S : Set T}
    (hS : TotallyBounded S) {r : ℝ≥0} (hr : 0 < r) : Metric.coveringNumber r S ≠ ⊤ := by
  obtain ⟨N, hNS, hN_fin, hN_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hr.ne' hS
  exact ((hN_cov.coveringNumber_le_encard hNS).trans_lt (Set.encard_lt_top_iff.mpr hN_fin)).ne

private lemma coveringNumber_subset_Icc_neg_one_one {S : Set (Set.Icc (-1 : ℝ) 1)} {D : ℝ}
    (hD : 0 < D) {t₀ : Set.Icc (-1 : ℝ) 1} (hdiam : ∀ t ∈ S, dist t t₀ ≤ D)
    {u : ℝ} (hu : 0 < u) (huD : u ≤ D) :
    ((Metric.coveringNumber (Real.toNNReal u) S).toNat : ℝ) ≤ 6 * D / u := by
  by_cases hS : S.Nonempty
  · let N : ℕ := ⌈D / u⌉₊
    have hN_pos : 0 < N := Nat.ceil_pos.mpr (div_pos hD hu)
    let lo : ℝ := max (-1) ((t₀ : ℝ) - D)
    let hi : ℝ := min 1 ((t₀ : ℝ) + D)
    have hlo_ge : -1 ≤ lo := le_max_left _ _
    have hhi_le : hi ≤ 1 := min_le_left _ _
    obtain ⟨s₀, hs₀⟩ := hS
    have hs₀_lo : lo ≤ (s₀ : ℝ) := max_le s₀.2.1 (by
      have hd : |(s₀ : ℝ) - (t₀ : ℝ)| ≤ D := hdiam s₀ hs₀
      linarith [(abs_le.mp hd).1])
    have hs₀_hi : (s₀ : ℝ) ≤ hi := le_min s₀.2.2 (by
      have hd : |(s₀ : ℝ) - (t₀ : ℝ)| ≤ D := hdiam s₀ hs₀
      linarith [(abs_le.mp hd).2])
    have hlo_le_hi : lo ≤ hi := hs₀_lo.trans hs₀_hi
    have hspan : hi - lo ≤ 2 * D := by
      have h1 : lo ≥ (t₀ : ℝ) - D := le_max_right _ _
      have h2 : hi ≤ (t₀ : ℝ) + D := min_le_right _ _
      linarith
    -- Use `M_grid = 2 * N` grid points of step `u` so `M_grid * u ≥ 2 * D ≥ hi - lo`:
    let M_grid : ℕ := 2 * N
    have hM_pos : 1 ≤ M_grid := by omega
    let pt_real : Fin M_grid → ℝ := fun k ↦ min hi (lo + (2 * (k : ℝ) + 1) * (u / 2))
    have hpt_in : ∀ k : Fin M_grid, pt_real k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦
      ⟨le_min (hlo_ge.trans hlo_le_hi) (hlo_ge.trans (le_add_of_nonneg_right (by positivity))),
        (min_le_left _ _).trans hhi_le⟩
    let pt : Fin M_grid → Set.Icc (-1 : ℝ) 1 := fun k ↦ ⟨pt_real k, hpt_in k⟩
    -- Note: `coveringNumber r S ≤ coveringNumber r (Icc lo hi)` is not directly needed if we pick
    -- a subset `C ⊆ S`! Wait: `coveringNumber_le_encard` requires `C ⊆ S`!
    -- How do we get `C ⊆ S`? Every interval cell `[lo + k*u, lo + (k+1)*u]` of length `u` that
    -- intersects `S` contains a point `c_k ∈ S`, and any other `x ∈ S` in that cell is within `u`
    -- of `c_k`! Even simpler: define `cell (x : S) : Fin M_grid`, pick one representative in `S`
    -- for each nonempty fiber `cell ⁻¹' {k}`!
    let cell : S → Fin M_grid := fun x ↦
      let k0 : ℕ := min (M_grid - 1) ⌊(((x : Set.Icc (-1 : ℝ) 1) : ℝ) - lo) / u⌋₊
      ⟨k0, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos zero_lt_one)⟩
    have hcell_dist : ∀ x y : S, cell x = cell y → dist (x : Set.Icc (-1 : ℝ) 1) y ≤ u := by
      intro x y hxy
      have hx_lo : lo ≤ ((x : Set.Icc (-1 : ℝ) 1) : ℝ) := max_le x.1.2.1 (by
        have hd : |((x : Set.Icc (-1 : ℝ) 1) : ℝ) - (t₀ : ℝ)| ≤ D := hdiam x.1 x.2
        linarith [(abs_le.mp hd).1])
      have hx_hi : ((x : Set.Icc (-1 : ℝ) 1) : ℝ) ≤ hi := le_min x.1.2.2 (by
        have hd : |((x : Set.Icc (-1 : ℝ) 1) : ℝ) - (t₀ : ℝ)| ≤ D := hdiam x.1 x.2
        linarith [(abs_le.mp hd).2])
      have hy_lo : lo ≤ ((y : Set.Icc (-1 : ℝ) 1) : ℝ) := max_le y.1.2.1 (by
        have hd : |((y : Set.Icc (-1 : ℝ) 1) : ℝ) - (t₀ : ℝ)| ≤ D := hdiam y.1 y.2
        linarith [(abs_le.mp hd).1])
      have hy_hi : ((y : Set.Icc (-1 : ℝ) 1) : ℝ) ≤ hi := le_min y.1.2.2 (by
        have hd : |((y : Set.Icc (-1 : ℝ) 1) : ℝ) - (t₀ : ℝ)| ≤ D := hdiam y.1 y.2
        linarith [(abs_le.mp hd).2])
      have hNu : D ≤ (N : ℝ) * u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
      have hMu : 2 * D ≤ (M_grid : ℝ) * u := by
        have hcast : (M_grid : ℝ) = 2 * (N : ℝ) := by simp [M_grid]
        rw [hcast]; linarith
      let kx : ℕ := ⌊(((x : Set.Icc (-1 : ℝ) 1) : ℝ) - lo) / u⌋₊
      let ky : ℕ := ⌊(((y : Set.Icc (-1 : ℝ) 1) : ℝ) - lo) / u⌋₊
      have hkx_lo : (kx : ℝ) * u ≤ ((x : Set.Icc (-1 : ℝ) 1) : ℝ) - lo :=
        (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx_lo) hu.le))
      have hkx_hi : ((x : Set.Icc (-1 : ℝ) 1) : ℝ) - lo ≤ ((kx : ℝ) + 1) * u :=
        ((div_lt_iff₀ hu).mp (Nat.lt_floor_add_one _)).le
      have hky_lo : (ky : ℝ) * u ≤ ((y : Set.Icc (-1 : ℝ) 1) : ℝ) - lo :=
        (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hy_lo) hu.le))
      have hky_hi : ((y : Set.Icc (-1 : ℝ) 1) : ℝ) - lo ≤ ((ky : ℝ) + 1) * u :=
        ((div_lt_iff₀ hu).mp (Nat.lt_floor_add_one _)).le
      have hcell_val : min (M_grid - 1) kx = min (M_grid - 1) ky := congrArg Fin.val hxy
      -- Both `((x : ℝ) - lo)` and `((y : ℝ) - lo)` lie in `[k0 * u, (k0 + 1) * u]`!
      let k0 : ℕ := min (M_grid - 1) kx
      have hk0_M : ((M_grid - 1 : ℕ) : ℝ) = (M_grid : ℝ) - 1 := by
        simpa only [Nat.cast_one] using Nat.cast_sub hM_pos
      have hx_in : (k0 : ℝ) * u ≤ ((x : Set.Icc (-1 : ℝ) 1) : ℝ) - lo ∧
          ((x : Set.Icc (-1 : ℝ) 1) : ℝ) - lo ≤ ((k0 : ℝ) + 1) * u := by
        by_cases hle : kx ≤ M_grid - 1
        · have hk0_eq : k0 = kx := min_eq_right hle
          rw [hk0_eq]; exact ⟨hkx_lo, hkx_hi⟩
        · have hk0_eq : k0 = M_grid - 1 := min_eq_left (le_of_not_ge hle)
          have hge : (M_grid : ℝ) ≤ (kx : ℝ) := by exact_mod_cast (by omega : M_grid ≤ kx)
          rw [hk0_eq, hk0_M]
          refine ⟨?_, ?_⟩
          · have h1 : ((M_grid : ℝ) - 1) * u ≤ (kx : ℝ) * u :=
              mul_le_mul_of_nonneg_right (by linarith) hu.le
            exact h1.trans hkx_lo
          · linarith
      have hy_in : (k0 : ℝ) * u ≤ ((y : Set.Icc (-1 : ℝ) 1) : ℝ) - lo ∧
          ((y : Set.Icc (-1 : ℝ) 1) : ℝ) - lo ≤ ((k0 : ℝ) + 1) * u := by
        by_cases hle : ky ≤ M_grid - 1
        · have hk0_eq : k0 = ky := hcell_val.trans (min_eq_right hle)
          rw [hk0_eq]; exact ⟨hky_lo, hky_hi⟩
        · have hk0_eq : k0 = M_grid - 1 := hcell_val.trans (min_eq_left (le_of_not_ge hle))
          have hge : (M_grid : ℝ) ≤ (ky : ℝ) := by exact_mod_cast (by omega : M_grid ≤ ky)
          rw [hk0_eq, hk0_M]
          refine ⟨?_, ?_⟩
          · have h1 : ((M_grid : ℝ) - 1) * u ≤ (ky : ℝ) * u :=
              mul_le_mul_of_nonneg_right (by linarith) hu.le
            exact h1.trans hky_lo
          · linarith
      change |((x : Set.Icc (-1 : ℝ) 1) : ℝ) - ((y : Set.Icc (-1 : ℝ) 1) : ℝ)| ≤ u
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    classical
    let rep : Fin M_grid → Set.Icc (-1 : ℝ) 1 := fun k ↦
      if h : ∃ x : S, cell x = k then (Classical.choose h).1 else s₀
    have hrep_sub : Set.range rep ⊆ S := by
      rintro _ ⟨k, rfl⟩
      dsimp only [rep]
      split_ifs with h
      · exact (Classical.choose h).2
      · exact hs₀
    have hcov : Metric.IsCover (Real.toNNReal u) S (Set.range rep) := by
      intro x hx
      let xs : S := ⟨x, hx⟩
      have hex : ∃ z : S, cell z = cell xs := ⟨xs, rfl⟩
      refine ⟨rep (cell xs), ⟨cell xs, rfl⟩, ?_⟩
      have hrep_eq : rep (cell xs) = (Classical.choose hex).1 := by
        dsimp only [rep]; rw [dite_eq_left_of_eq_true (eq_true hex)]
      rw [hrep_eq]
      change edist x (Classical.choose hex).1 ≤ (Real.toNNReal u : ℝ≥0∞)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal u hu.le]
      exact ENNReal.ofReal_le_ofReal (hcell_dist xs (Classical.choose hex)
        (Classical.choose_spec hex).symm)
    have hcov_le : Metric.coveringNumber (Real.toNNReal u) S ≤ (M_grid : ℕ∞) := by
      refine (hcov.coveringNumber_le_encard hrep_sub).trans ?_
      have hfin : (Set.range rep).encard ≤ (Finset.univ.image rep : Set _).encard :=
        Set.encard_le_encard fun _ ⟨k, hk⟩ ↦
          hk ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem rep (Finset.mem_univ k))
      refine hfin.trans ?_; rw [Set.encard_coe_eq_coe_finsetCard]
      exact Nat.cast_le.mpr (Finset.card_image_le.trans_eq (by simp))
    have htoNat : (Metric.coveringNumber (Real.toNNReal u) S).toNat ≤ M_grid :=
      Nat.cast_le.mp ((ENat.natCast_toNat (hcov_le.trans_lt (ENat.natCast_lt_top M_grid)).ne).symm ▸
        hcov_le)
    have hM_le : (M_grid : ℝ) ≤ 6 * D / u := by
      have hcast : (M_grid : ℝ) = 2 * (N : ℝ) := by simp [M_grid]
      rw [hcast]
      have hN_lt : (N : ℝ) ≤ D / u + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h1 : 2 * (N : ℝ) ≤ 2 * (D / u + 1) := by linarith
      refine h1.trans ?_
      rw [div_add_one hu.ne', ← mul_div_assoc, div_le_div_iff₀ hu hu]
      nlinarith
    exact (Nat.cast_le.mpr htoNat).trans hM_le
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Metric.coveringNumber_empty, ENat.toNat_zero,
      Nat.cast_zero]
    positivity

private lemma hasFiniteDudleyEntropy_Icc_neg_one_one :
    HasFiniteDudleyEntropy (Set.Icc (-1 : ℝ) 1) := by
  rw [hasFiniteDudleyEntropy_def]
  have : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have htb : TotallyBounded (Set.univ : Set (Set.Icc (-1 : ℝ) 1)) := isCompact_univ.totallyBounded
  refine ⟨htb, ?_⟩
  let z₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  have hdiam : ∀ t ∈ (Set.univ : Set (Set.Icc (-1 : ℝ) 1)), dist t z₀ ≤ 2 := fun t _ ↦ by
    change |(t : ℝ) - 0| ≤ 2
    rw [sub_zero]
    exact abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hdom_int : IntegrableOn (fun ε : ℝ ↦ √(12 * ε⁻¹)) (Set.Ioc 0 1) volume := by
    have hr : IntegrableOn (fun ε : ℝ ↦ ε ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine IntegrableOn.congr_fun (hr.const_mul √12) (fun ε (hε : ε ∈ Set.Ioc 0 1) ↦ ?_)
      measurableSet_Ioc
    rw [Real.sqrt_mul (by norm_num)]; congr 1
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hε.1.le, ← Real.rpow_neg hε.1.le]
  have hmeas : AEStronglyMeasurable
      (ProbabilityTheory.shiftedMetricEntropyIntegrand (Set.univ : Set (Set.Icc (-1 : ℝ) 1)))
      (volume.restrict (Set.Ioc 0 1)) :=
    ProbabilityTheory.aestronglyMeasurable_shiftedMetricEntropyIntegrand_Ioc htb le_rfl
  refine hdom_int.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun ε hε ↦ ?_
  rw [ProbabilityTheory.shiftedMetricEntropyIntegrand_def, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hε_pos : 0 < ε := hε.1
  have hcov_bd := coveringNumber_subset_Icc_neg_one_one (by norm_num : (0 : ℝ) < 2) hdiam hε_pos
    (hε.2.trans (by norm_num))
  have hfin := coveringNumber_ne_top_of_tb htb (Real.toNNReal_pos.mpr hε_pos)
  have hpos_cov : 0 < ((Metric.coveringNumber (Real.toNNReal ε)
      (Set.univ : Set (Set.Icc (-1 : ℝ) 1))).toNat : ℝ) := by
    refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    have hc0 : Metric.coveringNumber (Real.toNNReal ε)
        (Set.univ : Set (Set.Icc (-1 : ℝ) 1)) = 0 := by
      simpa [h0] using (ENat.natCast_toNat hfin).symm
    exact (Metric.coveringNumber_pos_iff.mpr ⟨z₀, Set.mem_univ _⟩).ne' hc0
  have hlog1 := Real.log_le_log hpos_cov hcov_bd
  have hlog2 : Real.log (6 * 2 / ε) ≤ 12 * ε⁻¹ - 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 12 * ε⁻¹)
    rwa [show 6 * 2 / ε = 12 * ε⁻¹ by ring]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma hasBoundedLocalDudleyEntropy_Icc_neg_one_one (y₀ : Set.Icc (-1 : ℝ) 1) :
    HasBoundedLocalDudleyEntropy y₀ := by
  rw [hasBoundedLocalDudleyEntropy_iff_metricEntropyIntegral]
  have : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have htb_univ : TotallyBounded (Set.univ : Set (Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ.totallyBounded
  have hr : IntegrableOn (fun ε : ℝ ↦ ε ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hdom_int : IntegrableOn (fun ε : ℝ ↦ √(6 * ε⁻¹)) (Set.Ioc 0 1) volume := by
    refine IntegrableOn.congr_fun (hr.const_mul √6) (fun ε (hε : ε ∈ Set.Ioc 0 1) ↦ ?_)
      measurableSet_Ioc
    rw [Real.sqrt_mul (by norm_num)]; congr 1
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hε.1.le, ← Real.rpow_neg hε.1.le]
  let C_loc : ℝ := ∫ ε in Set.Ioc (0 : ℝ) 1, √(6 * ε⁻¹)
  have hC_nn : 0 ≤ C_loc := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _
  refine ⟨1, zero_lt_one, C_loc, hC_nn, fun δ hδ _ ↦ ?_⟩
  have htb : TotallyBounded (Metric.ball y₀ δ) := htb_univ.subset (Set.subset_univ _)
  have hmeas_δ : AEStronglyMeasurable
      (ProbabilityTheory.shiftedMetricEntropyIntegrand (Metric.ball y₀ δ))
      (volume.restrict (Set.Ioc 0 δ)) :=
    ProbabilityTheory.aestronglyMeasurable_shiftedMetricEntropyIntegrand_Ioc htb le_rfl
  have hpt : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ProbabilityTheory.shiftedMetricEntropyIntegrand (Metric.ball y₀ δ) (δ * ε) ≤
        √(6 * ε⁻¹) := by
    intro ε hε
    rw [ProbabilityTheory.shiftedMetricEntropyIntegrand_def]
    have hε_pos : 0 < ε := hε.1
    have hδε_pos : 0 < δ * ε := mul_pos hδ hε_pos
    have hcov_bd := coveringNumber_subset_Icc_neg_one_one (S := Metric.ball y₀ δ) hδ
      (t₀ := y₀) (fun t ht ↦ (Metric.mem_ball.mp ht).le) hδε_pos
      (mul_le_of_le_one_right hδ.le hε.2)
    have hfin := coveringNumber_ne_top_of_tb htb (Real.toNNReal_pos.mpr hδε_pos)
    have hpos_cov : 0 < ((Metric.coveringNumber (Real.toNNReal (δ * ε))
        (Metric.ball y₀ δ)).toNat : ℝ) := by
      refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ ?_)
      have hc0 : Metric.coveringNumber (Real.toNNReal (δ * ε)) (Metric.ball y₀ δ) = 0 := by
        simpa [h0] using (ENat.natCast_toNat hfin).symm
      exact (Metric.coveringNumber_pos_iff.mpr ⟨y₀, Metric.mem_ball_self hδ⟩).ne' hc0
    have hratio : 6 * δ / (δ * ε) = 6 * ε⁻¹ := by field_simp [hδ.ne']
    have hlog1 := (Real.log_le_log hpos_cov hcov_bd).trans_eq (congrArg Real.log hratio)
    have hlog2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 6 * ε⁻¹)
    exact Real.sqrt_le_sqrt (by linarith)
  have hdom_δ : IntegrableOn (fun u : ℝ ↦ √(6 * δ * u⁻¹)) (Set.Ioc 0 δ) volume := by
    have hr_δ : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 δ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine IntegrableOn.congr_fun (hr_δ.const_mul √(6 * δ)) (fun u (hu : u ∈ Set.Ioc 0 δ) ↦ ?_)
      measurableSet_Ioc
    rw [Real.sqrt_mul (by positivity) u⁻¹]; congr 1
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hu.1.le, ← Real.rpow_neg hu.1.le]
  have hint_δ : IntegrableOn (ProbabilityTheory.shiftedMetricEntropyIntegrand (Metric.ball y₀ δ))
      (Set.Ioc 0 δ) volume := by
    refine hdom_δ.mono' hmeas_δ ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun u hu ↦ ?_
    rw [Real.norm_of_nonneg (ProbabilityTheory.shiftedMetricEntropyIntegrand_nonneg _ _)]
    have hε : u / δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hu.1 hδ, (div_le_one hδ).mpr hu.2⟩
    have h1 := hpt (u / δ) hε
    rw [mul_div_cancel₀ _ hδ.ne', inv_div, show 6 * (δ / u) = 6 * δ * u⁻¹ by ring] at h1
    exact h1
  have hint_1 : IntegrableOn
      (fun ε : ℝ ↦ ProbabilityTheory.shiftedMetricEntropyIntegrand (Metric.ball y₀ δ) (δ * ε))
      (Set.Ioc 0 1) volume :=
    (ProbabilityTheory.integrableOn_shiftedMetricEntropyIntegrand_mul_left_iff hδ _).mpr hint_δ
  refine ⟨htb, hint_δ, ?_⟩
  rw [ProbabilityTheory.metricEntropyIntegral_eq_mul_integral_rescale hδ.le]
  exact (mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hint_1 hdom_int measurableSet_Ioc hpt) hδ.le).trans_eq (mul_comm _ _)

end EntropyHelpers

/-! ### 2. Linear-Kernel Equivalence on `ℓ²(ℕ, ℝ)` and Concrete Joint Satisfaction Witness -/

section JointWitness

private def l2LinearKernelEquiv (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [CompleteSpace M] [RKHS ℝ M (lp (fun _ : ℕ ↦ ℝ) 2) ℝ]
    (hk : ∀ x y : lp (fun _ : ℕ ↦ ℝ) 2, RKHS.kernel M x y 1 = ⟪x, y⟫_ℝ) :
    M ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := by
  let L_ker : lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] M :=
    { toFun := fun x ↦ RKHS.kerFun M x 1
      map_add' := fun x y ↦ RKHS.ext fun z ↦ by
        rw [RKHS.coe_add, Pi.add_apply, RKHS.kerFun_apply, RKHS.kerFun_apply, RKHS.kerFun_apply,
          hk, hk, hk, inner_add_right]
      map_smul' := fun c x ↦ RKHS.ext fun z ↦ by
        rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, RKHS.kerFun_apply,
          RKHS.kerFun_apply, hk, hk, real_inner_smul_right]
      norm_map' := fun x ↦ by
        have hsq : ‖RKHS.kerFun M x 1‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [RKHS.norm_sq_kerFun_one, hk, real_inner_self_eq_norm_sq]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hsurj : Function.Surjective L_ker := by
    have hclosed : IsClosed (Set.range L_ker) :=
      L_ker.isometry.isUniformInducing.isComplete_range.isClosed
    rw [← Set.range_eq_univ]
    have hsub_eq : (LinearMap.range L_ker.toLinearMap).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro f hfortho
      refine RKHS.ext fun x ↦ ?_
      rw [RKHS.coe_zero, Pi.zero_apply, ← RKHS.inner_kerFun_one_real M f x, real_inner_comm]
      exact (Submodule.mem_orthogonal _ f).mp hfortho (L_ker x) ⟨x, rfl⟩
    have h1 : (Set.range L_ker) = ((LinearMap.range L_ker.toLinearMap : Submodule ℝ M) : Set M) :=
      rfl
    have h2 := congrArg (SetLike.coe : Submodule ℝ M → Set M) hsub_eq
    rw [Submodule.topologicalClosure_coe, ← h1, hclosed.closure_eq, Submodule.top_coe] at h2
    exact h2
  exact (LinearIsometryEquiv.ofSurjective L_ker hsurj).symm

private abbrev RadΩX : Type := lp (fun _ : ℕ ↦ ℝ) 2
private abbrev RadΩY : Type := Set.Icc (-1 : ℝ) 1
private abbrev radmX : MeasurableSpace RadΩX := borel RadΩX
private abbrev radP : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

private structure RademacherWitness (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [CompleteSpace M] [RKHS ℝ M RadΩX ℝ] where
  bmX : @BorelSpace RadΩX _ radmX
  X_seq : ℕ → (ℕ → ℝ) → RadΩX
  Y_seq : ℕ → (ℕ → ℝ) → RadΩY
  X_0 : (ℕ → ℝ) → RadΩX
  Y_0 : (ℕ → ℝ) → RadΩY
  hker_meas : @StronglyMeasurable RadΩX M _ radmX (fun x : RadΩX ↦ RKHS.kerFun M x 1)
  hself : IsSelfAdjoint (RKHS.centeredCovOp M X_0 radP)
  hran : ∀ y : RadΩY,
    LinearMap.range (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) radP :
        ℝ →ₗ[ℝ] M) ≤
      LinearMap.range (RKHS.centeredCovOp M X_0 radP : M →ₗ[ℝ] M)
  b : HilbertBasis ℕ ℝ M
  lam : ℕ → ℝ
  r : RadΩY → M
  ε : ℕ → ℝ
  hε : ∀ n : ℕ, 0 < ε n
  x_0 : RadΩX
  f_x : RadΩY
  f_hat : ℕ → (ℕ → ℝ) → RadΩY
  R_XY : ℝ →L[ℝ] M
  hx0_ne : x_0 ≠ 0
  hlam0_pos : 0 < lam 0
  hnondeg_Y : ∀ y : RadΩY, radP {ω | Y_0 ω = y} < 1
  hXY_indep : @iIndepFun (ℕ → ℝ) ℕ _ (fun _ ↦ RadΩX × RadΩY)
    (fun _ ↦ @Prod.instMeasurableSpace RadΩX RadΩY radmX _)
    (fun i ω ↦ (X_seq i ω, Y_seq i ω)) radP
  hXY_ident : ∀ i : ℕ, @IdentDistrib (ℕ → ℝ) (ℕ → ℝ) (RadΩX × RadΩY) _ _
    (@Prod.instMeasurableSpace RadΩX RadΩY radmX _)
    (fun ω ↦ (X_seq i ω, Y_seq i ω)) (fun ω ↦ (X_0 ω, Y_0 ω)) radP radP
  hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) radP
  hdud : HasFiniteDudleyEntropy RadΩY
  hloc_ent : HasBoundedLocalDudleyEntropy f_x
  hlip : IsLipschitzMercerSourceSmooth M X_0 Y_0 radP b lam r 1 f_x
  hα_tend : Tendsto (tikhonovRate 1 ε) atTop (𝓝 0)
  hf_x_mean : IsWeakCondFrechetMeanAt M X_0 Y_0 radP hself hran x_0 f_x
  hsep : IsWellSeparatedMinimizer (weakFrechetObj M X_0 Y_0 radP hself hran x_0) f_x
  hcurv : HasLocalCurvature (weakFrechetObj M X_0 Y_0 radP hself hran x_0) f_x 2
  hf_min : ∀ n : ℕ, ∀ᵐ ω ∂radP,
    IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
      (fun i : Fin n ↦ Y_seq i ω) (hε n) x_0) Set.univ (f_hat n ω)
  hcons : TendstoInMeasure radP f_hat atTop (fun _ ↦ f_x)
  hrate : IsTightFamily radP atTop (fun (n : ℕ) ω ↦
    (tikhonovRate 1 ε n)⁻¹ * dist (f_hat n ω) f_x)
  hY4 : MemLp (fun ω ↦ (Y_0 ω : ℝ)) 4 radP
  hR_sol : ∀ α : ℝ, RKHS.centeredCovOp M X_0 radP (R_XY α) =
    RKHS.centeredCrossCovOp M X_0 (fun ω ↦ (Y_0 ω : ℝ)) radP α
  hR_mem : ∀ α : ℝ, R_XY α ∈
    (LinearMap.range (RKHS.centeredCovOp M X_0 radP : M →ₗ[ℝ] M)).topologicalClosure
  hconv_ρ : Convex ℝ (Set.range (Subtype.val : RadΩY → ℝ))
  hρ_smooth : ∀ (j : ℕ) (α : ℝ),
    |⟪b j, RKHS.centeredCrossCovOp M X_0 (fun ω ↦ (Y_0 ω : ℝ)) radP α⟫_ℝ| ≤
      (1 / 2 : ℝ) * ‖α‖ * lam j ^ ((2 : ℝ) + 1)
  hrate_iso : IsTightFamily radP atTop (fun (n : ℕ) ω ↦
    (tikhonovRate 1 ε n)⁻¹ * dist (f_hat n ω) f_x)

private def rademacherWitness
    (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M (lp (fun _ : ℕ ↦ ℝ) 2) ℝ]
    (hk : ∀ x y : lp (fun _ : ℕ ↦ ℝ) 2, RKHS.kernel M x y 1 = ⟪x, y⟫_ℝ) :
    RademacherWitness M := by
  let Ω_X := lp (fun _ : ℕ ↦ ℝ) 2
  let Ω_Y := Set.Icc (-1 : ℝ) 1
  let mX : MeasurableSpace Ω_X := borel Ω_X
  have bmX : BorelSpace Ω_X := ⟨rfl⟩
  let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let T : M ≃ₗᵢ[ℝ] Ω_X := l2LinearKernelEquiv M hk
  have hT_symm : ∀ x : Ω_X, T.symm x = RKHS.kerFun M x 1 := fun x ↦ by
    dsimp only [T, l2LinearKernelEquiv]
    rw [LinearIsometryEquiv.symm_symm]
    rfl
  let b : HilbertBasis ℕ ℝ M := HilbertBasis.ofRepr T
  have hb_eq : ∀ j : ℕ, b j = RKHS.kerFun M (lp.single 2 j (1 : ℝ)) 1 := fun j ↦ by
    rw [← b.repr_symm_single j]
    exact hT_symm _
  let e₀ : Ω_X := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  let embedX : ℝ → Ω_X := fun s ↦ s • e₀
  let embedY : ℝ → Ω_Y := fun s ↦ ⟨max (-1) (min 1 (s / 2)),
    le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hemX_cont : Continuous embedX := continuous_id.smul continuous_const
  have hemY_cont : Continuous embedY :=
    (continuous_const.max (continuous_const.min (continuous_id.div_const 2))).subtype_mk _
  let pairMap : ℝ → Ω_X × Ω_Y := fun s ↦ (embedX s, embedY s)
  have hpair_m : Measurable pairMap := hemX_cont.measurable.prodMk hemY_cont.measurable
  let X_seq : ℕ → (ℕ → ℝ) → Ω_X := fun i ω ↦ embedX (ω i)
  let Y_seq : ℕ → (ℕ → ℝ) → Ω_Y := fun i ω ↦ embedY (ω i)
  let X_0 : (ℕ → ℝ) → Ω_X := X_seq 0
  let Y_0 : (ℕ → ℝ) → Ω_Y := Y_seq 0
  have hcoord_indep : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hcoord_map : ∀ i : ℕ, P.map (fun ω : ℕ → ℝ ↦ ω i) = ν := fun i ↦
    (measurePreserving_eval_infinitePi _ i).map_eq
  have hXY_indep : iIndepFun (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P :=
    hcoord_indep.comp (fun _ ↦ pairMap) (fun _ ↦ hpair_m)
  have hXY_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ (X_seq i ω, Y_seq i ω))
      (fun ω ↦ (X_0 ω, Y_0 ω)) P P := fun i ↦
    { aemeasurable_fst := (hpair_m.comp (measurable_pi_apply i)).aemeasurable
      aemeasurable_snd := (hpair_m.comp (measurable_pi_apply 0)).aemeasurable
      map_eq := by
        change P.map (pairMap ∘ fun ω ↦ ω i) = P.map (pairMap ∘ fun ω ↦ ω 0)
        rw [← Measure.map_map hpair_m (measurable_pi_apply i),
          ← Measure.map_map hpair_m (measurable_pi_apply 0), hcoord_map i, hcoord_map 0] }
  have : TopologicalSpace.SeparableSpace Ω_X :=
    lp.separableSpace (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num)
  have : SecondCountableTopology Ω_X := UniformSpace.secondCountable_of_separable Ω_X
  have : TopologicalSpace.SeparableSpace M :=
    T.symm.surjective.denseRange.separableSpace T.symm.continuous
  have : SecondCountableTopology M := UniformSpace.secondCountable_of_separable M
  have hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1) := by
    have heq : (fun x : Ω_X ↦ RKHS.kerFun M x 1) = T.symm := funext fun x ↦ (hT_symm x).symm
    rw [heq]; exact T.symm.continuous.stronglyMeasurable
  have hω0_rad : ∀ᵐ ω ∂P, ω 0 = 1 ∨ ω 0 = -1 := by
    have hid_rad : ∀ᵐ s ∂ν, s = 1 ∨ s = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
    exact hmp.quasiMeasurePreserving.ae hid_rad
  have hω0_int_zero : ∫ ω, ω 0 ∂P = 0 := by
    have h := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
      (f := fun x : ℝ ↦ x) continuous_id.aestronglyMeasurable
    rw [hcoord_map 0] at h
    dsimp only [ν] at h
    rw [TauCeti.Probability.integral_id_rademacherMeasure] at h
    exact h.symm
  have hω0_sq_ae : ∀ᵐ ω ∂P, (ω 0) ^ 2 = 1 := by
    filter_upwards [hω0_rad] with ω hω
    rcases hω with h | h <;> simp [h]
  have hω0_int : Integrable (fun ω : ℕ → ℝ ↦ ω 0) P := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_pi_apply 0).aestronglyMeasurable ?_
    filter_upwards [hω0_rad] with ω hω
    rcases hω with h | h <;> simp [h]
  have hY0_ae : ∀ᵐ ω ∂P, (Y_0 ω : ℝ) = ω 0 / 2 := by
    filter_upwards [hω0_rad] with ω hω
    rcases hω with h | h <;> norm_num [Y_0, Y_seq, embedY, h]
  have hnondeg_Y : ∀ y : Ω_Y, P {ω | Y_0 ω = y} < 1 := by
    intro y
    by_contra! hge
    have heq1 : P {ω | Y_0 ω = y} = 1 := le_antisymm prob_le_one hge
    have hae_y : ∀ᵐ ω ∂P, (Y_0 ω : ℝ) = (y : ℝ) := by
      have hcompl : P ({ω | Y_0 ω = y}ᶜ) = 0 := by
        have hm : MeasurableSet {ω | Y_0 ω = y} :=
          (hemY_cont.measurable.comp (measurable_pi_apply 0)) (MeasurableSet.singleton y)
        have h := measure_add_measure_compl (μ := P) hm
        rw [heq1, measure_univ] at h
        exact ENNReal.add_right_inj (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) |>.mp (by simpa using h)
      filter_upwards [ae_iff.mpr hcompl] with ω hω
      exact congrArg Subtype.val hω
    have hy_zero : (y : ℝ) = 0 := by
      have h1 : ∫ ω, (Y_0 ω : ℝ) ∂P = (y : ℝ) := by
        rw [integral_congr_ae hae_y, integral_const, probReal_univ, one_smul]
      have h2 : ∫ ω, (Y_0 ω : ℝ) ∂P = 0 := by
        rw [integral_congr_ae hY0_ae, integral_div, hω0_int_zero, zero_div]
      linarith
    have hy_quarter : (y : ℝ) ^ 2 = 1 / 4 := by
      have h1 : ∫ ω, (Y_0 ω : ℝ) ^ 2 ∂P = (y : ℝ) ^ 2 := by
        have hae2 : ∀ᵐ ω ∂P, (Y_0 ω : ℝ) ^ 2 = (y : ℝ) ^ 2 := by
          filter_upwards [hae_y] with ω hω; rw [hω]
        rw [integral_congr_ae hae2, integral_const, probReal_univ, one_smul]
      have h2 : ∫ ω, (Y_0 ω : ℝ) ^ 2 ∂P = 1 / 4 := by
        have hae2 : ∀ᵐ ω ∂P, (Y_0 ω : ℝ) ^ 2 = (1 / 4 : ℝ) := by
          filter_upwards [hY0_ae, hω0_sq_ae] with ω hy hsq
          rw [hy, div_pow, hsq]; norm_num
        rw [integral_congr_ae hae2, integral_const, probReal_univ, one_smul]
      linarith
    rw [hy_zero] at hy_quarter; norm_num at hy_quarter
  -- Diagonal kernel moments: `κ(X_0 ω, X_0 ω) = (ω 0)^2 =ᵐ 1`
  have hker_X0 : ∀ ω, RKHS.kerFun M (X_0 ω) 1 = (ω 0) • b 0 := fun ω ↦ by
    rw [← hT_symm (X_0 ω), hb_eq 0, ← hT_symm e₀]
    exact T.symm.map_smul (ω 0) e₀
  have hdiag_ae : ∀ᵐ ω ∂P, RKHS.kernel M (X_0 ω) (X_0 ω) 1 = 1 := by
    filter_upwards [hω0_sq_ae] with ω hsq
    rw [← RKHS.norm_sq_kerFun_one, hker_X0 ω, norm_smul, b.orthonormal.norm_eq_one 0, mul_one,
      Real.norm_eq_abs, sq_abs, hsq]
  have hX0_m : Measurable X_0 := hemX_cont.measurable.comp (measurable_pi_apply 0)
  have hker_cm : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X_0 ω) 1) P :=
    (hker_meas.comp_measurable hX0_m).aestronglyMeasurable
  have hdiag1 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1) P := by
    refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [hdiag_ae] with ω hω; exact hω.symm
  have hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P := by
    refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [hdiag_ae] with ω hω; simp [hω]
  have hker_int := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hker_cm hdiag1
  have hccov_int := RKHS.integrable_rankOne_kerFun_centered_self M hker_cm hdiag1
  have hself : IsSelfAdjoint (RKHS.centeredCovOp M X_0 P) :=
    RKHS.isSelfAdjoint_centeredCovOp M hccov_int
  -- Feature mean `μ_X = 0`:
  have hfeat_zero : RKHS.featureMean M X_0 P = 0 := by
    rw [RKHS.featureMean_def]
    simp_rw [hker_X0]
    rw [integral_smul_const, hω0_int_zero, zero_smul]
  -- Centered covariance operator `Σ_XX (f) = ⟪b 0, f⟫_ℝ • b 0`:
  have hcov_apply : ∀ f : M, RKHS.centeredCovOp M X_0 P f = ⟪b 0, f⟫_ℝ • b 0 := fun f ↦ by
    refine ext_inner_left ℝ fun g ↦ ?_
    rw [RKHS.inner_centeredCovOp M hker_int hccov_int g f]
    have heval : ∀ (h : M) (ω : ℕ → ℝ), h (X_0 ω) = (ω 0) * ⟪b 0, h⟫_ℝ := fun h ω ↦ by
      rw [← RKHS.inner_kerFun_one_real M h (X_0 ω), hker_X0 ω, real_inner_smul_right,
        real_inner_comm h (b 0)]
    simp_rw [heval]
    have hmean_g : ∫ ω, ω 0 * ⟪b 0, g⟫_ℝ ∂P = 0 := by
      rw [integral_mul_const, hω0_int_zero, zero_mul]
    have hmean_f : ∫ ω, ω 0 * ⟪b 0, f⟫_ℝ ∂P = 0 := by
      rw [integral_mul_const, hω0_int_zero, zero_mul]
    simp_rw [hmean_g, hmean_f, sub_zero]
    have hae_prod : ∀ᵐ ω ∂P, (ω 0 * ⟪b 0, g⟫_ℝ) * (ω 0 * ⟪b 0, f⟫_ℝ) =
        ⟪b 0, g⟫_ℝ * ⟪b 0, f⟫_ℝ := by
      filter_upwards [hω0_sq_ae] with ω hsq
      calc (ω 0 * ⟪b 0, g⟫_ℝ) * (ω 0 * ⟪b 0, f⟫_ℝ)
          = (ω 0) ^ 2 * (⟪b 0, g⟫_ℝ * ⟪b 0, f⟫_ℝ) := by ring
        _ = ⟪b 0, g⟫_ℝ * ⟪b 0, f⟫_ℝ := by rw [hsq, one_mul]
    rw [integral_congr_ae hae_prod, integral_const, probReal_univ, one_smul,
      real_inner_smul_right, real_inner_comm g (b 0), mul_comm]
  let lam : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
  have hlam0 : lam 0 = 1 := by simp [lam]
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ by by_cases hj : j = 0 <;> simp [lam, hj]
  have hlam_sum : Summable (fun j ↦ lam j ^ 2) :=
    summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
      have hj0 : j ≠ 0 := Finset.notMem_singleton.mp hj
      simp [lam, hj0]
  have heig : ∀ j : ℕ, RKHS.centeredCovOp M X_0 P (b j) = lam j • b j := fun j ↦ by
    rw [hcov_apply (b j)]
    by_cases hj : j = 0
    · subst hj
      rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one 0, one_pow, hlam0]
    · rw [b.orthonormal.2 (Ne.symm hj)]
      simp [lam, hj]
  -- Cross-covariance `Σ_{XU(y)} 1 = (-(y : ℝ)) • b 0`:
  have hcross_apply : ∀ y : Ω_Y,
      RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P 1 = (-(y : ℝ)) • b 0 := by
    intro y
    have hu_bd : ∀ ω, |dist (Y_0 ω) y ^ 2| ≤ 4 := fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hd : dist (Y_0 ω) y ≤ 2 := by
        change |(Y_0 ω : ℝ) - (y : ℝ)| ≤ 2
        exact abs_le.mpr ⟨by linarith [(Y_0 ω).2.1, y.2.2], by linarith [(Y_0 ω).2.2, y.2.1]⟩
      nlinarith [dist_nonneg (x := Y_0 ω) (y := y)]
    have hu_m : AEStronglyMeasurable (fun ω ↦ dist (Y_0 ω) y ^ 2) P :=
      (((continuous_id.dist continuous_const).pow 2).comp
        (hemY_cont.comp (continuous_apply 0))).aestronglyMeasurable
    have hcc : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
        (RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P) (dist (Y_0 ω) y ^ 2)) P :=
      ((hker_int.sub (integrable_const _)).norm.const_mul 4).mono'
        ((InnerProductSpace.rankOne ℝ (E := M) (F := ℝ)).aestronglyMeasurable_comp₂
          (hker_cm.sub aestronglyMeasurable_const) hu_m)
        (Eventually.of_forall fun ω ↦ by
          rw [InnerProductSpace.norm_rankOne, Real.norm_eq_abs, mul_comm 4]
          exact mul_le_mul_of_nonneg_left (hu_bd ω) (norm_nonneg _))
    rw [RKHS.centeredCrossCovOp_real_apply_one M hker_int hcc]
    have hae_vec : ∀ᵐ ω ∂P,
        dist (Y_0 ω) y ^ 2 • (RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P) =
          ((1 / 4 + (y : ℝ) ^ 2) * ω 0 - (y : ℝ)) • b 0 := by
      filter_upwards [hY0_ae, hω0_sq_ae] with ω hy hsq
      rw [hfeat_zero, sub_zero, hker_X0 ω, smul_smul]
      congr 1
      have hd : dist (Y_0 ω) y ^ 2 = ((Y_0 ω : ℝ) - (y : ℝ)) ^ 2 := by
        change |(Y_0 ω : ℝ) - (y : ℝ)| ^ 2 = _; exact sq_abs _
      rw [hd, hy]
      calc (ω 0 / 2 - (y : ℝ)) ^ 2 * ω 0
          = (1 / 4 : ℝ) * ((ω 0) ^ 2 * ω 0) - (y : ℝ) * (ω 0) ^ 2 + (y : ℝ) ^ 2 * ω 0 := by ring
        _ = (1 / 4 + (y : ℝ) ^ 2) * ω 0 - (y : ℝ) := by rw [hsq]; ring
    rw [integral_congr_ae hae_vec, integral_smul_const]
    congr 1
    rw [integral_sub (hω0_int.const_mul _) (integrable_const _), integral_const_mul,
      hω0_int_zero, mul_zero, integral_const, probReal_univ, one_smul, zero_sub]
  let r : Ω_Y → M := fun y ↦ (-(y : ℝ)) • b 0
  have hr_sol : ∀ y : Ω_Y,
      RKHS.centeredCovOp M X_0 P (r y) =
        RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P 1 := fun y ↦ by
    rw [hcross_apply y]; dsimp only [r]
    rw [map_smul, heig 0, hlam0, one_smul]
  have hr_mem_range : ∀ y : Ω_Y,
      r y ∈ LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M) := fun y ↦
    ⟨r y, by dsimp only [r]; simp [map_smul, heig 0, hlam0]⟩
  have hr_cl : ∀ y : Ω_Y,
      r y ∈ (LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M)).topologicalClosure :=
    fun y ↦ Submodule.le_topologicalClosure _ (hr_mem_range y)
  have hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M) := by
    rintro y v ⟨c, hc⟩
    refine ⟨c • r y, ?_⟩
    rw [← hc]
    simp only [ContinuousLinearMap.coe_coe]
    have hc1 : (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P) c =
        c • (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P) 1 := by
      simpa using (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P).map_smul c (1 : ℝ)
    rw [hc1, (RKHS.centeredCovOp M X_0 P).map_smul, hr_sol y]
  let f_x : Ω_Y := ⟨1 / 2, by norm_num, by norm_num⟩
  let x_0 : Ω_X := e₀
  have hsmooth : IsMercerSourceSmooth M X_0 (fun y ω ↦ dist (Y_0 ω) y ^ 2) P b lam r 1 := by
    rw [isMercerSourceSmooth_def]
    refine ⟨zero_lt_one, le_rfl, hlam_nn, hlam_sum, heig, hr_cl, hr_sol, fun j y ↦ ?_⟩
    rw [hcross_apply y, real_inner_smul_right]
    by_cases hj : j = 0
    · subst hj
      rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one 0, one_pow, mul_one,
        abs_neg, hlam0, Real.one_rpow]
      exact abs_le.mpr ⟨y.2.1, y.2.2⟩
    · rw [b.orthonormal.2 hj, mul_zero, abs_zero]
      exact Real.rpow_nonneg (hlam_nn j) _
  have hlip : IsLipschitzMercerSourceSmooth M X_0 Y_0 P b lam r 1 f_x := by
    rw [isLipschitzMercerSourceSmooth_def]
    refine ⟨hsmooth, 1, zero_le_one, fun j y ↦ ?_⟩
    rw [hcross_apply y, hcross_apply f_x, ← sub_smul, real_inner_smul_right]
    by_cases hj : j = 0
    · subst hj
      rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one 0, one_pow, mul_one,
        hlam0, Real.one_rpow, mul_one, one_mul]
      have heq : |-(y : ℝ) - -(f_x : ℝ)| = dist y f_x := by
        change |-(y : ℝ) - -(f_x : ℝ)| = |(y : ℝ) - (f_x : ℝ)|
        rw [← abs_neg]; congr 1; ring
      exact heq.le
    · rw [b.orthonormal.2 hj, mul_zero, abs_zero]
      positivity
  -- Objective formula at `x_0 = e₀`: `weakFrechetObj ... x_0 y = ((y : ℝ) - 1/2)^2`:
  have hobj_eq : ∀ y : Ω_Y,
      weakFrechetObj M X_0 Y_0 P hself hran x_0 y = ((y : ℝ) - 1 / 2) ^ 2 := by
    intro y
    have hreg_eq : centeredRegOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P hself (hran y) 1 = r y :=
      (eq_centeredRegOp_of_mem_closure_of_apply_eq M X_0 _ P hself (hran y)
        (hr_cl y) (hr_sol y)).symm
    rw [weakFrechetObj_def, hreg_eq, hfeat_zero, sub_zero]
    have hkx : RKHS.kerFun M x_0 1 = b 0 := (hb_eq 0).symm
    rw [hkx]; dsimp only [r]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one 0,
      one_pow, mul_one]
    have hint_dist : ∫ ω, dist (Y_0 ω) y ^ 2 ∂P = 1 / 4 + (y : ℝ) ^ 2 := by
      have hae_d : ∀ᵐ ω ∂P, dist (Y_0 ω) y ^ 2 = (1 / 4 + (y : ℝ) ^ 2) - (y : ℝ) * ω 0 := by
        filter_upwards [hY0_ae, hω0_sq_ae] with ω hy hsq
        have hd : dist (Y_0 ω) y ^ 2 = ((Y_0 ω : ℝ) - (y : ℝ)) ^ 2 := by
          change |(Y_0 ω : ℝ) - (y : ℝ)| ^ 2 = _; exact sq_abs _
        rw [hd, hy]
        calc (ω 0 / 2 - (y : ℝ)) ^ 2
            = (ω 0) ^ 2 / 4 - (y : ℝ) * ω 0 + (y : ℝ) ^ 2 := by ring
          _ = (1 / 4 + (y : ℝ) ^ 2) - (y : ℝ) * ω 0 := by rw [hsq]; ring
      rw [integral_congr_ae hae_d, integral_sub (integrable_const _) (hω0_int.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, hω0_int_zero, mul_zero,
        sub_zero]
    rw [hint_dist]; ring
  have hf_x_mean : IsWeakCondFrechetMeanAt M X_0 Y_0 P hself hran x_0 f_x := by
    rw [isWeakCondFrechetMeanAt_def, isMinOn_univ_iff]
    intro y
    rw [hobj_eq y, hobj_eq f_x]
    have h0 : ((f_x : ℝ) - 1 / 2) ^ 2 = 0 := by dsimp [f_x]; norm_num
    rw [h0]; exact sq_nonneg _
  have : CompactSpace Ω_Y := isCompact_iff_compactSpace.mp isCompact_Icc
  have hsep : IsWellSeparatedMinimizer (weakFrechetObj M X_0 Y_0 P hself hran x_0) f_x := by
    have hcont : Continuous (weakFrechetObj M X_0 Y_0 P hself hran x_0) := by
      rw [funext hobj_eq]
      exact (continuous_subtype_val.sub continuous_const).pow 2
    refine isWellSeparatedMinimizer_of_compact hcont fun y hy ↦ ?_
    rw [hobj_eq y, hobj_eq f_x]
    have h0 : ((f_x : ℝ) - 1 / 2) ^ 2 = 0 := by dsimp [f_x]; norm_num
    rw [h0]
    have hne : (y : ℝ) - 1 / 2 ≠ 0 := fun h ↦ hy (Subtype.ext (by dsimp [f_x]; linarith))
    exact sq_pos_of_ne_zero hne
  have hcurv : HasLocalCurvature (weakFrechetObj M X_0 Y_0 P hself hran x_0) f_x 2 := by
    rw [hasLocalCurvature_def]
    refine ⟨one_lt_two, 1, zero_lt_one, 1, zero_lt_one, fun y _ ↦ ?_⟩
    rw [hobj_eq y, hobj_eq f_x, one_mul, Real.rpow_two]
    have h0 : ((f_x : ℝ) - 1 / 2) ^ 2 = 0 := by dsimp [f_x]; norm_num
    have hd : dist y f_x ^ 2 = ((y : ℝ) - 1 / 2) ^ 2 := by
      change |(y : ℝ) - 1 / 2| ^ 2 = _; exact sq_abs _
    rw [h0, sub_zero, hd]
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))
  have hε : ∀ n : ℕ, 0 < ε n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have hα_tend : Tendsto (tikhonovRate 1 ε) atTop (𝓝 0) := by
    have h1 : Tendsto ε atTop (𝓝 0) := by
      have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hcast
    have h2 : Tendsto (fun n : ℕ ↦ (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h_quarter : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := h1
      have h_bound : Tendsto (fun n : ℕ ↦ √2 * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using h_quarter.const_mul √2
      refine squeeze_zero_norm' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_) h_bound
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnn : 0 ≤ (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have := hε n; positivity
      rw [Real.norm_of_nonneg hnn]
      have heps_inv : (ε n)⁻¹ = ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
        dsimp only [ε]; rw [← Real.rpow_neg hn1_pos.le, neg_neg]
      have hn_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        linarith
      have hpow_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ √2 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        have hdiv : (1 / 2 : ℝ) * ((n : ℝ) + 1) ≤ n := by linarith
        have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) hdiv
          (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        rw [Real.mul_rpow (by norm_num) hn1_pos.le] at hrp
        have hhalf : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = √2 := by
          rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg,
            Real.sqrt_eq_rpow, one_div]
        rwa [hhalf] at hrp
      calc (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ))
          = ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [heps_inv]
        _ ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * (√2 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hn1_pos.le _)
        _ = √2 * (((n : ℝ) + 1) ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by ring
        _ = √2 * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hn1_pos]
            congr 2
            norm_num
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    rw [tikhonovRate_def, Real.rpow_one]
  -- Construct canonical empirical minimizers `f_hat n ω` via compactness of `Ω_Y`:
  have hf_ex : ∀ (n : ℕ) (ω : ℕ → ℝ), ∃ y : Ω_Y,
      IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x_0) Set.univ y := by
    intro n ω
    have hcont_obj : Continuous (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x_0) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · have hzero_fn : empTikhonovObjective M (fun i : Fin 0 ↦ X_seq i ω)
            (fun i : Fin 0 ↦ Y_seq i ω) (hε 0) x_0 = fun _ ↦ 0 := by
          funext y
          rw [empTikhonovObjective_def]
          have hcc0 : empCenteredCrossCovVec M (fun i : Fin 0 ↦ X_seq i ω)
              (fun i : Fin 0 ↦ dist (Y_seq i ω) y ^ 2) = 0 := by
            rw [empCenteredCrossCovVec_def]; simp
          simp [hcc0]
        rw [hzero_fn]; exact continuous_const
      · have : NeZero n := ⟨hn0⟩
        have heq_w : empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
            (fun i : Fin n ↦ Y_seq i ω) (hε n) x_0 = fun y ↦ ∑ i : Fin n,
              empTikhonovWeights M (fun j : Fin n ↦ X_seq j ω) (hε n) x_0 i *
                dist (Y_seq i ω) y ^ 2 :=
          funext fun y ↦ empTikhonovObjective_eq_sum_weights M _ _ (hε n) x_0 y
        rw [heq_w]
        fun_prop
    obtain ⟨y_star, _, hy_min⟩ := isCompact_univ.exists_isMinOn ⟨f_x, Set.mem_univ _⟩
      hcont_obj.continuousOn
    exact ⟨y_star, hy_min⟩
  let f_hat : ℕ → (ℕ → ℝ) → Ω_Y := fun n ω ↦ (hf_ex n ω).choose
  have hf_min : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x_0) Set.univ (f_hat n ω) :=
    fun n ↦ Eventually.of_forall fun ω ↦ (hf_ex n ω).choose_spec
  have hdud : HasFiniteDudleyEntropy Ω_Y := hasFiniteDudleyEntropy_Icc_neg_one_one
  have hloc_ent : HasBoundedLocalDudleyEntropy f_x :=
    hasBoundedLocalDudleyEntropy_Icc_neg_one_one f_x
  have hcons := tendstoInMeasure_empFrechetEstimator M hker_meas hXY_indep hXY_ident hdiag2 hdud
    hself hran hsmooth hε hα_tend x_0 hsep hf_min
  have hrate := empFrechetEstimator_rate_linear_isTight M hker_meas hXY_indep hXY_ident hdiag2 hdud
    hself hran hlip hloc_ent hε hα_tend x_0 hsep hcurv hf_min
  have hY0_m : AEStronglyMeasurable (fun ω ↦ (Y_0 ω : ℝ)) P :=
    (continuous_subtype_val.comp (hemY_cont.comp (continuous_apply 0))).aestronglyMeasurable
  have hY4 : MemLp (fun ω ↦ (Y_0 ω : ℝ)) 4 P :=
    MemLp.of_bound hY0_m 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨(Y_0 ω).2.1, (Y_0 ω).2.2⟩)
  have hcc_ρ : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P) (Y_0 ω : ℝ)) P :=
    ((hker_int.sub (integrable_const (RKHS.featureMean M X_0 P))).norm).mono'
      ((InnerProductSpace.rankOne ℝ (E := M) (F := ℝ)).aestronglyMeasurable_comp₂
        (hker_cm.sub aestronglyMeasurable_const) hY0_m)
      (Eventually.of_forall fun ω ↦ by
        rw [InnerProductSpace.norm_rankOne, Real.norm_eq_abs]
        have hy1 : |(Y_0 ω : ℝ)| ≤ 1 := abs_le.mpr ⟨(Y_0 ω).2.1, (Y_0 ω).2.2⟩
        change _ ≤ ‖RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P‖
        exact (mul_le_mul_of_nonneg_left hy1 (norm_nonneg _)).trans_eq (mul_one _))
  have hcross_ρ : ∀ α : ℝ,
      RKHS.centeredCrossCovOp M X_0 (fun ω ↦ (Y_0 ω : ℝ)) P α = (α / 2) • b 0 := fun α ↦ by
    rw [RKHS.centeredCrossCovOp_eq_uncentered_right M hker_int hcc_ρ,
      ContinuousLinearMap.integral_apply hcc_ρ α]
    have hae_α : ∀ᵐ ω ∂P, InnerProductSpace.rankOne ℝ
        (RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P) (Y_0 ω : ℝ) α =
        (α / 2) • b 0 := by
      filter_upwards [hY0_ae, hω0_sq_ae] with ω hy hsq
      rw [InnerProductSpace.rankOne_apply, RCLike.inner_apply, conj_trivial, hfeat_zero, sub_zero,
        hker_X0 ω, hy, smul_smul]
      congr 1
      calc α * (ω 0 / 2) * ω 0 = (α / 2) * (ω 0) ^ 2 := by ring
        _ = α / 2 := by rw [hsq, mul_one]
    rw [integral_congr_ae hae_α, integral_const, probReal_univ, one_smul]
  let R_XY : ℝ →L[ℝ] M := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((1 / 2 : ℝ) • b 0)
  have hR_apply : ∀ α : ℝ, RKHS.centeredCovOp M X_0 P (R_XY α) = (α / 2) • b 0 := fun α ↦ by
    dsimp only [R_XY]
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_smul, map_smul, heig 0,
      hlam0, one_smul]
    congr 1; ring
  have hR_sol : ∀ α : ℝ, RKHS.centeredCovOp M X_0 P (R_XY α) =
      RKHS.centeredCrossCovOp M X_0 (fun ω ↦ (Y_0 ω : ℝ)) P α := fun α ↦ by
    rw [hcross_ρ α, hR_apply α]
  have hR_mem : ∀ α : ℝ, R_XY α ∈
      (LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M)).topologicalClosure := fun α ↦ by
    refine Submodule.le_topologicalClosure _ ⟨R_XY α, ?_⟩
    change RKHS.centeredCovOp M X_0 P (R_XY α) = R_XY α
    rw [hR_apply α]
    dsimp only [R_XY]
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_smul]
    congr 1; ring
  have hconv_ρ : Convex ℝ (Set.range (Subtype.val : Ω_Y → ℝ)) := by
    rw [Subtype.range_coe_subtype]; exact convex_Icc (-1 : ℝ) 1
  have hρ_smooth : ∀ (j : ℕ) (α : ℝ),
      |⟪b j, RKHS.centeredCrossCovOp M X_0 (fun ω ↦ (Y_0 ω : ℝ)) P α⟫_ℝ| ≤
        (1 / 2 : ℝ) * ‖α‖ * lam j ^ ((2 : ℝ) + 1) := fun j α ↦ by
    rw [hcross_ρ α, real_inner_smul_right]
    by_cases hj : j = 0
    · subst hj
      rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one 0, one_pow, mul_one, hlam0,
        Real.one_rpow, mul_one, abs_div, abs_two, Real.norm_eq_abs]
      linarith
    · rw [b.orthonormal.2 hj, mul_zero, abs_zero]
      positivity
  have hrate_iso : IsTightFamily P atTop
      (fun (n : ℕ) ω ↦ (tikhonovRate 1 ε n)⁻¹ * dist (f_hat n ω) f_x) :=
    empFrechetEstimator_rate_linear_isometry_isTight M hker_meas hXY_indep hXY_ident hdiag2
      isometry_subtype_coe hY4 hself hran hR_sol hR_mem hconv_ρ zero_lt_one le_rfl hlam_nn
      hlam_sum heig (L_ρ := 1 / 2) (by norm_num) hρ_smooth hε hα_tend x_0 hf_x_mean hf_min
  exact
    { bmX, X_seq, Y_seq, X_0, Y_0, hker_meas, hself, hran, b, lam, r, ε, hε, x_0, f_x, f_hat,
      R_XY, hx0_ne := he₀_ne, hlam0_pos := by rw [hlam0]; norm_num, hnondeg_Y, hXY_indep,
      hXY_ident, hdiag2, hdud, hloc_ent, hlip, hα_tend, hf_x_mean, hsep, hcurv, hf_min, hcons,
      hrate, hY4, hR_sol, hR_mem, hconv_ρ, hρ_smooth, hrate_iso }

private lemma exists_l2_linear_rkhs :
    ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℝ M) (_ : CompleteSpace M)
      (_ : RKHS ℝ M RadΩX ℝ), ∀ x y : RadΩX, RKHS.kernel M x y 1 = ⟪x, y⟫_ℝ :=
  ((TauCeti.posSemidef_feature_rkhs_tfae (fun x y : RadΩX ↦ ⟪x, y⟫_ℝ)).out 1 4).mp
    (TauCeti.posSemidef_of_inner_eq (fun _ _ ↦ rfl))

/-- **Concrete Non-Degenerate Joint Satisfaction Witness for Theorems 7 & 8**:
there exist a probability space `(Ω, P)`, an infinite-dimensional complete real scalar RKHS `M` on
`Ω_X = lp (fun _ : ℕ ↦ ℝ) 2` with linear kernel `κ(x₁, x₂) = ⟪x₁, x₂⟫_ℝ`, the compact metric
response space `Ω_Y = Set.Icc (-1 : ℝ) 1`, an i.i.d. sequence `(X_seq, Y_seq)` with non-constant
`Y_0` (`∀ y, P {ω | Y_0 ω = y} < 1`), Mercer Hilbert basis `b : HilbertBasis ℕ ℝ M`, positive
eigenvalue `lam 0 = 1`, regression family `r`, evaluation point `x_0 ≠ 0`, unique population weak
conditional Fréchet mean `f_x = 1/2`, regularization sequence `ε_n = (n + 1)^{-1/4}`, and canonical
empirical minimizers `f_hat` jointly satisfying every hypothesis and conclusion of Theorems 7 & 8
(`TendstoInMeasure` and linear $O_P(\alpha_n)$ `IsTightFamily`). -/
theorem exists_theorem8_joint_satisfaction_witness :
    let Ω_X := lp (fun _ : ℕ ↦ ℝ) 2
    let Ω_Y := Set.Icc (-1 : ℝ) 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (mX : MeasurableSpace Ω_X) (_ : @BorelSpace Ω_X _ mX)
      (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℝ M) (_ : CompleteSpace M)
      (_ : RKHS ℝ M Ω_X ℝ)
      (X_seq : ℕ → Ω → Ω_X) (Y_seq : ℕ → Ω → Ω_Y)
      (X_0 : Ω → Ω_X) (Y_0 : Ω → Ω_Y)
      (_ : @StronglyMeasurable Ω_X M _ mX (fun x : Ω_X ↦ RKHS.kerFun M x 1))
      (hself : IsSelfAdjoint (RKHS.centeredCovOp M X_0 P))
      (hran : ∀ y : Ω_Y,
        LinearMap.range (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
          LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M))
      (b : HilbertBasis ℕ ℝ M) (lam : ℕ → ℝ) (r : Ω_Y → M)
      (ε : ℕ → ℝ) (hε : ∀ n : ℕ, 0 < ε n)
      (x_0 : Ω_X) (f_x : Ω_Y) (f_hat : ℕ → Ω → Ω_Y),
      (∀ x y : Ω_X, RKHS.kernel M x y 1 = ⟪x, y⟫_ℝ) ∧
      x_0 ≠ 0 ∧
      0 < lam 0 ∧
      (∀ y : Ω_Y, P {ω | Y_0 ω = y} < 1) ∧
      @iIndepFun Ω ℕ _ (fun _ ↦ Ω_X × Ω_Y) (fun _ ↦ @Prod.instMeasurableSpace Ω_X Ω_Y mX _)
        (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P ∧
      (∀ i : ℕ, @IdentDistrib Ω Ω (Ω_X × Ω_Y) _ _ (@Prod.instMeasurableSpace Ω_X Ω_Y mX _)
        (fun ω ↦ (X_seq i ω, Y_seq i ω)) (fun ω ↦ (X_0 ω, Y_0 ω)) P P) ∧
      Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P ∧
      HasFiniteDudleyEntropy Ω_Y ∧
      HasBoundedLocalDudleyEntropy f_x ∧
      IsLipschitzMercerSourceSmooth M X_0 Y_0 P b lam r 1 f_x ∧
      Tendsto (tikhonovRate 1 ε) atTop (𝓝 0) ∧
      IsWeakCondFrechetMeanAt M X_0 Y_0 P hself hran x_0 f_x ∧
      IsWellSeparatedMinimizer (weakFrechetObj M X_0 Y_0 P hself hran x_0) f_x ∧
      HasLocalCurvature (weakFrechetObj M X_0 Y_0 P hself hran x_0) f_x 2 ∧
      (∀ n : ℕ, ∀ᵐ ω ∂P,
        IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
          (fun i : Fin n ↦ Y_seq i ω) (hε n) x_0) Set.univ (f_hat n ω)) ∧
      TendstoInMeasure P f_hat atTop (fun _ ↦ f_x) ∧
      IsTightFamily P atTop (fun (n : ℕ) ω ↦
        (tikhonovRate 1 ε n)⁻¹ * dist (f_hat n ω) f_x) := by
  obtain ⟨M, _, _, _, _, hk⟩ := exists_l2_linear_rkhs
  let w := rademacherWitness M hk
  exact ⟨ℕ → ℝ, inferInstance, radP, inferInstance, radmX, w.bmX, M, inferInstance, inferInstance,
    inferInstance, inferInstance, w.X_seq, w.Y_seq, w.X_0, w.Y_0, w.hker_meas, w.hself, w.hran,
    w.b, w.lam, w.r, w.ε, w.hε, w.x_0, w.f_x, w.f_hat, hk, w.hx0_ne, w.hlam0_pos, w.hnondeg_Y,
    w.hXY_indep, w.hXY_ident, w.hdiag2, w.hdud, w.hloc_ent, w.hlip, w.hα_tend, w.hf_x_mean, w.hsep,
    w.hcurv, w.hf_min, w.hcons, w.hrate⟩

/-- **Concrete Non-Degenerate Joint Satisfaction Witness for the Unconditional Hilbert-Isometric
Theorem 8 (`empFrechetEstimator_rate_linear_isometry_isTight`)**: on the same infinite-dimensional
Rademacher `ℓ² × [-1, 1]` system with isometric embedding `Subtype.val : [-1, 1] → ℝ` and
vector-valued Mercer source condition (`L_ρ = 1 / 2`, `β = 1`), every hypothesis and the
unconditional $O_P(\alpha_n)$ conclusion of `empFrechetEstimator_rate_linear_isometry_isTight` hold
jointly without invoking local Dudley entropy. -/
theorem exists_theorem8_isometry_joint_satisfaction_witness :
    let Ω_X := lp (fun _ : ℕ ↦ ℝ) 2
    let Ω_Y := Set.Icc (-1 : ℝ) 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (mX : MeasurableSpace Ω_X) (_ : @BorelSpace Ω_X _ mX)
      (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℝ M) (_ : CompleteSpace M)
      (_ : RKHS ℝ M Ω_X ℝ)
      (X_seq : ℕ → Ω → Ω_X) (Y_seq : ℕ → Ω → Ω_Y)
      (X_0 : Ω → Ω_X) (Y_0 : Ω → Ω_Y)
      (_ : @StronglyMeasurable Ω_X M _ mX (fun x : Ω_X ↦ RKHS.kerFun M x 1))
      (hself : IsSelfAdjoint (RKHS.centeredCovOp M X_0 P))
      (hran : ∀ y : Ω_Y,
        LinearMap.range (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
          LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M))
      (R_XY : ℝ →L[ℝ] M) (b : HilbertBasis ℕ ℝ M) (lam : ℕ → ℝ)
      (ε : ℕ → ℝ) (hε : ∀ n : ℕ, 0 < ε n)
      (x_0 : Ω_X) (f_x : Ω_Y) (f_hat : ℕ → Ω → Ω_Y),
      Isometry (Subtype.val : Ω_Y → ℝ) ∧
      @iIndepFun Ω ℕ _ (fun _ ↦ Ω_X × Ω_Y) (fun _ ↦ @Prod.instMeasurableSpace Ω_X Ω_Y mX _)
        (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P ∧
      (∀ i : ℕ, @IdentDistrib Ω Ω (Ω_X × Ω_Y) _ _ (@Prod.instMeasurableSpace Ω_X Ω_Y mX _)
        (fun ω ↦ (X_seq i ω, Y_seq i ω)) (fun ω ↦ (X_0 ω, Y_0 ω)) P P) ∧
      Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P ∧
      MemLp (fun ω ↦ (Y_0 ω : ℝ)) 4 P ∧
      (∀ α : ℝ, RKHS.centeredCovOp M X_0 P (R_XY α) =
        RKHS.centeredCrossCovOp M X_0 (fun ω ↦ (Y_0 ω : ℝ)) P α) ∧
      (∀ α : ℝ, R_XY α ∈
        (LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M)).topologicalClosure) ∧
      Convex ℝ (Set.range (Subtype.val : Ω_Y → ℝ)) ∧
      (∀ (j : ℕ) (α : ℝ),
        |⟪b j, RKHS.centeredCrossCovOp M X_0 (fun ω ↦ (Y_0 ω : ℝ)) P α⟫_ℝ| ≤
          (1 / 2 : ℝ) * ‖α‖ * lam j ^ ((2 : ℝ) + 1)) ∧
      Tendsto (tikhonovRate 1 ε) atTop (𝓝 0) ∧
      IsWeakCondFrechetMeanAt M X_0 Y_0 P hself hran x_0 f_x ∧
      (∀ n : ℕ, ∀ᵐ ω ∂P,
        IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
          (fun i : Fin n ↦ Y_seq i ω) (hε n) x_0) Set.univ (f_hat n ω)) ∧
      IsTightFamily P atTop (fun (n : ℕ) ω ↦
        (tikhonovRate 1 ε n)⁻¹ * dist (f_hat n ω) f_x) := by
  obtain ⟨M, _, _, _, _, hk⟩ := exists_l2_linear_rkhs
  let w := rademacherWitness M hk
  exact ⟨ℕ → ℝ, inferInstance, radP, inferInstance, radmX, w.bmX, M, inferInstance,
    inferInstance, inferInstance, inferInstance, w.X_seq, w.Y_seq, w.X_0, w.Y_0, w.hker_meas,
    w.hself, w.hran, w.R_XY, w.b, w.lam, w.ε, w.hε, w.x_0, w.f_x, w.f_hat, isometry_subtype_coe,
    w.hXY_indep, w.hXY_ident, w.hdiag2, w.hY4, w.hR_sol, w.hR_mem, w.hconv_ρ, w.hρ_smooth,
    w.hα_tend, w.hf_x_mean, w.hf_min, w.hrate_iso⟩

end JointWitness

end Papers.arxiv_2310_07817
