module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_05627.UpperBoundGrid

import PaperLib.Probability.EmpiricalProcess.GineGuillouTail
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2303_05627.UpperBoundFlucTail

/-!
# Local Empirical-Process Fluctuation Bound on Rational Grids for `D_n`

This module combines the fixed-cell Giné–Guillou tail bound from `UpperBoundFlucTail` with a
dyadic-block union bound and Borel–Cantelli to establish the almost-sure empirical-process
fluctuation estimate `ae_eventually_fluc_rat_rateSeq_estDn_le` on rational grid neighborhoods.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_05627

/-! ### 1. Deterministic Helpers for Scale, Supremum Boundedness, and Block Union Bounds -/

private lemma sigma_le_half_U0 {U₀ c_sup D₀ δ_m p2 : ℝ}
    (hU₀_pos : 0 < U₀) (hc_nn : 0 ≤ c_sup) (hD₀_nn : 0 ≤ D₀) (hδm_pos : 0 < δ_m)
    (hδm_le1 : δ_m ≤ 1) (hp2_16 : 16 ≤ p2) (hp2_dec : (c_sup * D₀ / U₀ ^ 2) ^ 2 ≤ p2) :
    Real.sqrt (c_sup * D₀ * δ_m ^ 2 * p2⁻¹) ≤ U₀ / 2 := by
  let σsq : ℝ := c_sup * D₀ * δ_m ^ 2 * p2⁻¹
  have hp2_pos : 0 < p2 := by linarith
  have hnum : (c_sup * D₀ * δ_m ^ 2 / U₀ ^ 2) ^ 2 ≤ (c_sup * D₀ / U₀ ^ 2) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ (by positivity)) 2
    have hδsq : δ_m ^ 2 ≤ 1 := by nlinarith
    calc c_sup * D₀ * δ_m ^ 2 ≤ c_sup * D₀ * 1 :=
        mul_le_mul_of_nonneg_left hδsq (mul_nonneg hc_nn hD₀_nn)
      _ = c_sup * D₀ := mul_one _
  have hquart : (σsq / U₀ ^ 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have h1 : (σsq / U₀ ^ 2) ^ 2 = (c_sup * D₀ * δ_m ^ 2 / U₀ ^ 2) ^ 2 * (p2⁻¹) ^ 2 := by
      dsimp only [σsq]; ring
    have h2 : (c_sup * D₀ * δ_m ^ 2 / U₀ ^ 2) ^ 2 * (p2⁻¹) ^ 2 ≤ p2⁻¹ := by
      calc (c_sup * D₀ * δ_m ^ 2 / U₀ ^ 2) ^ 2 * (p2⁻¹) ^ 2
          ≤ p2 * (p2⁻¹) ^ 2 := mul_le_mul_of_nonneg_right (hnum.trans hp2_dec) (by positivity)
        _ = p2⁻¹ := by field_simp
    have h3 : p2⁻¹ ≤ (1 / 4 : ℝ) ^ 2 :=
      ((inv_le_inv₀ hp2_pos (by norm_num)).mpr hp2_16).trans_eq (by norm_num)
    exact h1 ▸ h2.trans h3
  have hdiv : σsq / U₀ ^ 2 ≤ 1 / 4 := by
    by_contra! hlt
    exact absurd (pow_lt_pow_left₀ hlt (by norm_num) (by norm_num) :
      (1 / 4 : ℝ) ^ 2 < (σsq / U₀ ^ 2) ^ 2) (not_lt.mpr hquart)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hle := (div_le_iff₀ (sq_pos_of_pos hU₀_pos)).mp hdiv
  nlinarith

private lemma bddAbove_abs_sum_fluc' {ι : Type*} {d : ℕ} [NeZero d] {φ : ℝ → ℝ} (M_K : ℝ)
    (habs : ∀ x w : Fin d → ℝ, |tensorKernelZ d φ x w| ≤ M_K ^ d)
    {C : ProbabilityTheory.MultivariateCopula d} [IsProbabilityMeasure C.measure]
    (j₀ n : ℕ) (w₀ : Fin d → ℝ) (w_map : ι → Fin d → ℝ) (s_seq : ℕ → Fin d → ℝ)
    (h_int : ∀ v : Fin d → ℝ, Integrable
      (fun s : Fin d → ℝ ↦ tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') v) C.measure) :
    let Φ_mean (w s : Fin d → ℝ) : ℝ :=
      tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') w -
        ∫ s', tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') w ∂C.measure
    BddAbove (Set.range fun w : ι ↦
      |∑ i ∈ Finset.range n, (Φ_mean (w_map w) (s_seq i) - Φ_mean w₀ (s_seq i))|) := by
  intro Φ_mean
  have hΦ_abs (v s : Fin d → ℝ) : |Φ_mean v s| ≤ 2 * M_K ^ d := by
    have hint_le : |∫ s', tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v ∂C.measure| ≤
        M_K ^ d := by
      calc |∫ s', tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v ∂C.measure|
          ≤ ∫ s', |tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v| ∂C.measure :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _s', M_K ^ d ∂C.measure :=
            integral_mono (h_int v).abs (integrable_const _)
              fun s' ↦ habs (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v
        _ = M_K ^ d := by simp
    dsimp only [Φ_mean]
    linarith [abs_sub (tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') v)
      (∫ s', tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v ∂C.measure),
      habs (fun m' ↦ (2 : ℝ) ^ j₀ * s m') v]
  refine ⟨(n : ℝ) * (4 * M_K ^ d), ?_⟩
  rintro _ ⟨w, rfl⟩
  calc |∑ i ∈ Finset.range n, (Φ_mean (w_map w) (s_seq i) - Φ_mean w₀ (s_seq i))|
      ≤ ∑ i ∈ Finset.range n, |Φ_mean (w_map w) (s_seq i) - Φ_mean w₀ (s_seq i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, (4 * M_K ^ d) := Finset.sum_le_sum fun i _ ↦ by
        linarith [abs_sub (Φ_mean (w_map w) (s_seq i)) (Φ_mean w₀ (s_seq i)),
          hΦ_abs (w_map w) (s_seq i), hΦ_abs w₀ (s_seq i)]
    _ = (n : ℝ) * (4 * M_K ^ d) := by simp

private lemma rateSeq_mul_fluc_thr_le {d : ℕ} (j : ℕ → ℕ)
    {n n_k j₀ : ℕ} (hd_pos : (0 : ℝ) < (d : ℝ)) (hj₀_pos : 0 < j₀)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hnk_pos : (0 : ℝ) < (n_k : ℝ)) (hjn : j n = j₀)
    {lam c_sup D₀ A₀ δ_m log_ratio : ℝ}
    (hlam_nn : 0 ≤ lam) (hc_nn : 0 ≤ c_sup) (hD₀_nn : 0 ≤ D₀) (hA₀_nn : 0 ≤ A₀)
    (hδm_pos : 0 < δ_m) (hdiv : (n_k : ℝ) / (n : ℝ) ≤ lam * (1 + 1))
    (hlog_nn : 0 ≤ log_ratio) (hlog_le : log_ratio ≤ (d : ℝ) * (j₀ : ℝ) * Real.log 2) :
    let σsq : ℝ := c_sup * D₀ * δ_m ^ 2 * ((2 : ℝ) ^ (d * j₀))⁻¹
    let thr : ℝ := A₀ * Real.sqrt ((n_k : ℝ) * σsq * log_ratio)
    rateSeq d j n * (((2 : ℝ) ^ (d * j₀) / (n : ℝ)) * thr) ≤
      (A₀ * Real.sqrt D₀) * Real.sqrt (lam * c_sup) * δ_m := by
  intro σsq thr
  have hj₀_r : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast hj₀_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let X : ℝ := ((n_k : ℝ) / (n : ℝ)) *
    (log_ratio / (2 * (d : ℝ) * (j₀ : ℝ) * Real.log 2)) * c_sup
  have hX_nn : 0 ≤ X := mul_nonneg (mul_nonneg (by positivity) (div_nonneg hlog_nn (by positivity)))
    hc_nn
  have hrate_eq : rateSeq d j n * (((2 : ℝ) ^ (d * j₀) / (n : ℝ)) * thr) =
      (A₀ * Real.sqrt D₀) * Real.sqrt X * δ_m := by
    rw [rateSeq_apply, hjn]
    dsimp only [thr, σsq]
    have hpre1 : (2 : ℝ) ^ (d * j₀) / (n : ℝ) =
        Real.sqrt (((2 : ℝ) ^ (d * j₀) / (n : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    calc Real.sqrt ((n : ℝ) / ((2 * (d : ℝ) * Real.log 2) * (j₀ : ℝ) * (2 : ℝ) ^ (d * j₀))) *
          ((2 : ℝ) ^ (d * j₀) / (n : ℝ) *
            (A₀ * Real.sqrt ((n_k : ℝ) * (c_sup * D₀ * δ_m ^ 2 * ((2 : ℝ) ^ (d * j₀))⁻¹) *
              log_ratio)))
        = A₀ * (Real.sqrt ((n : ℝ) / ((2 * (d : ℝ) * Real.log 2) * (j₀ : ℝ) *
            (2 : ℝ) ^ (d * j₀))) * Real.sqrt (((2 : ℝ) ^ (d * j₀) / (n : ℝ)) ^ 2) *
            Real.sqrt ((n_k : ℝ) * (c_sup * D₀ * δ_m ^ 2 * ((2 : ℝ) ^ (d * j₀))⁻¹) *
              log_ratio)) := by
          conv_lhs => rw [hpre1]
          ring
      _ = A₀ * Real.sqrt (((n : ℝ) / ((2 * (d : ℝ) * Real.log 2) * (j₀ : ℝ) *
            (2 : ℝ) ^ (d * j₀))) * ((2 : ℝ) ^ (d * j₀) / (n : ℝ)) ^ 2 *
            ((n_k : ℝ) * (c_sup * D₀ * δ_m ^ 2 * ((2 : ℝ) ^ (d * j₀))⁻¹) *
              log_ratio)) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      _ = A₀ * Real.sqrt (D₀ * X * δ_m ^ 2) := by
          congr 2
          dsimp only [X]
          have h2p : (2 : ℝ) ^ (d * j₀) ≠ 0 := by positivity
          field_simp [hn_pos.ne', hnk_pos.ne', hd_pos.ne', hj₀_r.ne', hlog2_pos.ne', h2p]
      _ = (A₀ * Real.sqrt D₀) * Real.sqrt X * δ_m := by
          rw [Real.sqrt_mul (mul_nonneg hD₀_nn hX_nn), Real.sqrt_mul hD₀_nn,
            Real.sqrt_sq hδm_pos.le]
          ring
  have hlog_half : log_ratio / (2 * (d : ℝ) * (j₀ : ℝ) * Real.log 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hX_le : X ≤ lam * c_sup := by
    calc X ≤ (lam * (1 + 1)) * (1 / 2) * c_sup :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hdiv hlog_half (div_nonneg hlog_nn (by positivity)) (by positivity)) hc_nn
      _ = lam * c_sup := by ring
  rw [hrate_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hX_le) (mul_nonneg hA₀_nn (Real.sqrt_nonneg _)))
    hδm_pos.le

private lemma union_bound_fluc_badPt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d m : ℕ} (lo hi : ℕ)
    (badPt : (j₀ : ℕ) → (Fin d → Fin (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀))) → Set Ω)
    (hbad : ∀ j₀ ∈ Finset.Icc lo hi,
      ∀ p : Fin d → Fin (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)),
        μ.real (badPt j₀ p) ≤ 2 * (2 : ℝ) ^ (-2 * (d : ℝ) * (j₀ : ℝ))) :
    μ.real (⋃ j₀ ∈ Finset.Icc lo hi,
        ⋃ p : Fin d → Fin (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)), badPt j₀ p) ≤
      (2 * ((m : ℝ) + 1) ^ d) * (((hi : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℝ) * (lo : ℝ))) := by
  let Mgrid (j₀ : ℕ) : ℕ := Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)
  have hcard_p (j₀ : ℕ) : (Fintype.card (Fin d → Fin (Mgrid j₀)) : ℝ) ≤
      ((m : ℝ) + 1) ^ d * (2 : ℝ) ^ (d * j₀) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    have hM_le : (Mgrid j₀ : ℝ) ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ j₀ := by
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ (m : ℝ) * (2 : ℝ) ^ j₀ by positivity)
      have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ j₀ := one_le_pow₀ (by norm_num)
      dsimp only [Mgrid]; linarith
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le d).trans_eq ?_
    rw [mul_pow, ← pow_mul, mul_comm j₀ d]
  calc μ.real (⋃ j₀ ∈ Finset.Icc lo hi, ⋃ p : Fin d → Fin (Mgrid j₀), badPt j₀ p)
      ≤ ∑ j₀ ∈ Finset.Icc lo hi, μ.real (⋃ p : Fin d → Fin (Mgrid j₀), badPt j₀ p) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j₀ ∈ Finset.Icc lo hi, ∑ p : Fin d → Fin (Mgrid j₀), μ.real (badPt j₀ p) :=
        Finset.sum_le_sum fun j₀ _ ↦ measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j₀ ∈ Finset.Icc lo hi,
          (2 * ((m : ℝ) + 1) ^ d) * (2 : ℝ) ^ (-(d : ℝ) * (lo : ℝ)) := by
        refine Finset.sum_le_sum fun j₀ hj₀ ↦ ?_
        have hsum_p : ∑ p : Fin d → Fin (Mgrid j₀), μ.real (badPt j₀ p) ≤
            (Fintype.card (Fin d → Fin (Mgrid j₀)) : ℝ) *
              (2 * (2 : ℝ) ^ (-2 * (d : ℝ) * (j₀ : ℝ))) :=
          (Finset.sum_le_sum fun p _ ↦ hbad j₀ hj₀ p).trans_eq (by simp [Mgrid])
        refine hsum_p.trans ?_
        have hpow_comb : (2 : ℝ) ^ (d * j₀) * (2 : ℝ) ^ (-2 * (d : ℝ) * (j₀ : ℝ)) =
            (2 : ℝ) ^ (-(d : ℝ) * (j₀ : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) (d * j₀), ← Real.rpow_add zero_lt_two, Nat.cast_mul]
          congr 1; ring
        have hpow_mono : (2 : ℝ) ^ (-(d : ℝ) * (j₀ : ℝ)) ≤ (2 : ℝ) ^ (-(d : ℝ) * (lo : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have hle : (lo : ℝ) ≤ (j₀ : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hj₀).1
            simpa [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)))
        calc (Fintype.card (Fin d → Fin (Mgrid j₀)) : ℝ) *
                (2 * (2 : ℝ) ^ (-2 * (d : ℝ) * (j₀ : ℝ)))
            ≤ (((m : ℝ) + 1) ^ d * (2 : ℝ) ^ (d * j₀)) *
                (2 * (2 : ℝ) ^ (-2 * (d : ℝ) * (j₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right (hcard_p j₀) (by positivity)
          _ = (2 * ((m : ℝ) + 1) ^ d) *
                ((2 : ℝ) ^ (d * j₀) * (2 : ℝ) ^ (-2 * (d : ℝ) * (j₀ : ℝ))) := by ring
          _ = (2 * ((m : ℝ) + 1) ^ d) * (2 : ℝ) ^ (-(d : ℝ) * (j₀ : ℝ)) := by rw [hpow_comb]
          _ ≤ (2 * ((m : ℝ) + 1) ^ d) * (2 : ℝ) ^ (-(d : ℝ) * (lo : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_mono (by positivity)
    _ ≤ (2 * ((m : ℝ) + 1) ^ d) * (((hi : ℝ) + 1) * (2 : ℝ) ^ (-(d : ℝ) * (lo : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        have hcard_j : (((hi + 1 - lo : ℕ) : ℝ)) ≤ (hi : ℝ) + 1 := by
          exact_mod_cast Nat.sub_le (hi + 1) lo
        have hle := mul_le_mul_of_nonneg_right hcard_j (show 0 ≤ (2 * ((m : ℝ) + 1) ^ d) *
            (2 : ℝ) ^ (-(d : ℝ) * (lo : ℝ)) by positivity)
        linarith

/-! ### 2. Almost-Sure Fluctuation Bound on Rational Neighborhoods -/

/-- Almost-sure Giné–Guillou empirical-process fluctuation bound for `rateSeq d j n *
|D_n(u) - D_n(u_p)|` uniformly over dyadic grid neighborhoods `|(2^j₀) u - (2^j₀) u_p| ≤ m⁻¹`
restricted to rational rescaled points `(2^j₀) u ∈ ℚ^d`. -/
theorem ae_eventually_fluc_rat_rateSeq_estDn_le
    {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B)
    {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c)
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure)
    {lam : ℝ} (hlam : 1 < lam) :
    ∃ C_fluc : ℝ, 0 ≤ C_fluc ∧ ∀ (m : ℕ), 1 ≤ m → ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop,
      ∀ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1))) (j (dyadicBlock lam k)),
      ∀ p : Fin d → Fin (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)),
      ∀ n ∈ Finset.Icc (dyadicBlock lam (k - 1)) (dyadicBlock lam k), j n = j₀ →
      ∀ u : Fin d → ℝ,
        (∀ coord : Fin d, ∃ q : ℚ, (q : ℝ) = (2 : ℝ) ^ j₀ * u coord) →
        (∀ coord : Fin d,
          |(2 : ℝ) ^ j₀ * u coord -
            (2 : ℝ) ^ j₀ * gridPoint (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)) p coord| ≤
            (m : ℝ)⁻¹) →
        rateSeq d j n *
          |estDn μ d φ (j n) n F X ω u -
            estDn μ d φ (j n) n F X ω
              (gridPoint (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)) p)| ≤
          C_fluc * Real.sqrt (lam * copulaSupNorm d c) * (m : ℝ)⁻¹ := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨_, _, ⟨M_raw, _, _, _, hΦM_raw, _⟩, _, _⟩ := (WaveletH2_def φ Φ).mp h2
  let M_K : ℝ := max 1 M_raw
  have hMK_ge1 : 1 ≤ M_K := le_max_left 1 M_raw
  have hΦM : ∀ z : ℝ, Φ z ≤ M_K := fun z ↦ (hΦM_raw z).trans (le_max_right 1 M_raw)
  have habs : ∀ x w : Fin d → ℝ, |tensorKernelZ d φ x w| ≤ M_K ^ d := fun x w ↦
    abs_tensorKernelZ_le h2 hΦM x w
  obtain ⟨L_K, hLK_nn, hLK⟩ := abs_tensorKernelZ_sub_le h1 (d := d)
  let U₀ : ℝ := 4 * M_K ^ d
  have hU₀_ge4 : 4 ≤ U₀ := by
    have h1pow : 1 ≤ M_K ^ d := one_le_pow₀ hMK_ge1
    dsimp only [U₀]; linarith
  have hU₀_pos : 0 < U₀ := by linarith
  let C_cov : ℝ := (1 + 8 * L_K / U₀) ^ d
  let D₀ : ℝ := max 1 ((2 * ((B : ℝ) + 1)) ^ d * L_K ^ 2)
  have hD₀_ge : (2 * ((B : ℝ) + 1)) ^ d * L_K ^ 2 ≤ D₀ := le_max_right _ _
  have hD₀_ge1 : 1 ≤ D₀ := le_max_left _ _
  have hD₀_pos : 0 < D₀ := by linarith
  let A₀ : ℝ := max 2 (max (ProbabilityTheory.gineGuillouThresholdConst C_cov (d : ℝ))
    (Real.sqrt (8 / ProbabilityTheory.gineGuillouDecayConst C_cov (d : ℝ) 1)))
  have hA₀_ge2 : 2 ≤ A₀ := le_max_left _ _
  have hA₀_thr : ProbabilityTheory.gineGuillouThresholdConst C_cov (d : ℝ) ≤ A₀ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hA₀_dec : 8 ≤ ProbabilityTheory.gineGuillouDecayConst C_cov (d : ℝ) 1 * A₀ ^ 2 := by
    have hdec_pos : 0 < ProbabilityTheory.gineGuillouDecayConst C_cov (d : ℝ) 1 :=
      ProbabilityTheory.gineGuillouDecayConst_pos C_cov (d : ℝ) 1
    have hrt : Real.sqrt (8 / ProbabilityTheory.gineGuillouDecayConst C_cov (d : ℝ) 1) ≤ A₀ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hsq : 8 / ProbabilityTheory.gineGuillouDecayConst C_cov (d : ℝ) 1 ≤ A₀ ^ 2 := by
      calc 8 / ProbabilityTheory.gineGuillouDecayConst C_cov (d : ℝ) 1
          = (Real.sqrt (8 / ProbabilityTheory.gineGuillouDecayConst C_cov (d : ℝ) 1)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ A₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    exact (div_le_iff₀' hdec_pos).mp hsq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hc_ge1 : 1 ≤ copulaSupNorm d c := one_le_copulaSupNorm hc_dens hc_bdd
  have hc_pos : 0 < copulaSupNorm d c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A₀ * Real.sqrt D₀, by positivity, fun m hm ↦ ?_⟩
  let δ_m : ℝ := (m : ℝ)⁻¹
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hδm_pos : 0 < δ_m := inv_pos.mpr hm_pos
  have hδm_le1 : δ_m ≤ 1 := inv_le_one_of_one_le₀ hm_ge1
  let σsq (j₀ : ℕ) : ℝ := copulaSupNorm d c * D₀ * δ_m ^ 2 * ((2 : ℝ) ^ (d * j₀))⁻¹
  let σ (j₀ : ℕ) : ℝ := Real.sqrt (σsq j₀)
  have hσ_pos (j₀ : ℕ) : 0 < σ j₀ := Real.sqrt_pos.mpr (by dsimp only [σsq]; positivity)
  let thr_j : ℝ := max 16 (max (U₀ ^ 2 / (copulaSupNorm d c * D₀ * δ_m ^ 2))
    (((copulaSupNorm d c * D₀) / U₀ ^ 2) ^ 2))
  let δ_gg : ℝ := (copulaSupNorm d c * D₀ * δ_m ^ 2) / (A₀ ^ 2 * U₀ ^ 2 * (d : ℝ) * Real.log 2)
  have hδgg_pos : 0 < δ_gg := by positivity
  have h_ev_j₀ : ∀ᶠ k : ℕ in atTop, thr_j ≤ (2 : ℝ) ^ (d * j (dyadicBlock lam (k - 1))) := by
    have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (d * j (dyadicBlock lam (k - 1)))) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_atTop_atTop.mpr fun N ↦ by
          obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp (hj.tendsto_j_dyadicBlock_pred hlam)) N
          exact ⟨K, fun k hk ↦ le_trans (hK k hk) (Nat.le_mul_of_pos_left _ (NeZero.pos d))⟩)
    exact htend.eventually (eventually_ge_atTop thr_j)
  have h_ev_all : ∀ᶠ k : ℕ in atTop,
      1 ≤ k ∧ 1 ≤ j (dyadicBlock lam (k - 1)) ∧
      thr_j ≤ (2 : ℝ) ^ (d * j (dyadicBlock lam (k - 1))) ∧
      (dyadicBlock lam k : ℝ) / (dyadicBlock lam (k - 1) : ℝ) ≤ lam * (1 + 1) ∧
      (j (dyadicBlock lam k) : ℝ) * (2 : ℝ) ^ (d * j (dyadicBlock lam k)) /
        (dyadicBlock lam k : ℝ) ≤ δ_gg :=
    (eventually_ge_atTop 1).and (((hj.tendsto_j_dyadicBlock_pred hlam).eventually
      (eventually_ge_atTop 1)).and (h_ev_j₀.and
      ((eventually_dyadicBlock_div_le hlam one_pos).and
        (hj.eventually_j_mul_two_pow_div_le hlam hδgg_pos))))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp h_ev_all
  let Mgrid (j₀ : ℕ) : ℕ := Nat.ceil ((m : ℝ) * (2 : ℝ) ^ j₀)
  let w_p (j₀ : ℕ) (p : Fin d → Fin (Mgrid j₀)) : Fin d → ℝ :=
    fun coord ↦ (2 : ℝ) ^ j₀ * gridPoint (Mgrid j₀) p coord
  let K (j₀ : ℕ) (p : Fin d → Fin (Mgrid j₀)) : Set (Fin d → ℝ) :=
    {w | (∀ coord : Fin d, |w coord - w_p j₀ p coord| ≤ δ_m) ∧
      ∀ coord : Fin d, ∃ q : ℚ, (q : ℝ) = w coord}
  let Φ_mean (j₀ : ℕ) (w s : Fin d → ℝ) : ℝ :=
    tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') w -
      ∫ s', tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') w ∂C.measure
  let thr (k j₀ : ℕ) : ℝ :=
    A₀ * Real.sqrt ((dyadicBlock lam k : ℝ) * σsq j₀ * Real.log (U₀ / σ j₀))
  let badPt (k j₀ : ℕ) (p : Fin d → Fin (Mgrid j₀)) : Set Ω :=
    {ω | ∃ n ≤ dyadicBlock lam k, thr k j₀ < ⨆ w : ↥(K j₀ p), |∑ i ∈ Finset.range n,
      (Φ_mean j₀ w.1 (fun m' ↦ F m' (X i ω m')) -
        Φ_mean j₀ (w_p j₀ p) (fun m' ↦ F m' (X i ω m')))|}
  let E (k : ℕ) : Set Ω :=
    if K₀ ≤ k then
      ⋃ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1))) (j (dyadicBlock lam k)),
        ⋃ p : Fin d → Fin (Mgrid j₀), badPt k j₀ p
    else ∅
  have htail (k : ℕ) (hk : K₀ ≤ k) (j₀ : ℕ)
      (hj₀ : j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1))) (j (dyadicBlock lam k)))
      (p : Fin d → Fin (Mgrid j₀)) :
      Real.log (U₀ / σ j₀) ≤ (d : ℝ) * (j₀ : ℝ) * Real.log 2 ∧
        μ.real (badPt k j₀ p) ≤ 2 * (2 : ℝ) ^ (-2 * (d : ℝ) * (j₀ : ℝ)) := by
    obtain ⟨_, _, hthr_pow, _, hrat⟩ := hK₀ k hk
    rw [Finset.mem_Icc] at hj₀
    have hnk_pos_nat : 0 < dyadicBlock lam k := dyadicBlock_pos hlam.le k
    have hnk_pos : (0 : ℝ) < (dyadicBlock lam k : ℝ) := Nat.cast_pos.mpr hnk_pos_nat
    have h2pow_ge : thr_j ≤ (2 : ℝ) ^ (d * j₀) := hthr_pow.trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d hj₀.1))
    have h2pow_16 : (16 : ℝ) ≤ (2 : ℝ) ^ (d * j₀) := (le_max_left _ _).trans h2pow_ge
    have h2pow_log : U₀ ^ 2 / (copulaSupNorm d c * D₀ * δ_m ^ 2) ≤ (2 : ℝ) ^ (d * j₀) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans h2pow_ge
    have h2pow_dec : ((copulaSupNorm d c * D₀) / U₀ ^ 2) ^ 2 ≤ (2 : ℝ) ^ (d * j₀) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans h2pow_ge
    have hrat_j₀ : (j₀ : ℝ) * (2 : ℝ) ^ (d * j₀) / (dyadicBlock lam k : ℝ) ≤ δ_gg := by
      have hpow_le : (j₀ : ℝ) * (2 : ℝ) ^ (d * j₀) ≤
          (j (dyadicBlock lam k) : ℝ) * (2 : ℝ) ^ (d * j (dyadicBlock lam k)) :=
        mul_le_mul (Nat.cast_le.mpr hj₀.2)
          (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d hj₀.2))
          (by positivity) (by positivity)
      exact (div_le_div_of_nonneg_right hpow_le hnk_pos.le).trans hrat
    exact fluc_local_box_tail_le h1 hc_dens hc_bdd hX_meas hX_indep hF_meas hU_law
      hMK_ge1 habs hLK_nn hLK hD₀_ge hD₀_ge1 hA₀_ge2 hA₀_thr hA₀_dec hδm_pos hδm_le1
      (dyadicBlock lam k) j₀ (w_p j₀ p) hnk_pos_nat h2pow_16 h2pow_log h2pow_dec hrat_j₀
  have hE_bound (k : ℕ) : μ.real (E k) ≤
      (2 * ((m : ℝ) + 1) ^ d) * (((j (dyadicBlock lam k) : ℝ) + 1) *
        (2 : ℝ) ^ (-(d : ℝ) * (j (dyadicBlock lam (k - 1)) : ℝ))) := by
    by_cases hk : K₀ ≤ k
    · have hE_eq : E k = ⋃ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1)))
          (j (dyadicBlock lam k)), ⋃ p : Fin d → Fin (Mgrid j₀), badPt k j₀ p :=
        ite_eq_left_iff.mpr fun hnot ↦ (hnot hk).elim
      rw [hE_eq]
      exact union_bound_fluc_badPt μ _ _ (badPt k)
        fun j₀ hj₀ p ↦ (htail k hk j₀ hj₀ p).2
    · rw [show E k = ∅ from ite_eq_right_iff.mpr fun hle ↦ (hk hle).elim, measureReal_empty]
      positivity
  have hE_sum : Summable (fun k : ℕ ↦ μ.real (E k)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hE_bound
      ((hj.summable_j_mul_two_pow_neg hlam hd_pos).mul_left _)
  have hBC : ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ω ∉ E k :=
    ae_eventually_notMem
      ((ProbabilityTheory.tsum_measure_ne_top_iff_summable_measureReal E).mpr hE_sum)
  have hψ_int (j₀ : ℕ) (v : Fin d → ℝ) : Integrable
      (fun s : Fin d → ℝ ↦ tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') v) C.measure :=
    Integrable.of_bound
      ((measurable_tensorKernelZ_fst h1 v).comp
        (measurable_pi_iff.mpr fun m' ↦
          measurable_const.mul (measurable_pi_apply m'))).aestronglyMeasurable
      (M_K ^ d) (Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using habs _ v)
  filter_upwards [hBC] with ω hω
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨max K₀ K₁, fun k hk j₀ hj₀ p n hn hjn u hu_rat hu_box ↦ ?_⟩
  have hk0 : K₀ ≤ k := (le_max_left K₀ K₁).trans hk
  obtain ⟨_, hj1, hthr_pow, hdiv, _⟩ := hK₀ k hk0
  have hωk : ω ∉ E k := hK₁ k ((le_max_right K₀ K₁).trans hk)
  rw [show E k = ⋃ j₀ ∈ Finset.Icc (j (dyadicBlock lam (k - 1))) (j (dyadicBlock lam k)),
      ⋃ p : Fin d → Fin (Mgrid j₀), badPt k j₀ p from
    ite_eq_left_iff.mpr fun hnot ↦ (hnot hk0).elim] at hωk
  simp only [mem_iUnion, not_exists] at hωk
  have hn_le_nk : n ≤ dyadicBlock lam k := (Finset.mem_Icc.mp hn).2
  have hiSup_le : ⨆ w : ↥(K j₀ p), |∑ i ∈ Finset.range n,
      (Φ_mean j₀ w.1 (fun m' ↦ F m' (X i ω m')) -
        Φ_mean j₀ (w_p j₀ p) (fun m' ↦ F m' (X i ω m')))| ≤ thr k j₀ :=
    not_lt.mp fun hgt ↦ hωk j₀ hj₀ p ⟨n, hn_le_nk, hgt⟩
  let w_u : Fin d → ℝ := fun coord ↦ (2 : ℝ) ^ j₀ * u coord
  have hbdd := bddAbove_abs_sum_fluc' M_K habs j₀ n (w_p j₀ p)
    (fun w : ↥(K j₀ p) ↦ w.1) (fun i m' ↦ F m' (X i ω m')) (hψ_int j₀)
  have hsum_le : |∑ i ∈ Finset.range n, (Φ_mean j₀ w_u (fun m' ↦ F m' (X i ω m')) -
      Φ_mean j₀ (w_p j₀ p) (fun m' ↦ F m' (X i ω m')))| ≤ thr k j₀ :=
    (le_ciSup hbdd ⟨w_u, ⟨hu_box, hu_rat⟩⟩).trans hiSup_le
  have hj₀_mem := Finset.mem_Icc.mp hj₀
  have hj₀_pos : 0 < j₀ := lt_of_lt_of_le Nat.zero_lt_one (hj1.trans hj₀_mem.1)
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (dyadicBlock_pos hlam.le (k - 1))
    (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hnkm1_pos : (0 : ℝ) < (dyadicBlock lam (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (dyadicBlock_pos hlam.le (k - 1))
  have hnk_pos : (0 : ℝ) < (dyadicBlock lam k : ℝ) :=
    Nat.cast_pos.mpr (dyadicBlock_pos hlam.le k)
  have hnk_div : (dyadicBlock lam k : ℝ) / (n : ℝ) ≤ lam * (1 + 1) :=
    (div_le_div_of_nonneg_left hnk_pos.le hnkm1_pos
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)).trans hdiv
  have h2pow_ge : thr_j ≤ (2 : ℝ) ^ (d * j₀) := hthr_pow.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d hj₀_mem.1))
  have hσ_half : σ j₀ ≤ U₀ / 2 := sigma_le_half_U0 hU₀_pos hc_pos.le hD₀_pos.le hδm_pos hδm_le1
    ((le_max_left _ _).trans h2pow_ge)
    (((le_max_right _ _).trans (le_max_right _ _)).trans h2pow_ge)
  have hlog_nn : 0 ≤ Real.log (U₀ / σ j₀) :=
    Real.log_nonneg ((one_le_div (hσ_pos j₀)).mpr (by linarith))
  have hlog_le : Real.log (U₀ / σ j₀) ≤ (d : ℝ) * (j₀ : ℝ) * Real.log 2 :=
    (htail k hk0 j₀ hj₀ p).1
  have hdiff_eq : estDn μ d φ (j n) n F X ω u -
      estDn μ d φ (j n) n F X ω (gridPoint (Mgrid j₀) p) =
      ((2 : ℝ) ^ (d * j₀) / (n : ℝ)) * ∑ i ∈ Finset.range n,
        (Φ_mean j₀ w_u (fun m' ↦ F m' (X i ω m')) -
          Φ_mean j₀ (w_p j₀ p) (fun m' ↦ F m' (X i ω m'))) := by
    rw [hjn, estDn_eq_sum_centeredKernel h1 hX_meas hF_meas hU_law j₀ n ω u,
      estDn_eq_sum_centeredKernel h1 hX_meas hF_meas hU_law j₀ n ω (gridPoint (Mgrid j₀) p),
      ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [centeredKernel_apply]
    rfl
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
  calc rateSeq d j n * (((2 : ℝ) ^ (d * j₀) / (n : ℝ)) *
        |∑ i ∈ Finset.range n, (Φ_mean j₀ w_u (fun m' ↦ F m' (X i ω m')) -
          Φ_mean j₀ (w_p j₀ p) (fun m' ↦ F m' (X i ω m')))|)
      ≤ rateSeq d j n * (((2 : ℝ) ^ (d * j₀) / (n : ℝ)) * thr k j₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
          (by rw [rateSeq_apply]; exact Real.sqrt_nonneg _)
    _ ≤ (A₀ * Real.sqrt D₀) * Real.sqrt (lam * copulaSupNorm d c) * δ_m :=
        rateSeq_mul_fluc_thr_le j hd_pos hj₀_pos hn_pos hnk_pos hjn (zero_le_one.trans hlam.le)
          hc_pos.le hD₀_pos.le (by positivity) hδm_pos hnk_div hlog_nn hlog_le

end Papers.arxiv_2303_05627
