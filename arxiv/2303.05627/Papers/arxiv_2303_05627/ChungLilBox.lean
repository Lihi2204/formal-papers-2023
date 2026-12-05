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

public import Papers.arxiv_2303_05627.Estimators
public import Papers.arxiv_2303_05627.Hypotheses

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.EmpiricalProcess.MaximalBernsteinBousquet
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dyadic Resolution Summability and Uniform Empirical Box-Occupancy Bound

This module establishes the dyadic-2 summability consequences of `ResolutionH4` and the uniform
empirical box-occupancy bound (`ae_eventually_box_occupancy_le`) via maximal Bernstein
concentration and the first Borel–Cantelli lemma.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2303_05627

private theorem resolutionH4_dyadic_two_props {d : ℕ} {j : ℕ → ℕ} (hj : ResolutionH4 d j) :
    (∀ᶠ k : ℕ in atTop, 1 ≤ j (2 ^ (k - 1)) ∧ j (2 ^ k) ≤ k ∧
      (j (2 ^ k) : ℝ) * (2 : ℝ) ^ ((d + 1) * j (2 ^ k)) ≤ (2 ^ k : ℝ)) ∧
    Summable (fun k : ℕ ↦
      ((j (2 ^ k) : ℝ) + 1) * (2 : ℝ) ^ (-4 * (j (2 ^ (k - 1)) : ℝ))) := by
  obtain ⟨hj_mono, hj_top, hj_ratio, hj_log⟩ := (ResolutionH4_def d j).mp hj
  have hpow_top : Tendsto (fun k : ℕ ↦ (2 ^ k : ℕ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mp (by
      simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  have hpred_top : Tendsto (fun k : ℕ ↦ (2 ^ (k - 1) : ℕ)) atTop atTop :=
    hpow_top.comp (tendsto_sub_atTop_nat 1)
  have hev1 : ∀ᶠ k : ℕ in atTop, 1 ≤ j (2 ^ (k - 1)) ∧ j (2 ^ k) ≤ k ∧
      (j (2 ^ k) : ℝ) * (2 : ℝ) ^ ((d + 1) * j (2 ^ k)) ≤ (2 ^ k : ℝ) := by
    have h1 := hpred_top.eventually (hj_top.eventually_ge_atTop 1)
    have h2 := hpow_top.eventually (hj_ratio.eventually (eventually_ge_atTop 1))
    filter_upwards [h1, h2, eventually_ge_atTop 1] with k hk1 hk2 _
    have hj_ge1 : 1 ≤ j (2 ^ k) :=
      hk1.trans (hj_mono (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hrat : (j (2 ^ k) : ℝ) * (2 : ℝ) ^ ((d + 1) * j (2 ^ k)) ≤ ((2 ^ k : ℕ) : ℝ) :=
      (one_le_div (by positivity)).mp hk2
    have h2j_le : (2 : ℝ) ^ (j (2 ^ k)) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) ^ (j (2 ^ k))
          ≤ 1 * (2 : ℝ) ^ ((d + 1) * j (2 ^ k)) := by
            rw [one_mul]
            exact pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ (j (2 ^ k) : ℝ) * (2 : ℝ) ^ ((d + 1) * j (2 ^ k)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hj_ge1) (by positivity)
        _ ≤ ((2 ^ k : ℕ) : ℝ) := hrat
        _ = (2 : ℝ) ^ k := by push_cast; rfl
    have hjk_le : j (2 ^ k) ≤ k := by
      by_contra hlt
      have : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (j (2 ^ k)) :=
        pow_le_pow_right₀ one_le_two (not_le.mp hlt)
      have : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ k := this.trans h2j_le
      linarith [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by rw [pow_succ'],
        show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
    exact ⟨hk1, hjk_le, by simpa using hrat⟩
  refine ⟨hev1, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := 3 / (2 * Real.log 2)
  have hev_log : ∀ᶠ k : ℕ in atTop,
      M * Real.log (k : ℝ) ≤ (j (2 ^ (k - 1)) : ℝ) := by
    have h_jlog := hpred_top.eventually (hj_log.eventually (eventually_ge_atTop (2 * M)))
    have h_k : ∀ᶠ k : ℕ in atTop,
        max 5 (((Real.log 2 / 2)⁻¹) ^ 2) ≤ (k : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [h_jlog, h_k, eventually_ge_atTop 5] with k hjk hk_big hk5
    have hk_sub : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
      linarith
    have hlog_n : (k : ℝ) * (Real.log 2 / 2) ≤ Real.log ((2 ^ (k - 1) : ℕ) : ℝ) := by
      push_cast; rw [Real.log_pow]; nlinarith
    have hlog_k_pos : 0 < Real.log (k : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hsq_k : ((Real.log 2 / 2)⁻¹) ^ 2 ≤ (k : ℝ) := (le_max_right _ _).trans hk_big
    have hhalf : (1 / 2 : ℝ) * Real.log (k : ℝ) ≤
        Real.log (Real.log ((2 ^ (k - 1) : ℕ) : ℝ)) := by
      have h1 := Real.log_le_log (by positivity : 0 < (k : ℝ) * (Real.log 2 / 2)) hlog_n
      rw [Real.log_mul (by positivity) (by positivity)] at h1
      have h2 := Real.log_le_log (by positivity) hsq_k
      rw [Real.log_pow, Nat.cast_ofNat, Real.log_inv] at h2
      linarith
    have hll_pos : 0 < Real.log (Real.log ((2 ^ (k - 1) : ℕ) : ℝ)) := by
      have : 16 ≤ 2 ^ (k - 1) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le this)
    have hj_ge := (le_div_iff₀ hll_pos).mp hjk
    calc M * Real.log (k : ℝ) = 2 * M * ((1 / 2 : ℝ) * Real.log (k : ℝ)) := by ring
      _ ≤ 2 * M * Real.log (Real.log ((2 ^ (k - 1) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hhalf (by dsimp only [M]; positivity)
      _ ≤ (j (2 ^ (k - 1)) : ℝ) := hj_ge
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hev1.and (hev_log.and (eventually_ge_atTop 5)))
  refine (summable_nat_add_iff K).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun m ↦ ?_) (((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective
      (add_left_injective K)).mul_left 2))
  obtain ⟨⟨_, hjk_le, _⟩, hlog_j, hk5⟩ := hK (m + K) (Nat.le_add_left K m)
  have hk_pos : (0 : ℝ) < ((m + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + K)
  have hnum : (j (2 ^ (m + K)) : ℝ) + 1 ≤ 2 * ((m + K : ℕ) : ℝ) := by
    have : (j (2 ^ (m + K)) : ℝ) ≤ ((m + K : ℕ) : ℝ) := by exact_mod_cast hjk_le
    have : (1 : ℝ) ≤ ((m + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + K)
    linarith
  have hexp_le : (2 : ℝ) ^ (-4 * (j (2 ^ ((m + K) - 1)) : ℝ)) ≤
      (((m + K : ℕ) : ℝ) ^ 3)⁻¹ := by
    have h4 : 3 * Real.log ((m + K : ℕ) : ℝ) ≤
        4 * (j (2 ^ ((m + K) - 1)) : ℝ) * Real.log 2 := by
      have hm := mul_le_mul_of_nonneg_left hlog_j (by positivity : 0 ≤ 4 * Real.log 2)
      have hM : 4 * Real.log 2 * M = 6 := by
        dsimp only [M]; have : Real.log 2 ≠ 0 := hlog2.ne'; field_simp; norm_num
      have hm' : 6 * Real.log ((m + K : ℕ) : ℝ) ≤
          4 * (j (2 ^ ((m + K) - 1)) : ℝ) * Real.log 2 := by
        rw [← mul_assoc, hM] at hm; exact hm.trans_eq (by ring)
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + K) :
        (1 : ℝ) ≤ ((m + K : ℕ) : ℝ))]
    rw [Real.rpow_def_of_pos two_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos hk_pos,
      ← Real.exp_neg, Real.exp_le_exp]
    linarith [show Real.log 2 * (-4 * (j (2 ^ ((m + K) - 1)) : ℝ)) =
        -(4 * (j (2 ^ ((m + K) - 1)) : ℝ) * Real.log 2) by ring,
      show Real.log ((m + K : ℕ) : ℝ) * ((3 : ℕ) : ℝ) = 3 * Real.log ((m + K : ℕ) : ℝ) by
        norm_num; ring]
  calc ((j (2 ^ (m + K)) : ℝ) + 1) * (2 : ℝ) ^ (-4 * (j (2 ^ ((m + K) - 1)) : ℝ))
      ≤ (2 * ((m + K : ℕ) : ℝ)) * (((m + K : ℕ) : ℝ) ^ 3)⁻¹ :=
        mul_le_mul hnum hexp_le (by positivity) (by positivity)
    _ = 2 * (((m + K : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp [hk_pos.ne']

/-- **Uniform empirical box-occupancy bound**: for `0 < d`, `ResolutionH4 d j`, bounded copula
density `c`, and i.i.d. observations `X`, almost surely eventually every small `2^{-j n}` cube of
radius `(B + 1) 2^{-j n}` around `u ∈ [0, 1]ᵈ` contains at most `C_occ * n * 2^{-d j n}`
points `F(X_i)`. -/
theorem ae_eventually_box_occupancy_le
    {d B : ℕ} [NeZero d] {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) :
    ∃ C_occ : ℝ, 0 < C_occ ∧ ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ u ∈ unitClosedCube d,
      (((Finset.range n).filter (fun i ↦
        ∀ m : Fin d, |F m (X i ω m) - u m| ≤ ((B : ℝ) + 1) * (2 : ℝ) ^ (-(j n : ℤ)))).card :
          ℝ) ≤ C_occ * (n : ℝ) * (2 : ℝ) ^ (-(d * j n : ℤ)) := by
  let M_c : ℝ := max (copulaSupNorm d c) 1
  have hMc_pos : 0 < M_c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R_box : ℝ := (B : ℝ) + 2
  have hR_pos : 0 < R_box := by dsimp only [R_box]; positivity
  let K_box : ℝ := M_c * (2 * R_box) ^ d
  have hK_pos : 0 < K_box := by positivity
  let A_e : ℝ := max (4 * K_box) (4 * ((d : ℝ) + 2) * Real.log 2)
  have hAe_pos : 0 < A_e := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let g (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) (m : Fin d) : ℝ :=
    ((p m : ℝ) + 1 / 2) / (2 : ℝ) ^ j₀
  let Box (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) : Set (Fin d → ℝ) :=
    Set.pi Set.univ fun m ↦
      Set.Icc (g j₀ p m - R_box * (2 : ℝ) ^ (-(j₀ : ℤ)))
        (g j₀ p m + R_box * (2 : ℝ) ^ (-(j₀ : ℤ)))
  have hBox_meas (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) : MeasurableSet (Box j₀ p) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hBox_prob (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) :
      C.measure.real (Box j₀ p) ≤ K_box * (2 : ℝ) ^ (-(d * j₀ : ℤ)) := by
    have hvol : (volume (Box j₀ p)).toReal = (2 * R_box) ^ d * (2 : ℝ) ^ (-(d * j₀ : ℤ)) := by
      dsimp only [Box]
      rw [volume_pi_pi, ENNReal.toReal_prod]
      have h1d (m : Fin d) :
          (volume (Set.Icc (g j₀ p m - R_box * (2 : ℝ) ^ (-(j₀ : ℤ)))
            (g j₀ p m + R_box * (2 : ℝ) ^ (-(j₀ : ℤ))))).toReal =
            2 * R_box * (2 : ℝ) ^ (-(j₀ : ℤ)) := by
        have hnn : 0 ≤ (g j₀ p m + R_box * (2 : ℝ) ^ (-(j₀ : ℤ))) -
            (g j₀ p m - R_box * (2 : ℝ) ^ (-(j₀ : ℤ))) := by
          have : 0 ≤ R_box * (2 : ℝ) ^ (-(j₀ : ℤ)) := by positivity
          linarith
        rw [Real.volume_Icc, ENNReal.toReal_ofReal hnn]; ring
      simp_rw [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      congr 1
      rw [zpow_neg, zpow_neg, ← Nat.cast_mul, zpow_natCast, zpow_natCast, inv_pow, ← pow_mul,
        mul_comm j₀ d]
    rw [← integral_indicator_one (hBox_meas j₀ p), hc_dens.integral_eq]
    have hmono : ∫ s in unitOpenCube d, (Box j₀ p).indicator (1 : (Fin d → ℝ) → ℝ) s * c s ≤
        ∫ s in unitOpenCube d, M_c * (Box j₀ p).indicator (1 : (Fin d → ℝ) → ℝ) s := by
      refine setIntegral_mono_on ?_ ?_ (measurableSet_unitOpenCube d) fun s hs ↦ ?_
      · refine hc_dens.integrable_mul ?_
        exact (integrable_const (1 : ℝ)).indicator (hBox_meas j₀ p)
      · exact ((integrableOn_const (C := (1 : ℝ)) (hs := by
          rw [volume_unitOpenCube]; exact ENNReal.one_ne_top)).mono'
          ((measurable_const.indicator (hBox_meas j₀ p)).aestronglyMeasurable.restrict)
          (Eventually.of_forall fun s ↦ by
            by_cases h : s ∈ Box j₀ p
            · rw [Set.indicator_of_mem h]; change ‖(1 : ℝ)‖ ≤ 1; norm_num
            · simp [h])).const_mul M_c
      · by_cases hsB : s ∈ Box j₀ p
        · simp only [Set.indicator_of_mem hsB, Pi.one_apply, mul_one, one_mul]
          exact ((abs_of_nonneg (hc_dens.nonneg s)).symm.trans_le
            (le_copulaSupNorm hc_bdd hs)).trans (le_max_left _ _)
        · simp [hsB]
    refine hmono.trans ?_
    rw [integral_const_mul]
    have hvol_le : (volume (Box j₀ p ∩ unitOpenCube d)).toReal ≤ (volume (Box j₀ p)).toReal :=
      ENNReal.toReal_mono (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne
        (measure_mono Set.inter_subset_left)
    calc M_c * ∫ s in unitOpenCube d, (Box j₀ p).indicator (1 : (Fin d → ℝ) → ℝ) s
        = M_c * (volume (Box j₀ p ∩ unitOpenCube d)).toReal := by
          rw [setIntegral_indicator (hBox_meas j₀ p), Set.inter_comm]
          simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      _ ≤ M_c * (volume (Box j₀ p)).toReal := mul_le_mul_of_nonneg_left hvol_le hMc_pos.le
      _ = K_box * (2 : ℝ) ^ (-(d * j₀ : ℤ)) := by rw [hvol]; dsimp only [K_box]; ring
  have h_cover (j₀ : ℕ) {u : Fin d → ℝ} (hu : u ∈ unitClosedCube d) :
      ∃ p : Fin d → Fin (2 ^ j₀), ∀ m : Fin d, |u m - g j₀ p m| ≤ (2 : ℝ) ^ (-(j₀ : ℤ)) := by
    have hpow_pos : 1 ≤ 2 ^ j₀ := Nat.one_le_pow j₀ 2 (by norm_num)
    refine ⟨fun m ↦ ⟨min (Nat.floor ((2 : ℝ) ^ j₀ * u m)) (2 ^ j₀ - 1), by omega⟩, fun m ↦ ?_⟩
    have hum := mem_unitClosedCube.mp hu m
    let idx : ℕ := min (Nat.floor ((2 : ℝ) ^ j₀ * u m)) (2 ^ j₀ - 1)
    have hidx_le : (idx : ℝ) ≤ (2 : ℝ) ^ j₀ * u m := by
      dsimp only [idx]
      exact (Nat.cast_le.mpr (min_le_left _ _)).trans
        (Nat.floor_le (mul_nonneg (by positivity) hum.1))
    have h_lt : (2 : ℝ) ^ j₀ * u m ≤ (idx : ℝ) + 1 := by
      dsimp only [idx]
      rcases le_or_gt (Nat.floor ((2 : ℝ) ^ j₀ * u m)) (2 ^ j₀ - 1) with hle | hgt
      · rw [min_eq_left hle]; exact (Nat.lt_floor_add_one _).le
      · rw [min_eq_right hgt.le, Nat.cast_sub hpow_pos, Nat.cast_one]
        simpa [sub_add_cancel] using
          mul_le_mul_of_nonneg_left hum.2 (by positivity : (0 : ℝ) ≤ 2 ^ j₀)
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j₀ := by positivity
    rw [show g j₀ (fun m ↦ ⟨idx, by omega⟩) m = ((idx : ℝ) + 1 / 2) / (2 : ℝ) ^ j₀ from rfl,
      zpow_neg, zpow_natCast, abs_le]
    constructor <;> rw [← mul_le_mul_iff_right₀ h2j_pos] <;> field_simp <;> linarith
  let ind (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) (i : ℕ) (ω : Ω) : ℝ :=
    (Box j₀ p).indicator (1 : (Fin d → ℝ) → ℝ) (fun m ↦ F m (X i ω m))
  let Z (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) (i : ℕ) (ω : Ω) : ℝ :=
    ind j₀ p i ω - C.measure.real (Box j₀ p)
  let e_bd (j₀ k : ℕ) : ℝ := A_e * (2 ^ k : ℝ) * (2 : ℝ) ^ (-(d * j₀ : ℤ))
  let E : ℕ → Set Ω := fun k ↦
    ⋃ j₀ ∈ Finset.Icc (j (2 ^ (k - 1))) (j (2 ^ k)),
      ⋃ p : Fin d → Fin (2 ^ j₀),
        {ω : Ω | ∃ n ≤ 2 ^ k, e_bd j₀ k < |∑ i ∈ Finset.range n, Z j₀ p i ω|}
  have hU_meas (i : ℕ) : Measurable (fun ω m ↦ F m (X i ω m)) :=
    measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp ((measurable_pi_apply m).comp (hX_meas i))
  have hZ_meas (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) (i : ℕ) : Measurable (Z j₀ p i) :=
    ((measurable_const.indicator (hBox_meas j₀ p)).comp (hU_meas i)).sub measurable_const
  have hpre (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) (i : ℕ) : (fun ω ↦ ind j₀ p i ω) =
      ((fun ω m ↦ F m (X i ω m)) ⁻¹' Box j₀ p).indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h : (fun m ↦ F m (X i ω m)) ∈ Box j₀ p <;> simp [ind, h]
  have hint1 (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) (i : ℕ) :
      Integrable (fun ω ↦ ind j₀ p i ω) μ := by
    rw [hpre]
    exact (integrable_const (1 : ℝ)).indicator ((hU_meas i) (hBox_meas j₀ p))
  have hint_eq (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) (i : ℕ) :
      ∫ ω, ind j₀ p i ω ∂μ = C.measure.real (Box j₀ p) := by
    rw [hpre, integral_indicator_one ((hU_meas i) (hBox_meas j₀ p)),
      ← map_measureReal_apply (hU_meas i) (hBox_meas j₀ p), hU_law i]
  have hZ_indep (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) :
      ProbabilityTheory.iIndepFun (Z j₀ p) μ :=
    hX_indep.comp (fun _ x ↦
      (Box j₀ p).indicator (1 : (Fin d → ℝ) → ℝ) (fun m ↦ F m (x m)) -
        C.measure.real (Box j₀ p))
      fun _ ↦ ((measurable_const.indicator (hBox_meas j₀ p)).comp
        (measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp (measurable_pi_apply m))).sub
          measurable_const
  have hZ_mean (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) (i : ℕ) : ∫ ω, Z j₀ p i ω ∂μ = 0 := by
    rw [show Z j₀ p i = fun ω ↦ ind j₀ p i ω - C.measure.real (Box j₀ p) from rfl,
      integral_sub (hint1 j₀ p i) (integrable_const _), hint_eq, integral_const, smul_eq_mul,
      probReal_univ, one_mul, sub_self]
  have hZ_bd (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) (i : ℕ) (ω : Ω) : |Z j₀ p i ω| ≤ 1 := by
    have h0 : 0 ≤ ind j₀ p i ω := by
      by_cases h : (fun m ↦ F m (X i ω m)) ∈ Box j₀ p <;> simp [ind, h]
    have h1 : ind j₀ p i ω ≤ 1 := by
      by_cases h : (fun m ↦ F m (X i ω m)) ∈ Box j₀ p <;> simp [ind, h]
    have hc0 : 0 ≤ C.measure.real (Box j₀ p) := measureReal_nonneg
    have hc1 : C.measure.real (Box j₀ p) ≤ 1 := measureReal_le_one
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hZ_sq (j₀ : ℕ) (p : Fin d → Fin (2 ^ j₀)) (i : ℕ) :
      ∫ ω, Z j₀ p i ω ^ 2 ∂μ ≤ K_box * (2 : ℝ) ^ (-(d * j₀ : ℤ)) := by
    have h_ind_le : ∫ ω, Z j₀ p i ω ^ 2 ∂μ ≤ ∫ ω, ind j₀ p i ω ∂μ := by
      have hsq (ω : Ω) : Z j₀ p i ω ^ 2 = (1 - 2 * C.measure.real (Box j₀ p)) * ind j₀ p i ω +
          C.measure.real (Box j₀ p) ^ 2 := by
        dsimp only [Z, ind]
        by_cases h : (fun m ↦ F m (X i ω m)) ∈ Box j₀ p
        · simp [h]; ring
        · simp [h]
      simp_rw [hsq]
      rw [integral_add ((hint1 j₀ p i).const_mul _) (integrable_const _), integral_const_mul,
        hint_eq, integral_const, smul_eq_mul, probReal_univ, one_mul]
      linarith [sq_nonneg (C.measure.real (Box j₀ p))]
    exact h_ind_le.trans ((hint_eq j₀ p i) ▸ hBox_prob j₀ p)
  obtain ⟨hev_dy, hsumm⟩ := resolutionH4_dyadic_two_props hj
  have hE_le : ∀ᶠ k : ℕ in atTop,
      μ.real (E k) ≤ 2 * ((j (2 ^ k) : ℝ) + 1) * (2 : ℝ) ^ (-4 * (j (2 ^ (k - 1)) : ℝ)) := by
    filter_upwards [hev_dy, eventually_ge_atTop 1] with k hk_dy hk1
    obtain ⟨hj_ge1, _, hrat⟩ := hk_dy
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hterm (j₀ : ℕ) (hj₀ : j₀ ∈ Finset.Icc (j (2 ^ (k - 1))) (j (2 ^ k))) :
        μ.real (⋃ p : Fin d → Fin (2 ^ j₀),
          {ω : Ω | ∃ n ≤ 2 ^ k, e_bd j₀ k < |∑ i ∈ Finset.range n, Z j₀ p i ω|}) ≤
          2 * (2 : ℝ) ^ (-4 * (j (2 ^ (k - 1)) : ℝ)) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      have h_bern (p : Fin d → Fin (2 ^ j₀)) :
          μ.real {ω : Ω | ∃ n ≤ 2 ^ k, e_bd j₀ k < |∑ i ∈ Finset.range n, Z j₀ p i ω|} ≤
            2 * (2 : ℝ) ^ (-(2 * ((d : ℝ) + 2) * (j₀ : ℝ))) := by
        let V : ℝ := (2 ^ k : ℝ) * (K_box * (2 : ℝ) ^ (-(d * j₀ : ℤ)))
        have hV_pos : 0 < V := by positivity
        have he_nn : 0 ≤ e_bd j₀ k := by dsimp only [e_bd]; positivity
        have hsumV : ∑ i ∈ Finset.range (2 ^ k), ∫ ω, Z j₀ p i ω ^ 2 ∂μ ≤ V := by
          calc ∑ i ∈ Finset.range (2 ^ k), ∫ ω, Z j₀ p i ω ^ 2 ∂μ
              ≤ ∑ _i ∈ Finset.range (2 ^ k), (K_box * (2 : ℝ) ^ (-(d * j₀ : ℤ))) :=
                Finset.sum_le_sum fun i _ ↦ hZ_sq j₀ p i
            _ = V := by simp [V]
        have hb := (hZ_indep j₀ p).measureReal_exists_le_abs_sum_range_gt_le_bernstein
          (R := 2 ^ k) (fun i _ ↦ hZ_meas j₀ p i) (fun i _ ↦ hZ_mean j₀ p i)
          zero_le_one hV_pos he_nn (fun i _ ↦ Eventually.of_forall fun ω ↦ hZ_bd j₀ p i ω)
          hsumV
        refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        let W : ℝ := (2 ^ k : ℝ) * (2 : ℝ) ^ (-(d * j₀ : ℤ))
        have hj₀_bounds := Finset.mem_Icc.mp hj₀
        have hW_ge : (j₀ : ℝ) ≤ W := by
          have hj₀_jk : (j₀ : ℝ) ≤ (j (2 ^ k) : ℝ) := by exact_mod_cast hj₀_bounds.2
          have hpow_le : (2 : ℝ) ^ (d * j₀) ≤ (2 : ℝ) ^ (d * j (2 ^ k)) :=
            pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left d hj₀_bounds.2)
          have h2_inv : (2 : ℝ) ^ (-(d * j (2 ^ k) : ℤ)) ≤ (2 : ℝ) ^ (-(d * j₀ : ℤ)) := by
            rw [zpow_neg, zpow_neg, ← Nat.cast_mul, ← Nat.cast_mul, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (by positivity) hpow_le
          have hjk_le_W : (j (2 ^ k) : ℝ) ≤ (2 ^ k : ℝ) * (2 : ℝ) ^ (-(d * j (2 ^ k) : ℤ)) := by
            have h2k_eq : (2 : ℝ) ^ ((d + 1) * j (2 ^ k)) =
                (2 : ℝ) ^ (j (2 ^ k)) * (2 : ℝ) ^ (d * j (2 ^ k)) := by
              rw [add_mul, one_mul, add_comm, pow_add]
            have h1_le_2j : (1 : ℝ) ≤ (2 : ℝ) ^ (j (2 ^ k)) := one_le_pow₀ one_le_two
            calc (j (2 ^ k) : ℝ)
                ≤ (j (2 ^ k) : ℝ) * (2 : ℝ) ^ (j (2 ^ k)) :=
                  le_mul_of_one_le_right (Nat.cast_nonneg _) h1_le_2j
              _ = ((j (2 ^ k) : ℝ) * (2 : ℝ) ^ ((d + 1) * j (2 ^ k))) *
                    (2 : ℝ) ^ (-(d * j (2 ^ k) : ℤ)) := by
                  rw [h2k_eq, zpow_neg, ← Nat.cast_mul, zpow_natCast]; field_simp
              _ ≤ (2 ^ k : ℝ) * (2 : ℝ) ^ (-(d * j (2 ^ k) : ℤ)) :=
                  mul_le_mul_of_nonneg_right hrat (by positivity)
          exact hj₀_jk.trans (hjk_le_W.trans (mul_le_mul_of_nonneg_left h2_inv (by positivity)))
        have hc_rate : 2 * ((d : ℝ) + 2) * Real.log 2 ≤
            A_e ^ 2 / (2 * (K_box + 1 * A_e / 3)) := by
          have hKA : K_box + 1 * A_e / 3 ≤ A_e := by
            have h4K : 4 * K_box ≤ A_e := le_max_left _ _
            linarith
          have hden_pos : 0 < 2 * (K_box + 1 * A_e / 3) := by positivity
          calc 2 * ((d : ℝ) + 2) * Real.log 2 ≤ A_e / 2 := by
                have := le_max_right (4 * K_box) (4 * ((d : ℝ) + 2) * Real.log 2)
                linarith
            _ = A_e ^ 2 / (2 * A_e) := by field_simp [hAe_pos.ne']
            _ ≤ A_e ^ 2 / (2 * (K_box + 1 * A_e / 3)) :=
                div_le_div_of_nonneg_left (sq_nonneg A_e) hden_pos (by linarith)
        have hexp_arg : 2 * ((d : ℝ) + 2) * Real.log 2 * (j₀ : ℝ) ≤
            e_bd j₀ k ^ 2 / (2 * (V + 1 * e_bd j₀ k / 3)) := by
          have hW_pos : 0 < W := by dsimp only [W]; positivity
          have he_W : e_bd j₀ k = A_e * W := by dsimp only [e_bd, W]; ring
          have hV_W : V = K_box * W := by dsimp only [V, W]; ring
          have h_eq : e_bd j₀ k ^ 2 / (2 * (V + 1 * e_bd j₀ k / 3)) =
              (A_e ^ 2 / (2 * (K_box + 1 * A_e / 3))) * W := by
            rw [he_W, hV_W]; field_simp [hW_pos.ne']
          rw [h_eq]
          exact mul_le_mul hc_rate hW_ge (Nat.cast_nonneg _) (by positivity)
        rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
        linarith [show -e_bd j₀ k ^ 2 / (2 * (V + 1 * e_bd j₀ k / 3)) =
          -(e_bd j₀ k ^ 2 / (2 * (V + 1 * e_bd j₀ k / 3))) by ring,
          show -Real.log 2 * (2 * ((d : ℝ) + 2) * (j₀ : ℝ)) =
            -(2 * ((d : ℝ) + 2) * Real.log 2 * (j₀ : ℝ)) by ring]
      calc ∑ p : Fin d → Fin (2 ^ j₀),
            μ.real {ω : Ω | ∃ n ≤ 2 ^ k, e_bd j₀ k < |∑ i ∈ Finset.range n, Z j₀ p i ω|}
          ≤ ∑ _p : Fin d → Fin (2 ^ j₀), 2 * (2 : ℝ) ^ (-(2 * ((d : ℝ) + 2) * (j₀ : ℝ))) :=
            Finset.sum_le_sum fun p _ ↦ h_bern p
        _ = (2 : ℝ) ^ (d * j₀) * (2 * (2 : ℝ) ^ (-(2 * ((d : ℝ) + 2) * (j₀ : ℝ)))) := by
            simp [Fintype.card_pi, Fintype.card_fin, ← pow_mul, mul_comm j₀ d]
        _ = 2 * (2 : ℝ) ^ (-((d : ℝ) + 4) * (j₀ : ℝ)) := by
            rw [← Real.rpow_natCast (2 : ℝ) (d * j₀), mul_left_comm, ← Real.rpow_add two_pos]
            congr 2; push_cast; ring
        _ ≤ 2 * (2 : ℝ) ^ (-4 * (j₀ : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
              (by norm_num)
            have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            have : (0 : ℝ) ≤ (j₀ : ℝ) := Nat.cast_nonneg j₀
            nlinarith
        _ ≤ 2 * (2 : ℝ) ^ (-4 * (j (2 ^ (k - 1)) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
              (by norm_num)
            have hle : (j (2 ^ (k - 1)) : ℝ) ≤ (j₀ : ℝ) :=
              by exact_mod_cast (Finset.mem_Icc.mp hj₀).1
            linarith
    have hcard : ((Finset.Icc (j (2 ^ (k - 1))) (j (2 ^ k))).card : ℝ) ≤ (j (2 ^ k) : ℝ) + 1 := by
      rw [Nat.card_Icc]
      exact_mod_cast (show j (2 ^ k) + 1 - j (2 ^ (k - 1)) ≤ j (2 ^ k) + 1 by omega)
    calc ∑ j₀ ∈ Finset.Icc (j (2 ^ (k - 1))) (j (2 ^ k)),
          μ.real (⋃ p : Fin d → Fin (2 ^ j₀),
            {ω : Ω | ∃ n ≤ 2 ^ k, e_bd j₀ k < |∑ i ∈ Finset.range n, Z j₀ p i ω|})
        ≤ ∑ _j₀ ∈ Finset.Icc (j (2 ^ (k - 1))) (j (2 ^ k)),
            2 * (2 : ℝ) ^ (-4 * (j (2 ^ (k - 1)) : ℝ)) := Finset.sum_le_sum hterm
      _ ≤ ((j (2 ^ k) : ℝ) + 1) * (2 * (2 : ℝ) ^ (-4 * (j (2 ^ (k - 1)) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * ((j (2 ^ k) : ℝ) + 1) * (2 : ℝ) ^ (-4 * (j (2 ^ (k - 1)) : ℝ)) := by ring
  obtain ⟨K_ev, hK_ev⟩ := eventually_atTop.mp hE_le
  have hsum_E : Summable (fun k ↦ μ.real (E k)) :=
    (summable_nat_add_iff K_ev).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hK_ev (k + K_ev) (Nat.le_add_left K_ev k))
      (((hsumm.mul_left 2).comp_injective (add_left_injective K_ev)).congr fun _ ↦ by
        dsimp; ring))
  have hne_top : (∑' k, μ (E k)) ≠ ∞ := by
    have h_eq : (fun k ↦ ENNReal.ofReal (μ.real (E k))) = fun k ↦ μ (E k) :=
      funext fun k ↦ ofReal_measureReal (measure_ne_top μ (E k))
    simpa only [h_eq] using hsum_E.tsum_ofReal_ne_top
  refine ⟨2 * (K_box + A_e), by positivity, ?_⟩
  filter_upwards [ae_eventually_notMem hne_top] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨2 ^ max K 1, fun n hn ↦ ?_⟩
  have hn_pos : 1 ≤ n := (Nat.one_le_pow _ 2 (by norm_num)).trans hn
  have hex : ∃ k : ℕ, n ≤ 2 ^ k := ⟨n, (Nat.lt_pow_self (by norm_num : 1 < 2)).le⟩
  let k : ℕ := Nat.find hex
  have hk_spec : n ≤ 2 ^ k := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra hk0; have : k = 0 := by omega
    rw [this, pow_zero] at hk_spec
    have h2m : 2 ≤ 2 ^ max K 1 :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (le_max_right K 1))
    omega
  have hpred_lt : 2 ^ (k - 1) < n :=
    lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one))
  have hKk : K ≤ k := by
    by_contra hlt
    have : 2 ^ max K 1 ≤ 2 ^ (max K 1 - 1) :=
      hn.trans (hk_spec.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have : max K 1 ≤ max K 1 - 1 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
    omega
  have hj_mono : Monotone j := ((ResolutionH4_def d j).mp hj).1
  have hj_mem : j n ∈ Finset.Icc (j (2 ^ (k - 1))) (j (2 ^ k)) :=
    Finset.mem_Icc.mpr ⟨hj_mono hpred_lt.le, hj_mono hk_spec⟩
  have hnotE := hK k hKk
  simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnotE
  intro u hu
  obtain ⟨p, hp⟩ := h_cover (j n) hu
  have hZ_le : ∑ i ∈ Finset.range n, Z (j n) p i ω ≤ e_bd (j n) k :=
    (le_abs_self _).trans (hnotE (j n) hj_mem p n hk_spec)
  let S_filt := (Finset.range n).filter (fun i ↦
    ∀ m : Fin d, |F m (X i ω m) - u m| ≤ ((B : ℝ) + 1) * (2 : ℝ) ^ (-(j n : ℤ)))
  have hfilt_le : (S_filt.card : ℝ) ≤ ∑ i ∈ Finset.range n, ind (j n) p i ω := by
    have hind_nn : ∀ i ∈ Finset.range n, 0 ≤ ind (j n) p i ω := fun i _ ↦ by
      by_cases h : (fun m ↦ F m (X i ω m)) ∈ Box (j n) p <;> simp [ind, h]
    calc (S_filt.card : ℝ) = ∑ _i ∈ S_filt, (1 : ℝ) := by simp
      _ = ∑ i ∈ S_filt, ind (j n) p i ω := Finset.sum_congr rfl fun i hi ↦ by
          have hmem := (Finset.mem_filter.mp hi).2
          have hbox : (fun m ↦ F m (X i ω m)) ∈ Box (j n) p := fun m _ ↦ by
            have htri : |F m (X i ω m) - g (j n) p m| ≤ R_box * (2 : ℝ) ^ (-(j n : ℤ)) := by
              calc |F m (X i ω m) - g (j n) p m|
                  ≤ |F m (X i ω m) - u m| + |u m - g (j n) p m| := abs_sub_le _ _ _
                _ ≤ ((B : ℝ) + 1) * (2 : ℝ) ^ (-(j n : ℤ)) + (2 : ℝ) ^ (-(j n : ℤ)) :=
                    add_le_add (hmem m) (hp m)
                _ = R_box * (2 : ℝ) ^ (-(j n : ℤ)) := by dsimp only [R_box]; ring
            exact ⟨by linarith [(abs_le.mp htri).1], by linarith [(abs_le.mp htri).2]⟩
          simp [ind, hbox]
      _ ≤ ∑ i ∈ Finset.range n, ind (j n) p i ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦
            hind_nn i hi
  have hsum_eq : ∑ i ∈ Finset.range n, ind (j n) p i ω =
      (∑ i ∈ Finset.range n, Z (j n) p i ω) + (n : ℝ) * C.measure.real (Box (j n) p) := by
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have h2k_le : (2 ^ k : ℝ) ≤ 2 * (n : ℝ) := by
    have : (2 ^ (k - 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpred_lt.le
    calc (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left this (by norm_num)
  calc (S_filt.card : ℝ) ≤ ∑ i ∈ Finset.range n, ind (j n) p i ω := hfilt_le
    _ = (∑ i ∈ Finset.range n, Z (j n) p i ω) + (n : ℝ) * C.measure.real (Box (j n) p) := hsum_eq
    _ ≤ A_e * (2 ^ k : ℝ) * (2 : ℝ) ^ (-(d * j n : ℤ)) +
          (n : ℝ) * (K_box * (2 : ℝ) ^ (-(d * j n : ℤ))) :=
        add_le_add hZ_le (mul_le_mul_of_nonneg_left (hBox_prob (j n) p) (Nat.cast_nonneg n))
    _ ≤ A_e * (2 * (n : ℝ)) * (2 : ℝ) ^ (-(d * j n : ℤ)) +
          (2 * (n : ℝ)) * (K_box * (2 : ℝ) ^ (-(d * j n : ℤ))) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2k_le hAe_pos.le)
          (by positivity)) (by
          have hn2n : (n : ℝ) ≤ 2 * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact mul_le_mul_of_nonneg_right hn2n (by positivity))
    _ = (2 * (K_box + A_e)) * (n : ℝ) * (2 : ℝ) ^ (-(d * j n : ℤ)) := by ring

end Papers.arxiv_2303_05627
