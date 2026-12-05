module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Guido Cavraro, Andrey
   Bernstein, Lang Tong, "Operating-Envelopes-Aware Decentralized Welfare Maximization for
   Energy Communities", arXiv:2310.07157 (v1), https://arxiv.org/abs/2310.07157, DOI:
   https://doi.org/10.1109/Allerton58177.2023.10313459. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07157.Theory

/-!
# Quadratic Utilities, Inflexible Loads, and Joint Non-Vacuity Witness

This module formalizes the quadratic device utility family (`num.tex`, `eq:UtilityForm`) and
critical inflexible load model (`ECmodel.tex:23`) of `arXiv:2310.07157v1`, and constructs a
concrete heterogeneous two-prosumer community witnessing joint non-vacuity of all standing
assumptions in the interior clearing zone, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.07157».quadUtil`, `quadMarginal`, `quadInvMarginal`,
  `Papers.«arxiv-2310.07157».quadDeviceUtility`: quadratic utility family from `eq:UtilityForm`.
- `Papers.«arxiv-2310.07157».quadDeviceUtility_clampedDemand`: closed-form clamped demand for
  quadratic devices.
- `Papers.«arxiv-2310.07157».inflexibleDevice`, `inflexibleDevice_witness`: critical inflexible
  load (`dMin = dMax`) witness (`ECmodel.tex:23`).
- `Papers.«arxiv-2310.07157».sampleTariff`, `sampleMembers`, `sampleGen`: concrete heterogeneous
  `Fin 2` community with `0 < π⁻ < π⁺`, strict clearing `σ₁ < ∑ b < σ₂`, optimal welfare,
  strict generalized cost causation, and mixed net importer/exporter signs.

## Source correspondence

- `ECmodel.tex:23` (critical inflexible load `dMin = dMax`).
- `num.tex:6-9` (`eq:UtilityForm`).
- `theory.tex` (`thm:MktEff`, `thm:equity`).
-/

public section

namespace Papers.arxiv_2310_07157

open Set Finset

/-! ## Section V Quadratic Device Utility (`eq:UtilityForm`) -/

/-- Quadratic device utility function `α d - (1/2) β d²` capped at saturation `α / β`. -/
noncomputable def quadUtil (α β d : ℝ) : ℝ :=
  if d ≤ α / β then α * d - (1 / 2 : ℝ) * β * d ^ 2 else α ^ 2 / (2 * β)

lemma quadUtil_def (α β d : ℝ) :
    quadUtil α β d =
      if d ≤ α / β then α * d - (1 / 2 : ℝ) * β * d ^ 2 else α ^ 2 / (2 * β) := by rfl

/-- Marginal utility `L(d) = max (α - β * d) 0` for `quadUtil`. -/
noncomputable def quadMarginal (α β d : ℝ) : ℝ :=
  max (α - β * d) 0

lemma quadMarginal_def (α β d : ℝ) :
    quadMarginal α β d = max (α - β * d) 0 := by rfl

/-- Inverse marginal utility `f(p) = (α - p) / β` for `quadUtil`. -/
noncomputable def quadInvMarginal (α β p : ℝ) : ℝ :=
  (α - p) / β

lemma quadInvMarginal_def (α β p : ℝ) :
    quadInvMarginal α β p = (α - p) / β := by rfl

lemma quadUtil_eq_of_le {α β d : ℝ} (hd : d ≤ α / β) :
    quadUtil α β d = α * d - (1 / 2 : ℝ) * β * d ^ 2 := by
  rw [quadUtil_def, ite_eq_left_iff.mpr fun h ↦ absurd hd h]

lemma quadUtil_eq_of_gt {α β d : ℝ} (hd : α / β < d) :
    quadUtil α β d = α ^ 2 / (2 * β) := by
  rw [quadUtil_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hd)]

private lemma quadUtil_nonneg_on {α β dMax : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hd1 : dMax ≤ α / β) :
    ∀ d ∈ Icc 0 dMax, 0 ≤ quadUtil α β d := by
  intro d hd
  have hd_le : d ≤ α / β := hd.2.trans hd1
  rw [quadUtil_eq_of_le hd_le]
  have hmul : d * β ≤ α := (le_div_iff₀ hβ).mp hd_le
  nlinarith [hd.1, hα.le, mul_nonneg hβ.le (sq_nonneg d)]

private lemma quadUtil_monotoneOn {α β dMax : ℝ} (hβ : 0 < β) (hd1 : dMax ≤ α / β) :
    MonotoneOn (quadUtil α β) (Icc 0 dMax) := by
  intro x hx y hy hxy
  have hx_le : x ≤ α / β := hx.2.trans hd1
  have hy_le : y ≤ α / β := hy.2.trans hd1
  rw [quadUtil_eq_of_le hx_le, quadUtil_eq_of_le hy_le]
  have hbx : x * β ≤ α := (le_div_iff₀ hβ).mp hx_le
  have hby : y * β ≤ α := (le_div_iff₀ hβ).mp hy_le
  have hdiff : 0 ≤ (y - x) * (α - (1 / 2 : ℝ) * β * (x + y)) :=
    mul_nonneg (sub_nonneg.mpr hxy) (by linarith)
  linarith

private lemma quadUtil_concaveOn {α β dMax : ℝ} (hβ : 0 < β) (hd1 : dMax ≤ α / β) :
    ConcaveOn ℝ (Icc 0 dMax) (quadUtil α β) := by
  refine ⟨convex_Icc 0 dMax, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem : a * x + b * y ∈ Icc 0 dMax := by
    refine ⟨by nlinarith [hx.1, hy.1], ?_⟩
    have hx_le : a * x ≤ a * dMax := mul_le_mul_of_nonneg_left hx.2 ha
    have hy_le : b * y ≤ b * dMax := mul_le_mul_of_nonneg_left hy.2 hb
    linarith [show a * dMax + b * dMax = dMax by rw [← add_mul, hab, one_mul]]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [quadUtil_eq_of_le (hx.2.trans hd1), quadUtil_eq_of_le (hy.2.trans hd1),
    quadUtil_eq_of_le (hmem.2.trans hd1)]
  have halg :
      a * (α * x - (1 / 2 : ℝ) * β * x ^ 2) + b * (α * y - (1 / 2 : ℝ) * β * y ^ 2) +
        (1 / 2 : ℝ) * β * a * b * (x - y) ^ 2 =
      α * (a * x + b * y) - (1 / 2 : ℝ) * β * (a * x + b * y) ^ 2 := by
    have ha' : a = 1 - b := eq_sub_of_add_eq hab
    rw [ha']
    ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * β * a * b * (x - y) ^ 2 := by positivity
  linarith

private lemma quadUtil_hasDerivAt_on {α β dMax : ℝ} (hβ : 0 < β) (hd1 : dMax ≤ α / β) :
    ∀ d ∈ Icc 0 dMax, HasDerivAt (quadUtil α β) (quadMarginal α β d) d := by
  intro d hd
  have hd_le : d ≤ α / β := hd.2.trans hd1
  rcases lt_or_eq_of_le hd_le with hd_lt | rfl
  · have hpos : 0 < α - β * d := by
      have hmul : d * β < α := (lt_div_iff₀ hβ).mp hd_lt
      linarith
    rw [quadMarginal_def, max_eq_left hpos.le]
    have hg : HasDerivAt (fun x ↦ α * x - (1 / 2 : ℝ) * β * x ^ 2) (α - β * d) d := by
      have h1 : HasDerivAt (fun x ↦ α * x) (α * 1) d := (hasDerivAt_id d).const_mul α
      have hsq : HasDerivAt (fun x ↦ x ^ 2) (1 * d + d * 1) d := by
        rw [show (fun x : ℝ ↦ x ^ 2) = fun x ↦ x * x from funext sq]
        exact (hasDerivAt_id d).mul (hasDerivAt_id d)
      have h2 : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * β * x ^ 2)
          ((1 / 2 : ℝ) * β * (1 * d + d * 1)) d :=
        hsq.const_mul ((1 / 2 : ℝ) * β)
      convert h1.sub h2 using 1
      ring
    have hev : quadUtil α β =ᶠ[nhds d] fun x ↦ α * x - (1 / 2 : ℝ) * β * x ^ 2 :=
      Filter.eventually_of_mem (Iio_mem_nhds hd_lt) fun x hx ↦
        quadUtil_eq_of_le (le_of_lt hx)
    exact hg.congr_of_eventuallyEq hev
  · have hmarg : quadMarginal α β (α / β) = 0 := by
      rw [quadMarginal_def, mul_div_cancel₀ _ hβ.ne', sub_self, max_self]
    rw [hmarg, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ,
        ‖t⁻¹ • (quadUtil α β (α / β + t) - quadUtil α β (α / β))‖ ≤
          (1 / 2 : ℝ) * β * ‖t‖ := by
      intro t
      have hbase : quadUtil α β (α / β) = α ^ 2 / (2 * β) := by
        rw [quadUtil_eq_of_le le_rfl]
        field_simp [hβ.ne']
        ring
      by_cases ht0 : t = 0
      · subst ht0
        simp
      · have hdiff :
            |quadUtil α β (α / β + t) - quadUtil α β (α / β)| ≤
              (1 / 2 : ℝ) * β * |t| ^ 2 := by
          by_cases hle : α / β + t ≤ α / β
          · rw [quadUtil_eq_of_le hle, hbase]
            have hsq : α * (α / β + t) - (1 / 2 : ℝ) * β * (α / β + t) ^ 2 -
                α ^ 2 / (2 * β) = -((1 / 2 : ℝ) * β * t ^ 2) := by
              field_simp [hβ.ne']
              ring
            rw [hsq, abs_neg, abs_of_nonneg (by positivity), sq_abs]
          · push Not at hle
            rw [quadUtil_eq_of_gt hle, hbase, sub_self, abs_zero]
            positivity
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, Real.norm_eq_abs]
        calc |t|⁻¹ * |quadUtil α β (α / β + t) - quadUtil α β (α / β)|
            ≤ |t|⁻¹ * ((1 / 2 : ℝ) * β * |t| ^ 2) :=
                mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (abs_nonneg t))
          _ = (1 / 2 : ℝ) * β * |t| := by
                have habs : |t| ≠ 0 := abs_ne_zero.mpr ht0
                field_simp [habs]
    have htend : Filter.Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * β * ‖t‖)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hcont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * β * ‖t‖) :=
        continuous_const.mul continuous_norm
      have ht : Filter.Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * β * ‖t‖)
          (nhdsWithin 0 {0}ᶜ) (nhds ((1 / 2 : ℝ) * β * ‖(0 : ℝ)‖)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [norm_zero, mul_zero] at ht
      exact ht
    exact squeeze_zero_norm' (Filter.Eventually.of_forall hbound) htend

private lemma quadInvMarginal_spec {α β dMax : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hd1 : dMax ≤ α / β) :
    IsInverseMarginalOn 0 dMax (quadMarginal α β) (quadInvMarginal α β) := by
  rw [isInverseMarginalOn_iff]
  intro p
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hlt : quadInvMarginal α β p < α / β := hp.2.trans_le hd1
    rw [quadInvMarginal_def] at hlt
    have hp_pos : 0 < p := by
      have hmul : α - p < α := by
        calc α - p = β * ((α - p) / β) := by field_simp [hβ.ne']
          _ < β * (α / β) := mul_lt_mul_of_pos_left hlt hβ
          _ = α := mul_div_cancel₀ α hβ.ne'
      linarith
    rw [quadMarginal_def, quadInvMarginal_def, mul_div_cancel₀ _ hβ.ne',
      sub_sub_cancel, max_eq_left hp_pos.le]
  · rw [quadInvMarginal_def] at hp
    have hle : α - p ≤ 0 * β := (div_le_iff₀ hβ).mp hp
    rw [quadMarginal_def, mul_zero, sub_zero, max_eq_left hα.le]
    linarith
  · rw [quadInvMarginal_def] at hp
    have hmul : dMax * β ≤ α - p := (le_div_iff₀ hβ).mp hp
    rw [quadMarginal_def]
    exact le_trans (by linarith) (le_max_left _ _)

/-- Quadratic device utility `U(d) = α d - (1/2) β d²` on `[0, dMax]`. -/
noncomputable def quadDeviceUtility (α β dMax : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hd0 : 0 ≤ dMax) (hd1 : dMax ≤ α / β) : DeviceUtility where
  dMin := 0
  dMax := dMax
  util := quadUtil α β
  marginal := quadMarginal α β
  invMarginal := quadInvMarginal α β
  dMin_nonneg := le_rfl
  dMin_le_dMax := hd0
  util_nonneg := quadUtil_nonneg_on hα hβ hd1
  util_monotone := quadUtil_monotoneOn hβ hd1
  util_concave := quadUtil_concaveOn hβ hd1
  hasDeriv := quadUtil_hasDerivAt_on hβ hd1
  invMarginal_cont := by
    rw [show quadInvMarginal α β = fun p ↦ (α - p) / β from
      funext (quadInvMarginal_def α β)]
    exact (continuous_const.sub continuous_id).div_const β
  invMarginal_antitone := by
    intro p q hpq
    rw [quadInvMarginal_def, quadInvMarginal_def]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hpq α) hβ.le
  invMarginal_spec := quadInvMarginal_spec hα hβ hd1

lemma quadDeviceUtility_dMin (α β dMax : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hd0 : 0 ≤ dMax) (hd1 : dMax ≤ α / β) :
    (quadDeviceUtility α β dMax hα hβ hd0 hd1).dMin = 0 := by rfl

lemma quadDeviceUtility_dMax (α β dMax : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hd0 : 0 ≤ dMax) (hd1 : dMax ≤ α / β) :
    (quadDeviceUtility α β dMax hα hβ hd0 hd1).dMax = dMax := by rfl

lemma quadDeviceUtility_util (α β dMax : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hd0 : 0 ≤ dMax) (hd1 : dMax ≤ α / β) :
    (quadDeviceUtility α β dMax hα hβ hd0 hd1).util = quadUtil α β := by rfl

lemma quadDeviceUtility_marginal (α β dMax : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hd0 : 0 ≤ dMax) (hd1 : dMax ≤ α / β) :
    (quadDeviceUtility α β dMax hα hβ hd0 hd1).marginal = quadMarginal α β := by rfl

lemma quadDeviceUtility_invMarginal (α β dMax : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hd0 : 0 ≤ dMax) (hd1 : dMax ≤ α / β) :
    (quadDeviceUtility α β dMax hα hβ hd0 hd1).invMarginal = quadInvMarginal α β := by rfl

/-- Closed-form box-clamped demand for a quadratic device utility. -/
lemma quadDeviceUtility_clampedDemand (α β dMax p : ℝ) :
    clampedDemand 0 dMax (quadInvMarginal α β) p = max 0 (min ((α - p) / β) dMax) := by
  rw [clampedDemand_def, quadInvMarginal_def]

/-- Piecewise closed-form box-clamped demand for a quadratic device utility. -/
lemma quadDeviceUtility_clampedDemand_piecewise {α β dMax : ℝ} (hβ : 0 < β)
    (hd0 : 0 ≤ dMax) (p : ℝ) :
    clampedDemand 0 dMax (quadInvMarginal α β) p =
      if α ≤ p then 0 else if p ≤ α - β * dMax then dMax else (α - p) / β := by
  by_cases h1 : α ≤ p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    refine clampedDemand_eq_dMin _ ?_
    rw [quadInvMarginal_def]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) hβ.le
  · push Not at h1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h1)]
    by_cases h2 : p ≤ α - β * dMax
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      refine clampedDemand_eq_dMax hd0 _ ?_
      rw [quadInvMarginal_def]
      exact (le_div_iff₀ hβ).mpr (by linarith)
    · push Not at h2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h2)]
      have hmem : quadInvMarginal α β p ∈ Icc 0 dMax := by
        rw [quadInvMarginal_def]
        exact ⟨div_nonneg (sub_nonneg.mpr h1.le) hβ.le, (div_le_iff₀ hβ).mpr (by linarith)⟩
      rw [clampedDemand_eq_of_mem_Icc _ hmem, quadInvMarginal_def]

/-! ## Concrete Non-Degenerate `Fin 2` Witness (Joint Non-Vacuity) -/

/-- Sample NEM X tariff with `π⁺ = 3` and `π⁻ = 1`. -/
def sampleTariff : NemTariff :=
  ⟨3, 1, by norm_num, by norm_num⟩

lemma sampleTariff_piPlus : sampleTariff.piPlus = 3 := by rfl

lemma sampleTariff_piMinus : sampleTariff.piMinus = 1 := by rfl

/-- First member in the concrete `Fin 2` community (`α = (4, 5)`, `β = (1, 1)`, `dMax = (4, 4)`,
`zMin = -2`, `zMax = 4`). -/
noncomputable def sampleMember0 : Prosumer (Fin 2) where
  device := ![
    quadDeviceUtility 4 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    quadDeviceUtility 5 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  zMin := -2
  zMax := 4
  zMin_nonpos := by norm_num
  zMax_nonneg := by norm_num

/-- Second member in the concrete `Fin 2` community (`α = (3, 4)`, `β = (1, 2)`, `dMax = (3, 2)`,
`zMin = -3`, `zMax = 2`). -/
noncomputable def sampleMember1 : Prosumer (Fin 2) where
  device := ![
    quadDeviceUtility 3 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    quadDeviceUtility 4 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  zMin := -3
  zMax := 2
  zMin_nonpos := by norm_num
  zMax_nonneg := by norm_num

private lemma sampleMember0_zMin : sampleMember0.zMin = -2 := by rfl
private lemma sampleMember0_zMax : sampleMember0.zMax = 4 := by rfl
private lemma sampleMember1_zMin : sampleMember1.zMin = -3 := by rfl
private lemma sampleMember1_zMax : sampleMember1.zMax = 2 := by rfl

private lemma sampleMember0_dev0 :
    sampleMember0.device 0 =
      quadDeviceUtility 4 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by
  rfl

private lemma sampleMember0_dev1 :
    sampleMember0.device 1 =
      quadDeviceUtility 5 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by
  rfl

private lemma sampleMember1_dev0 :
    sampleMember1.device 0 =
      quadDeviceUtility 3 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by
  rfl

private lemma sampleMember1_dev1 :
    sampleMember1.device 1 =
      quadDeviceUtility 4 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by
  rfl

/-- Heterogeneous two-member community profile. -/
noncomputable def sampleMembers : Fin 2 → Prosumer (Fin 2) :=
  ![sampleMember0, sampleMember1]

private lemma sampleMembers_zero : sampleMembers 0 = sampleMember0 := by rfl
private lemma sampleMembers_one : sampleMembers 1 = sampleMember1 := by rfl

/-- Sample renewable generation vector `![2, 5]`. -/
def sampleGen : Fin 2 → ℝ :=
  ![2, 5]

private lemma sampleGen_zero : sampleGen 0 = 2 := by rfl
private lemma sampleGen_one : sampleGen 1 = 5 := by rfl

lemma sampleGen_nonneg : ∀ i : Fin 2, 0 ≤ sampleGen i := by
  rw [Fin.forall_fin_two, sampleGen_zero, sampleGen_one]
  norm_num

lemma sampleGen_feasible : ∀ i : Fin 2, (sampleMembers i).IsFeasibleGen (sampleGen i) := by
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [sampleMembers_zero, sampleGen_zero, Prosumer.isFeasibleGen_iff,
      Prosumer.totalDMin_def, Prosumer.totalDMax_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Prosumer.dMin_def, Prosumer.dMin_def, Prosumer.dMax_def, Prosumer.dMax_def,
      sampleMember0_dev0, sampleMember0_dev1,
      quadDeviceUtility_dMin, quadDeviceUtility_dMin,
      quadDeviceUtility_dMax, quadDeviceUtility_dMax,
      sampleMember0_zMin, sampleMember0_zMax]
    norm_num
  · rw [sampleMembers_one, sampleGen_one, Prosumer.isFeasibleGen_iff,
      Prosumer.totalDMin_def, Prosumer.totalDMax_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Prosumer.dMin_def, Prosumer.dMin_def, Prosumer.dMax_def, Prosumer.dMax_def,
      sampleMember1_dev0, sampleMember1_dev1,
      quadDeviceUtility_dMin, quadDeviceUtility_dMin,
      quadDeviceUtility_dMax, quadDeviceUtility_dMax,
      sampleMember1_zMin, sampleMember1_zMax]
    norm_num

private lemma sampleMember0_clampedResponse (p : ℝ) :
    sampleMember0.clampedResponse p = max 0 (min (4 - p) 4) + max 0 (min (5 - p) 4) := by
  rw [Prosumer.clampedResponse_def, aggClampedDemand_def, Fin.sum_univ_two]
  rw [Prosumer.dMin_def, Prosumer.dMin_def, Prosumer.dMax_def, Prosumer.dMax_def]
  rw [sampleMember0_dev0, sampleMember0_dev1]
  rw [quadDeviceUtility_dMin, quadDeviceUtility_dMin,
    quadDeviceUtility_dMax, quadDeviceUtility_dMax,
    quadDeviceUtility_invMarginal, quadDeviceUtility_invMarginal,
    quadDeviceUtility_clampedDemand, quadDeviceUtility_clampedDemand, div_one, div_one]

private lemma sampleMember1_clampedResponse (p : ℝ) :
    sampleMember1.clampedResponse p = max 0 (min (3 - p) 3) + max 0 (min ((4 - p) / 2) 2) := by
  rw [Prosumer.clampedResponse_def, aggClampedDemand_def, Fin.sum_univ_two]
  rw [Prosumer.dMin_def, Prosumer.dMin_def, Prosumer.dMax_def, Prosumer.dMax_def]
  rw [sampleMember1_dev0, sampleMember1_dev1]
  rw [quadDeviceUtility_dMin, quadDeviceUtility_dMin,
    quadDeviceUtility_dMax, quadDeviceUtility_dMax,
    quadDeviceUtility_invMarginal, quadDeviceUtility_invMarginal,
    quadDeviceUtility_clampedDemand, quadDeviceUtility_clampedDemand, div_one]

private lemma sample_dnemSigma1_eq : dnemSigma1 sampleTariff sampleMembers sampleGen = 5 := by
  rw [dnemSigma1_def, dnemCommunityAgg_def, Fin.sum_univ_two, sampleTariff_piPlus,
    sampleMembers_zero, sampleMembers_one, sampleGen_zero, sampleGen_one,
    sampleMember0_zMin, sampleMember0_zMax, sampleMember1_zMin, sampleMember1_zMax,
    sampleMember0_clampedResponse, sampleMember1_clampedResponse]
  norm_num

private lemma sample_dnemSigma2_eq :
    dnemSigma2 sampleTariff sampleMembers sampleGen = 19 / 2 := by
  rw [dnemSigma2_def, dnemCommunityAgg_def, Fin.sum_univ_two, sampleTariff_piMinus,
    sampleMembers_zero, sampleMembers_one, sampleGen_zero, sampleGen_one,
    sampleMember0_zMin, sampleMember0_zMax, sampleMember1_zMin, sampleMember1_zMax,
    sampleMember0_clampedResponse, sampleMember1_clampedResponse]
  norm_num

private lemma sample_sum_gen_eq : ∑ i : Fin 2, sampleGen i = 7 := by
  rw [Fin.sum_univ_two, sampleGen_zero, sampleGen_one]
  norm_num

/-- Strict middle-zone clearing `σ₁ < ∑ b < σ₂` for the sample `Fin 2` community. -/
theorem sample_clearing_strict :
    dnemSigma1 sampleTariff sampleMembers sampleGen < ∑ i : Fin 2, sampleGen i ∧
      ∑ i : Fin 2, sampleGen i < dnemSigma2 sampleTariff sampleMembers sampleGen := by
  rw [sample_dnemSigma1_eq, sample_dnemSigma2_eq, sample_sum_gen_eq]
  norm_num

/-- Unique clearing price `Γ^DNEM(b) = 2` strictly inside `(π⁻, π⁺) = (1, 3)`. -/
theorem sample_dnemPrice_eq : dnemPrice sampleTariff sampleMembers sampleGen = 2 := by
  have hclear := sample_clearing_strict
  have hmem : ∑ i : Fin 2, sampleGen i ∈
      Icc (dnemSigma1 sampleTariff sampleMembers sampleGen)
        (dnemSigma2 sampleTariff sampleMembers sampleGen) :=
    ⟨hclear.1.le, hclear.2.le⟩
  rw [dnemPrice_mem_Icc_zone sampleTariff sampleMembers sampleGen hmem,
    dnemClearingPrice_def, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
  let S : Set ℝ :=
    {μ ∈ Icc sampleTariff.piMinus sampleTariff.piPlus |
      dnemCommunityAgg sampleMembers sampleGen μ ≤ ∑ i : Fin 2, sampleGen i}
  have hagg2 : dnemCommunityAgg sampleMembers sampleGen 2 = 7 := by
    rw [dnemCommunityAgg_def, Fin.sum_univ_two, sampleMembers_zero, sampleMembers_one,
      sampleGen_zero, sampleGen_one, sampleMember0_zMin, sampleMember0_zMax,
      sampleMember1_zMin, sampleMember1_zMax, sampleMember0_clampedResponse,
      sampleMember1_clampedResponse]
    norm_num
  have h2_mem : (2 : ℝ) ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [sampleTariff_piMinus, sampleTariff_piPlus]
      norm_num
    · rw [hagg2, sample_sum_gen_eq]
  have hbdd : BddBelow S := ⟨sampleTariff.piMinus, fun _ hμ ↦ hμ.1.1⟩
  refine le_antisymm (csInf_le hbdd h2_mem) (le_csInf ⟨2, h2_mem⟩ fun μ hμ ↦ ?_)
  by_contra! hlt
  have hagg_gt : 7 < dnemCommunityAgg sampleMembers sampleGen μ := by
    rw [dnemCommunityAgg_def, Fin.sum_univ_two, sampleMembers_zero, sampleMembers_one,
      sampleGen_zero, sampleGen_one, sampleMember0_zMin, sampleMember0_zMax,
      sampleMember1_zMin, sampleMember1_zMax, sampleMember0_clampedResponse]
    have hm0_1 : 2 < max 0 (min (4 - μ) 4) :=
      lt_max_of_lt_right (lt_min (by linarith) (by norm_num))
    have hm0_2 : 3 < max 0 (min (5 - μ) 4) :=
      lt_max_of_lt_right (lt_min (by linarith) (by norm_num))
    have hm0_clamp : 5 < max (-2 + 2)
        (min (max 0 (min (4 - μ) 4) + max 0 (min (5 - μ) 4)) (4 + 2)) :=
      lt_max_of_lt_right (lt_min (by linarith) (by norm_num))
    have hm1_clamp : 2 ≤ max (-3 + 5) (min (sampleMember1.clampedResponse μ) (2 + 5)) := by
      linarith [le_max_left (-3 + 5 : ℝ)
        (min (sampleMember1.clampedResponse μ) (2 + 5))]
    linarith
  have hle7 : dnemCommunityAgg sampleMembers sampleGen μ ≤ 7 := by
    rw [← sample_sum_gen_eq]
    exact hμ.2
  linarith

/-- Decentralized welfare optimality holds for the concrete `Fin 2` community witness. -/
theorem sample_welfare_optimal :
    IsDecentralizedWelfareOptimal sampleTariff sampleMembers sampleGen
      (dnemMechanism sampleTariff sampleMembers)
      (fun i ↦ memberOptDemand (sampleMembers i)
        (dnemPrice sampleTariff sampleMembers sampleGen) (sampleGen i)) :=
  decentralized_welfare_optimality sampleTariff sampleMembers sampleGen sampleGen_feasible

/-- Strict generalized cost causation holds for the concrete `Fin 2` community witness. -/
theorem sample_cost_causation :
    GeneralizedCostCausation sampleTariff (dnemMechanism sampleTariff sampleMembers) sampleGen
      (fun i ↦ memberOptNetCons (sampleMembers i)
        (dnemPrice sampleTariff sampleMembers sampleGen) (sampleGen i))
      (fun i ↦ memberOptSurplus sampleTariff sampleMembers i sampleGen)
      (fun i ↦ benchOptSurplus sampleTariff (sampleMembers i) (sampleGen i)) :=
  dnem_generalizedCostCausation sampleTariff sampleMembers sampleGen sampleGen_feasible
    (by rw [sampleTariff_piMinus]; norm_num)

/-- Member 0 is a strict net importer (`z₀* = 3 > 0`) and member 1 is a strict net exporter
(`z₁* = -3 < 0`) at equilibrium. -/
theorem sample_netCons_signs :
    0 < memberOptNetCons (sampleMembers 0)
        (dnemPrice sampleTariff sampleMembers sampleGen) (sampleGen 0) ∧
      memberOptNetCons (sampleMembers 1)
        (dnemPrice sampleTariff sampleMembers sampleGen) (sampleGen 1) < 0 := by
  rw [sample_dnemPrice_eq,
    memberOptNetCons_eq_clamp _ _ _ (sampleGen_feasible 0),
    memberOptNetCons_eq_clamp _ _ _ (sampleGen_feasible 1),
    sampleMembers_zero, sampleMembers_one, sampleGen_zero, sampleGen_one,
    sampleMember0_zMin, sampleMember0_zMax, sampleMember1_zMin, sampleMember1_zMax,
    sampleMember0_clampedResponse, sampleMember1_clampedResponse]
  norm_num

/-! ## Critical Inflexible Load Witness (`ECmodel.tex:23`) -/

/-- Critical inflexible load with fixed consumption `dMin = dMax = c ≥ 0`. -/
noncomputable def inflexibleDevice (c : ℝ) (hc : 0 ≤ c) : DeviceUtility where
  dMin := c
  dMax := c
  util := fun x ↦ x
  marginal := fun _ ↦ 1
  invMarginal := fun p ↦ c + (1 - p)
  dMin_nonneg := hc
  dMin_le_dMax := le_rfl
  util_nonneg _ hx := hc.trans hx.1
  util_monotone _ _ _ _ hxy := hxy
  util_concave := ⟨convex_Icc c c, fun x _ y _ a b _ _ _ ↦ by simp [smul_eq_mul]⟩
  hasDeriv d _ := hasDerivAt_id d
  invMarginal_cont := continuous_const.add (continuous_const.sub continuous_id)
  invMarginal_antitone _ _ hpq := by linarith
  invMarginal_spec := (isInverseMarginalOn_iff c c _ _).mpr fun p ↦
    ⟨fun hp ↦ absurd hp.1 (not_lt_of_ge hp.2.le), fun hp ↦ by linarith, fun hp ↦ by linarith⟩

/-- Witness that an inflexible load (`dMin = dMax = 1`) satisfies all `DeviceUtility` and
`Prosumer.IsFeasibleGen` conditions and clamps optimal demand to `1` at any price `p`. -/
theorem inflexibleDevice_witness (p : ℝ) :
    let du := inflexibleDevice 1 zero_le_one
    let m : Prosumer (Fin 1) :=
      { device := ![du]
        zMin := -1
        zMax := 2
        zMin_nonpos := by norm_num
        zMax_nonneg := by norm_num }
    du.dMin = du.dMax ∧ m.IsFeasibleGen 0 ∧ memberOptDemand m p 0 0 = 1 := by
  dsimp only
  set du := inflexibleDevice 1 zero_le_one
  set m : Prosumer (Fin 1) :=
    { device := ![du]
      zMin := -1
      zMax := 2
      zMin_nonpos := by norm_num
      zMax_nonneg := by norm_num }
  have hd_eq : du.dMin = du.dMax := rfl
  have hfeas : m.IsFeasibleGen 0 := by
    rw [Prosumer.isFeasibleGen_iff, Prosumer.totalDMin_def, Prosumer.totalDMax_def,
      Fin.sum_univ_one, Fin.sum_univ_one, Prosumer.dMin_def, Prosumer.dMax_def]
    change (1 : ℝ) - 0 ≤ 2 ∧ -1 ≤ 1 - 0
    norm_num
  have hdem : memberOptDemand m p 0 0 = 1 := by
    have hmem := (m.isBoxFeasible_iff _).mp
      ((m.isFeasibleSchedule_iff 0 _).mp (memberOptDemand_feasible m p 0 hfeas)).1 0
    rw [Prosumer.dMin_def, Prosumer.dMax_def] at hmem
    change memberOptDemand m p 0 0 ∈ Icc (1 : ℝ) 1 at hmem
    exact le_antisymm hmem.2 hmem.1
  exact ⟨hd_eq, hfeas, hdem⟩

end Papers.arxiv_2310_07157
