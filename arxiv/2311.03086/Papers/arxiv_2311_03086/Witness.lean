module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical modeling of heat process in a
   cylindrical domain with nonlinear thermal coefficients and a heat source on the axis",
   arXiv:2311.03086v1, https://arxiv.org/abs/2311.03086. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03086.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Nonlinear Non-Vacuity Witness

Constructs an explicit non-degenerate thermal system `(witnessThermal, witnessExponents)` with
genuinely nonlinear, function-dependent operators `(witnessL1, witnessN1, witnessL2, witnessN2)`
and proves that **all** repaired hypotheses of Theorems 1–4 hold **jointly** on
`[7 / 10, 12 / 10] ⊆ (alpha01, alpha02)` and globally across `(alpha01, alpha02)`:

* `witness_hasIntervalBounds`: `(e36)`–(`e43`) hold for every `[αmin, αmax]` with `0 < αmin`.
* `witness_operators_nontrivial`: `L₁, N₁, L₂, N₂` depend nontrivially on their function argument.
* `witness_alpha_ordering`, `witness_hipQ0`: `0.05 < alpha01 < 0.7 < 1.2 < alpha02` and `(hipQ0)`.
* `witness_left_wing`, `witness_right_wing`: `M* x² < Phi1(x)` on `(alpha01, 0.7]` and
  `Phi2(x) < M* x²` on `[1.2, alpha02)`.
* `witness_cotaMStar`: `0 < 2 * (7 / 10) * M* - (D* B₁*(12 / 10) + B₂*(7 / 10, 12 / 10))`.
* `witness_unique_integral_solution`: Non-vacuous joint application of
  `existsUnique_integral_system`.
* `witness_similarity_stefan_pde`: Non-vacuous joint application of Repaired Theorem 4
  (`existsUnique_similarity_stefan_pde`).
-/

public section

namespace Papers.arxiv_2311_03086

open Filter MeasureTheory Set

open scoped BoundedContinuousFunction Topology

section WitnessOperators

/-- Smoothly clamped nonlinearity `y ↦ max (-1) (min 1 y)`. -/
noncomputable def clampUnit (y : ℝ) : ℝ :=
  max (-1 : ℝ) (min 1 y)

theorem clampUnit_bounds (y : ℝ) : -1 ≤ clampUnit y ∧ clampUnit y ≤ 1 := by
  unfold clampUnit
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem abs_clampUnit_sub_le (y₁ y₂ : ℝ) : |clampUnit y₁ - clampUnit y₂| ≤ |y₁ - y₂| := by
  unfold clampUnit
  have hle : ∀ a b : ℝ, max (-1 : ℝ) (min 1 a) - max (-1 : ℝ) (min 1 b) ≤ |a - b| := by
    intro a b
    have hmin : min (1 : ℝ) a - |a - b| ≤ min 1 b :=
      le_min (by linarith [min_le_left (1 : ℝ) a, abs_nonneg (a - b)])
        (by linarith [min_le_right (1 : ℝ) a, le_abs_self (a - b)])
    have hmax : max (-1 : ℝ) (min 1 a) ≤ max (-1 : ℝ) (min 1 b) + |a - b| :=
      max_le (by linarith [le_max_left (-1 : ℝ) (min 1 b), abs_nonneg (a - b)])
        (by linarith [le_max_right (-1 : ℝ) (min 1 b), hmin])
    linarith
  exact abs_le.2 ⟨by linarith [hle y₂ y₁, abs_sub_comm y₁ y₂], hle y₁ y₂⟩

theorem continuous_clampUnit : Continuous clampUnit := by
  unfold clampUnit
  exact continuous_const.max (continuous_const.min continuous_id)

/-- Concrete physical thermal parameters with `a = 1`, `D* = 1`, and `M* = 13437 / 10000`. -/
noncomputable def witnessThermal : ThermalConstants where
  θm := 1
  Q₀ := 4 * Real.pi
  lam0 := 1
  c₀ := 1
  γ₀ := 1
  lm := 13437 / 10000
  γm := 1
  θm_pos := one_pos
  Q₀_pos := mul_pos (by norm_num) Real.pi_pos
  lam0_pos := one_pos
  c₀_pos := one_pos
  γ₀_pos := one_pos
  lm_pos := by norm_num
  γm_pos := one_pos

theorem witnessThermal_a : witnessThermal.a = 1 := by
  rw [ThermalConstants.a_def]; dsimp only [witnessThermal]; norm_num

theorem witnessThermal_DStar : witnessThermal.DStar = 1 := by
  rw [ThermalConstants.DStar_def]; dsimp only [witnessThermal]; field_simp [Real.pi_ne_zero]

theorem witnessThermal_MStar : witnessThermal.MStar = 13437 / 10000 := by
  rw [ThermalConstants.MStar_def, witnessThermal_a]; dsimp only [witnessThermal]; norm_num

/-- Concrete growth and Lipschitz exponents (`μ = 2, ν = 1, β = 4, σ = 1`). -/
noncomputable def witnessExponents : GrowthExponents where
  μ := 2
  ν := 1
  β := 4
  σ := 1
  L1m := 1
  L1M := 11 / 10
  N1m := 1 / 20
  N1M := 3 / 50
  L2m := 1 / 10000
  L2M := 11 / 100000
  N2m := 1 / 1000000
  N2M := 11 / 10000000
  L1Bar := 1 / 100
  N1Bar := 1 / 1000
  L2Bar := 1 / 10000000
  N2Bar := 1 / 10000000
  one_lt_μ := by norm_num
  ν_pos := by norm_num
  ν_lt_μ := by norm_num
  σ_pos := by norm_num
  σ_add_two_lt_β := by norm_num
  L1m_pos := by norm_num
  L1m_le_L1M := by norm_num
  N1m_pos := by norm_num
  N1m_le_N1M := by norm_num
  L2m_pos := by norm_num
  L2m_le_L2M := by norm_num
  N2m_pos := by norm_num
  N2m_le_N2M := by norm_num
  L1Bar_nonneg := by norm_num
  N1Bar_nonneg := by norm_num
  L1Bar_add_N1Bar_pos := by norm_num
  L2Bar_nonneg := by norm_num
  N2Bar_nonneg := by norm_num
  L2Bar_add_N2Bar_pos := by norm_num

/-- Function-dependent nonlinear liquid conductivity `L₁`. -/
noncomputable def witnessL1 (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  (21 / 20) * η ^ (-2 : ℝ) + (1 / 100) * min 1 (η ^ (-2 : ℝ)) * clampUnit (f η)

/-- Function-dependent nonlinear liquid heat capacity `N₁`. -/
noncomputable def witnessN1 (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  (11 / 200) * η ^ (-1 : ℝ) + (1 / 1000) * min 1 (η ^ (-1 : ℝ)) * clampUnit (f η)

/-- Function-dependent nonlinear solid conductivity `L₂`. -/
noncomputable def witnessL2 (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (21 / 200000) * ξ ^ (4 : ℝ) + (1 / 10000000) * min 1 (ξ ^ (4 : ℝ)) * clampUnit (f ξ)

/-- Function-dependent nonlinear solid heat capacity `N₂`. -/
noncomputable def witnessN2 (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (21 / 20000000) * ξ ^ (1 : ℝ) + (1 / 100000000) * min 1 (ξ ^ (1 : ℝ)) * clampUnit (f ξ)

/-- All four nonlinear coefficient operators depend non-trivially on `f`. -/
theorem witness_operators_nontrivial :
    witnessL1 (fun _ => 1) 1 ≠ witnessL1 (fun _ => -1) 1 ∧
      witnessN1 (fun _ => 1) 1 ≠ witnessN1 (fun _ => -1) 1 ∧
      witnessL2 (fun _ => 1) 1 ≠ witnessL2 (fun _ => -1) 1 ∧
      witnessN2 (fun _ => 1) 1 ≠ witnessN2 (fun _ => -1) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [witnessL1, witnessN1, witnessL2, witnessN2, clampUnit]
    norm_num

private theorem clamp_op_bounds {lo mid hi d p s : ℝ} (hs : 0 < s) (hd : 0 ≤ d)
    (hlo : lo ≤ mid - d) (hhi : mid + d ≤ hi) (y : ℝ) :
    lo * s ^ p ≤ mid * s ^ p + d * min 1 (s ^ p) * clampUnit y ∧
      mid * s ^ p + d * min 1 (s ^ p) * clampUnit y ≤ hi * s ^ p := by
  have hp : 0 ≤ s ^ p := Real.rpow_nonneg hs.le _
  have hm_nn : 0 ≤ min 1 (s ^ p) := le_min zero_le_one hp
  have hm_le : min 1 (s ^ p) ≤ s ^ p := min_le_right _ _
  have hc := clampUnit_bounds y
  have hdm_nn : 0 ≤ d * min 1 (s ^ p) := mul_nonneg hd hm_nn
  have h1 : -(d * min 1 (s ^ p)) ≤ d * min 1 (s ^ p) * clampUnit y := by
    simpa [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hc.1 hdm_nn
  have h2 : d * min 1 (s ^ p) * clampUnit y ≤ d * min 1 (s ^ p) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hc.2 hdm_nn
  have h3 : d * min 1 (s ^ p) ≤ d * s ^ p := mul_le_mul_of_nonneg_left hm_le hd
  have hlo' : lo * s ^ p ≤ (mid - d) * s ^ p := mul_le_mul_of_nonneg_right hlo hp
  have hhi' : (mid + d) * s ^ p ≤ hi * s ^ p := mul_le_mul_of_nonneg_right hhi hp
  constructor <;> linarith

private theorem clamp_op_lip {mid d p bar s : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (hdb : d ≤ bar)
    {f g : ℝ → ℝ} {S : Set ℝ} (hbdd : BddAbove ((fun τ => |f τ - g τ|) '' S))
    (hsS : s ∈ S) :
    |(mid * s ^ p + d * min 1 (s ^ p) * clampUnit (f s)) -
        (mid * s ^ p + d * min 1 (s ^ p) * clampUnit (g s))| ≤
      bar * sSup ((fun τ => |f τ - g τ|) '' S) := by
  have hm_nn : 0 ≤ min 1 (s ^ p) := le_min zero_le_one (Real.rpow_nonneg hs.le _)
  have hm_le : min 1 (s ^ p) ≤ 1 := min_le_left _ _
  have heq : (mid * s ^ p + d * min 1 (s ^ p) * clampUnit (f s)) -
      (mid * s ^ p + d * min 1 (s ^ p) * clampUnit (g s)) =
      d * min 1 (s ^ p) * (clampUnit (f s) - clampUnit (g s)) := by ring
  rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hd hm_nn)]
  have hsup : |f s - g s| ≤ sSup ((fun τ => |f τ - g τ|) '' S) := le_csSup hbdd ⟨s, hsS, rfl⟩
  calc
    d * min 1 (s ^ p) * |clampUnit (f s) - clampUnit (g s)| ≤ d * 1 * |f s - g s| :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm_le hd) (abs_clampUnit_sub_le _ _) (abs_nonneg _)
        (mul_nonneg hd zero_le_one)
    _ = d * |f s - g s| := by ring
    _ ≤ bar * sSup ((fun τ => |f τ - g τ|) '' S) :=
      mul_le_mul hdb hsup (abs_nonneg _) (hd.trans hdb)

private theorem bddAbove_abs_sub_of_bddAbove {f₂ g₂ : ℝ → ℝ} {α₀ : ℝ}
    (hf₂b : BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀))
    (hg₂b : BddAbove ((fun τ => |g₂ τ|) '' Set.Ici α₀)) :
    BddAbove ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀) := by
  rcases hf₂b with ⟨M₁, hM₁⟩
  rcases hg₂b with ⟨M₂, hM₂⟩
  refine ⟨M₁ + M₂, ?_⟩
  rintro y ⟨τ, hτ, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (hM₁ ⟨τ, hτ, rfl⟩) (hM₂ ⟨τ, hτ, rfl⟩))

/-- `HasIntervalBounds` holds for `(witnessL1, witnessN1, witnessL2, witnessN2)` on every
compact interval `[αmin, αmax]` with `0 < αmin`. -/
theorem witness_hasIntervalBounds {αmin αmax : ℝ} (hmin : 0 < αmin) :
    HasIntervalBounds witnessExponents witnessL1 witnessN1 witnessL2 witnessN2 αmin αmax := by
  have hcont_rpow_Ioc : ∀ α₀ p : ℝ, ContinuousOn (fun s : ℝ => s ^ p) (Set.Ioc 0 α₀) :=
    fun α₀ p s hs => (Real.continuousAt_rpow_const s p (Or.inl hs.1.ne')).continuousWithinAt
  have hcont_rpow_Ici : ∀ α₀ p : ℝ, 0 < α₀ → ContinuousOn (fun s : ℝ => s ^ p) (Set.Ici α₀) :=
    fun α₀ p hα₀ s hs =>
      (Real.continuousAt_rpow_const s p (Or.inl (hα₀.trans_le hs).ne')).continuousWithinAt
  refine
    { L1_cont := fun α₀ _ f₁ hf₁ => ?_
      N1_cont := fun α₀ _ f₁ hf₁ => ?_
      L2_cont := fun α₀ hmem f₂ hf₂ _ => ?_
      N2_cont := fun α₀ hmem f₂ hf₂ _ => ?_
      L1_bounds := fun _ _ f₁ _ η hη => by
        dsimp only [witnessExponents, witnessL1]
        exact clamp_op_bounds hη.1 (by norm_num) (by norm_num) (by norm_num) (f₁ η)
      N1_bounds := fun _ _ f₁ _ η hη => by
        dsimp only [witnessExponents, witnessN1]
        exact clamp_op_bounds hη.1 (by norm_num) (by norm_num) (by norm_num) (f₁ η)
      L2_bounds := fun _ hmem f₂ _ _ ξ hξ => by
        dsimp only [witnessExponents, witnessL2]
        exact clamp_op_bounds (lt_of_lt_of_le hmin (hmem.1.trans hξ)) (by norm_num)
          (by norm_num) (by norm_num) (f₂ ξ)
      N2_bounds := fun _ hmem f₂ _ _ ξ hξ => by
        dsimp only [witnessExponents, witnessN2]
        exact clamp_op_bounds (lt_of_lt_of_le hmin (hmem.1.trans hξ)) (by norm_num)
          (by norm_num) (by norm_num) (f₂ ξ)
      L1_lip := fun α₀ _ f₁ g₁ hf₁ hg₁ η hη => by
        dsimp only [witnessExponents, witnessL1]
        exact clamp_op_lip hη.1 (by norm_num) (by norm_num)
          (isCompact_Icc.image_of_continuousOn (hf₁.sub hg₁).abs).bddAbove
          (Set.Ioc_subset_Icc_self hη)
      N1_lip := fun α₀ _ f₁ g₁ hf₁ hg₁ η hη => by
        dsimp only [witnessExponents, witnessN1]
        exact clamp_op_lip hη.1 (by norm_num) (by norm_num)
          (isCompact_Icc.image_of_continuousOn (hf₁.sub hg₁).abs).bddAbove
          (Set.Ioc_subset_Icc_self hη)
      L2_lip := fun α₀ hmem f₂ g₂ _ _ hf₂b hg₂b ξ hξ => by
        dsimp only [witnessExponents, witnessL2]
        exact clamp_op_lip (lt_of_lt_of_le hmin (hmem.1.trans hξ)) (by norm_num) (by norm_num)
          (bddAbove_abs_sub_of_bddAbove hf₂b hg₂b) hξ
      N2_lip := fun α₀ hmem f₂ g₂ _ _ hf₂b hg₂b ξ hξ => by
        dsimp only [witnessExponents, witnessN2]
        exact clamp_op_lip (lt_of_lt_of_le hmin (hmem.1.trans hξ)) (by norm_num) (by norm_num)
          (bddAbove_abs_sub_of_bddAbove hf₂b hg₂b) hξ }
  · have hcomp := continuous_clampUnit.comp_continuousOn (hf₁.mono Set.Ioc_subset_Icc_self)
    exact (continuousOn_const.mul (hcont_rpow_Ioc α₀ (-2))).add
      ((continuousOn_const.mul ((continuous_const.min continuous_id).comp_continuousOn
        (hcont_rpow_Ioc α₀ (-2)))).mul hcomp)
  · have hcomp := continuous_clampUnit.comp_continuousOn (hf₁.mono Set.Ioc_subset_Icc_self)
    exact (continuousOn_const.mul (hcont_rpow_Ioc α₀ (-1))).add
      ((continuousOn_const.mul ((continuous_const.min continuous_id).comp_continuousOn
        (hcont_rpow_Ioc α₀ (-1)))).mul hcomp)
  · have hα₀ : 0 < α₀ := hmin.trans_le hmem.1
    have hcomp := continuous_clampUnit.comp_continuousOn hf₂
    exact (continuousOn_const.mul (hcont_rpow_Ici α₀ 4 hα₀)).add
      ((continuousOn_const.mul ((continuous_const.min continuous_id).comp_continuousOn
        (hcont_rpow_Ici α₀ 4 hα₀))).mul hcomp)
  · have hα₀ : 0 < α₀ := hmin.trans_le hmem.1
    have hcomp := continuous_clampUnit.comp_continuousOn hf₂
    exact (continuousOn_const.mul (hcont_rpow_Ici α₀ 1 hα₀)).add
      ((continuousOn_const.mul ((continuous_const.min continuous_id).comp_continuousOn
        (hcont_rpow_Ici α₀ 1 hα₀))).mul hcomp)

end WitnessOperators

section WitnessEstimates

theorem witness_phiHat_one_twentieth_gt_one :
    1 < phiHat witnessThermal witnessExponents (1 / 20) := by
  rw [phiHat_def, F2Bar_def, witnessThermal_a]
  dsimp only [witnessExponents]
  have h1 : (1 / 20 : ℝ) ^ (4 : ℝ) = (1 / 20 : ℝ) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : (1 / 20 : ℝ) ^ (4 - 1 : ℝ) = (1 / 20 : ℝ) ^ 3 := by
    rw [show (4 - 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : (1 / 20 : ℝ) ^ (2 * 4 - 1 - 1 : ℝ) = (1 / 20 : ℝ) ^ 6 := by
    rw [show (2 * 4 - 1 - 1 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h4 : (1 / 20 : ℝ) ^ (2 * 4 : ℝ) = (1 / 20 : ℝ) ^ 8 := by
    rw [show (2 * 4 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h5 : (1 / 20 : ℝ) ^ (4 - (1 + 2) : ℝ) = 1 / 20 := by
    rw [show (4 - (1 + 2) : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [h1, h2, h3, h4, h5]
  have hexp : 1 ≤ Real.exp (1 * (11 / 10000000) / ((1 / 10000) * (4 - (1 + 1))) / (1 / 20)) :=
    Real.one_le_exp_iff.2 (by norm_num)
  have hpref : (10 : ℝ) < 2 * (11 / 100000) * (1 / 20) ^ 4 * 4 *
      ((1 / 20 * 1 / (4 * (1 / 10000) ^ 2) * ((1 / 10000000) / (4 - 1) / (1 / 20) ^ 3 +
        1 / 10000000 * (11 / 10000000) / (1 / 10000 * (2 * 4 - 1 - 1)) / (1 / 20) ^ 6) /
        (1 / 20) ^ 4 + 1 / 10000000 / (2 * 4 * (1 / 10000) ^ 2) / (1 / 20) ^ 8)) := by
    norm_num
  nlinarith

theorem witness_phiHat_seven_tenths_lt_one :
    phiHat witnessThermal witnessExponents (7 / 10) < 1 := by
  rw [phiHat_def, F2Bar_def, witnessThermal_a]
  dsimp only [witnessExponents]
  have h1 : (7 / 10 : ℝ) ^ (4 : ℝ) = (7 / 10 : ℝ) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : (7 / 10 : ℝ) ^ (4 - 1 : ℝ) = (7 / 10 : ℝ) ^ 3 := by
    rw [show (4 - 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : (7 / 10 : ℝ) ^ (2 * 4 - 1 - 1 : ℝ) = (7 / 10 : ℝ) ^ 6 := by
    rw [show (2 * 4 - 1 - 1 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h4 : (7 / 10 : ℝ) ^ (2 * 4 : ℝ) = (7 / 10 : ℝ) ^ 8 := by
    rw [show (2 * 4 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h5 : (7 / 10 : ℝ) ^ (4 - (1 + 2) : ℝ) = 7 / 10 := by
    rw [show (4 - (1 + 2) : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [h1, h2, h3, h4, h5]
  have hexp : Real.exp (1 * (11 / 10000000) / ((1 / 10000) * (4 - (1 + 1))) / (7 / 10)) < 3 :=
    (Real.exp_lt_exp.2 (by norm_num)).trans Real.exp_one_lt_three
  have hpref_nn : (0 : ℝ) ≤ 2 * (11 / 100000) * (7 / 10) ^ 4 * 4 *
      ((7 / 10 * 1 / (4 * (1 / 10000) ^ 2) * ((1 / 10000000) / (4 - 1) / (7 / 10) ^ 3 +
        1 / 10000000 * (11 / 10000000) / (1 / 10000 * (2 * 4 - 1 - 1)) / (7 / 10) ^ 6) /
        (7 / 10) ^ 4 + 1 / 10000000 / (2 * 4 * (1 / 10000) ^ 2) / (7 / 10) ^ 8)) := by
    norm_num
  have hpref_lt : (2 : ℝ) * (11 / 100000) * (7 / 10) ^ 4 * 4 *
      ((7 / 10 * 1 / (4 * (1 / 10000) ^ 2) * ((1 / 10000000) / (4 - 1) / (7 / 10) ^ 3 +
        1 / 10000000 * (11 / 10000000) / (1 / 10000 * (2 * 4 - 1 - 1)) / (7 / 10) ^ 6) /
        (7 / 10) ^ 4 + 1 / 10000000 / (2 * 4 * (1 / 10000) ^ 2) / (7 / 10) ^ 8)) < 1 / 10 := by
    norm_num
  nlinarith

theorem witness_phi_twelve_tenths_lt_one :
    phi witnessThermal witnessExponents (12 / 10) < 1 := by
  rw [phi_def, F1Bar_def, witnessThermal_DStar, witnessThermal_a]
  dsimp only [witnessExponents]
  have h1 : (12 / 10 : ℝ) ^ (2 * 2 + 1 : ℝ) = (12 / 10 : ℝ) ^ 5 := by
    rw [show (2 * 2 + 1 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : (12 / 10 : ℝ) ^ (3 * 2 - 1 + 1 : ℝ) = (12 / 10 : ℝ) ^ 6 := by
    rw [show (3 * 2 - 1 + 1 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : (12 / 10 : ℝ) ^ (2 * 2 : ℝ) = (12 / 10 : ℝ) ^ 4 := by
    rw [show (2 * 2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h1, h2, h3]
  norm_num

theorem witness_alpha_ordering :
    (1 / 20 : ℝ) < alpha01 witnessThermal witnessExponents ∧
      alpha01 witnessThermal witnessExponents < 7 / 10 ∧
      (7 / 10 : ℝ) < 12 / 10 ∧
      (12 / 10 : ℝ) < alpha02 witnessThermal witnessExponents := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · exact (one_lt_phiHat_iff witnessThermal witnessExponents (by norm_num)).1
      witness_phiHat_one_twentieth_gt_one
  · exact (phiHat_lt_one_iff witnessThermal witnessExponents (by norm_num)).1
      witness_phiHat_seven_tenths_lt_one
  · exact (phi_lt_one_iff witnessThermal witnessExponents (by norm_num)).1
      witness_phi_twelve_tenths_lt_one

theorem witness_hipQ0 :
    witnessThermal.Q₀ <
      2 * Real.pi * witnessThermal.lam0 * witnessThermal.θm /
        F1Bar witnessExponents witnessThermal.a (alpha01 witnessThermal witnessExponents) := by
  refine (hipQ0_iff_alpha01_lt_alpha02 witnessThermal witnessExponents).2 ?_
  rcases witness_alpha_ordering with ⟨_, h1, h2, h3⟩
  exact h1.trans (h2.trans h3)

theorem witness_left_wing :
    ∀ x ∈ Set.Ioc (alpha01 witnessThermal witnessExponents) (7 / 10),
      witnessThermal.MStar * x ^ 2 < Phi1 witnessThermal witnessExponents x := by
  intro x hx
  have hx_lo : (1 / 20 : ℝ) < x := lt_trans witness_alpha_ordering.1 hx.1
  have hx_hi : x ≤ 7 / 10 := hx.2
  have hx0 : 0 < x := lt_trans (by norm_num) hx_lo
  have hM_lt : witnessThermal.MStar * x ^ 2 < 7 / 10 := by
    rw [witnessThermal_MStar]
    have hsq : x ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := sq_le_sq' (by linarith) hx_hi
    nlinarith
  rw [Phi1_def, witnessThermal_DStar, witnessThermal_a]
  dsimp only [witnessExponents]
  have hp1 : x ^ (2 - 1 + 2 : ℝ) = x ^ 3 := by
    rw [show (2 - 1 + 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp2 : x ^ (4 : ℝ) = x ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp3 : x ^ (4 - 1 - 2 : ℝ) = x := by
    rw [show (4 - 1 - 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [hp1, hp2, hp3]
  have hpow3 : x ^ 3 ≤ (7 / 10 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hx0.le hx_hi 3
  have hpow4 : x ^ 4 ≤ (7 / 10 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hx0.le hx_hi 4
  have hexp1 : (9 / 10 : ℝ) ≤
      Real.exp (-(1 * (3 / 50) / 1 * x ^ 3 / (2 - 1 + 1))) := by
    have hlin := Real.add_one_le_exp (-(1 * (3 / 50) / 1 * x ^ 3 / (2 - 1 + 1)))
    nlinarith
  have hexp2 : Real.exp (1 / (4 - 1 - 1) * ((11 / 10000000) / (1 / 10000)) / x) < 3 := by
    have harg : 1 / (4 - 1 - 1) * ((11 / 10000000) / (1 / 10000)) / x < 1 := by
      have hden : 1 / (4 - 1 - 1) * ((11 / 10000000) / (1 / 10000)) = (11 / 2000 : ℝ) := by
        norm_num
      rw [hden, div_lt_one hx0]
      linarith
    exact (Real.exp_lt_exp.2 harg).trans Real.exp_one_lt_three
  have hsub : (11 / 100000 : ℝ) * 4 * x ^ 4 *
      Real.exp (1 / (4 - 1 - 1) * ((11 / 10000000) / (1 / 10000)) / x) < 1 / 10 := by
    have h1 : (11 / 100000 : ℝ) * 4 * x ^ 4 ≤ (11 / 100000 : ℝ) * 4 * (7 / 10) ^ 4 := by
      nlinarith
    have h2 : (11 / 100000 : ℝ) * 4 * (7 / 10) ^ 4 * 3 < 1 / 10 := by norm_num
    nlinarith [Real.exp_pos (1 / (4 - 1 - 1) * ((11 / 10000000) / (1 / 10000)) / x)]
  linarith

theorem witness_right_wing :
    ∀ x ∈ Set.Ico (12 / 10 : ℝ) (alpha02 witnessThermal witnessExponents),
      Phi2 witnessThermal witnessExponents x < witnessThermal.MStar * x ^ 2 := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hPhi2 : Phi2 witnessThermal witnessExponents x ≤ 1 := by
    rw [Phi2_def, witnessThermal_DStar, witnessThermal_a, one_mul, Real.exp_le_one_iff,
      neg_nonpos]
    dsimp only [witnessExponents]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)) (by norm_num)
  have hM : (1 : ℝ) < witnessThermal.MStar * x ^ 2 := by
    rw [witnessThermal_MStar]
    have hsq : (12 / 10 : ℝ) ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith [hx.1]) hx.1
    nlinarith
  linarith

theorem witness_cotaMStar :
    0 < 2 * (7 / 10) * witnessThermal.MStar -
      (witnessThermal.DStar * B1Sharp witnessThermal witnessExponents (12 / 10) +
        B2Sharp witnessThermal witnessExponents (7 / 10) (12 / 10)) := by
  have hB1 : B1Sharp witnessThermal witnessExponents (12 / 10) < 1 / 5 := by
    rw [B1Sharp_def, E1Bar_def, crossDelta1Const_def, crossF1Const_def, phi_def, F1Bar_def,
      witnessThermal_a, witnessThermal_DStar]
    dsimp only [witnessExponents]
    have h1 : (12 / 10 : ℝ) ^ (2 + 1 : ℝ) = (12 / 10 : ℝ) ^ 3 := by
      rw [show (2 + 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : (12 / 10 : ℝ) ^ (2 * 2 - 1 + 1 : ℝ) = (12 / 10 : ℝ) ^ 4 := by
      rw [show (2 * 2 - 1 + 1 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : (12 / 10 : ℝ) ^ (2 - 1 : ℝ) = 12 / 10 := by
      rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one]
    have h4 : (12 / 10 : ℝ) ^ (2 * 2 + 1 : ℝ) = (12 / 10 : ℝ) ^ 5 := by
      rw [show (2 * 2 + 1 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h5 : (12 / 10 : ℝ) ^ (3 * 2 - 1 + 1 : ℝ) = (12 / 10 : ℝ) ^ 6 := by
      rw [show (3 * 2 - 1 + 1 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h6 : (12 / 10 : ℝ) ^ (2 * 2 : ℝ) = (12 / 10 : ℝ) ^ 4 := by
      rw [show (2 * 2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h7 : (12 / 10 : ℝ) ^ (2 - 1 + 1 : ℝ) = (12 / 10 : ℝ) ^ 2 := by
      rw [show (2 - 1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, h2, h3, h4, h5, h6, h7]
    norm_num
  have hB2 : B2Sharp witnessThermal witnessExponents (7 / 10) (12 / 10) < 7 / 10 := by
    rw [B2Sharp_def, crossDelta2Const_def, crossF2Const_def, crossE2Const_def,
      invF2InfUpper_def, witnessThermal_a]
    have hphiHat : phiHat witnessThermal witnessExponents (7 / 10) < 1 / 10 := by
      rw [phiHat_def, F2Bar_def, witnessThermal_a]
      dsimp only [witnessExponents]
      rw [show (4 - 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (2 * 4 - 1 - 1 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (2 * 4 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 - (1 + 2) : ℝ) = 1 by norm_num, Real.rpow_one,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hexp : Real.exp (1 * (11 / 10000000) / ((1 / 10000) * (4 - (1 + 1))) / (7 / 10)) < 3 :=
        (Real.exp_lt_exp.2 (by norm_num)).trans Real.exp_one_lt_three
      have hpref_nn : (0 : ℝ) ≤ 2 * (11 / 100000) * (7 / 10) ^ 4 * 4 *
          ((7 / 10 * 1 / (4 * (1 / 10000) ^ 2) * ((1 / 10000000) / (4 - 1) / (7 / 10) ^ 3 +
            1 / 10000000 * (11 / 10000000) / (1 / 10000 * (2 * 4 - 1 - 1)) / (7 / 10) ^ 6) /
            (7 / 10) ^ 4 + 1 / 10000000 / (2 * 4 * (1 / 10000) ^ 2) / (7 / 10) ^ 8)) := by
        norm_num
      have hpref_lt : (2 : ℝ) * (11 / 100000) * (7 / 10) ^ 4 * 4 *
          ((7 / 10 * 1 / (4 * (1 / 10000) ^ 2) * ((1 / 10000000) / (4 - 1) / (7 / 10) ^ 3 +
            1 / 10000000 * (11 / 10000000) / (1 / 10000 * (2 * 4 - 1 - 1)) / (7 / 10) ^ 6) /
            (7 / 10) ^ 4 + 1 / 10000000 / (2 * 4 * (1 / 10000) ^ 2) / (7 / 10) ^ 8)) < 1 / 30 := by
        norm_num
      nlinarith
    have hphiHat_nn : 0 ≤ phiHat witnessThermal witnessExponents (7 / 10) :=
      phiHat_nonneg witnessThermal witnessExponents (by norm_num)
    have hinv_bd :
        witnessExponents.L2M * witnessExponents.β * (12 / 10 : ℝ) ^ witnessExponents.β *
          Real.exp (1 / (witnessExponents.β - witnessExponents.σ - 1) *
            (witnessExponents.N2M / witnessExponents.L2m) /
            (7 / 10 : ℝ) ^ (witnessExponents.β - witnessExponents.σ - 2)) ≤ 3 / 1000 := by
      dsimp only [witnessExponents]
      rw [show (4 - 1 - 2 : ℝ) = 1 by norm_num, Real.rpow_one,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hexp : Real.exp (1 / (4 - 1 - 1) * ((11 / 10000000) / (1 / 10000)) / (7 / 10)) < 3 :=
        (Real.exp_lt_exp.2 (by norm_num)).trans Real.exp_one_lt_three
      nlinarith
    have hinv_nn : 0 ≤
        witnessExponents.L2M * witnessExponents.β * (12 / 10 : ℝ) ^ witnessExponents.β *
          Real.exp (1 / (witnessExponents.β - witnessExponents.σ - 1) *
            (witnessExponents.N2M / witnessExponents.L2m) /
            (7 / 10 : ℝ) ^ (witnessExponents.β - witnessExponents.σ - 2)) := by
      dsimp only [witnessExponents]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by norm_num))
        (Real.rpow_nonneg (by norm_num) _)) (Real.exp_pos _).le
    have hcrossF2 :
        1 / (witnessExponents.L2m * (7 / 10 : ℝ) ^ (witnessExponents.β + 1)) +
          (1 * (witnessExponents.N2M / witnessExponents.L2m) *
              (1 + 1 / (witnessExponents.β - witnessExponents.σ - 1)) *
              (7 / 10 : ℝ) ^ (witnessExponents.σ - witnessExponents.β + 1)) /
            (witnessExponents.L2m * witnessExponents.β * (7 / 10 : ℝ) ^ witnessExponents.β) ≤
          60000 := by
      dsimp only [witnessExponents]
      rw [show (4 + 1 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (1 - 4 + 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_natCast,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hF2Bar : F2Bar witnessExponents 1 (7 / 10) ≤ 30 := by
      rw [F2Bar_def]; dsimp only [witnessExponents]
      rw [show (4 - 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (2 * 4 - 1 - 1 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (2 * 4 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hcrossF2_nn : 0 ≤
        1 / (witnessExponents.L2m * (7 / 10 : ℝ) ^ (witnessExponents.β + 1)) +
          (1 * (witnessExponents.N2M / witnessExponents.L2m) *
              (1 + 1 / (witnessExponents.β - witnessExponents.σ - 1)) *
              (7 / 10 : ℝ) ^ (witnessExponents.σ - witnessExponents.β + 1)) /
            (witnessExponents.L2m * witnessExponents.β * (7 / 10 : ℝ) ^ witnessExponents.β) :=
      add_nonneg (one_div_nonneg.2 (mul_nonneg witnessExponents.L2m_pos.le
        (Real.rpow_nonneg (by norm_num) _)))
        (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_one
          (div_nonneg witnessExponents.N2M_pos.le witnessExponents.L2m_pos.le))
          (add_nonneg zero_le_one (one_div_nonneg.2
            (by linarith [witnessExponents.σ_add_two_lt_β]))))
          (Real.rpow_nonneg (by norm_num) _))
          (mul_nonneg (mul_nonneg witnessExponents.L2m_pos.le witnessExponents.β_pos.le)
            (Real.rpow_nonneg (by norm_num) _)))
    have hF2Bar_nn : 0 ≤ F2Bar witnessExponents 1 (7 / 10) :=
      @F2Bar_nonneg witnessExponents 1 (7 / 10) zero_le_one (by norm_num)
    set U := witnessExponents.L2M * witnessExponents.β * (12 / 10 : ℝ) ^ witnessExponents.β *
        Real.exp (1 / (witnessExponents.β - witnessExponents.σ - 1) *
          (witnessExponents.N2M / witnessExponents.L2m) /
          (7 / 10 : ℝ) ^ (witnessExponents.β - witnessExponents.σ - 2))
    set CF := 1 / (witnessExponents.L2m * (7 / 10 : ℝ) ^ (witnessExponents.β + 1)) +
        (1 * (witnessExponents.N2M / witnessExponents.L2m) *
            (1 + 1 / (witnessExponents.β - witnessExponents.σ - 1)) *
            (7 / 10 : ℝ) ^ (witnessExponents.σ - witnessExponents.β + 1)) /
          (witnessExponents.L2m * witnessExponents.β * (7 / 10 : ℝ) ^ witnessExponents.β)
    have hdiv_le : 2 * U * CF / (1 - phiHat witnessThermal witnessExponents (7 / 10)) ≤ 400 := by
      have hnum_le : 2 * U * CF ≤ 2 * (3 / 1000) * 60000 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv_bd zero_le_two) hcrossF2 hcrossF2_nn
          (by linarith [hinv_nn])
      have hden_ge : (9 / 10 : ℝ) ≤ 1 - phiHat witnessThermal witnessExponents (7 / 10) := by
        linarith
      calc
        2 * U * CF / (1 - phiHat witnessThermal witnessExponents (7 / 10)) ≤
            (2 * (3 / 1000) * 60000) / (9 / 10) :=
          div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
        _ = 400 := by norm_num
    have hU2 : U ^ 2 ≤ (3 / 1000 : ℝ) ^ 2 := by nlinarith
    have hbracket : F2Bar witnessExponents 1 (7 / 10) *
        (2 * U * CF / (1 - phiHat witnessThermal witnessExponents (7 / 10))) + CF ≤
        30 * 400 + 60000 := by
      have h1 : F2Bar witnessExponents 1 (7 / 10) *
          (2 * U * CF / (1 - phiHat witnessThermal witnessExponents (7 / 10))) ≤ 30 * 400 :=
        mul_le_mul hF2Bar hdiv_le
          (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hinv_nn) hcrossF2_nn) (by linarith))
          (by norm_num)
      linarith
    have hbr_nn : 0 ≤ F2Bar witnessExponents 1 (7 / 10) *
        (2 * U * CF / (1 - phiHat witnessThermal witnessExponents (7 / 10))) + CF :=
      add_nonneg (mul_nonneg hF2Bar_nn (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hinv_nn)
        hcrossF2_nn) (by linarith))) hcrossF2_nn
    have hprod_le : (F2Bar witnessExponents 1 (7 / 10) *
        (2 * U * CF / (1 - phiHat witnessThermal witnessExponents (7 / 10))) + CF) * U ^ 2 ≤
        (30 * 400 + 60000) * (3 / 1000) ^ 2 :=
      mul_le_mul hbracket hU2 (sq_nonneg _) (by norm_num)
    have hlt : ((30 : ℝ) * 400 + 60000) * (3 / 1000) ^ 2 < 7 / 10 := by norm_num
    exact hprod_le.trans_lt hlt
  rw [witnessThermal_DStar, witnessThermal_MStar]
  linarith

/-- Joint non-vacuity witness satisfying all hypotheses of Theorems 1, 2, and 3
simultaneously and producing a unique global integral solution `(α₀*, f₁, f₂)`. -/
theorem witness_unique_integral_solution :
    ∃ α₀Star ∈ Set.Ioo (7 / 10 : ℝ) (12 / 10),
      (∀ (hα₀ : 0 < α₀Star) (hlt : α₀Star < alpha02 witnessThermal witnessExponents)
        (hgt : alpha01 witnessThermal witnessExponents < α₀Star)
        (hb : HasFixedAlphaBounds witnessExponents witnessL1 witnessN1 witnessL2 witnessN2
          α₀Star hα₀),
        Phi witnessThermal witnessL1 witnessN1 witnessL2 witnessN2 α₀Star
          (Set.IccExtend hα₀.le (f1Sol witnessThermal hα₀ hlt hb))
          (Set.IciExtend (f2Sol witnessThermal hα₀ hgt hb).1) =
          witnessThermal.MStar * α₀Star ^ 2) ∧
      (∀ α₀ (hmem : α₀ ∈ Set.Ioo (alpha01 witnessThermal witnessExponents)
          (alpha02 witnessThermal witnessExponents))
        (hb : HasFixedAlphaBounds witnessExponents witnessL1 witnessN1 witnessL2 witnessN2 α₀
          (lt_trans (alpha01_pos witnessThermal witnessExponents) hmem.1))
        (f₁ : C0 α₀) (f₂ : Cb α₀) (_ : f₂ ∈ targetSubset α₀),
        (∀ η : Set.Icc (0 : ℝ) α₀,
          f₁ η = witnessThermal.DStar * (F1 witnessL1 witnessN1 witnessThermal.a α₀ α₀
              (Set.IccExtend
                (lt_trans (alpha01_pos witnessThermal witnessExponents) hmem.1).le f₁) -
            F1 witnessL1 witnessN1 witnessThermal.a α₀ η.1
              (Set.IccExtend (lt_trans (alpha01_pos witnessThermal witnessExponents) hmem.1).le
                f₁))) →
        (∀ ξ : Set.Ici α₀,
          f₂ ξ = -F2 witnessL2 witnessN2 witnessThermal.a α₀ ξ.1 (Set.IciExtend f₂) /
            F2Inf witnessL2 witnessN2 witnessThermal.a α₀ (Set.IciExtend f₂)) →
        Phi witnessThermal witnessL1 witnessN1 witnessL2 witnessN2 α₀
          (Set.IccExtend (lt_trans (alpha01_pos witnessThermal witnessExponents) hmem.1).le f₁)
          (Set.IciExtend f₂) = witnessThermal.MStar * α₀ ^ 2 →
        α₀ = α₀Star ∧
          f₁ = f1Sol witnessThermal
            (lt_trans (alpha01_pos witnessThermal witnessExponents) hmem.1) hmem.2 hb ∧
          f₂ = (f2Sol witnessThermal
            (lt_trans (alpha01_pos witnessThermal witnessExponents) hmem.1) hmem.1 hb).1) :=
  existsUnique_integral_system witnessThermal witness_hipQ0 witness_alpha_ordering.2.1
    witness_alpha_ordering.2.2.1 witness_alpha_ordering.2.2.2
    (witness_hasIntervalBounds (by norm_num)) witness_left_wing witness_right_wing
    witness_cotaMStar

/-- Joint non-vacuity witness applying Repaired Theorem 4 (`existsUnique_similarity_stefan_pde`)
to produce a unique classical cylindrical Stefan PDE solution `(θ₁, θ₂, α)`. -/
theorem witness_similarity_stefan_pde :
    ∃ (α₀Star : ℝ) (hmemStar : α₀Star ∈ Set.Ioo (7 / 10 : ℝ) (12 / 10)),
      let hα₀Star := lt_trans (alpha01_pos witnessThermal witnessExponents)
        (witness_alpha_ordering.2.1.trans (Set.mem_Ioo.1 hmemStar).1)
      let hbStar := (witness_hasIntervalBounds (by norm_num : (0 : ℝ) < 7 / 10)).toFixed
        (Set.Ioo_subset_Icc_self hmemStar) hα₀Star
      let f₁Star := Set.IccExtend hα₀Star.le (f1Sol witnessThermal hα₀Star
        ((Set.mem_Ioo.1 hmemStar).2.trans witness_alpha_ordering.2.2.2) hbStar)
      let f₂Star := Set.IciExtend (f2Sol witnessThermal hα₀Star
        (witness_alpha_ordering.2.1.trans (Set.mem_Ioo.1 hmemStar).1) hbStar).1
      IsStefanPDESol witnessThermal (liquidTemp witnessThermal α₀Star f₁Star)
        (solidTemp witnessThermal α₀Star f₂Star) (freeBoundary witnessThermal α₀Star)
        (fun r t => witnessThermal.lam0 * witnessL1 f₁Star (simVar witnessThermal α₀Star r t))
        (fun r t => witnessThermal.c₀ * witnessThermal.γ₀ *
          witnessN1 f₁Star (simVar witnessThermal α₀Star r t))
        (fun r t => witnessThermal.lam0 * witnessL2 f₂Star (simVar witnessThermal α₀Star r t))
        (fun r t => witnessThermal.c₀ * witnessThermal.γ₀ *
          witnessN2 f₂Star (simVar witnessThermal α₀Star r t)) := by
  obtain ⟨α₀Star, hmemStar, hpde, _⟩ :=
    existsUnique_similarity_stefan_pde witnessThermal witness_hipQ0 witness_alpha_ordering.2.1
      witness_alpha_ordering.2.2.1 witness_alpha_ordering.2.2.2
      (witness_hasIntervalBounds (by norm_num)) witness_left_wing witness_right_wing
      witness_cotaMStar
  exact ⟨α₀Star, hmemStar, hpde⟩

end WitnessEstimates

end Papers.arxiv_2311_03086

end
