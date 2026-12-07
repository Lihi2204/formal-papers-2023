module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09866.HeatSemigroup
public import Papers.arxiv_2302_09866.LimitPDEExistence

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Level-Set Regularity, Short-Time Gradient Bounds, and Subdifferential Decomposition

Formalizes the level-set regularity condition, uniform short-time `O(√t)` `L^∞` and `C^1` bounds
for subdifferential mild solutions, and the continuous/jump decomposition of `∂H_∞` in Section 6.2.2
(`\label{lem:estimatesv0}`, `\label{prop:v_t-v_0}`, `\label{ints:Ist}`) of `arXiv:2302.09866v4`:

1. **Level-set non-degeneracy** (`IsRegularAtLevel`) on `UnitAddTorus (Fin d)`, coordinate partial-
   derivative characterization, affine equivalence between `[0, 1]`-density thresholds
   `p₀(T), 1 - p₀(T)` and centered thresholds `±2ρ(T)`, and uniform positive lower directional
   derivative bounds on compact level-set neighborhoods.
2. **Uniform short-time `O(√t)` estimates** (`exists_sub_le_sqrt_of_isSubdiffMildSolution`,
   `exists_c1_and_sub_le_sqrt_of_isSubdiffMildSolution`, `\label{lem:estimatesv0}`) for both
   `‖v(t) - v₀‖_∞` and `‖∇ v(t) - ∇ v₀‖_∞`, uniform over all subdifferential mild solutions
   starting from `v₀`.
3. **Continuous/jump subdifferential decomposition** (`schellingContPart`, `\label{ints:Ist}`),
   separating `∂H_∞` into its `1`-Lipschitz clamping part `f_∞` and its jump remainder localized to
   threshold bands around `±2ρ(T)`.

All results are proved under standard Lean axioms.

## Main declarations

* `IsRegularAtLevel`, `isRegularAtLevel_iff_exists_single_ne_zero`,
  `isRegularAtLevel_two_mul_sub_one_iff`, `isRegularAtLevel_thresholds_iff`,
  `exists_pos_and_abs_fderiv_single_ge_of_isRegularAtLevel`: non-degenerate level-set condition and
  uniform lower coordinate derivative bound on tubular value bands.
* `exists_bound_and_lipschitz_periodic_c1`, `exists_sub_le_sqrt_of_isSubdiffMildSolution`,
  `exists_c1_and_sub_le_sqrt_of_isSubdiffMildSolution`: periodic `C^1` bounds, spatial `C^1`
  regularity, and uniform `O(√t)` `L^∞` and `C^1` short-time bounds (`\label{lem:estimatesv0}`).
* `schellingContPart`, `lipschitzWith_schellingContPart`, `abs_sub_schellingContPart_le`,
  `sub_schellingContPart_eq_of_gt_abs`: continuous `1`-Lipschitz part `f_∞` of `∂H_∞` and jump-part
  localization outside threshold bands (`\label{ints:Ist}`).

## Source correspondence (`schelling_fin1_arxiv_fev2023_v2.tex`)

* `\label{lem:estimatesv0}`: `exists_bound_and_lipschitz_periodic_c1`,
  `exists_sub_le_sqrt_of_isSubdiffMildSolution`,
  `exists_c1_and_sub_le_sqrt_of_isSubdiffMildSolution`.
* `\label{prop:v_t-v_0}`, `\label{ints:Ist}`: `IsRegularAtLevel`,
  `isRegularAtLevel_iff_exists_single_ne_zero`, `isRegularAtLevel_two_mul_sub_one_iff`,
  `isRegularAtLevel_thresholds_iff`, `exists_pos_and_abs_fderiv_single_ge_of_isRegularAtLevel`,
  `schellingContPart`, `lipschitzWith_schellingContPart`, `abs_sub_schellingContPart_le`,
  `sub_schellingContPart_eq_of_gt_abs`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology WithLp
open scoped BigOperators ContDiff Convolution NNReal ENNReal

namespace Papers.arxiv_2302_09866

/-! ### 1. Level-Set Non-Degeneracy and Uniform Lower Gradient Bound -/

/-- A profile `v₀ : UnitAddTorus (Fin d) → ℝ` is regular at level `q` if the spatial Fréchet
derivative of its Euclidean lift `y ↦ v₀ (torusProj y)` never vanishes on `{z | v₀ (torusProj z) =
q}`. -/
@[expose]
def IsRegularAtLevel {d : ℕ} (q : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin d), v₀ (torusProj z) = q →
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y)) z ≠ 0

/-- Definitional expansion of `IsRegularAtLevel`. -/
theorem isRegularAtLevel_def {d : ℕ} (q : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ) :
    IsRegularAtLevel q v₀ = ∀ z : EuclideanSpace ℝ (Fin d), v₀ (torusProj z) = q →
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y)) z ≠ 0 := rfl

@[simp]
theorem isRegularAtLevel_iff {d : ℕ} {q : ℝ} {v₀ : UnitAddTorus (Fin d) → ℝ} :
    IsRegularAtLevel q v₀ ↔ ∀ z : EuclideanSpace ℝ (Fin d), v₀ (torusProj z) = q →
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y)) z ≠ 0 := Iff.rfl

/-- Coordinate characterization of `IsRegularAtLevel`: `fderiv` is nonzero at `z` if and only if
some standard basis partial derivative along `EuclideanSpace.single k 1` is nonzero. -/
theorem isRegularAtLevel_iff_exists_single_ne_zero {d : ℕ} {q : ℝ}
    {v₀ : UnitAddTorus (Fin d) → ℝ} :
    IsRegularAtLevel q v₀ ↔ ∀ z : EuclideanSpace ℝ (Fin d), v₀ (torusProj z) = q →
      ∃ k : Fin d,
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y)) z
          (EuclideanSpace.single k 1) ≠ 0 := by
  refine forall_congr' fun z ↦ imp_congr_right fun _ ↦ ⟨fun hne ↦ ?_, ?_⟩
  · by_contra! hall; apply hne; ext w
    have hw : w = ∑ k : Fin d, w.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    rw [hw, map_sum, zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [map_smul, hall k, smul_zero]
  · rintro ⟨k, hk⟩ h0; exact hk (by simp [h0])

/-- Centering invariance of level-set regularity: `2 * u₀ - 1` is regular at `2 * q - 1` if and
only if `u₀` is regular at `q`. -/
theorem isRegularAtLevel_two_mul_sub_one_iff {d : ℕ} {q : ℝ} {u₀ : UnitAddTorus (Fin d) → ℝ} :
    IsRegularAtLevel (2 * q - 1) (fun x ↦ 2 * u₀ x - 1) ↔ IsRegularAtLevel q u₀ := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hfderiv (z : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 * u₀ (torusProj y) - 1) z =
        (2 : ℝ) • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ u₀ (torusProj y)) z := by
    rw [fderiv_sub_const (1 : ℝ),
      show (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 * u₀ (torusProj y)) =
        (2 : ℝ) • fun y ↦ u₀ (torusProj y) by ext y; simp]
    exact fderiv_const_smul_of_invertible (2 : ℝ)
  refine forall_congr' fun z ↦ ?_
  have hval : 2 * u₀ (torusProj z) - 1 = 2 * q - 1 ↔ u₀ (torusProj z) = q :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hval, hfderiv z, smul_ne_zero_iff_right two_ne_zero]

/-- Equivalence between `[0, 1]`-density regularity at `thresholdMin T` and `1 - thresholdMin T`
and centered regularity of `2 * u₀ - 1` at `-2 * thresholdShift T` and `2 * thresholdShift T`. -/
theorem isRegularAtLevel_thresholds_iff {d : ℕ} (T : ℝ) {u₀ : UnitAddTorus (Fin d) → ℝ} :
    (IsRegularAtLevel (thresholdMin T) u₀ ∧ IsRegularAtLevel (1 - thresholdMin T) u₀) ↔
      (IsRegularAtLevel (-2 * thresholdShift T) (fun x ↦ 2 * u₀ x - 1) ∧
        IsRegularAtLevel (2 * thresholdShift T) (fun x ↦ 2 * u₀ x - 1)) := by
  rw [show -2 * thresholdShift T = 2 * thresholdMin T - 1 by
      linarith [thresholdMin_add_thresholdShift T],
    show 2 * thresholdShift T = 2 * (1 - thresholdMin T) - 1 by
      linarith [thresholdMin_add_thresholdShift T],
    isRegularAtLevel_two_mul_sub_one_iff, isRegularAtLevel_two_mul_sub_one_iff]

private lemma periodic_lift_unitCube_shift {d : ℕ} (v₀ : UnitAddTorus (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∃ z' ∈ (toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ''
        Set.univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
      v₀ (torusProj z') = v₀ (torusProj z) ∧
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y)) z' =
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y)) z := by
  set m : Fin d → ℤ := fun i ↦ -⌊z.ofLp i⌋
  have hper (y : EuclideanSpace ℝ (Fin d)) :
      v₀ (torusProj (y + toLp 2 (fun i ↦ (m i : ℝ)))) = v₀ (torusProj y) := by
    rw [torusProj_add_int]
  refine ⟨z + toLp 2 (fun i ↦ (m i : ℝ)), ⟨fun i ↦ z.ofLp i + (m i : ℝ), fun i _ ↦ ?_,
    by ext i; simp⟩, hper z, ?_⟩
  · simp only [m, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (z.ofLp i)], by linarith [Int.lt_floor_add_one (z.ofLp i)]⟩
  · rw [← fderiv_comp_add_right, show (fun y ↦ v₀ (torusProj (y + toLp 2 fun i ↦ (m i : ℝ)))) =
      fun y ↦ v₀ (torusProj y) from funext hper]

/-- If `v₀ ∘ torusProj` is `C^1` and `IsRegularAtLevel q v₀`, then on a uniform tubular value band
`{|v₀ (torusProj z) - q| ≤ δ}` (`δ > 0`) some coordinate partial derivative has magnitude at least
`η > 0`. -/
theorem exists_pos_and_abs_fderiv_single_ge_of_isRegularAtLevel {d : ℕ} {q : ℝ}
    {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)))
    (hreg : IsRegularAtLevel q v₀) :
    ∃ δ > 0, ∃ η > 0, ∀ z : EuclideanSpace ℝ (Fin d), |v₀ (torusProj z) - q| ≤ δ →
      ∃ k : Fin d,
        η ≤ |fderiv ℝ (fun y ↦ v₀ (torusProj y)) z (EuclideanSpace.single k 1)| := by
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ v₀ (torusProj z)
  set K₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    (toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) '' Set.univ.pi (fun _ ↦ Icc (0 : ℝ) 1)
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  have hdist_cont : Continuous fun z ↦ |F z - q| := (hv₀.continuous.sub continuous_const).abs
  rcases (K₀ ∩ {z | F z = q}).eq_empty_or_nonempty with hL_emp | ⟨z_wit, hz_wit⟩
  · obtain ⟨z₀, hz₀, hz₀_min⟩ := hK₀_comp.exists_isMinOn
      ⟨0, 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, by ext i; simp⟩ hdist_cont.continuousOn
    have hm_pos : 0 < |F z₀ - q| := abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ by
      have : z₀ ∈ K₀ ∩ {z | F z = q} := ⟨hz₀, heq⟩; simp [hL_emp] at this)
    refine ⟨|F z₀ - q| / 2, half_pos hm_pos, 1, zero_lt_one, fun z hz ↦ ?_⟩
    obtain ⟨z', hz'K, hFz', -⟩ := periodic_lift_unitCube_shift v₀ z
    have hmin : |F z₀ - q| ≤ |F z' - q| := isMinOn_iff.mp hz₀_min z' hz'K
    exfalso; linarith [show |F z' - q| = |F z - q| from congrArg (fun t ↦ |t - q|) hFz']
  · obtain ⟨k₀, -⟩ := isRegularAtLevel_iff_exists_single_ne_zero.mp hreg z_wit hz_wit.2
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ Fin.elim0 (hd0 ▸ k₀)
    set Φ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ ∑ k : Fin d, |fderiv ℝ F z (EuclideanSpace.single k 1)|
    have hΦ_cont : Continuous Φ := by have := hv₀.continuous_fderiv one_ne_zero; fun_prop
    obtain ⟨z₁, hz₁L, hz₁_min⟩ :=
      (hK₀_comp.inter_right (isClosed_eq hv₀.continuous continuous_const)).exists_isMinOn
        ⟨z_wit, hz_wit⟩ hΦ_cont.continuousOn
    have hc_pos : 0 < Φ z₁ := by
      obtain ⟨k, hk⟩ := isRegularAtLevel_iff_exists_single_ne_zero.mp hreg z₁ hz₁L.2
      exact Finset.sum_pos' (fun i _ ↦ abs_nonneg _) ⟨k, Finset.mem_univ k, abs_pos.mpr hk⟩
    set c : ℝ := Φ z₁; set U : Set (EuclideanSpace ℝ (Fin d)) := {z | c / 2 < Φ z}
    have hpigeon {z : EuclideanSpace ℝ (Fin d)} (hz : c / 2 < Φ z) :
        ∃ k : Fin d, c / (2 * (d : ℝ)) ≤ |fderiv ℝ F z (EuclideanSpace.single k 1)| := by
      by_contra! hlt
      have hsum : Φ z < ∑ _k : Fin d, c / (2 * (d : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty ⟨k₀, Finset.mem_univ _⟩ fun k _ ↦ hlt k
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      linarith [show (d : ℝ) * (c / (2 * (d : ℝ))) = c / 2 by field_simp]
    rcases (K₀ ∩ Uᶜ).eq_empty_or_nonempty with hK₁_emp | hK₁_ne
    · refine ⟨1, zero_lt_one, c / (2 * (d : ℝ)), by positivity, fun z _ ↦ ?_⟩
      obtain ⟨z', hz'K, -, hDz'⟩ := periodic_lift_unitCube_shift v₀ z
      have hz'U : c / 2 < Φ z' := by
        by_contra hnU; have : z' ∈ K₀ ∩ Uᶜ := ⟨hz'K, hnU⟩; simp [hK₁_emp] at this
      exact hpigeon (by simpa [Φ, F, hDz'] using hz'U)
    · obtain ⟨z₂, hz₂K₁, hz₂_min⟩ :=
        (hK₀_comp.inter_right (isOpen_lt continuous_const hΦ_cont).isClosed_compl).exists_isMinOn
          hK₁_ne hdist_cont.continuousOn
      have hm_pos : 0 < |F z₂ - q| := abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ by
        have hc_le : c ≤ Φ z₂ := isMinOn_iff.mp hz₁_min z₂ ⟨hz₂K₁.1, heq⟩
        have hnU : ¬ c / 2 < Φ z₂ := hz₂K₁.2; linarith)
      refine ⟨|F z₂ - q| / 2, half_pos hm_pos, c / (2 * (d : ℝ)), by positivity, fun z hz ↦ ?_⟩
      obtain ⟨z', hz'K, hFz', hDz'⟩ := periodic_lift_unitCube_shift v₀ z
      have hz'U : c / 2 < Φ z' := by
        by_contra hnU
        have hmin : |F z₂ - q| ≤ |F z' - q| := isMinOn_iff.mp hz₂_min z' ⟨hz'K, hnU⟩
        linarith [show |F z' - q| = |F z - q| from congrArg (fun t ↦ |t - q|) hFz']
      exact hpigeon (by simpa [Φ, F, hDz'] using hz'U)

/-! ### 2. Short-Time `O(√t)` Value and Gradient Estimates (`lem:estimatesv0`) -/

/-- Continuity on `𝕋^d`, global `L^∞` bound, global `fderiv` norm bound, and global Lipschitz
continuity for a profile `v₀` whose periodic Euclidean lift `v₀ ∘ torusProj` is `C^1`. -/
theorem exists_bound_and_lipschitz_periodic_c1 {d : ℕ} {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z))) :
    Continuous v₀ ∧
      (∃ M₀ ≥ 0, ∀ z : EuclideanSpace ℝ (Fin d), |v₀ (torusProj z)| ≤ M₀) ∧
      (∃ M₁ : ℝ≥0,
        (∀ z : EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y)) z‖ ≤ M₁) ∧
        LipschitzWith M₁ (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z))) := by
  have hv₀_cont : Continuous v₀ :=
    (isOpenQuotientMap_torusProj d).isQuotientMap.continuous_iff.2 hv₀.continuous
  obtain ⟨B, hB⟩ := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _))
    |>.exists_bound_of_continuousOn ((hv₀.continuous_fderiv one_ne_zero).norm).continuousOn
  set M₁ : ℝ≥0 := Real.toNNReal (max B 0)
  have hM₁ (z : EuclideanSpace ℝ (Fin d)) :
      ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y)) z‖ ≤ M₁ := by
    obtain ⟨z', hz'K, -, hper⟩ := periodic_lift_unitCube_shift v₀ z
    have hb := hB z' hz'K
    rw [Real.norm_of_nonneg (norm_nonneg _), hper] at hb
    exact hb.trans ((le_max_left B 0).trans (Real.le_coe_toNNReal _))
  refine ⟨hv₀_cont, ⟨‖(⟨v₀, hv₀_cont⟩ : C(UnitAddTorus (Fin d), ℝ))‖, norm_nonneg _, fun z ↦
    (ContinuousMap.mk v₀ hv₀_cont).norm_coe_le_norm (torusProj z)⟩, M₁, hM₁,
    lipschitzWith_of_nnNorm_fderiv_le (hv₀.differentiable one_ne_zero) fun z ↦ by
      exact_mod_cast hM₁ z⟩

private lemma norm_exp_smul_heatKernel_conv_sub_le (d : ℕ) :
    ∃ C_g > 0, ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {lam γ τ_max M : ℝ} {K : ℝ≥0},
      0 < lam → 0 < γ → 0 < τ_max → 0 ≤ M →
      ∀ {F : EuclideanSpace ℝ (Fin d) → G},
        (∀ z, ‖F z‖ ≤ M) → LipschitzWith K F →
        ∀ {t : ℝ}, t ∈ Ioc 0 τ_max → ∀ z : EuclideanSpace ℝ (Fin d),
          ‖Real.exp (-lam * t) • (TauCeti.heatKernel (γ * t / 2) ⋆ F) z - F z‖ ≤
            ((K : ℝ) * C_g * Real.sqrt (γ / 2) + lam * Real.sqrt τ_max * M) * Real.sqrt t := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    TauCeti.exists_norm_rpow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d)) (α := 1) zero_le_one
  refine ⟨C₁, hC₁_pos,
    fun {G} _ _ _ {lam γ τ_max M K} hlam hγ hτ_max hM {F} hFb hFK {t} ht z ↦ ?_⟩
  set r : ℝ := γ * t / 2
  have ht_pos : 0 < t := ht.1; have hr : 0 < r := by positivity
  have h2r : 0 < 2 * r := by positivity
  have hK_int := TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hr
  have hconv_int : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      TauCeti.heatKernel r y • F (z - y) :=
    hK_int.smul_of_top_left (memLp_top_of_bound
      (hFK.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left_of_right_invariant volume z)) M
      (ae_of_all _ fun y ↦ hFb (z - y)))
  have hdiff_conv : (TauCeti.heatKernel r ⋆ F) z - F z =
      ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel r y • (F (z - y) - F z) := by
    simp_rw [smul_sub]
    rw [integral_sub hconv_int (hK_int.smul_const (F z)), integral_smul_const,
      TauCeti.integral_heatKernel hr, one_smul, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
  have hconv_bd : ‖(TauCeti.heatKernel r ⋆ F) z - F z‖ ≤
      (K : ℝ) * C₁ * Real.sqrt (γ / 2) * Real.sqrt t := by
    rw [hdiff_conv]
    refine (norm_integral_le_of_norm_le
      (((TauCeti.integrable_heatKernel h2r).const_mul (C₁ * √r)).const_mul (K : ℝ))
      (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
    · rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hr y).le]
      have hlip : ‖F (z - y) - F z‖ ≤ (K : ℝ) * ‖y‖ := by
        simpa [dist_eq_norm] using hFK.dist_le_mul (z - y) z
      have hgauss : ‖y‖ * TauCeti.heatKernel r y ≤ C₁ * √r * TauCeti.heatKernel (2 * r) y := by
        simpa [rpow_one, Real.sqrt_eq_rpow] using hC₁ r hr y
      calc TauCeti.heatKernel r y * ‖F (z - y) - F z‖
          ≤ TauCeti.heatKernel r y * ((K : ℝ) * ‖y‖) :=
            mul_le_mul_of_nonneg_left hlip (TauCeti.heatKernel_pos hr y).le
        _ = (K : ℝ) * (‖y‖ * TauCeti.heatKernel r y) := by ring
        _ ≤ (K : ℝ) * (C₁ * √r * TauCeti.heatKernel (2 * r) y) :=
            mul_le_mul_of_nonneg_left hgauss K.coe_nonneg
    · rw [integral_const_mul, integral_const_mul, TauCeti.integral_heatKernel h2r, mul_one,
        show r = (γ / 2) * t by simp only [r]; ring, Real.sqrt_mul (by positivity)]; ring
  have hsplit : Real.exp (-lam * t) • (TauCeti.heatKernel r ⋆ F) z - F z =
      Real.exp (-lam * t) • ((TauCeti.heatKernel r ⋆ F) z - F z) +
        (Real.exp (-lam * t) - 1) • F z := by rw [smul_sub, sub_smul, one_smul]; abel
  have hexp_le1 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_diff : |Real.exp (-lam * t) - 1| ≤ lam * Real.sqrt τ_max * Real.sqrt t := by
    rw [abs_of_nonpos (by linarith), neg_sub]
    have h1 : 1 - Real.exp (-lam * t) ≤ lam * t := by linarith [Real.add_one_le_exp (-lam * t)]
    have h2 : lam * t = lam * Real.sqrt t * Real.sqrt t := by
      rw [mul_assoc, Real.mul_self_sqrt ht_pos.le]
    have hsq_le : Real.sqrt t ≤ Real.sqrt τ_max := Real.sqrt_le_sqrt ht.2
    exact h1.trans (h2.le.trans (by gcongr))
  rw [hsplit]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  calc Real.exp (-lam * t) * ‖(TauCeti.heatKernel r ⋆ F) z - F z‖ +
          |Real.exp (-lam * t) - 1| * ‖F z‖
      ≤ 1 * ((K : ℝ) * C₁ * Real.sqrt (γ / 2) * Real.sqrt t) +
          (lam * Real.sqrt τ_max * Real.sqrt t) * M :=
        add_le_add (mul_le_mul hexp_le1 hconv_bd (norm_nonneg _) zero_le_one)
          (mul_le_mul hexp_diff (hFb z) (norm_nonneg _) (by positivity))
    _ = ((K : ℝ) * C₁ * Real.sqrt (γ / 2) + lam * Real.sqrt τ_max * M) * Real.sqrt t := by ring

private lemma contDiff_torusDampedSemigroup_proj {d : ℕ} {lam γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)))
    {L' : ℝ≥0} (hL' : LipschitzWith L'
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)))) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦
      torusDampedSemigroup lam γ t v₀ (torusProj z)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa using hv₀
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_torusDampedSemigroup_proj hγ ht_pos.le hv₀ z).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
      torusDampedSemigroup lam γ t v₀ (torusProj z)) =
    fun z ↦ Real.exp (-lam * t) •
      (TauCeti.heatKernel (γ * t / 2) ⋆
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y))) z from
    funext fun z ↦ fderiv_torusDampedSemigroup_proj hγ ht_pos hv₀ z]
  obtain ⟨_, _, M₁, hM₁, _⟩ := exists_bound_and_lipschitz_periodic_c1 hv₀
  set r : ℝ := γ * t / 2; have hr : 0 < r := by positivity
  have hK_int := TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hr
  have hconv_lip : LipschitzWith L' (fun z : EuclideanSpace ℝ (Fin d) ↦
      (TauCeti.heatKernel r ⋆
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y))) z) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, convolution_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
    have hint (z : EuclideanSpace ℝ (Fin d)) : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.heatKernel r y •
          fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj w)) (z - y) :=
      hK_int.smul_of_top_left (memLp_top_of_bound
        (hL'.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume z)) M₁
        (ae_of_all _ fun y ↦ hM₁ (z - y)))
    rw [← integral_sub (hint z₁) (hint z₂)]
    refine (norm_integral_le_of_norm_le (hK_int.mul_const ((L' : ℝ) * dist z₁ z₂))
      (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hr y).le]
      refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos hr y).le
      simpa [dist_eq_norm] using hL'.dist_le_mul (z₁ - y) (z₂ - y)
    · rw [integral_mul_const, TauCeti.integral_heatKernel hr, one_mul]
  exact continuous_const.smul (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-lam * t))
    hconv_lip.continuous

/-- Uniform short-time spatial `C^1` regularity and `O(√t)` `L^∞` and `C^1` bounds for every
subdifferential mild solution on any sub-horizon `τ' ∈ (0, τ_max]`. -/
theorem exists_sub_le_sqrt_of_isSubdiffMildSolution {d : ℕ} {T α β τ_max : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : -1 / 2 < β) (hτ_max : 0 < τ_max)
    {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)))
    {L' : ℝ≥0} (hL' : LipschitzWith L'
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)))) :
    ∃ C > 0, ∀ {τ : ℝ}, τ ∈ Ioc 0 τ_max →
      ∀ {v : ℝ → UnitAddTorus (Fin d) → ℝ}, IsSubdiffMildSolution T α β τ v₀ v →
      ∀ {t : ℝ}, t ∈ Icc 0 τ →
        ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ v t (torusProj z)) ∧
        (∀ x : UnitAddTorus (Fin d), |v t x - v₀ x| ≤ C * Real.sqrt t) ∧
        (∀ z : EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun y ↦ v t (torusProj y)) z -
            fderiv ℝ (fun y ↦ v₀ (torusProj y)) z‖ ≤ C * Real.sqrt t) := by
  obtain ⟨hv₀_cont, ⟨M₀, hM₀_nn, hM₀⟩, M₁, hM₁, hLip₀⟩ :=
    exists_bound_and_lipschitz_periodic_c1 hv₀
  obtain ⟨C_g, hCg_pos, hCg⟩ := norm_exp_smul_heatKernel_conv_sub_le d
  obtain ⟨C_duh, hCduh_pos, hCduh⟩ := exists_norm_fderiv_torusDuhamelIntegral_proj_le d
  set lam : ℝ := 2 * β + 1; set γ : ℝ := 4 * α
  have hlam : 0 < lam := by linarith
  have hγ : 0 < γ := by positivity
  set C₁ : ℝ := (M₁ : ℝ) * C_g * Real.sqrt (γ / 2) + lam * Real.sqrt τ_max * M₀ + Real.sqrt τ_max
  set C₂ : ℝ := (L' : ℝ) * C_g * Real.sqrt (γ / 2) + lam * Real.sqrt τ_max * (M₁ : ℝ) +
    C_duh / Real.sqrt γ
  set C : ℝ := max C₁ C₂ + 1
  refine ⟨C, by positivity, fun {τ} hτ {v} hv {t} ht ↦ ?_⟩
  obtain ⟨w, hw_m, hw_b, -, hv_eq⟩ :=
    (isSubdiffMildSolution_iff_exists_measurable_bounded hT α β τ v₀ v).mp hv
  have hveq_proj : (fun y : EuclideanSpace ℝ (Fin d) ↦ v t (torusProj y)) =
      fun y ↦ torusDuhamel lam γ v₀ w t (torusProj y) :=
    funext fun y ↦ hv_eq t ht (torusProj y)
  have hc1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ v t (torusProj z)) := by
    rw [hveq_proj, show (fun y : EuclideanSpace ℝ (Fin d) ↦
        torusDuhamel lam γ v₀ w t (torusProj y)) =
      (fun y ↦ torusDampedSemigroup lam γ t v₀ (torusProj y)) +
        fun y ↦ ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj y) from
      funext fun y ↦ torusDuhamel_def lam γ v₀ w t (torusProj y)]
    exact (contDiff_torusDampedSemigroup_proj hγ ht.1 hv₀ hL').add
      (contDiff_torusDuhamelIntegral_proj hγ ht.1 hw_m fun s _ y ↦ hw_b s y)
  refine ⟨hc1, fun x ↦ ?_, fun z ↦ ?_⟩
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hv_eq 0 ht x, torusDuhamel_zero, sub_self, abs_zero, Real.sqrt_zero, mul_zero]
    · obtain ⟨z, rfl⟩ := surjective_torusProj d x
      rw [hv_eq t ht (torusProj z), torusDuhamel_def]
      have hsg_eq : torusDampedSemigroup lam γ t v₀ (torusProj z) =
          Real.exp (-lam * t) *
            (TauCeti.heatKernel (γ * t / 2) ⋆ fun y ↦ v₀ (torusProj y)) z :=
        torusDampedSemigroup_eq_integral_heatKernel hγ ht_pos hv₀_cont.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by obtain ⟨u, rfl⟩ := surjective_torusProj d y; exact hM₀ u) z
      have hsg_bd : |torusDampedSemigroup lam γ t v₀ (torusProj z) - v₀ (torusProj z)| ≤
          ((M₁ : ℝ) * C_g * Real.sqrt (γ / 2) + lam * Real.sqrt τ_max * M₀) * Real.sqrt t := by
        simpa [Real.norm_eq_abs, hsg_eq, smul_eq_mul] using
          hCg hlam hγ hτ_max hM₀_nn (fun y ↦ by simpa [Real.norm_eq_abs] using hM₀ y) hLip₀
            ⟨ht_pos, ht.2.trans hτ.2⟩ z
      have hint_bd : |∫ s in (0 : ℝ)..t,
          torusDampedSemigroup lam γ (t - s) (w s) (torusProj z)| ≤
          Real.sqrt τ_max * Real.sqrt t := by
        rw [← Real.norm_eq_abs]
        have h1 : ‖∫ s in (0 : ℝ)..t,
            torusDampedSemigroup lam γ (t - s) (w s) (torusProj z)‖ ≤
            ∫ _s in (0 : ℝ)..t, (1 : ℝ) := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ intervalIntegrable_const
          filter_upwards with s hs; rw [Real.norm_eq_abs]
          exact (abs_torusDampedSemigroup_le hγ (sub_nonneg.mpr hs.2) (hw_b s) _).trans
            (by rw [mul_one]; exact Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
        exact h1.trans (by
          calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_pos.le).symm
            _ ≤ Real.sqrt τ_max * Real.sqrt t :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (ht.2.trans hτ.2)) (Real.sqrt_nonneg t))
      have htri : |torusDampedSemigroup lam γ t v₀ (torusProj z) +
          (∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj z)) -
          v₀ (torusProj z)| ≤
          |torusDampedSemigroup lam γ t v₀ (torusProj z) - v₀ (torusProj z)| +
            |∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj z)| := by
        simpa [add_sub_right_comm] using
          abs_add_le (torusDampedSemigroup lam γ t v₀ (torusProj z) - v₀ (torusProj z))
            (∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj z))
      have hC1_le : C₁ ≤ C := (le_max_left C₁ C₂).trans (by linarith)
      calc |torusDampedSemigroup lam γ t v₀ (torusProj z) +
              (∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj z)) -
              v₀ (torusProj z)|
          ≤ ((M₁ : ℝ) * C_g * Real.sqrt (γ / 2) + lam * Real.sqrt τ_max * M₀) * Real.sqrt t +
              Real.sqrt τ_max * Real.sqrt t := htri.trans (add_le_add hsg_bd hint_bd)
        _ = C₁ * Real.sqrt t := by dsimp only [C₁]; ring
        _ ≤ C * Real.sqrt t := mul_le_mul_of_nonneg_right hC1_le (Real.sqrt_nonneg t)
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · have h0 : (fun y : EuclideanSpace ℝ (Fin d) ↦ v 0 (torusProj y)) =
          fun y ↦ v₀ (torusProj y) := funext fun y ↦ by rw [hv_eq 0 ht, torusDuhamel_zero]
      rw [h0, sub_self, norm_zero, Real.sqrt_zero, mul_zero]
    · rw [hveq_proj, fderiv_torusDuhamel_proj_eq hγ ht.1 hv₀ hw_m (fun s _ y ↦ hw_b s y) z,
        fderiv_torusDampedSemigroup_proj hγ ht_pos hv₀ z]
      have hsg_bd := hCg hlam hγ hτ_max (NNReal.coe_nonneg M₁) hM₁ hL' ⟨ht_pos, ht.2.trans hτ.2⟩ z
      have hduh_bd := hCduh (M_w := 1) hlam.le hγ ht.1 hw_m (fun s _ y ↦ hw_b s y) z
      rw [Real.sqrt_div ht.1, mul_one, mul_div_assoc'] at hduh_bd
      have htri := norm_add_le
        (Real.exp (-lam * t) • (TauCeti.heatKernel (γ * t / 2) ⋆
            fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y))) z -
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y)) z)
        (fderiv ℝ (fun x ↦ ∫ s in (0 : ℝ)..t,
          torusDampedSemigroup lam γ (t - s) (w s) (torusProj x)) z)
      rw [add_sub_right_comm]
      have hC2_le : C₂ ≤ C := (le_max_right C₁ C₂).trans (by linarith)
      calc ‖(Real.exp (-lam * t) • (TauCeti.heatKernel (γ * t / 2) ⋆
                fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y))) z -
              fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj y)) z) +
            fderiv ℝ (fun x ↦ ∫ s in (0 : ℝ)..t,
              torusDampedSemigroup lam γ (t - s) (w s) (torusProj x)) z‖
          ≤ ((L' : ℝ) * C_g * Real.sqrt (γ / 2) + lam * Real.sqrt τ_max * (M₁ : ℝ)) *
              Real.sqrt t + C_duh * Real.sqrt t / Real.sqrt γ :=
            htri.trans (add_le_add hsg_bd hduh_bd)
        _ = C₂ * Real.sqrt t := by dsimp only [C₂]; ring
        _ ≤ C * Real.sqrt t := mul_le_mul_of_nonneg_right hC2_le (Real.sqrt_nonneg t)

/-- Direct single-horizon version of the short-time spatial `C^1` and `O(√t)` estimates on
`[0, τ]` for every subdifferential mild solution starting from `v₀`. -/
theorem exists_c1_and_sub_le_sqrt_of_isSubdiffMildSolution {d : ℕ} {T α β τ : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : -1 / 2 < β) (hτ : 0 < τ)
    {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)))
    {L' : ℝ≥0} (hL' : LipschitzWith L'
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)))) :
    ∃ C > 0, ∀ {v : ℝ → UnitAddTorus (Fin d) → ℝ},
      IsSubdiffMildSolution T α β τ v₀ v →
      ∀ {t : ℝ}, t ∈ Icc 0 τ →
        ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ v t (torusProj z)) ∧
        (∀ x : UnitAddTorus (Fin d), |v t x - v₀ x| ≤ C * Real.sqrt t) ∧
        (∀ z : EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun y ↦ v t (torusProj y)) z -
            fderiv ℝ (fun y ↦ v₀ (torusProj y)) z‖ ≤ C * Real.sqrt t) := by
  obtain ⟨C, hC, hbd⟩ := exists_sub_le_sqrt_of_isSubdiffMildSolution hT hα hβ hτ hv₀ hL'
  exact ⟨C, hC, fun {_} hv {_} ht ↦ hbd ⟨hτ, le_rfl⟩ hv ht⟩

/-! ### 3. Continuous/Jump Subdifferential Decomposition (`ints:Ist`) -/

/-- Continuous `1`-Lipschitz clamping part `f_∞(q) = max(-2ρ(T), min(2ρ(T), q))` of `∂H_∞(q)`. -/
def schellingContPart (T q : ℝ) : ℝ :=
  max (-2 * thresholdShift T) (min (2 * thresholdShift T) q)

/-- Definitional expansion of `schellingContPart`. -/
theorem schellingContPart_def (T q : ℝ) :
    schellingContPart T q = max (-2 * thresholdShift T) (min (2 * thresholdShift T) q) := by rfl

/-- `schellingContPart T` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_schellingContPart (T : ℝ) : LipschitzWith 1 (schellingContPart T) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, schellingContPart_def,
    schellingContPart_def, max_def, max_def, min_def, min_def, abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

/-- For any subdifferential element `w ∈ [h_∞(q), h_∞^+(q)]` with `T ∈ [0, 1]`, the jump part
`w - schellingContPart T q` has magnitude at most `1 - 2ρ(T)`. -/
theorem abs_sub_schellingContPart_le {T q w : ℝ} (hT : T ∈ Icc 0 1)
    (hw : schellingHInf T q ≤ w ∧ w ≤ schellingHInfRight T q) :
    |w - schellingContPart T q| ≤ 1 - 2 * thresholdShift T := by
  have hρ0 : 0 ≤ thresholdShift T := thresholdShift_nonneg T
  have h2ρ : 2 * thresholdShift T ≤ 1 := by linarith [thresholdShift_le_half hT]
  rw [schellingHInf_def, schellingHInfRight_def] at hw
  rw [schellingContPart_def, max_def, min_def, abs_le]
  split_ifs at hw ⊢ <;> constructor <;> linarith [hw.1, hw.2]

private lemma sub_schellingContPart_eq_neg {T q w : ℝ}
    (hw : schellingHInf T q ≤ w ∧ w ≤ schellingHInfRight T q)
    (hq : q < -2 * thresholdShift T) :
    w - schellingContPart T q = -1 + 2 * thresholdShift T := by
  have hρ0 : 0 ≤ thresholdShift T := thresholdShift_nonneg T
  have h1 : schellingHInf T q = -1 := by rw [schellingHInf_def]; split_ifs <;> linarith
  have h2 : schellingHInfRight T q = -1 := by rw [schellingHInfRight_def]; split_ifs; linarith
  have h3 : schellingContPart T q = -2 * thresholdShift T := by
    rw [schellingContPart_def, min_eq_right (by linarith), max_eq_left hq.le]
  linarith [hw.1, hw.2]

private lemma sub_schellingContPart_eq_zero {T q w : ℝ}
    (hw : schellingHInf T q ≤ w ∧ w ≤ schellingHInfRight T q)
    (hq1 : -2 * thresholdShift T < q) (hq2 : q < 2 * thresholdShift T) :
    w - schellingContPart T q = 0 := by
  have h1 : schellingHInf T q = q := by rw [schellingHInf_def]; split_ifs <;> linarith
  have h2 : schellingHInfRight T q = q := by rw [schellingHInfRight_def]; split_ifs <;> linarith
  have h3 : schellingContPart T q = q := by
    rw [schellingContPart_def, min_eq_right hq2.le, max_eq_right hq1.le]
  linarith [hw.1, hw.2]

private lemma sub_schellingContPart_eq_pos {T q w : ℝ}
    (hw : schellingHInf T q ≤ w ∧ w ≤ schellingHInfRight T q)
    (hq : 2 * thresholdShift T < q) :
    w - schellingContPart T q = 1 - 2 * thresholdShift T := by
  have hρ0 : 0 ≤ thresholdShift T := thresholdShift_nonneg T
  have h1 : schellingHInf T q = 1 := by rw [schellingHInf_def]; split_ifs <;> linarith
  have h2 : schellingHInfRight T q = 1 := by rw [schellingHInfRight_def]; split_ifs <;> linarith
  have h3 : schellingContPart T q = 2 * thresholdShift T := by
    rw [schellingContPart_def, min_eq_left hq.le, max_eq_right (by linarith)]
  linarith [hw.1, hw.2]

/-- Outside the threshold band `{|q₁ - 2ρ| ≤ E} ∪ {|q₁ + 2ρ| ≤ E}`, any `q₂` with `|q₁ - q₂| ≤ E`
lies strictly on the same side of `±2ρ` as `q₁`, so the jump parts `wᵢ - schellingContPart T qᵢ`
coincide for all `wᵢ ∈ [h_∞(qᵢ), h_∞^+(qᵢ)]`. -/
theorem sub_schellingContPart_eq_of_gt_abs {T q₁ q₂ w₁ w₂ E : ℝ}
    (hw₁ : schellingHInf T q₁ ≤ w₁ ∧ w₁ ≤ schellingHInfRight T q₁)
    (hw₂ : schellingHInf T q₂ ≤ w₂ ∧ w₂ ≤ schellingHInfRight T q₂)
    (hq : |q₁ - q₂| ≤ E) (hpos : E < |q₁ - 2 * thresholdShift T|)
    (hneg : E < |q₁ + 2 * thresholdShift T|) :
    w₁ - schellingContPart T q₁ = w₂ - schellingContPart T q₂ := by
  have hq' := abs_le.mp hq
  rcases lt_or_ge (q₁ - 2 * thresholdShift T) 0 with hp_lt | hp_ge
  · rw [abs_of_neg hp_lt] at hpos
    rcases lt_or_ge (q₁ + 2 * thresholdShift T) 0 with hn_lt | hn_ge
    · rw [abs_of_neg hn_lt] at hneg
      rw [sub_schellingContPart_eq_neg hw₁ (by linarith),
        sub_schellingContPart_eq_neg hw₂ (by linarith)]
    · rw [abs_of_nonneg hn_ge] at hneg
      rw [sub_schellingContPart_eq_zero hw₁ (by linarith) (by linarith),
        sub_schellingContPart_eq_zero hw₂ (by linarith) (by linarith)]
  · rw [abs_of_nonneg hp_ge] at hpos
    rw [sub_schellingContPart_eq_pos hw₁ (by linarith),
      sub_schellingContPart_eq_pos hw₂ (by linarith)]

end Papers.arxiv_2302_09866
