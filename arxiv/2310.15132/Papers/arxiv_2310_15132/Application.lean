module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hamza El-Kebir, Richard Berlin, Joseph Bentsman, and Melkior Ornik, "Viability under Degraded
Control Authority", arXiv:2310.15132 (v1), https://arxiv.org/abs/2310.15132v1. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_15132.Defs
public import Papers.arxiv_2310_15132.GaugeApproximation
public import Papers.arxiv_2310_15132.Identifiability
public import Papers.arxiv_2310_15132.LipschitzApproximation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Electrosurgery Tissue Thermodynamics Application and Non-Vacuity Witnesses

This module formalizes Section IV (Application, `root.tex:1086-1169`, `fig:pde-ex`) of
`arXiv:2310.15132v1` under standard Lean axioms:

- **Infinite-dimensional Hilbert state space and Assumption 1**: `electrosurgeryMeasure` on
  `[0, 1]`, the Hilbert space `ElectrosurgeryState` (`WithLp 2 (Lp ℝ 2 electrosurgeryMeasure × ℝ)`),
  infinite-dimensionality `electrosurgeryState_not_finiteDimensional`, the localized heat source
  `heatSourceProfile`, `electrosurgeryControlOp` and its left-invertibility
  `electrosurgery_isLeftInvertible`, and the state-dependent boundary-coupled control operator
  `electrosurgeryStateDepControlOp` (left-invertible when `z_end x.1 ≠ 0`, non-injective when
  `z_end x.1 = 0`).
- **Piecewise linear electrosurgery CDM and sinusoidal probing signal**: `electrosurgeryP12`,
  global Lipschitz regularity `electrosurgeryP12_lipschitzWith`, full 2-input CDM
  `electrosurgeryFullCdm` with `u₁ = 1` specialization `electrosurgeryFullCdm_at_one`, and
  the `0.3`-second periodic needle depth signal `needleDepthSignal`.
- **Non-vacuous 3-mode joint instantiation of Theorems 1 and 2**: `electrosurgeryThreeModeCdm` on
  separated compact subintervals `![Icc 0 (1 / 5), Icc (7 / 20) (13 / 20), Icc (4 / 5) 1]`,
  `electrosurgery_reconstruct_theorem1_instance` jointly applying `reconstructNModeAffineCdm_sound`
  on infinite-dimensional `ElectrosurgeryState` observations, and
  `electrosurgery_theorem2_instance` establishing the concrete Lipschitz affine-interpolation error
  bound for `electrosurgeryP12` and zero-error inner-region recovery.
- **Section IV active-region erratum**: `section4_touching_intervals_erratum` proving that the
  literal intervals `[0, 0.25]`, `[0.5, 0.75]`, `[0.75, 1]` at `root.tex:1148` overlap at `0.75`
  and have zero graph distance at `(0.75, 1)`.

## Main declarations

- `Papers.arxiv_2310_15132.electrosurgeryMeasure`,
  `Papers.arxiv_2310_15132.ElectrosurgeryState`,
  `Papers.arxiv_2310_15132.electrosurgeryState_not_finiteDimensional`,
  `Papers.arxiv_2310_15132.heatSourceProfile`,
  `Papers.arxiv_2310_15132.heatSourceProfile_ne_zero`,
  `Papers.arxiv_2310_15132.electrosurgeryControlOp`,
  `Papers.arxiv_2310_15132.electrosurgery_isLeftInvertible`,
  `Papers.arxiv_2310_15132.electrosurgeryStateDepControlOp`
- `Papers.arxiv_2310_15132.electrosurgeryP12`,
  `Papers.arxiv_2310_15132.electrosurgeryP12_lipschitzWith`,
  `Papers.arxiv_2310_15132.electrosurgeryFullCdm`,
  `Papers.arxiv_2310_15132.electrosurgeryFullCdm_at_one`,
  `Papers.arxiv_2310_15132.needleDepthSignal`,
  `Papers.arxiv_2310_15132.needleDepthSignal_mem_Icc`,
  `Papers.arxiv_2310_15132.needleDepthSignal_periodic`
- `Papers.arxiv_2310_15132.electrosurgeryThreeModeCdm`,
  `Papers.arxiv_2310_15132.electrosurgery_reconstruct_theorem1_instance`,
  `Papers.arxiv_2310_15132.electrosurgery_theorem2_instance`,
  `Papers.arxiv_2310_15132.electrosurgery_lipCdm_approx_error_bound_instance`,
  `Papers.arxiv_2310_15132.section4_touching_intervals_erratum`

## Source correspondence

- Infinite-dimensional tissue thermodynamics PDE–ODE system (`eq:pde sys`,
  `root.tex:1095-1102` in `arXiv:2310.15132v1`): `electrosurgeryMeasure`, `ElectrosurgeryState`,
  `heatSourceProfile`, `electrosurgeryStateDepControlOp`.
- Matrix control-affine representation (`root.tex:1112-1132`): `electrosurgeryControlOp`,
  `electrosurgery_isLeftInvertible`, `electrosurgeryScalarControlOp`,
  `electrosurgeryReducedDynamics`.
- Piecewise linear electrosurgery CDM and sinusoidal signal (`root.tex:1133-1156`, `fig:pde-ex`):
  `electrosurgeryP12`, `electrosurgeryFullCdm`, `needleDepthSignal`, `electrosurgeryThreeModeCdm`,
  `electrosurgery_reconstruct_theorem1_instance`, `electrosurgery_theorem2_instance`,
  `electrosurgery_lipCdm_approx_error_bound_instance`.

## Formalization Notes

- Section IV (`root.tex:1148` in `arXiv:2310.15132v1`) lists active regions `[0, 0.25]`,
  `[0.5, 0.75]`, and `[0.75, 1]`, which share the endpoint `0.75` and have zero graph distance at
  `(0.75, 1)` (`section4_touching_intervals_erratum`). See `README.md#formalization-notes`.
-/

public section

open Metric Set Filter MeasureTheory Function
open scoped Pointwise ENNReal

namespace Papers.arxiv_2310_15132

/-! ### Infinite-dimensional tissue thermodynamics Hilbert space and Assumption 1 -/

section InfiniteDimState

/-- Restricted Lebesgue measure on the normalized spatial tissue domain `[0, 1]`. -/
noncomputable def electrosurgeryMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

/-- Definitional unfolding of `electrosurgeryMeasure`. -/
theorem electrosurgeryMeasure_def :
    electrosurgeryMeasure = volume.restrict (Icc (0 : ℝ) 1) := by
  rfl

/-- Total mass of `electrosurgeryMeasure` equals `1`, hence is finite. -/
theorem electrosurgeryMeasure_univ_eq_one :
    electrosurgeryMeasure Set.univ = 1 := by
  rw [electrosurgeryMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Every subset of `ℝ` has finite `electrosurgeryMeasure`. -/
theorem electrosurgeryMeasure_ne_top (s : Set ℝ) :
    electrosurgeryMeasure s ≠ ∞ := by
  have hlt : electrosurgeryMeasure s < ∞ :=
    (measure_mono (Set.subset_univ s)).trans_lt
      (by rw [electrosurgeryMeasure_univ_eq_one]; exact ENNReal.one_lt_top)
  exact hlt.ne

/-- Infinite-dimensional real Hilbert state space `L²([0, 1]) ×₂ ℝ` of spatial tissue
temperature profiles `z(t, ·)` paired with needle penetration depth `d(t)`. -/
abbrev ElectrosurgeryState : Type :=
  WithLp 2 (Lp ℝ 2 electrosurgeryMeasure × ℝ)

private noncomputable def dyadicSlot (n : ℕ) : Set ℝ :=
  Ico ((1 : ℝ) / 2 ^ (n + 1)) ((1 : ℝ) / 2 ^ n)

private lemma dyadicSlot_measurable (n : ℕ) : MeasurableSet (dyadicSlot n) :=
  measurableSet_Ico

private lemma dyadicSlot_subset_Icc (n : ℕ) : dyadicSlot n ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  have hpow_ge : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hpow_pos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  refine ⟨?_, ?_⟩
  · exact le_trans (one_div_nonneg.mpr hpow_pos.le) hx.1
  · exact le_trans hx.2.le (div_le_one_of_le₀ hpow_ge (by positivity))

private lemma dyadicSlot_measure_pos (n : ℕ) : 0 < electrosurgeryMeasure (dyadicSlot n) := by
  rw [electrosurgeryMeasure_def, Measure.restrict_apply (dyadicSlot_measurable n),
    Set.inter_eq_left.mpr (dyadicSlot_subset_Icc n)]
  dsimp only [dyadicSlot]
  rw [Real.volume_Ico]
  have hlt : (1 : ℝ) / 2 ^ (n + 1) < (1 : ℝ) / 2 ^ n := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    calc
      (2 : ℝ) ^ n = (2 : ℝ) ^ n * 1 := (mul_one _).symm
      _ < (2 : ℝ) ^ n * 2 := mul_lt_mul_of_pos_left one_lt_two (by positivity)
      _ = (2 : ℝ) ^ (n + 1) := by ring
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)

private lemma dyadicSlot_disjoint {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (dyadicSlot m) (dyadicSlot n) := by
  wlog hlt : m < n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  rw [Set.disjoint_left]
  intro x hxm hxn
  have hm1_le_n : m + 1 ≤ n := hlt
  have hpow_le : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) hm1_le_n
  have hdiv_le : (1 : ℝ) / 2 ^ n ≤ (1 : ℝ) / 2 ^ (m + 1) :=
    one_div_le_one_div_of_le (by positivity) hpow_le
  linarith [hxm.1, hxn.2, hdiv_le]

private noncomputable def dyadicBasisLp (n : ℕ) : Lp ℝ 2 electrosurgeryMeasure :=
  indicatorConstLp 2 (dyadicSlot_measurable n) (electrosurgeryMeasure_ne_top _) (1 : ℝ)

private lemma coeFn_sum_ae {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℝ 2 electrosurgeryMeasure) :
    ⇑(∑ i ∈ s, g i) =ᵐ[electrosurgeryMeasure] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 electrosurgeryMeasure
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hx_add hx_ih
    rw [hx_add, Pi.add_apply, hx_ih]

private lemma linearIndependent_dyadicBasisLp :
    LinearIndependent ℝ dyadicBasisLp := by
  rw [linearIndependent_iff']
  intro s c hsum k hk
  have hsum_ae : ⇑(∑ n ∈ s, c n • dyadicBasisLp n) =ᵐ[electrosurgeryMeasure] 0 := by
    rw [hsum]
    exact Lp.coeFn_zero ℝ 2 electrosurgeryMeasure
  have hfin_ae :
      ∀ n ∈ s, ⇑(c n • dyadicBasisLp n) =ᵐ[electrosurgeryMeasure]
        fun x ↦ c n * (dyadicSlot n).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro n _
    have h1 := Lp.coeFn_smul (c n) (dyadicBasisLp n)
    have h2 : ⇑(dyadicBasisLp n) =ᵐ[electrosurgeryMeasure]
        (dyadicSlot n).indicator (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
  have hbig_ae :
      ∀ᵐ x ∂electrosurgeryMeasure,
        (∑ n ∈ s, c n * (dyadicSlot n).indicator (fun _ ↦ (1 : ℝ)) x = 0) := by
    have hcoeff_ae :=
      (ae_ball_iff (Finset.countable_toSet s)).mpr hfin_ae
    filter_upwards [coeFn_sum_ae s (fun n ↦ c n • dyadicBasisLp n), hsum_ae,
      hcoeff_ae] with x h1 h2 h3
    have hzero : (∑ n ∈ s, (c n • dyadicBasisLp n) x) = 0 := by
      rw [← h1]
      exact h2
    rw [← hzero]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    exact (h3 n hn).symm
  have hex :
      ∃ x ∈ dyadicSlot k,
        ∑ n ∈ s, c n * (dyadicSlot n).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
    by_contra! hnone
    have hsub : dyadicSlot k ⊆
        {x | ¬ (∑ n ∈ s, c n * (dyadicSlot n).indicator (fun _ ↦ (1 : ℝ)) x = 0)} :=
      fun x hx ↦ hnone x hx
    have hzero_meas : electrosurgeryMeasure (dyadicSlot k) = 0 :=
      measure_mono_null hsub hbig_ae
    exact (dyadicSlot_measure_pos k).ne' hzero_meas
  obtain ⟨x, hxk, hx_sum⟩ := hex
  have hterm : ∑ n ∈ s, c n * (dyadicSlot n).indicator (fun _ ↦ (1 : ℝ)) x = c k := by
    rw [Finset.sum_eq_single k]
    · simp [Set.indicator_of_mem hxk]
    · intro n _ hnk
      have hnot : x ∉ dyadicSlot n := (dyadicSlot_disjoint hnk.symm).notMem_of_mem_left hxk
      simp [Set.indicator_of_notMem hnot]
    · intro hk_abs
      exact absurd hk hk_abs
  linarith

/-- The spatial temperature space `Lp ℝ 2 electrosurgeryMeasure` is infinite-dimensional. -/
theorem lpElectrosurgeryMeasure_not_finiteDimensional :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 electrosurgeryMeasure) := by
  intro hfin
  set d : ℕ := Module.finrank ℝ (Lp ℝ 2 electrosurgeryMeasure)
  have hlin_fin : LinearIndependent ℝ (fun i : Fin (d + 1) ↦ dyadicBasisLp i.1) :=
    linearIndependent_dyadicBasisLp.comp Fin.val Fin.val_injective
  have hle : Fintype.card (Fin (d + 1)) ≤ Module.finrank ℝ (Lp ℝ 2 electrosurgeryMeasure) :=
    hlin_fin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  change d + 1 ≤ d at hle
  omega

/-- The coupled tissue-thermodynamics state space `ElectrosurgeryState` is
infinite-dimensional. -/
theorem electrosurgeryState_not_finiteDimensional :
    ¬ FiniteDimensional ℝ ElectrosurgeryState := by
  intro hfin
  have hsurj : Function.Surjective
      (WithLp.fstL 2 ℝ (Lp ℝ 2 electrosurgeryMeasure) ℝ :
        ElectrosurgeryState →ₗ[ℝ] Lp ℝ 2 electrosurgeryMeasure) := by
    intro z
    exact ⟨WithLp.toLp 2 (z, (0 : ℝ)), rfl⟩
  have hfin_lp : FiniteDimensional ℝ (Lp ℝ 2 electrosurgeryMeasure) :=
    FiniteDimensional.of_surjective _ hsurj
  exact lpElectrosurgeryMeasure_not_finiteDimensional hfin_lp

/-- Unit heat-source spatial profile `q(ξ) = (1 / ε) ⟦ξ ∈ [0, ε]⟧` in
`Lp ℝ 2 electrosurgeryMeasure` (`root.tex:1102`). -/
noncomputable def heatSourceProfile (ε : ℝ) (_hε : 0 < ε) : Lp ℝ 2 electrosurgeryMeasure :=
  indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) ε))
    (electrosurgeryMeasure_ne_top _) ε⁻¹

/-- Definitional unfolding of `heatSourceProfile`. -/
theorem heatSourceProfile_def (ε : ℝ) (hε : 0 < ε) :
    heatSourceProfile ε hε =
      indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) ε))
        (electrosurgeryMeasure_ne_top _) ε⁻¹ := by
  rfl

/-- For every `ε > 0`, `heatSourceProfile ε hε` is nonzero in `Lp ℝ 2 electrosurgeryMeasure`
because `[0, min 1 ε]` has positive restricted Lebesgue measure `min 1 ε > 0`. -/
theorem heatSourceProfile_ne_zero {ε : ℝ} (hε : 0 < ε) :
    heatSourceProfile ε hε ≠ 0 := by
  intro hzero
  have hae0 : ⇑(heatSourceProfile ε hε) =ᵐ[electrosurgeryMeasure] 0 := by
    rw [hzero]
    exact Lp.coeFn_zero ℝ 2 electrosurgeryMeasure
  have hae_ind :
      ⇑(heatSourceProfile ε hε) =ᵐ[electrosurgeryMeasure]
        (Icc (0 : ℝ) ε).indicator (fun _ ↦ ε⁻¹) := by
    rw [heatSourceProfile_def]
    exact indicatorConstLp_coeFn
  have hzero_ae :
      ∀ᵐ x ∂electrosurgeryMeasure, (Icc (0 : ℝ) ε).indicator (fun _ ↦ ε⁻¹) x = 0 := by
    filter_upwards [hae0, hae_ind] with x hx0 hxi
    exact hxi.symm.trans hx0
  have hsub : Icc (0 : ℝ) (min 1 ε) ⊆
      {x | ¬ ((Icc (0 : ℝ) ε).indicator (fun _ ↦ ε⁻¹) x = 0)} := by
    intro x hx
    have hx_eps : x ∈ Icc (0 : ℝ) ε := ⟨hx.1, hx.2.trans (min_le_right 1 ε)⟩
    simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hx_eps]
    exact inv_ne_zero hε.ne'
  have hmeas0 : electrosurgeryMeasure (Icc (0 : ℝ) (min 1 ε)) = 0 :=
    measure_mono_null hsub hzero_ae
  have hsub1 : Icc (0 : ℝ) (min 1 ε) ⊆ Icc (0 : ℝ) 1 :=
    fun x hx ↦ ⟨hx.1, hx.2.trans (min_le_left 1 ε)⟩
  have hpos : 0 < electrosurgeryMeasure (Icc (0 : ℝ) (min 1 ε)) := by
    rw [electrosurgeryMeasure_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr hsub1, Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_pos.mpr (lt_min zero_lt_one hε)
  exact hpos.ne' hmeas0

/-- Linear control allocation operator `u ↦ (u₁ • q, u₂)` mapping `EuclideanSpace ℝ (Fin 2)`
into `ElectrosurgeryState` (`root.tex:1124-1131`). -/
noncomputable def electrosurgeryControlOp (ε : ℝ) (hε : 0 < ε) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ElectrosurgeryState :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (Lp ℝ 2 electrosurgeryMeasure) ℝ).symm.toContinuousLinearMap ∘L
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (heatSourceProfile ε hε)).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))

/-- Definitional unfolding of `electrosurgeryControlOp`. -/
theorem electrosurgeryControlOp_def (ε : ℝ) (hε : 0 < ε) :
    electrosurgeryControlOp ε hε =
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (Lp ℝ 2 electrosurgeryMeasure) ℝ).symm.toContinuousLinearMap ∘L
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (heatSourceProfile ε hε)).prod
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) := by
  rfl

/-- Pointwise evaluation of `electrosurgeryControlOp`. -/
@[simp]
theorem electrosurgeryControlOp_apply (ε : ℝ) (hε : 0 < ε) (u : EuclideanSpace ℝ (Fin 2)) :
    electrosurgeryControlOp ε hε u = WithLp.toLp 2 (u 0 • heatSourceProfile ε hε, u 1) := by
  rfl

/-- `electrosurgeryControlOp ε hε` is injective for every `ε > 0`. -/
theorem electrosurgeryControlOp_injective (ε : ℝ) (hε : 0 < ε) :
    Function.Injective (electrosurgeryControlOp ε hε) := by
  intro u v huv
  rw [electrosurgeryControlOp_apply, electrosurgeryControlOp_apply] at huv
  have hp : (u 0 • heatSourceProfile ε hε, u 1) = (v 0 • heatSourceProfile ε hε, v 1) :=
    congrArg WithLp.ofLp huv
  have hfst : u 0 • heatSourceProfile ε hε = v 0 • heatSourceProfile ε hε :=
    congrArg Prod.fst hp
  have hsnd : u 1 = v 1 := congrArg Prod.snd hp
  have hsub0 : (u 0 - v 0) • heatSourceProfile ε hε = 0 := by
    rw [sub_smul, hfst, sub_self]
  have hu0 : u 0 = v 0 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right (heatSourceProfile_ne_zero hε))
  ext i
  fin_cases i
  · exact hu0
  · exact hsnd

/-- `electrosurgeryControlOp ε hε` has closed range in `ElectrosurgeryState` because its
domain `EuclideanSpace ℝ (Fin 2)` is finite-dimensional. -/
theorem electrosurgeryControlOp_closedRange (ε : ℝ) (hε : 0 < ε) :
    IsClosed ((electrosurgeryControlOp ε hε).range : Set ElectrosurgeryState) := by
  exact Submodule.isClosed_of_finiteDimensional _

/-- Verification of Assumption 1 (`assump:inf-dim affine control degradation`) for the
infinite-dimensional electrosurgery control allocation operator. -/
theorem electrosurgery_isLeftInvertible (ε : ℝ) (hε : 0 < ε) :
    IsLeftInvertibleControlOp (fun _ : ElectrosurgeryState ↦ electrosurgeryControlOp ε hε) := by
  rw [isLeftInvertibleControlOp_def]
  intro _
  exact ⟨electrosurgeryControlOp_closedRange ε hε, electrosurgeryControlOp_injective ε hε⟩

/-- State-dependent control allocation operator `(u₁, u₂) ↦ (u₁ • q, z_end(z) * u₂)` for the
coupled PDE–ODE dynamics `eq:pde sys` (`root.tex:1096-1102`), where `z_end` models boundary
temperature evaluation at `ξ = 1`. -/
noncomputable def electrosurgeryStateDepControlOp (ε : ℝ) (hε : 0 < ε)
    (z_end : Lp ℝ 2 electrosurgeryMeasure →L[ℝ] ℝ) (x : ElectrosurgeryState) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ElectrosurgeryState :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (Lp ℝ 2 electrosurgeryMeasure) ℝ).symm.toContinuousLinearMap ∘L
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (heatSourceProfile ε hε)).prod
      (z_end (WithLp.ofLp x).1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))

/-- Definitional unfolding of `electrosurgeryStateDepControlOp`. -/
theorem electrosurgeryStateDepControlOp_def (ε : ℝ) (hε : 0 < ε)
    (z_end : Lp ℝ 2 electrosurgeryMeasure →L[ℝ] ℝ) (x : ElectrosurgeryState) :
    electrosurgeryStateDepControlOp ε hε z_end x =
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (Lp ℝ 2 electrosurgeryMeasure) ℝ).symm.toContinuousLinearMap ∘L
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (heatSourceProfile ε hε)).prod
          (z_end (WithLp.ofLp x).1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) := by
  rfl

/-- Pointwise evaluation of `electrosurgeryStateDepControlOp`. -/
@[simp]
theorem electrosurgeryStateDepControlOp_apply (ε : ℝ) (hε : 0 < ε)
    (z_end : Lp ℝ 2 electrosurgeryMeasure →L[ℝ] ℝ) (x : ElectrosurgeryState)
    (u : EuclideanSpace ℝ (Fin 2)) :
    electrosurgeryStateDepControlOp ε hε z_end x u =
      WithLp.toLp 2 (u 0 • heatSourceProfile ε hε, z_end (WithLp.ofLp x).1 * u 1) := by
  rfl

/-- `electrosurgeryStateDepControlOp` always has closed range in `ElectrosurgeryState`. -/
theorem electrosurgeryStateDepControlOp_closedRange (ε : ℝ) (hε : 0 < ε)
    (z_end : Lp ℝ 2 electrosurgeryMeasure →L[ℝ] ℝ) (x : ElectrosurgeryState) :
    IsClosed ((electrosurgeryStateDepControlOp ε hε z_end x).range : Set ElectrosurgeryState) :=
  Submodule.isClosed_of_finiteDimensional _

/-- `electrosurgeryStateDepControlOp` is injective at state `x` if and only if
`z_end (WithLp.ofLp x).1 ≠ 0`. -/
theorem electrosurgeryStateDepControlOp_injective_iff (ε : ℝ) (hε : 0 < ε)
    (z_end : Lp ℝ 2 electrosurgeryMeasure →L[ℝ] ℝ) (x : ElectrosurgeryState) :
    Function.Injective (electrosurgeryStateDepControlOp ε hε z_end x) ↔
      z_end (WithLp.ofLp x).1 ≠ 0 := by
  constructor
  · intro hinj hzero
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have h0 : electrosurgeryStateDepControlOp ε hε z_end x e₁ =
        electrosurgeryStateDepControlOp ε hε z_end x 0 := by
      simp only [electrosurgeryStateDepControlOp_apply, hzero, zero_mul]
      refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
      · have he0 : e₁ 0 = 0 := by simp [e₁, EuclideanSpace.single]
        simp [he0]
      · simp
    have he₁ : e₁ = 0 := hinj h0
    have h1 : e₁ 1 = 0 := by rw [he₁]; rfl
    have h1' : e₁ 1 = 1 := by simp [e₁, EuclideanSpace.single]
    linarith
  · intro hnz u v huv
    rw [electrosurgeryStateDepControlOp_apply, electrosurgeryStateDepControlOp_apply] at huv
    have hp := congrArg WithLp.ofLp huv
    have hfst : u 0 • heatSourceProfile ε hε = v 0 • heatSourceProfile ε hε :=
      congrArg Prod.fst hp
    have hsnd : z_end (WithLp.ofLp x).1 * u 1 = z_end (WithLp.ofLp x).1 * v 1 :=
      congrArg Prod.snd hp
    have hsub0 : (u 0 - v 0) • heatSourceProfile ε hε = 0 := by
      rw [sub_smul, hfst, sub_self]
    have hu0 : u 0 = v 0 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right (heatSourceProfile_ne_zero hε))
    have hu1 : u 1 = v 1 := mul_left_cancel₀ hnz hsnd
    ext i
    fin_cases i
    · exact hu0
    · exact hu1

/-- When `z_end (WithLp.ofLp x).1 ≠ 0`, `electrosurgeryStateDepControlOp` is left-invertible. -/
theorem electrosurgeryStateDepControlOp_leftInvertible_of_ne_zero (ε : ℝ) (hε : 0 < ε)
    (z_end : Lp ℝ 2 electrosurgeryMeasure →L[ℝ] ℝ) {x : ElectrosurgeryState}
    (hnz : z_end (WithLp.ofLp x).1 ≠ 0) :
    IsClosed ((electrosurgeryStateDepControlOp ε hε z_end x).range : Set ElectrosurgeryState) ∧
      Function.Injective (electrosurgeryStateDepControlOp ε hε z_end x) :=
  ⟨electrosurgeryStateDepControlOp_closedRange ε hε z_end x,
    (electrosurgeryStateDepControlOp_injective_iff ε hε z_end x).mpr hnz⟩

/-- When `z_end (WithLp.ofLp x).1 = 0`, `electrosurgeryStateDepControlOp` is not injective. -/
theorem electrosurgeryStateDepControlOp_not_injective_of_eq_zero (ε : ℝ) (hε : 0 < ε)
    (z_end : Lp ℝ 2 electrosurgeryMeasure →L[ℝ] ℝ) {x : ElectrosurgeryState}
    (hz : z_end (WithLp.ofLp x).1 = 0) :
    ¬ Function.Injective (electrosurgeryStateDepControlOp ε hε z_end x) := by
  rw [electrosurgeryStateDepControlOp_injective_iff]
  exact not_not.mpr hz

/-- Scalar 1-input control operator `s ↦ (s • q, 0)` obtained by isolating the degraded first
channel `P₁₂(u₂)` (`root.tex:1112-1132, 1143-1146`) of `electrosurgeryControlOp`. -/
noncomputable def electrosurgeryScalarControlOp (ε : ℝ) (hε : 0 < ε) :
    ℝ →L[ℝ] ElectrosurgeryState :=
  electrosurgeryControlOp ε hε ∘L
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))

/-- Pointwise evaluation of `electrosurgeryScalarControlOp`. -/
@[simp]
theorem electrosurgeryScalarControlOp_apply (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    electrosurgeryScalarControlOp ε hε s =
      WithLp.toLp 2 (s • heatSourceProfile ε hε, (0 : ℝ)) := by
  have he : ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) s =
      WithLp.toLp 2 ![s, (0 : ℝ)] := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  change electrosurgeryControlOp ε hε
    (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) s) =
    WithLp.toLp 2 (s • heatSourceProfile ε hε, (0 : ℝ))
  rw [he, electrosurgeryControlOp_apply]
  rfl

/-- `electrosurgeryScalarControlOp` satisfies `IsLeftInvertibleControlOp` on
`ElectrosurgeryState`. -/
theorem electrosurgeryScalarControlOp_isLeftInvertible (ε : ℝ) (hε : 0 < ε) :
    IsLeftInvertibleControlOp
      (fun _ : ElectrosurgeryState ↦ electrosurgeryScalarControlOp ε hε) := by
  rw [isLeftInvertibleControlOp_def]
  intro _
  refine ⟨Submodule.isClosed_of_finiteDimensional _, fun a b hab ↦ ?_⟩
  rw [electrosurgeryScalarControlOp_apply, electrosurgeryScalarControlOp_apply] at hab
  have hfst : a • heatSourceProfile ε hε = b • heatSourceProfile ε hε :=
    congrArg (fun p : Lp ℝ 2 electrosurgeryMeasure × ℝ ↦ p.1) (congrArg WithLp.ofLp hab)
  have hsub : (a - b) • heatSourceProfile ε hε = 0 := by rw [sub_smul, hfst, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (heatSourceProfile_ne_zero hε))

/-- Reduced infinite-dimensional `ControlAffineDynamics` modeling the scalar needle-depth
probing channel of `root.tex:1112-1132` on `ElectrosurgeryState` with drift vector field
`drift`. -/
noncomputable def electrosurgeryReducedDynamics (ε : ℝ) (hε : 0 < ε)
    (drift : ElectrosurgeryState → ElectrosurgeryState) :
    ControlAffineDynamics ElectrosurgeryState ℝ where
  drift := drift
  controlMap := fun _ ↦ electrosurgeryScalarControlOp ε hε

/-- Drift field of `electrosurgeryReducedDynamics`. -/
@[simp]
theorem electrosurgeryReducedDynamics_drift (ε : ℝ) (hε : 0 < ε)
    (drift : ElectrosurgeryState → ElectrosurgeryState) :
    (electrosurgeryReducedDynamics ε hε drift).drift = drift := by
  rfl

/-- Control allocation operator of `electrosurgeryReducedDynamics`. -/
@[simp]
theorem electrosurgeryReducedDynamics_controlMap (ε : ℝ) (hε : 0 < ε)
    (drift : ElectrosurgeryState → ElectrosurgeryState) :
    (electrosurgeryReducedDynamics ε hε drift).controlMap =
      fun _ ↦ electrosurgeryScalarControlOp ε hε := by
  rfl

/-- `electrosurgeryReducedDynamics` satisfies Assumption 1 (`IsLeftInvertibleControlOp`). -/
theorem electrosurgeryReducedDynamics_isLeftInvertible (ε : ℝ) (hε : 0 < ε)
    (drift : ElectrosurgeryState → ElectrosurgeryState) :
    IsLeftInvertibleControlOp (electrosurgeryReducedDynamics ε hε drift).controlMap :=
  electrosurgeryScalarControlOp_isLeftInvertible ε hε

end InfiniteDimState

/-! ### Electrosurgery CDM and sinusoidal needle depth signal -/

section ElectrosurgeryCdm

/-- Piecewise linear off-diagonal CDM `P₁₂ : ℝ → ℝ` from Section IV (`root.tex:1151-1152`):
`1/4 + 3p` on `p < 1/4` (burned layer), `1` on `1/4 ≤ p ≤ 3/4` (pristine layer), and
`5/2 - 2p` on `3/4 < p` (vascularized layer). -/
noncomputable def electrosurgeryP12 (p : ℝ) : ℝ :=
  if p < 1 / 4 then 1 / 4 + 3 * p
  else if p ≤ 3 / 4 then 1
  else 5 / 2 - 2 * p

/-- Definitional unfolding of `electrosurgeryP12`. -/
theorem electrosurgeryP12_def (p : ℝ) :
    electrosurgeryP12 p =
      if p < 1 / 4 then 1 / 4 + 3 * p
      else if p ≤ 3 / 4 then 1
      else 5 / 2 - 2 * p := by
  rfl

/-- Equivalent Iverson-bracket sum representation of `electrosurgeryP12` matching
`root.tex:1151-1152`. -/
theorem electrosurgeryP12_eq_iverson (p : ℝ) :
    electrosurgeryP12 p =
      (by classical exact
        (if p < 1 / 4 then 1 / 4 + 3 * p else 0) +
        (if 1 / 4 ≤ p ∧ p ≤ 3 / 4 then 1 else 0) +
        (if 3 / 4 < p then 5 / 2 - 2 * p else 0)) := by
  classical
  rw [electrosurgeryP12_def]
  by_cases h1 : p < 1 / 4
  · have h2 : ¬ (1 / 4 ≤ p ∧ p ≤ 3 / 4) := fun h ↦ absurd h.1 (not_le.mpr h1)
    have h3 : ¬ (3 / 4 < p) := by linarith
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h3), add_zero, add_zero]
  · by_cases h2 : p ≤ 3 / 4
    · have h2' : 1 / 4 ≤ p ∧ p ≤ 3 / 4 := ⟨not_lt.mp h1, h2⟩
      have h3 : ¬ (3 / 4 < p) := by linarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2' h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3), zero_add, add_zero]
    · have h2' : ¬ (1 / 4 ≤ p ∧ p ≤ 3 / 4) := fun h ↦ absurd h.2 h2
      have h3 : 3 / 4 < p := not_le.mp h2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2'),
        ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), zero_add, zero_add]

/-- Evaluation of `electrosurgeryP12` in the charred region `p < 1 / 4`. -/
theorem electrosurgeryP12_of_lt {p : ℝ} (hp : p < 1 / 4) :
    electrosurgeryP12 p = 1 / 4 + 3 * p := by
  rw [electrosurgeryP12_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]

/-- Evaluation of `electrosurgeryP12` in the pristine region `1 / 4 ≤ p ≤ 3 / 4`. -/
theorem electrosurgeryP12_of_mem_Icc {p : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    electrosurgeryP12 p = 1 := by
  rw [electrosurgeryP12_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hp.1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hp.2 h)]

/-- Evaluation of `electrosurgeryP12` in the vascularized region `3 / 4 < p`. -/
theorem electrosurgeryP12_of_gt {p : ℝ} (hp : 3 / 4 < p) :
    electrosurgeryP12 p = 5 / 2 - 2 * p := by
  rw [electrosurgeryP12_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp))]

/-- Global Lipschitz bound: `electrosurgeryP12` is `3`-Lipschitz on `ℝ`. -/
theorem electrosurgeryP12_lipschitzWith : LipschitzWith 3 electrosurgeryP12 := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  wlog hxy : x ≤ y
  · rw [dist_comm, dist_comm x y]
    exact this y x (le_of_not_ge hxy)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
  change |electrosurgeryP12 x - electrosurgeryP12 y| ≤ 3 * (y - x)
  rw [abs_sub_le_iff]
  by_cases hx1 : x < 1 / 4
  · rw [electrosurgeryP12_of_lt hx1]
    by_cases hy1 : y < 1 / 4
    · rw [electrosurgeryP12_of_lt hy1]
      constructor <;> linarith
    · by_cases hy2 : y ≤ 3 / 4
      · rw [electrosurgeryP12_of_mem_Icc ⟨not_lt.mp hy1, hy2⟩]
        constructor <;> linarith
      · rw [electrosurgeryP12_of_gt (not_le.mp hy2)]
        constructor <;> linarith
  · by_cases hx2 : x ≤ 3 / 4
    · rw [electrosurgeryP12_of_mem_Icc ⟨not_lt.mp hx1, hx2⟩]
      by_cases hy2 : y ≤ 3 / 4
      · rw [electrosurgeryP12_of_mem_Icc ⟨le_trans (not_lt.mp hx1) hxy, hy2⟩]
        constructor <;> linarith
      · rw [electrosurgeryP12_of_gt (not_le.mp hy2)]
        constructor <;> linarith
    · rw [electrosurgeryP12_of_gt (not_le.mp hx2),
        electrosurgeryP12_of_gt (lt_of_lt_of_le (not_le.mp hx2) hxy)]
      constructor <;> linarith

/-- `electrosurgeryP12` is continuous on `ℝ`. -/
theorem electrosurgeryP12_continuous : Continuous electrosurgeryP12 :=
  electrosurgeryP12_lipschitzWith.continuous

/-- Full 2-input block upper-triangular CDM `u ↦ (u₁ + P₁₂(u₂), u₂)` on
`EuclideanSpace ℝ (Fin 2)` corresponding to `[[I, P₁₂], [0, I]] u` (`root.tex:1134-1147`). -/
noncomputable def electrosurgeryFullCdm (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 0 + electrosurgeryP12 (u 1), u 1]

/-- Definitional unfolding of `electrosurgeryFullCdm`. -/
theorem electrosurgeryFullCdm_def (u : EuclideanSpace ℝ (Fin 2)) :
    electrosurgeryFullCdm u = WithLp.toLp 2 ![u 0 + electrosurgeryP12 (u 1), u 1] := by
  rfl

/-- Coordinate evaluation of `electrosurgeryFullCdm`. -/
@[simp]
theorem electrosurgeryFullCdm_apply (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    electrosurgeryFullCdm u i = if i = 0 then u 0 + electrosurgeryP12 (u 1) else u 1 := by
  rw [electrosurgeryFullCdm_def]
  fin_cases i <;> rfl

/-- Specialization of `electrosurgeryFullCdm` at unit input power `u₁ = 1` and needle depth
`u₂ = p` (`root.tex:1112, 1134-1147`). -/
theorem electrosurgeryFullCdm_at_one (p : ℝ) :
    electrosurgeryFullCdm (WithLp.toLp 2 ![1, p]) =
      WithLp.toLp 2 ![1 + electrosurgeryP12 p, p] := by
  ext i
  fin_cases i <;> simp

/-- `electrosurgeryFullCdm` is globally `4`-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem electrosurgeryFullCdm_lipschitzWith : LipschitzWith 4 electrosurgeryFullCdm := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hp12 : |electrosurgeryP12 (u 1) - electrosurgeryP12 (v 1)| ≤ 3 * |u 1 - v 1| := by
    simpa [Real.dist_eq] using
      (lipschitzWith_iff_dist_le_mul.mp electrosurgeryP12_lipschitzWith) (u 1) (v 1)
  have h0 :
      ‖(electrosurgeryFullCdm u - electrosurgeryFullCdm v) 0‖ ≤
        |u 0 - v 0| + 3 * |u 1 - v 1| := by
    change |(u 0 + electrosurgeryP12 (u 1)) - (v 0 + electrosurgeryP12 (v 1))| ≤
      |u 0 - v 0| + 3 * |u 1 - v 1|
    have hrew :
        (u 0 + electrosurgeryP12 (u 1)) - (v 0 + electrosurgeryP12 (v 1)) =
          (u 0 - v 0) + (electrosurgeryP12 (u 1) - electrosurgeryP12 (v 1)) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hp12)
  have h1 : ‖(electrosurgeryFullCdm u - electrosurgeryFullCdm v) 1‖ = |u 1 - v 1| := by
    change |u 1 - v 1| = |u 1 - v 1|
    rfl
  have h0_sq :
      ‖(electrosurgeryFullCdm u - electrosurgeryFullCdm v) 0‖ ^ 2 ≤
        (|u 0 - v 0| + 3 * |u 1 - v 1|) ^ 2 := by
    nlinarith [norm_nonneg ((electrosurgeryFullCdm u - electrosurgeryFullCdm v) 0), h0]
  have h1_sq :
      ‖(electrosurgeryFullCdm u - electrosurgeryFullCdm v) 1‖ ^ 2 = |u 1 - v 1| ^ 2 := by
    rw [h1]
  have hsum_le :
      ‖(electrosurgeryFullCdm u - electrosurgeryFullCdm v) 0‖ ^ 2 +
          ‖(electrosurgeryFullCdm u - electrosurgeryFullCdm v) 1‖ ^ 2 ≤
        16 * (‖(u - v) 0‖ ^ 2 + ‖(u - v) 1‖ ^ 2) := by
    have ha : ‖(u - v) 0‖ ^ 2 = |u 0 - v 0| ^ 2 := by simp [Real.norm_eq_abs]
    have hb : ‖(u - v) 1‖ ^ 2 = |u 1 - v 1| ^ 2 := by simp [Real.norm_eq_abs]
    rw [ha, hb]
    have hcs :
        (|u 0 - v 0| + 3 * |u 1 - v 1|) ^ 2 + |u 1 - v 1| ^ 2 ≤
          16 * (|u 0 - v 0| ^ 2 + |u 1 - v 1| ^ 2) := by
      nlinarith [sq_nonneg (3 * |u 0 - v 0| - |u 1 - v 1|), sq_nonneg |u 0 - v 0|,
        sq_nonneg |u 1 - v 1|]
    linarith
  have hsq : Real.sqrt (‖(electrosurgeryFullCdm u - electrosurgeryFullCdm v) 0‖ ^ 2 +
      ‖(electrosurgeryFullCdm u - electrosurgeryFullCdm v) 1‖ ^ 2) ≤
      4 * Real.sqrt (‖(u - v) 0‖ ^ 2 + ‖(u - v) 1‖ ^ 2) := by
    rw [show (4 : ℝ) = Real.sqrt 16 from by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
    exact Real.sqrt_le_sqrt hsum_le
  simpa [NNReal.coe_ofNat] using hsq

/-- Sinusoidal needle depth probing signal `u₂(t) = (1 - cos(20π t / 3)) / 2`
(`root.tex:1155`). -/
noncomputable def needleDepthSignal (t : ℝ) : ℝ :=
  (1 - Real.cos (20 * Real.pi * t / 3)) / 2

/-- Definitional unfolding of `needleDepthSignal`. -/
theorem needleDepthSignal_def (t : ℝ) :
    needleDepthSignal t = (1 - Real.cos (20 * Real.pi * t / 3)) / 2 := by
  rfl

/-- Pointwise evaluation of `needleDepthSignal`. -/
@[simp]
theorem needleDepthSignal_apply (t : ℝ) :
    needleDepthSignal t = (1 - Real.cos (20 * Real.pi * t / 3)) / 2 := by
  rfl

/-- `needleDepthSignal t` stays within `[0, 1]` for all `t : ℝ`. -/
theorem needleDepthSignal_mem_Icc (t : ℝ) :
    needleDepthSignal t ∈ Icc (0 : ℝ) 1 := by
  rw [needleDepthSignal_def]
  have h1 : -1 ≤ Real.cos (20 * Real.pi * t / 3) := Real.neg_one_le_cos _
  have h2 : Real.cos (20 * Real.pi * t / 3) ≤ 1 := Real.cos_le_one _
  exact ⟨by linarith, by linarith⟩

/-- `needleDepthSignal` is periodic with period `0.3` seconds (`3 / 10`). -/
theorem needleDepthSignal_periodic (t : ℝ) :
    needleDepthSignal (t + 3 / 10) = needleDepthSignal t := by
  rw [needleDepthSignal_def, needleDepthSignal_def]
  have harg : 20 * Real.pi * (t + 3 / 10) / 3 = 20 * Real.pi * t / 3 + 2 * Real.pi := by
    ring
  rw [harg, Real.cos_add_two_pi]

end ElectrosurgeryCdm

/-! ### Three-mode affine CDM and joint Theorem 1 & Theorem 2 instantiations -/

section ThreeModeInstantiation

private lemma sep_le_hausdorffDist_of_forall {A B : Set (ℝ × ℝ)} {δ : ℝ}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B)
    (hdist : ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b) :
    δ ≤ Metric.hausdorffDist A B := by
  obtain ⟨b, hb⟩ := hBne
  have hne_top : Metric.hausdorffEDist B A ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨b, hb⟩ hAne hBbdd hAbdd
  have hinf : δ ≤ Metric.infDist b A :=
    (Metric.le_infDist hAne).mpr fun a ha ↦ by rw [dist_comm]; exact hdist a ha b hb
  rw [Metric.hausdorffDist_comm]
  exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem hb hne_top)

private lemma isStarShapedWithMGF_Icc_mid {c r : ℝ} (hr : 0 ≤ r) :
    IsStarShapedWithMGF (Icc (c - r) (c + r)) c (fun _ ↦ r) ∧
      HasLipRadialMGF (fun _ : ℝ ↦ r) 0 := by
  rw [← Real.closedBall_eq_Icc]
  have hcomp : IsCompact (closedBall c r) := isCompact_closedBall c r
  have hstar : StarConvex ℝ c (closedBall c r) :=
    (convex_closedBall c r).starConvex (mem_closedBall_self hr)
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  obtain ⟨h1, _⟩ := existsUnique_starMGF hcomp hstar hc
  have htrans : (-c) +ᵥ closedBall c r = closedBall (0 : ℝ) r := by
    ext y
    simp only [Set.mem_vadd_set, vadd_eq_add, mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [add_comm, sub_eq_add_neg] using hz
    · intro hy
      refine ⟨c + y, ?_, by ring⟩
      simpa [add_sub_cancel_left] using hy
  have h_eq : ∀ l ∈ sphere (0 : ℝ) 1, starMGF (closedBall c r) c l = r := by
    intro l hl
    rw [starMGF_def, htrans]
    simpa using Convex.radialFun_closedBall (E := ℝ) hr (mem_sphere_zero_iff_norm.mp hl)
  refine ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun _ _ ↦ hr, ?_⟩,
    ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩⟩
  rw [h1.2.2.2.2]
  ext x
  simp only [mem_starSegmentUnion_iff]
  exact exists_congr fun l ↦ and_congr_right fun hl ↦ by rw [h_eq l hl]

private lemma real_mode_region_disjoint :
    Pairwise (Disjoint on
      (![Icc (0 : ℝ) (1 / 5), Icc (7 / 20) (13 / 20), Icc (4 / 5) 1] : Fin 3 → Set ℝ)) := by
  intro i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_iff]
  rintro x ⟨hxi, hxj⟩
  fin_cases i <;> fin_cases j <;> dsimp at hxi hxj
  · exact hij rfl
  · linarith [hxi.2, hxj.1]
  · linarith [hxi.2, hxj.1]
  · linarith [hxi.1, hxj.2]
  · exact hij rfl
  · linarith [hxi.2, hxj.1]
  · linarith [hxi.1, hxj.2]
  · linarith [hxi.1, hxj.2]
  · exact hij rfl

private lemma threeMode_graph_pt_sep :
    let reg : Fin 3 → Set ℝ := ![Icc 0 (1 / 5), Icc (7 / 20) (13 / 20), Icc (4 / 5) 1]
    let off : Fin 3 → ℝ := ![1 / 4, 1, 5 / 2]
    let lin : Fin 3 → (ℝ →L[ℝ] ℝ) :=
      ![(3 : ℝ) • ContinuousLinearMap.id ℝ ℝ, 0, (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ]
    ∀ i j : Fin 3, i ≠ j →
      ∀ a ∈ Set.image (fun u ↦ (u, off i + lin i u)) (reg i),
      ∀ b ∈ Set.image (fun u ↦ (u, off j + lin j u)) (reg j),
        (3 / 20 : ℝ) ≤ dist a b := by
  intro reg off lin i j hij a ha b hb
  rcases ha with ⟨u, hu, rfl⟩
  rcases hb with ⟨v, hv, rfl⟩
  have h1 : |u - v| ≤ dist (u, off i + lin i u) (v, off j + lin j v) := by
    simp [Prod.dist_eq, Real.dist_eq]
  have huv : (3 / 20 : ℝ) ≤ |u - v| := by
    fin_cases i <;> fin_cases j <;> dsimp [reg] at hu hv
    · exact absurd rfl hij
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2, hv.1])]; linarith [hu.2, hv.1]
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2, hv.1])]; linarith [hu.2, hv.1]
    · rw [abs_of_nonneg (by linarith [hu.1, hv.2])]; linarith [hu.1, hv.2]
    · exact absurd rfl hij
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2, hv.1])]; linarith [hu.2, hv.1]
    · rw [abs_of_nonneg (by linarith [hu.1, hv.2])]; linarith [hu.1, hv.2]
    · rw [abs_of_nonneg (by linarith [hu.1, hv.2])]; linarith [hu.1, hv.2]
    · exact absurd rfl hij
  exact huv.trans h1

/-- Separated 3-mode `NModeAffineCdm ℝ 3` representing `electrosurgeryP12` on the three
compact convex subintervals `[0, 1/5]`, `[7/20, 13/20]`, and `[4/5, 1]` with separation
`sep = 3 / 20`. -/
noncomputable def electrosurgeryThreeModeCdm : NModeAffineCdm ℝ 3 where
  region := ![Icc 0 (1 / 5), Icc (7 / 20) (13 / 20), Icc (4 / 5) 1]
  offset := ![1 / 4, 1, 5 / 2]
  linearPart :=
    ![(3 : ℝ) • ContinuousLinearMap.id ℝ ℝ, 0, (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ]
  sep := 3 / 20
  sep_pos := by norm_num
  convex_region := fun i ↦ by fin_cases i <;> exact convex_Icc _ _
  pairwise_disjoint := real_mode_region_disjoint
  hausdorff_sep := fun i j hij ↦ by
    let reg : Fin 3 → Set ℝ := ![Icc 0 (1 / 5), Icc (7 / 20) (13 / 20), Icc (4 / 5) 1]
    let off : Fin 3 → ℝ := ![1 / 4, 1, 5 / 2]
    let lin : Fin 3 → (ℝ →L[ℝ] ℝ) :=
      ![(3 : ℝ) • ContinuousLinearMap.id ℝ ℝ, 0, (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ]
    have hcont : ∀ k : Fin 3, Continuous (fun u : ℝ ↦ (u, off k + lin k u)) := fun k ↦
      continuous_id.prodMk (continuous_const.add (lin k).continuous)
    have hne : ∀ k : Fin 3, (Set.image (fun u ↦ (u, off k + lin k u)) (reg k)).Nonempty := by
      intro k
      fin_cases k
      · exact ⟨_, 0, ⟨le_rfl, by norm_num⟩, rfl⟩
      · exact ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      · exact ⟨_, 1, ⟨by norm_num, le_rfl⟩, rfl⟩
    have hbdd : ∀ k : Fin 3,
        Bornology.IsBounded (Set.image (fun u ↦ (u, off k + lin k u)) (reg k)) := by
      intro k
      fin_cases k <;> exact (isCompact_Icc.image (hcont _)).isBounded
    exact sep_le_hausdorffDist_of_forall (hne i) (hbdd i) (hne j) (hbdd j)
      (threeMode_graph_pt_sep i j hij)

/-- Active regions of `electrosurgeryThreeModeCdm`. -/
@[simp]
theorem electrosurgeryThreeModeCdm_region (i : Fin 3) :
    electrosurgeryThreeModeCdm.region i =
      (![Icc (0 : ℝ) (1 / 5), Icc (7 / 20) (13 / 20), Icc (4 / 5) 1] : Fin 3 → Set ℝ) i := by
  rfl

/-- Affine offsets of `electrosurgeryThreeModeCdm`. -/
@[simp]
theorem electrosurgeryThreeModeCdm_offset (i : Fin 3) :
    electrosurgeryThreeModeCdm.offset i = (![1 / 4, 1, 5 / 2] : Fin 3 → ℝ) i := by
  rfl

/-- Linear parts of `electrosurgeryThreeModeCdm`. -/
@[simp]
theorem electrosurgeryThreeModeCdm_linearPart (i : Fin 3) :
    electrosurgeryThreeModeCdm.linearPart i =
      (![(3 : ℝ) • ContinuousLinearMap.id ℝ ℝ, 0,
        (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ] : Fin 3 → (ℝ →L[ℝ] ℝ)) i := by
  rfl

/-- Pairwise graph Hausdorff separation of `electrosurgeryThreeModeCdm`. -/
@[simp]
theorem electrosurgeryThreeModeCdm_sep :
    electrosurgeryThreeModeCdm.sep = 3 / 20 := by
  rfl

/-- Pairwise point separation of `electrosurgeryThreeModeCdm` mode graphs. -/
theorem electrosurgeryThreeModeCdm_modeGraph_sep_pt (i j : Fin 3) (hij : i ≠ j)
    {a b : ℝ × ℝ} (ha : a ∈ electrosurgeryThreeModeCdm.modeGraph i)
    (hb : b ∈ electrosurgeryThreeModeCdm.modeGraph j) :
    electrosurgeryThreeModeCdm.sep ≤ dist a b := by
  simp only [NModeAffineCdm.modeGraph_def, NModeAffineCdm.affineMap_def] at ha hb
  exact threeMode_graph_pt_sep i j hij a ha b hb

/-- On every active mode region `electrosurgeryThreeModeCdm.region i`, the mode affine map
agrees identically with `electrosurgeryP12`. -/
theorem electrosurgeryThreeModeCdm_affineMap_eq_p12 {i : Fin 3} {p : ℝ}
    (hp : p ∈ electrosurgeryThreeModeCdm.region i) :
    electrosurgeryThreeModeCdm.affineMap i p = electrosurgeryP12 p := by
  rw [NModeAffineCdm.affineMap_def, electrosurgeryThreeModeCdm_offset,
    electrosurgeryThreeModeCdm_linearPart]
  rw [electrosurgeryThreeModeCdm_region] at hp
  fin_cases i <;> dsimp at hp ⊢
  · rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      electrosurgeryP12_of_lt (lt_of_le_of_lt hp.2 (by norm_num))]
  · rw [zero_apply, add_zero,
      electrosurgeryP12_of_mem_Icc ⟨by linarith [hp.1], by linarith [hp.2]⟩]
  · rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      electrosurgeryP12_of_gt (lt_of_lt_of_le (by norm_num) hp.1)]
    ring

/-- On every active mode region, `electrosurgeryThreeModeCdm.eval` equals
`electrosurgeryP12`. -/
theorem electrosurgeryThreeModeCdm_eval_eq_p12 {i : Fin 3} {p : ℝ}
    (hp : p ∈ electrosurgeryThreeModeCdm.region i) :
    electrosurgeryThreeModeCdm.eval p = electrosurgeryP12 p := by
  rw [electrosurgeryThreeModeCdm.eval_of_mem hp]
  exact electrosurgeryThreeModeCdm_affineMap_eq_p12 hp

private noncomputable def esClusterInputs : Fin 3 → Fin 3 → ℝ :=
  ![![2 / 25, 9 / 100, 3 / 25],
    ![9 / 20, 21 / 40, 23 / 40],
    ![17 / 20, 22 / 25, 23 / 25]]

private noncomputable def esCenters : Fin 3 → ℝ :=
  ![1 / 10, 1 / 2, 9 / 10]

private lemma esClusterInputs_mem_region (k j : Fin 3) :
    esClusterInputs k j ∈ electrosurgeryThreeModeCdm.region k := by
  rw [electrosurgeryThreeModeCdm_region]
  fin_cases k <;> fin_cases j <;> simp [esClusterInputs] <;> norm_num

private lemma esClusterInputs_ne_center (k j : Fin 3) :
    esClusterInputs k j ≠ esCenters k := by
  fin_cases k <;> fin_cases j <;> simp [esClusterInputs, esCenters] <;> norm_num

private lemma esClusterInputs_pair_dist_lt (k j₁ j₂ : Fin 3) :
    dist (esClusterInputs k j₁, electrosurgeryThreeModeCdm.affineMap k (esClusterInputs k j₁))
      (esClusterInputs k j₂, electrosurgeryThreeModeCdm.affineMap k (esClusterInputs k j₂)) <
      3 / 20 := by
  simp only [NModeAffineCdm.affineMap_def, electrosurgeryThreeModeCdm_offset,
    electrosurgeryThreeModeCdm_linearPart]
  fin_cases k <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [esClusterInputs, Prod.dist_eq, Real.dist_eq] <;> norm_num

private lemma icc_endpoints_subset_innerApproxSetAt_zero (c a b : ℝ) (S : Finset ℝ)
    (ha : a ∈ S) (hb : b ∈ S) (hac : a < c) (hcb : c < b) :
    Icc a b ⊆ innerApproxSetAt c 0 S := by
  intro x hx
  rw [mem_innerApproxSetAt_iff, mem_innerApproxSet_iff]
  by_cases hxc : x = c
  · exact Or.inl (sub_eq_zero.mpr hxc)
  · refine Or.inr ?_
    rcases lt_or_gt_of_ne hxc with hlt | hgt
    · refine ⟨a - c, Finset.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
      rw [innerRadialBound_def, zero_mul, sub_zero, max_eq_right (norm_nonneg _),
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hlt),
        abs_of_neg (sub_neg.mpr hac)]
      linarith [hx.1]
    · refine ⟨b - c, Finset.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
      rw [innerRadialBound_def, zero_mul, sub_zero, max_eq_right (norm_nonneg _),
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hgt),
        abs_of_pos (sub_pos.mpr hcb)]
      linarith [hx.2]

/-- Joint non-vacuous instantiation of Theorem 1 (`reconstructNModeAffineCdm_sound`) on the
infinite-dimensional Hilbert space `ElectrosurgeryState` (`N = 3` modes, `3`
`< 3/20`-chain-connected observations per cluster, cluster star centers `![1/10, 1/2, 9/10]`,
`S_in`, and `S_out`): all three mode affine maps `1/4 + 3p`, `1`, and `5/2 - 2p`, the inner/outer
region inclusions, and the piecewise `approxNModeCdm` evaluation soundness are recovered
simultaneously. -/
theorem electrosurgery_reconstruct_theorem1_instance (ε : ℝ) (hε : 0 < ε)
    (drift : ElectrosurgeryState → ElectrosurgeryState) :
    let sys := electrosurgeryReducedDynamics ε hε drift
    let hg := electrosurgeryReducedDynamics_isLeftInvertible ε hε drift
    let cdm := electrosurgeryThreeModeCdm
    let ς : Fin 3 → ℝ := ![1 / 10, 1 / 2, 9 / 10]
    let u_c : Fin 3 → Fin 3 → ℝ :=
      ![![2 / 25, 9 / 100, 3 / 25],
        ![9 / 20, 21 / 40, 23 / 40],
        ![17 / 20, 22 / 25, 23 / 25]]
    let x_c : Fin 3 → Fin 3 → ElectrosurgeryState :=
      fun k j ↦ WithLp.toLp 2 ((u_c k j) • heatSourceProfile ε hε, u_c k j)
    let v_dot_c : Fin 3 → Fin 3 → ElectrosurgeryState :=
      fun k j ↦ sys.degradedVel 1 cdm.eval (x_c k j) (u_c k j)
    let obs : Fin 3 → Set (ElectrosurgeryState × ℝ × ElectrosurgeryState) :=
      fun k ↦ {(x_c k 0, u_c k 0, v_dot_c k 0),
        (x_c k 1, u_c k 1, v_dot_c k 1), (x_c k 2, u_c k 2, v_dot_c k 2)}
    let u₀ : Fin 3 → ℝ := fun k ↦ u_c k 0
    let u_s : Fin 3 → Fin 1 → ℝ := fun k _ ↦ u_c k 2
    let haff : ∀ k : Fin 3, AffineIndependent ℝ (Fin.cons (u₀ k) (u_s k)) := fun k ↦ by
      rw [affineIndependent_cons_iff_linearIndependent_sub]
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
        mul_eq_zero] at hc
      have hne : u_c k 2 - u_c k 0 ≠ 0 := by
        fin_cases k <;> simp [u_c] <;> norm_num
      fin_cases i
      exact hc.resolve_right hne
    let hlin : ∀ k : Fin 3, LinearIndependent ℝ (fun j ↦ u_s k j - u₀ k) :=
      fun k ↦ (affineIndependent_cons_iff_linearIndependent_sub (u₀ k) (u_s k)).mp (haff k)
    let v₀ : Fin 3 → ℝ :=
      fun k ↦ leftInverseOp sys.controlMap hg (x_c k 0) (v_dot_c k 0 - sys.drift (x_c k 0))
    let w_s : Fin 3 → Fin 1 → ℝ :=
      fun k _ ↦ leftInverseOp sys.controlMap hg (x_c k 2) (v_dot_c k 2 - sys.drift (x_c k 2))
    let P_rec : Fin 3 → (ℝ →L[ℝ] ℝ) :=
      fun k ↦ reconstructAffineLinearPart (fun j ↦ u_s k j - u₀ k) (fun j ↦ w_s k j - v₀ k)
        (hlin k) (Module.finrank_self ℝ)
    let p_rec : Fin 3 → ℝ := fun k ↦ reconstructAffineOffset (u₀ k) (v₀ k) (P_rec k)
    let Q_tilde : Fin 3 → (ℝ → ℝ) :=
      fun k ↦ reconstructAffineMap (u₀ k) (v₀ k) (u_s k) (w_s k) (hlin k) (Module.finrank_self ℝ)
    let S_in : Fin 3 → Finset ℝ := fun k ↦ {u_c k 0, u_c k 1, u_c k 2}
    let S_out : Finset ℝ := {-1 / 10, 1 / 4, 3 / 4, 11 / 10}
    (∀ k : Fin 3, IsDeltaChainConnected cdm.sep (recoveredGraphCluster sys hg (obs k))) ∧
      (P_rec 0 = (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∧ p_rec 0 = 1 / 4 ∧
        ∀ p : ℝ, Q_tilde 0 p = 1 / 4 + 3 * p) ∧
      (P_rec 1 = 0 ∧ p_rec 1 = 1 ∧ ∀ p : ℝ, Q_tilde 1 p = 1) ∧
      (P_rec 2 = (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∧ p_rec 2 = 5 / 2 ∧
        ∀ p : ℝ, Q_tilde 2 p = 5 / 2 - 2 * p) ∧
      (∀ k : Fin 3,
        (Icc (u_c k 0) (u_c k 2) ⊆ innerApproxSetAt (ς k) 0 (S_in k)) ∧
        (innerApproxSetAt (ς k) 0 (S_in k) ⊆ cdm.region k) ∧
        (cdm.region k ⊆ outerApproxSetAt (ς k) 0 S_out)) ∧
      (∀ u y : ℝ,
        approxNModeCdm 3 (fun k ↦ innerApproxSetAt (ς k) 0 (S_in k))
          (fun k ↦ outerApproxSetAt (ς k) 0 S_out) Q_tilde u = some y → y = cdm.eval u) := by
  intro sys hg cdm ς u_c x_c v_dot_c obs u₀ u_s haff hlin v₀ w_s P_rec p_rec Q_tilde S_in S_out
  let r : Fin 3 → ℝ := ![1 / 10, 3 / 20, 1 / 10]
  let ϱ : Fin 3 → (ℝ → ℝ) := fun i _ ↦ r i
  have hstar_self : ∀ i : Fin 3, IsStarShapedWithMGF (cdm.region i) (ς i) (ϱ i) := by
    intro i
    fin_cases i <;> dsimp [cdm, ς, ϱ, r]
    · have h := (isStarShapedWithMGF_Icc_mid (c := (1 / 10 : ℝ)) (r := 1 / 10) (by norm_num)).1
      rw [show (1 / 10 - 1 / 10 : ℝ) = 0 by norm_num,
        show (1 / 10 + 1 / 10 : ℝ) = 1 / 5 by norm_num] at h
      exact h
    · have h := (isStarShapedWithMGF_Icc_mid (c := (1 / 2 : ℝ)) (r := 3 / 20) (by norm_num)).1
      rw [show (1 / 2 - 3 / 20 : ℝ) = 7 / 20 by norm_num,
        show (1 / 2 + 3 / 20 : ℝ) = 13 / 20 by norm_num] at h
      exact h
    · have h := (isStarShapedWithMGF_Icc_mid (c := (9 / 10 : ℝ)) (r := 1 / 10) (by norm_num)).1
      rw [show (9 / 10 - 1 / 10 : ℝ) = 4 / 5 by norm_num,
        show (9 / 10 + 1 / 10 : ℝ) = 1 by norm_num] at h
      exact h
  have hLip : ∀ i : Fin 3, HasLipRadialMGF (ϱ i) 0 := fun i ↦
    ⟨le_rfl, fun _ _ _ _ ↦ by simp [ϱ]⟩
  have hobs_mem : ∀ k : Fin 3, ∀ o ∈ obs k, ∃ j : Fin 3,
      o = (x_c k j, u_c k j, v_dot_c k j) := by
    intro k o ho
    rcases ho with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hobs_vel : ∀ k : Fin 3, ∀ o ∈ obs k, o.2.2 = sys.degradedVel 1 cdm.eval o.1 o.2.1 := by
    intro k o ho
    obtain ⟨j, rfl⟩ := hobs_mem k o ho
    rfl
  have hobs_active : ∀ k : Fin 3, ∀ o ∈ obs k, ∃ i : Fin 3, o.2.1 ∈ cdm.region i := by
    intro k o ho
    obtain ⟨j, rfl⟩ := hobs_mem k o ho
    exact ⟨k, esClusterInputs_mem_region k j⟩
  have hstar : ∀ k i : Fin 3, (∃ o ∈ obs k, o.2.1 ∈ cdm.region i) →
      IsStarShapedWithMGF (cdm.region i) (ς k) (ϱ i) := by
    rintro k i ⟨o, ho, ho_reg⟩
    obtain ⟨j, rfl⟩ := hobs_mem k o ho
    have ho_k : u_c k j ∈ cdm.region k := esClusterInputs_mem_region k j
    have hik : i = k := by
      by_contra hne
      exact (cdm.pairwise_disjoint hne).notMem_of_mem_left ho_reg ho_k
    subst hik
    exact hstar_self i
  have hrec_pt : ∀ k j : Fin 3,
      leftInverseOp sys.controlMap hg (x_c k j) (v_dot_c k j - sys.drift (x_c k j)) =
        cdm.affineMap k (u_c k j) := by
    intro k j
    have h1 : leftInverseOp sys.controlMap hg (x_c k j) (v_dot_c k j - sys.drift (x_c k j)) =
        cdm.eval (u_c k j) := recoverDegradedInput sys hg (rfl : v_dot_c k j = _)
    have hm : u_c k j ∈ cdm.region k := esClusterInputs_mem_region k j
    rw [h1, cdm.eval_of_mem hm]
  have hchain : ∀ k : Fin 3,
      IsDeltaChainConnected cdm.sep (recoveredGraphCluster sys hg (obs k)) := by
    intro k
    refine isDeltaChainConnected_of_forall_dist_lt ?_ ?_
    · refine ⟨(u_c k 0, cdm.affineMap k (u_c k 0)), mem_recoveredGraphCluster_iff.mpr ?_⟩
      refine ⟨(x_c k 0, u_c k 0, v_dot_c k 0), Or.inl rfl, Prod.ext rfl (hrec_pt k 0)⟩
    · intro a ha b hb
      obtain ⟨oa, hoa, rfl⟩ := mem_recoveredGraphCluster_iff.mp ha
      obtain ⟨ob, hob, rfl⟩ := mem_recoveredGraphCluster_iff.mp hb
      obtain ⟨ja, rfl⟩ := hobs_mem k oa hoa
      obtain ⟨jb, rfl⟩ := hobs_mem k ob hob
      rw [hrec_pt k ja, hrec_pt k jb]
      exact esClusterInputs_pair_dist_lt k ja jb
  have hvisit : ∀ i : Fin 3, ∃ k : Fin 3, ∃ o ∈ obs k, o.2.1 ∈ cdm.region i := fun i ↦
    ⟨i, (x_c i 0, u_c i 0, v_dot_c i 0), Or.inl rfl, esClusterInputs_mem_region i 0⟩
  have ho₀ : ∀ k : Fin 3, (x_c k 0, u_c k 0, v_dot_c k 0) ∈ obs k := fun k ↦ Or.inl rfl
  have hos : ∀ k : Fin 3, ∀ j : Fin 1, (x_c k 2, u_s k j, v_dot_c k 2) ∈ obs k := fun k _ ↦
    Or.inr (Or.inr rfl)
  have hS_in : ∀ k : Fin 3, ∀ u ∈ S_in k,
      u ≠ ς k ∧ ∃ y, (u, y) ∈ recoveredGraphCluster sys hg (obs k) := by
    intro k u hu
    have hcases : u = u_c k 0 ∨ u = u_c k 1 ∨ u = u_c k 2 := by simpa [S_in] using hu
    rcases hcases with rfl | rfl | rfl
    · refine ⟨esClusterInputs_ne_center k 0, cdm.affineMap k (u_c k 0),
        mem_recoveredGraphCluster_iff.mpr ⟨(x_c k 0, u_c k 0, v_dot_c k 0), Or.inl rfl,
          Prod.ext rfl (hrec_pt k 0)⟩⟩
    · refine ⟨esClusterInputs_ne_center k 1, cdm.affineMap k (u_c k 1),
        mem_recoveredGraphCluster_iff.mpr ⟨(x_c k 1, u_c k 1, v_dot_c k 1), Or.inr (Or.inl rfl),
          Prod.ext rfl (hrec_pt k 1)⟩⟩
    · refine ⟨esClusterInputs_ne_center k 2, cdm.affineMap k (u_c k 2),
        mem_recoveredGraphCluster_iff.mpr ⟨(x_c k 2, u_c k 2, v_dot_c k 2), Or.inr (Or.inr rfl),
          Prod.ext rfl (hrec_pt k 2)⟩⟩
  have hS_out : ∀ u ∈ S_out, ∀ i : Fin 3, u ∉ cdm.region i := by
    intro u hu i hui
    rw [electrosurgeryThreeModeCdm_region] at hui
    have hcases : u = -1 / 10 ∨ u = 1 / 4 ∨ u = 3 / 4 ∨ u = 11 / 10 := by
      simpa [S_out] using hu
    rcases hcases with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      dsimp at hui <;> linarith [hui.1, hui.2]
  obtain ⟨σ, hpart1, hpart2, hpart3⟩ :=
    reconstructNModeAffineCdm_sound sys hg (Module.finrank_self ℝ) cdm ς
      (fun i j hij a ha b hb ↦ electrosurgeryThreeModeCdm_modeGraph_sep_pt i j hij ha hb)
      hstar hLip hobs_vel hobs_active hchain hvisit ho₀ hos haff hS_in hS_out
  have hinterval : ∀ k : Fin 3, Icc (u_c k 0) (u_c k 2) ⊆ innerApproxSetAt (ς k) 0 (S_in k) := by
    intro k
    refine icc_endpoints_subset_innerApproxSetAt_zero (ς k) (u_c k 0) (u_c k 2) (S_in k)
      (by simp [S_in]) (by simp [S_in]) ?_ ?_
    · fin_cases k <;> simp [u_c, ς] <;> norm_num
    · fin_cases k <;> simp [u_c, ς] <;> norm_num
  have hσ_id : ∀ k : Fin 3, σ k = k := by
    intro k
    have hu_in : u_c k 0 ∈ innerApproxSetAt (ς k) 0 (S_in k) :=
      (hinterval k) ⟨le_rfl, by fin_cases k <;> simp [u_c] <;> norm_num⟩
    have hmem_σ : u_c k 0 ∈ cdm.region (σ k) := (hpart2 k).1 hu_in
    have hmem_k : u_c k 0 ∈ cdm.region k := esClusterInputs_mem_region k 0
    by_contra hne
    exact (cdm.pairwise_disjoint hne).notMem_of_mem_left hmem_σ hmem_k
  have h0 := hpart1 0
  have h1 := hpart1 1
  have h2 := hpart1 2
  rw [hσ_id 0] at h0
  rw [hσ_id 1] at h1
  rw [hσ_id 2] at h2
  refine ⟨hchain, ?_, ?_, ?_, ?_, hpart3⟩
  · refine ⟨h0.1, h0.2.1, fun p ↦ ?_⟩
    have hq0 : Q_tilde 0 p = cdm.affineMap 0 p := congrFun h0.2.2 p
    rw [hq0, NModeAffineCdm.affineMap_def]
    simp [cdm]
  · refine ⟨h1.1, h1.2.1, fun p ↦ ?_⟩
    have hq1 : Q_tilde 1 p = cdm.affineMap 1 p := congrFun h1.2.2 p
    rw [hq1, NModeAffineCdm.affineMap_def]
    simp [cdm]
  · refine ⟨h2.1, h2.2.1, fun p ↦ ?_⟩
    have hq2 : Q_tilde 2 p = cdm.affineMap 2 p := congrFun h2.2.2 p
    rw [hq2, NModeAffineCdm.affineMap_def]
    simp [cdm]
    ring
  · intro k
    have hk := hpart2 k
    rw [hσ_id k] at hk
    exact ⟨hinterval k, hk.1, hk.2⟩

/-- Concrete Theorem 2 error bound instantiated on `electrosurgeryP12`:
1. For any two distinct inputs `u₀, u₁ : ℝ` (including across non-affine mode boundaries), the
   closed-form affine interpolant `Q_tilde` obtained from `(u₀, P₁₂ u₀)` and `(u₁, P₁₂ u₁)` via
   `reconstructAffineMap` has operator norm `‖P_rec‖ ≤ 3`, satisfies the Lipschitz
   affine-interpolation error bound `dist (P₁₂ u) (Q_tilde u) ≤ dist (P₁₂ u_ref) (Q_tilde u_ref)
   + (3 + ‖P_rec‖) * dist u_ref u` for every `u, u_ref : ℝ`, and hence
   `dist (P₁₂ u) (Q_tilde u) ≤ 6 * min (dist u₀ u) (dist u₁ u)`.
2. For the 3-mode `approxNModeCdm` constructed on `electrosurgeryThreeModeCdm` in
   `electrosurgery_reconstruct_theorem1_instance`, any output `some y` has zero error against
   `electrosurgeryP12` inside the inner regions `⋃ k, innerApproxSetAt (ς k) 0 (S_in k)`. -/
theorem electrosurgery_theorem2_instance :
    (∀ {u₀ u₁ : ℝ} (hne : u₀ ≠ u₁),
      let u_s : Fin 1 → ℝ := fun _ ↦ u₁
      let v₀ : ℝ := electrosurgeryP12 u₀
      let w_s : Fin 1 → ℝ := fun _ ↦ electrosurgeryP12 u₁
      let hlin : LinearIndependent ℝ (fun j ↦ u_s j - u₀) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc j
        rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
          mul_eq_zero] at hc
        fin_cases j
        exact hc.resolve_right (sub_ne_zero.mpr hne.symm)
      let P_rec := reconstructAffineLinearPart (fun j ↦ u_s j - u₀) (fun j ↦ w_s j - v₀)
        hlin (Module.finrank_self ℝ)
      let Q_tilde := reconstructAffineMap u₀ v₀ u_s w_s hlin (Module.finrank_self ℝ)
      ‖P_rec‖ ≤ 3 ∧
        (∀ u u_ref : ℝ,
          dist (electrosurgeryP12 u) (Q_tilde u) ≤
            dist (electrosurgeryP12 u_ref) (Q_tilde u_ref) + (3 + ‖P_rec‖) * dist u_ref u) ∧
        (∀ u : ℝ,
          dist (electrosurgeryP12 u) (Q_tilde u) ≤ 6 * min (dist u₀ u) (dist u₁ u))) ∧
      (let ς : Fin 3 → ℝ := ![1 / 10, 1 / 2, 9 / 10]
       let u_c : Fin 3 → Fin 3 → ℝ :=
         ![![2 / 25, 9 / 100, 3 / 25],
           ![9 / 20, 21 / 40, 23 / 40],
           ![17 / 20, 22 / 25, 23 / 25]]
       let S_in : Fin 3 → Finset ℝ := fun k ↦ {u_c k 0, u_c k 1, u_c k 2}
       let S_out : Finset ℝ := {-1 / 10, 1 / 4, 3 / 4, 11 / 10}
       let Q_mode : Fin 3 → (ℝ → ℝ) := ![fun p ↦ 1 / 4 + 3 * p, fun _ ↦ 1, fun p ↦ 5 / 2 - 2 * p]
       ∀ u y : ℝ, u ∈ ⋃ k : Fin 3, innerApproxSetAt (ς k) 0 (S_in k) →
         approxNModeCdm 3 (fun k ↦ innerApproxSetAt (ς k) 0 (S_in k))
           (fun k ↦ outerApproxSetAt (ς k) 0 S_out) Q_mode u = some y →
         dist (electrosurgeryP12 u) y = 0) := by
  constructor
  · intro u₀ u₁ hne u_s v₀ w_s hlin P_rec Q_tilde
    have hdiff_ne : u₁ - u₀ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hP_col : P_rec (u₁ - u₀) = electrosurgeryP12 u₁ - electrosurgeryP12 u₀ :=
      reconstructAffineLinearPart_apply_col (fun j ↦ u_s j - u₀) (fun j ↦ w_s j - v₀)
        hlin (Module.finrank_self ℝ) 0
    have hP_eq : ∀ z : ℝ, P_rec z = P_rec 1 * z := fun z ↦ by
      have hz := P_rec.map_smul z (1 : ℝ)
      simpa [smul_eq_mul, mul_comm] using hz
    have hP1 : P_rec 1 = (electrosurgeryP12 u₁ - electrosurgeryP12 u₀) / (u₁ - u₀) := by
      have hmul : P_rec (u₁ - u₀) = P_rec 1 * (u₁ - u₀) := hP_eq (u₁ - u₀)
      rw [hP_col] at hmul
      exact eq_div_of_mul_eq hdiff_ne hmul.symm
    have hp12_lip :
        |electrosurgeryP12 u₁ - electrosurgeryP12 u₀| ≤ 3 * |u₁ - u₀| := by
      simpa [Real.dist_eq] using
        (lipschitzWith_iff_dist_le_mul.mp electrosurgeryP12_lipschitzWith) u₁ u₀
    have hP_norm_eq : ‖P_rec‖ = |P_rec 1| := by
      refine ContinuousLinearMap.opNorm_eq_of_bounds (abs_nonneg _)
        (fun z ↦ ?_) (fun N hN hbound ↦ ?_)
      · rw [hP_eq z, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      · simpa [Real.norm_eq_abs] using hbound 1
    have hP_le : ‖P_rec‖ ≤ 3 := by
      rw [hP_norm_eq, hP1, abs_div]
      exact (div_le_iff₀ (abs_pos.mpr hdiff_ne)).mpr hp12_lip
    have hQ_diff : ∀ a b : ℝ, dist (Q_tilde a) (Q_tilde b) ≤ ‖P_rec‖ * dist a b := by
      intro a b
      have hsub : Q_tilde a - Q_tilde b = P_rec (a - b) := by
        dsimp [Q_tilde]
        rw [reconstructAffineMap_def, reconstructAffineMap_def]
        dsimp only
        rw [reconstructAffineOffset_apply, map_sub]
        change (v₀ - P_rec u₀ + P_rec a) - (v₀ - P_rec u₀ + P_rec b) = P_rec a - P_rec b
        ring
      rw [dist_eq_norm, dist_eq_norm, hsub]
      exact P_rec.le_opNorm (a - b)
    have hmain : ∀ u u_ref : ℝ,
        dist (electrosurgeryP12 u) (Q_tilde u) ≤
          dist (electrosurgeryP12 u_ref) (Q_tilde u_ref) + (3 + ‖P_rec‖) * dist u_ref u := by
      intro u u_ref
      have hlip_u : dist (electrosurgeryP12 u) (electrosurgeryP12 u_ref) ≤ 3 * dist u_ref u := by
        rw [dist_comm u_ref u]
        simpa using
          (lipschitzWith_iff_dist_le_mul.mp electrosurgeryP12_lipschitzWith) u u_ref
      have h1 :
          dist (electrosurgeryP12 u) (Q_tilde u) ≤
            dist (electrosurgeryP12 u) (electrosurgeryP12 u_ref) +
              dist (electrosurgeryP12 u_ref) (Q_tilde u_ref) +
              dist (Q_tilde u_ref) (Q_tilde u) := by
        calc
          dist (electrosurgeryP12 u) (Q_tilde u)
            ≤ dist (electrosurgeryP12 u) (Q_tilde u_ref) + dist (Q_tilde u_ref) (Q_tilde u) :=
              dist_triangle _ _ _
          _ ≤ (dist (electrosurgeryP12 u) (electrosurgeryP12 u_ref) +
                dist (electrosurgeryP12 u_ref) (Q_tilde u_ref)) +
                dist (Q_tilde u_ref) (Q_tilde u) := by
              gcongr
              exact dist_triangle _ _ _
      have h2 := hQ_diff u_ref u
      linarith
    refine ⟨hP_le, hmain, fun u ↦ ?_⟩
    have h0 : dist (electrosurgeryP12 u₀) (Q_tilde u₀) = 0 := by
      have ha : Q_tilde u₀ = electrosurgeryP12 u₀ := by
        dsimp [Q_tilde, v₀]
        exact reconstructAffineMap_anchor u₀ (electrosurgeryP12 u₀) u_s w_s hlin
          (Module.finrank_self ℝ)
      rw [ha, dist_self]
    have h1 : dist (electrosurgeryP12 u₁) (Q_tilde u₁) = 0 := by
      have hs : Q_tilde u₁ = electrosurgeryP12 u₁ := by
        dsimp [Q_tilde, w_s]
        exact reconstructAffineMap_sample u₀ (electrosurgeryP12 u₀) u_s w_s hlin
          (Module.finrank_self ℝ) 0
      rw [hs, dist_self]
    have hb0 : dist (electrosurgeryP12 u) (Q_tilde u) ≤ 6 * dist u₀ u := by
      have hm := hmain u u₀
      rw [h0, zero_add] at hm
      have hmul : (3 + ‖P_rec‖) * dist u₀ u ≤ 6 * dist u₀ u :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      exact hm.trans hmul
    have hb1 : dist (electrosurgeryP12 u) (Q_tilde u) ≤ 6 * dist u₁ u := by
      have hm := hmain u u₁
      rw [h1, zero_add] at hm
      have hmul : (3 + ‖P_rec‖) * dist u₁ u ≤ 6 * dist u₁ u :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      exact hm.trans hmul
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact le_min hb0 hb1
  · intro ς u_c S_in S_out Q_mode u y hu_in happrox
    obtain ⟨_, _, _, _, hreg, _⟩ :=
      electrosurgery_reconstruct_theorem1_instance 1 one_pos id
    have hQ_eq : ∀ k : Fin 3, Q_mode k = electrosurgeryThreeModeCdm.affineMap k := by
      intro k
      ext p
      rw [NModeAffineCdm.affineMap_def, electrosurgeryThreeModeCdm_offset,
        electrosurgeryThreeModeCdm_linearPart]
      fin_cases k <;> simp [Q_mode]; ring
    have happrox' :
        approxNModeCdm 3 (fun k ↦ innerApproxSetAt (ς k) 0 (S_in k))
          (fun k ↦ outerApproxSetAt (ς k) 0 S_out)
          (fun k ↦ electrosurgeryThreeModeCdm.affineMap k) u = some y := by
      simpa [funext hQ_eq] using happrox
    obtain ⟨k, hk⟩ := mem_iUnion.mp hu_in
    have hdisj_in : Pairwise (Disjoint on fun i : Fin 3 ↦ innerApproxSetAt (ς i) 0 (S_in i)) := by
      intro i j hij
      exact (electrosurgeryThreeModeCdm.pairwise_disjoint hij).mono (hreg i).2.1 (hreg j).2.1
    have hsub_k : innerApproxSetAt (ς k) 0 (S_in k) ⊆ outerApproxSetAt (ς k) 0 S_out :=
      (hreg k).2.1.trans (hreg k).2.2
    rw [approxNModeCdm_of_mem_inner (fun i ↦ electrosurgeryThreeModeCdm.affineMap i)
      hsub_k hdisj_in hk] at happrox'
    have hy_eq : electrosurgeryThreeModeCdm.affineMap k u = y := Option.some.inj happrox'
    have hu_reg : u ∈ electrosurgeryThreeModeCdm.region k := (hreg k).2.1 hk
    rw [← hy_eq, electrosurgeryThreeModeCdm_affineMap_eq_p12 hu_reg, dist_self]

/-- Joint non-vacuous instantiation of `lipCdm_approx_error_bound` on the infinite-dimensional
Hilbert state space `ElectrosurgeryState` and the globally `3`-Lipschitz CDM `electrosurgeryP12`
across the three mode clusters (`N = 3`, `m = 1`). -/
theorem electrosurgery_lipCdm_approx_error_bound_instance (ε : ℝ) (hε : 0 < ε)
    (drift : ElectrosurgeryState → ElectrosurgeryState) :
    let sys := electrosurgeryReducedDynamics ε hε drift
    let hg := electrosurgeryReducedDynamics_isLeftInvertible ε hε drift
    let ς : Fin 3 → ℝ := ![1 / 10, 1 / 2, 9 / 10]
    let u_c : Fin 3 → Fin 3 → ℝ :=
      ![![2 / 25, 9 / 100, 3 / 25],
        ![9 / 20, 21 / 40, 23 / 40],
        ![17 / 20, 22 / 25, 23 / 25]]
    let S_in : Fin 3 → Finset ℝ := fun k ↦ {u_c k 0, u_c k 1, u_c k 2}
    let S_out : Finset ℝ := {-1 / 10, 1 / 4, 3 / 4, 11 / 10}
    let U_inner : Fin 3 → Set ℝ := fun k ↦ innerApproxSetAt (ς k) 0 (S_in k)
    let U_outer : Fin 3 → Set ℝ := fun k ↦ outerApproxSetAt (ς k) 0 S_out
    let u₀ : Fin 3 → ℝ := fun k ↦ u_c k 0
    let u_s : Fin 3 → Fin 1 → ℝ := fun k _ ↦ u_c k 2
    let x₀ : Fin 3 → ElectrosurgeryState :=
      fun k ↦ WithLp.toLp 2 ((u₀ k) • heatSourceProfile ε hε, u₀ k)
    let x_s : Fin 3 → Fin 1 → ElectrosurgeryState :=
      fun k j ↦ WithLp.toLp 2 ((u_s k j) • heatSourceProfile ε hε, u_s k j)
    let v_dot₀ : Fin 3 → ElectrosurgeryState :=
      fun k ↦ sys.degradedVel 1 electrosurgeryP12 (x₀ k) (u₀ k)
    let v_dot_s : Fin 3 → Fin 1 → ElectrosurgeryState :=
      fun k j ↦ sys.degradedVel 1 electrosurgeryP12 (x_s k j) (u_s k j)
    let haff : ∀ k : Fin 3, AffineIndependent ℝ (Fin.cons (u₀ k) (u_s k)) := fun k ↦ by
      rw [affineIndependent_cons_iff_linearIndependent_sub, Fintype.linearIndependent_iff]
      intro c hc i
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
        mul_eq_zero] at hc
      have hne : u_c k 2 - u_c k 0 ≠ 0 := by
        fin_cases k <;> simp [u_c] <;> norm_num
      fin_cases i
      exact hc.resolve_right hne
    let hlin : ∀ k : Fin 3, LinearIndependent ℝ (fun j ↦ u_s k j - u₀ k) :=
      fun k ↦ (affineIndependent_cons_iff_linearIndependent_sub (u₀ k) (u_s k)).mp (haff k)
    let v₀ : Fin 3 → ℝ :=
      fun k ↦ leftInverseOp sys.controlMap hg (x₀ k) (v_dot₀ k - sys.drift (x₀ k))
    let w_s : Fin 3 → Fin 1 → ℝ :=
      fun k j ↦ leftInverseOp sys.controlMap hg (x_s k j) (v_dot_s k j - sys.drift (x_s k j))
    let P_rec : Fin 3 → (ℝ →L[ℝ] ℝ) :=
      fun k ↦ reconstructAffineLinearPart (fun j ↦ u_s k j - u₀ k) (fun j ↦ w_s k j - v₀ k)
        (hlin k) (Module.finrank_self ℝ)
    let Q_tilde : Fin 3 → (ℝ → ℝ) :=
      fun k ↦ reconstructAffineMap (u₀ k) (v₀ k) (u_s k) (w_s k) (hlin k) (Module.finrank_self ℝ)
    let hS : ∀ k : Fin 3, (S_in k).Nonempty := fun k ↦ ⟨u_c k 0, by simp [S_in]⟩
    (∀ k : Fin 3,
      ‖electrosurgeryP12 (u₀ k) - Q_tilde k (u₀ k)‖ = 0 ∧
        ∀ j : Fin 1, ‖electrosurgeryP12 (u_s k j) - Q_tilde k (u_s k j)‖ = 0) ∧
    (∀ k : Fin 3, ∀ u ∈ U_inner k,
      approxNModeCdm 3 U_inner U_outer Q_tilde u = some (Q_tilde k u) ∧
        ‖electrosurgeryP12 u - Q_tilde k u‖ ≤
          lipCdmErrorBound electrosurgeryP12 (Q_tilde k) (3 : NNReal) ‖P_rec k‖
            (S_in k) (hS k) u) := by
  intro sys hg ς u_c S_in S_out U_inner U_outer u₀ u_s x₀ x_s v_dot₀ v_dot_s haff hlin v₀ w_s
    P_rec Q_tilde hS
  obtain ⟨_, _, _, _, hreg, _⟩ := electrosurgery_reconstruct_theorem1_instance ε hε drift
  have hsub : ∀ k : Fin 3, U_inner k ⊆ U_outer k := fun k ↦ (hreg k).2.1.trans (hreg k).2.2
  have hdisj : Pairwise (Disjoint on U_inner) := fun i j hij ↦
    (electrosurgeryThreeModeCdm.pairwise_disjoint hij).mono (hreg i).2.1 (hreg j).2.1
  exact lipCdm_approx_error_bound sys hg (Module.finrank_self ℝ) electrosurgeryP12_lipschitzWith
    hsub hdisj (fun _ ↦ rfl) (fun _ _ ↦ rfl) haff S_in hS

end ThreeModeInstantiation

/-! ### Section IV literal interval erratum (`root.tex:1148`) -/

section Section4Erratum

/-- Erratum to Section IV (`root.tex:1148`): the literal regions
`Ucheck₁ = [0, 0.25]`, `Ucheck₂ = [0.5, 0.75]`, and `Ucheck₃ = [0.75, 1]` share the point `0.75`
(failing `Pairwise Disjoint` and preventing `NModeAffineCdm ℝ 3` instantiation) and their mode
graphs meet at `(0.75, 1)` with distance `0`. -/
theorem section4_touching_intervals_erratum :
    let R : Fin 3 → Set ℝ := ![Icc (0 : ℝ) (1 / 4), Icc (1 / 2) (3 / 4), Icc (3 / 4) 1]
    let G₁ : Set (ℝ × ℝ) := Set.image (fun p : ℝ ↦ (p, (1 : ℝ))) (R 1)
    let G₂ : Set (ℝ × ℝ) := Set.image (fun p : ℝ ↦ (p, 5 / 2 - 2 * p)) (R 2)
    (3 / 4 : ℝ) ∈ R 1 ∩ R 2 ∧
      ¬ Pairwise (Disjoint on R) ∧
      (¬ ∃ cdm : NModeAffineCdm ℝ 3, cdm.region = R) ∧
      ((3 / 4 : ℝ), (1 : ℝ)) ∈ G₁ ∩ G₂ ∧
      ∀ δ : ℝ, 0 < δ → ¬ (∀ a ∈ G₁, ∀ b ∈ G₂, δ ≤ dist a b) := by
  intro R G₁ G₂
  have hmem1 : (3 / 4 : ℝ) ∈ R 1 := by simp [R]; norm_num
  have hmem2 : (3 / 4 : ℝ) ∈ R 2 := by simp [R]; norm_num
  have hnot_disj : ¬ Pairwise (Disjoint on R) := by
    intro hdisj
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    exact (hdisj h12).notMem_of_mem_left hmem1 hmem2
  have hno_cdm : ¬ ∃ cdm : NModeAffineCdm ℝ 3, cdm.region = R := by
    rintro ⟨cdm, hcdm⟩
    have hpw := cdm.pairwise_disjoint
    rw [hcdm] at hpw
    exact hnot_disj hpw
  have hg1 : ((3 / 4 : ℝ), (1 : ℝ)) ∈ G₁ := ⟨3 / 4, hmem1, rfl⟩
  have hg2 : ((3 / 4 : ℝ), (1 : ℝ)) ∈ G₂ := ⟨3 / 4, hmem2, by norm_num⟩
  refine ⟨⟨hmem1, hmem2⟩, hnot_disj, hno_cdm, ⟨hg1, hg2⟩, fun δ hδ hsep ↦ ?_⟩
  have h0 := hsep ((3 / 4 : ℝ), (1 : ℝ)) hg1 ((3 / 4 : ℝ), (1 : ℝ)) hg2
  rw [dist_self] at h0
  linarith

end Section4Erratum

end Papers.arxiv_2310_15132
