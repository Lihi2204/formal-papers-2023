module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johan Ulander, "Boundary-preserving Lamperti-splitting schemes for some stochastic differential
equations", arXiv:2308.04075 (v2), https://arxiv.org/abs/2308.04075. Original paper copyright
(c) 2023 Johan Ulander, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
public import PaperLib.Probability.ParabolicSPDE.MartingaleBDG
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.BrownianMotion.UsualFiltration

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Stochastic Analysis Bounds for Lamperti-Splitting Schemes

This module establishes the stochastic analysis estimates supporting the strong $L^p(\Omega)$ and
almost-sure convergence analysis of the boundary-preserving Lamperti-splitting schemes in
Johan Ulander, *Boundary-preserving Lamperti-splitting schemes for some stochastic differential
equations* (`arXiv:2308.04075v2`):

1. **Uniform time grids (`gridStep`, `gridTime`, `gridFloor`)**: partition `[0, T]` into `M`
   subintervals of length `Δt = T / M`, with left-endpoint grid floor `ℓ(s) = t_k` on
   `[t_k, t_{k+1})`.
2. **Continuous-time BDG $L^p$ inequalities (`p ≥ 1`) for Brownian Itô integrals**: lifts a.s.
   continuous Brownian Itô integrals and their quadratic variations to `ℱ.ambientNullAugmentation P`
   and derives `L^p` running-supremum and terminal bounds under uniform integrand bounds.
3. **Piecewise-grid stochastic Fubini and BDG estimates**: defines `gridTailWeight`, identifies
   `∑ k < m, ∫_{(t_k, t_{k+1}]} (I(H)_s - I(H)_{t_k}) ds` as a single Itô integral with
   `m`-independent integrand `gridTailWeight T M r * H r ω`, and proves both the running-supremum
   and fixed-`T` `L^p` bounds.
4. **All-order real $L^p$ moments of the Brownian running maximum**: `brownianSupMomentConst`,
   `integrable_sSup_abs_brownian_rpow`, and `integral_sSup_abs_brownian_rpow_le` for all `p ≥ 1`.
5. **Kloeden–Neuenkirch $L^p$-to-almost-sure pathwise convergence lemma**:
   `exists_ae_bound_of_lp_rate`.

## Main declarations

* `Papers.arxiv_2308_04075.gridStep`, `gridTime`, `gridFloor`, `gridTailWeight`,
  `brownianSupMomentConst`.
* `Papers.arxiv_2308_04075.lintegral_enorm_sSup_itoIntegral_rpow_le_bdg`,
  `integrable_sSup_itoIntegral_rpow_of_bdd`, `integral_sSup_itoIntegral_rpow_le_bdg`,
  `integrable_abs_itoIntegral_rpow_of_bdd`, `integral_abs_itoIntegral_rpow_le_bdg`.
* `Papers.arxiv_2308_04075.sum_integral_Ioc_itoIntegral_sub_ae_eq`,
  `integrable_finset_sup_sum_stochDoubleInt_rpow`,
  `integral_finset_sup_sum_stochDoubleInt_rpow_le`,
  `integral_Ioc_sub_gridFloor_eq_sum`, `integral_Ioc_itoIntegral_sub_gridFloor_ae_eq`,
  `integrable_abs_doubleInt_gridFloor_rpow`, `integral_abs_doubleInt_gridFloor_rpow_le`.
* `Papers.arxiv_2308_04075.integrable_sSup_abs_brownian_rpow`,
  `integral_sSup_abs_brownian_rpow_le`.
* `Papers.arxiv_2308_04075.exists_ae_bound_of_lp_rate`.

## Source correspondence

* `arXiv:2308.04075`
  `Boundary-preserving_Lamperti-Splitting_for_some_Stochastic_Differential_Equations.tex`:
  Section 3–4 time grid and Kloeden–Neuenkirch step, and Appendix A Lemma 1.

## Formalization Notes

In Appendix A Lemma 1, the final display writes `L_H` to the first power
rather than `L_H ^ p`; here we prove the sharp bound with `L ^ p`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_04075

/-! ### Section 1: Uniform Time Grid Definitions and API -/

section UniformGrid

/-- Uniform grid step size `Δt = T / M`. -/
def gridStep (T : ℝ≥0) (M : ℕ) : ℝ≥0 := T / M

/-- Definitional unfolding of `gridStep`. -/
theorem gridStep_def (T : ℝ≥0) (M : ℕ) : gridStep T M = T / M := rfl

/-- Positivity of `gridStep T M` when `0 < T` and `0 < M`. -/
theorem gridStep_pos {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M) : 0 < gridStep T M :=
  div_pos hT (Nat.cast_pos.mpr hM)

/-- Uniform grid time node `t_m = m * (T / M)`. -/
def gridTime (T : ℝ≥0) (M m : ℕ) : ℝ≥0 := (m : ℝ≥0) * gridStep T M

/-- Definitional unfolding of `gridTime`. -/
theorem gridTime_def (T : ℝ≥0) (M m : ℕ) : gridTime T M m = (m : ℝ≥0) * gridStep T M := rfl

/-- The initial grid time node `t_0` is `0`. -/
@[simp] theorem gridTime_zero (T : ℝ≥0) (M : ℕ) : gridTime T M 0 = 0 := by
  simp [gridTime_def]

/-- For `M > 0`, the terminal grid time node `t_M` equals `T`. -/
theorem gridTime_eq_T {T : ℝ≥0} {M : ℕ} (hM : 0 < M) : gridTime T M M = T := by
  rw [gridTime_def, gridStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')]

/-- Monotonicity of `m ↦ gridTime T M m`. -/
theorem gridTime_mono (T : ℝ≥0) (M : ℕ) : Monotone (gridTime T M) :=
  fun _ _ hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le

/-- Every grid node `t_m` with `m ≤ M` satisfies `t_m ≤ T`. -/
theorem gridTime_le_T {T : ℝ≥0} {M m : ℕ} (hm : m ≤ M) : gridTime T M m ≤ T := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · obtain rfl := Nat.le_zero.mp hm; simp
  · exact (gridTime_mono T M hm).trans_eq (gridTime_eq_T hM)

/-- Successor formula `t_{k+1} = t_k + Δt`. -/
theorem gridTime_succ (T : ℝ≥0) (M k : ℕ) :
    gridTime T M (k + 1) = gridTime T M k + gridStep T M := by
  simp [gridTime_def, Nat.cast_add, add_mul]

/-- Real-valued difference `(t_{k+1} : ℝ) - (t_k : ℝ)` equals `(gridStep T M : ℝ)`. -/
theorem gridTime_succ_sub_coe (T : ℝ≥0) (M k : ℕ) :
    (gridTime T M (k + 1) : ℝ) - (gridTime T M k : ℝ) = (gridStep T M : ℝ) := by
  simp [gridTime_succ]

/-- Left grid endpoint `ℓ(s) = t_k` on `[t_k, t_{k+1})` (`0 ≤ k < M`), clamping `s ≥ T` to
`t_{M-1}`. -/
def gridFloor (T : ℝ≥0) (M : ℕ) (s : ℝ≥0) : ℝ≥0 :=
  gridTime T M (min (M - 1) ⌊(s : ℝ) / (gridStep T M : ℝ)⌋₊)

/-- Definitional unfolding of `gridFloor`. -/
theorem gridFloor_def (T : ℝ≥0) (M : ℕ) (s : ℝ≥0) :
    gridFloor T M s = gridTime T M (min (M - 1) ⌊(s : ℝ) / (gridStep T M : ℝ)⌋₊) := rfl

/-- On `[t_k, t_{k+1})` with `k < M` and `T > 0`, `gridFloor T M s` equals `gridTime T M k`. -/
theorem gridFloor_eq_gridTime {T : ℝ≥0} {M k : ℕ} (hT : 0 < T) (hk : k < M) {s : ℝ≥0}
    (hs : s ∈ Ico (gridTime T M k) (gridTime T M (k + 1))) :
    gridFloor T M s = gridTime T M k := by
  have hstep : 0 < (gridStep T M : ℝ) := NNReal.coe_pos.mpr (gridStep_pos hT (Nat.zero_lt_of_lt hk))
  have hlo : (k : ℝ) ≤ (s : ℝ) / (gridStep T M : ℝ) := by
    rw [le_div_iff₀ hstep]; simpa [gridTime_def] using NNReal.coe_le_coe.mpr hs.1
  have hhi : (s : ℝ) / (gridStep T M : ℝ) < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hstep]
    simpa [gridTime_def, Nat.cast_add, Nat.cast_one] using NNReal.coe_lt_coe.mpr hs.2
  have hfl : ⌊(s : ℝ) / (gridStep T M : ℝ)⌋₊ = k :=
    (Nat.floor_eq_iff (div_nonneg s.coe_nonneg hstep.le)).mpr ⟨hlo, hhi⟩
  rw [gridFloor_def, hfl, min_eq_right (Nat.le_sub_one_of_lt hk)]

/-- Pointwise bound `gridFloor T M s ≤ s`. -/
theorem gridFloor_le_self (T : ℝ≥0) (M : ℕ) (s : ℝ≥0) : gridFloor T M s ≤ s := by
  by_cases hstep : gridStep T M = 0
  · simp [gridFloor_def, gridTime_def, hstep]
  · have hpos : 0 < (gridStep T M : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hstep)
    rw [← NNReal.coe_le_coe, gridFloor_def, gridTime_def, NNReal.coe_mul, NNReal.coe_natCast]
    have h1 : ((min (M - 1) ⌊(s : ℝ) / (gridStep T M : ℝ)⌋₊ : ℕ) : ℝ) ≤
        (⌊(s : ℝ) / (gridStep T M : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    have h2 : (⌊(s : ℝ) / (gridStep T M : ℝ)⌋₊ : ℝ) ≤ (s : ℝ) / (gridStep T M : ℝ) :=
      Nat.floor_le (div_nonneg s.coe_nonneg hpos.le)
    exact (mul_le_mul_of_nonneg_right (h1.trans h2) hpos.le).trans_eq
      (div_mul_cancel₀ _ hpos.ne')

/-- Distinct grid subintervals `Ioc (t_i) (t_{i+1})` and `Ioc (t_j) (t_{j+1})` are disjoint. -/
theorem disjoint_Ioc_gridTime {T : ℝ≥0} {M i j : ℕ} (hij : i ≠ j) :
    Disjoint (Ioc (gridTime T M i) (gridTime T M (i + 1)))
      (Ioc (gridTime T M j) (gridTime T M (j + 1))) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (hij.lt_or_gt.resolve_left hlt)).symm
  exact Set.disjoint_left.mpr fun _ h1 h2 ↦
    h2.1.not_ge (h1.2.trans (gridTime_mono T M (Nat.succ_le_of_lt hlt)))

/-- Union of the first `m` grid subintervals `Ioc (t_k) (t_{k+1})` is `Ioc 0 (t_m)`. -/
theorem biUnion_Ioc_gridTime (T : ℝ≥0) (M m : ℕ) :
    (⋃ k ∈ Finset.range m, Ioc (gridTime T M k) (gridTime T M (k + 1))) =
      Ioc 0 (gridTime T M m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, ih, Set.union_comm,
      Ioc_union_Ioc_eq_Ioc zero_le (gridTime_mono T M (Nat.le_succ m))]

end UniformGrid

/-! ### Section 2: Continuous-Time BDG $L^p$ Inequality for Brownian Itô Integrals -/

section ItoBDG

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W H : ℝ≥0 → Ω → ℝ}

private lemma martingale_ambientNullAugmentation [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ P) : Martingale X (ℱ.ambientNullAugmentation P) P := by
  have hle := ℱ.le_ambientNullAugmentation P
  refine ⟨fun t ↦ (hX.stronglyAdapted t).mono (hle t), fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((ℱ.ambientNullAugmentation P).le s)
    (hX.integrable t) (fun _ _ _ ↦ (hX.integrable s).integrableOn) ?_
    ((hX.stronglyAdapted s).mono (hle s)).aestronglyMeasurable).symm
  intro E hE _
  obtain ⟨_, B, hB, hEB⟩ := (ℱ.measurableSet_ambientNullAugmentation_iff P s E).mp hE
  rw [setIntegral_congr_set hEB, setIntegral_congr_set hEB]
  exact hX.setIntegral_eq hst hB

private lemma exists_continuous_itoIntegral_and_quadVar
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) :
    let 𝒢 := ℱ.ambientNullAugmentation P
    ∃ M' A' : ℝ≥0 → Ω → ℝ,
      Martingale M' 𝒢 P ∧ (∀ ω, Continuous (fun t ↦ M' t ω)) ∧ (∀ ω, M' 0 ω = 0) ∧
      StronglyAdapted 𝒢 A' ∧ (∀ ω, Continuous (fun t ↦ A' t ω)) ∧
      (∀ ω, Monotone (fun t ↦ A' t ω)) ∧ (∀ ω, A' 0 ω = 0) ∧
      Martingale (fun t ω ↦ M' t ω ^ 2 - A' t ω) 𝒢 P ∧
      ∀ᵐ ω ∂P, (∀ t, M' t ω = hW.itoIntegral H t ω) ∧ (∀ t, A' t ω = itoQuadVar H t ω) := by
  intro 𝒢
  have hP : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M := hW.itoIntegral H
  let A := itoQuadVar H
  have hgood : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω) ∧ M 0 ω = 0 ∧
      Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω) := by
    filter_upwards [hW.ae_continuous_itoIntegral hc hH, hW.itoIntegral_zero_ae_eq hc hH,
      ae_continuous_itoQuadVar hH.locallyBrownianIntegrable,
      ae_monotone_itoQuadVar hH.locallyBrownianIntegrable] with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hgood
  let G : Set Ω := Nᶜ
  have hG_mem : ∀ᵐ ω ∂P, ω ∈ G := compl_mem_ae_iff.mpr hN_null
  have hG_meas : ∀ t : ℝ≥0, MeasurableSet[𝒢 t] G := fun t ↦
    (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null).compl
  let M' : ℝ≥0 → Ω → ℝ := fun t ω ↦ G.indicator (M t) ω
  let A' : ℝ≥0 → Ω → ℝ := fun t ω ↦ G.indicator (A t) ω
  have hM_mart := hW.martingale_itoIntegral hc hH
  have hA_sa : StronglyAdapted ℱ A :=
    (isStronglyPredictable_itoQuadVar hH.isStronglyPredictable).stronglyAdapted
  have hM'_sa : StronglyAdapted 𝒢 M' := fun t ↦
    ((hM_mart.stronglyAdapted t).mono (ℱ.le_ambientNullAugmentation P t)).indicator (hG_meas t)
  have hA'_sa : StronglyAdapted 𝒢 A' := fun t ↦
    ((hA_sa t).mono (ℱ.le_ambientNullAugmentation P t)).indicator (hG_meas t)
  have hM_ae (t : ℝ≥0) : M t =ᵐ[P] M' t := hG_mem.mono fun _ hω ↦ (indicator_of_mem hω _).symm
  have hA_ae (t : ℝ≥0) : A t =ᵐ[P] A' t := hG_mem.mono fun _ hω ↦ (indicator_of_mem hω _).symm
  have hQV'_mart : Martingale (fun t ω ↦ M' t ω ^ 2 - A' t ω) 𝒢 P := by
    refine (martingale_ambientNullAugmentation
      (hW.martingale_sq_itoIntegral_sub_itoQuadVar hc hH)).congr
      (fun t ↦ ((hM'_sa t).pow 2).sub (hA'_sa t)) fun t ↦ ?_
    filter_upwards [hM_ae t, hA_ae t] with ω hm ha
    dsimp only [M, A] at hm ha
    rw [hm, ha]
  have hM'_cont (ω : Ω) : Continuous (fun t ↦ M' t ω) := by
    by_cases hω : ω ∈ G
    · simpa only [M', indicator_of_mem hω] using not_not.mp fun h ↦ hω (hN_sub fun hg ↦ h hg.1)
    · simpa only [M', indicator_of_notMem hω] using continuous_const
  have hM'0 (ω : Ω) : M' 0 ω = 0 := by
    by_cases hω : ω ∈ G
    · simpa only [M', indicator_of_mem hω] using not_not.mp fun h ↦ hω (hN_sub fun hg ↦ h hg.2.1)
    · simp only [M', indicator_of_notMem hω]
  have hA'_cont (ω : Ω) : Continuous (fun t ↦ A' t ω) := by
    by_cases hω : ω ∈ G
    · simpa only [A', indicator_of_mem hω] using not_not.mp fun h ↦ hω (hN_sub fun hg ↦ h hg.2.2.1)
    · simpa only [A', indicator_of_notMem hω] using continuous_const
  have hA'_mono (ω : Ω) : Monotone (fun t ↦ A' t ω) := by
    by_cases hω : ω ∈ G
    · simpa only [A', indicator_of_mem hω] using not_not.mp fun h ↦ hω (hN_sub fun hg ↦ h hg.2.2.2)
    · simpa only [A', indicator_of_notMem hω] using monotone_const
  have hA'0 (ω : Ω) : A' 0 ω = 0 := by
    by_cases hω : ω ∈ G
    · simp only [A', indicator_of_mem hω, A, itoQuadVar_zero_time]
    · simp only [A', indicator_of_notMem hω]
  exact ⟨M', A', (martingale_ambientNullAugmentation hM_mart).congr hM'_sa hM_ae,
    hM'_cont, hM'0, hA'_sa, hA'_cont, hA'_mono, hA'0, hQV'_mart,
    hG_mem.mono fun _ hω ↦ ⟨fun _ ↦ indicator_of_mem hω _, fun _ ↦ indicator_of_mem hω _⟩⟩

private lemma aestronglyMeasurable_sSup_itoIntegral
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T)) P := by
  obtain ⟨M', _, hM'_mart, hM'_cont, hM'0, _, _, _, _, _, hae⟩ :=
    exists_continuous_itoIntegral_and_quadVar hW hc hH
  have hM'_meas : ∀ t, Measurable (M' t) := fun t ↦
    ((hM'_mart.stronglyAdapted t).mono ((ℱ.ambientNullAugmentation P).le t)).measurable
  refine (measurable_incrementRunningMaxAbs hM'_meas hM'_cont 0 T).aestronglyMeasurable.congr
    (hae.mono fun ω hω ↦ ?_)
  simp only [incrementRunningMaxAbs_def, hM'0 ω, sub_zero, hω.1]

/-- **Continuous-time BDG upper `L^p` bound (`lintegral` form, `p > 0`)** for Brownian Itô
integrals. -/
theorem lintegral_enorm_sSup_itoIntegral_rpow_le_bdg
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T)‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) *
        ∫⁻ ω, ENNReal.ofReal (itoQuadVar H T ω) ^ (p / 2) ∂P := by
  have hP : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨M', A', hM'_mart, hM'_cont, hM'0, hA'_sa, hA'_cont, hA'_mono, hA'0, hQV'_mart, hae⟩ :=
    exists_continuous_itoIntegral_and_quadVar hW hc hH
  have hbdg := lintegral_enorm_sSup_rpow_le_of_martingale_quadVar hM'_mart hM'_cont hM'0
    hA'_sa hA'_cont hA'_mono hA'0 hQV'_mart T hp
  have hL : (fun ω ↦ ‖sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T)‖ₑ ^ p) =ᵐ[P]
      fun ω ↦ ‖sSup ((fun t ↦ |M' t ω|) '' Icc 0 T)‖ₑ ^ p :=
    hae.mono fun ω hω ↦ by simp only [hω.1]
  have hR : (fun ω ↦ ENNReal.ofReal (A' T ω) ^ (p / 2)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (itoQuadVar H T ω) ^ (p / 2) :=
    hae.mono fun ω hω ↦ by simp only [hω.2 T]
  rw [lintegral_congr_ae hL, ← lintegral_congr_ae hR]; exact hbdg

private lemma itoQuadVar_le_sq_mul_of_bdd {K : ℝ} (hK0 : 0 ≤ K) (hKb : ∀ t ω, |H t ω| ≤ K)
    (T : ℝ≥0) (ω : Ω) : itoQuadVar H T ω ≤ K ^ 2 * (T : ℝ) := by
  rw [itoQuadVar_apply]
  by_cases hi : IntegrableOn (fun s ↦ (H s ω) ^ 2) (Ioc 0 T) nnvolume
  · calc ∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc 0 T, K ^ 2 ∂nnvolume := setIntegral_mono_on hi
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc fun s _ ↦ sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hKb s ω)
      _ = K ^ 2 * (T : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, mul_comm]
  · rw [integral_undef hi]; exact mul_nonneg (sq_nonneg K) T.coe_nonneg

private lemma lintegral_enorm_sSup_itoIntegral_rpow_le_const
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {K : ℝ} (hK0 : 0 ≤ K) (hKb : ∀ t ω, |H t ω| ≤ K)
    (T : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ ω, ‖sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T)‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p * K ^ p * (T : ℝ) ^ (p / 2)) := by
  have hP : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_le (ω : Ω) : ENNReal.ofReal (itoQuadVar H T ω) ^ (p / 2) ≤
      ENNReal.ofReal (K ^ p * (T : ℝ) ^ (p / 2)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (itoQuadVar_nonneg H T ω) (half_pos hp_pos).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (itoQuadVar H T ω) ^ (p / 2)
        ≤ (K ^ 2 * (T : ℝ)) ^ (p / 2) := Real.rpow_le_rpow (itoQuadVar_nonneg H T ω)
          (itoQuadVar_le_sq_mul_of_bdd hK0 hKb T ω) (half_pos hp_pos).le
      _ = (K ^ 2) ^ (p / 2) * (T : ℝ) ^ (p / 2) := Real.mul_rpow (sq_nonneg K) T.coe_nonneg
      _ = K ^ p * (T : ℝ) ^ (p / 2) := by
          rw [← Real.rpow_natCast K 2, ← Real.rpow_mul hK0]; congr 2; push_cast; ring
  calc ∫⁻ ω, ‖sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T)‖ₑ ^ p ∂P
      ≤ ENNReal.ofReal (bdgConst p) * ∫⁻ ω, ENNReal.ofReal (itoQuadVar H T ω) ^ (p / 2) ∂P :=
        lintegral_enorm_sSup_itoIntegral_rpow_le_bdg hW hc hH T hp_pos
    _ ≤ ENNReal.ofReal (bdgConst p) *
          ∫⁻ _ : Ω, ENNReal.ofReal (K ^ p * (T : ℝ) ^ (p / 2)) ∂P := by
        gcongr with ω; exact hq_le ω
    _ = ENNReal.ofReal (bdgConst p * K ^ p * (T : ℝ) ^ (p / 2)) := by
        rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (bdgConst_nonneg p),
          mul_assoc]

/-- `L^1(P)` integrability of the `p`-th power (`p ≥ 1`) of the running supremum of a Brownian Itô
integral with uniformly bounded integrand. -/
theorem integrable_sSup_itoIntegral_rpow_of_bdd
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {K : ℝ} (hK0 : 0 ≤ K) (hKb : ∀ t ω, |H t ω| ≤ K)
    (T : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T) ^ p) P := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hasm := aestronglyMeasurable_sSup_itoIntegral hW hc hH T
  have hnn : ∀ ω, 0 ≤ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T) := fun ω ↦
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  refine ⟨((measurable_id.pow_const p).comp_aemeasurable hasm.aemeasurable).aestronglyMeasurable,
    ?_⟩
  change ∫⁻ ω, ‖sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T) ^ p‖ₑ ∂P < ⊤
  have heq : (fun ω ↦ ‖sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T) ^ p‖ₑ) =
      fun ω ↦ ‖sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T)‖ₑ ^ p := by
    ext ω; rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hnn ω) p), Real.eNorm_eq_ofReal (hnn ω),
      ENNReal.ofReal_rpow_of_nonneg (hnn ω) hp_pos.le]
  rw [heq]
  exact (lintegral_enorm_sSup_itoIntegral_rpow_le_const hW hc hH hK0 hKb T hp).trans_lt
    ENNReal.ofReal_lt_top

/-- **Continuous-time BDG `L^p` inequality (`p ≥ 1`) for the running supremum** of a Brownian Itô
integral with uniformly bounded integrand `|H| ≤ K`. -/
theorem integral_sSup_itoIntegral_rpow_le_bdg
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {K : ℝ} (hK0 : 0 ≤ K) (hKb : ∀ t ω, |H t ω| ≤ K)
    (T : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    ∫ ω, sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T) ^ p ∂P ≤
      bdgConst p * K ^ p * (T : ℝ) ^ (p / 2) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hint := integrable_sSup_itoIntegral_rpow_of_bdd hW hc hH hK0 hKb T hp
  have hnn : ∀ ω, 0 ≤ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T) := fun ω ↦
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have h_ofReal : ENNReal.ofReal
      (∫ ω, sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T) ^ p ∂P) =
      ∫⁻ ω, ‖sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T)‖ₑ ^ p ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦ Real.rpow_nonneg (hnn ω) p)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (hnn ω), ENNReal.ofReal_rpow_of_nonneg (hnn ω) hp_pos.le]
  have h_nn : 0 ≤ bdgConst p * K ^ p * (T : ℝ) ^ (p / 2) :=
    mul_nonneg (mul_nonneg (bdgConst_nonneg p) (Real.rpow_nonneg hK0 p))
      (Real.rpow_nonneg T.coe_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff h_nn, h_ofReal]
  exact lintegral_enorm_sSup_itoIntegral_rpow_le_const hW hc hH hK0 hKb T hp

/-- `L^1(P)` integrability of `|hW.itoIntegral H T| ^ p` (`p ≥ 1`) when `|H| ≤ K`. -/
theorem integrable_abs_itoIntegral_rpow_of_bdd
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {K : ℝ} (hK0 : 0 ≤ K) (hKb : ∀ t ω, |H t ω| ≤ K)
    (T : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |hW.itoIntegral H T ω| ^ p) P := by
  have hsm : StronglyMeasurable (fun ω ↦ |hW.itoIntegral H T ω| ^ p) :=
    ((continuous_abs.measurable.pow_const p).comp
      (((hW.martingale_itoIntegral hc hH).stronglyAdapted T).mono (ℱ.le T)).measurable
      ).stronglyMeasurable
  refine (integrable_sSup_itoIntegral_rpow_of_bdd hW hc hH hK0 hKb T hp).mono'
    hsm.aestronglyMeasurable ((hW.ae_continuous_itoIntegral hc hH).mono fun ω hcI ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  exact Real.rpow_le_rpow (abs_nonneg _)
    (le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨T, ⟨bot_le, le_rfl⟩, rfl⟩)
    (zero_lt_one.trans_le hp).le

/-- **Continuous-time BDG `L^p` inequality (`p ≥ 1`) at terminal time `T`** for a Brownian Itô
integral with uniformly bounded integrand `|H| ≤ K`. -/
theorem integral_abs_itoIntegral_rpow_le_bdg
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {K : ℝ} (hK0 : 0 ≤ K) (hKb : ∀ t ω, |H t ω| ≤ K)
    (T : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    ∫ ω, |hW.itoIntegral H T ω| ^ p ∂P ≤ bdgConst p * K ^ p * (T : ℝ) ^ (p / 2) := by
  have hle : (fun ω ↦ |hW.itoIntegral H T ω| ^ p) ≤ᵐ[P]
      fun ω ↦ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 T) ^ p :=
    (hW.ae_continuous_itoIntegral hc hH).mono fun ω hcI ↦ Real.rpow_le_rpow (abs_nonneg _)
      (le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨T, ⟨bot_le, le_rfl⟩, rfl⟩)
      (zero_lt_one.trans_le hp).le
  exact (integral_mono_ae (integrable_abs_itoIntegral_rpow_of_bdd hW hc hH hK0 hKb T hp)
    (integrable_sSup_itoIntegral_rpow_of_bdd hW hc hH hK0 hKb T hp) hle).trans
    (integral_sSup_itoIntegral_rpow_le_bdg hW hc hH hK0 hKb T hp)

end ItoBDG

/-! ### Section 3: Piecewise-Grid Stochastic Fubini and BDG Bounds -/

section GridStochasticFubini

/-- Piecewise linear Fubini weight `(t_{k+1} - r)` on each grid subinterval `(t_k, t_{k+1}]`
(`0 ≤ k < M`) and `0` elsewhere. -/
def gridTailWeight (T : ℝ≥0) (M : ℕ) (r : ℝ≥0) : ℝ :=
  ∑ k ∈ Finset.range M,
    if r ∈ Ioc (gridTime T M k) (gridTime T M (k + 1)) then
      (gridTime T M (k + 1) : ℝ) - (r : ℝ)
    else 0

/-- Definitional unfolding of `gridTailWeight`. -/
theorem gridTailWeight_def (T : ℝ≥0) (M : ℕ) (r : ℝ≥0) :
    gridTailWeight T M r = ∑ k ∈ Finset.range M,
      if r ∈ Ioc (gridTime T M k) (gridTime T M (k + 1)) then
        (gridTime T M (k + 1) : ℝ) - (r : ℝ)
      else 0 := rfl

/-- Nonnegativity of `gridTailWeight T M r`. -/
theorem gridTailWeight_nonneg (T : ℝ≥0) (M : ℕ) (r : ℝ≥0) : 0 ≤ gridTailWeight T M r := by
  rw [gridTailWeight_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs with hr
  · exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2)
  · exact le_rfl

/-- Upper bound `gridTailWeight T M r ≤ gridStep T M`. -/
theorem gridTailWeight_le_gridStep (T : ℝ≥0) (M : ℕ) (r : ℝ≥0) :
    gridTailWeight T M r ≤ (gridStep T M : ℝ) := by
  rw [gridTailWeight_def]
  by_cases hmem : ∃ k ∈ Finset.range M, r ∈ Ioc (gridTime T M k) (gridTime T M (k + 1))
  · obtain ⟨k, hk, hr⟩ := hmem
    have huniq : ∀ j ∈ Finset.range M, j ≠ k →
        (if r ∈ Ioc (gridTime T M j) (gridTime T M (j + 1)) then
          (gridTime T M (j + 1) : ℝ) - (r : ℝ)
        else 0) = 0 := fun j _ hj ↦ ite_eq_right fun hjr ↦
      (Set.disjoint_left.mp (disjoint_Ioc_gridTime hj)) hjr hr
    rw [Finset.sum_eq_single k huniq (fun hkc ↦ absurd hk hkc), ite_eq_left hr]
    exact (sub_le_sub_left (NNReal.coe_le_coe.mpr hr.1.le) _).trans_eq
      (gridTime_succ_sub_coe T M k)
  · push Not at hmem
    rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right (hmem k hk)]
    exact (gridStep T M).coe_nonneg

/-- Absolute value bound `|gridTailWeight T M r| ≤ gridStep T M`. -/
theorem abs_gridTailWeight_le_gridStep (T : ℝ≥0) (M : ℕ) (r : ℝ≥0) :
    |gridTailWeight T M r| ≤ (gridStep T M : ℝ) := by
  rw [abs_of_nonneg (gridTailWeight_nonneg T M r)]
  exact gridTailWeight_le_gridStep T M r

private lemma measurable_gridTailWeight (T : ℝ≥0) (M : ℕ) : Measurable (gridTailWeight T M) := by
  rw [show gridTailWeight T M = fun r ↦ ∑ k ∈ Finset.range M,
      (Ioc (gridTime T M k) (gridTime T M (k + 1))).indicator
        (fun s ↦ (gridTime T M (k + 1) : ℝ) - (s : ℝ)) r by
    ext r; rw [gridTailWeight_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hr : r ∈ Ioc (gridTime T M k) (gridTime T M (k + 1)) <;> simp [hr]]
  exact Finset.measurable_sum _ fun k _ ↦
    ((continuous_const.sub NNReal.continuous_coe).measurable).indicator measurableSet_Ioc

section StochasticGridBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W H : ℝ≥0 → Ω → ℝ}

private lemma brownianIntegrable_mul_of_bdd (hH : BrownianIntegrable ℱ P H)
    {w : ℝ≥0 → ℝ} (hw : Measurable w) (T : ℝ≥0) (M : ℕ)
    (hb : ∀ r, |w r| ≤ (gridStep T M : ℝ)) :
    BrownianIntegrable ℱ P (fun r ω ↦ w r * H r ω) := by
  have hpred := ((hw.comp ℱ.measurable_fst_predictable).stronglyMeasurable).mul
    hH.isStronglyPredictable
  refine ⟨hpred, fun S ↦ ((hH.memLp S).const_mul (gridStep T M : ℝ)).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  change |w p.1 * H p.1 p.2| ≤ |(gridStep T M : ℝ) * H p.1 p.2|
  rw [abs_mul, abs_mul, abs_of_nonneg (gridStep T M).coe_nonneg]
  exact mul_le_mul_of_nonneg_right (hb p.1) (abs_nonneg _)

private lemma brownianIntegrable_gridTailWeight_mul (hH : BrownianIntegrable ℱ P H)
    (T : ℝ≥0) (M : ℕ) : BrownianIntegrable ℱ P (fun r ω ↦ gridTailWeight T M r * H r ω) :=
  brownianIntegrable_mul_of_bdd hH (measurable_gridTailWeight T M) T M
    (abs_gridTailWeight_le_gridStep T M)

private lemma brownianIntegrable_gridCell (hH : BrownianIntegrable ℱ P H)
    (T : ℝ≥0) (M k : ℕ) :
    BrownianIntegrable ℱ P (fun r ω ↦
      (if r ∈ Ioc (gridTime T M k) (gridTime T M (k + 1)) then
        (gridTime T M (k + 1) : ℝ) - (r : ℝ)
      else 0) * H r ω) := by
  refine brownianIntegrable_mul_of_bdd hH
    (by
      have heq : (fun r : ℝ≥0 ↦ if r ∈ Ioc (gridTime T M k) (gridTime T M (k + 1)) then
            (gridTime T M (k + 1) : ℝ) - (r : ℝ) else 0) =
          (Ioc (gridTime T M k) (gridTime T M (k + 1))).indicator
            (fun r : ℝ≥0 ↦ (gridTime T M (k + 1) : ℝ) - (r : ℝ)) := by
        ext r; by_cases h : r ∈ Ioc (gridTime T M k) (gridTime T M (k + 1)) <;> simp [h]
      rw [heq]
      exact (continuous_const.sub NNReal.continuous_coe).measurable.indicator measurableSet_Ioc)
    T M fun r ↦ ?_
  split_ifs with hr
  · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2))]
    exact (sub_le_sub_left (NNReal.coe_le_coe.mpr hr.1.le) _).trans_eq (gridTime_succ_sub_coe T M k)
  · rw [abs_zero]; exact (gridStep T M).coe_nonneg

/-- **Piecewise-grid stochastic Fubini identity**: for any `m ≤ M`, the sum of double stochastic
integrals `∑ k < m, ∫_{(t_k, t_{k+1}]} (I(H)_s - I(H)_{t_k}) ds` agrees `P`-a.e. with the single
Itô integral `I(gridTailWeight T M · H)_{t_m}`, whose integrand does not depend on `m`. -/
theorem sum_integral_Ioc_itoIntegral_sub_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    (T : ℝ≥0) {M m : ℕ} (hm : m ≤ M) :
    (fun ω ↦ ∑ k ∈ Finset.range m,
      ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume) =ᵐ[P]
      hW.itoIntegral (fun r ω ↦ gridTailWeight T M r * H r ω) (gridTime T M m) := by
  have hP : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let cell (k : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ :=
    (if r ∈ Ioc (gridTime T M k) (gridTime T M (k + 1)) then
      (gridTime T M (k + 1) : ℝ) - (r : ℝ) else 0) * H r ω
  have hcell_bi (k : ℕ) : BrownianIntegrable ℱ P (cell k) := brownianIntegrable_gridCell hH T M k
  have hcell_ae (k : ℕ) (hk : k < m) :
      (fun ω ↦ ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume) =ᵐ[P]
      hW.itoIntegral (cell k) (gridTime T M m) := by
    have hibp := hW.integral_Ioc_itoIntegral_sub_ae_eq hc hH (gridTime_mono T M (Nat.le_succ k))
    have hstop := (hW.itoIntegral_indicator_Iic_indist hc (hcell_bi k)
      (gridTime T M (k + 1))).ae_eq_eval (gridTime T M m)
    have htrunc : (fun r ω ↦ if r ≤ gridTime T M (k + 1) then cell k r ω else 0) = cell k := by
      ext r ω; dsimp only [cell]
      by_cases hr : r ≤ gridTime T M (k + 1)
      · exact ite_eq_left hr
      · rw [ite_eq_right hr, ite_eq_right (fun h ↦ hr h.2), zero_mul]
    rw [htrunc, min_eq_right (gridTime_mono T M (Nat.succ_le_of_lt hk))] at hstop
    exact hibp.trans hstop.symm
  have hsum_cells : ∀ n : ℕ,
      BrownianIntegrable ℱ P (fun r ω ↦ ∑ k ∈ Finset.range n, cell k r ω) ∧
      (fun ω ↦ ∑ k ∈ Finset.range n, hW.itoIntegral (cell k) (gridTime T M m) ω) =ᵐ[P]
        hW.itoIntegral (fun r ω ↦ ∑ k ∈ Finset.range n, cell k r ω) (gridTime T M m) := by
    intro n; induction n with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using
        ⟨(brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
          ((hW.itoIntegral_zero_indist hc).ae_eq_eval (gridTime T M m)).symm⟩
    | succ n ih =>
      rw [show (fun r ω ↦ ∑ k ∈ Finset.range (n + 1), cell k r ω) =
          (fun r ω ↦ ∑ k ∈ Finset.range n, cell k r ω) + cell n by
        ext r ω; simp [Finset.sum_range_succ]]
      refine ⟨ih.1.add (hcell_bi n), ?_⟩
      filter_upwards [ih.2, (hW.itoIntegral_add_indist hc ih.1 (hcell_bi n)).ae_eq_eval
        (gridTime T M m)] with ω h1 h2
      simp only [Finset.sum_range_succ, h1]; exact h2.symm
  have hpart1 : (fun ω ↦ ∑ k ∈ Finset.range m,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range m, hW.itoIntegral (cell k) (gridTime T M m) ω :=
    ((ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦
      hcell_ae k (Finset.mem_range.mp hk)).mono fun _ hω ↦ Finset.sum_congr rfl fun k hk ↦ hω k hk
  have htrunc_G : (fun r ω ↦ ∑ k ∈ Finset.range m, cell k r ω) =
      fun r ω ↦ if r ≤ gridTime T M m then gridTailWeight T M r * H r ω else 0 := by
    ext r ω; by_cases hr : r ≤ gridTime T M m
    · rw [ite_eq_left hr, gridTailWeight_def, Finset.sum_mul]; dsimp only [cell]
      exact Finset.sum_subset (Finset.range_mono hm) fun k _ hkm ↦ by
        have hnot : r ∉ Ioc (gridTime T M k) (gridTime T M (k + 1)) := fun hmem ↦
          hmem.1.not_ge
            (hr.trans (gridTime_mono T M (Nat.le_of_not_gt (Finset.mem_range.not.mp hkm))))
        simp [hnot]
    · rw [ite_eq_right hr]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have hnot : r ∉ Ioc (gridTime T M k) (gridTime T M (k + 1)) := fun hmem ↦
          hr (hmem.2.trans (gridTime_mono T M (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))
        dsimp only [cell]; rw [ite_eq_right hnot, zero_mul]
  have hpart3 : hW.itoIntegral (fun r ω ↦ ∑ k ∈ Finset.range m, cell k r ω) (gridTime T M m) =ᵐ[P]
      hW.itoIntegral (fun r ω ↦ gridTailWeight T M r * H r ω) (gridTime T M m) := by
    rw [htrunc_G]
    simpa only [min_self] using (hW.itoIntegral_indicator_Iic_indist hc
      (brownianIntegrable_gridTailWeight_mul hH T M) (gridTime T M m)).ae_eq_eval (gridTime T M m)
  exact hpart1.trans ((hsum_cells m).2.trans hpart3)

private lemma aestronglyMeasurable_finset_sup_sum_stochDoubleInt
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) (M : ℕ) :
    AEStronglyMeasurable (fun ω ↦ (Finset.range (M + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      (fun m ↦ |∑ k ∈ Finset.range m,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume|)) P := by
  let cellInt (k : ℕ) (ω : Ω) : ℝ := ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
    (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume
  have hsum_abs (m : ℕ) : AEStronglyMeasurable (fun ω ↦ |∑ k ∈ Finset.range m, cellInt k ω|) P :=
    continuous_abs.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (hW.memLp_two_integral_Ioc_itoIntegral_sub hc hH (gridTime T M k)
        (gridTime T M (k + 1))).aestronglyMeasurable)
  have hfin (s : Finset ℕ) (hs : s.Nonempty) :
      AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun m ↦ |∑ k ∈ Finset.range m, cellInt k ω|)) P := by
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simpa using hsum_abs a
      · have hmax : (fun ω ↦ (insert a s).sup' hs (fun m ↦ |∑ k ∈ Finset.range m, cellInt k ω|)) =
            fun ω ↦ max |∑ k ∈ Finset.range a, cellInt k ω|
              (s.sup' hne (fun m ↦ |∑ k ∈ Finset.range m, cellInt k ω|)) :=
          funext fun _ ↦ Finset.sup'_insert hne _
        rw [hmax]; exact (hsum_abs a).sup (ih hne)
  exact hfin (Finset.range (M + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩

private lemma finset_sup_sum_stochDoubleInt_ae_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) (M : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂P, ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      (fun m ↦ |∑ k ∈ Finset.range m,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume|)) ^ p ≤
      sSup ((fun t ↦ |hW.itoIntegral (fun r ω' ↦ gridTailWeight T M r * H r ω') t ω|) ''
        Icc 0 T) ^ p := by
  let G : ℝ≥0 → Ω → ℝ := fun r ω ↦ gridTailWeight T M r * H r ω
  have hG_bi := brownianIntegrable_gridTailWeight_mul hH T M
  have hall : ∀ᵐ ω ∂P, ∀ m ∈ Finset.range (M + 1),
      (∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume) =
        hW.itoIntegral G (gridTime T M m) ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun m hm ↦
      sum_integral_Ioc_itoIntegral_sub_ae_eq hW hc hH T
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  filter_upwards [hall, hW.ae_continuous_itoIntegral hc hG_bi] with ω hω hcG
  have hnn : 0 ≤ (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      (fun m ↦ |∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun m ↦ |∑ k ∈ Finset.range m,
      ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume|)
      (Finset.mem_range.mpr (Nat.succ_pos M)))
  refine Real.rpow_le_rpow hnn (Finset.sup'_le _ _ fun m hm ↦ ?_) (zero_lt_one.trans_le hp).le
  rw [hω m hm]
  exact le_csSup (isCompact_Icc.image hcG.abs).bddAbove
    ⟨gridTime T M m, ⟨bot_le, gridTime_le_T (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩, rfl⟩

/-- `L^1(P)` integrability of the `p`-th power (`p ≥ 1`) of the maximal summed double Itô
integral over all grid steps `m ≤ M`. -/
theorem integrable_finset_sup_sum_stochDoubleInt_rpow
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {L : ℝ} (hL0 : 0 ≤ L) (hLb : ∀ t ω, |H t ω| ≤ L)
    (T : ℝ≥0) (M : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ ((Finset.range (M + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      (fun m ↦ |∑ k ∈ Finset.range m,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume|)) ^ p) P := by
  have hG_bdd : ∀ r ω, |gridTailWeight T M r * H r ω| ≤ L * (gridStep T M : ℝ) := fun r ω ↦ by
    rw [abs_mul, mul_comm L]
    exact mul_le_mul (abs_gridTailWeight_le_gridStep T M r) (hLb r ω) (abs_nonneg _)
      (gridStep T M).coe_nonneg
  have hsup_int := integrable_sSup_itoIntegral_rpow_of_bdd hW hc
    (brownianIntegrable_gridTailWeight_mul hH T M)
    (mul_nonneg hL0 (gridStep T M).coe_nonneg) hG_bdd T hp
  have hasm : AEStronglyMeasurable (fun ω ↦ ((Finset.range (M + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      (fun m ↦ |∑ k ∈ Finset.range m,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume|)) ^ p) P :=
    ((measurable_id.pow_const p).comp_aemeasurable
      (aestronglyMeasurable_finset_sup_sum_stochDoubleInt hW hc hH T M).aemeasurable
      ).aestronglyMeasurable
  refine hsup_int.mono' hasm ((finset_sup_sum_stochDoubleInt_ae_le hW hc hH T M hp).mono
    fun ω hω ↦ ?_)
  have hnn : 0 ≤ (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      (fun m ↦ |∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun m ↦ |∑ k ∈ Finset.range m,
      ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume|)
      (Finset.mem_range.mpr (Nat.succ_pos M)))
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg hnn p)]

/-- **Running-supremum piecewise-grid Stochastic Fubini + BDG estimate (`p ≥ 1`)** over all grid
steps `m ≤ M`. -/
theorem integral_finset_sup_sum_stochDoubleInt_rpow_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {L : ℝ} (hL0 : 0 ≤ L) (hLb : ∀ t ω, |H t ω| ≤ L)
    (T : ℝ≥0) (M : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∫ ω, ((Finset.range (M + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      (fun m ↦ |∑ k ∈ Finset.range m,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume|)) ^ p ∂P ≤
      bdgConst p * L ^ p * (T : ℝ) ^ (p / 2) * (gridStep T M : ℝ) ^ p := by
  have hG_bi := brownianIntegrable_gridTailWeight_mul hH T M
  have hG_bdd : ∀ r ω, |gridTailWeight T M r * H r ω| ≤ L * (gridStep T M : ℝ) := fun r ω ↦ by
    rw [abs_mul, mul_comm L]
    exact mul_le_mul (abs_gridTailWeight_le_gridStep T M r) (hLb r ω) (abs_nonneg _)
      (gridStep T M).coe_nonneg
  have hbdg := integral_sSup_itoIntegral_rpow_le_bdg hW hc hG_bi
    (mul_nonneg hL0 (gridStep T M).coe_nonneg) hG_bdd T hp
  refine (integral_mono_ae (integrable_finset_sup_sum_stochDoubleInt_rpow hW hc hH hL0 hLb T M hp)
    (integrable_sSup_itoIntegral_rpow_of_bdd hW hc hG_bi (mul_nonneg hL0 (gridStep T M).coe_nonneg)
      hG_bdd T hp) (finset_sup_sum_stochDoubleInt_ae_le hW hc hH T M hp)).trans (hbdg.trans_eq ?_)
  rw [Real.mul_rpow hL0 (gridStep T M).coe_nonneg]; ring

/-- Deterministic partition identity for a continuous path `F : ℝ≥0 → ℝ` and `M > 0`:
`∫ s in Ioc 0 T, (F s - F (gridFloor T M s)) ∂nnvolume` equals the sum over `k < M` of cell
integrals `∫ s in Ioc t_k t_{k+1}, (F s - F t_k) ∂nnvolume`. -/
theorem integral_Ioc_sub_gridFloor_eq_sum {T : ℝ≥0} {M : ℕ} (hM : 0 < M)
    {F : ℝ≥0 → ℝ} (hF : Continuous F) :
    ∫ s in Ioc 0 T, (F s - F (gridFloor T M s)) ∂nnvolume =
      ∑ k ∈ Finset.range M,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (F s - F (gridTime T M k)) ∂nnvolume := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
  · simp [gridTime_def, gridStep_def]
  have hcell_eq (k : ℕ) (hk : k ∈ Finset.range M) :
      (fun s ↦ F s - F (gridFloor T M s)) =ᵐ[nnvolume.restrict (Ioc (gridTime T M k)
        (gridTime T M (k + 1)))]
      fun s ↦ F s - F (gridTime T M k) := by
    have hnot_top : ∀ᵐ s ∂(nnvolume.restrict (Ioc (gridTime T M k) (gridTime T M (k + 1)))),
        s ≠ gridTime T M (k + 1) := by
      rw [ae_iff, show {a | ¬a ≠ gridTime T M (k + 1)} = {gridTime T M (k + 1)} by ext; simp]
      exact le_antisymm ((Measure.restrict_apply_le (μ := nnvolume) _ _).trans_eq
        (measure_singleton (gridTime T M (k + 1)))) zero_le
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hnot_top] with s hs hne
    rw [gridFloor_eq_gridTime hT (Finset.mem_range.mp hk) ⟨hs.1.le, lt_of_le_of_ne hs.2 hne⟩]
  have hcell_int (k : ℕ) (hk : k ∈ Finset.range M) :
      IntegrableOn (fun s ↦ F s - F (gridFloor T M s))
        (Ioc (gridTime T M k) (gridTime T M (k + 1))) nnvolume :=
    (((hF.sub continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self).congr_fun_ae (hcell_eq k hk).symm
  have hunion : Ioc 0 T = ⋃ k ∈ Finset.range M, Ioc (gridTime T M k) (gridTime T M (k + 1)) := by
    rw [biUnion_Ioc_gridTime, gridTime_eq_T hM]
  rw [hunion, integral_biUnion_finset (Finset.range M) (fun _ _ ↦ measurableSet_Ioc)
    (fun _ _ _ _ hij ↦ disjoint_Ioc_gridTime hij) hcell_int]
  exact Finset.sum_congr rfl fun k hk ↦ setIntegral_congr_ae measurableSet_Ioc
    ((ae_restrict_iff' measurableSet_Ioc).mp (hcell_eq k hk))

/-- Almost-sure partition identity on `Ioc 0 T` for `hW.itoIntegral H` when `M > 0`. -/
theorem integral_Ioc_itoIntegral_sub_gridFloor_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) {M : ℕ} (hM : 0 < M) :
    (fun ω ↦ ∫ s in Ioc 0 T,
      (hW.itoIntegral H s ω - hW.itoIntegral H (gridFloor T M s) ω) ∂nnvolume) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range M,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume :=
  (hW.ae_continuous_itoIntegral hc hH).mono fun _ hcI ↦
    integral_Ioc_sub_gridFloor_eq_sum hM hcI

private lemma integrable_abs_sum_stochDoubleInt_rpow
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {L : ℝ} (hL0 : 0 ≤ L) (hLb : ∀ t ω, |H t ω| ≤ L)
    (T : ℝ≥0) (M : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |∑ k ∈ Finset.range M,
      ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume| ^ p) P := by
  have hsum_asm : AEStronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range M,
      ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (hW.memLp_two_integral_Ioc_itoIntegral_sub hc hH (gridTime T M k)
        (gridTime T M (k + 1))).aestronglyMeasurable
  have hsm : AEStronglyMeasurable (fun ω ↦ |∑ k ∈ Finset.range M,
      ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume| ^ p) P :=
    ((measurable_id.pow_const p).comp_aemeasurable
      (continuous_abs.comp_aestronglyMeasurable hsum_asm).aemeasurable).aestronglyMeasurable
  refine (integrable_finset_sup_sum_stochDoubleInt_rpow hW hc hH hL0 hLb T M hp).mono' hsm
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ (zero_lt_one.trans_le hp).le
  exact Finset.le_sup' (fun m ↦ |∑ k ∈ Finset.range m,
    ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
      (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume|)
    (Finset.mem_range.mpr (Nat.lt_succ_self M))

/-- `L^1(P)` integrability of `|∫_{(0, T]} (I(H)_s - I(H)_{ℓ(s)}) ds| ^ p` (`p ≥ 1`, `M > 0`). -/
theorem integrable_abs_doubleInt_gridFloor_rpow
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {L : ℝ} (hL0 : 0 ≤ L) (hLb : ∀ t ω, |H t ω| ≤ L)
    (T : ℝ≥0) {M : ℕ} (hM : 0 < M) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |∫ s in Ioc 0 T,
      (hW.itoIntegral H s ω - hW.itoIntegral H (gridFloor T M s) ω) ∂nnvolume| ^ p) P :=
  (integrable_abs_sum_stochDoubleInt_rpow hW hc hH hL0 hLb T M hp).congr
    ((integral_Ioc_itoIntegral_sub_gridFloor_ae_eq hW hc hH T hM).symm.mono
      fun _ hω ↦ by dsimp only at hω ⊢; rw [hω])

/-- **Piecewise-grid stochastic Fubini + BDG `L^p` estimate (`p ≥ 1`, `M > 0`)**:
bounds the `L^p` norm of the double integral `∫_{(0, T]} (I(H)_s - I(H)_{ℓ(s)}) ds` by
`bdgConst p * L ^ p * T ^ (p / 2) * Δt ^ p`, with the sharp `L ^ p` factor. -/
theorem integral_abs_doubleInt_gridFloor_rpow_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {L : ℝ} (hL0 : 0 ≤ L) (hLb : ∀ t ω, |H t ω| ≤ L)
    (T : ℝ≥0) {M : ℕ} (hM : 0 < M) {p : ℝ} (hp : 1 ≤ p) :
    ∫ ω, |∫ s in Ioc 0 T,
      (hW.itoIntegral H s ω - hW.itoIntegral H (gridFloor T M s) ω) ∂nnvolume| ^ p ∂P ≤
      bdgConst p * L ^ p * (T : ℝ) ^ (p / 2) * (gridStep T M : ℝ) ^ p := by
  have heq : (fun ω ↦ |∫ s in Ioc 0 T,
        (hW.itoIntegral H s ω - hW.itoIntegral H (gridFloor T M s) ω) ∂nnvolume| ^ p) =ᵐ[P]
      fun ω ↦ |∑ k ∈ Finset.range M,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume| ^ p :=
    (integral_Ioc_itoIntegral_sub_gridFloor_ae_eq hW hc hH T hM).mono
      fun _ hω ↦ by dsimp only at hω ⊢; rw [hω]
  rw [integral_congr_ae heq]
  have hle : ∀ ω, |∑ k ∈ Finset.range M,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume| ^ p ≤
      ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
        (fun m ↦ |∑ k ∈ Finset.range m,
          ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
            (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume|)) ^ p :=
    fun ω ↦ Real.rpow_le_rpow (abs_nonneg _)
      (Finset.le_sup' (fun m ↦ |∑ k ∈ Finset.range m,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (hW.itoIntegral H s ω - hW.itoIntegral H (gridTime T M k) ω) ∂nnvolume|)
        (Finset.mem_range.mpr (Nat.lt_succ_self M)))
      (zero_lt_one.trans_le hp).le
  exact (integral_mono (integrable_abs_sum_stochDoubleInt_rpow hW hc hH hL0 hLb T M hp)
    (integrable_finset_sup_sum_stochDoubleInt_rpow hW hc hH hL0 hLb T M hp) hle).trans
    (integral_finset_sup_sum_stochDoubleInt_rpow_le hW hc hH hL0 hLb T M hp)

end StochasticGridBounds

end GridStochasticFubini

/-! ### Section 4: $L^p$ Moments of the Brownian Running Maximum (`p ≥ 1`) -/

section BrownianSupMoments

/-- Explicit upper bound constant for `E[(sup_{t ∈ [0, T]} |B_t|)^p]` (`p ≥ 1`). -/
def brownianSupMomentConst (p : ℝ) (T : ℝ≥0) : ℝ :=
  ((4 : ℝ) ^ ⌈p⌉₊ * Real.sqrt ((⌈p⌉₊).factorial : ℝ)) ^ (p / (⌈p⌉₊ : ℝ)) * (T : ℝ) ^ (p / 2)

/-- Definitional unfolding of `brownianSupMomentConst`. -/
theorem brownianSupMomentConst_def (p : ℝ) (T : ℝ≥0) :
    brownianSupMomentConst p T =
      ((4 : ℝ) ^ ⌈p⌉₊ * Real.sqrt ((⌈p⌉₊).factorial : ℝ)) ^ (p / (⌈p⌉₊ : ℝ)) *
        (T : ℝ) ^ (p / 2) := rfl

/-- Nonnegativity of `brownianSupMomentConst p T`. -/
theorem brownianSupMomentConst_nonneg (p : ℝ) (T : ℝ≥0) : 0 ≤ brownianSupMomentConst p T := by
  rw [brownianSupMomentConst_def]; positivity

private lemma exists_measurable_continuous_preBrownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) :
    ∃ B' : ℝ≥0 → Ω → ℝ,
      IsPreBrownianReal B' P ∧ (∀ t, StronglyMeasurable (B' t)) ∧
      (∀ ω, Continuous (fun t ↦ B' t ω)) ∧ (∀ ω, B' 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω := by
  classical
  let Bmk (q : ℚ) : Ω → ℝ := (hB.aemeasurable (q : ℝ).toNNReal).mk (B (q : ℝ).toNNReal)
  have hgood : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) ∧ B 0 ω = 0 ∧
      ∀ q : ℚ, B (q : ℝ).toNNReal ω = Bmk q ω := by
    filter_upwards [hc, hB.eval_zero_ae_eq_zero,
      ae_all_iff.mpr fun q : ℚ ↦ (hB.aemeasurable (q : ℝ).toNNReal).ae_eq_mk] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hgood
  let G : Set Ω := Nᶜ
  have hG_mem : ∀ᵐ ω ∂P, ω ∈ G := compl_mem_ae_iff.mpr hN_null
  let B' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ G then B t ω else 0
  have hB'_sm (t : ℝ≥0) : StronglyMeasurable (B' t) := by
    let q (n : ℕ) : ℚ := (⌊(t : ℝ) * (n + 1)⌋₊ : ℚ) / (n + 1)
    have hq_coe (n : ℕ) : (q n : ℝ) = (⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) := by
      simp [q, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one]
    have hq_tend : Tendsto (fun n ↦ (q n : ℝ).toNNReal) atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      have hlo : Tendsto (fun n : ℕ ↦ (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
            atTop (𝓝 0))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_)
        fun n ↦ ?_
      · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [Real.coe_toNNReal _ (by rw [hq_coe]; positivity), hq_coe]
        have hdiv := div_lt_div_of_pos_right (Nat.lt_floor_add_one ((t : ℝ) * ((n : ℝ) + 1))) hn
        rw [mul_div_cancel_right₀ _ hn.ne', add_div] at hdiv; linarith
      · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [Real.coe_toNNReal _ (by rw [hq_coe]; positivity), hq_coe, div_le_iff₀ hn]
        exact Nat.floor_le (mul_nonneg t.coe_nonneg hn.le)
    let seq (n : ℕ) : Ω → ℝ := G.indicator (Bmk (q n))
    have hseq_sm (n : ℕ) : StronglyMeasurable (seq n) :=
      ((hB.aemeasurable (q n : ℝ).toNNReal).measurable_mk.stronglyMeasurable).indicator
        hN_meas.compl
    refine stronglyMeasurable_of_tendsto atTop hseq_sm (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · have hcω : Continuous (fun s ↦ B s ω) := not_not.mp fun h ↦ hω (hN_sub fun hg ↦ h hg.1)
      have hqω : ∀ n, seq n ω = B (q n : ℝ).toNNReal ω := fun n ↦ by
        dsimp only [seq]; rw [indicator_of_mem hω]
        exact (not_not.mp fun h ↦ hω (hN_sub fun hg ↦ h (hg.2.2 (q n)))).symm
      dsimp only [B']; rw [ite_eq_left hω]
      exact (hcω.tendsto t |>.comp hq_tend).congr' (.of_forall fun n ↦ (hqω n).symm)
    · simp only [seq, indicator_of_notMem hω, B', ite_eq_right hω]; exact tendsto_const_nhds
  refine ⟨B', hB.congr fun _ ↦ hG_mem.mono fun _ hω ↦ (ite_eq_left hω).symm, hB'_sm,
    fun ω ↦ ?_, fun ω ↦ ?_, hG_mem.mono fun _ hω _ ↦ ite_eq_left hω⟩
  · by_cases hω : ω ∈ G
    · simpa only [B', ite_eq_left hω] using not_not.mp fun h ↦ hω (hN_sub fun hg ↦ h hg.1)
    · simpa only [B', ite_eq_right hω] using continuous_const
  · by_cases hω : ω ∈ G
    · simpa only [B', ite_eq_left hω] using not_not.mp fun h ↦ hω (hN_sub fun hg ↦ h hg.2.1)
    · simp only [B', ite_eq_right hω]

/-- `L^1(P)` integrability of `(sup_{t ∈ [0, T]} |B_t|)^p` for any real `p ≥ 1`. -/
theorem integrable_sSup_abs_brownian_rpow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (T : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ sSup ((fun t ↦ |B t ω|) '' Icc 0 T) ^ p) P := by
  have hP : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨B', hB', hB'_sm, hB'_cont, hB'0, hae⟩ := exists_measurable_continuous_preBrownian hB hc
  let M : Ω → ℝ := incrementRunningMaxAbs B' 0 T
  let m : ℕ := ⌈p⌉₊
  have hM_meas : Measurable M :=
    measurable_incrementRunningMaxAbs (fun u ↦ (hB'_sm u).measurable) hB'_cont 0 T
  have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦ incrementRunningMaxAbs_nonneg (hB'_cont ω) bot_le
  have hdom : Integrable (fun ω ↦ 1 + M ω ^ m) P :=
    (integrable_const 1).add (hB'.integrable_incrementRunningMaxAbs_pow hB'_sm hB'_cont bot_le m)
  have hM_int_p : Integrable (fun ω ↦ M ω ^ p) P := by
    refine hdom.mono' ((measurable_id.pow_const p).comp hM_meas).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_nn ω) p)]
    rcases le_total (M ω) 1 with hle1 | hge1
    · exact (Real.rpow_le_one (hM_nn ω) hle1 (zero_le_one.trans hp)).trans
        (le_add_of_nonneg_right (pow_nonneg (hM_nn ω) m))
    · refine le_add_of_nonneg_of_le zero_le_one ?_
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hge1 (Nat.le_ceil p)
  refine hM_int_p.congr (hae.mono fun ω hω ↦ ?_)
  dsimp only [M, incrementRunningMaxAbs_def]; simp only [hB'0 ω, sub_zero, hω]

/-- **`L^p` moment bound (`p ≥ 1`) for the running maximum `sup_{t ∈ [0, T]} |B_t|`** of an
a.s.-continuous pre-Brownian motion. -/
theorem integral_sSup_abs_brownian_rpow_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (T : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    ∫ ω, sSup ((fun t ↦ |B t ω|) '' Icc 0 T) ^ p ∂P ≤ brownianSupMomentConst p T := by
  have hP : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨B', hB', hB'_sm, hB'_cont, hB'0, hae⟩ := exists_measurable_continuous_preBrownian hB hc
  let M : Ω → ℝ := incrementRunningMaxAbs B' 0 T
  let m : ℕ := ⌈p⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (zero_lt_one.trans_le hp)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_meas : Measurable M :=
    measurable_incrementRunningMaxAbs (fun u ↦ (hB'_sm u).measurable) hB'_cont 0 T
  have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦ incrementRunningMaxAbs_nonneg (hB'_cont ω) bot_le
  have hM_int_m : Integrable (fun ω ↦ M ω ^ m) P :=
    hB'.integrable_incrementRunningMaxAbs_pow hB'_sm hB'_cont bot_le m
  have hM_int_p : Integrable (fun ω ↦ M ω ^ p) P := by
    refine (integrable_sSup_abs_brownian_rpow hB hc T hp).congr (hae.mono fun ω hω ↦ ?_)
    dsimp only [M, incrementRunningMaxAbs_def]; simp only [hB'0 ω, sub_zero, hω]
  have h_eLp_le := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (f := M) (μ := P) (p := ENNReal.ofReal p) (q := (m : ℝ≥0∞))
    (by rw [← ENNReal.ofReal_natCast m]; exact ENNReal.ofReal_le_ofReal (Nat.le_ceil p))
    hM_meas.aestronglyMeasurable
  rw [measure_univ, ENNReal.one_rpow, mul_one,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
      hM_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr hm_pos.ne')
      (ENNReal.natCast_ne_top m) hM_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_natCast] at h_eLp_le
  have h_lint_rpow (r : ℝ) (hr : 0 ≤ r) (hint : Integrable (fun ω ↦ M ω ^ r) P) :
      ∫⁻ ω, ‖M ω‖ₑ ^ r ∂P = ENNReal.ofReal (∫ ω, M ω ^ r ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦ Real.rpow_nonneg (hM_nn ω) r)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (hM_nn ω), ENNReal.ofReal_rpow_of_nonneg (hM_nn ω) hr]
  have h_lint_m : ∫⁻ ω, ‖M ω‖ₑ ^ (m : ℝ) ∂P = ENNReal.ofReal (∫ ω, M ω ^ m ∂P) := by
    simpa only [Real.rpow_natCast] using
      h_lint_rpow m (Nat.cast_nonneg m) (by simpa only [Real.rpow_natCast] using hM_int_m)
  rw [h_lint_rpow p hp_pos.le hM_int_p, h_lint_m] at h_eLp_le
  have hrpow_p := ENNReal.rpow_le_rpow h_eLp_le hp_pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, one_div_mul_eq_div,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω ↦ pow_nonneg (hM_nn ω) m)
      (by positivity)] at hrpow_p
  have h_pow_m : ∫ ω, M ω ^ m ∂P ≤ (4 : ℝ) ^ m * Real.sqrt (m.factorial : ℝ) *
      (T : ℝ) ^ ((m : ℝ) / 2) := by
    simpa only [NNReal.bot_eq_zero, NNReal.coe_zero, sub_zero] using
      hB'.integral_incrementRunningMaxAbs_pow_le hB'_sm hB'_cont (zero_le : (0 : ℝ≥0) ≤ T) m
  have h_const_eq : ((4 : ℝ) ^ m * Real.sqrt (m.factorial : ℝ) * (T : ℝ) ^ ((m : ℝ) / 2)) ^
      (p / (m : ℝ)) = brownianSupMomentConst p T := by
    rw [brownianSupMomentConst_def, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul T.coe_nonneg]; congr 2; field_simp
  have h_real : ∫ ω, M ω ^ p ∂P ≤ brownianSupMomentConst p T := by
    rw [← ENNReal.ofReal_le_ofReal_iff (brownianSupMomentConst_nonneg p T)]
    refine hrpow_p.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← h_const_eq]
    exact Real.rpow_le_rpow (integral_nonneg fun ω ↦ pow_nonneg (hM_nn ω) m) h_pow_m (by positivity)
  have heq_int : (fun ω ↦ sSup ((fun t ↦ |B t ω|) '' Icc 0 T) ^ p) =ᵐ[P] fun ω ↦ M ω ^ p :=
    hae.mono fun ω hω ↦ by
      dsimp only [M, incrementRunningMaxAbs_def]
      simp only [hB'0 ω, sub_zero, hω]
  rwa [integral_congr_ae heq_int]

end BrownianSupMoments

/-! ### Section 5: Kloeden–Neuenkirch $L^p$-to-Almost-Sure Convergence Lemma -/

section KloedenNeuenkirch

/-- **Kloeden–Neuenkirch $L^p$-to-almost-sure pathwise convergence lemma** (Lemma 2.1 of
Kloeden–Neuenkirch 2007): uniform `L^p(P)` convergence rates `C_p (T / M)^α` for all `p ≥ 1`
upgrade to an almost-sure pathwise rate `ζ_ε (T / M)^(α - ε)` for every `ε > 0`, where
`ζ_ε ≥ 0` has finite `p`-th moments for all `p ≥ 1`. -/
theorem exists_ae_bound_of_lp_rate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T α : ℝ} (hT : 0 < T) (_hα : 0 < α) {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    {E : ℕ → Ω → ℝ}
    (hE_nonneg : ∀ M ≥ M₀, ∀ ω, 0 ≤ E M ω)
    (hE_meas : ∀ M ≥ M₀, AEMeasurable (E M) P)
    (hE_rate : ∀ p : ℝ, 1 ≤ p → ∃ C ≥ 0, ∀ M ≥ M₀,
      (∫ ω, (E M ω) ^ p ∂P) ^ (1 / p) ≤ C * (T / M) ^ α ∧ Integrable (fun ω ↦ (E M ω) ^ p) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : Ω → ℝ, (∀ ω, 0 ≤ ζ ω) ∧
      (∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |ζ ω| ^ p) P) ∧
      ∀ᵐ ω ∂P, ∀ M : ℕ, M₀ ≤ M → E M ω ≤ ζ ω * (T / M) ^ (α - ε) := by
  let term (M : ℕ) (ω : Ω) : ℝ≥0∞ :=
    if M₀ ≤ M then ENNReal.ofReal (E M ω / (T / (M : ℝ)) ^ (α - ε)) else 0
  let ζ_enn (ω : Ω) : ℝ≥0∞ := ⨆ M : ℕ, term M ω
  let ζ (ω : Ω) : ℝ := (ζ_enn ω).toReal
  have hterm_meas (M : ℕ) : AEMeasurable (term M) P := by
    by_cases hM : M₀ ≤ M
    · rw [show term M = fun ω ↦ ENNReal.ofReal (E M ω / (T / (M : ℝ)) ^ (α - ε)) from
        funext fun _ ↦ ite_eq_left hM]
      exact ((hE_meas M hM).div_const _).ennreal_ofReal
    · rw [show term M = 0 from funext fun _ ↦ ite_eq_right hM]; exact aemeasurable_const
  have hζ_enn_meas : AEMeasurable ζ_enn P := AEMeasurable.iSup hterm_meas
  have hζ_meas : AEMeasurable ζ P := ENNReal.measurable_toReal.comp_aemeasurable hζ_enn_meas
  have h_lint_q (q : ℝ) (hq1 : 1 ≤ q) (hqε : 2 ≤ q * ε) : ∫⁻ ω, (ζ_enn ω) ^ q ∂P < ⊤ := by
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    obtain ⟨C, hC0, hC_bd⟩ := hE_rate q hq1
    have hterm_int (M : ℕ) : ∫⁻ ω, (term M ω) ^ q ∂P ≤
        ENNReal.ofReal (C ^ q * T ^ (q * ε) * ((M : ℝ) ^ (q * ε))⁻¹) := by
      by_cases hM : M₀ ≤ M
      · have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM₀.trans hM
        have hstep_pos : 0 < T / (M : ℝ) := div_pos hT hM_pos
        have hwt_pos : 0 < (T / (M : ℝ)) ^ (α - ε) := Real.rpow_pos_of_pos hstep_pos _
        obtain ⟨hE_lp, hE_int⟩ := hC_bd M hM
        have hE_q : ∫ ω, (E M ω) ^ q ∂P ≤ C ^ q * (T / (M : ℝ)) ^ (q * α) := by
          have hr := Real.rpow_le_rpow
            (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hE_nonneg M hM ω) q) _)
            hE_lp hq0.le
          rwa [← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (hE_nonneg M hM ω) q),
            one_div_mul_cancel hq0.ne', Real.rpow_one,
            Real.mul_rpow hC0 (Real.rpow_nonneg hstep_pos.le α),
            ← Real.rpow_mul hstep_pos.le, mul_comm α q] at hr
        have hpt (ω : Ω) : (term M ω) ^ q =
            ENNReal.ofReal (((T / (M : ℝ)) ^ (α - ε))⁻¹ ^ q) * ENNReal.ofReal ((E M ω) ^ q) := by
          have hterm_eq : term M ω = ENNReal.ofReal (E M ω * ((T / (M : ℝ)) ^ (α - ε))⁻¹) := by
            dsimp only [term]; rw [ite_eq_left hM, div_eq_mul_inv]
          rw [hterm_eq, ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg (hE_nonneg M hM ω) (inv_nonneg.mpr hwt_pos.le)) hq0.le,
            Real.mul_rpow (hE_nonneg M hM ω) (inv_nonneg.mpr hwt_pos.le), mul_comm ((E M ω) ^ q),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hwt_pos.le) q)]
        simp_rw [hpt]
        rw [lintegral_const_mul'' _ hE_int.aemeasurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hE_int
            (.of_forall fun ω ↦ Real.rpow_nonneg (hE_nonneg M hM ω) q),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hwt_pos.le) q)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hscale : ((T / (M : ℝ)) ^ (α - ε))⁻¹ ^ q * (C ^ q * (T / (M : ℝ)) ^ (q * α)) =
            C ^ q * T ^ (q * ε) * ((M : ℝ) ^ (q * ε))⁻¹ := by
          calc ((T / (M : ℝ)) ^ (α - ε))⁻¹ ^ q * (C ^ q * (T / (M : ℝ)) ^ (q * α))
              = C ^ q * ((T / (M : ℝ)) ^ (q * α) / (T / (M : ℝ)) ^ (q * (α - ε))) := by
                  rw [Real.inv_rpow hwt_pos.le, ← Real.rpow_mul hstep_pos.le, mul_comm (α - ε) q]
                  ring
            _ = C ^ q * (T / (M : ℝ)) ^ (q * ε) := by
                  rw [← Real.rpow_sub hstep_pos, show q * α - q * (α - ε) = q * ε by ring]
            _ = C ^ q * T ^ (q * ε) * ((M : ℝ) ^ (q * ε))⁻¹ := by
                  rw [Real.div_rpow hT.le hM_pos.le, div_eq_mul_inv]; ring
        rw [← hscale]
        exact mul_le_mul_of_nonneg_left hE_q (Real.rpow_nonneg (inv_nonneg.mpr hwt_pos.le) q)
      · have hz : (fun ω ↦ term M ω ^ q) = fun _ ↦ 0 := funext fun ω ↦ by
          dsimp only [term]; rw [ite_eq_right hM, ENNReal.zero_rpow_of_pos hq0]
        simp only [hz, lintegral_zero, zero_le]
    have hsup_le (ω : Ω) : (ζ_enn ω) ^ q ≤ ∑' M : ℕ, (term M ω) ^ q := by
      dsimp only [ζ_enn]; rw [ENNReal.iSup_rpow_of_pos hq0]
      exact iSup_le fun M ↦ le_tsum (fun N ↦ term N ω ^ q) M
    have hsum : Summable (fun M : ℕ ↦ C ^ q * T ^ (q * ε) * ((M : ℝ) ^ (q * ε))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left _
    calc ∫⁻ ω, (ζ_enn ω) ^ q ∂P
        ≤ ∫⁻ ω, ∑' M : ℕ, (term M ω) ^ q ∂P := lintegral_mono hsup_le
      _ = ∑' M : ℕ, ∫⁻ ω, (term M ω) ^ q ∂P := lintegral_tsum fun M ↦ (hterm_meas M).pow_const q
      _ ≤ ∑' M : ℕ, ENNReal.ofReal (C ^ q * T ^ (q * ε) * ((M : ℝ) ^ (q * ε))⁻¹) :=
          tsum_le_tsum hterm_int
      _ = ENNReal.ofReal (∑' M : ℕ, C ^ q * T ^ (q * ε) * ((M : ℝ) ^ (q * ε))⁻¹) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hζ_lt_top : ∀ᵐ ω ∂P, ζ_enn ω < ⊤ := by
    let q₀ : ℝ := max 1 (2 / ε)
    have hpow_lt := ae_lt_top' (hζ_enn_meas.pow_const q₀)
      (h_lint_q q₀ (le_max_left _ _) ((div_le_iff₀ hε).mp (le_max_right _ _))).ne
    refine hpow_lt.mono fun ω hω ↦ by_contra fun htop ↦ ?_
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (zero_lt_one.trans_le (le_max_left _ _))] at hω
    exact hω.ne rfl
  refine ⟨ζ, fun _ ↦ ENNReal.toReal_nonneg, fun p hp ↦ ?_, ?_⟩
  · let q : ℝ := max p (2 / ε)
    have hp0 : 0 ≤ p := zero_le_one.trans hp
    refine ⟨((continuous_abs.measurable.pow_const p).comp_aemeasurable
      hζ_meas).aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖|ζ ω| ^ p‖ₑ ∂P < ⊤
    have h_norm_le (ω : Ω) : ‖|ζ ω| ^ p‖ₑ ≤ 1 + (ζ_enn ω) ^ q := by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0, abs_of_nonneg ENNReal.toReal_nonneg]
      refine (ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0).trans ?_
      rcases le_total (ζ_enn ω) 1 with h1 | h1
      · exact (ENNReal.rpow_le_rpow h1 hp0).trans (by simp)
      · exact (ENNReal.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)).trans le_add_self
    calc ∫⁻ ω, ‖|ζ ω| ^ p‖ₑ ∂P
        ≤ ∫⁻ ω, (1 + (ζ_enn ω) ^ q) ∂P := lintegral_mono h_norm_le
      _ = P univ + ∫⁻ ω, (ζ_enn ω) ^ q ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_one]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_lt_top P univ,
          h_lint_q q (hp.trans (le_max_left _ _)) ((div_le_iff₀ hε).mp (le_max_right _ _))⟩
  · filter_upwards [hζ_lt_top] with ω hω M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM₀.trans hM
    have hwt_pos : 0 < (T / (M : ℝ)) ^ (α - ε) := Real.rpow_pos_of_pos (div_pos hT hM_pos) _
    have hreal : (term M ω).toReal ≤ ζ ω := ENNReal.toReal_mono hω.ne (le_iSup (fun n ↦ term n ω) M)
    dsimp only [term] at hreal
    rw [ite_eq_left hM, ENNReal.toReal_ofReal (div_nonneg (hE_nonneg M hM ω) hwt_pos.le)] at hreal
    exact (div_le_iff₀ hwt_pos).mp hreal

end KloedenNeuenkirch

end Papers.arxiv_2308_04075

end
end
