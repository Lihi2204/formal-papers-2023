module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15128.NWLA

import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2311_15128.NWLAWald

/-!
# Counterexamples for the NWLA-CuSum Delay Analysis

Explicit counterexamples documenting mathematical discrepancies in the proof and statement of
Lemma IV.5 in `main.tex`:

1. `exists_oneDependent_wald_counterexample`: on `TrajSpace 1` with i.i.d. `Bernoulli(1/2)`
   indicators and `1`-dependent stationary increments `Z_i = 1 + 2 (X_i - X_{i-1})`, the unshifted
   `ℱ_n`-stopping time `τ = inf {n > 1 | 1 ≤ ∑_{i=2}^n Z_i}` yields
   `E[U_τ] = 7/4 ≠ 11/8 = E[Z_2] * (E[τ] - 1)`, disproving the unshifted identity
   `\eqref{eq:extended_wald}` while confirming the shifted identity at `τ + 2`.
2. `exists_delay_bd_wla_counterexample`: using the exact oracle estimator `T w _ = p₁` on a
   two-point space with `p₁(x₁) = 1/8` and `p₀(x₁) = 2^{-24}`, all estimator KL and second-moment
   risk bounds hold with zero error (`C₁ = C₂ = 0`), yet for every window length `w ≥ 1`,
   `E_1[τ̄(1)] ≥ w + 9 > I⁻¹ (1 + w * I + I)`, refuting `\eqref{delay:bd_wla}` when the true LLR
   second moment `M₂` is omitted.

## Main declarations

* `Papers.arxiv_2311_15128.exists_oneDependent_wald_counterexample`
* `Papers.arxiv_2311_15128.exists_delay_bd_wla_counterexample`

## Source correspondence

From `main.tex`:

* `\label{eq:extended_wald}` (lines 1500–1535): `exists_oneDependent_wald_counterexample`.
* `\label{lem:delay_wla}`, `\label{eq:delay_overshoot_bound}`
  (lines 806–816, 1545–1570): `exists_delay_bd_wla_counterexample`.

## Formalization Notes

1. Optional sampling for the shifted filtration `ℱ_{i - w}` fails at the unshifted stopping time
   `τ_u` and holds instead at `τ_u + w + 1` (`exists_oneDependent_wald_counterexample`).
2. Neglecting the true LLR renewal overshoot `E_1[Z_{τ_u}] - I` renders `\eqref{delay:bd_wla}`
   false in general (`exists_delay_bd_wla_counterexample`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

section Counterexamples

private lemma twoPoint_isProbDensity {x₀ x₁ : ObsSpace 1} (hx : x₀ ≠ x₁) {q₀ q₁ : ℝ}
    (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁) (hsum : q₀ / 2 + q₁ / 2 = 1) :
    IsProbDensity ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁)
      (fun x ↦ if x = x₀ then q₀ else if x = x₁ then q₁ else 0) := by
  let p : ObsSpace 1 → ℝ := fun x ↦ if x = x₀ then q₀ else if x = x₁ then q₁ else 0
  have hp_meas : Measurable p :=
    Measurable.ite (measurableSet_singleton x₀) measurable_const
      (Measurable.ite (measurableSet_singleton x₁) measurable_const measurable_const)
  have h0 : Integrable p ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h1 : Integrable p ((1 / 2 : ℝ≥0∞) • Measure.dirac x₁) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  refine ⟨hp_meas, fun x ↦ ?_, h0.add_measure h1, ?_⟩
  · dsimp only [p]; split_ifs <;> [exact hq₀; exact hq₁; exact le_rfl]
  · rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    dsimp only [p]; simp only [hx.symm, ↓reduceIte]; norm_num; linarith

private lemma integral_oneStep_twoPoint {x₀ x₁ : ObsSpace 1} (hx : x₀ ≠ x₁) {q₀ q₁ : ℝ}
    (hp : IsProbDensity ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁)
      (fun x ↦ if x = x₀ then q₀ else if x = x₁ then q₁ else 0))
    (K : ℕ) {g : TrajSpace 1 → Bool → ℝ}
    (hg : ∀ b : Bool, Integrable (fun ω ↦ g ω b)
      (iidSeqMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁)
        (fun x ↦ if x = x₀ then q₀ else if x = x₁ then q₁ else 0)))
    (hg_meas : ∀ b : Bool, Measurable[obsFiltration 1 K] (fun ω ↦ g ω b)) :
    ∫ ω, g ω (if ω K = x₁ then true else false)
        ∂iidSeqMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁)
          (fun x ↦ if x = x₀ then q₀ else if x = x₁ then q₁ else 0) =
      (q₀ / 2) * (∫ ω, g ω false
        ∂iidSeqMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁)
          (fun x ↦ if x = x₀ then q₀ else if x = x₁ then q₁ else 0)) +
      (q₁ / 2) * (∫ ω, g ω true
        ∂iidSeqMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁)
          (fun x ↦ if x = x₀ then q₀ else if x = x₁ then q₁ else 0)) := by
  let μ₀ : Measure (ObsSpace 1) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  let p : ObsSpace 1 → ℝ := fun x ↦ if x = x₀ then q₀ else if x = x₁ then q₁ else 0
  let P := iidSeqMeasure μ₀ p
  let _ := hp.isProbabilityMeasure_iidSeqMeasure
  let _ := hp.isProbabilityMeasure_densityMeasure
  let bK : TrajSpace 1 → Bool := fun ω ↦ if ω K = x₁ then true else false
  have hbK_shift : Measurable[MeasurableSpace.comap (seqShift K) inferInstance] bK := by
    have heq : bK = (fun ω' : TrajSpace 1 ↦ if ω' 0 = x₁ then true else false) ∘ seqShift K :=
      rfl
    rw [heq]
    exact (Measurable.ite (measurableSet_singleton x₁ |>.preimage (measurable_pi_apply 0))
      measurable_const measurable_const).comp (comap_measurable _)
  have hind_K := indep_obsFiltration_seqShift_iidSeqMeasure hp K
  have hterm (b : Bool) :
      Integrable (fun ω ↦ g ω b * (if bK ω = b then (1 : ℝ) else 0)) P ∧
      ∫ ω, g ω b * (if bK ω = b then (1 : ℝ) else 0) ∂P =
        (∫ ω, g ω b ∂P) * (if b = false then q₀ / 2 else q₁ / 2) := by
    let ind : TrajSpace 1 → ℝ := fun ω ↦ if bK ω = b then 1 else 0
    have hind_shift : Measurable[MeasurableSpace.comap (seqShift K) inferInstance] ind :=
      (measurable_of_countable fun c : Bool ↦ if c = b then (1 : ℝ) else 0).comp hbK_shift
    have hind_meas : Measurable ind := hind_shift.mono (measurable_seqShift K).comap_le le_rfl
    have hind_ind : IndepFun (fun ω ↦ g ω b) ind P :=
      indep_of_indep_of_le hind_K (hg_meas b).comap_le hind_shift.comap_le
    have hind_bdd : ∀ᵐ ω ∂P, ‖ind ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
      dsimp only [ind]; split_ifs <;> norm_num
    have hint_prod : Integrable (fun ω ↦ g ω b * ind ω) P := by
      simpa only [mul_comm] using (hg b).bdd_mul hind_meas.aestronglyMeasurable hind_bdd
    have hmul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_ind
      ((hg_meas b).mono ((obsFiltration 1).le K) le_rfl).aestronglyMeasurable
      hind_meas.aestronglyMeasurable
    have hind_val : ∫ ω, ind ω ∂P = if b = false then q₀ / 2 else q₁ / 2 := by
      let ψ : ObsSpace 1 → ℝ := fun x ↦ if (if x = x₁ then true else false) = b then 1 else 0
      have hψ_meas : Measurable ψ :=
        Measurable.ite (measurableSet_eq_fun (Measurable.ite (measurableSet_singleton x₁)
          measurable_const measurable_const) measurable_const) measurable_const measurable_const
      have hcomp : ind = fun ω ↦ ψ (ω K) := rfl
      rw [hcomp, ← integral_map (measurable_pi_apply K).aemeasurable hψ_meas.aestronglyMeasurable,
        map_eval_iidSeqMeasure hp K, integral_densityMeasure hp]
      have h0 : Integrable (fun x : ObsSpace 1 ↦ p x • ψ x)
          ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀) :=
        (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
      have h1 : Integrable (fun x : ObsSpace 1 ↦ p x • ψ x)
          ((1 / 2 : ℝ≥0∞) • Measure.dirac x₁) :=
        (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
      rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      dsimp only [p, ψ]; cases b <;> simp [hx, hx.symm] <;> ring
    refine ⟨hint_prod, ?_⟩
    simpa only [ind, hind_val, Pi.mul_apply] using hmul
  have hsplit : (fun ω ↦ g ω (bK ω)) =
      fun ω ↦ g ω false * (if bK ω = false then 1 else 0) +
        g ω true * (if bK ω = true then 1 else 0) := by
    ext ω; cases bK ω <;> simp
  rw [hsplit, integral_add (hterm false).1 (hterm true).1, (hterm false).2, (hterm true).2]
  simp only [↓reduceIte, Bool.true_eq_false]; ring

/-- **Counterexample to unshifted `\eqref{eq:extended_wald}`**: on `TrajSpace 1` with i.i.d.
`Bernoulli(1/2)` indicators `X_n ∈ {0, 1}` and `1`-dependent stationary increments
`Z_i = 1 + 2 (X_i - X_{i-1})` (`i ≥ 2`, `E[Z_2] = 1`), the unshifted `ℱ_n`-stopping time
`τ = inf {n > 1 | 1 ≤ ∑_{i=2}^n Z_i}` satisfies `τ ≤ 4`, `E[U_τ] = 7 / 4`, `E[τ] = 19 / 8`,
and hence `E[U_τ] ≠ E[Z_2] * (E[τ] - 1)` (while the shifted identity holds at `τ + 2`). -/
theorem exists_oneDependent_wald_counterexample :
    ∃ (μ : Measure (ObsSpace 1)) (p : ObsSpace 1 → ℝ) (Z : ℕ → TrajSpace 1 → ℝ)
      (τ : TrajSpace 1 → WithTop ℕ),
      IsProbDensity μ p ∧
      (∀ i j : ℕ, 1 < Int.natAbs ((i : ℤ) - j) →
        (fun ω ↦ Z (i + 2) ω) ⟂ᵢ[iidSeqMeasure μ p] (fun ω ↦ Z (j + 2) ω)) ∧
      (∀ i, 2 ≤ i → IdentDistrib (Z i) (Z 2) (iidSeqMeasure μ p) (iidSeqMeasure μ p)) ∧
      ∫ ω, Z 2 ω ∂iidSeqMeasure μ p = 1 ∧
      IsStoppingTime (obsFiltration 1) τ ∧
      (∀ ω, τ ω ≤ (4 : WithTop ℕ)) ∧
      τ = (fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | 1 < n ∧ 1 ≤ ∑ i ∈ Finset.Icc 2 n, Z i ω})) ∧
      ∫ ω, (∑ i ∈ Finset.Icc 2 (τ ω).untopA, Z i ω) ∂iidSeqMeasure μ p = 7 / 4 ∧
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p).toReal = 19 / 8 ∧
      ∫ ω, (∑ i ∈ Finset.Icc 2 ((τ ω).untopA + 2), Z i ω) ∂iidSeqMeasure μ p =
        (∫ ω, Z 2 ω ∂iidSeqMeasure μ p) *
          ((∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p).toReal + 1) ∧
      ∫ ω, (∑ i ∈ Finset.Icc 2 (τ ω).untopA, Z i ω) ∂iidSeqMeasure μ p ≠
        (∫ ω, Z 2 ω ∂iidSeqMeasure μ p) *
          ((∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p).toReal - 1) := by
  let x₀ : ObsSpace 1 := 0
  let x₁ : ObsSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hx : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrArg (fun v : ObsSpace 1 ↦ v.ofLp 0) h; simp [x₀, x₁] at h0
  let μ : Measure (ObsSpace 1) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  let p : ObsSpace 1 → ℝ := fun x ↦ if x = x₀ then 1 else if x = x₁ then 1 else 0
  have hp : IsProbDensity μ p := twoPoint_isProbDensity hx zero_le_one zero_le_one (by norm_num)
  let P := iidSeqMeasure μ p
  let _ := hp.isProbabilityMeasure_iidSeqMeasure
  let b : ℕ → TrajSpace 1 → Bool := fun k ω ↦ if ω k = x₁ then true else false
  let X : ℕ → TrajSpace 1 → ℝ := fun n ω ↦ if seqObs 1 n ω = x₁ then 1 else 0
  let Z : ℕ → TrajSpace 1 → ℝ := fun i ω ↦ 1 + 2 * (X i ω - X (i - 1) ω)
  let U : ℕ → TrajSpace 1 → ℝ := fun n ω ↦ ∑ i ∈ Finset.Icc 2 n, Z i ω
  let τ : TrajSpace 1 → WithTop ℕ :=
    fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 < n ∧ 1 ≤ U n ω})
  have hX_meas_filt (n k : ℕ) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
      Measurable[obsFiltration 1 k] (X n) :=
    Measurable.ite
      (measurableSet_singleton x₁ |>.preimage (measurable_seqObs_obsFiltration hn1 hnk))
      measurable_const measurable_const
  have hX_meas (n : ℕ) : Measurable (X n) :=
    Measurable.ite (measurableSet_singleton x₁ |>.preimage (measurable_seqObs 1 n))
      measurable_const measurable_const
  have hZ_meas_filt (i : ℕ) (hi2 : 2 ≤ i) : Measurable[obsFiltration 1 i] (Z i) :=
    measurable_const.add (measurable_const.mul
      ((hX_meas_filt i i (by omega) le_rfl).sub (hX_meas_filt (i - 1) i (by omega) (by omega))))
  have hZ_meas (i : ℕ) : Measurable (Z i) :=
    measurable_const.add (measurable_const.mul ((hX_meas i).sub (hX_meas (i - 1))))
  have hU_tele (n : ℕ) (hn : 1 ≤ n) (ω : TrajSpace 1) :
      U n ω = ((n - 1 : ℕ) : ℝ) + 2 * (X n ω - X 1 ω) := by
    induction n, hn using Nat.le_induction with
    | base => simp [U]
    | succ n hn ih =>
      have heq : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show U (n + 1) ω = ∑ i ∈ Finset.Icc 2 (n + 1), Z i ω from rfl, heq,
        Finset.sum_insert (by simp), ← show U n ω = ∑ i ∈ Finset.Icc 2 n, Z i ω from rfl, ih]
      dsimp only [Z]; simp only [Nat.add_sub_cancel]
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
      rw [hsub]; ring
  have hτ_st : IsStoppingTime (obsFiltration 1) τ := by
    intro m
    have hU_meas (k : ℕ) : Measurable[obsFiltration 1 k] (U k) :=
      Finset.measurable_sum _ fun i hi ↦
        (hZ_meas_filt i (Finset.mem_Icc.mp hi).1).mono
          ((obsFiltration 1).mono (Finset.mem_Icc.mp hi).2) le_rfl
    have hset : {ω : TrajSpace 1 | τ ω ≤ (m : WithTop ℕ)} =
        ⋃ k ∈ Finset.Ioc 1 m, {ω | 1 ≤ U k ω} := by
      ext ω; simp only [τ, mem_ofPred_eq, mem_iUnion, Finset.mem_Ioc]; constructor
      · intro hle; by_contra! hall
        have hgt : ((m + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
          refine le_sInf ?_; rintro _ ⟨k, ⟨hk1, hkU⟩, rfl⟩
          exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hkm ↦
            not_le_of_gt (hall k ⟨hk1, hkm⟩) hkU))
        exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m))) (hgt.trans hle)
      · rintro ⟨k, ⟨hk1, hkm⟩, hkU⟩
        exact (sInf_le <| Set.mem_image_of_mem _
          (show 1 < k ∧ 1 ≤ U k ω from ⟨hk1, hkU⟩)).trans (WithTop.coe_le_coe.mpr hkm)
    change MeasurableSet[obsFiltration 1 m] {ω | τ ω ≤ (m : WithTop ℕ)}
    rw [hset]
    exact MeasurableSet.biUnion (Finset.Ioc 1 m).countable_toSet fun k hk ↦
      ((obsFiltration 1).mono (Finset.mem_Ioc.mp hk).2) _ (measurableSet_Ici.preimage (hU_meas k))
  have hτ_le4 (ω : TrajSpace 1) : τ ω ≤ (4 : WithTop ℕ) := by
    refine sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) ⟨(by norm_num : 1 < 4), ?_⟩)
    rw [hU_tele 4 (by omega) ω]; dsimp only [X]; split_ifs <;> norm_num
  have hτ_val (ω : TrajSpace 1) :
      (τ ω).untopA =
        if (b 0 ω = true ∧ b 1 ω = false) then (if b 2 ω = true then 3 else 4) else 2 := by
    have hX1 : X 1 ω = if b 0 ω then 1 else 0 := by by_cases h : ω 0 = x₁ <;> simp [X, b, h]
    have hX2 : X 2 ω = if b 1 ω then 1 else 0 := by
      by_cases h : ω 1 = x₁ <;> simp [X, b, seqObs_succ, h]
    have hX3 : X 3 ω = if b 2 ω then 1 else 0 := by
      by_cases h : ω 2 = x₁ <;> simp [X, b, seqObs_succ, h]
    have h2 : U 2 ω = 1 + 2 * ((if b 1 ω then (1 : ℝ) else 0) - if b 0 ω then 1 else 0) := by
      rw [hU_tele 2 (by omega) ω, hX1, hX2]; norm_num
    have h3 : U 3 ω = 2 + 2 * ((if b 2 ω then (1 : ℝ) else 0) - if b 0 ω then 1 else 0) := by
      rw [hU_tele 3 (by omega) ω, hX1, hX3]; norm_num
    have hge2 : ((2 : ℕ) : WithTop ℕ) ≤ τ ω := by
      refine le_sInf ?_; rintro _ ⟨n, ⟨hn1, _⟩, rfl⟩; exact WithTop.coe_le_coe.mpr hn1
    split_ifs with hcond h2c
    · have hnot2 : ¬ 1 ≤ U 2 ω := by rw [h2, hcond.1, hcond.2]; norm_num
      have h1U3 : 1 ≤ U 3 ω := by rw [h3, hcond.1, h2c]; norm_num
      have hτ3 : τ ω = ((3 : ℕ) : WithTop ℕ) := by
        refine le_antisymm (sInf_le (Set.mem_image_of_mem _ ⟨by omega, h1U3⟩)) (le_sInf ?_)
        rintro _ ⟨n, ⟨hn1, hnU⟩, rfl⟩; by_contra hn3
        have hn3' : n < 3 := not_le.mp fun h ↦ hn3 (WithTop.coe_le_coe.mpr h)
        obtain rfl : n = 2 := by omega
        exact hnot2 hnU
      rw [hτ3]; rfl
    · have hnot2 : ¬ 1 ≤ U 2 ω := by rw [h2, hcond.1, hcond.2]; norm_num
      have hnot3 : ¬ 1 ≤ U 3 ω := by rw [h3, hcond.1, Bool.eq_false_iff.mpr h2c]; norm_num
      have hτ4 : τ ω = ((4 : ℕ) : WithTop ℕ) := by
        refine le_antisymm (hτ_le4 ω) (le_sInf ?_)
        rintro _ ⟨n, ⟨hn1, hnU⟩, rfl⟩; by_contra hn4
        have hn4' : n < 4 := not_le.mp fun h ↦ hn4 (WithTop.coe_le_coe.mpr h)
        rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl <;> contradiction
      rw [hτ4]; rfl
    · have h1U2 : 1 ≤ U 2 ω := by rw [h2]; revert hcond; cases b 0 ω <;> cases b 1 ω <;> norm_num
      have hτ2 : τ ω = ((2 : ℕ) : WithTop ℕ) :=
        le_antisymm (sInf_le ⟨2, ⟨by omega, h1U2⟩, rfl⟩) hge2
      rw [hτ2]; rfl
  have hb_meas (k m : ℕ) (hkm : k < m) : Measurable[obsFiltration 1 m] (b k) :=
    Measurable.ite (measurableSet_singleton x₁ |>.preimage (measurable_eval_obsFiltration hkm))
      measurable_const measurable_const
  have hint_const_4 (F : Bool → Bool → Bool → Bool → ℝ) :
      ∫ ω, F (b 0 ω) (b 1 ω) (b 2 ω) (b 3 ω) ∂P =
        (1 / 16 : ℝ) * ∑ c₀ : Bool, ∑ c₁ : Bool, ∑ c₂ : Bool, ∑ c₃ : Bool, F c₀ c₁ c₂ c₃ := by
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun q : Bool × Bool × Bool × Bool ↦ |F q.1 q.2.1 q.2.2.1 q.2.2.2|
    have hint_f : ∀ (G : TrajSpace 1 → ℝ), Measurable G → (∀ ω, |G ω| ≤ B) → Integrable G P :=
      fun G hG hB ↦ Integrable.of_bound hG.aestronglyMeasurable B
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hB ω)
    have hbdd_F (c₀ c₁ c₂ c₃ : Bool) : |F c₀ c₁ c₂ c₃| ≤ B :=
      Finset.le_sup' (fun q : Bool × Bool × Bool × Bool ↦ |F q.1 q.2.1 q.2.2.1 q.2.2.2|)
        (Finset.mem_univ (c₀, c₁, c₂, c₃))
    have hm3 (c₃ : Bool) : Measurable[obsFiltration 1 3]
        (fun ω ↦ F (b 0 ω) (b 1 ω) (b 2 ω) c₃) :=
      (measurable_of_countable fun q : Bool × Bool × Bool ↦ F q.1 q.2.1 q.2.2 c₃).comp
        ((hb_meas 0 3 (by omega)).prodMk ((hb_meas 1 3 (by omega)).prodMk (hb_meas 2 3 (by omega))))
    have hm2 (c₃ c₂ : Bool) : Measurable[obsFiltration 1 2] (fun ω ↦ F (b 0 ω) (b 1 ω) c₂ c₃) :=
      (measurable_of_countable fun q : Bool × Bool ↦ F q.1 q.2 c₂ c₃).comp
        ((hb_meas 0 2 (by omega)).prodMk (hb_meas 1 2 (by omega)))
    have hm1 (c₃ c₂ c₁ : Bool) : Measurable[obsFiltration 1 1] (fun ω ↦ F (b 0 ω) c₁ c₂ c₃) :=
      (measurable_of_countable fun c₀ : Bool ↦ F c₀ c₁ c₂ c₃).comp (hb_meas 0 1 (by omega))
    have hstep3 := integral_oneStep_twoPoint hx hp 3
      (g := fun ω c₃ ↦ F (b 0 ω) (b 1 ω) (b 2 ω) c₃)
      (fun c₃ ↦ hint_f _ ((hm3 c₃).mono ((obsFiltration 1).le 3) le_rfl) fun _ ↦ hbdd_F _ _ _ _)
      hm3
    have hstep2 (c₃ : Bool) := integral_oneStep_twoPoint hx hp 2
      (g := fun ω c₂ ↦ F (b 0 ω) (b 1 ω) c₂ c₃)
      (fun c₂ ↦ hint_f _ ((hm2 c₃ c₂).mono ((obsFiltration 1).le 2) le_rfl) fun _ ↦ hbdd_F _ _ _ _)
      (hm2 c₃)
    have hstep1 (c₃ c₂ : Bool) := integral_oneStep_twoPoint hx hp 1
      (g := fun ω c₁ ↦ F (b 0 ω) c₁ c₂ c₃)
      (fun c₁ ↦ hint_f _ ((hm1 c₃ c₂ c₁).mono ((obsFiltration 1).le 1) le_rfl)
        fun _ ↦ hbdd_F _ _ _ _) (hm1 c₃ c₂)
    have hstep0 (c₃ c₂ c₁ : Bool) := integral_oneStep_twoPoint hx hp 0
      (g := fun (_ : TrajSpace 1) c₀ ↦ F c₀ c₁ c₂ c₃) (fun _ ↦ integrable_const _)
      (fun c₀ ↦ (measurable_const :
        Measurable[obsFiltration 1 0] (fun _ : TrajSpace 1 ↦ F c₀ c₁ c₂ c₃)))
    change ∫ ω, F (b 0 ω) (b 1 ω) (b 2 ω) (b 3 ω) ∂P = _
    rw [hstep3, hstep2 false, hstep2 true, hstep1 false false, hstep1 false true,
      hstep1 true false, hstep1 true true]
    dsimp only [b]
    simp_rw [hstep0, integral_const, probReal_univ, smul_eq_mul, one_mul, Fintype.sum_bool]
    ring
  have h1dep : ∀ i j : ℕ, 1 < Int.natAbs ((i : ℤ) - j) →
      (fun ω ↦ Z (i + 2) ω) ⟂ᵢ[P] (fun ω ↦ Z (j + 2) ω) := by
    intro i j hij
    let S : Finset ℕ := Finset.Icc i (i + 1)
    let T : Finset ℕ := Finset.Icc j (j + 1)
    have hST : Disjoint S T := Finset.disjoint_left.mpr fun t htS htT ↦ by
      rcases Finset.mem_Icc.mp htS with ⟨_, _⟩; rcases Finset.mem_Icc.mp htT with ⟨_, _⟩; omega
    let mkF (k : ℕ) (U : Finset ℕ) (h1 : k + 1 ∈ U) (h0 : k ∈ U) : (U → ObsSpace 1) → ℝ :=
      fun u ↦ 1 + 2 * ((if u ⟨k + 1, h1⟩ = x₁ then (1 : ℝ) else 0) -
        if u ⟨k, h0⟩ = x₁ then 1 else 0)
    have hmkF (k : ℕ) (U : Finset ℕ) (h1 : k + 1 ∈ U) (h0 : k ∈ U) : Measurable (mkF k U h1 h0) :=
      measurable_const.add (measurable_const.mul
        ((Measurable.ite (measurableSet_singleton x₁ |>.preimage
            (measurable_pi_apply (⟨k + 1, h1⟩ : U))) measurable_const measurable_const).sub
        (Measurable.ite (measurableSet_singleton x₁ |>.preimage
            (measurable_pi_apply (⟨k, h0⟩ : U))) measurable_const measurable_const)))
    have hcomp (k : ℕ) (U : Finset ℕ) (h1 : k + 1 ∈ U) (h0 : k ∈ U) :
        (fun ω ↦ Z (k + 2) ω) = mkF k U h1 h0 ∘ (fun ω (r : U) ↦ ω r.1) := by
      ext ω; dsimp only [mkF, Function.comp_apply, Z, X]
      rw [seqObs_succ, seqObs_def, show k + 2 - 1 - 1 = k by omega]
    rw [hcomp i S (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
      hcomp j T (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    exact ((iIndepFun_iidSeqMeasure hp).indepFun_finset S T hST measurable_pi_apply).comp
      (hmkF i S _ _) (hmkF j T _ _)
  have hstat : ∀ i, 2 ≤ i → IdentDistrib (Z i) (Z 2) P P := by
    intro i hi2
    have hcomp : Z i = Z 2 ∘ seqShift (i - 2) := by
      ext ω
      have h1 : seqObs 1 i ω = seqObs 1 2 (seqShift (i - 2) ω) := by
        change ω (i - 1) = ω (i - 2 + (2 - 1)); congr 1; omega
      have h2 : seqObs 1 (i - 1) ω = seqObs 1 1 (seqShift (i - 2) ω) := rfl
      dsimp only [Function.comp_apply, Z, X]; rw [h1, h2]
    rw [hcomp]
    exact IdentDistrib.comp ⟨(measurable_seqShift (i - 2)).aemeasurable, aemeasurable_id,
      by simpa using map_seqShift_iidSeqMeasure hp (i - 2)⟩ (hZ_meas 2)
  have hZ2_mean : ∫ ω, Z 2 ω ∂P = 1 := by
    let F_Z : Bool → Bool → Bool → Bool → ℝ := fun c₀ c₁ _ _ ↦
      (1 : ℝ) + 2 * ((if c₁ then 1 else 0) - (if c₀ then 1 else 0))
    have heq : Z 2 = fun ω ↦ F_Z (b 0 ω) (b 1 ω) (b 2 ω) (b 3 ω) := by
      ext ω; by_cases h0 : ω 0 = x₁ <;> by_cases h1 : ω 1 = x₁ <;>
        simp [F_Z, Z, X, b, seqObs_def, h0, h1]
    rw [heq, hint_const_4]; dsimp only [F_Z]; simp only [Fintype.sum_bool]; norm_num
  have hU_τ_int : ∫ ω, U (τ ω).untopA ω ∂P = 7 / 4 := by
    let F_U : Bool → Bool → Bool → Bool → ℝ := fun c₀ c₁ c₂ c₃ ↦
      if (c₀ = true ∧ c₁ = false) then
        (if c₂ = true then 2 else 3 + 2 * ((if c₃ then (1 : ℝ) else 0) - 1))
      else 1 + 2 * ((if c₁ then 1 else 0) - (if c₀ then 1 else 0))
    have heq : (fun ω ↦ U (τ ω).untopA ω) = fun ω ↦ F_U (b 0 ω) (b 1 ω) (b 2 ω) (b 3 ω) := by
      ext ω
      have h1le : 1 ≤ (τ ω).untopA := by rw [hτ_val]; split_ifs <;> norm_num
      rw [hU_tele _ h1le ω, hτ_val ω]
      by_cases h0 : ω 0 = x₁ <;> by_cases h1 : ω 1 = x₁ <;>
        by_cases h2 : ω 2 = x₁ <;> by_cases h3 : ω 3 = x₁ <;>
        simp [F_U, X, b, seqObs_def, h0, h1, h2, h3]
    rw [heq, hint_const_4]; dsimp only [F_U]; simp only [Fintype.sum_bool]; norm_num
  have hτ_real_int : (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal = 19 / 8 := by
    let F_τ : Bool → Bool → Bool → Bool → ℝ := fun c₀ c₁ c₂ _ ↦
      if (c₀ = true ∧ c₁ = false) then (if c₂ = true then 3 else 4) else 2
    have hboch : ∫ ω, ((τ ω).untopA : ℝ) ∂P = 19 / 8 := by
      have heq : (fun ω ↦ ((τ ω).untopA : ℝ)) = fun ω ↦ F_τ (b 0 ω) (b 1 ω) (b 2 ω) (b 3 ω) := by
        ext ω; rw [hτ_val ω]; dsimp only [F_τ]; split_ifs <;> norm_num
      rw [heq, hint_const_4]; dsimp only [F_τ]; simp only [Fintype.sum_bool]; norm_num
    rw [← (hτ_st.integral_untopA_eq_toReal_lintegral_of_le (P := P) hτ_le4).2, hboch]
  have hU_shift_int : ∫ ω, U ((τ ω).untopA + 2) ω ∂P = 1 * (19 / 8 + 1) := by
    have hτ_int_real := (hτ_st.integral_untopA_eq_toReal_lintegral_of_le (P := P) hτ_le4).1
    have hτ_boch : ∫ ω, ((τ ω).untopA : ℝ) ∂P = 19 / 8 := by
      rw [(hτ_st.integral_untopA_eq_toReal_lintegral_of_le (P := P) hτ_le4).2, hτ_real_int]
    have hX1_int : Integrable (X 1) P :=
      Integrable.of_bound (hX_meas 1).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by dsimp only [X]; split_ifs <;> norm_num)
    have hX1_val : ∫ ω, X 1 ω ∂P = 1 / 2 := by
      let F_X1 : Bool → Bool → Bool → Bool → ℝ := fun c₀ _ _ _ ↦ if c₀ then 1 else 0
      have heq : X 1 = fun ω ↦ F_X1 (b 0 ω) (b 1 ω) (b 2 ω) (b 3 ω) := by
        ext ω; by_cases h0 : ω 0 = x₁ <;> simp [F_X1, X, b, h0]
      rw [heq, hint_const_4]; dsimp only [F_X1]; simp only [Fintype.sum_bool]; norm_num
    have hτ_filt (m K : ℕ) (hmK : m ≤ K) :
        Measurable[obsFiltration 1 K] (fun ω ↦ if (τ ω).untopA = m then (1 : ℝ) else 0) := by
      have hset : {ω : TrajSpace 1 | (τ ω).untopA = m} = {ω | τ ω = (m : WithTop ℕ)} := by
        ext ω; simp only [mem_ofPred_eq]; constructor
        · intro h; cases hτ : τ ω with
          | top => have hle := hτ_le4 ω; rw [hτ] at hle; exact absurd hle (by decide)
          | coe k => rw [hτ] at h; exact congrArg WithTop.some h
        · intro h; rw [h]; rfl
      exact Measurable.ite (hset ▸ ((obsFiltration 1).mono hmK) _ (hτ_st.measurableSet_eq m))
        measurable_const measurable_const
    have hX_shift_piece (m K : ℕ) (hKm : K + 1 = m + 2)
        (hm_meas : Measurable[obsFiltration 1 K]
          (fun ω ↦ if (τ ω).untopA = m then (1 : ℝ) else 0)) :
        Integrable (fun ω ↦ (if (τ ω).untopA = m then (1 : ℝ) else 0) * X (m + 2) ω) P ∧
        ∫ ω, (if (τ ω).untopA = m then (1 : ℝ) else 0) * X (m + 2) ω ∂P =
          (1 / 2 : ℝ) * ∫ ω, (if (τ ω).untopA = m then (1 : ℝ) else 0) ∂P := by
      let ind : TrajSpace 1 → ℝ := fun ω ↦ if (τ ω).untopA = m then 1 else 0
      have hind_meas : Measurable ind := hm_meas.mono ((obsFiltration 1).le K) le_rfl
      have hind_int : Integrable ind P :=
        Integrable.of_bound hind_meas.aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by dsimp only [ind]; split_ifs <;> norm_num)
      have hpeel := integral_oneStep_twoPoint hx hp K
        (g := fun ω c ↦ ind ω * (if c then 1 else 0))
        (fun c ↦ hind_int.mul_const _) (fun c ↦ hm_meas.mul_const _)
      have heq_f : (fun ω ↦ ind ω * (if b K ω then (1 : ℝ) else 0)) =
          fun ω ↦ ind ω * X (m + 2) ω := by
        ext ω; dsimp only [ind, b, X]; rw [seqObs_def]
        congr 1; by_cases h : ω K = x₁ <;> simp [show m + 2 - 1 = K by omega, h]
      have hprod_int : Integrable (fun ω ↦ ind ω * X (m + 2) ω) P := by
        have hX_int_m : Integrable (X (m + 2)) P :=
          Integrable.of_bound (hX_meas (m + 2)).aestronglyMeasurable 1
            (Eventually.of_forall fun ω ↦ by dsimp only [X]; split_ifs <;> norm_num)
        have hb : ∀ᵐ ω ∂P, ‖ind ω‖ ≤ (1 : ℝ) := Eventually.of_forall fun ω ↦ by
          dsimp only [ind]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num
        simpa only [mul_comm] using hX_int_m.bdd_mul hind_meas.aestronglyMeasurable hb
      refine ⟨hprod_int, ?_⟩
      rw [← heq_f]
      change ∫ ω, ind ω * (if (if ω K = x₁ then true else false) then 1 else 0) ∂P = _
      rw [hpeel]; simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, integral_zero, mul_one]; ring
    have hp2 := hX_shift_piece 2 3 rfl (hτ_filt 2 3 (by omega))
    have hp3 := hX_shift_piece 3 4 rfl (hτ_filt 3 4 (by omega))
    have hp4 := hX_shift_piece 4 5 rfl (hτ_filt 4 5 (by omega))
    have hcases : ∀ ω, (τ ω).untopA = 2 ∨ (τ ω).untopA = 3 ∨ (τ ω).untopA = 4 := fun ω ↦ by
      rw [hτ_val]; split_ifs <;> simp
    have hdecomp : (fun ω ↦ X ((τ ω).untopA + 2) ω) =
        fun ω ↦ (if (τ ω).untopA = 2 then (1 : ℝ) else 0) * X 4 ω +
          (if (τ ω).untopA = 3 then 1 else 0) * X 5 ω +
          (if (τ ω).untopA = 4 then 1 else 0) * X 6 ω := by
      ext ω; rcases hcases ω with h | h | h <;> simp [h]
    have hX_tau_int : Integrable (fun ω ↦ X ((τ ω).untopA + 2) ω) P := by
      rw [hdecomp]; exact (hp2.1.add hp3.1).add hp4.1
    have hX_tau_val : ∫ ω, X ((τ ω).untopA + 2) ω ∂P = 1 / 2 := by
      have h_int_ind (m : ℕ) : Integrable (fun ω ↦ if (τ ω).untopA = m then (1 : ℝ) else 0) P :=
        Integrable.of_bound
          (((hτ_filt m m le_rfl).mono ((obsFiltration 1).le m) le_rfl).aestronglyMeasurable)
          1 (Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)
      have hsum_ind : (fun ω ↦ (if (τ ω).untopA = 2 then (1 : ℝ) else 0) +
          (if (τ ω).untopA = 3 then 1 else 0) +
          (if (τ ω).untopA = 4 then 1 else 0)) = fun _ ↦ 1 := by
        ext ω; rcases hcases ω with h | h | h <;> simp [h]
      have ha1 := integral_add (h_int_ind 2) (h_int_ind 3)
      have ha2 := integral_add ((h_int_ind 2).add (h_int_ind 3)) (h_int_ind 4)
      simp only [Pi.add_apply] at ha1 ha2
      rw [hsum_ind, integral_const, probReal_univ, smul_eq_mul, mul_one] at ha2
      have h1 : (∫ ω, (if (τ ω).untopA = 2 then (1 : ℝ) else 0) ∂P) +
          (∫ ω, (if (τ ω).untopA = 3 then (1 : ℝ) else 0) ∂P) +
          (∫ ω, (if (τ ω).untopA = 4 then (1 : ℝ) else 0) ∂P) = 1 := by linarith
      have hb1 := integral_add hp2.1 hp3.1
      have hb2 := integral_add (hp2.1.add hp3.1) hp4.1
      simp only [Pi.add_apply, show (2 + 2 : ℕ) = 4 from rfl, show (3 + 2 : ℕ) = 5 from rfl,
        show (4 + 2 : ℕ) = 6 from rfl] at hb1 hb2
      rw [hdecomp]; linarith [hp2.2, hp3.2, hp4.2]
    have heq_U : (fun ω ↦ U ((τ ω).untopA + 2) ω) =
        fun ω ↦ (((τ ω).untopA : ℝ) + 1) + 2 * (X ((τ ω).untopA + 2) ω - X 1 ω) := by
      ext ω; rw [hU_tele _ (by omega) ω]
      have hsub : (((τ ω).untopA + 2 - 1 : ℕ) : ℝ) = ((τ ω).untopA : ℝ) + 1 := by
        rw [show (τ ω).untopA + 2 - 1 = (τ ω).untopA + 1 by omega]; push_cast; ring
      rw [hsub]
    have hi1 := integral_add hτ_int_real (integrable_const (1 : ℝ))
    have hi2 := integral_sub hX_tau_int hX1_int
    have hi3 := integral_const_mul (μ := P) (2 : ℝ) (fun ω ↦ X ((τ ω).untopA + 2) ω - X 1 ω)
    have hi4 := integral_add (hτ_int_real.add (integrable_const (1 : ℝ)))
      ((hX_tau_int.sub hX1_int).const_mul 2)
    simp only [Pi.add_apply, Pi.sub_apply, integral_const, probReal_univ, smul_eq_mul, mul_one]
      at hi1 hi2 hi3 hi4
    rw [heq_U, hi4, hi1, hi3, hi2]; linarith
  refine ⟨μ, p, Z, τ, hp, h1dep, hstat, hZ2_mean, hτ_st, hτ_le4, rfl, hU_τ_int, hτ_real_int, ?_, ?_⟩
  · rw [hZ2_mean, hτ_real_int, hU_shift_int]
  · rw [hZ2_mean, hU_τ_int, hτ_real_int]; norm_num

private lemma twoPoint_isFiniteMeasure (x₀ x₁ : ObsSpace 1) :
    IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁) :=
  ⟨by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
    simp⟩

private lemma twoPoint_kl_ne_top {x₀ x₁ : ObsSpace 1} (hx : x₀ ≠ x₁) {q₀ q₁ r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hp : IsProbDensity ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁)
      (fun x ↦ if x = x₀ then q₀ else if x = x₁ then q₁ else 0))
    (hp₀ : IsProbDensity ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁)
      (fun x ↦ if x = x₀ then r₀ else if x = x₁ then r₁ else 0)) :
    densityKLDiv ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁)
      (fun x ↦ if x = x₀ then q₀ else if x = x₁ then q₁ else 0)
      (fun x ↦ if x = x₀ then r₀ else if x = x₁ then r₁ else 0) ≠ ⊤ := by
  let μ : Measure (ObsSpace 1) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  let _ := twoPoint_isFiniteMeasure x₀ x₁
  let p₁ : ObsSpace 1 → ℝ := fun x ↦ if x = x₀ then q₀ else if x = x₁ then q₁ else 0
  let p₀ : ObsSpace 1 → ℝ := fun x ↦ if x = x₀ then r₀ else if x = x₁ then r₁ else 0
  let _ := hp.isProbabilityMeasure_densityMeasure
  let _ := hp₀.isProbabilityMeasure_densityMeasure
  have hac : densityMeasure μ p₁ ≪ densityMeasure μ p₀ := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
    rw [densityMeasure_def, withDensity_apply _ hA] at hA0 ⊢
    have hae := (lintegral_eq_zero_iff' (hp₀.measurable.ennreal_ofReal.aemeasurable)).mp hA0
    have hae' : ∀ᵐ x ∂μ.restrict A, ENNReal.ofReal (p₁ x) = 0 := by
      filter_upwards [hae] with x hxA
      by_cases h0 : x = x₀
      · simp only [h0, ↓reduceIte] at hxA
        exact absurd hxA (ENNReal.ofReal_pos.mpr hr₀).ne'
      · by_cases h1 : x = x₁
        · simp only [h1, hx.symm, ↓reduceIte] at hxA
          exact absurd hxA (ENNReal.ofReal_pos.mpr hr₁).ne'
        · simp [p₁, h0, h1]
    exact lintegral_eq_zero_iff' hp.measurable.ennreal_ofReal.aemeasurable |>.mpr hae'
  have hint_kl : Integrable (llr (densityMeasure μ p₁) (densityMeasure μ p₀))
      (densityMeasure μ p₁) := by
    let B : ℝ := max |Real.log (q₀ / r₀)| |Real.log (q₁ / r₁)|
    have hlog_eq : (fun x ↦ Real.log (p₁ x / p₀ x)) =ᵐ[densityMeasure μ p₁]
        llr (densityMeasure μ p₁) (densityMeasure μ p₀) := by
      have hp_rn := densityMeasure_absolutelyContinuous μ p₁ |>.ae_le
        (Measure.rnDeriv_withDensity μ hp.measurable.ennreal_ofReal)
      have hq_rn := densityMeasure_absolutelyContinuous μ p₁ |>.ae_le
        (Measure.rnDeriv_withDensity μ hp₀.measurable.ennreal_ofReal)
      have hmul := densityMeasure_absolutelyContinuous μ p₁ |>.ae_le
        (Measure.rnDeriv_mul_rnDeriv (κ := μ) hac)
      have hp1_pos := ae_pos_of_isProbDensity hp
      have hp0_pos : ∀ᵐ x ∂densityMeasure μ p₁, 0 < p₀ x :=
        hac.ae_le (ae_pos_of_isProbDensity hp₀)
      filter_upwards [hmul, hp_rn, hq_rn, hp1_pos, hp0_pos] with x hmulx hpx hqx hp1x hp0x
      change (densityMeasure μ p₁).rnDeriv (densityMeasure μ p₀) x *
        (densityMeasure μ p₀).rnDeriv μ x = (densityMeasure μ p₁).rnDeriv μ x at hmulx
      rw [show (densityMeasure μ p₀).rnDeriv μ x = ENNReal.ofReal (p₀ x) from hqx,
        show (densityMeasure μ p₁).rnDeriv μ x = ENNReal.ofReal (p₁ x) from hpx, mul_comm] at hmulx
      have hrn : (densityMeasure μ p₁).rnDeriv (densityMeasure μ p₀) x =
          ENNReal.ofReal (p₁ x / p₀ x) := by
        rw [ENNReal.ofReal_div_of_pos hp0x,
          ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hp0x).ne' ENNReal.ofReal_ne_top]
        exact hmulx
      rw [llr_def]; dsimp only; rw [hrn, ENNReal.toReal_ofReal (div_pos hp1x hp0x).le]
    have hbdd : Integrable (fun x ↦ Real.log (p₁ x / p₀ x)) (densityMeasure μ p₁) := by
      refine Integrable.of_bound
        ((Real.measurable_log.comp (hp.measurable.div hp₀.measurable)).aestronglyMeasurable) B ?_
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs]; dsimp only [p₁, p₀]
      split_ifs with h0 h1
      · exact le_max_left _ _
      · exact le_max_right _ _
      · simp [B]
    exact hbdd.congr hlog_eq
  rw [densityKLDiv_def, InformationTheory.klDiv_ne_top_iff]
  exact ⟨hac, hint_kl⟩

/-- **Counterexample to `\eqref{delay:bd_wla}` (`\label{lem:delay_wla}` without true LLR second
moment)**: even for the exact oracle estimator `T w _ = p₁` (so `C₁ = C₂ = 0`, `L_i = 0`, and
`Î = I`), on a two-point space with `p₁(x₁) = 1/8` and `p₀(x₁) = 2^{-24}`, for **every** window
length `w ≥ 1`, the NWLA stopping time at `b = 1` satisfies
`I⁻¹ (1 + w * I + I) < E_1[τ̄(1)]`, refuting `\eqref{delay:bd_wla}` and
`\eqref{eq:delay_overshoot_bound}` for arbitrarily large `w`. -/
theorem exists_delay_bd_wla_counterexample :
    ∃ (μ : Measure (ObsSpace 1)) (p₀ p₁ : ObsSpace 1 → ℝ)
      (T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ),
      IsProbDensity μ p₀ ∧
      IsProbDensity μ p₁ ∧
      densityKLDiv μ p₁ p₀ ≠ ⊤ ∧
      0 < (densityKLDiv μ p₁ p₀).toReal ∧
      IsLOODensityEstimator μ T ∧
      (∀ C₁ β₁ : ℝ, 0 ≤ C₁ → SatisfiesWindowKLBound μ p₁ T C₁ β₁) ∧
      (∀ C₂ β₂ : ℝ, 0 ≤ C₂ → SatisfiesWindowMomentTwoBound μ p₁ T C₂ β₂) ∧
      ∀ (w : ℕ), 1 ≤ w →
        (∀ n, w < n → ∀ᵐ ω ∂iidSeqMeasure μ p₀, 0 < windowEstimate T w n ω (seqObs 1 n ω)) ∧
        nwlaMeanDrift μ p₀ p₁ T w = (densityKLDiv μ p₁ p₀).toReal ∧
        ENNReal.ofReal ((nwlaMeanDrift μ p₀ p₁ T w)⁻¹ *
          (1 + (w : ℝ) * nwlaMeanDrift μ p₀ p₁ T w + (densityKLDiv μ p₁ p₀).toReal)) <
          ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T w 1 ω) ∂iidSeqMeasure μ p₁ := by
  let x₀ : ObsSpace 1 := 0
  let x₁ : ObsSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hx : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrArg (fun v : ObsSpace 1 ↦ v.ofLp 0) h; simp [x₀, x₁] at h0
  let μ : Measure (ObsSpace 1) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  let _ := twoPoint_isFiniteMeasure x₀ x₁
  let ε₀ : ℝ := (2 : ℝ)⁻¹ ^ 24
  let r₀ : ℝ := 2 - ε₀
  let q₀ : ℝ := 15 / 8
  let q₁ : ℝ := 1 / 8
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀, ε₀]; norm_num
  have hr₀_gt : 15 / 8 < r₀ := by dsimp only [r₀, ε₀]; norm_num
  let p₀ : ObsSpace 1 → ℝ := fun x ↦ if x = x₀ then r₀ else if x = x₁ then ε₀ else 0
  let p₁ : ObsSpace 1 → ℝ := fun x ↦ if x = x₀ then q₀ else if x = x₁ then q₁ else 0
  have hp₀ : IsProbDensity μ p₀ :=
    twoPoint_isProbDensity hx hr₀_pos.le hε₀_pos.le (by dsimp only [r₀]; ring)
  have hp₁ : IsProbDensity μ p₁ :=
    twoPoint_isProbDensity hx (by dsimp only [q₀]; norm_num) (by dsimp only [q₁]; norm_num)
      (by dsimp only [q₀, q₁]; norm_num)
  have hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤ :=
    twoPoint_kl_ne_top hx hr₀_pos hε₀_pos hp₁ hp₀
  let T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ := fun _ _ ↦ p₁
  have hT : IsLOODensityEstimator μ T := fun w _ ↦
    ⟨hp₁.measurable.comp measurable_snd, fun _ ↦ hp₁⟩
  have hKL_bound : ∀ C₁ β₁ : ℝ, 0 ≤ C₁ → SatisfiesWindowKLBound μ p₁ T C₁ β₁ := by
    intro C₁ β₁ _
    rw [satisfiesWindowKLBound_iff]
    refine Eventually.of_forall fun w n _ ↦ ?_
    have hkl0 : klLoss μ p₁ T w n = 0 := by
      rw [klLoss_def]
      have hwin : ∀ ω, windowEstimate T w n ω = p₁ := fun _ ↦ rfl
      simp_rw [hwin, hp₁.densityKLDiv_self, lintegral_zero]
    rw [hkl0]; exact bot_le
  have hM2_bound : ∀ C₂ β₂ : ℝ, 0 ≤ C₂ → SatisfiesWindowMomentTwoBound μ p₁ T C₂ β₂ := by
    intro C₂ β₂ _
    rw [satisfiesWindowMomentTwoBound_iff]
    refine Eventually.of_forall fun w n _ ↦ ⟨?_, ?_⟩
    · have hp1_ae := ae_pos_of_isProbDensity hp₁
      rw [← map_seqObs_iidSeqMeasure hp₁ n] at hp1_ae
      exact (ae_map_iff (measurable_seqObs 1 n).aemeasurable
        (measurableSet_Ioi.preimage hp₁.measurable)).mp hp1_ae
    · have hzero : (fun ω : TrajSpace 1 ↦
          ENNReal.ofReal ((Real.log (p₁ (seqObs 1 n ω) /
            windowEstimate T w n ω (seqObs 1 n ω))) ^ 2)) = fun _ ↦ 0 := by
        ext ω
        have hwin : windowEstimate T w n ω = p₁ := rfl
        rw [hwin]
        by_cases hpz : p₁ (seqObs 1 n ω) = 0
        · simp [hpz]
        · simp [div_self hpz]
      rw [hzero, lintegral_zero]; exact bot_le
  have hpos₀ : ∀ (w n : ℕ), w < n → ∀ᵐ ω ∂iidSeqMeasure μ p₀,
      0 < windowEstimate T w n ω (seqObs 1 n ω) := by
    intro w n _
    have hwin : ∀ ω, windowEstimate T w n ω = p₁ := fun _ ↦ rfl
    simp_rw [hwin]
    have hs : MeasurableSet {x : ObsSpace 1 | ¬ 0 < p₁ x} :=
      (measurableSet_Ioi.preimage hp₁.measurable).compl
    rw [← ae_map_iff (measurable_seqObs 1 n).aemeasurable
      (measurableSet_lt measurable_const hp₁.measurable), map_seqObs_iidSeqMeasure hp₀ n, ae_iff,
      densityMeasure_def, withDensity_apply _ hs]
    have hsub : {x : ObsSpace 1 | ¬ 0 < p₁ x} ∩ {x | x = x₀ ∨ x = x₁} = ∅ := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, not_lt, mem_empty_iff_false, iff_false,
        not_and]
      intro hle hx01
      rcases hx01 with rfl | rfl
      · dsimp only [p₁, q₀] at hle; simp at hle; norm_num at hle
      · dsimp only [p₁, q₁] at hle; simp [hx.symm] at hle; norm_num at hle
    have hset : (μ.restrict {x | ¬ 0 < p₁ x}) {x | ENNReal.ofReal (p₀ x) ≠ 0} = 0 := by
      rw [Measure.restrict_apply' hs]
      have hemp : {x | ENNReal.ofReal (p₀ x) ≠ 0} ∩ {x | ¬ 0 < p₁ x} = ∅ := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx0 hxn
        have hx0' : p₀ x ≠ 0 := fun hp0z ↦ hx0 (by simp [hp0z])
        have hx01 : x = x₀ ∨ x = x₁ := by
          by_contra hnot; push Not at hnot
          exact hx0' (by dsimp only [p₀]; simp [hnot.1, hnot.2])
        have hmem' : x ∈ ({x | ¬ 0 < p₁ x} ∩ {x | x = x₀ ∨ x = x₁}) := ⟨hxn, hx01⟩
        rwa [hsub] at hmem'
      rw [hemp, measure_empty]
    have hae : (fun x ↦ ENNReal.ofReal (p₀ x)) =ᵐ[μ.restrict {x | ¬ 0 < p₁ x}] 0 := by
      rw [EventuallyEq, ae_iff]; exact hset
    exact (lintegral_congr_ae hae).trans lintegral_zero
  have hI_val : (densityKLDiv μ p₁ p₀).toReal =
      (q₀ / 2) * Real.log (q₀ / r₀) + (q₁ / 2) * Real.log (q₁ / ε₀) := by
    rw [toReal_densityKLDiv_eq_setIntegral_support hp₁ hp₀ hI_fin,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx_s ↦ by
        rw [Function.notMem_support.mp hx_s, mul_zero]]
    have h0 : Integrable (fun x : ObsSpace 1 ↦ Real.log (p₁ x / p₀ x) * p₁ x)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
    have h1 : Integrable (fun x : ObsSpace 1 ↦ Real.log (p₁ x / p₀ x) * p₁ x)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac x₁) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
    dsimp only [μ]
    rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    dsimp only [p₁, p₀]; simp only [hx.symm, ↓reduceIte, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]; ring
  have hlog_q₀ : -(1 / 15 : ℝ) ≤ Real.log (q₀ / r₀) ∧ Real.log (q₀ / r₀) < 0 := by
    have hlt1 : q₀ / r₀ < 1 := (div_lt_one hr₀_pos).mpr hr₀_gt
    have hq₀_pos : 0 < q₀ := by dsimp only [q₀]; norm_num
    have hinv : 1 - (q₀ / r₀)⁻¹ ≤ Real.log (q₀ / r₀) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos hq₀_pos hr₀_pos))
      rw [Real.log_inv] at h1; linarith
    have hinv_le : (q₀ / r₀)⁻¹ ≤ 16 / 15 := by
      rw [inv_div, div_le_iff₀ hq₀_pos]
      dsimp only [q₀, r₀, ε₀]; norm_num
    exact ⟨by linarith, Real.log_neg (div_pos hq₀_pos hr₀_pos) hlt1⟩
  have hlog_q₁ : Real.log (q₁ / ε₀) = 21 * Real.log 2 := by
    have hpow : q₁ / ε₀ = (2 : ℝ) ^ (21 : ℕ) := by dsimp only [q₁, ε₀]; norm_num
    rw [hpow, Real.log_pow, Nat.cast_ofNat]
  have hI_gt : (4 / 5 : ℝ) < (densityKLDiv μ p₁ p₀).toReal := by
    rw [hI_val, hlog_q₁]
    have hlog2 := Real.log_two_gt_d9
    have hq₀ : q₀ / 2 = 15 / 16 := by dsimp only [q₀]; norm_num
    have hq₁ : q₁ / 2 = 1 / 16 := by dsimp only [q₁]; norm_num
    rw [hq₀, hq₁]
    nlinarith [hlog_q₀.1]
  have hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal := by linarith
  refine ⟨μ, p₀, p₁, T, hp₀, hp₁, hI_fin, hI_pos, hT, hKL_bound, hM2_bound, ?_⟩
  intro w hw
  have hdrift_eq : nwlaMeanDrift μ p₀ p₁ T w = (densityKLDiv μ p₁ p₀).toReal := by
    rw [nwlaMeanDrift_def]
    let φ : ObsSpace 1 → ℝ := fun x ↦ Real.log (p₁ x / p₀ x)
    have hφ_meas : Measurable φ := Real.measurable_log.comp (hp₁.measurable.div hp₀.measurable)
    have heq : (fun ω : TrajSpace 1 ↦ nwlaIncrement p₀ T w (w + 1) ω) =
        fun ω ↦ φ (seqObs 1 (w + 1) ω) := by
      ext ω; rw [nwlaIncrement_apply]; rfl
    have hmap := integral_map (μ := iidSeqMeasure μ p₁)
      (measurable_seqObs 1 (w + 1)).aemeasurable hφ_meas.aestronglyMeasurable
    rw [map_seqObs_iidSeqMeasure hp₁ (w + 1)] at hmap
    rw [heq, ← hmap]
    exact (toReal_densityKLDiv_eq_integral hp₁ hp₀ hI_fin).2.symm
  have hRHS_lt : (nwlaMeanDrift μ p₀ p₁ T w)⁻¹ *
      (1 + (w : ℝ) * nwlaMeanDrift μ p₀ p₁ T w + (densityKLDiv μ p₁ p₀).toReal) < (w : ℝ) + 4 := by
    rw [hdrift_eq]
    have hinv : (densityKLDiv μ p₁ p₀).toReal⁻¹ < 5 / 4 :=
      (inv_lt_comm₀ hI_pos (by norm_num)).mpr (by linarith)
    calc (densityKLDiv μ p₁ p₀).toReal⁻¹ *
          (1 + (w : ℝ) * (densityKLDiv μ p₁ p₀).toReal + (densityKLDiv μ p₁ p₀).toReal)
        = (w : ℝ) + ((densityKLDiv μ p₁ p₀).toReal⁻¹ + 1) := by
          field_simp [hI_pos.ne']; ring
      _ < (w : ℝ) + 4 := by linarith
  let P₁ := iidSeqMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let τ := nwlaStoppingTime p₀ T w 1
  have hτ_meas : Measurable τ := by
    have hst := isStoppingTime_nwlaStoppingTime hp₀.measurable hT hw 1
    exact measurable_of_Iic fun k ↦ match k with
      | ⊤ => by simp
      | (n : ℕ) => (obsFiltration 1).le n _ (hst n)
  have hpre_w (k : ℕ) (hkw : k < w) :
      P₁ {ω : TrajSpace 1 | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} = 1 := by
    have huniv : {ω : TrajSpace 1 | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} = univ := by
      refine eq_univ_of_forall fun ω ↦ show ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω from le_sInf ?_
      rintro _ ⟨n, ⟨hwn, _⟩, rfl⟩
      exact Nat.cast_le.mpr (by omega)
    rw [huniv, measure_univ]
  have hpoint (k : ℕ) :
      {ω : TrajSpace 1 | ∀ j ∈ Finset.Ico w (w + k), ω j = x₀} ⊆
        {ω : TrajSpace 1 | ((w + k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
    intro ω hω
    dsimp only [τ]
    rw [mem_ofPred_eq, nwlaStoppingTime_def]
    refine le_sInf ?_; rintro _ ⟨n, ⟨hn1, hnb⟩, rfl⟩
    refine WithTop.coe_le_coe.mpr ?_
    by_contra hlt; push Not at hlt; rw [Nat.cast_lt] at hlt
    have hstat_le : ∀ m, w ≤ m → m ≤ w + k → nwlaStat p₀ T w m ω ≤ 0 := by
      intro m hmw hmk
      induction m, hmw using Nat.le_induction with
      | base => rw [nwlaStat_of_le p₀ T le_rfl]
      | succ m hm ih =>
        rw [nwlaStat_succ_of_gt p₀ T (by omega)]
        have hxm : ω m = x₀ := hω m (Finset.mem_Ico.mpr ⟨hm, by omega⟩)
        have hinc : nwlaErealIncrement p₀ T w (m + 1) ω = (Real.log (q₀ / r₀) : EReal) := by
          rw [nwlaErealIncrement_apply, show windowEstimate T w (m + 1) ω = p₁ from rfl,
            seqObs_succ, hxm]
          have hp1_pos : 0 < p₁ x₀ := by dsimp only [p₁, q₀]; simp
          have hp0_pos : 0 < p₀ x₀ := by dsimp only [p₀]; simp [hr₀_pos]
          rw [erealLogRatio_of_pos hp1_pos hp0_pos]
          dsimp only [p₁, p₀]; simp
        have hih := ih (by omega)
        rw [max_eq_right hih, zero_add, hinc]
        exact EReal.coe_le_coe_iff.mpr hlog_q₀.2.le
    exact not_le_of_gt (lt_of_le_of_lt (hstat_le n (by omega) (by omega))
      (EReal.coe_lt_coe_iff.mpr zero_lt_one)) hnb
  have hprob_set (k : ℕ) :
      P₁ {ω : TrajSpace 1 | ∀ j ∈ Finset.Ico w (w + k), ω j = x₀} = ((15 / 16 : ℝ≥0∞)) ^ k := by
    have hsingle (j : ℕ) : P₁ ((fun ω : TrajSpace 1 ↦ ω j) ⁻¹' {x₀}) = (15 / 16 : ℝ≥0∞) := by
      rw [← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton x₀),
        map_eval_iidSeqMeasure hp₁ j, densityMeasure_def,
        withDensity_apply _ (measurableSet_singleton x₀), Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac]
      have hx0_eval : p₁ x₀ = 15 / 8 := by dsimp only [p₁, q₀]; simp
      have hμ0 : μ {x₀} = (1 / 2 : ℝ≥0∞) := by
        dsimp only [μ]; rw [add_apply, smul_apply, smul_apply]
        simp [Measure.dirac_apply', hx.symm]
      rw [hμ0, hx0_eval, smul_eq_mul,
        show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by norm_num),
        show (1 / 2 : ℝ) * (15 / 8) = 15 / 16 by norm_num,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    induction k with
    | zero =>
      have huniv : {ω : TrajSpace 1 | ∀ j ∈ Finset.Ico w (w + 0), ω j = x₀} = univ := by
        ext ω; simp
      rw [huniv, measure_univ, pow_zero]
    | succ k ih =>
      let A : Set (TrajSpace 1) := {ω | ∀ j ∈ Finset.Ico w (w + k), ω j = x₀}
      let B : Set (TrajSpace 1) := (fun ω : TrajSpace 1 ↦ ω (w + k)) ⁻¹' {x₀}
      have hsplit : {ω : TrajSpace 1 | ∀ j ∈ Finset.Ico w (w + (k + 1)), ω j = x₀} = A ∩ B := by
        ext ω; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
          Finset.mem_Ico, A, B]
        exact ⟨fun h ↦ ⟨fun j hj ↦ h j ⟨hj.1, by omega⟩, h (w + k) ⟨by omega, by omega⟩⟩,
          fun ⟨h1, h2⟩ j hj ↦ if hjk : j = w + k then hjk ▸ h2 else h1 j ⟨hj.1, by omega⟩⟩
      have hA_eq : A = ⋂ j ∈ Finset.Ico w (w + k), (fun ω : TrajSpace 1 ↦ ω j) ⁻¹' {x₀} := by
        ext ω; simp [A]
      have hA_meas : MeasurableSet[obsFiltration 1 (w + k)] A := by
        rw [hA_eq]
        refine MeasurableSet.biInter (Finset.Ico w (w + k)).countable_toSet fun j hj ↦ ?_
        exact (measurableSet_singleton x₀).preimage
          (measurable_eval_obsFiltration (Finset.mem_Ico.mp hj).2)
      have hB_meas : MeasurableSet[MeasurableSpace.comap (seqShift (w + k)) inferInstance] B := by
        have heq : B = seqShift (w + k) ⁻¹' ((fun ω' : TrajSpace 1 ↦ ω' 0) ⁻¹' {x₀}) := rfl
        rw [heq]
        exact MeasurableSet.preimage
          ((measurableSet_singleton x₀).preimage (measurable_pi_apply 0)) (comap_measurable _)
      have hind : P₁ (A ∩ B) = P₁ A * P₁ B := by
        simpa using indep_obsFiltration_seqShift_iidSeqMeasure hp₁ (w + k) A B hA_meas hB_meas
      rw [hsplit, hind, ih, hsingle (w + k), pow_succ]
  have hsum_ge : (∑ k ∈ Finset.range (w + 16), P₁ {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω}) ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₁ := by
    have hpt : ∀ ω, (∑ k ∈ Finset.range (w + 16),
        ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator (1 : TrajSpace 1 → ℝ≥0∞) ω) ≤
        ENat.toENNReal (τ ω) := by
      intro ω
      cases hτw : τ ω with
      | top => exact le_top
      | coe m =>
        have hterm (k : ℕ) :
            ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator
              (1 : TrajSpace 1 → ℝ≥0∞) ω = if k < m then 1 else 0 := by
          by_cases hk : k < m
          · rw [indicator_of_mem (by
                simp only [mem_ofPred_eq, hτw]; exact WithTop.coe_le_coe.mpr hk),
              Pi.one_apply]
            simp [hk]
          · rw [indicator_of_notMem (by
                simp only [mem_ofPred_eq, hτw]
                exact fun hle ↦ hk (WithTop.coe_le_coe.mp hle))]
            simp [hk]
        simp_rw [hterm]
        change _ ≤ (m : ℝ≥0∞)
        calc (∑ k ∈ Finset.range (w + 16), if k < m then (1 : ℝ≥0∞) else 0)
            ≤ ∑ _k ∈ Finset.range m, (1 : ℝ≥0∞) := by
              rw [show (∑ k ∈ Finset.range (w + 16), if k < m then (1 : ℝ≥0∞) else 0) =
                  ∑ _k ∈ (Finset.range (w + 16)).filter (· < m), (1 : ℝ≥0∞) by
                rw [Finset.sum_filter]]
              exact Finset.sum_le_sum_of_subset
                (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          _ = (m : ℝ≥0∞) := by simp
    calc ∑ k ∈ Finset.range (w + 16), P₁ {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω}
        = ∑ k ∈ Finset.range (w + 16),
            ∫⁻ ω, ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator
              (1 : TrajSpace 1 → ℝ≥0∞) ω ∂P₁ :=
          Finset.sum_congr rfl fun _ _ ↦
            (lintegral_indicator_one (measurableSet_le measurable_const hτ_meas)).symm
      _ = ∫⁻ ω, ∑ k ∈ Finset.range (w + 16),
            ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator
              (1 : TrajSpace 1 → ℝ≥0∞) ω ∂P₁ :=
          (lintegral_finsetSum _ fun _ _ ↦
            measurable_const.indicator (measurableSet_le measurable_const hτ_meas)).symm
      _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₁ := lintegral_mono hpt
  have hgeom : ((w : ℝ≥0∞) + 9) ≤
      (w : ℝ≥0∞) + ∑ k ∈ Finset.range 16, ((15 / 16 : ℝ≥0∞)) ^ k := by
    have hreal : (9 : ℝ) ≤ ∑ k ∈ Finset.range 16, ((15 / 16 : ℝ)) ^ k := by norm_num
    have hcast := ENNReal.ofReal_le_ofReal hreal
    have hr : ∑ k ∈ Finset.range 16, ENNReal.ofReal ((15 / 16 : ℝ) ^ k) =
        ∑ k ∈ Finset.range 16, ((15 / 16 : ℝ≥0∞)) ^ k := by
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), hr] at hcast
    exact add_le_add_right hcast (w : ℝ≥0∞)
  have htau_ge : ((w : ℝ≥0∞) + 9) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₁ := by
    refine hgeom.trans (le_trans ?_ hsum_ge)
    rw [Finset.sum_range_add]
    refine add_le_add ?_ (Finset.sum_le_sum fun k _ ↦ ?_)
    · rw [Finset.sum_congr rfl fun k hk ↦ hpre_w k (Finset.mem_range.mp hk), Finset.sum_const,
        Finset.card_range, nsmul_one]
    · rw [← hprob_set k, show w + k + 1 = (w + k) + 1 by ring]
      exact measure_mono (hpoint k)
  refine ⟨fun n hwn ↦ hpos₀ w n hwn, hdrift_eq, ?_⟩
  have hlt_enn : ENNReal.ofReal ((nwlaMeanDrift μ p₀ p₁ T w)⁻¹ *
      (1 + (w : ℝ) * nwlaMeanDrift μ p₀ p₁ T w + (densityKLDiv μ p₁ p₀).toReal)) <
      ENNReal.ofReal ((w : ℝ) + 9) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hRHS_lt.trans (by linarith))
  exact hlt_enn.trans_le (by simpa [← ENNReal.ofReal_natCast, ENNReal.ofReal_add] using htau_ge)

end Counterexamples

end Papers.arxiv_2311_15128

end
