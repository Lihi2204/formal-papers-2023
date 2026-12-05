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

public import Papers.arxiv_2311_15128.ClassicalBenchmarks
public import Papers.arxiv_2311_15128.NGLR
public import Papers.arxiv_2311_15128.NGLRRiskBridge
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration

/-!
# NGLR-CuSum Delay Upper Bound and First-Order Asymptotic Optimality

Delay upper bound for NGLR-CuSum (`nglr_wadd_upper_asymptotic`, Lemma III.2) and first-order
asymptotic optimality (`nglr_asymptotic_optimality` and `nglr_asymptotic_optimality_of_kl_pos`,
Theorem III.1) from Liang and Veeravalli (2024), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_15128.nglr_wadd_upper_asymptotic`.
* `Papers.arxiv_2311_15128.nglr_asymptotic_optimality`.
* `Papers.arxiv_2311_15128.nglr_asymptotic_optimality_of_kl_pos`.
* `Papers.arxiv_2311_15128.satisfiesNGLRWindowLower_rpow`.
* `Papers.arxiv_2311_15128.exists_nglr_asymptotic_optimality_witness`.
* `Papers.arxiv_2311_15128.exists_nglr_superlinear_asymptotic_optimality_witness`.

## Source correspondence

From `main.tex` (Section III-B):

* `\label{lem:delay_loo}` (Lemma III.2): geometric block tail-decay bound on WADD and asymptotic
  upper bound `WADD(τ̂(b)) ≤ (b / I) * (1 + o(1))` via `nglr_single_block_prob_le_of_bounds`.
* Theorem III.1: asymptotic optimality of `nglrStoppingTime p₀ T (m (b α)) (b α)` combining
  `nglr_falseAlarmRate_asymptotic`, `liminf_minimaxWADD_div_ge`, and `nglr_wadd_upper_asymptotic`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {μ : Measure (ObsSpace d)}

/-! ### 1. Geometric Block Tail Bound and Lemma III.2 (`nglr_wadd_upper_asymptotic`) -/

private lemma nglrIncrement_shift (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {t n i : ℕ} (ht : 1 ≤ t) (hti : t ≤ i) (ω : TrajSpace d) :
    nglrIncrement p₀ T t (t + n - 1) i ω =
      nglrIncrement p₀ T 1 n (i - t + 1) (seqShift (t - 1) ω) := by
  have hobs : seqObs d i ω = seqObs d (i - t + 1) (seqShift (t - 1) ω) := by
    change ω (i - 1) = ω (t - 1 + (i - t + 1 - 1)); congr 1; omega
  have hest : looEstimate T t (t + n - 1) i ω (seqObs d i ω) =
      looEstimate T 1 n (i - t + 1) (seqShift (t - 1) ω)
        (seqObs d (i - t + 1) (seqShift (t - 1) ω)) := by
    rw [← hobs, looEstimate_apply, looEstimate_apply]
    refine estimator_congr (fun m s ↦ T m s (seqObs d i ω)) (by omega) fun j hj1 hj2 ↦ ?_
    rw [looSample_def, looSample_def]; dsimp only
    split_ifs <;> [congr 1; omega; omega; congr 1] <;> omega
  rw [nglrIncrement_apply, nglrIncrement_apply, hest, hobs]

private lemma nglr_wadd_le_of_block_bound {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    {b δ : ℝ} (hδq : 2 * δ ^ 2 < 1)
    (hblock : ∀ (ν t : ℕ), 1 ≤ ν → ν ≤ t →
      (changePointMeasure μ p₀ p₁ ν).real
        {ω | ∑ i ∈ Finset.Icc t (t + n - 1), nglrIncrement p₀ T t (t + n - 1) i ω <
          (b : EReal)} ≤ 2 * δ ^ 2) :
    wadd μ p₀ p₁ (nglrStoppingTime p₀ T m b) ≤ ENNReal.ofReal ((n : ℝ) / (1 - 2 * δ ^ 2)) := by
  let τ := nglrStoppingTime p₀ T m b
  have hτ_st : IsStoppingTime (obsFiltration d) τ :=
    isStoppingTime_nglrStoppingTime hT hp₀.measurable m b
  have hτ_m : Measurable τ := measurable_of_isStoppingTime hτ_st
  rw [wadd_le_iff]; intro ν hν
  let Pν := changePointMeasure μ p₀ p₁ ν
  let _ := isProbabilityMeasure_changePointMeasure hp₀ hp₁ ν
  rw [essSup_condExpENNReal_eq_sSup ((obsFiltration d).le (ν - 1))
    (measurable_postChangeDelay hτ_m ν)]
  refine sSup_le ?_; rintro _ ⟨E, hE_meas, hPE_ne0, rfl⟩
  rw [ENNReal.div_le_iff_le_mul (.inl hPE_ne0) (.inl (measure_ne_top Pν E))]
  let A (k : ℕ) : Set (TrajSpace d) := {ω | ((ν + k * n : ℕ) : WithTop ℕ) ≤ τ ω}
  have hAk_meas (k : ℕ) : MeasurableSet[obsFiltration d (ν + k * n - 1)] (A k) := by
    have heq : A k = {ω | τ ω ≤ ((ν + k * n - 1 : ℕ) : WithTop ℕ)}ᶜ := by
      ext ω; simp only [A, mem_compl_iff, mem_ofPred_eq, not_le]
      cases τ ω with
      | top => simp
      | coe a =>
        have hpos : 1 ≤ ν + k * n := Nat.le_add_right_of_le hν
        generalize ν + k * n = M at hpos ⊢
        change (M : WithTop ℕ) ≤ (a : WithTop ℕ) ↔ ((M - 1 : ℕ) : WithTop ℕ) < (a : WithTop ℕ)
        rw [Nat.cast_le, Nat.cast_lt]; omega
    rw [heq]; exact (hτ_st (ν + k * n - 1)).compl
  have hEA_meas (k : ℕ) : MeasurableSet[obsFiltration d (ν + k * n - 1)] (E ∩ A k) :=
    ((obsFiltration d).mono (by omega) E hE_meas).inter (hAk_meas k)
  let B₀ : Set (TrajSpace d) :=
    {ω | ∑ i ∈ Finset.Icc 1 n, nglrIncrement p₀ T 1 n i ω < (b : EReal)}
  have hB₀_meas : MeasurableSet B₀ := by
    refine measurableSet_lt (α := EReal) (Finset.measurable_sum _ fun j hj ↦ ?_) measurable_const
    have hj' := Finset.mem_Icc.mp hj
    exact (measurable_nglrIncrement hT hp₀.measurable le_rfl hj'.1 hj'.2
      (by omega)).mono ((obsFiltration d).le n) le_rfl
  have hshift_eq (s : ℕ) (hs : 1 ≤ s) :
      {ω : TrajSpace d |
        ∑ i ∈ Finset.Icc s (s + n - 1), nglrIncrement p₀ T s (s + n - 1) i ω < (b : EReal)} =
      seqShift (s - 1) ⁻¹' B₀ := by
    ext ω; simp only [B₀, mem_preimage, mem_ofPred_eq]
    have hsum : ∑ i ∈ Finset.Icc s (s + n - 1), nglrIncrement p₀ T s (s + n - 1) i ω =
        ∑ j ∈ Finset.Icc 1 n, nglrIncrement p₀ T 1 n j (seqShift (s - 1) ω) :=
      Finset.sum_bij (fun i _ ↦ i - s + 1)
        (fun i hi ↦ let ⟨_, _⟩ := Finset.mem_Icc.mp hi; Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
        (fun j hj ↦ let ⟨_, _⟩ := Finset.mem_Icc.mp hj
          ⟨s + j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i hi ↦ nglrIncrement_shift p₀ T hs (Finset.mem_Icc.mp hi).1 ω)
    rw [hsum]
  have hA_sub (k : ℕ) :
      A (k + 1) ⊆ A k ∩ seqShift (ν + k * n - 1) ⁻¹' B₀ := by
    let s := ν + k * n; let u := s + n - 1
    have hsn : ν + (k + 1) * n = s + n := by dsimp [s]; ring
    rw [← hshift_eq s (by omega)]
    intro ω hω; simp only [A, mem_inter_iff, mem_ofPred_eq] at hω ⊢
    have hle_nat : s ≤ ν + (k + 1) * n := by rw [hsn]; omega
    have hle_k : ((s : ℕ) : WithTop ℕ) ≤ τ ω := le_trans (Nat.cast_le.mpr hle_nat) hω
    refine ⟨hle_k, ?_⟩
    have hu_nat : u < ν + (k + 1) * n := by dsimp [u]; rw [hsn]; omega
    have hu_lt : (u : WithTop ℕ) < τ ω := lt_of_lt_of_le (Nat.cast_lt.mpr hu_nat) hω
    have hstat_lt : nglrStat p₀ T m u ω < (b : EReal) := by
      dsimp only [τ] at hu_lt; rw [nglrStoppingTime_def] at hu_lt
      by_contra! hge
      exact not_le_of_gt hu_lt (sInf_le ⟨u, ⟨by omega, by omega, hge⟩, rfl⟩)
    rw [nglrStat_def, dite_eq_left ⟨by omega, by omega⟩] at hstat_lt
    exact (Finset.le_sup' (fun j ↦ ∑ i ∈ Finset.Icc j u, nglrIncrement p₀ T j u i ω)
      (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)).trans_lt hstat_lt
  have hEA_le (k : ℕ) : Pν (E ∩ A k) ≤ ENNReal.ofReal (2 * δ ^ 2) ^ k * Pν E := by
    induction k with
    | zero => simpa only [pow_zero, one_mul] using measure_mono (inter_subset_left (s := E))
    | succ k ih =>
      let s := ν + k * n
      have hsub : E ∩ A (k + 1) ⊆ (E ∩ A k) ∩ seqShift (s - 1) ⁻¹' B₀ := by
        intro ω ⟨hE, hAk1⟩; exact ⟨⟨hE, (hA_sub k hAk1).1⟩, (hA_sub k hAk1).2⟩
      have hB_le : Pν (seqShift (s - 1) ⁻¹' B₀) ≤ ENNReal.ofReal (2 * δ ^ 2) := by
        rw [← hshift_eq s (by omega), ← ENNReal.ofReal_toReal (measure_ne_top Pν _)]
        exact ENNReal.ofReal_le_ofReal (hblock ν s hν (by omega))
      calc Pν (E ∩ A (k + 1))
          ≤ Pν ((E ∩ A k) ∩ seqShift (s - 1) ⁻¹' B₀) := measure_mono hsub
        _ = Pν (E ∩ A k) * Pν (seqShift (s - 1) ⁻¹' B₀) :=
            indep_shift_inter_cp hp₀ hp₁ ν s (hEA_meas k) hB₀_meas
        _ ≤ (ENNReal.ofReal (2 * δ ^ 2) ^ k * Pν E) * ENNReal.ofReal (2 * δ ^ 2) :=
            mul_le_mul ih hB_le bot_le bot_le
        _ = ENNReal.ofReal (2 * δ ^ 2) ^ (k + 1) * Pν E := by ring
  let D : TrajSpace d → WithTop ℕ := fun ω ↦ (τ ω + (1 : WithTop ℕ)) - (ν : WithTop ℕ)
  have hD_meas : Measurable D :=
    (measurable_of_countable fun t : WithTop ℕ ↦ (t + (1 : WithTop ℕ)) - (ν : WithTop ℕ)).comp
      hτ_m
  have hD_le_iff (j : ℕ) (ω : TrajSpace d) :
      ((j + 1 : ℕ) : WithTop ℕ) ≤ D ω ↔ ((ν + j : ℕ) : WithTop ℕ) ≤ τ ω := by
    let t : ENat := τ ω
    change ((j + 1 : ℕ) : ENat) ≤ (t + 1 - (ν : ENat)) ↔ ((ν + j : ℕ) : ENat) ≤ t
    cases t with | top => simp [ENat.top_sub_natCast] | coe a => norm_cast; omega
  have hD_int_sub (j : ℕ) :
      (Pν.restrict E) {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ D ω} ≤
        ENNReal.ofReal (2 * δ ^ 2) ^ (j / n) * Pν E := by
    rw [Measure.restrict_apply (measurableSet_le measurable_const hD_meas)]
    refine (measure_mono ?_).trans (hEA_le (j / n))
    intro ω ⟨hD, hE⟩
    exact ⟨hE, le_trans (WithTop.coe_le_coe.mpr (Nat.add_le_add_left (Nat.div_mul_le_self j n) ν))
      ((hD_le_iff j ω).mp hD)⟩
  let e : ℕ × Fin n ≃ ℕ :=
    { toFun := fun p ↦ p.1 * n + p.2.1
      invFun := fun j ↦ (j / n, ⟨j % n, Nat.mod_lt j (by omega)⟩)
      left_inv := fun ⟨q, ⟨r, hr⟩⟩ ↦ Prod.ext
        (by dsimp only; rw [mul_comm, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hr,
          add_zero])
        (Fin.ext (by dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]))
      right_inv := fun j ↦ by dsimp only; rw [mul_comm, Nat.div_add_mod] }
  have hsub_one : 1 - ENNReal.ofReal (2 * δ ^ 2) = ENNReal.ofReal (1 - 2 * δ ^ 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
  calc ∫⁻ ω in E, postChangeDelay τ ν ω ∂Pν
      = ∫⁻ ω in E, ENat.toENNReal (D ω) ∂Pν := lintegral_congr fun ω ↦ postChangeDelay_def τ ν ω
    _ = ∑' j : ℕ, (Pν.restrict E) {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ D ω} :=
        lintegral_toENNReal_eq_tsum hD_meas
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (2 * δ ^ 2) ^ (j / n) * Pν E := tsum_le_tsum hD_int_sub
    _ = ∑' p : ℕ × Fin n, ENNReal.ofReal (2 * δ ^ 2) ^ (e p / n) * Pν E := (e.tsum_eq _).symm
    _ = ∑' k : ℕ, ∑' r : Fin n, ENNReal.ofReal (2 * δ ^ 2) ^ k * Pν E := by
        rw [tsum_prod']; refine tsum_congr fun k ↦ tsum_congr fun r ↦ ?_
        have hdiv : e (k, r) / n = k := by
          change (k * n + r.1) / n = k
          rw [mul_comm, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt r.2, add_zero]
        rw [hdiv]
    _ = ∑' k : ℕ, (n : ℝ≥0∞) * (ENNReal.ofReal (2 * δ ^ 2) ^ k * Pν E) := by
        refine tsum_congr fun k ↦ ?_
        rw [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = (n : ℝ≥0∞) * (∑' k : ℕ, ENNReal.ofReal (2 * δ ^ 2) ^ k) * Pν E := by
        simp_rw [← mul_assoc]; rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal ((n : ℝ) / (1 - 2 * δ ^ 2)) * Pν E := by
        rw [ENNReal.tsum_geometric, hsub_one, (ENNReal.ofReal_inv_of_pos (by linarith)).symm,
          ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), div_eq_mul_inv]

private lemma laiLower_block_prob_le {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal)
    (hlower : SatisfiesLaiLowerLLR μ p₀ p₁) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∀ᶠ n : ℕ in atTop, (iidSeqMeasure μ p₁).real
      {ω | ∑ i ∈ Finset.Icc 1 n, Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤
        (1 - δ ^ 2) * (n : ℝ) * (densityKLDiv μ p₁ p₀).toReal} ≤ δ ^ 2 := by
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ₀
  have hδ2_lt1 : δ ^ 2 < 1 := by nlinarith
  have hδ' : δ ^ 2 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hδ2_pos, by linarith⟩
  have hlim := ((satisfiesLaiLowerLLR_iff.mp hlower (δ ^ 2 / 2) hδ').comp
    (tendsto_sub_atTop_nat 1)).eventually (Iio_mem_nhds hδ2_pos)
  filter_upwards [hlim, eventually_ge_atTop (Nat.ceil (2 / δ ^ 2) + 1)] with n hn_lt hn_ge
  let I := (densityKLDiv μ p₁ p₀).toReal
  have hn1 : 1 ≤ n := by omega
  have hmul : 2 ≤ (n : ℝ) * δ ^ 2 := (div_le_iff₀ hδ2_pos).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / δ ^ 2) ≤ n)))
  have hcoef : (1 - δ ^ 2) * (n : ℝ) ≤ (1 - δ ^ 2 / 2) * ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one]; nlinarith
  let f ν t := (changePointMeasure μ p₀ p₁ ν).real
    {ω | ∑ i ∈ Finset.Icc t (t + (n - 1)), Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤
      (1 - δ ^ 2 / 2) * ((n - 1 : ℕ) : ℝ) * I}
  have hf ν t : f ν t ≤ 1 := by
    let _ := isProbabilityMeasure_changePointMeasure hp₀ hp₁ ν; exact probReal_le_one' _
  have hb₁ ν : BddAbove (range fun t ↦ ⨆ (_ : ν ≤ t), f ν t) :=
    ⟨1, forall_mem_range.mpr fun t ↦ Real.iSup_le (fun _ ↦ hf ν t) zero_le_one⟩
  have hb₀ : BddAbove (range fun ν ↦ ⨆ (_ : 1 ≤ ν) (t : ℕ) (_ : ν ≤ t), f ν t) :=
    ⟨1, forall_mem_range.mpr fun ν ↦ Real.iSup_le (fun _ ↦ ciSup_le fun t ↦
      Real.iSup_le (fun _ ↦ hf ν t) zero_le_one) zero_le_one⟩
  have hsup_le : f 1 1 ≤ ⨆ (ν : ℕ) (_ : 1 ≤ ν) (t : ℕ) (_ : ν ≤ t), f ν t :=
    ((@ciSup_const _ _ _ ⟨le_rfl⟩ _).symm.trans_le (le_ciSup (hb₁ 1) 1)).trans
      ((@ciSup_const _ _ _ ⟨le_rfl⟩ _).symm.trans_le (le_ciSup hb₀ 1))
  have hmono : (iidSeqMeasure μ p₁).real
      {ω | ∑ i ∈ Finset.Icc 1 n, Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤
        (1 - δ ^ 2) * (n : ℝ) * I} ≤ f 1 1 := by
    dsimp only [f]; rw [changePointMeasure_one, show 1 + (n - 1) = n by omega]
    exact measureReal_mono (fun ω hω ↦ hω.trans (mul_le_mul_of_nonneg_right hcoef hI_pos.le))
      (measure_ne_top _ _)
  exact (hmono.trans hsup_le).trans hn_lt.le

/-- **Lemma III.2**: under `SatisfiesNGLRWindowLower`,
`SatisfiesLOOKLBound`, `SatisfiesLOOMomentTwoBound`, and `SatisfiesLaiLowerLLR`,
`WADD(τ̂(b)) ≤ (b / I) * (1 + o(1))` as `b → ∞`. -/
theorem nglr_wadd_upper_asymptotic [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {m : ℝ → ℕ} {η C₁ β₁ C₂ β₂ : ℝ}
    (hm_low : SatisfiesNGLRWindowLower (densityKLDiv μ p₁ p₀).toReal m η)
    (hC₁ : 0 ≤ C₁) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hkl : SatisfiesLOOKLBound μ p₁ T C₁ β₁) (hm2 : SatisfiesLOOMomentTwoBound μ p₁ T C₂ β₂)
    (hlower : SatisfiesLaiLowerLLR μ p₀ p₁) :
    let I := (densityKLDiv μ p₁ p₀).toReal
    ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ b in atTop, wadd μ p₀ p₁ (nglrStoppingTime p₀ T (m b) b) ≤
        ENNReal.ofReal ((b / I) * (1 + r b)) := by
  let I := (densityKLDiv μ p₁ p₀).toReal
  let τ (b : ℝ) := nglrStoppingTime p₀ T (m b) b
  obtain ⟨hη1, hη_liminf⟩ := satisfiesNGLRWindowLower_iff.mp hm_low
  have h_eps_ev : ∀ ε > (0 : ℝ), ∀ᶠ b in atTop,
      wadd μ p₀ p₁ (τ b) ≤ ENNReal.ofReal ((b / I) * (1 + ε)) := by
    intro ε hε
    let η₁ := (1 + η) / 2
    have hη1_gt1 : 1 < η₁ := by dsimp [η₁]; linarith
    have hη1_lt : η₁ < η := by dsimp [η₁]; linarith
    have hη1_inv_lt : η₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη1_gt1
    have h_cont : ContinuousAt (fun t : ℝ ↦ ((1 - t) * (1 - 2 * t ^ 2))⁻¹) 0 :=
      (((continuous_const.sub continuous_id).mul
        (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))).continuousAt).inv₀
        (by norm_num)
    have h_lim : Tendsto (fun t : ℝ ↦ ((1 - t) * (1 - 2 * t ^ 2))⁻¹) (𝓝 0) (𝓝 1) := by
      simpa using h_cont.tendsto
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp
      (h_lim.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)))
    let δ := min (r₀ / 2) (min (1 / 3 : ℝ) (1 - η₁⁻¹))
    have hδ₀ : 0 < δ := lt_min (half_pos hr₀_pos) (lt_min (by norm_num) (sub_pos.mpr hη1_inv_lt))
    have hδ_le_third : δ ≤ 1 / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ₁ : δ < 1 := hδ_le_third.trans_lt (by norm_num)
    have hδq : 2 * δ ^ 2 < 1 := by nlinarith
    have hδ_eta : δ ≤ 1 - η₁⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have hδ_r₀ : ((1 - δ) * (1 - 2 * δ ^ 2))⁻¹ < 1 + ε := by
      refine hr₀ ?_; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ₀]
      exact (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
    have h_inv_le_eta : (1 - δ)⁻¹ ≤ η₁ := by
      rw [← inv_inv η₁]; exact inv_anti₀ (inv_pos.mpr (by linarith)) (by linarith)
    let C₂' := max C₂ 1
    have hC₂' : 0 < C₂' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let nb (b : ℝ) : ℕ := Nat.floor (b / (I * (1 - δ)))
    have ht_nb : Tendsto nb atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const (mul_pos hI_pos (by linarith)))
    have h_m_liminf : ∀ᶠ b in atTop, η₁ / I < (m b : ℝ) / b := by
      have hlt : ((η₁ / I : ℝ) : EReal) <
          Filter.liminf (fun b : ℝ ↦ (((m b : ℝ) / b : ℝ) : EReal)) Filter.atTop :=
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (div_lt_div_of_pos_right hη1_lt hI_pos))
          hη_liminf
      exact (eventually_lt_of_lt_liminf hlt).mono fun _ hb ↦ EReal.coe_lt_coe_iff.mp hb
    have h_eps_lim : Tendsto (fun N : ℕ ↦
        Real.sqrt C₂' / (δ * (N : ℝ) ^ (β₂ / 2)) + 2 ^ β₁ * C₁ * (N : ℝ) ^ (-β₁) +
          I / (N : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ Real.sqrt C₂' / (δ * (N : ℝ) ^ (β₂ / 2))) atTop (𝓝 0) := by
        have h_eq : (fun N : ℕ ↦ Real.sqrt C₂' / (δ * (N : ℝ) ^ (β₂ / 2))) =
            fun N : ℕ ↦ (Real.sqrt C₂' / δ) * (N : ℝ) ^ (-(β₂ / 2)) := by
          ext N; rw [Real.rpow_neg (Nat.cast_nonneg N)]; ring
        rw [h_eq]; simpa using (tendsto_const_nhds (x := Real.sqrt C₂' / δ)).mul
          ((tendsto_rpow_neg_atTop (half_pos hβ₂)).comp tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun N : ℕ ↦ 2 ^ β₁ * C₁ * (N : ℝ) ^ (-β₁)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 ^ β₁ * C₁)).mul
          ((tendsto_rpow_neg_atTop hβ₁).comp tendsto_natCast_atTop_atTop)
      have h3 : Tendsto (fun N : ℕ ↦ I / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (h1.add h2).add h3
    have h_eps_pos : 0 < (δ - δ ^ 2) * I := mul_pos (by nlinarith) hI_pos
    filter_upwards [eventually_gt_atTop (0 : ℝ), ht_nb.eventually_ge_atTop 2, h_m_liminf,
      ((tendsto_sub_atTop_nat 1).comp ht_nb).eventually (satisfiesLOOKLBound_iff.mp hkl),
      ((tendsto_sub_atTop_nat 1).comp ht_nb).eventually (satisfiesLOOMomentTwoBound_iff.mp hm2),
      (h_eps_lim.comp ht_nb).eventually (Iio_mem_nhds h_eps_pos),
      ht_nb.eventually (laiLower_block_prob_le hp₀ hp₁ hI_pos hlower hδ₀ hδ₁)] with
      b hb_pos hnb2 hm_gt hkl_b hm2_b heps_b htrue_b
    have hnb1 : nb b - 1 + 1 = nb b := by omega
    have hnm : nb b ≤ m b := by
      have hm_le : (η₁ / I) * b ≤ (m b : ℝ) := ((lt_div_iff₀ hb_pos).mp hm_gt).le
      have hnb_le : (nb b : ℝ) ≤ b / (I * (1 - δ)) :=
        Nat.floor_le (div_nonneg hb_pos.le (mul_pos hI_pos (by linarith)).le)
      have h_rhs : b / (I * (1 - δ)) ≤ (η₁ / I) * b := by
        calc b / (I * (1 - δ)) = (b / I) * (1 - δ)⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring
          _ ≤ (b / I) * η₁ := mul_le_mul_of_nonneg_left h_inv_le_eta (div_pos hb_pos hI_pos).le
          _ = (η₁ / I) * b := by ring
      exact Nat.cast_le.mp (hnb_le.trans (h_rhs.trans hm_le))
    have hb_le : b ≤ (1 - δ) * (nb b : ℝ) * I + I := by
      have hlt := Nat.lt_floor_add_one (b / (I * (1 - δ)))
      have hmul : b < ((nb b : ℝ) + 1) * (I * (1 - δ)) := (div_lt_iff₀ (mul_pos hI_pos
        (by linarith))).mp hlt
      have h1_le : (1 - δ) * I ≤ I := mul_le_of_le_one_left hI_pos.le (by linarith)
      linarith
    have hkl_n : ∀ i ∈ Finset.Icc 1 (nb b),
        looKLLoss μ p₁ T 1 (nb b) i ≤ ENNReal.ofReal (C₁ / ((nb b - 1 : ℕ) : ℝ) ^ β₁) :=
      fun i hi ↦ hkl_b 1 (nb b) i le_rfl (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 rfl
    obtain ⟨hm2_pos, hm2_raw⟩ := hm2_b 1 (nb b) le_rfl (by omega) rfl
    rw [hnb1] at hm2_raw
    have hm2_n : ∫⁻ ω, ENNReal.ofReal (((1 / (nb b : ℝ)) * ∑ i ∈ Finset.Icc 1 (nb b),
        Real.log (p₁ (seqObs d i ω) / looEstimate T 1 (nb b) i ω (seqObs d i ω))) ^ 2)
        ∂iidSeqMeasure μ p₁ ≤ ENNReal.ofReal (C₂' / (nb b : ℝ) ^ β₂) :=
      hm2_raw.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    have hblock := nglr_single_block_prob_le_of_bounds hp₀ hp₁ hI_pos hI_fin hT hnb2 hδ₀ hδ₁ hC₁
      hβ₁.le hC₂' hb_le hkl_n hm2_pos hm2_n heps_b.le htrue_b
    refine (nglr_wadd_le_of_block_bound hp₀ hp₁ hT hnb2 hnm hδq hblock).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hnb_le : (nb b : ℝ) ≤ b / (I * (1 - δ)) :=
      Nat.floor_le (div_nonneg hb_pos.le (mul_pos hI_pos (by linarith)).le)
    calc (nb b : ℝ) / (1 - 2 * δ ^ 2)
        ≤ (b / (I * (1 - δ))) / (1 - 2 * δ ^ 2) :=
          div_le_div_of_nonneg_right hnb_le (by linarith)
      _ = (b / I) * ((1 - δ) * (1 - 2 * δ ^ 2))⁻¹ := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring
      _ ≤ (b / I) * (1 + ε) :=
          mul_le_mul_of_nonneg_left hδ_r₀.le (div_pos hb_pos hI_pos).le
  let r : ℝ → ℝ := fun b ↦
    if b ≤ 0 then 0 else max 0 ((wadd μ p₀ p₁ (τ b)).toReal / (b / I) - 1)
  refine ⟨r, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ), h_eps_ev (ε / 2) (half_pos hε)] with b hb_pos hw
    have hbI : 0 < b / I := div_pos hb_pos hI_pos
    have hr_eq : r b = max 0 ((wadd μ p₀ p₁ (τ b)).toReal / (b / I) - 1) :=
      ite_eq_right_iff.mpr fun h ↦ absurd hb_pos h.not_gt
    have hw_toReal : (wadd μ p₀ p₁ (τ b)).toReal ≤ (b / I) * (1 + ε / 2) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hbI.le (by linarith)))
    have hw_div : (wadd μ p₀ p₁ (τ b)).toReal / (b / I) - 1 ≤ ε / 2 := by
      linarith [(div_le_iff₀ hbI).mpr (hw_toReal.trans_eq (mul_comm _ _))]
    have hr_nn : 0 ≤ r b := hr_eq ▸ le_max_left _ _
    have hr_lt : r b < ε := (hr_eq ▸ max_le (half_pos hε).le hw_div).trans_lt (half_lt_self hε)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hr_nn]
  · filter_upwards [eventually_gt_atTop (0 : ℝ), h_eps_ev 1 zero_lt_one] with b hb_pos hw1
    have hbI : 0 < b / I := div_pos hb_pos hI_pos
    have hw_ne_top : wadd μ p₀ p₁ (τ b) ≠ ⊤ := (hw1.trans_lt ENNReal.ofReal_lt_top).ne
    have hr_eq : r b = max 0 ((wadd μ p₀ p₁ (τ b)).toReal / (b / I) - 1) :=
      ite_eq_right_iff.mpr fun h ↦ absurd hb_pos h.not_gt
    have hr_ge : (wadd μ p₀ p₁ (τ b)).toReal / (b / I) - 1 ≤ r b := hr_eq ▸ le_max_right _ _
    have hw_le_real : (wadd μ p₀ p₁ (τ b)).toReal ≤ (b / I) * (1 + r b) := by
      have h_eq : (wadd μ p₀ p₁ (τ b)).toReal =
          (b / I) * (1 + ((wadd μ p₀ p₁ (τ b)).toReal / (b / I) - 1)) := by
        rw [add_sub_cancel, mul_div_cancel₀ _ hbI.ne']
      exact h_eq.le.trans (mul_le_mul_of_nonneg_left (by linarith) hbI.le)
    rw [← ENNReal.ofReal_toReal hw_ne_top]; exact ENNReal.ofReal_le_ofReal hw_le_real

/-! ### 2. Threshold Asymptotics and Theorem III.1 (`nglr_asymptotic_optimality`) -/

private lemma asymptoticEquiv_isNGLRThreshold {ς : ℝ} (hς : 0 < ς) {b : ℝ → ℝ}
    (hb : IsNGLRThreshold ς b) :
    Tendsto b (𝓝[>] 0) atTop ∧ Asymptotics.IsEquivalent (𝓝[>] 0) b (fun α ↦ |Real.log α|) := by
  have hb_ev := isNGLRThreshold_iff.mp hb
  have ht_abs : Tendsto (fun α : ℝ ↦ |Real.log α|) (𝓝[>] 0) atTop :=
    tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have ht_log : Tendsto (fun α : ℝ ↦ |Real.log α| + Real.log 8) (𝓝[>] 0) atTop :=
    ht_abs.atTop_add tendsto_const_nhds
  have ht_b : Tendsto b (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ ht_log
    filter_upwards [hb_ev] with α ⟨hb1, hbeq⟩
    linarith [mul_nonneg hς.le (Real.log_nonneg hb1)]
  refine ⟨ht_b, ?_⟩
  have h_num : Tendsto (fun α : ℝ ↦ (|Real.log α| + Real.log 8) / |Real.log α|) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun α : ℝ ↦ 1 + Real.log 8 / |Real.log α|) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop ht_abs)
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with α hα
    have hne : |Real.log α| ≠ 0 := abs_ne_zero.mpr (Real.log_neg hα.1 hα.2).ne
    field_simp [hne]
  have h_den : Tendsto (fun α : ℝ ↦ (|Real.log α| + Real.log 8) / b α) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun α : ℝ ↦ 1 - ς * (Real.log (b α) / b α)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := ς)).mul
        ((Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero.comp ht_b))
    refine h0.congr' ?_
    filter_upwards [hb_ev] with α ⟨hb1, hbeq⟩
    have hb_pos : 0 < b α := lt_of_lt_of_le zero_lt_one hb1
    rw [← hbeq]; field_simp [hb_pos.ne']
  have h_div : Tendsto (fun α : ℝ ↦ b α / |Real.log α|) (𝓝[>] 0) (𝓝 1) := by
    have hq := h_num.div h_den one_ne_zero; rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), hb_ev] with α hα ⟨hb1, _⟩
    have hlog_ne : |Real.log α| ≠ 0 := abs_ne_zero.mpr (Real.log_neg hα.1 hα.2).ne
    have hb_ne : b α ≠ 0 := (lt_of_lt_of_le zero_lt_one hb1).ne'
    have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
    have hsum_ne : |Real.log α| + Real.log 8 ≠ 0 := by linarith [abs_nonneg (Real.log α)]
    dsimp only [Pi.div_apply]; field_simp [hlog_ne, hb_ne, hsum_ne]
  have hne : ∀ᶠ α in 𝓝[>] (0 : ℝ), |Real.log α| ≠ 0 :=
    Eventually.mono (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) fun α hα ↦
      abs_ne_zero.mpr (Real.log_neg hα.1 hα.2).ne
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr h_div

/-- **Theorem III.1**: under `SatisfiesNGLRWindowLower`, `SatisfiesLOOKLBound`,
`SatisfiesLOOMomentTwoBound`, `SatisfiesNGLRProdMoment`, `IsNGLRThreshold`, and
`SatisfiesLaiLowerLLR`, NGLR-CuSum eventually satisfies the false-alarm constraint and achieves
Lorden's first-order minimax optimum `|log α| / I` as `α → 0⁺`. -/
theorem nglr_asymptotic_optimality [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {m : ℝ → ℕ} {b : ℝ → ℝ} {η C₁ β₁ C₂ β₂ ς : ℝ}
    (hm_low : SatisfiesNGLRWindowLower (densityKLDiv μ p₁ p₀).toReal m η)
    (hC₁ : 0 ≤ C₁) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hkl : SatisfiesLOOKLBound μ p₁ T C₁ β₁) (hm2 : SatisfiesLOOMomentTwoBound μ p₁ T C₂ β₂)
    (hprod : SatisfiesNGLRProdMoment μ p₀ T m ς) (hb : IsNGLRThreshold ς b)
    (hlower : SatisfiesLaiLowerLLR μ p₀ p₁) :
    let I := (densityKLDiv μ p₁ p₀).toReal
    (∀ᶠ α in 𝓝[>] (0 : ℝ), nglrStoppingTime p₀ T (m (b α)) (b α) ∈ falseAlarmClass μ p₀ α) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) b (fun α ↦ |Real.log α|) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun α ↦ (minimaxWADD μ p₀ p₁ α).toReal)
      (fun α ↦ |Real.log α| / I) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun α ↦ (wadd μ p₀ p₁ (nglrStoppingTime p₀ T (m (b α)) (b α))).toReal)
      (fun α ↦ |Real.log α| / I) := by
  let I := (densityKLDiv μ p₁ p₀).toReal
  let τ (α : ℝ) := nglrStoppingTime p₀ T (m (b α)) (b α); let den (α : ℝ) := |Real.log α| / I
  obtain ⟨ht_b, hb_equiv⟩ :=
    asymptoticEquiv_isNGLRThreshold (satisfiesNGLRProdMoment_iff.mp hprod).1 hb
  have hfa : ∀ᶠ α in 𝓝[>] (0 : ℝ), τ α ∈ falseAlarmClass μ p₀ α := by
    filter_upwards [nglr_falseAlarmRate_asymptotic hp₀ hT hprod hb] with α hfar
    exact ⟨isStoppingTime_nglrStoppingTime hT hp₀.measurable (m (b α)) (b α), hfar.2⟩
  obtain ⟨r, hr_lim, hr_ev⟩ := nglr_wadd_upper_asymptotic hp₀ hp₁ hI_pos hI_fin hT hm_low hC₁
    hβ₁ hβ₂ hkl hm2 hlower
  have hden_pos : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < den α := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with α hα
    exact div_pos (abs_pos.mpr (Real.log_neg hα.1 hα.2).ne) hI_pos
  have hden_ne : ∀ᶠ α in 𝓝[>] (0 : ℝ), den α ≠ 0 := hden_pos.mono fun _ h ↦ h.ne'
  have hb_ratio : Tendsto (fun α : ℝ ↦ b α / |Real.log α|) (𝓝[>] 0) (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.mono (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
      fun α hα ↦ abs_ne_zero.mpr (Real.log_neg hα.1 hα.2).ne)).mp hb_equiv
  have h_ub_lim : Tendsto (fun α : ℝ ↦ (b α / |Real.log α|) * (1 + r (b α))) (𝓝[>] 0) (𝓝 1) := by
    simpa using hb_ratio.mul ((tendsto_const_nhds (x := (1 : ℝ))).add (hr_lim.comp ht_b))
  have hboth_eps : ∀ ε > (0 : ℝ), ∀ᶠ α in 𝓝[>] (0 : ℝ),
      |(minimaxWADD μ p₀ p₁ α).toReal / den α - 1| < ε ∧
      |(wadd μ p₀ p₁ (τ α)).toReal / den α - 1| < ε := by
    intro ε hε; let δ := min (ε / 2) (1 / 2)
    have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (half_pos hε) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩
    filter_upwards [hden_pos, Ioo_mem_nhdsGT (zero_lt_one' ℝ), hfa, ht_b.eventually hr_ev,
      ht_b.eventually (eventually_gt_atTop (0 : ℝ)),
      (hr_lim.comp ht_b).eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
      liminf_minimaxWADD_div_ge hp₀ hp₁ hI_pos hI_fin hlower hδ,
      h_ub_lim.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with
      α hden hα hfa_α hw_ub hb_pos hr_gt hmin_lb hub_lt
    have hlog_ne : |Real.log α| ≠ 0 := abs_ne_zero.mpr (Real.log_neg hα.1 hα.2).ne
    have hne_top : wadd μ p₀ p₁ (τ α) ≠ ⊤ := (hw_ub.trans_lt ENNReal.ofReal_lt_top).ne
    have hmid : (minimaxWADD μ p₀ p₁ α).toReal / den α ≤ (wadd μ p₀ p₁ (τ α)).toReal / den α :=
      div_le_div_of_nonneg_right (ENNReal.toReal_mono hne_top (minimaxWADD_le_of_mem hfa_α)) hden.le
    have hlow : 1 - δ ≤ (minimaxWADD μ p₀ p₁ α).toReal / den α := by
      rw [le_div_iff₀ hden]; simpa [den, mul_div_assoc'] using hmin_lb
    have hup_nn : 0 ≤ (b α / I) * (1 + r (b α)) :=
      mul_nonneg (div_pos hb_pos hI_pos).le (by linarith [show -1 < r (b α) from hr_gt])
    have hI_ne : I ≠ 0 := hI_pos.ne'
    have hup_eq : ((b α / I) * (1 + r (b α))) / den α = (b α / |Real.log α|) * (1 + r (b α)) := by
      dsimp only [den]; field_simp [hI_ne, hlog_ne]
    have hup : (wadd μ p₀ p₁ (τ α)).toReal / den α < 1 + ε :=
      (div_le_div_of_nonneg_right ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_ub).trans_eq
        (ENNReal.toReal_ofReal hup_nn)) hden.le).trans_lt (hup_eq ▸ hub_lt)
    have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨hfa, hb_equiv,
    (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mpr (Metric.tendsto_nhds.mpr fun ε hε ↦
      (hboth_eps ε hε).mono fun _ h ↦ h.1),
    (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mpr (Metric.tendsto_nhds.mpr fun ε hε ↦
      (hboth_eps ε hε).mono fun _ h ↦ h.2)⟩

/-- Corollary of `nglr_asymptotic_optimality` under i.i.d. observations with finite positive KL
divergence `I = D(p₁ ‖ p₀) ∈ (0, ∞)`, deducing `SatisfiesLaiLowerLLR` automatically. -/
theorem nglr_asymptotic_optimality_of_kl_pos [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {m : ℝ → ℕ} {b : ℝ → ℝ} {η C₁ β₁ C₂ β₂ ς : ℝ}
    (hm_low : SatisfiesNGLRWindowLower (densityKLDiv μ p₁ p₀).toReal m η)
    (hC₁ : 0 ≤ C₁) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hkl : SatisfiesLOOKLBound μ p₁ T C₁ β₁) (hm2 : SatisfiesLOOMomentTwoBound μ p₁ T C₂ β₂)
    (hprod : SatisfiesNGLRProdMoment μ p₀ T m ς) (hb : IsNGLRThreshold ς b) :
    let I := (densityKLDiv μ p₁ p₀).toReal
    (∀ᶠ α in 𝓝[>] (0 : ℝ), nglrStoppingTime p₀ T (m (b α)) (b α) ∈ falseAlarmClass μ p₀ α) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) b (fun α ↦ |Real.log α|) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun α ↦ (minimaxWADD μ p₀ p₁ α).toReal)
      (fun α ↦ |Real.log α| / I) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun α ↦ (wadd μ p₀ p₁ (nglrStoppingTime p₀ T (m (b α)) (b α))).toReal)
      (fun α ↦ |Real.log α| / I) :=
  nglr_asymptotic_optimality hp₀ hp₁ hI_pos hI_fin hT hm_low hC₁ hβ₁ hβ₂ hkl hm2 hprod hb
    (satisfiesLaiLowerLLR_of_kl_pos hp₀ hp₁ hI_pos hI_fin)

private lemma exists_nglr_twoPoint_witness_of_window (m_of : ℝ → ℝ → ℕ)
    (hm_low : ∀ {I : ℝ}, 0 < I → SatisfiesNGLRWindowLower I (m_of I) 2)
    (hm_bound : ∀ {I : ℝ}, 0 < I →
      ∀ᶠ x in atTop, 1 ≤ m_of I x ∧ (m_of I x : ℝ) ≤ x ^ (3 : ℝ)) :
    ∃ (μ : Measure (ObsSpace 1)) (_ : SigmaFinite μ) (p₀ p₁ : ObsSpace 1 → ℝ)
      (T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ)
      (b : ℝ → ℝ) (η C₁ β₁ C₂ β₂ ς : ℝ),
      let I := (densityKLDiv μ p₁ p₀).toReal
      IsProbDensity μ p₀ ∧ IsProbDensity μ p₁ ∧
      0 < I ∧ densityKLDiv μ p₁ p₀ ≠ ⊤ ∧
      IsLOODensityEstimator μ T ∧
      SatisfiesNGLRWindowLower I (m_of I) η ∧
      0 ≤ C₁ ∧ 0 < β₁ ∧ 0 < β₂ ∧
      SatisfiesLOOKLBound μ p₁ T C₁ β₁ ∧ SatisfiesLOOMomentTwoBound μ p₁ T C₂ β₂ ∧
      SatisfiesNGLRProdMoment μ p₀ T (m_of I) ς ∧ IsNGLRThreshold ς b := by
  let x₁ : ObsSpace 1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  have hx1_ne : x₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : ObsSpace 1 ↦ x 0) h; simp [x₁] at h0
  let μ : Measure (ObsSpace 1) := Measure.dirac 0 + Measure.dirac x₁
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hμ_sf : SigmaFinite μ := inferInstance
  let p₀ : ObsSpace 1 → ℝ := fun x ↦ if x = 0 then 3 / 4 else if x = x₁ then 1 / 4 else 0
  let p₁ : ObsSpace 1 → ℝ := fun x ↦ if x = 0 then 1 / 4 else if x = x₁ then 3 / 4 else 0
  have mkDens (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : a + b = 1) :
      IsProbDensity μ (fun x ↦ if x = 0 then a else if x = x₁ then b else 0) := by
    let p : ObsSpace 1 → ℝ := fun x ↦ if x = 0 then a else if x = x₁ then b else 0
    have hm : Measurable p := Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton x₁) measurable_const measurable_const)
    have hnn : ∀ x, 0 ≤ p x := fun x ↦ by dsimp only [p]; split_ifs <;> linarith
    have hbd : ∀ x, ‖p x‖ ≤ max a b := fun x ↦ by
      dsimp only [p]; split_ifs
      · rw [Real.norm_of_nonneg ha]; exact le_max_left _ _
      · rw [Real.norm_of_nonneg hb]; exact le_max_right _ _
      · rw [norm_zero]; exact le_max_of_le_left ha
    have hi0 : Integrable p (Measure.dirac 0) :=
      (integrable_const (max a b)).mono' hm.aestronglyMeasurable (Eventually.of_forall hbd)
    have hi1 : Integrable p (Measure.dirac x₁) :=
      (integrable_const (max a b)).mono' hm.aestronglyMeasurable (Eventually.of_forall hbd)
    have hint : Integrable p μ := hi0.add_measure hi1
    have htot : ∫ x, p x ∂μ = 1 := by
      rw [integral_add_measure hi0 hi1, integral_dirac, integral_dirac]
      simp [p, hx1_ne, hsum]
    exact ⟨hm, hnn, hint, htot⟩
  have hp₀ : IsProbDensity μ p₀ := mkDens (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hp₁ : IsProbDensity μ p₁ := mkDens (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hac : densityMeasure μ p₁ ≪ densityMeasure μ p₀ := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hQ ↦ ?_
    rw [densityMeasure_def, withDensity_apply _ hE, ← lintegral_indicator hE] at hQ ⊢
    change ∫⁻ x, E.indicator (fun y ↦ ENNReal.ofReal (p₀ y)) x
        ∂(Measure.dirac 0 + Measure.dirac x₁) = 0 at hQ
    rw [lintegral_add_measure, lintegral_dirac' _ (hp₀.measurable.ennreal_ofReal.indicator hE),
      lintegral_dirac' _ (hp₀.measurable.ennreal_ofReal.indicator hE), add_eq_zero] at hQ
    have h0_nm : (0 : ObsSpace 1) ∉ E := fun h0E ↦ by
      have h := hQ.1; rw [Set.indicator_of_mem h0E] at h
      norm_num [p₀] at h
    have h1_nm : x₁ ∉ E := fun h1E ↦ by
      have h := hQ.2; rw [Set.indicator_of_mem h1E] at h
      norm_num [p₀, hx1_ne] at h
    change ∫⁻ x, E.indicator (fun y ↦ ENNReal.ofReal (p₁ y)) x
      ∂(Measure.dirac 0 + Measure.dirac x₁) = 0
    rw [lintegral_add_measure, lintegral_dirac' _ (hp₁.measurable.ennreal_ofReal.indicator hE),
      lintegral_dirac' _ (hp₁.measurable.ennreal_ofReal.indicator hE),
      Set.indicator_of_notMem h0_nm, Set.indicator_of_notMem h1_nm, add_zero]
  have hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤ := by
    refine InformationTheory.klDiv_ne_top_iff.mpr ⟨hac, ?_⟩
    let _ := hp₁.isProbabilityMeasure_densityMeasure
    let f := llr (densityMeasure μ p₁) (densityMeasure μ p₀)
    have hf_m : Measurable f := measurable_llr _ _
    have hsupp : ∀ᵐ x ∂densityMeasure μ p₁, x = 0 ∨ x = x₁ := by
      have hs : MeasurableSet ({(0 : ObsSpace 1), x₁}ᶜ) :=
        ((measurableSet_singleton _).union (measurableSet_singleton _)).compl
      have hμ_null : μ ({(0 : ObsSpace 1), x₁}ᶜ) = 0 := by
        dsimp only [μ]; rw [add_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
        simp
      have hμ_null' : μ {x | ¬(x = 0 ∨ x = x₁)} = 0 := by
        convert hμ_null using 2; ext x; simp [Set.mem_compl_iff]
      exact ae_iff.mpr (densityMeasure_absolutelyContinuous μ p₁ hμ_null')
    exact (integrable_const (max ‖f 0‖ ‖f x₁‖)).mono' hf_m.aestronglyMeasurable
      (hsupp.mono fun x hx ↦ by
        rcases hx with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _])
  have hI_ne0 : densityKLDiv μ p₁ p₀ ≠ 0 := by
    let _ := hp₀.isProbabilityMeasure_densityMeasure
    let _ := hp₁.isProbabilityMeasure_densityMeasure
    intro h0
    have heq := InformationTheory.klDiv_eq_zero_iff.mp h0
    have hmeas0 : (densityMeasure μ p₁) {(0 : ObsSpace 1)} =
        (densityMeasure μ p₀) {(0 : ObsSpace 1)} := congrArg (· {(0 : ObsSpace 1)}) heq
    have hval1 : (densityMeasure μ p₁) {(0 : ObsSpace 1)} = ENNReal.ofReal (1 / 4) := by
      rw [densityMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
        ← lintegral_indicator (measurableSet_singleton 0)]
      change ∫⁻ x, Set.indicator {(0 : ObsSpace 1)} (fun y ↦ ENNReal.ofReal (p₁ y)) x
        ∂(Measure.dirac 0 + Measure.dirac x₁) = _
      rw [lintegral_add_measure,
        lintegral_dirac' _ (hp₁.measurable.ennreal_ofReal.indicator (measurableSet_singleton 0)),
        lintegral_dirac' _ (hp₁.measurable.ennreal_ofReal.indicator (measurableSet_singleton 0))]
      simp [p₁, hx1_ne]
    have hval0 : (densityMeasure μ p₀) {(0 : ObsSpace 1)} = ENNReal.ofReal (3 / 4) := by
      rw [densityMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
        ← lintegral_indicator (measurableSet_singleton 0)]
      change ∫⁻ x, Set.indicator {(0 : ObsSpace 1)} (fun y ↦ ENNReal.ofReal (p₀ y)) x
        ∂(Measure.dirac 0 + Measure.dirac x₁) = _
      rw [lintegral_add_measure,
        lintegral_dirac' _ (hp₀.measurable.ennreal_ofReal.indicator (measurableSet_singleton 0)),
        lintegral_dirac' _ (hp₀.measurable.ennreal_ofReal.indicator (measurableSet_singleton 0))]
      simp [p₀, hx1_ne]
    rw [hval1, hval0, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at hmeas0
    norm_num at hmeas0
  have hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal := ENNReal.toReal_pos hI_ne0 hI_fin
  let I := (densityKLDiv μ p₁ p₀).toReal
  let T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ := fun _ _ ↦ p₁
  have hT : IsLOODensityEstimator μ T := fun _ _ ↦ ⟨hp₁.measurable.comp measurable_snd, fun _ ↦ hp₁⟩
  let m : ℝ → ℕ := m_of I
  have hm_low_I : SatisfiesNGLRWindowLower I m 2 := hm_low hI_pos
  have hkl : SatisfiesLOOKLBound μ p₁ T 1 1 := by
    rw [satisfiesLOOKLBound_iff]
    refine eventually_atTop.mpr ⟨1, fun w _ k n i _ _ _ _ ↦ ?_⟩
    rw [looKLLoss_def]
    let _ := hp₁.isProbabilityMeasure_densityMeasure
    have h0 : ∀ ω, densityKLDiv μ p₁ (looEstimate T k n i ω) = 0 := fun ω ↦ by
      change InformationTheory.klDiv (densityMeasure μ p₁) (densityMeasure μ p₁) = 0
      exact InformationTheory.klDiv_self _
    simp [h0]
  have hm2 : SatisfiesLOOMomentTwoBound μ p₁ T 1 1 := by
    rw [satisfiesLOOMomentTwoBound_iff]
    refine eventually_atTop.mpr ⟨1, fun w _ k n _ hkn _ ↦ ⟨fun i _ ↦ ?_, ?_⟩⟩
    · exact ae_pos_seqObs_iid hp₁ hp₁.measurable (ae_pos_of_isProbDensity hp₁) i
    · have hsum0 (ω : TrajSpace 1) : ∑ i ∈ Finset.Icc k n,
          Real.log (p₁ (seqObs 1 i ω) / looEstimate T k n i ω (seqObs 1 i ω)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          change Real.log (p₁ (seqObs 1 i ω) / p₁ (seqObs 1 i ω)) = 0
          rcases eq_or_ne (p₁ (seqObs 1 i ω)) 0 with h0 | hne
          · simp [h0]
          · rw [div_self hne, Real.log_one]
      have hz : (fun ω ↦ ENNReal.ofReal (((1 / ((n - k + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.Icc k n,
          Real.log (p₁ (seqObs 1 i ω) / looEstimate T k n i ω (seqObs 1 i ω))) ^ 2)) =
          fun _ ↦ 0 := funext fun ω ↦ by
        rw [hsum0 ω, mul_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      rw [hz, lintegral_zero]; exact zero_le
  have hprod : SatisfiesNGLRProdMoment μ p₀ T m 3 := by
    rw [satisfiesNGLRProdMoment_iff]
    refine ⟨by norm_num, ?_⟩
    let P₀ := iidSeqMeasure μ p₀
    let _ := hp₀.isProbabilityMeasure_iidSeqMeasure
    let _ := hp₀.isProbabilityMeasure_densityMeasure
    let g : ObsSpace 1 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (p₁ x / p₀ x)
    have hg_m : Measurable g := (hp₁.measurable.div hp₀.measurable).ennreal_ofReal
    have hg_le : ∫⁻ ω, g (seqObs 1 1 ω) ∂P₀ ≤ 1 := by
      rw [← lintegral_map hg_m (measurable_seqObs 1 1), map_seqObs_iidSeqMeasure hp₀ 1,
        lintegral_densityMeasure hp₀.measurable hg_m]
      calc ∫⁻ x, ENNReal.ofReal (p₀ x) * ENNReal.ofReal (p₁ x / p₀ x) ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (p₁ x) ∂μ := lintegral_mono fun x ↦ by
            rcases le_or_gt (p₀ x) 0 with hp | hp
            · simp [ENNReal.ofReal_eq_zero.mpr hp]
            · rw [← ENNReal.ofReal_mul hp.le]; exact (congrArg ENNReal.ofReal
                (mul_div_cancel₀ _ hp.ne')).le
        _ = 1 := by rw [← ofReal_integral_eq_lintegral_ofReal hp₁.integrable
            (Eventually.of_forall hp₁.nonneg), hp₁.integral_eq_one, ENNReal.ofReal_one]
    have hprod_le : ∀ (k n : ℕ), 1 ≤ k →
        ∫⁻ ω, ∏ i ∈ Finset.Icc k n, g (seqObs 1 i ω) ∂P₀ ≤ 1 := by
      intro k n hk
      induction n with
      | zero => rw [Finset.Icc_eq_empty (by omega : ¬ k ≤ 0)]; simp [measure_univ]
      | succ n ih =>
        by_cases hkn : n + 1 < k
        · rw [Finset.Icc_eq_empty (by omega)]; simp [measure_univ]
        · have hk_le : k ≤ n + 1 := not_lt.mp hkn
          have heq : (fun ω ↦ ∏ i ∈ Finset.Icc k (n + 1), g (seqObs 1 i ω)) =
              (fun ω ↦ ∏ i ∈ Finset.Icc k n, g (seqObs 1 i ω)) *
                (fun ω ↦ g (seqObs 1 (n + 1) ω)) := by
            ext ω; dsimp only [Pi.mul_apply]
            rw [show Finset.Icc k (n + 1) = insert (n + 1) (Finset.Icc k n) from by
              ext i; simp; omega, Finset.prod_insert (by simp), mul_comm]
          let f : TrajSpace 1 → ℝ≥0∞ := fun ω ↦ ∏ i ∈ Finset.Icc k n, g (seqObs 1 i ω)
          let h : TrajSpace 1 → ℝ≥0∞ := fun ω ↦ g (seqObs 1 (n + 1) ω)
          have hf_filt : Measurable[obsFiltration 1 n] f :=
            Finset.measurable_prod _ fun i hi ↦
              hg_m.comp (measurable_seqObs_obsFiltration (hk.trans (Finset.mem_Icc.mp hi).1)
                (Finset.mem_Icc.mp hi).2)
          have hh_comap : Measurable[MeasurableSpace.comap (seqShift n) inferInstance] h := by
            change Measurable[MeasurableSpace.comap (seqShift n) inferInstance]
              ((fun u : TrajSpace 1 ↦ g (u 0)) ∘ seqShift n)
            exact (hg_m.comp (measurable_pi_apply 0)).comp (comap_measurable (seqShift n))
          have hind : IndepFun f h P₀ :=
            indep_of_indep_of_le (indep_obsFiltration_seqShift_iidSeqMeasure hp₀ n)
              hf_filt.comap_le hh_comap.comap_le
          have hh_eq : ∫⁻ ω, h ω ∂P₀ = ∫⁻ ω, g (seqObs 1 1 ω) ∂P₀ := by
            calc ∫⁻ ω, g (seqObs 1 (n + 1) ω) ∂P₀
                = ∫⁻ x, g x ∂P₀.map (seqObs 1 (n + 1)) :=
                  (lintegral_map hg_m (measurable_seqObs 1 (n + 1))).symm
              _ = ∫⁻ x, g x ∂P₀.map (seqObs 1 1) := by
                  rw [map_seqObs_iidSeqMeasure hp₀ (n + 1), map_seqObs_iidSeqMeasure hp₀ 1]
              _ = ∫⁻ ω, g (seqObs 1 1 ω) ∂P₀ :=
                  lintegral_map hg_m (measurable_seqObs 1 1)
          rw [heq, lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
            (hf_filt.mono ((obsFiltration 1).le n) le_rfl)
            (hh_comap.mono (measurable_seqShift n).comap_le le_rfl) hind, hh_eq]
          exact (mul_le_mul ih hg_le zero_le zero_le).trans_eq (mul_one 1)
    filter_upwards [hm_bound hI_pos] with x ⟨hm1, hcard_le⟩
    refine ⟨hm1, fun k hk ↦ ?_⟩
    have hsup_le : (fun ω ↦ (Finset.Icc (k + 1) (k + m x)).sup fun n ↦
        ∏ i ∈ Finset.Icc k n, ENNReal.ofReal (looEstimate T k n i ω (seqObs 1 i ω) /
          p₀ (seqObs 1 i ω))) ≤
        fun ω ↦ ∑ n ∈ Finset.Icc (k + 1) (k + m x),
          ∏ i ∈ Finset.Icc k n, g (seqObs 1 i ω) := fun ω ↦ by
      refine Finset.sup_le fun n hn ↦ ?_
      exact Finset.single_le_sum (f := fun n ↦ ∏ i ∈ Finset.Icc k n, g (seqObs 1 i ω))
        (fun _ _ ↦ zero_le) hn
    have hm_meas : ∀ n ∈ Finset.Icc (k + 1) (k + m x),
        Measurable (fun ω ↦ ∏ i ∈ Finset.Icc k n, g (seqObs 1 i ω)) := fun n _ ↦
      Finset.measurable_prod _ fun i _ ↦ hg_m.comp (measurable_seqObs 1 i)
    refine (lintegral_mono hsup_le).trans ?_
    rw [lintegral_finsetSum _ hm_meas]
    calc ∑ n ∈ Finset.Icc (k + 1) (k + m x), ∫⁻ ω, ∏ i ∈ Finset.Icc k n, g (seqObs 1 i ω) ∂P₀
        ≤ ∑ _n ∈ Finset.Icc (k + 1) (k + m x), (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun n _ ↦ hprod_le k n hk
      _ = ((Finset.Icc (k + 1) (k + m x)).card : ℝ≥0∞) := by simp
      _ = ENNReal.ofReal (m x : ℝ) := by
          rw [Nat.card_Icc, show k + m x + 1 - (k + 1) = m x by omega, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (x ^ (3 : ℝ)) := ENNReal.ofReal_le_ofReal hcard_le
  have hb_ex : ∀ α ∈ Ioo (0 : ℝ) (Real.exp (-8)),
      ∃ y : ℝ, 1 ≤ y ∧ y - 3 * Real.log y = |Real.log α| + Real.log 8 := by
    intro α hα
    let C := |Real.log α| + Real.log 8
    have hlog_lt : Real.log α < -8 := (Real.log_lt_iff_lt_exp hα.1).mpr hα.2
    have hC8 : 8 < C := by
      have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
      have habs : 8 < |Real.log α| := by rw [abs_of_neg (by linarith)]; linarith
      linarith
    let y₁ := 2 * C + 6 * Real.log 8
    have hy1_ge : 8 ≤ y₁ := by
      have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
      dsimp only [y₁]; linarith
    let φ : ℝ → ℝ := fun y ↦ y - 3 * Real.log y
    have hcont : ContinuousOn φ (Icc 8 y₁) :=
      continuousOn_id.sub (continuousOn_const.mul (Real.continuousOn_log.mono
        (fun y hy ↦ ne_of_gt (by linarith [hy.1]))))
    have hlow : φ 8 ≤ C := by
      have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      dsimp only [φ]; linarith
    have hhigh : C ≤ φ y₁ := by
      have hy_pos : 0 < y₁ := by linarith
      have hlog_div : Real.log (y₁ / 8) ≤ y₁ / 8 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hy_pos (by norm_num))
      have hlog_eq : Real.log y₁ = Real.log 8 + Real.log (y₁ / 8) := by
        rw [← Real.log_mul (by norm_num) (div_pos hy_pos (by norm_num)).ne',
          mul_div_cancel₀ _ (by norm_num)]
      dsimp only [φ]
      have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      linarith
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hy1_ge hcont ⟨hlow, hhigh⟩
    exact ⟨y, by linarith [hy_mem.1], hy_eq⟩
  classical
  let b : ℝ → ℝ := fun α ↦
    if h : α ∈ Ioo (0 : ℝ) (Real.exp (-8)) then Classical.choose (hb_ex α h) else 1
  have hb_thresh : IsNGLRThreshold 3 b := by
    rw [isNGLRThreshold_iff]
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-8))] with α hα
    have hspec := Classical.choose_spec (hb_ex α hα)
    simpa only [b, hα, ↓reduceDIte] using hspec
  exact ⟨μ, hμ_sf, p₀, p₁, T, b, 2, 1, 1, 1, 1, 3, hp₀, hp₁, hI_pos, hI_fin, hT, hm_low_I,
    zero_le_one, zero_lt_one, zero_lt_one, hkl, hm2, hprod, hb_thresh⟩

/-- Super-linear power windows `m b = ⌊b ^ ϑ⌋₊` (`1 < ϑ`) satisfy
`SatisfiesNGLRWindowLower I m η` for every `I : ℝ` and `η > 1`. -/
theorem satisfiesNGLRWindowLower_rpow {I η ϑ : ℝ} (hη : 1 < η) (hϑ : 1 < ϑ) :
    SatisfiesNGLRWindowLower I (fun b : ℝ ↦ Nat.floor (b ^ ϑ)) η := by
  refine satisfiesNGLRWindowLower_of_tendsto_atTop hη ?_
  have h1 : Tendsto (fun b : ℝ ↦ b ^ (ϑ - 1) - 1) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hϑ)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hfl := Nat.sub_one_lt_floor (b ^ ϑ)
  have hdiv : b ^ ϑ / b = b ^ (ϑ - 1) := by
    nth_rw 2 [← Real.rpow_one b]; rw [← Real.rpow_sub hb0]
  have h1b : 1 / b ≤ 1 := (div_le_one hb0).mpr hb
  calc b ^ (ϑ - 1) - 1 ≤ b ^ ϑ / b - 1 / b := by linarith
    _ = (b ^ ϑ - 1) / b := (sub_div _ _ _).symm
    _ ≤ (Nat.floor (b ^ ϑ) : ℝ) / b := div_le_div_of_nonneg_right hfl.le hb0.le

/-- Joint non-vacuity witness showing all hypotheses of `nglr_asymptotic_optimality_of_kl_pos`
are simultaneously satisfiable on a non-degenerate two-point model with `m b = ⌊3 * b / I⌋₊ + 2`
and `ς = 3`. -/
theorem exists_nglr_asymptotic_optimality_witness :
    ∃ (μ : Measure (ObsSpace 1)) (_ : SigmaFinite μ) (p₀ p₁ : ObsSpace 1 → ℝ)
      (T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ)
      (m : ℝ → ℕ) (b : ℝ → ℝ) (η C₁ β₁ C₂ β₂ ς : ℝ),
      IsProbDensity μ p₀ ∧ IsProbDensity μ p₁ ∧
      0 < (densityKLDiv μ p₁ p₀).toReal ∧ densityKLDiv μ p₁ p₀ ≠ ⊤ ∧
      IsLOODensityEstimator μ T ∧
      SatisfiesNGLRWindowLower (densityKLDiv μ p₁ p₀).toReal m η ∧
      0 ≤ C₁ ∧ 0 < β₁ ∧ 0 < β₂ ∧
      SatisfiesLOOKLBound μ p₁ T C₁ β₁ ∧ SatisfiesLOOMomentTwoBound μ p₁ T C₂ β₂ ∧
      SatisfiesNGLRProdMoment μ p₀ T m ς ∧ IsNGLRThreshold ς b := by
  let m_of : ℝ → ℝ → ℕ := fun I b ↦ Nat.floor (3 * b / I) + 2
  have hm_low : ∀ {I : ℝ}, 0 < I → SatisfiesNGLRWindowLower I (m_of I) 2 := by
    intro I hI_pos
    have hm_tend : Tendsto (fun b : ℝ ↦ (m_of I b : ℝ) / b) atTop (𝓝 (3 / I)) := by
      have hlo : Tendsto (fun b : ℝ ↦ (3 * b / I + 1) / b) atTop (𝓝 (3 / I)) := by
        have h : (fun b : ℝ ↦ 3 / I + 1 / b) =ᶠ[atTop] fun b ↦ (3 * b / I + 1) / b :=
          (eventually_gt_atTop (0 : ℝ)).mono fun b hb ↦ by field_simp [hb.ne']
        refine Tendsto.congr' h ?_
        simpa using (tendsto_const_nhds (x := 3 / I)).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      have hhi : Tendsto (fun b : ℝ ↦ (3 * b / I + 2) / b) atTop (𝓝 (3 / I)) := by
        have h : (fun b : ℝ ↦ 3 / I + 2 / b) =ᶠ[atTop] fun b ↦ (3 * b / I + 2) / b :=
          (eventually_gt_atTop (0 : ℝ)).mono fun b hb ↦ by field_simp [hb.ne']
        refine Tendsto.congr' h ?_
        simpa using (tendsto_const_nhds (x := 3 / I)).add
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
        have hfl := Nat.sub_one_lt_floor (3 * b / I)
        exact div_le_div_of_nonneg_right (by dsimp only [m_of]; push_cast; linarith) hb.le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
        have hfl := Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) hb.le) hI_pos.le :
          0 ≤ (3 : ℝ) * b / I)
        exact div_le_div_of_nonneg_right (by dsimp only [m_of]; push_cast; linarith) hb.le
    exact satisfiesNGLRWindowLower_of_tendsto_nhds one_lt_two
      (div_le_div_of_nonneg_right (by norm_num) hI_pos.le) hm_tend
  have hm_bound : ∀ {I : ℝ}, 0 < I →
      ∀ᶠ x in atTop, 1 ≤ m_of I x ∧ (m_of I x : ℝ) ≤ x ^ (3 : ℝ) := by
    intro I hI_pos
    filter_upwards [eventually_ge_atTop (max 2 (3 / I + 2))] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hxI : 3 / I + 2 ≤ x := (le_max_right _ _).trans hx
    refine ⟨by dsimp only [m_of]; omega, ?_⟩
    have hfl : (Nat.floor (3 * x / I) : ℝ) ≤ 3 * x / I :=
      Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (by linarith)) hI_pos.le :
        0 ≤ (3 : ℝ) * x / I)
    have hm_le_x2 : (m_of I x : ℝ) ≤ x ^ 2 := by
      dsimp only [m_of]; push_cast
      have hlin : 3 * x / I + 2 ≤ (3 / I + 2) * x := by
        have : (3 / I + 2) * x - (3 * x / I + 2) = 2 * (x - 1) := by ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hxI (by linarith : 0 ≤ x)]
    have hx2_le_x3 : x ^ 2 ≤ x ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
    exact hm_le_x2.trans hx2_le_x3
  obtain ⟨μ, hμ_sf, p₀, p₁, T, b, η, C₁, β₁, C₂, β₂, ς, hrest⟩ :=
    exists_nglr_twoPoint_witness_of_window m_of hm_low hm_bound
  exact ⟨μ, hμ_sf, p₀, p₁, T, m_of (densityKLDiv μ p₁ p₀).toReal, b, η, C₁, β₁, C₂, β₂, ς, hrest⟩

/-- Super-linear joint non-vacuity witness showing all hypotheses of
`nglr_asymptotic_optimality_of_kl_pos` hold simultaneously for `m b = ⌊b ^ (3 / 2 : ℝ)⌋₊ + 2`. -/
theorem exists_nglr_superlinear_asymptotic_optimality_witness :
    ∃ (μ : Measure (ObsSpace 1)) (_ : SigmaFinite μ) (p₀ p₁ : ObsSpace 1 → ℝ)
      (T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ)
      (b : ℝ → ℝ) (η C₁ β₁ C₂ β₂ ς : ℝ),
      let m : ℝ → ℕ := fun x ↦ Nat.floor (x ^ (3 / 2 : ℝ)) + 2
      IsProbDensity μ p₀ ∧ IsProbDensity μ p₁ ∧
      0 < (densityKLDiv μ p₁ p₀).toReal ∧ densityKLDiv μ p₁ p₀ ≠ ⊤ ∧
      IsLOODensityEstimator μ T ∧
      SatisfiesNGLRWindowLower (densityKLDiv μ p₁ p₀).toReal m η ∧
      0 ≤ C₁ ∧ 0 < β₁ ∧ 0 < β₂ ∧
      SatisfiesLOOKLBound μ p₁ T C₁ β₁ ∧ SatisfiesLOOMomentTwoBound μ p₁ T C₂ β₂ ∧
      SatisfiesNGLRProdMoment μ p₀ T m ς ∧ IsNGLRThreshold ς b := by
  let m : ℝ → ℕ := fun x ↦ Nat.floor (x ^ (3 / 2 : ℝ)) + 2
  have hm_low : ∀ {I : ℝ}, 0 < I → SatisfiesNGLRWindowLower I m 2 := by
    intro I _
    refine satisfiesNGLRWindowLower_of_tendsto_atTop one_lt_two ?_
    refine tendsto_atTop_mono' _ ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    have hfl := Nat.sub_one_lt_floor (b ^ (3 / 2 : ℝ))
    have hdiv : b ^ (3 / 2 : ℝ) / b = b ^ (1 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one b]; rw [← Real.rpow_sub hb]; norm_num
    rw [← hdiv]
    refine div_le_div_of_nonneg_right ?_ hb.le
    dsimp only [m]; push_cast; linarith
  have hm_bound : ∀ {I : ℝ}, 0 < I →
      ∀ᶠ x in atTop, 1 ≤ m x ∧ (m x : ℝ) ≤ x ^ (3 : ℝ) := by
    intro I _
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    refine ⟨by dsimp only [m]; omega, ?_⟩
    have hfl : (Nat.floor (x ^ (3 / 2 : ℝ)) : ℝ) ≤ x ^ (3 / 2 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (by linarith) _)
    have hx_pow2 : x ^ (3 / 2 : ℝ) ≤ x ^ 2 := by
      rw [← Real.rpow_natCast x 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hm_le_x2 : (m x : ℝ) ≤ 2 * x ^ 2 := by
      dsimp only [m]; push_cast; nlinarith
    have hx3 : 2 * x ^ 2 ≤ x ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
    exact hm_le_x2.trans hx3
  exact exists_nglr_twoPoint_witness_of_window (fun _ ↦ m) hm_low hm_bound

end Papers.arxiv_2311_15128

end
