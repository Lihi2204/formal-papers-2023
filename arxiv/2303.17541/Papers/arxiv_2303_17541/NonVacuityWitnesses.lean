module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Fabian Taubert, "Nonlinear
   Approximation with Subsampled Rank-1 Lattices", arXiv:2303.17541v2,
   https://arxiv.org/abs/2303.17541v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17541/README.md.
-/

public import Papers.arxiv_2303_17541.SparseFourierDetection

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Non-Vacuity Witnesses for Subsampled Rank-1 Lattice Recovery

Unconditional, non-degenerate (`d = 2`, `|I| >= 2`, `δ' > 0`, `1 - 3 ε > 0`) joint-hypothesis
witnesses for reconstructing rank-1 lattices, Theorem II.2, Lemma A.1, Theorem III.1, and
Theorem III.2. (See `NonVacuityDimIncremental` for the Theorem III.3 witness.)

## Main declarations

- `Papers.arxiv_2303_17541.exists_nondegenerate_reconstructing_rank1Lattice`,
  `nonvacuity_lsqTrigApprox_error_le`, `nonvacuity_norm_ge_of_bdd`,
  `nonvacuity_projFourierCoeff_detected`, and `nonvacuity_approxProjFourierCoeff_detected`.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`): §2.2, Thm II.2,
  Lemma A.1, Theorem III.1, and Theorem III.2.

## Formalization notes

None.
-/

public section
noncomputable section

open scoped ComplexConjugate BigOperators ENNReal
open MeasureTheory Finset ProbabilityTheory

namespace Papers.arxiv_2303_17541

/-- Local Haar measure space on `UnitAddCircle`. -/
local instance instMeasureSpaceUnitAddCircleNV : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩
local instance instIsProbabilityMeasureUnitAddCircleNV :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureTorusVolumeNV (d : ℕ) :
    IsProbabilityMeasure (torusVolume d) := Measure.pi.instIsProbabilityMeasure _

private def wF00 : Fin 2 → ℤ := ![0, 0]
private def wF10 : Fin 2 → ℤ := ![1, 0]
private def wF01 : Fin 2 → ℤ := ![0, 1]
private lemma w00_10 : wF00 ≠ wF10 := fun h ↦ by simpa [wF00, wF10] using congr_fun h 0
private lemma w00_01 : wF00 ≠ wF01 := fun h ↦ by simpa [wF00, wF01] using congr_fun h 1
private lemma w10_01 : wF10 ≠ wF01 := fun h ↦ by simpa [wF10, wF01] using congr_fun h 0
private def wIδ : Finset (Fin 2 → ℤ) := {wF00, wF10}
private def wSupp : Finset (Fin 2 → ℤ) := {wF00, wF10, wF01}
private def wC (k : Fin 2 → ℤ) : ℂ :=
  if k = wF00 then 2 else if k = wF10 then 1 else if k = wF01 then 1 / 20 else 0
private lemma wC_00 : wC wF00 = 2 := by simp [wC]
private lemma wC_10 : wC wF10 = 1 := by simp [wC, w00_10.symm]
private lemma wC_01 : wC wF01 = 1 / 20 := by simp [wC, w00_01.symm, w10_01.symm]
private def wFun (x : UnitAddTorus (Fin 2)) : ℂ :=
  ∑ k ∈ wSupp, wC k * UnitAddTorus.mFourier k x
private lemma wFun_apply (x : UnitAddTorus (Fin 2)) :
    wFun x = 2 * UnitAddTorus.mFourier wF00 x + UnitAddTorus.mFourier wF10 x +
      (1 / 20 : ℂ) * UnitAddTorus.mFourier wF01 x := by
  simp only [wFun, wSupp]
  rw [Finset.sum_insert (by simp [w00_10, w00_01]), Finset.sum_insert (by simp [w10_01]),
    Finset.sum_singleton, wC_00, wC_10, wC_01]; ring
private lemma wC_eq_zero_of_notMem {m : Fin 2 → ℤ} (hm : m ∉ wSupp) : wC m = 0 := by
  have h1 : m ≠ wF00 ∧ m ≠ wF10 ∧ m ≠ wF01 := by simpa [wSupp, not_or] using hm
  simp [wC, h1.1, h1.2.1, h1.2.2]
private lemma wFun_cont : Continuous wFun :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (UnitAddTorus.mFourier k).continuous
private lemma wFun_coeff (m : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff wFun m = wC m := by
  rw [show wFun = fun x ↦ ∑ k ∈ wSupp, wC k * UnitAddTorus.mFourier k x from rfl,
    mFourierCoeff_trigPoly]
  split_ifs with hm
  · rfl
  · exact (wC_eq_zero_of_notMem hm).symm
private lemma wFun_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff wFun m) :=
  summable_of_ne_finset_zero fun m hm ↦ by rw [wFun_coeff]; exact wC_eq_zero_of_notMem hm
private lemma wFun_nonconst : ∃ x y : UnitAddTorus (Fin 2), wFun x ≠ wFun y := by
  by_contra h; push Not at h
  have hc1 : UnitAddTorus.mFourierCoeff wFun wF10 = 1 := by rw [wFun_coeff, wC_10]
  have h1 : (fun _ : UnitAddTorus (Fin 2) ↦ wFun 0) =
      fun x ↦ ∑ k ∈ ({0} : Finset (Fin 2 → ℤ)), wFun 0 * UnitAddTorus.mFourier k x := by
    ext x; simp [UnitAddTorus.mFourier_zero]
  have hne : wF10 ≠ 0 := fun e ↦ w00_10 (by rw [e]; ext j; fin_cases j <;> rfl)
  have hc0 : UnitAddTorus.mFourierCoeff (fun _ ↦ wFun 0) wF10 = 0 := by
    rw [h1, mFourierCoeff_trigPoly]; simp [hne]
  rw [show wFun = fun _ ↦ wFun 0 from funext fun x ↦ h x 0, hc0] at hc1; norm_num at hc1
private lemma w_pos_prob : 0 < 1 - 2 * Real.exp (-1) := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  rw [Real.exp_neg, inv_eq_one_div]
  linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) h2]
private lemma w_rec_2d :
    IsReconstructingOn (rank1LatticePoint 5 fun j : Fin 2 ↦ ((![1, 2] : Fin 2 → ℤ) j : ℝ))
      wSupp := by
  rw [isReconstructingOn_rank1LatticePoint_iff (by decide : 0 < 5) ![1, 2] wSupp]
  intro m hm hdvd; rcases mem_diffSet_iff.mp hm with ⟨k, hk, l, hl, rfl⟩
  rcases (by simpa [wSupp] using hk : k = wF00 ∨ k = wF10 ∨ k = wF01) with rfl | rfl | rfl <;>
    rcases (by simpa [wSupp] using hl : l = wF00 ∨ l = wF10 ∨ l = wF01) with rfl | rfl | rfl
  · exact sub_self _
  all_goals simp only [Fin.sum_univ_two, Pi.sub_apply, wF00, wF10, wF01, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdvd; first | exact sub_self _ | omega
private lemma wIδ_card : wIδ.card = 2 := by simpa [wIδ] using Finset.card_pair w00_10
private lemma wSupp_card : wSupp.card = 3 := by
  rw [wSupp, Finset.card_insert_of_notMem (by simp [w00_10, w00_01]), Finset.card_pair w10_01]
private lemma wIδ_sub_supp : wIδ ⊆ wSupp := by
  rw [wIδ]; exact Finset.insert_subset_iff.mpr ⟨by simp [wSupp], by simp [wSupp]⟩
private lemma log2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]

/-- Non-degenerate (`d = 2`, `|I| = 3 ≥ 2`, `0 < 1 - 2 e^{-t}`) witness instantiating the
reconstructing rank-1 lattice divisibility characterization and oversampling condition. -/
theorem exists_nondegenerate_reconstructing_rank1Lattice :
    ∃ (M n : ℕ) (z : Fin 2 → ℤ) (I : Finset (Fin 2 → ℤ)) (t : ℝ),
      0 < M ∧ 2 ≤ I.card ∧ IsReconstructingOn (rank1LatticePoint M fun j ↦ (z j : ℝ)) I ∧
      0 < t ∧ 12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ) ∧
      0 < 1 - 2 * Real.exp (-t) := by
  refine ⟨5, 120, ![1, 2], wSupp, 1, by decide, by rw [wSupp_card]; decide, w_rec_2d,
    by norm_num, ?_, w_pos_prob⟩
  rw [wSupp_card]; norm_num
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

private def unifFin5 : Measure (Fin 5) := ((5 : ℕ) : ℝ≥0∞)⁻¹ • Measure.count
private lemma unifFin5_isUnif : ProbabilityTheory.IsUniformFintype (id : Fin 5 → Fin 5) unifFin5 :=
  isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [unifFin5]⟩
private lemma unifFin5_isProb : IsProbabilityMeasure unifFin5 :=
    unifFin5_isUnif.isProbabilityMeasure
private def piUnif5 (n : ℕ) : Measure (Fin n → Fin 5) := Measure.pi fun _ ↦ unifFin5
private lemma piUnif5_isProb (n : ℕ) : IsProbabilityMeasure (piUnif5 n) := by
  have := unifFin5_isProb; exact Measure.pi.instIsProbabilityMeasure _
private def torusSample (r : ℕ) : Measure (Fin r → UnitAddTorus (Fin (2 - 1))) :=
  Measure.pi fun _ ↦ torusVolume (2 - 1)
private lemma torusSample_isProb (r : ℕ) : IsProbabilityMeasure (torusSample r) :=
  Measure.pi.instIsProbabilityMeasure _
private lemma piUnif5_isUnif (n : ℕ) (r : Fin n) :
    ProbabilityTheory.IsUniformFintype (fun ω : Fin n → Fin 5 ↦ ω r) (piUnif5 n) := by
  have : IsProbabilityMeasure unifFin5 := unifFin5_isProb
  refine isUniformFintype_iff.mpr
    ⟨fun a ↦ (measurable_pi_apply r) (measurableSet_singleton a), fun a ↦ ?_⟩
  rw [show (fun ω : Fin n → Fin 5 ↦ ω r) ⁻¹' ({a} : Set (Fin 5)) =
      Function.eval r ⁻¹' ({a} : Set (Fin 5)) from rfl, piUnif5,
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ unifFin5) r).measure_preimage
      (measurableSet_singleton a).nullMeasurableSet]
  exact unifFin5_isUnif.measure_preimage_singleton a
private lemma piUnif5_iIndep (n : ℕ) :
    ProbabilityTheory.iIndepFun (fun (r : Fin n) (ω : Fin n → Fin 5) ↦ ω r) (piUnif5 n) := by
  have := unifFin5_isProb
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ measurable_id.aemeasurable
private lemma torusSample_iIndep (r : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin r) (ω : Fin r → UnitAddTorus (Fin (2 - 1))) ↦ ω i)
      (torusSample r) :=
  ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ measurable_id.aemeasurable
private lemma torusSample_hasLaw (r : ℕ) (i : Fin r) :
    ProbabilityTheory.HasLaw (fun ω : Fin r → UnitAddTorus (Fin (2 - 1)) ↦ ω i)
      (torusVolume (2 - 1)) (torusSample r) :=
  (MeasureTheory.measurePreserving_eval (fun _ : Fin r ↦ torusVolume (2 - 1)) i).hasLaw
private lemma iIndepFun_comp_mp {Ω Ω' ι : Type*} {β : ι → Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [(i : ι) → MeasurableSpace (β i)] {μ : Measure Ω} {μ' : Measure Ω'}
    {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ μ') {X : (i : ι) → Ω' → β i}
    (hX_meas : ∀ i, Measurable (X i)) (hX_ind : ProbabilityTheory.iIndepFun X μ') :
    ProbabilityTheory.iIndepFun (fun i ω ↦ X i (φ ω)) μ := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hX_ind ⊢; intro S sets hsets
  rw [show (⋂ i ∈ S, (fun ω ↦ X i (φ ω)) ⁻¹' sets i) = φ ⁻¹' (⋂ i ∈ S, X i ⁻¹' sets i) by
      ext ω; simp,
    hφ.measure_preimage (Finset.measurableSet_biInter S fun i hi ↦
      (hX_meas i) (hsets i hi)).nullMeasurableSet, hX_ind S hsets]
  exact Finset.prod_congr rfl fun i hi ↦
    (hφ.measure_preimage ((hX_meas i) (hsets i hi)).nullMeasurableSet).symm

/-- Joint-hypothesis witness for **Theorem II.2** (`measureReal_lsqTrigApprox_error_le`) with
`d = 2`, `|I| = 2`, non-constant `f`, and `1 - 2 * exp (-t) > 0`. -/
theorem nonvacuity_lsqTrigApprox_error_le :
    ∃ (M n : ℕ) (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (f : UnitAddTorus (Fin 2) → ℂ) (X_M : Fin M → UnitAddTorus (Fin 2))
      (I I_M : Finset (Fin 2 → ℤ)) (t : ℝ) (idx : Fin n → Ω → Fin M),
      @IsProbabilityMeasure Ω mΩ μ ∧ 2 ≤ I.card ∧ (∃ x y, f x ≠ f y) ∧
      0 < 1 - 2 * Real.exp (-t) ∧ MemLp f 2 (torusVolume 2) ∧
      BddAbove (Set.range fun x ↦ ‖f x - fourierProj I_M f x‖) ∧
      IsReconstructingOn X_M I_M ∧ I ⊆ I_M ∧ I.Nonempty ∧ 0 < t ∧
      12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ) ∧
      ProbabilityTheory.iIndepFun idx μ ∧
      (∀ r : Fin n, ProbabilityTheory.IsUniformFintype (idx r) μ) ∧
      1 - 2 * Real.exp (-t) ≤ μ.real {ω | let X := fun r ↦ X_M (idx r ω)
        l2NormSq (fun x ↦ f x - lsqTrigApprox I X f x) ≤
          (3 * l2Norm (fun x ↦ f x - fourierProj I f x) + Real.sqrt (2 / (9 * (I.card : ℝ))) *
            supNorm (fun x ↦ fourierProj I_M f x - fourierProj I f x)) ^ 2 +
            4 * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2 ∧
        l2NormSq (fun x ↦ f x - lsqTrigApprox I X f x) ≤
          (3 + Real.sqrt (2 * ((I_M \ I).card : ℝ) / (9 * (I.card : ℝ)))) ^ 2 *
            l2NormSq (fun x ↦ f x - fourierProj I f x) +
            4 * supNorm (fun x ↦ f x - fourierProj I_M f x) ^ 2} := by
  have : IsProbabilityMeasure (piUnif5 48) := piUnif5_isProb 48
  let X_M : Fin 5 → UnitAddTorus (Fin 2) :=
    rank1LatticePoint 5 fun j : Fin 2 ↦ ((![1, 2] : Fin 2 → ℤ) j : ℝ)
  have hf_mem : MemLp wFun 2 (torusVolume 2) :=
    wFun_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_bdd : BddAbove (Set.range fun x ↦ ‖wFun x - fourierProj wSupp wFun x‖) :=
    bddAbove_norm_range_continuousMap (⟨wFun, wFun_cont⟩ - fourierProj wSupp wFun)
  have hI_ne : wIδ.Nonempty := ⟨wF00, by simp [wIδ]⟩
  have hn : 12 * (wIδ.card : ℝ) * (Real.log (wIδ.card : ℝ) + 1) ≤ (48 : ℝ) := by
    have hlog := log2_le1; rw [wIδ_card]; norm_num; nlinarith
  have hmain := measureReal_lsqTrigApprox_error_le hf_mem hf_bdd w_rec_2d wIδ_sub_supp hI_ne
    (by norm_num : (0 : ℝ) < 1) hn (piUnif5_iIndep 48) (piUnif5_isUnif 48)
  exact ⟨5, 48, Fin 48 → Fin 5, inferInstance, piUnif5 48, wFun, X_M, wIδ, wSupp, 1,
    fun r ω ↦ ω r, piUnif5_isProb 48, by rw [wIδ_card], wFun_nonconst,
    w_pos_prob, hf_mem, hf_bdd, w_rec_2d, wIδ_sub_supp, hI_ne, by norm_num, hn, piUnif5_iIndep 48,
    piUnif5_isUnif 48, hmain⟩

/-- Joint-hypothesis non-vacuity witness for **Lemma A.1** (`measureReal_norm_ge_of_bdd`) on
`UnitAddTorus (Fin 2)` with non-constant `wFun`, `δ' = 1`, `M_inf = 61 / 20`, and positive
lower tail bound. -/
theorem nonvacuity_norm_ge_of_bdd :
    ∃ (α : Type) (mα : MeasurableSpace α) (ν : Measure α) (g : α → ℂ) (δ' M_inf : ℝ),
      @IsProbabilityMeasure α mα ν ∧ (∃ x y, g x ≠ g y) ∧ 0 < δ' ∧ 0 < M_inf ∧
      0 < ((∫ x, ‖g x‖ ^ 2 ∂ν) - δ' ^ 2) / M_inf ^ 2 ∧ Measurable g ∧ (∀ x, ‖g x‖ ≤ M_inf) ∧
      ((∫ x, ‖g x‖ ^ 2 ∂ν) - δ' ^ 2) / M_inf ^ 2 ≤ ν.real {x | δ' ≤ ‖g x‖} := by
  have hm1 : ∀ (k : Fin 2 → ℤ) (x : UnitAddTorus (Fin 2)), ‖UnitAddTorus.mFourier k x‖ ≤ 1 :=
    fun k x ↦ ((UnitAddTorus.mFourier k).norm_coe_le_norm x).trans_eq UnitAddTorus.mFourier_norm
  have hbdd : ∀ x, ‖wFun x‖ ≤ (61 / 20 : ℝ) := fun x ↦ by
    rw [wFun_apply]
    have h1 := norm_add_le (2 * UnitAddTorus.mFourier wF00 x + UnitAddTorus.mFourier wF10 x)
      ((1 / 20 : ℂ) * UnitAddTorus.mFourier wF01 x)
    have h2 := norm_add_le (2 * UnitAddTorus.mFourier wF00 x) (UnitAddTorus.mFourier wF10 x)
    have h0 := mul_le_mul_of_nonneg_left (hm1 wF00 x) (by norm_num : (0 : ℝ) ≤ 2)
    have h3 := mul_le_mul_of_nonneg_left (hm1 wF01 x) (by norm_num : (0 : ℝ) ≤ 1 / 20)
    simp only [norm_mul, Complex.norm_ofNat, norm_div, norm_one] at h1 h2
    linarith [hm1 wF10 x]
  have hl2 : ∫ x, ‖wFun x‖ ^ 2 ∂(torusVolume 2) = 5 + 1 / 400 := by
    rw [← l2NormSq_def, show wFun = fun x ↦ ∑ k ∈ wSupp, wC k * UnitAddTorus.mFourier k x from rfl,
      l2NormSq_trigPoly, wSupp, Finset.sum_insert (by simp [w00_10, w00_01]),
      Finset.sum_insert (by simp [w10_01]), Finset.sum_singleton, wC_00, wC_10, wC_01]; norm_num
  exact ⟨UnitAddTorus (Fin 2), inferInstance, torusVolume 2, wFun, 1, 61 / 20, inferInstance,
    wFun_nonconst, by norm_num, by norm_num, by rw [hl2]; norm_num, wFun_cont.measurable, hbdd,
    measureReal_norm_ge_of_bdd wFun_cont.measurable (by norm_num) hbdd⟩

private lemma wIδ_iff (m : Fin 2 → ℤ) :
    m ∈ wIδ ↔ (1 : ℝ) ≤ ‖UnitAddTorus.mFourierCoeff wFun m‖ := by
  rw [wFun_coeff]
  by_cases h00 : m = wF00; · subst h00; simp [wIδ, wC_00]
  by_cases h10 : m = wF10; · subst h10; simp [wIδ, wC_10]
  by_cases h01 : m = wF01
  · subst h01; simp only [wIδ, Finset.mem_insert, Finset.mem_singleton, h00, h10, or_self,
      false_iff, not_le, wC_01]; norm_num
  simp [wIδ, wC, h00, h10, h01]
private lemma wFun_tail_tsum :
    ∑' m : {m : Fin 2 → ℤ // m ∉ wIδ}, ‖UnitAddTorus.mFourierCoeff wFun m.1‖ = 1 / 20 := by
  rw [tsum_eq_single (⟨wF01, by simp [wIδ, w00_01.symm, w10_01.symm]⟩ : _)]
  · rw [wFun_coeff]; simp [wC_01]
  · rintro ⟨m, hm⟩ hne; rw [wFun_coeff]
    have ⟨h00, h10, h01⟩ : m ≠ wF00 ∧ m ≠ wF10 ∧ m ≠ wF01 :=
      ⟨fun h ↦ hm (by simp [wIδ, h]), fun h ↦ hm (by simp [wIδ, h]), fun h ↦ hne (Subtype.ext h)⟩
    simp [wC, h00, h10, h01]
private lemma wFun_l2_tail : l2Norm (fun x ↦ wFun x - fourierProj wIδ wFun x) = 1 / 20 := by
  have hdiff : (fun x ↦ wFun x - fourierProj wIδ wFun x) =
      fun x ↦ ∑ k ∈ ({wF01} : Finset (Fin 2 → ℤ)), (1 / 20 : ℂ) * UnitAddTorus.mFourier k x := by
    ext x; rw [wFun_apply, fourierProj_apply, wIδ, Finset.sum_pair w00_10, Finset.sum_singleton,
      wFun_coeff, wFun_coeff, wC_00, wC_10]; ring
  rw [l2Norm_def, hdiff, l2NormSq_trigPoly, Finset.sum_singleton,
    show ‖(1 / 20 : ℂ)‖ ^ 2 = (1 / 20 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private def wIt : Finset (Fin 1 → ℤ) := {![0], ![1]}
private def wItM : Finset (Fin 1 → ℤ) := {![0], ![1], ![2]}
private lemma wIt_card : wIt.card = 2 := by simp [wIt]
private lemma projFreqSet_wIδ : projFreqSet (by decide : 1 ≤ 2) wIδ = wIt := by
  ext k; rw [mem_projFreqSet_iff]; simp only [wIδ, wIt, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨m, rfl | rfl, rfl⟩ <;> [left; right] <;> (ext j; fin_cases j; rfl),
    by rintro (rfl | rfl); exacts [⟨wF00, Or.inl rfl, by ext j; fin_cases j; rfl⟩,
      ⟨wF10, Or.inr rfl, by ext j; fin_cases j; rfl⟩]⟩
private lemma wIt_sub_ItM : wIt ⊆ wItM := by
  rw [wIt]; exact Finset.insert_subset_iff.mpr ⟨by simp [wItM], by simp [wItM]⟩
private lemma w_rec_1d :
    IsReconstructingOn (rank1LatticePoint 5 (fun _ : Fin 1 ↦ (1 : ℝ))) wItM := by
  rw [show (fun _ : Fin 1 ↦ (1 : ℝ)) = fun j ↦ ((fun _ : Fin 1 ↦ (1 : ℤ)) j : ℝ) from by
    ext j; simp, isReconstructingOn_rank1LatticePoint_iff (by decide : 0 < 5) _ wItM]
  intro m hm hdvd; rcases mem_diffSet_iff.mp hm with ⟨k, hk, l, hl, rfl⟩
  rcases (by simpa [wItM] using hk : k = ![0] ∨ k = ![1] ∨ k = ![2]) with rfl | rfl | rfl <;>
    rcases (by simpa [wItM] using hl : l = ![0] ∨ l = ![1] ∨ l = ![2]) with rfl | rfl | rfl
  · exact sub_self _
  all_goals (
    simp only [Fin.sum_univ_one, Pi.sub_apply, Matrix.cons_val_zero, Nat.cast_ofNat] at hdvd
    first | exact sub_self _ | omega)
private lemma wFun_cyl_zero :
    supNorm (fun y ↦ wFun y - projCylinder (by decide : 1 ≤ 2) wItM wFun y) = 0 := by
  have hsub : projFreqSet (by decide : 1 ≤ 2) wSupp ⊆ wItM := fun k hk ↦ by
    obtain ⟨m, hm, rfl⟩ := (mem_projFreqSet_iff (by decide : 1 ≤ 2)).mp hk
    rcases (by simpa [wSupp] using hm : m = wF00 ∨ m = wF10 ∨ m = wF01) with rfl | rfl | rfl <;>
      simp only [wItM, Finset.mem_insert, Finset.mem_singleton]
    · left; ext j; fin_cases j; rfl
    · right; left; ext j; fin_cases j; rfl
    · left; ext j; fin_cases j; rfl
  have hle := supNorm_sub_projCylinder_le_tsum_tail (by decide : 1 ≤ 2) wFun_cont wFun_sum hsub
  have htail0 : ∑' m : {m : Fin 2 → ℤ // m ∉ wSupp}, ‖UnitAddTorus.mFourierCoeff wFun m.1‖ = 0 := by
    rw [show (fun m : {m : Fin 2 → ℤ // m ∉ wSupp} ↦
        ‖UnitAddTorus.mFourierCoeff wFun m.1‖) = (fun _ ↦ 0) from
      funext fun ⟨m, hm⟩ ↦ by rw [wFun_coeff, wC_eq_zero_of_notMem hm, norm_zero], tsum_zero]
  linarith [supNorm_nonneg (fun y ↦ wFun y - projCylinder (by decide : 1 ≤ 2) wItM wFun y)]
private lemma w_r_bound :
    4 * ((wIδ.card : ℝ) + (1 / (1 : ℝ) ^ 2) *
        (∑' m : {m : Fin 2 → ℤ // m ∉ wIδ}, ‖UnitAddTorus.mFourierCoeff wFun m.1‖) ^ 2) *
      (Real.log (wIδ.card : ℝ) + Real.log (1 / (1 / 20 : ℝ))) ≤ (50 : ℝ) := by
  have hlog2 := log2_le1
  have hlog20 : Real.log (20 : ℝ) ≤ 5 := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 20) (by norm_num : (20 : ℝ) ≤ 2 ^ 5)
    rw [Real.log_pow] at h1; norm_num at h1; linarith
  rw [wIδ_card, wFun_tail_tsum]; norm_num; nlinarith
private lemma w_delta_prime_le :
    (1 / 4 : ℝ) ≤ (1 : ℝ) / Real.sqrt 2 -
      4 * l2Norm (fun x ↦ wFun x - fourierProj wIδ wFun x) -
      2 * supNorm (fun y ↦ wFun y - projCylinder (by decide : 1 ≤ 2) wItM wFun y) := by
  rw [wFun_l2_tail, wFun_cyl_zero]
  have hdiv : (9 / 20 : ℝ) ≤ 1 / Real.sqrt 2 := (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    ((pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 2 ≠ 0)).mp
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num))
  linarith

/-- Joint-hypothesis non-vacuity witness for **Theorem III.1**
(`measureReal_projFourierCoeff_detected`) with `d = 2`, `t = 1`, `|I_δ| = 2`, non-constant `f`,
`δ' > 0`, and `1 - ε > 0`. -/
theorem nonvacuity_projFourierCoeff_detected :
    ∃ (ht : 1 ≤ 2) (r : ℕ) (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (f : UnitAddTorus (Fin 2) → ℂ) (ε δ δ' : ℝ) (I_δ : Finset (Fin 2 → ℤ))
      (ξ : Fin r → Ω → UnitAddTorus (Fin (2 - 1))),
      @IsProbabilityMeasure Ω mΩ μ ∧ 2 ≤ I_δ.card ∧ 2 ≤ (projFreqSet ht I_δ).card ∧
      (∃ x y, f x ≠ f y) ∧ 0 < δ' ∧ 0 < 1 - ε ∧ Continuous f ∧
      Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m) ∧ 0 < ε ∧ 0 < δ ∧ δ' ≤ δ / Real.sqrt 2 ∧
      (∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖) ∧
      4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
          (∑' m : {m : Fin 2 → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ) ∧
      (∀ i : Fin r, Measurable (ξ i)) ∧ ProbabilityTheory.iIndepFun ξ μ ∧
      (∀ i : Fin r, ProbabilityTheory.HasLaw (ξ i) (torusVolume (2 - 1)) μ) ∧
      1 - ε ≤ μ.real {ω | ∀ k ∈ projFreqSet ht I_δ,
        ∃ i : Fin r, δ' ≤ ‖projFourierCoeff ht f k (ξ i ω)‖} := by
  have : IsProbabilityMeasure (torusSample 50) := torusSample_isProb 50
  let ht : 1 ≤ 2 := by decide
  have hξ_meas : ∀ i : Fin 50, Measurable (fun ω : Fin 50 → UnitAddTorus (Fin (2 - 1)) ↦ ω i) :=
    fun i ↦ measurable_pi_apply i
  have hδ'_le : (1 / 4 : ℝ) ≤ (1 : ℝ) / Real.sqrt 2 := by
    linarith [w_delta_prime_le, l2Norm_nonneg (fun x ↦ wFun x - fourierProj wIδ wFun x),
      supNorm_nonneg (fun y ↦ wFun y - projCylinder ht wItM wFun y)]
  have hmain := measureReal_projFourierCoeff_detected ht wFun_cont wFun_sum
    (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (0 : ℝ) < 1) hδ'_le wIδ_iff w_r_bound hξ_meas
    (torusSample_iIndep 50) (torusSample_hasLaw 50)
  exact ⟨ht, 50, Fin 50 → UnitAddTorus (Fin (2 - 1)), inferInstance, torusSample 50, wFun, 1 / 20,
    1, 1 / 4, wIδ, fun i ω ↦ ω i, torusSample_isProb 50, by rw [wIδ_card],
    by rw [projFreqSet_wIδ, wIt_card], wFun_nonconst, by norm_num, by norm_num, wFun_cont, wFun_sum,
    by norm_num, by norm_num, hδ'_le, wIδ_iff, w_r_bound, hξ_meas, torusSample_iIndep 50,
    torusSample_hasLaw 50, hmain⟩

private abbrev wΩ₁ := Fin 50 → UnitAddTorus (Fin (2 - 1))
private abbrev wΩ₂ := Fin 300 → Fin 5
private def wProd : Measure (wΩ₁ × wΩ₂) := (torusSample 50).prod (piUnif5 300)
private lemma wProd_isProb : IsProbabilityMeasure wProd := by
  have := torusSample_isProb 50; have := piUnif5_isProb 300
  exact Measure.prod.instIsProbabilityMeasure (torusSample 50) (piUnif5 300)
private lemma w_hn_bound : 12 * (wIt.card : ℝ) *
    (Real.log (wIt.card : ℝ) + Real.log (2 * (50 : ℝ) / (1 / 20 : ℝ))) ≤ (300 : ℝ) := by
  have hlog2 := log2_le1
  have hlog2000 : Real.log (2000 : ℝ) ≤ 11 := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2000) (by norm_num : (2000 : ℝ) ≤ 2 ^ 11)
    rw [Real.log_pow] at h1; norm_num at h1; linarith
  rw [wIt_card]; norm_num; nlinarith
private lemma w_card_diff : ((wItM \ wIt).card : ℝ) ≤ (9 / 2 : ℝ) * (wIt.card : ℝ) := by
  rw [wIt_card]; have : ((wItM \ wIt).card : ℝ) ≤ 3 := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (by simp [wItM])
  linarith
private lemma wProd_unif (j : Fin 300) :
    ProbabilityTheory.IsUniformFintype (fun ω : wΩ₁ × wΩ₂ ↦ ω.2 j) wProd := by
  have : IsProbabilityMeasure (torusSample 50) := torusSample_isProb 50
  refine isUniformFintype_iff.mpr ⟨fun a ↦ ((measurable_pi_apply j).comp measurable_snd)
    (measurableSet_singleton a), fun a ↦ ?_⟩
  rw [show (fun ω : wΩ₁ × wΩ₂ ↦ ω.2 j) ⁻¹' ({a} : Set (Fin 5)) =
      Prod.snd ⁻¹' ((fun ω₂ : wΩ₂ ↦ ω₂ j) ⁻¹' ({a} : Set (Fin 5))) from rfl, wProd,
    MeasureTheory.measurePreserving_snd.measure_preimage
      ((measurable_pi_apply j) (measurableSet_singleton a)).nullMeasurableSet]
  exact (piUnif5_isUnif 300 j).measure_preimage_singleton a

/-- Joint-hypothesis non-vacuity witness for **Theorem III.2**
(`measureReal_approxProjFourierCoeff_detected`) with `d = 2`, `t = 1`, `|I_δ| = 2`, `|I_t| = 2`,
non-constant `f`, `δ' > 0`, and `1 - 3 * ε > 0`. -/
theorem nonvacuity_approxProjFourierCoeff_detected :
    ∃ (ht : 1 ≤ 2) (M n r : ℕ) (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (f : UnitAddTorus (Fin 2) → ℂ) (ε δ δ' : ℝ) (I_δ : Finset (Fin 2 → ℤ))
      (I_t I_t_M : Finset (Fin 1 → ℤ)) (X_M : Ω → Fin M → UnitAddTorus (Fin 1))
      (ξ : Fin r → Ω → UnitAddTorus (Fin (2 - 1))) (idx : Fin n → Ω → Fin M),
      @IsProbabilityMeasure Ω mΩ μ ∧ 2 ≤ I_δ.card ∧ 2 ≤ I_t.card ∧ (∃ x y, f x ≠ f y) ∧
      0 < δ' ∧ 0 < 1 - 3 * ε ∧ Continuous f ∧ Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m) ∧
      0 < ε ∧ 0 < δ ∧ (∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖) ∧
      projFreqSet ht I_δ ⊆ I_t ∧ I_t ⊆ I_t_M ∧
      ((I_t_M \ I_t).card : ℝ) ≤ (9 / 2 : ℝ) * (I_t.card : ℝ) ∧
      δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
        2 * supNorm (fun y ↦ f y - projCylinder ht I_t_M f y) ∧
      4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
          (∑' m : {m : Fin 2 → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ) ∧
      12 * (I_t.card : ℝ) * (Real.log (I_t.card : ℝ) + Real.log (2 * (r : ℝ) / ε)) ≤ (n : ℝ) ∧
      Measurable X_M ∧ 1 - ε ≤ μ.real {ω | IsReconstructingOn (X_M ω) I_t_M} ∧
      (∀ i : Fin r, Measurable (ξ i)) ∧ ProbabilityTheory.iIndepFun ξ μ ∧
      (∀ i : Fin r, ProbabilityTheory.HasLaw (ξ i) (torusVolume (2 - 1)) μ) ∧
      ProbabilityTheory.iIndepFun idx μ ∧
        (∀ j : Fin n, ProbabilityTheory.IsUniformFintype (idx j) μ) ∧
      ProbabilityTheory.IndepFun (fun ω ↦ (X_M ω, fun i ↦ ξ i ω)) (fun ω j ↦ idx j ω) μ ∧
      1 - 3 * ε ≤ μ.real {ω | ∀ k ∈ projFreqSet ht I_δ, ∃ i : Fin r, δ' ≤
        ‖approxProjFourierCoeff ht I_t (fun j ↦ X_M ω (idx j ω)) f k (ξ i ω)‖} := by
  have := torusSample_isProb 50; have := piUnif5_isProb 300; have := wProd_isProb
  let ht : 1 ≤ 2 := by decide
  let xM₀ : Fin 5 → UnitAddTorus (Fin 1) := rank1LatticePoint 5 fun _ : Fin 1 ↦ (1 : ℝ)
  let X_M : wΩ₁ × wΩ₂ → Fin 5 → UnitAddTorus (Fin 1) := fun _ ↦ xM₀
  let ξ : Fin 50 → wΩ₁ × wΩ₂ → UnitAddTorus (Fin (2 - 1)) := fun i ω ↦ ω.1 i
  let idx : Fin 300 → wΩ₁ × wΩ₂ → Fin 5 := fun j ω ↦ ω.2 j
  have hsub_proj : projFreqSet ht wIδ ⊆ wIt := by rw [projFreqSet_wIδ]
  have hrec : 1 - (1 / 20 : ℝ) ≤ wProd.real {ω | IsReconstructingOn (X_M ω) wItM} := by
    rw [show {ω : wΩ₁ × wΩ₂ | IsReconstructingOn (X_M ω) wItM} = Set.univ from by
      ext ω; simp [X_M, xM₀, w_rec_1d], probReal_univ]; norm_num
  have hξ_m : ∀ i : Fin 50, Measurable (ξ i) := fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hξ_ind : ProbabilityTheory.iIndepFun ξ wProd := iIndepFun_comp_mp
    (MeasureTheory.measurePreserving_fst (μ := torusSample 50) (ν := piUnif5 300))
    (fun i ↦ measurable_pi_apply i) (torusSample_iIndep 50)
  have hξ_law : ∀ i : Fin 50, ProbabilityTheory.HasLaw (ξ i) (torusVolume (2 - 1)) wProd :=
    fun i ↦ ((MeasureTheory.measurePreserving_eval (fun _ : Fin 50 ↦ torusVolume (2 - 1)) i).comp
      MeasureTheory.measurePreserving_fst).hasLaw
  have hind_idx : ProbabilityTheory.iIndepFun idx wProd := iIndepFun_comp_mp
    (MeasureTheory.measurePreserving_snd (μ := torusSample 50) (ν := piUnif5 300))
    (fun j ↦ measurable_pi_apply j) (piUnif5_iIndep 300)
  have hind_joint : ProbabilityTheory.IndepFun (fun ω ↦ (X_M ω, fun i ↦ ξ i ω))
      (fun ω j ↦ idx j ω) wProd := ProbabilityTheory.indepFun_prod
    (μ := torusSample 50) (ν := piUnif5 300) (X := fun ω₁ : wΩ₁ ↦ (xM₀, ω₁))
    (Y := fun ω₂ : wΩ₂ ↦ ω₂) (measurable_const.prodMk measurable_id) measurable_id
  have hmain := measureReal_approxProjFourierCoeff_detected ht wFun_cont wFun_sum
    (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (0 : ℝ) < 1) wIδ_iff hsub_proj
    wIt_sub_ItM w_card_diff w_delta_prime_le w_r_bound w_hn_bound measurable_const hrec hξ_m
    hξ_ind hξ_law hind_idx wProd_unif hind_joint
  exact ⟨ht, 5, 300, 50, wΩ₁ × wΩ₂, inferInstance, wProd, wFun, 1 / 20, 1, 1 / 4, wIδ, wIt,
    wItM, X_M, ξ, idx, wProd_isProb, by rw [wIδ_card], by rw [wIt_card],
    wFun_nonconst, by norm_num, by norm_num, wFun_cont, wFun_sum, by norm_num, by norm_num,
    wIδ_iff, hsub_proj, wIt_sub_ItM, w_card_diff, w_delta_prime_le, w_r_bound, w_hn_bound,
    measurable_const, hrec, hξ_m, hξ_ind, hξ_law, hind_idx, wProd_unif, hind_joint, hmain⟩

end Papers.arxiv_2303_17541
