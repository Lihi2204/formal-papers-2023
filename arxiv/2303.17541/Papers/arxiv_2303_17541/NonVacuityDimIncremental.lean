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

public import Papers.arxiv_2303_17541.DimIncrementalRecovery

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Non-Vacuity Witness for Multi-Step Dimension-Incremental Recovery

Unconditional, non-degenerate (`d = 2`, `|I_δ| = 2`, `I_δ ⊆ Γ`, `δ' > 0`, `1 - 6 d ε > 0`)
joint-hypothesis witness for Theorem III.3 (`measureReal_dimIncremental_recovery` and
`measureReal_dimIncremental_recovery_of_tsum`).

## Main declarations

- `Papers.arxiv_2303_17541.nonvacuity_dimIncremental_recovery`: joint-hypothesis non-vacuity
  witness for Theorem III.3 on `UnitAddTorus (Fin 2)`.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`): Theorem III.3
  (`\label{thm:overall}`, L305–358).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexConjugate BigOperators ENNReal
open MeasureTheory Finset ProbabilityTheory

namespace Papers.arxiv_2303_17541

/-- Local Haar measure space on `UnitAddCircle`. -/
local instance instMeasureSpaceUnitAddCircleNVDI : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩
local instance instIsProbabilityMeasureUnitAddCircleNVDI :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance instIsProbabilityMeasureTorusVolumeNVDI (d : ℕ) :
    IsProbabilityMeasure (torusVolume d) := Measure.pi.instIsProbabilityMeasure _

private def dF00 : Fin 2 → ℤ := ![0, 0]
private def dF10 : Fin 2 → ℤ := ![1, 0]
private def dF01 : Fin 2 → ℤ := ![0, 1]
private lemma d00_10 : dF00 ≠ dF10 := fun h ↦ by simpa [dF00, dF10] using congr_fun h 0
private lemma d00_01 : dF00 ≠ dF01 := fun h ↦ by simpa [dF00, dF01] using congr_fun h 1
private lemma d10_01 : dF10 ≠ dF01 := fun h ↦ by simpa [dF10, dF01] using congr_fun h 0
private def dIδ : Finset (Fin 2 → ℤ) := {dF00, dF10}
private def dSupp : Finset (Fin 2 → ℤ) := {dF00, dF10, dF01}
private def dC (k : Fin 2 → ℤ) : ℂ :=
  if k = dF00 then 2 else if k = dF10 then 1 else if k = dF01 then 1 / 20 else 0
private lemma dC_00 : dC dF00 = 2 := by simp [dC]
private lemma dC_10 : dC dF10 = 1 := by simp [dC, d00_10.symm]
private lemma dC_01 : dC dF01 = 1 / 20 := by simp [dC, d00_01.symm, d10_01.symm]
private def dFun (x : UnitAddTorus (Fin 2)) : ℂ :=
  ∑ k ∈ dSupp, dC k * UnitAddTorus.mFourier k x
private lemma dFun_apply (x : UnitAddTorus (Fin 2)) :
    dFun x = 2 * UnitAddTorus.mFourier dF00 x + UnitAddTorus.mFourier dF10 x +
      (1 / 20 : ℂ) * UnitAddTorus.mFourier dF01 x := by
  simp only [dFun, dSupp]
  rw [Finset.sum_insert (by simp [d00_10, d00_01]), Finset.sum_insert (by simp [d10_01]),
    Finset.sum_singleton, dC_00, dC_10, dC_01]; ring
private lemma dC_eq_zero_of_notMem {m : Fin 2 → ℤ} (hm : m ∉ dSupp) : dC m = 0 := by
  have h1 : m ≠ dF00 ∧ m ≠ dF10 ∧ m ≠ dF01 := by simpa [dSupp, not_or] using hm
  simp [dC, h1.1, h1.2.1, h1.2.2]
private lemma dFun_cont : Continuous dFun :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (UnitAddTorus.mFourier k).continuous
private lemma dFun_coeff (m : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff dFun m = dC m := by
  rw [show dFun = fun x ↦ ∑ k ∈ dSupp, dC k * UnitAddTorus.mFourier k x from rfl,
    mFourierCoeff_trigPoly]
  split_ifs with hm
  · rfl
  · exact (dC_eq_zero_of_notMem hm).symm
private lemma dFun_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff dFun m) :=
  summable_of_ne_finset_zero fun m hm ↦ by rw [dFun_coeff]; exact dC_eq_zero_of_notMem hm
private lemma dFun_nonconst : ∃ x y : UnitAddTorus (Fin 2), dFun x ≠ dFun y := by
  by_contra h; push Not at h
  have hc1 : UnitAddTorus.mFourierCoeff dFun dF10 = 1 := by rw [dFun_coeff, dC_10]
  have h1 : (fun _ : UnitAddTorus (Fin 2) ↦ dFun 0) =
      fun x ↦ ∑ k ∈ ({0} : Finset (Fin 2 → ℤ)), dFun 0 * UnitAddTorus.mFourier k x := by
    ext x; simp [UnitAddTorus.mFourier_zero]
  have hne : dF10 ≠ 0 := fun e ↦ d00_10 (by rw [e]; ext j; fin_cases j <;> rfl)
  have hc0 : UnitAddTorus.mFourierCoeff (fun _ ↦ dFun 0) dF10 = 0 := by
    rw [h1, mFourierCoeff_trigPoly]; simp [hne]
  rw [show dFun = fun _ ↦ dFun 0 from funext fun x ↦ h x 0, hc0] at hc1; norm_num at hc1
private lemma d_rec_2d :
    IsReconstructingOn (rank1LatticePoint 5 fun j : Fin 2 ↦ ((![1, 2] : Fin 2 → ℤ) j : ℝ))
      dSupp := by
  rw [isReconstructingOn_rank1LatticePoint_iff (by decide : 0 < 5) ![1, 2] dSupp]
  intro m hm hdvd; rcases mem_diffSet_iff.mp hm with ⟨k, hk, l, hl, rfl⟩
  rcases (by simpa [dSupp] using hk : k = dF00 ∨ k = dF10 ∨ k = dF01) with rfl | rfl | rfl <;>
    rcases (by simpa [dSupp] using hl : l = dF00 ∨ l = dF10 ∨ l = dF01) with rfl | rfl | rfl
  · exact sub_self _
  all_goals simp only [Fin.sum_univ_two, Pi.sub_apply, dF00, dF10, dF01, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdvd; first | exact sub_self _ | omega
private lemma dIδ_card : dIδ.card = 2 := by simpa [dIδ] using Finset.card_pair d00_10
private lemma dSupp_card : dSupp.card = 3 := by
  rw [dSupp, Finset.card_insert_of_notMem (by simp [d00_10, d00_01]), Finset.card_pair d10_01]
private lemma dIδ_sub_supp : dIδ ⊆ dSupp := by
  rw [dIδ]; exact Finset.insert_subset_iff.mpr ⟨by simp [dSupp], by simp [dSupp]⟩
private lemma dLog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]

private def dUnifFin5 : Measure (Fin 5) := ((5 : ℕ) : ℝ≥0∞)⁻¹ • Measure.count
private lemma dUnifFin5_isUnif :
    ProbabilityTheory.IsUniformFintype (id : Fin 5 → Fin 5) dUnifFin5 :=
  isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [dUnifFin5]⟩
private lemma dUnifFin5_isProb : IsProbabilityMeasure dUnifFin5 :=
  dUnifFin5_isUnif.isProbabilityMeasure
private def dPiUnif5 (n : ℕ) : Measure (Fin n → Fin 5) := Measure.pi fun _ ↦ dUnifFin5
private lemma dPiUnif5_isProb (n : ℕ) : IsProbabilityMeasure (dPiUnif5 n) := by
  have := dUnifFin5_isProb; exact Measure.pi.instIsProbabilityMeasure _
private def dTorusSample (r : ℕ) : Measure (Fin r → UnitAddTorus (Fin (2 - 1))) :=
  Measure.pi fun _ ↦ torusVolume (2 - 1)
private lemma dTorusSample_isProb (r : ℕ) : IsProbabilityMeasure (dTorusSample r) :=
  Measure.pi.instIsProbabilityMeasure _
private lemma dPiUnif5_isUnif (n : ℕ) (r : Fin n) :
    ProbabilityTheory.IsUniformFintype (fun ω : Fin n → Fin 5 ↦ ω r) (dPiUnif5 n) := by
  have : IsProbabilityMeasure dUnifFin5 := dUnifFin5_isProb
  refine isUniformFintype_iff.mpr
    ⟨fun a ↦ (measurable_pi_apply r) (measurableSet_singleton a), fun a ↦ ?_⟩
  rw [show (fun ω : Fin n → Fin 5 ↦ ω r) ⁻¹' ({a} : Set (Fin 5)) =
      Function.eval r ⁻¹' ({a} : Set (Fin 5)) from rfl, dPiUnif5,
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ dUnifFin5) r).measure_preimage
      (measurableSet_singleton a).nullMeasurableSet]
  exact dUnifFin5_isUnif.measure_preimage_singleton a
private lemma dPiUnif5_iIndep (n : ℕ) :
    ProbabilityTheory.iIndepFun (fun (r : Fin n) (ω : Fin n → Fin 5) ↦ ω r) (dPiUnif5 n) := by
  have := dUnifFin5_isProb
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ measurable_id.aemeasurable
private lemma dTorusSample_iIndep (r : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin r) (ω : Fin r → UnitAddTorus (Fin (2 - 1))) ↦ ω i)
      (dTorusSample r) :=
  ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ measurable_id.aemeasurable
private lemma dTorusSample_hasLaw (r : ℕ) (i : Fin r) :
    ProbabilityTheory.HasLaw (fun ω : Fin r → UnitAddTorus (Fin (2 - 1)) ↦ ω i)
      (torusVolume (2 - 1)) (dTorusSample r) :=
  (MeasureTheory.measurePreserving_eval (fun _ : Fin r ↦ torusVolume (2 - 1)) i).hasLaw
private lemma dIIndepFun_comp_mp {Ω Ω' ι : Type*} {β : ι → Type*} [MeasurableSpace Ω]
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

private lemma dIδ_iff (m : Fin 2 → ℤ) :
    m ∈ dIδ ↔ (1 : ℝ) ≤ ‖UnitAddTorus.mFourierCoeff dFun m‖ := by
  rw [dFun_coeff]
  by_cases h00 : m = dF00; · subst h00; simp [dIδ, dC_00]
  by_cases h10 : m = dF10; · subst h10; simp [dIδ, dC_10]
  by_cases h01 : m = dF01
  · subst h01; simp only [dIδ, Finset.mem_insert, Finset.mem_singleton, h00, h10, or_self,
      false_iff, not_le, dC_01]; norm_num
  simp [dIδ, dC, h00, h10, h01]
private lemma dFun_tail_tsum :
    ∑' m : {m : Fin 2 → ℤ // m ∉ dIδ}, ‖UnitAddTorus.mFourierCoeff dFun m.1‖ = 1 / 20 := by
  rw [tsum_eq_single (⟨dF01, by simp [dIδ, d00_01.symm, d10_01.symm]⟩ : _)]
  · rw [dFun_coeff]; simp [dC_01]
  · rintro ⟨m, hm⟩ hne; rw [dFun_coeff]
    have ⟨h00, h10, h01⟩ : m ≠ dF00 ∧ m ≠ dF10 ∧ m ≠ dF01 :=
      ⟨fun h ↦ hm (by simp [dIδ, h]), fun h ↦ hm (by simp [dIδ, h]), fun h ↦ hne (Subtype.ext h)⟩
    simp [dC, h00, h10, h01]
private lemma dFun_l2_tail : l2Norm (fun x ↦ dFun x - fourierProj dIδ dFun x) = 1 / 20 := by
  have hdiff : (fun x ↦ dFun x - fourierProj dIδ dFun x) =
      fun x ↦ ∑ k ∈ ({dF01} : Finset (Fin 2 → ℤ)), (1 / 20 : ℂ) * UnitAddTorus.mFourier k x := by
    ext x; rw [dFun_apply, fourierProj_apply, dIδ, Finset.sum_pair d00_10, Finset.sum_singleton,
      dFun_coeff, dFun_coeff, dC_00, dC_10]; ring
  rw [l2Norm_def, hdiff, l2NormSq_trigPoly, Finset.sum_singleton,
    show ‖(1 / 20 : ℂ)‖ ^ 2 = (1 / 20 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private def dIt : Finset (Fin 1 → ℤ) := {![0], ![1]}
private def dItM : Finset (Fin 1 → ℤ) := {![0], ![1], ![2]}
private lemma dIt_card : dIt.card = 2 := by simp [dIt]
private lemma dIt_sub_ItM : dIt ⊆ dItM := by
  rw [dIt]; exact Finset.insert_subset_iff.mpr ⟨by simp [dItM], by simp [dItM]⟩
private lemma d_rec_1d :
    IsReconstructingOn (rank1LatticePoint 5 (fun _ : Fin 1 ↦ (1 : ℝ))) dItM := by
  rw [show (fun _ : Fin 1 ↦ (1 : ℝ)) = fun j ↦ ((fun _ : Fin 1 ↦ (1 : ℤ)) j : ℝ) from by
    ext j; simp, isReconstructingOn_rank1LatticePoint_iff (by decide : 0 < 5) _ dItM]
  intro m hm hdvd; rcases mem_diffSet_iff.mp hm with ⟨k, hk, l, hl, rfl⟩
  rcases (by simpa [dItM] using hk : k = ![0] ∨ k = ![1] ∨ k = ![2]) with rfl | rfl | rfl <;>
    rcases (by simpa [dItM] using hl : l = ![0] ∨ l = ![1] ∨ l = ![2]) with rfl | rfl | rfl
  · exact sub_self _
  all_goals (
    simp only [Fin.sum_univ_one, Pi.sub_apply, Matrix.cons_val_zero, Nat.cast_ofNat] at hdvd
    first | exact sub_self _ | omega)
private lemma d_r_bound :
    4 * ((dIδ.card : ℝ) + (1 / (1 : ℝ) ^ 2) *
        (∑' m : {m : Fin 2 → ℤ // m ∉ dIδ}, ‖UnitAddTorus.mFourierCoeff dFun m.1‖) ^ 2) *
      (Real.log (dIδ.card : ℝ) + Real.log (1 / (1 / 20 : ℝ))) ≤ (50 : ℝ) := by
  have hlog2 := dLog2_le1
  have hlog20 : Real.log (20 : ℝ) ≤ 5 := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 20) (by norm_num : (20 : ℝ) ≤ 2 ^ 5)
    rw [Real.log_pow] at h1; norm_num at h1; linarith
  rw [dIδ_card, dFun_tail_tsum]; norm_num; nlinarith

private lemma isReconstructingOn_mono {d M : ℕ} {X : Fin M → UnitAddTorus (Fin d)}
    {I J : Finset (Fin d → ℤ)} (hIJ : I ⊆ J) (hrec : IsReconstructingOn X J) :
    IsReconstructingOn X I := by
  rw [isReconstructingOn_def] at hrec ⊢
  intro m hm
  obtain ⟨k, hk, l, hl, rfl⟩ := mem_diffSet_iff.mp hm
  exact hrec (k - l) (sub_mem_diffSet (hIJ hk) (hIJ hl))

private lemma projFreqSet_card_le {d t : ℕ} (ht : t ≤ d) (Γ : Finset (Fin d → ℤ)) :
    (projFreqSet ht Γ).card ≤ Γ.card := by
  rw [show projFreqSet ht Γ =
      Γ.image (fun m (j : Fin t) ↦ m ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩) by
    ext k; rw [mem_projFreqSet_iff, Finset.mem_image]]
  exact Finset.card_image_le

private lemma isUniformFintype_comp_mp {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν)
    {Y : Ω' → α} (hY_meas : Measurable Y) (hY_unif : ProbabilityTheory.IsUniformFintype Y ν) :
    ProbabilityTheory.IsUniformFintype (fun ω ↦ Y (φ ω)) μ := by
  refine isUniformFintype_iff.mpr
    ⟨fun a ↦ hφ.measurable (hY_meas (measurableSet_singleton a)), fun a ↦ ?_⟩
  rw [show (fun ω ↦ Y (φ ω)) ⁻¹' ({a} : Set α) = φ ⁻¹' (Y ⁻¹' ({a} : Set α)) from rfl,
    hφ.measure_preimage (hY_meas (measurableSet_singleton a)).nullMeasurableSet]
  exact hY_unif.measure_preimage_singleton a

private lemma indepFun_comp_mp {Ω Ω' β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} {ν : Measure Ω'}
    {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν) {X : Ω' → β} {Y : Ω' → γ}
    (hX : Measurable X) (hY : Measurable Y) (hXY : ProbabilityTheory.IndepFun X Y ν) :
    ProbabilityTheory.IndepFun (fun ω ↦ X (φ ω)) (fun ω ↦ Y (φ ω)) μ := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at hXY ⊢
  intro s t hs ht
  rw [show (fun ω ↦ X (φ ω)) ⁻¹' s ∩ (fun ω ↦ Y (φ ω)) ⁻¹' t =
      φ ⁻¹' (X ⁻¹' s ∩ Y ⁻¹' t) from rfl,
    show (fun ω ↦ X (φ ω)) ⁻¹' s = φ ⁻¹' (X ⁻¹' s) from rfl,
    show (fun ω ↦ Y (φ ω)) ⁻¹' t = φ ⁻¹' (Y ⁻¹' t) from rfl,
    hφ.measure_preimage ((hX hs).inter (hY ht)).nullMeasurableSet,
    hφ.measure_preimage (hX hs).nullMeasurableSet,
    hφ.measure_preimage (hY ht).nullMeasurableSet]
  exact hXY s t hs ht

private lemma dSupp_coordSwap_proj_sub (hd : 1 ≤ 2) (c : Fin 2) :
    projFreqSet hd (dSupp.image fun m ↦ m ∘ coordSwap hd c) ⊆ dIt := by
  intro k hk
  obtain ⟨m', hm', rfl⟩ := (mem_projFreqSet_iff hd).mp hk
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
  have h01 : m (coordSwap hd c ⟨0, hd⟩) = 0 ∨ m (coordSwap hd c ⟨0, hd⟩) = 1 := by
    generalize coordSwap hd c ⟨0, hd⟩ = i
    rcases (by simpa [dSupp] using hm : m = dF00 ∨ m = dF10 ∨ m = dF01) with
      rfl | rfl | rfl <;> fin_cases i <;> simp [dF00, dF10, dF01]
  rcases h01 with h0 | h1
  · rw [show (fun j : Fin 1 ↦ (m ∘ coordSwap hd c) ⟨j.1, Nat.lt_of_lt_of_le j.2 hd⟩) =
        ![0] by ext j; fin_cases j; exact h0]
    simp [dIt]
  · rw [show (fun j : Fin 1 ↦ (m ∘ coordSwap hd c) ⟨j.1, Nat.lt_of_lt_of_le j.2 hd⟩) =
        ![1] by ext j; fin_cases j; exact h1]
    simp [dIt]

private lemma projFreqSet_two_sub (h2 : 2 ≤ 2) :
    projFreqSet h2 dSupp ⊆ dSupp := by
  intro k hk
  obtain ⟨m, hm, rfl⟩ := (mem_projFreqSet_iff h2).mp hk
  exact hm

private lemma oversampling_bound_of_card (c : ℕ) :
    12 * (c : ℝ) * (Real.log (c : ℝ) + Real.log (2 * (75 : ℝ) / (1 / 20 : ℝ))) ≤
      12 * (c : ℝ) * ((c : ℝ) + 12) := by
  have hlogc : Real.log (c : ℝ) ≤ (c : ℝ) := by
    by_cases hc0 : c = 0
    · subst hc0; simp
    · have hpos : (0 : ℝ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      linarith [Real.log_le_sub_one_of_pos hpos]
  have h3000 : Real.log (2 * (75 : ℝ) / (1 / 20 : ℝ)) ≤ 12 := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2 * 75 / (1 / 20))
      (by norm_num : (2 * (75 : ℝ) / (1 / 20 : ℝ)) ≤ 2 ^ 12)
    rw [Real.log_pow] at h1
    linarith [dLog2_le1]
  exact mul_le_mul_of_nonneg_left (add_le_add hlogc h3000) (by positivity)

private abbrev dΩ₁₁ := Fin 2 → Fin 75 → UnitAddTorus (Fin (2 - 1))
private abbrev dΩ₁₂ := Fin 2 → Fin 350 → Fin 5
private abbrev dΩ₂₁ := Fin 1 → Fin 75 → UnitAddTorus (Fin 0)
private abbrev dΩ₂₂ := Fin 550 → Fin 5
private abbrev dΩ₁ := dΩ₁₁ × dΩ₁₂
private abbrev dΩ₂ := dΩ₂₁ × dΩ₂₂
private abbrev dΩ := dΩ₁ × dΩ₂

private def dTorusSample0 (r : ℕ) : Measure (Fin r → UnitAddTorus (Fin 0)) :=
  Measure.pi fun _ ↦ torusVolume 0
private lemma dTorusSample0_isProb (r : ℕ) : IsProbabilityMeasure (dTorusSample0 r) :=
  Measure.pi.instIsProbabilityMeasure _
private def dμ₁₁ : Measure dΩ₁₁ := Measure.pi fun _ ↦ dTorusSample 75
private def dμ₁₂ : Measure dΩ₁₂ := Measure.pi fun _ ↦ dPiUnif5 350
private def dμ₂₁ : Measure dΩ₂₁ := Measure.pi fun _ ↦ dTorusSample0 75
private def dμ₂₂ : Measure dΩ₂₂ := dPiUnif5 550
private def dμ₁ : Measure dΩ₁ := dμ₁₁.prod dμ₁₂
private def dμ₂ : Measure dΩ₂ := dμ₂₁.prod dμ₂₂
private def dμ : Measure dΩ := dμ₁.prod dμ₂

private lemma dμ₁₁_isProb : IsProbabilityMeasure dμ₁₁ := by
  have := dTorusSample_isProb 75; exact Measure.pi.instIsProbabilityMeasure _
private lemma dμ₁₂_isProb : IsProbabilityMeasure dμ₁₂ := by
  have := dPiUnif5_isProb 350; exact Measure.pi.instIsProbabilityMeasure _
private lemma dμ₂₁_isProb : IsProbabilityMeasure dμ₂₁ := by
  have := dTorusSample0_isProb 75; exact Measure.pi.instIsProbabilityMeasure _
private lemma dμ₂₂_isProb : IsProbabilityMeasure dμ₂₂ := dPiUnif5_isProb 550
private lemma dμ₁_isProb : IsProbabilityMeasure dμ₁ := by
  have := dμ₁₁_isProb; have := dμ₁₂_isProb
  exact Measure.prod.instIsProbabilityMeasure dμ₁₁ dμ₁₂
private lemma dμ₂_isProb : IsProbabilityMeasure dμ₂ := by
  have := dμ₂₁_isProb; have := dμ₂₂_isProb
  exact Measure.prod.instIsProbabilityMeasure dμ₂₁ dμ₂₂
private lemma dμ_isProb : IsProbabilityMeasure dμ := by
  have := dμ₁_isProb; have := dμ₂_isProb
  exact Measure.prod.instIsProbabilityMeasure dμ₁ dμ₂

/-- Joint-hypothesis non-vacuity witness for **Theorem III.3**
(`measureReal_dimIncremental_recovery` and `measureReal_dimIncremental_recovery_of_tsum`) with
`d = 2`, `|I_δ| = 2`, `I_δ ⊆ Γ`, non-constant `f`, `δ' > 0`, and `1 - 6 d ε > 0`. -/
theorem nonvacuity_dimIncremental_recovery :
    ∃ (r : ℕ) (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (f : UnitAddTorus (Fin 2) → ℂ) (ε δ δ' : ℝ) (I_δ Γ : Finset (Fin 2 → ℤ))
      (M_1 n_1 : Fin 2 → ℕ)
      (X_M_1 : ∀ c : Fin 2, Ω → Fin (M_1 c) → UnitAddTorus (Fin 1))
      (idx_1 : ∀ c : Fin 2, Fin (n_1 c) → Ω → Fin (M_1 c))
      (ξ_1 : Fin 2 → Fin r → Ω → UnitAddTorus (Fin (2 - 1)))
      (M_step n_step : ∀ s : Fin (2 - 1), Finset (Fin (s.1 + 2) → ℤ) → ℕ)
      (X_step : ∀ (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
        Ω → Fin (M_step s J₀) → UnitAddTorus (Fin (s.1 + 2)))
      (idx_step : ∀ (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
        Fin (n_step s J₀) → Ω → Fin (M_step s J₀))
      (ξ_step : ∀ s : Fin (2 - 1), Fin r → Ω → UnitAddTorus (Fin (2 - (s.1 + 2)))),
      @IsProbabilityMeasure Ω mΩ μ ∧ 2 ≤ I_δ.card ∧ (∃ x y, f x ≠ f y) ∧
      0 < δ' ∧ 0 < 1 - 6 * (2 : ℝ) * ε ∧ Continuous f ∧
      Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m) ∧ 0 < ε ∧ 0 < δ ∧
      (∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖) ∧ I_δ ⊆ Γ ∧
      4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
          (∑' m : {m : Fin 2 → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ) ∧
      (∀ (hd : 1 ≤ 2) (c : Fin 2), 12 * ((projFreqSet hd
          (Γ.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) *
        (Real.log ((projFreqSet hd
          (Γ.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) +
          Real.log (2 * (r : ℝ) / ε)) ≤ (n_1 c : ℝ)) ∧
      (∀ c : Fin 2, Measurable (X_M_1 c)) ∧
      (∀ (hd : 1 ≤ 2) (c : Fin 2), 1 - ε ≤ μ.real {ω | IsReconstructingOn (X_M_1 c ω)
        (projFreqSet hd (Γ.image fun m ↦ m ∘ coordSwap hd c))}) ∧
      (∀ c : Fin 2, ProbabilityTheory.iIndepFun (idx_1 c) μ) ∧
      (∀ (c : Fin 2) (j : Fin (n_1 c)), ProbabilityTheory.IsUniformFintype (idx_1 c j) μ) ∧
      (∀ (c : Fin 2) (i : Fin r), Measurable (ξ_1 c i)) ∧
      (∀ c : Fin 2, ProbabilityTheory.iIndepFun (ξ_1 c) μ) ∧
      (∀ (c : Fin 2) (i : Fin r),
        ProbabilityTheory.HasLaw (ξ_1 c i) (torusVolume (2 - 1)) μ) ∧
      (∀ c : Fin 2, ProbabilityTheory.IndepFun
        (fun ω ↦ (X_M_1 c ω, fun i ↦ ξ_1 c i ω)) (fun ω j ↦ idx_1 c j ω) μ) ∧
      (∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
        projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) I_δ ⊆ J₀ →
        J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) Γ →
        12 * (J₀.card : ℝ) * (Real.log (J₀.card : ℝ) + Real.log (2 * (r : ℝ) / ε)) ≤
          (n_step s J₀ : ℝ)) ∧
      (∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
        J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) Γ →
          Measurable (X_step s J₀)) ∧
      (∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
        projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) I_δ ⊆ J₀ →
        J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) Γ →
        1 - ε ≤ μ.real {ω | IsReconstructingOn (X_step s J₀ ω) J₀}) ∧
      (∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
        projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) I_δ ⊆ J₀ →
        J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) Γ →
        ProbabilityTheory.iIndepFun (idx_step s J₀) μ) ∧
      (∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
        J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) Γ →
        ∀ j : Fin (n_step s J₀), ProbabilityTheory.IsUniformFintype (idx_step s J₀ j) μ) ∧
      (∀ (s : Fin (2 - 1)) (i : Fin r), Measurable (ξ_step s i)) ∧
      (∀ s : Fin (2 - 1), ProbabilityTheory.iIndepFun (ξ_step s) μ) ∧
      (∀ (s : Fin (2 - 1)) (i : Fin r),
        ProbabilityTheory.HasLaw (ξ_step s i) (torusVolume (2 - (s.1 + 2))) μ) ∧
      (∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
        projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) I_δ ⊆ J₀ →
        J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) Γ →
        ProbabilityTheory.IndepFun
          (fun ω ↦ (X_step s J₀ ω, fun i ↦ ξ_step s i ω)) (fun ω j ↦ idx_step s J₀ j ω) μ) ∧
      (∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
        projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) I_δ ⊆ J₀ →
        J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) Γ →
        ProbabilityTheory.IndepFun
          (fun ω ↦ (detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
            (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
            (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
            (fun s' i ↦ ξ_step s' i ω) s.1 (Nat.lt_of_lt_of_le s.isLt (Nat.sub_le 2 1)),
            detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
              (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
              ⟨s.1 + 1, @Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt⟩))
          (fun ω ↦ (X_step s J₀ ω, (fun i ↦ ξ_step s i ω, fun j ↦ idx_step s J₀ j ω))) μ) ∧
      δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
        2 * ∑' m : {m : Fin 2 → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖ ∧
      1 - 6 * (2 : ℝ) * ε ≤ μ.real {ω |
        I_δ ⊆ detectedFreqSet Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
          (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
          (fun s' i ↦ ξ_step s' i ω) ∧
        detectedFreqSet Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
          (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
          (fun s' i ↦ ξ_step s' i ω) ⊆ Γ} := by
  have := dTorusSample_isProb 75
  have := dPiUnif5_isProb 350
  have := dTorusSample0_isProb 75
  have := dPiUnif5_isProb 550
  have := dμ₁₁_isProb
  have := dμ₁₂_isProb
  have := dμ₂₁_isProb
  have := dμ₂₂_isProb
  have := dμ₁_isProb
  have := dμ₂_isProb
  have := dμ_isProb
  let xM₁ : Fin 5 → UnitAddTorus (Fin 1) := rank1LatticePoint 5 fun _ : Fin 1 ↦ (1 : ℝ)
  let xM₂ : Fin 5 → UnitAddTorus (Fin 2) :=
    rank1LatticePoint 5 fun j : Fin 2 ↦ ((![1, 2] : Fin 2 → ℤ) j : ℝ)
  let X_M_1 : ∀ _ : Fin 2, dΩ → Fin 5 → UnitAddTorus (Fin 1) := fun _ _ ↦ xM₁
  let idx_1 : ∀ c : Fin 2, Fin 350 → dΩ → Fin 5 := fun c j ω ↦ ω.1.2 c j
  let ξ_1 : Fin 2 → Fin 75 → dΩ → UnitAddTorus (Fin (2 - 1)) := fun c i ω ↦ ω.1.1 c i
  let X_step : ∀ (s : Fin (2 - 1)) (_ : Finset (Fin (s.1 + 2) → ℤ)),
      dΩ → Fin 5 → UnitAddTorus (Fin (s.1 + 2)) :=
    fun _ _ _ i j ↦ xM₂ i ⟨j.1, by omega⟩
  let idx_step : ∀ (s : Fin (2 - 1)) (_ : Finset (Fin (s.1 + 2) → ℤ)),
      Fin 550 → dΩ → Fin 5 := fun _ _ j ω ↦ ω.2.2 j
  let ξ_step : ∀ s : Fin (2 - 1), Fin 75 → dΩ → UnitAddTorus (Fin (2 - (s.1 + 2))) :=
    fun s i ω j ↦ ω.2.1 ⟨s.1, by omega⟩ i ⟨j.1, by omega⟩
  have mp_fst : MeasurePreserving (Prod.fst : dΩ → dΩ₁) dμ dμ₁ :=
    MeasureTheory.measurePreserving_fst
  have mp_snd : MeasurePreserving (Prod.snd : dΩ → dΩ₂) dμ dμ₂ :=
    MeasureTheory.measurePreserving_snd
  have mp_ξ₁ : ∀ c : Fin 2,
      MeasurePreserving (fun ω : dΩ ↦ ω.1.1 c) dμ (dTorusSample 75) := fun c ↦
    ((MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ dTorusSample 75) c).comp
      MeasureTheory.measurePreserving_fst).comp mp_fst
  have mp_idx₁ : ∀ c : Fin 2,
      MeasurePreserving (fun ω : dΩ ↦ ω.1.2 c) dμ (dPiUnif5 350) := fun c ↦
    ((MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ dPiUnif5 350) c).comp
      MeasureTheory.measurePreserving_snd).comp mp_fst
  have mp_ξ₂ : ∀ s : Fin 1,
      MeasurePreserving (fun ω : dΩ ↦ ω.2.1 s) dμ (dTorusSample0 75) := fun s ↦
    ((MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ dTorusSample0 75) s).comp
      MeasureTheory.measurePreserving_fst).comp mp_snd
  have mp_22 : MeasurePreserving (fun ω : dΩ ↦ ω.2.2) dμ (dPiUnif5 550) :=
    MeasureTheory.measurePreserving_snd.comp mp_snd
  have hr_bound : 4 * ((dIδ.card : ℝ) + (1 / (1 : ℝ) ^ 2) *
      (∑' m : {m : Fin 2 → ℤ // m ∉ dIδ}, ‖UnitAddTorus.mFourierCoeff dFun m.1‖) ^ 2) *
      (Real.log (dIδ.card : ℝ) + Real.log (1 / (1 / 20 : ℝ))) ≤ (75 : ℝ) :=
    d_r_bound.trans (by norm_num)
  have hn_1_bound : ∀ (hd : 1 ≤ 2) (c : Fin 2), 12 * ((projFreqSet hd
      (dSupp.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) *
      (Real.log ((projFreqSet hd
        (dSupp.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) +
        Real.log (2 * (75 : ℝ) / (1 / 20 : ℝ))) ≤ (350 : ℝ) := fun hd c ↦ by
    let k := (projFreqSet hd (dSupp.image fun m ↦ m ∘ coordSwap hd c)).card
    have hcard : (k : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card (dSupp_coordSwap_proj_sub hd c)).trans_eq dIt_card
    calc 12 * (k : ℝ) * (Real.log (k : ℝ) + Real.log (2 * (75 : ℝ) / (1 / 20 : ℝ)))
        ≤ 12 * (k : ℝ) * ((k : ℝ) + 12) := oversampling_bound_of_card k
      _ ≤ 12 * 2 * (2 + 12) := by gcongr
      _ ≤ (350 : ℝ) := by norm_num
  have hX_M_1_meas : ∀ c : Fin 2, Measurable (X_M_1 c) := fun _ ↦ measurable_const
  have hrec_1 : ∀ (hd : 1 ≤ 2) (c : Fin 2), 1 - (1 / 20 : ℝ) ≤ dμ.real {ω |
      IsReconstructingOn (X_M_1 c ω)
        (projFreqSet hd (dSupp.image fun m ↦ m ∘ coordSwap hd c))} := by
    intro hd c
    have hrec := isReconstructingOn_mono
      ((dSupp_coordSwap_proj_sub hd c).trans dIt_sub_ItM) d_rec_1d
    rw [show {ω : dΩ | IsReconstructingOn (X_M_1 c ω)
        (projFreqSet hd (dSupp.image fun m ↦ m ∘ coordSwap hd c))} =
        Set.univ by
      ext ω; simp only [X_M_1, xM₁, hrec, Set.mem_ofPred_eq, Set.mem_univ], probReal_univ]
    norm_num
  have hind_idx_1 : ∀ c : Fin 2, ProbabilityTheory.iIndepFun (idx_1 c) dμ := fun c ↦
    dIIndepFun_comp_mp (mp_idx₁ c) (fun j ↦ measurable_pi_apply j) (dPiUnif5_iIndep 350)
  have hunif_idx_1 : ∀ (c : Fin 2) (j : Fin 350),
      ProbabilityTheory.IsUniformFintype (idx_1 c j) dμ := fun c j ↦
    isUniformFintype_comp_mp (mp_idx₁ c) (measurable_pi_apply j) (dPiUnif5_isUnif 350 j)
  have hξ_1_meas : ∀ (c : Fin 2) (i : Fin 75), Measurable (ξ_1 c i) := fun c i ↦
    (measurable_pi_apply i).comp (mp_ξ₁ c).measurable
  have hξ_1_ind : ∀ c : Fin 2, ProbabilityTheory.iIndepFun (ξ_1 c) dμ := fun c ↦
    dIIndepFun_comp_mp (mp_ξ₁ c) (fun i ↦ measurable_pi_apply i) (dTorusSample_iIndep 75)
  have hξ_1_law : ∀ (c : Fin 2) (i : Fin 75),
      ProbabilityTheory.HasLaw (ξ_1 c i) (torusVolume (2 - 1)) dμ := fun c i ↦
    ((MeasureTheory.measurePreserving_eval (fun _ : Fin 75 ↦ torusVolume (2 - 1)) i).comp
      (mp_ξ₁ c)).hasLaw
  have hind_joint_1 : ∀ c : Fin 2, ProbabilityTheory.IndepFun
      (fun ω ↦ (X_M_1 c ω, fun i ↦ ξ_1 c i ω)) (fun ω j ↦ idx_1 c j ω) dμ := fun c ↦
    indepFun_comp_mp mp_fst (measurable_const.prodMk ((measurable_pi_apply c).comp measurable_fst))
      ((measurable_pi_apply c).comp measurable_snd)
      (ProbabilityTheory.indepFun_prod (μ := dμ₁₁) (ν := dμ₁₂)
        (X := fun ω₁₁ : dΩ₁₁ ↦ (xM₁, ω₁₁ c)) (Y := fun ω₁₂ : dΩ₁₂ ↦ ω₁₂ c)
        (measurable_const.prodMk (measurable_pi_apply c)) (measurable_pi_apply c))
  have hn_step_bound : ∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) dIδ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) dSupp →
      12 * (J₀.card : ℝ) * (Real.log (J₀.card : ℝ) + Real.log (2 * (75 : ℝ) / (1 / 20 : ℝ))) ≤
        (550 : ℝ) := fun hd s J₀ _ hJ₀ ↦ by
    have hcard : (J₀.card : ℝ) ≤ 3 := by
      exact_mod_cast (Finset.card_le_card hJ₀).trans
        ((projFreqSet_card_le (@Nat.add_le_of_le_sub (s.1 +
          1) 1 2 hd s.isLt) dSupp).trans_eq dSupp_card)
    calc 12 * (J₀.card : ℝ) *
          (Real.log (J₀.card : ℝ) + Real.log (2 * (75 : ℝ) / (1 / 20 : ℝ)))
        ≤ 12 * (J₀.card : ℝ) * ((J₀.card : ℝ) + 12) := oversampling_bound_of_card J₀.card
      _ ≤ 12 * 3 * (3 + 12) := by gcongr
      _ ≤ (550 : ℝ) := by norm_num
  have hX_M_step_meas : ∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) dSupp →
        Measurable (X_step s J₀) :=
    fun _ _ _ _ ↦ measurable_const
  have hrec_step : ∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) dIδ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) dSupp →
      1 - (1 / 20 : ℝ) ≤ dμ.real {ω | IsReconstructingOn (X_step s J₀ ω) J₀} := by
    rintro hd ⟨_ | s, hs⟩ J₀ _ hJ₀
    · have hsub : J₀ ⊆ dSupp :=
        hJ₀.trans (projFreqSet_two_sub (@Nat.add_le_of_le_sub (0 + 1) 1 2 hd hs))
      have hrec : IsReconstructingOn (fun (i : Fin 5) (j : Fin (0 + 2)) ↦
          xM₂ i ⟨j.1, by omega⟩) J₀ := isReconstructingOn_mono hsub d_rec_2d
      rw [show {ω : dΩ | IsReconstructingOn (X_step ⟨0, hs⟩ J₀ ω) J₀} = Set.univ by
        ext ω; simp only [X_step, hrec, Set.mem_ofPred_eq, Set.mem_univ], probReal_univ]
      norm_num
    · omega
  have hind_idx_step : ∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) dIδ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) dSupp →
      ProbabilityTheory.iIndepFun (idx_step s J₀) dμ := fun _ _ _ _ _ ↦
    dIIndepFun_comp_mp mp_22 (fun j ↦ measurable_pi_apply j) (dPiUnif5_iIndep 550)
  have hunif_idx_step : ∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) dSupp →
      ∀ j : Fin 550, ProbabilityTheory.IsUniformFintype (idx_step s J₀ j) dμ := fun _ _ _ _ j ↦
    isUniformFintype_comp_mp mp_22 (measurable_pi_apply j) (dPiUnif5_isUnif 550 j)
  have hξ_step_meas : ∀ (s : Fin (2 - 1)) (i : Fin 75), Measurable (ξ_step s i) := fun s i ↦
    Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply _).comp
        (MeasureTheory.measurePreserving_fst.comp mp_snd).measurable))
  have hξ_step_ind : ∀ s : Fin (2 - 1), ProbabilityTheory.iIndepFun (ξ_step s) dμ := by
    rintro ⟨_ | s, hs⟩
    · exact dIIndepFun_comp_mp (mp_ξ₂ ⟨0, hs⟩) (fun i ↦ measurable_pi_apply i)
        (ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin 75 ↦
          (id : UnitAddTorus (Fin 0) → UnitAddTorus (Fin 0))) fun _ ↦ measurable_id.aemeasurable)
    · omega
  have hξ_step_law : ∀ (s : Fin (2 - 1)) (i : Fin 75),
      ProbabilityTheory.HasLaw (ξ_step s i) (torusVolume (2 - (s.1 + 2))) dμ := by
    rintro ⟨_ | s, hs⟩ i
    · exact ((MeasureTheory.measurePreserving_eval (fun _ : Fin 75 ↦ torusVolume 0) i).comp
        (mp_ξ₂ ⟨0, hs⟩)).hasLaw
    · omega
  have hind_joint_step : ∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) dIδ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) dSupp →
      ProbabilityTheory.IndepFun
        (fun ω ↦ (X_step s J₀ ω, fun i ↦ ξ_step s i ω)) (fun ω j ↦ idx_step s J₀ j ω) dμ := by
    rintro _ ⟨_ | s, hs⟩ J₀ _ _
    · let X₂ : dΩ₂₁ → (Fin 5 → UnitAddTorus (Fin (0 + 2))) ×
          (Fin 75 → UnitAddTorus (Fin (2 - (0 + 2)))) := fun ω₂₁ ↦
        (fun i j ↦ xM₂ i ⟨j.1, by omega⟩, fun i j ↦ ω₂₁ ⟨0, hs⟩ i ⟨j.1, by omega⟩)
      have mX₂ : Measurable X₂ := measurable_const.prodMk
        (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
          (measurable_pi_apply _).comp ((measurable_pi_apply i).comp (measurable_pi_apply (⟨0,
            hs⟩ : Fin 1))))
      exact indepFun_comp_mp mp_snd (mX₂.comp measurable_fst) measurable_snd
        (ProbabilityTheory.indepFun_prod (μ := dμ₂₁) (ν := dμ₂₂) mX₂ measurable_id)
    · omega
  have hind_prev_step : ∀ (hd : 1 ≤ 2) (s : Fin (2 - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) dIδ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt) dSupp →
      ProbabilityTheory.IndepFun
        (fun ω ↦ (detectedPrefixSet hd dSupp dFun (1 / 4) (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
          (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
          (fun s' i ↦ ξ_step s' i ω) s.1 (Nat.lt_of_lt_of_le s.isLt (Nat.sub_le 2 1)),
          detectedCoordSet hd dSupp dFun (1 / 4) (fun c' ↦ X_M_1 c' ω)
            (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
            ⟨s.1 + 1, @Nat.add_le_of_le_sub (s.1 + 1) 1 2 hd s.isLt⟩))
        (fun ω ↦ (X_step s J₀ ω, (fun i ↦ ξ_step s i ω, fun j ↦ idx_step s J₀ j ω))) dμ := by
    rintro hd ⟨_ | s, hs⟩ J₀ _ _
    · simp_rw [detectedPrefixSet_zero]
      let idx₁_fn : ∀ c : Fin 2, Fin 350 → dΩ₁ → Fin 5 := fun c j ω₁ ↦ ω₁.2 c j
      have hunif₁ : ∀ (c : Fin 2) (j : Fin 350),
          ProbabilityTheory.IsUniformFintype (idx₁_fn c j) dμ₁ := fun c j ↦
        isUniformFintype_comp_mp
          ((MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ dPiUnif5 350) c).comp
            MeasureTheory.measurePreserving_snd)
          (measurable_pi_apply j) (dPiUnif5_isUnif 350 j)
      have hcoord₁ : ∀ c : Fin 2, Measurable (fun ω₁ : dΩ₁ ↦
          detectedCoordSet hd dSupp dFun (1 / 4) (fun _ ↦ xM₁)
            (fun c' j ↦ idx₁_fn c' j ω₁) (fun c' i ↦ ω₁.1 c' i) c) := fun c ↦
        measurable_detectedCoordSet hd dSupp dFun_cont (1 / 4) c measurable_const (hunif₁ c)
          (fun i ↦ (measurable_pi_apply i).comp ((measurable_pi_apply c).comp measurable_fst))
      let G₂ : dΩ₂ → (Fin 5 → UnitAddTorus (Fin (0 + 2))) ×
          ((Fin 75 → UnitAddTorus (Fin (2 - (0 + 2)))) × (Fin 550 → Fin 5)) := fun ω₂ ↦
        (fun i j ↦ xM₂ i ⟨j.1, by omega⟩, (fun i j ↦ ω₂.1 ⟨0, hs⟩ i ⟨j.1, by omega⟩, ω₂.2))
      have mG₂ : Measurable G₂ := measurable_const.prodMk
        ((Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
          (measurable_pi_apply _).comp ((measurable_pi_apply i).comp
            ((measurable_pi_apply (⟨0, hs⟩ : Fin 1)).comp measurable_fst))).prodMk measurable_snd)
      exact ProbabilityTheory.indepFun_prod (μ := dμ₁) (ν := dμ₂)
        ((hcoord₁ ⟨0, hd⟩).prodMk (hcoord₁ ⟨0 + 1, @Nat.add_le_of_le_sub (0 + 1) 1 2 hd hs⟩)) mG₂
    · omega
  have hδ' : (1 / 4 : ℝ) ≤ (1 : ℝ) / Real.sqrt 2 -
      4 * l2Norm (fun x ↦ dFun x - fourierProj dIδ dFun x) -
      2 * ∑' m : {m : Fin 2 → ℤ // m ∉ dIδ}, ‖UnitAddTorus.mFourierCoeff dFun m.1‖ := by
    rw [dFun_l2_tail, dFun_tail_tsum]
    have hdiv : (11 / 20 : ℝ) ≤ 1 / Real.sqrt 2 :=
      (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
        ((pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 2 ≠ 0)).mp
          (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num))
    linarith
  have hmain := @measureReal_dimIncremental_recovery_of_tsum 2 75 dΩ inferInstance dμ inferInstance
    dFun
    dFun_cont dFun_sum (1 / 20) 1 (1 / 4) (by norm_num) (by norm_num) dIδ dSupp
    dIδ_iff dIδ_sub_supp hδ' hr_bound (fun _ ↦ 5) (fun _ ↦ 350) X_M_1 idx_1 ξ_1
    hn_1_bound hX_M_1_meas hrec_1 hind_idx_1 hunif_idx_1 hξ_1_meas hξ_1_ind hξ_1_law
    hind_joint_1 (fun _ _ ↦ 5) (fun _ _ ↦ 550) X_step idx_step ξ_step
    hn_step_bound hX_M_step_meas hrec_step hind_idx_step hunif_idx_step
    hξ_step_meas hξ_step_ind hξ_step_law hind_joint_step hind_prev_step
  exact ⟨75, dΩ, inferInstance, dμ, dFun, 1 / 20, 1, 1 / 4, dIδ, dSupp,
    fun _ ↦ 5, fun _ ↦ 350, X_M_1, idx_1, ξ_1, fun _ _ ↦ 5, fun _ _ ↦ 550,
    X_step, idx_step, ξ_step, dμ_isProb, by rw [dIδ_card], dFun_nonconst,
    by norm_num, by norm_num, dFun_cont, dFun_sum, by norm_num, by norm_num,
    dIδ_iff, dIδ_sub_supp, hr_bound, hn_1_bound, hX_M_1_meas, hrec_1, hind_idx_1, hunif_idx_1,
    hξ_1_meas, hξ_1_ind, hξ_1_law, hind_joint_1, hn_step_bound, hX_M_step_meas, hrec_step,
    hind_idx_step, hunif_idx_step, hξ_step_meas, hξ_step_ind, hξ_step_law, hind_joint_step,
    hind_prev_step, hδ', hmain⟩

end Papers.arxiv_2303_17541
