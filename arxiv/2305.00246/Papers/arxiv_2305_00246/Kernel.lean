module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.HarrisPerronFrobenius
public import Papers.arxiv_2305_00246.Basic
public import Papers.arxiv_2305_00246.TypeSpace

import all Papers.arxiv_2305_00246.TypeSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Branching Kernel, Type-Space Operator, and Spectral Main Lemma

Formalization of Sections 4, 6, and 8 (Lemma `\label{z39}` and Main Lemma `\label{z80}`) of
Michel Dekking, Károly Simon, Balázs Székely, and Nóra Szekeres,
*The interior of randomly perturbed self-similar sets on the line* (`arXiv:2305.00246`).

## Main declarations

- **Child map and density kernels**:
  `Papers.arxiv_2305_00246.phiChild`, `Papers.arxiv_2305_00246.branchDensity`,
  `Papers.arxiv_2305_00246.fullKernel`, `Papers.arxiv_2305_00246.fullKernelBound`,
  `Papers.arxiv_2305_00246.prob_phiChild_mem_eq_setIntegral`,
  `Papers.arxiv_2305_00246.setIntegral_preTypeSpace_fullKernel`.
- **Type-space measure and kernel**:
  `Papers.arxiv_2305_00246.typeMeasure`, `Papers.arxiv_2305_00246.isFiniteMeasure_typeMeasure`,
  `Papers.arxiv_2305_00246.typeMeasure_univ_pos`,
  `Papers.arxiv_2305_00246.typeMeasure_sdiff_preTypeSpace_le`,
  `Papers.arxiv_2305_00246.typeKernel`,
  `Papers.arxiv_2305_00246.typeKernel_pos_iff_mem_reachStep`.
- **Iterated kernel regularity and Harris positivity**:
  `Papers.arxiv_2305_00246.continuous_iteratedKernel_succ`,
  `Papers.arxiv_2305_00246.iteratedKernel_pos_of_mem_reachIter`,
  `Papers.arxiv_2305_00246.isHarrisKernel_typeKernel`.
- **Supercritical eigenvalue & Main Lemma**:
  `Papers.arxiv_2305_00246.tildeEps`, `Papers.arxiv_2305_00246.epsMain`,
  `Papers.arxiv_2305_00246.one_lt_harrisEigenvalue_of_lt_tildeEps`,
  `Papers.arxiv_2305_00246.one_lt_harrisEigenvalue`,
  `Papers.arxiv_2305_00246.iterMap_mapsTo_preTypeSpace`,
  `Papers.arxiv_2305_00246.main_lemma_typeSpace`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2305_00246

/-! ### Part 1: Child map, branch density, full kernel, and conservation -/

/-- Branching child map `\Phi_i(x)` (`\label{z86}`(a)), returning `none` for the absorbing
state `\Theta` when `x ∉ [a * α + d, a * β + d]`. -/
noncomputable def phiChild (a α β d x : ℝ) : Option ℝ :=
  @ite _ (x ∈ Icc (a * α + d) (a * β + d)) (Classical.propDecidable _)
    (some ((x - (a * α + d)) / a + α)) none

lemma phiChild_def (a α β d x : ℝ) :
    phiChild a α β d x =
      @ite _ (x ∈ Icc (a * α + d) (a * β + d)) (Classical.propDecidable _)
        (some ((x - (a * α + d)) / a + α)) none := rfl

lemma phiChild_of_mem {a α β d x : ℝ} (hx : x ∈ Icc (a * α + d) (a * β + d)) :
    phiChild a α β d x = some ((x - (a * α + d)) / a + α) := by
  rw [phiChild_def]; split_ifs; rfl

lemma phiChild_of_notMem {a α β d x : ℝ} (hx : x ∉ Icc (a * α + d) (a * β + d)) :
    phiChild a α β d x = none := by
  rw [phiChild_def]; split_ifs; rfl

lemma phiChild_mem_some_iff {a α β d x : ℝ} (ha : 0 < a) {A : Set ℝ} (hA : A ⊆ Icc α β) :
    phiChild a α β d x ∈ some '' A ↔ (x - d) / a ∈ A := by
  classical
  rw [phiChild_def]; split_ifs with hx
  · have hlin : (x - (a * α + d)) / a + α = (x - d) / a := by
      field_simp [ha.ne']; ring
    simp [hlin]
  · simp only [mem_image, reduceCtorEq, and_false, exists_false, false_iff]
    intro hmem
    obtain ⟨h1, h2⟩ := hA hmem
    exact hx ⟨by linarith [(le_div_iff₀ ha).1 h1], by linarith [(div_le_iff₀ ha).1 h2]⟩

/-- Branch density `\phi_i(x, y) = a * \varphi_i(x - a * y)`. -/
def branchDensity {L : ℕ} (H : RandomIFS L) (a : ℝ) (i : Fin L) (x y : ℝ) : ℝ :=
  a * H.φ i (x - a * y)

lemma branchDensity_def {L : ℕ} (H : RandomIFS L) (a : ℝ) (i : Fin L) (x y : ℝ) :
    branchDensity H a i x y = a * H.φ i (x - a * y) := rfl

lemma branchDensity_nonneg {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha : 0 ≤ a) (i : Fin L)
    (x y : ℝ) : 0 ≤ branchDensity H a i x y :=
  mul_nonneg ha ((H.isDensity i).nonneg _)

lemma measurable_branchDensity {L : ℕ} (H : RandomIFS L) (a : ℝ) (i : Fin L) :
    Measurable (Function.uncurry (branchDensity H a i)) :=
  measurable_const.mul ((H.isDensity i).measurable.comp
    (measurable_fst.sub (measurable_const.mul measurable_snd)))

lemma exists_bound_branchDensity {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha : 0 ≤ a) (i : Fin L) :
    ∃ M : ℝ, ∀ x y, branchDensity H a i x y ≤ M := by
  obtain ⟨M, hM⟩ := (H.isDensity i).bddAbove
  refine ⟨a * max M 0, fun x y ↦ ?_⟩
  exact mul_le_mul_of_nonneg_left (le_trans (hM ⟨x - a * y, rfl⟩) (le_max_left M 0)) ha

/-- Full first-generation expectation kernel `m_I(x, y) = ∑_i \phi_i(x, y)`. -/
def fullKernel {L : ℕ} (H : RandomIFS L) (a x y : ℝ) : ℝ :=
  ∑ i : Fin L, branchDensity H a i x y

lemma fullKernel_def {L : ℕ} (H : RandomIFS L) (a x y : ℝ) :
    fullKernel H a x y = ∑ i : Fin L, branchDensity H a i x y := rfl

lemma fullKernel_nonneg {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    0 ≤ fullKernel H a x y :=
  Finset.sum_nonneg fun i _ ↦ branchDensity_nonneg H ha i x y

lemma measurable_fullKernel {L : ℕ} (H : RandomIFS L) (a : ℝ) :
    Measurable (Function.uncurry (fullKernel H a)) := by
  change Measurable fun p : ℝ × ℝ ↦ ∑ i : Fin L, branchDensity H a i p.1 p.2
  exact Finset.measurable_sum _ fun i _ ↦ measurable_branchDensity H a i

/-- Explicit uniform upper bound `a * ∑_i sup (range φ_i)` for `fullKernel H a`. -/
noncomputable def fullKernelBound {L : ℕ} (H : RandomIFS L) (a : ℝ) : ℝ :=
  a * ∑ i : Fin L, sSup (range (H.φ i))

lemma fullKernelBound_def {L : ℕ} (H : RandomIFS L) (a : ℝ) :
    fullKernelBound H a = a * ∑ i : Fin L, sSup (range (H.φ i)) := rfl

lemma fullKernelBound_nonneg {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ fullKernelBound H a :=
  mul_nonneg ha (Finset.sum_nonneg fun i _ ↦
    le_trans ((H.isDensity i).nonneg 0) (le_csSup (H.isDensity i).bddAbove (mem_range_self 0)))

lemma fullKernel_le_fullKernelBound {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    fullKernel H a x y ≤ fullKernelBound H a := by
  rw [fullKernel_def, fullKernelBound_def]
  simp_rw [branchDensity_def, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ le_csSup (H.isDensity i).bddAbove ⟨x - a * y, rfl⟩) ha

lemma exists_bound_fullKernel {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha : 0 ≤ a) :
    ∃ M : ℝ, ∀ x y, fullKernel H a x y ≤ M :=
  ⟨fullKernelBound H a, fun x y ↦ fullKernel_le_fullKernelBound H ha x y⟩

/-- **Density bridge (`\label{z86}`(b))**: for `0 < a` and measurable `A ⊆ [α, β]`, the
probability that the `i`-th child of `x` lands in `A` equals the set integral of
`branchDensity H a i x` over `A`. -/
theorem prob_phiChild_mem_eq_setIntegral {L : ℕ} (H : RandomIFS L) {a α β x : ℝ} (ha : 0 < a)
    (i : Fin L) {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Icc α β) :
    H.probMeasure.real {ω | phiChild a α β (ω [] i) x ∈ some '' A} =
      ∫ y in A, branchDensity H a i x y := by
  let B : Set ℝ := (fun d ↦ (x - d) / a) ⁻¹' A
  have hB_meas : MeasurableSet B :=
    hA_meas.preimage ((measurable_const.sub measurable_id).div_const a)
  have hset : {ω : SampleSpace L | phiChild a α β (ω [] i) x ∈ some '' A} =
      (fun ω : SampleSpace L ↦ ω [] i) ⁻¹' B := by
    ext ω; exact phiChild_mem_some_iff ha hA_sub
  have heval_meas : Measurable (fun ω : SampleSpace L ↦ ω [] i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply [])
  have hlaw_root : H.probMeasure.map (fun ω : SampleSpace L ↦ ω [] i) =
      volume.withDensity (fun d ↦ ENNReal.ofReal (H.φ i d)) := by
    change H.probMeasure.map ((fun v : Fin L → ℝ ↦ v i) ∘ (fun ω : SampleSpace L ↦ ω [])) = _
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply []),
      RandomIFS.probMeasure_def, Measure.infinitePi_map_eval, H.marginal_law i]
  have hprob : H.probMeasure {ω | phiChild a α β (ω [] i) x ∈ some '' A} =
      ENNReal.ofReal (∫ d in B, H.φ i d) := by
    rw [hset, ← Measure.map_apply heval_meas hB_meas, hlaw_root, withDensity_apply _ hB_meas,
      ← ofReal_integral_eq_lintegral_ofReal (H.isDensity i).integrable.integrableOn
        (ae_of_all _ fun d ↦ (H.isDensity i).nonneg d)]
  have hB_int_nn : 0 ≤ ∫ d in B, H.φ i d :=
    integral_nonneg fun d ↦ (H.isDensity i).nonneg d
  rw [Measure.real, hprob, ENNReal.toReal_ofReal hB_int_nn]
  let f : ℝ → ℝ := A.indicator (fun y ↦ H.φ i (x - a * y))
  have h_ind_eq : B.indicator (H.φ i) = fun d ↦ f ((x - d) / a) := by
    ext d; by_cases hd : (x - d) / a ∈ A
    · have hsub : x - a * ((x - d) / a) = d := by field_simp [ha.ne']; ring
      simp [f, B, hd, hsub]
    · simp [f, B, hd]
  have hmp : MeasurePreserving (fun d : ℝ ↦ x - d) volume volume :=
    (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hemb : MeasurableEmbedding (fun d : ℝ ↦ x - d) :=
    (MeasurableEquiv.subLeft x).measurableEmbedding
  calc ∫ d in B, H.φ i d
      = ∫ d, B.indicator (H.φ i) d := (integral_indicator hB_meas).symm
    _ = ∫ d, f ((x - d) / a) := by simp_rw [h_ind_eq]
    _ = ∫ u, f (u / a) := hmp.integral_comp hemb (fun u ↦ f (u / a))
    _ = |a| • ∫ y, f y := Measure.integral_comp_div f a
    _ = ∫ y, a * f y := by rw [abs_of_pos ha, smul_eq_mul, ← integral_const_mul]
    _ = ∫ y in A, branchDensity H a i x y := by
        rw [← integral_indicator hA_meas]; congr 1; ext y
        by_cases hy : y ∈ A <;> simp [f, branchDensity, hy]

/-- **Pre-type conservation**: for `0 < L`, `0 < a < 1`, and `y ∈ T(0)`,
the integral of `fullKernel H a x y` over `x ∈ T(0)` equals `L * a`. -/
theorem setIntegral_preTypeSpace_fullKernel {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {y : ℝ} (hy : y ∈ preTypeSpace a H.t H.θ) :
    ∫ x in preTypeSpace a H.t H.θ, fullKernel H a x y = (L : ℝ) * a := by
  have hθ : ∀ j, 0 < H.θ j := fun j ↦ (H.isDensity j).θ_pos
  have hT0_meas : MeasurableSet (preTypeSpace a H.t H.θ) :=
    (isOpen_preTypeSpace hL ha0 ha1 H.t hθ).measurableSet
  have hbranch_int : ∀ i : Fin L, Integrable (fun x ↦ branchDensity H a i x y) volume := fun i ↦
    ((H.isDensity i).translate (a * y)).integrable.const_mul a
  have hbranch_eq : ∀ i : Fin L, ∫ x in preTypeSpace a H.t H.θ, branchDensity H a i x y = a := by
    intro i
    have hsub := Ioo_subset_preTypeSpace_of_mem hL ha0 ha1 H.t hθ hy i
    have hind : (preTypeSpace a H.t H.θ).indicator (fun x ↦ branchDensity H a i x y) =
        fun x ↦ branchDensity H a i x y := by
      ext x; by_cases hx : x ∈ preTypeSpace a H.t H.θ
      · simp [hx]
      · have hnot : x - a * y ∉ Ioo (H.t i - H.θ i) (H.t i + H.θ i) := fun hxy ↦
          hx (hsub ⟨by linarith [hxy.1], by linarith [hxy.2]⟩)
        simp [hx, branchDensity_def, (H.isDensity i).eq_zero_of_not_mem hnot]
    rw [← integral_indicator hT0_meas, hind]
    simp_rw [branchDensity_def, integral_const_mul,
      ((H.isDensity i).translate (a * y)).integral_eq_one, mul_one]
  simp_rw [fullKernel_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hbranch_int i).integrableOn]
  simp [hbranch_eq]

/-! ### Part 2: Type-space measure, subtype kernel, and support characterization -/

/-- Lebesgue measure restricted via `Subtype.val` to the type space `T(ε)`. -/
noncomputable def typeMeasure {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε : ℝ) :
    Measure (typeSpace a t θ ε) :=
  volume.comap Subtype.val

lemma typeMeasure_def {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε : ℝ) :
    typeMeasure a t θ ε = volume.comap Subtype.val := rfl

lemma measurableSet_typeSpace {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {ε : ℝ} (hε0 : 0 < ε) :
    MeasurableSet (typeSpace a t θ ε) :=
  (isCompact_typeSpace hL ha0 ha1 t hθ hε0).isClosed.measurableSet

lemma typeMeasure_univ_eq {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {ε : ℝ} (hε0 : 0 < ε) :
    typeMeasure a t θ ε Set.univ = volume (typeSpace a t θ ε) := by
  have hmeas := measurableSet_typeSpace hL ha0 ha1 t hθ hε0
  rw [typeMeasure_def, (MeasurableEmbedding.subtype_coe hmeas).comap_apply, image_univ,
    Subtype.range_coe_subtype, Set.ofPred_mem_eq]

/-- For `0 < ε`, `typeMeasure a t θ ε` is a finite measure. -/
theorem isFiniteMeasure_typeMeasure {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {ε : ℝ} (hε0 : 0 < ε) : IsFiniteMeasure (typeMeasure a H.t H.θ ε) :=
  ⟨by
    have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
    rw [typeMeasure_univ_eq hL ha0 ha1 H.t hθ hε0]
    exact (isCompact_typeSpace hL ha0 ha1 H.t hθ hε0).measure_lt_top⟩

/-- For `0 < ε < epsGeom`, `typeMeasure a H.t H.θ ε Set.univ` is strictly positive. -/
theorem typeMeasure_univ_pos {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < epsGeom a H.t H.θ) :
    0 < typeMeasure a H.t H.θ ε Set.univ := by
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  rw [typeMeasure_univ_eq hL ha0 ha1 H.t hθ hε0]
  let i₀ : Fin (preTypeCompCount a H.t H.θ) := ⟨0, preTypeCompCount_pos hL ha0 ha1 H.t hθ⟩
  have hsub : Icc (compLeft a H.t H.θ i₀ + ε) (compRight a H.t H.θ i₀ - ε) ⊆
      typeSpace a H.t H.θ ε := by
    rw [typeSpace_eq_iUnion_Icc hL ha0 ha1 H.t hθ hε0]
    exact fun _ hx ↦ mem_iUnion.2 ⟨i₀, hx⟩
  have hlt := compLeft_add_eps_lt_compRight_sub_eps hL ha0 ha1 H.t hθ hε0 hε i₀
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Icc, ENNReal.ofReal_pos]
  linarith

lemma setIntegral_eq_integral_typeMeasure {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {ε : ℝ} (hε0 : 0 < ε) (g : ℝ → ℝ) :
    ∫ x : typeSpace a t θ ε, g x.1 ∂typeMeasure a t θ ε = ∫ x in typeSpace a t θ ε, g x := by
  rw [typeMeasure_def]
  exact integral_subtype_comap (measurableSet_typeSpace hL ha0 ha1 t hθ hε0) g

/-- Measure bound on the `ε`-collar `T(0) \ T(ε)`: at most `2 * τ * ε` (and hence `≤ 4 * τ * ε`). -/
theorem typeMeasure_sdiff_preTypeSpace_le {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) {ε : ℝ} (hε0 : 0 < ε) :
    volume.real (preTypeSpace a t θ \ typeSpace a t θ ε) ≤
      2 * (preTypeCompCount a t θ : ℝ) * ε := by
  have hsub : preTypeSpace a t θ \ typeSpace a t θ ε ⊆
      ⋃ i : Fin (preTypeCompCount a t θ),
        (Ioo (compLeft a t θ i) (compLeft a t θ i + ε) ∪
         Ioo (compRight a t θ i - ε) (compRight a t θ i)) := by
    intro x ⟨hx0, hxε⟩
    rw [preTypeSpace_eq_iUnion_comp hL ha0 ha1 t hθ] at hx0
    rw [typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hε0] at hxε
    rcases mem_iUnion.mp hx0 with ⟨i, h1, h2⟩
    have hnot : ¬ (compLeft a t θ i + ε ≤ x ∧ x ≤ compRight a t θ i - ε) :=
      fun h ↦ hxε (mem_iUnion.mpr ⟨i, h⟩)
    rw [not_and_or] at hnot
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rcases hnot.imp lt_of_not_ge lt_of_not_ge with hl | hr
    · exact Or.inl ⟨h1, hl⟩
    · exact Or.inr ⟨hr, h2⟩
  have hfin : volume (preTypeSpace a t θ \ typeSpace a t θ ε) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (sdiff_subset.trans
      (preTypeSpace_subset_Ioo_tilde hL ha0 ha1 t hθ)))
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hvol_le : volume (preTypeSpace a t θ \ typeSpace a t θ ε) ≤
      ENNReal.ofReal (2 * (preTypeCompCount a t θ : ℝ) * ε) := by
    calc volume (preTypeSpace a t θ \ typeSpace a t θ ε)
        ≤ volume (⋃ i : Fin (preTypeCompCount a t θ),
            (Ioo (compLeft a t θ i) (compLeft a t θ i + ε) ∪
             Ioo (compRight a t θ i - ε) (compRight a t θ i))) := measure_mono hsub
      _ ≤ ∑' i : Fin (preTypeCompCount a t θ),
            volume (Ioo (compLeft a t θ i) (compLeft a t θ i + ε) ∪
              Ioo (compRight a t θ i - ε) (compRight a t θ i)) := measure_iUnion_le _
      _ = ∑ i : Fin (preTypeCompCount a t θ),
            volume (Ioo (compLeft a t θ i) (compLeft a t θ i + ε) ∪
              Ioo (compRight a t θ i - ε) (compRight a t θ i)) := tsum_fintype _
      _ ≤ ∑ _i : Fin (preTypeCompCount a t θ), (ENNReal.ofReal ε + ENNReal.ofReal ε) := by
          refine Finset.sum_le_sum fun i _ ↦ (measure_union_le _ _).trans_eq ?_
          rw [Real.volume_Ioo, Real.volume_Ioo]; simp [sub_sub_cancel]
      _ = ENNReal.ofReal (2 * (preTypeCompCount a t θ : ℝ) * ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← two_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol_le

/-- Subtype kernel `m^ε(x, y) = m_I(x, y)` on `T(ε) × T(ε)`. -/
def typeKernel {L : ℕ} (H : RandomIFS L) (a ε : ℝ) (x y : typeSpace a H.t H.θ ε) : ℝ :=
  fullKernel H a x.1 y.1

lemma typeKernel_def {L : ℕ} (H : RandomIFS L) (a ε : ℝ) (x y : typeSpace a H.t H.θ ε) :
    typeKernel H a ε x y = fullKernel H a x.1 y.1 := rfl

lemma measurable_uncurry_typeKernel {L : ℕ} (H : RandomIFS L) (a ε : ℝ) :
    Measurable (Function.uncurry (typeKernel H a ε)) :=
  (measurable_fullKernel H a).comp (measurable_subtype_coe.prodMap measurable_subtype_coe)

lemma typeKernel_nonneg {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha : 0 ≤ a) (ε : ℝ)
    (x y : typeSpace a H.t H.θ ε) : 0 ≤ typeKernel H a ε x y :=
  fullKernel_nonneg H ha x.1 y.1

lemma typeKernel_le_fullKernelBound {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha : 0 ≤ a) (ε : ℝ)
    (x y : typeSpace a H.t H.θ ε) : typeKernel H a ε x y ≤ fullKernelBound H a :=
  fullKernel_le_fullKernelBound H ha x.1 y.1

lemma exists_bound_typeKernel {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha : 0 ≤ a) (ε : ℝ) :
    ∃ M : ℝ, ∀ x y, typeKernel H a ε x y ≤ M :=
  ⟨fullKernelBound H a, fun x y ↦ typeKernel_le_fullKernelBound H ha ε x y⟩

private lemma mem_reachStep_iff {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε x y : ℝ) :
    y ∈ reachStep a t θ ε x ↔
      y ∈ typeSpace a t θ ε ∧ x ∈ typeSpace a t θ ε ∧
        ∃ k : Fin (rifsStripeCount t θ), ell1 a (stripeRight t θ k) x < y ∧
          y < ell2 a (stripeLeft t θ k) x :=
  Iff.rfl

private lemma reachIter_one_eq {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε x : ℝ) :
    reachIter a t θ ε 1 x = reachStep a t θ ε x :=
  rfl

/-- Support characterization:
`0 < typeKernel H a ε x y ↔ y.1 ∈ reachStep a H.t H.θ ε x.1`. -/
theorem typeKernel_pos_iff_mem_reachStep {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha : 0 < a) (ε : ℝ)
    (x y : typeSpace a H.t H.θ ε) :
    0 < typeKernel H a ε x y ↔ y.1 ∈ reachStep a H.t H.θ ε x.1 := by
  rw [typeKernel_def, fullKernel_def, mem_reachStep_iff]
  have hsum_iff : 0 < ∑ i : Fin L, branchDensity H a i x.1 y.1 ↔
      ∃ i : Fin L, 0 < branchDensity H a i x.1 y.1 := by
    rw [Finset.sum_pos_iff_of_nonneg (fun j _ ↦ branchDensity_nonneg H ha.le j x.1 y.1)]
    simp
  have hbranch_iff : (∃ i : Fin L, 0 < branchDensity H a i x.1 y.1) ↔
      x.1 - a * y.1 ∈ ⋃ i : Fin L, Ioo (H.t i - H.θ i) (H.t i + H.θ i) := by
    simp only [mem_iUnion, branchDensity_def, mul_pos_iff_of_pos_left ha]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, (H.isDensity i).pos_of_mem hi⟩⟩
    by_contra hnot
    rw [(H.isDensity i).eq_zero_of_not_mem hnot] at hi
    exact lt_irrefl 0 hi
  rw [hsum_iff, hbranch_iff, ← iUnion_stripe_Ioo_eq H.t H.θ]
  simp only [mem_iUnion, mem_Ioo, ell1_def, ell2_def]
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨y.2, x.2, k, (div_lt_iff₀ ha).2 (by linarith), (lt_div_iff₀ ha).2 (by linarith)⟩
  · rintro ⟨_, _, k, h1, h2⟩
    exact ⟨k, by linarith [(lt_div_iff₀ ha).1 h2], by linarith [(div_lt_iff₀ ha).1 h1]⟩

/-! ### Part 3: Joint continuity of iterated kernels and Harris positivity -/

private lemma continuousAt_comp_density {X : Type*} [TopologicalSpace X] {φ : ℝ → ℝ} {t θ : ℝ}
    (hφ : IsOpenIntervalDensity φ t θ) {g : X → ℝ} {x₀ : X} (hg : ContinuousAt g x₀)
    (hlo : g x₀ ≠ t - θ) (hhi : g x₀ ≠ t + θ) :
    ContinuousAt (fun x ↦ φ (g x)) x₀ := by
  by_cases hmem : g x₀ ∈ Ioo (t - θ) (t + θ)
  · exact (hφ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem)).comp hg
  · have hcompl : g x₀ ∈ (Icc (t - θ) (t + θ))ᶜ := fun hIcc ↦
      hmem ⟨lt_of_le_of_ne hIcc.1 hlo.symm, lt_of_le_of_ne hIcc.2 hhi⟩
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hg ((isClosed_Icc.isOpen_compl).mem_nhds hcompl)] with x hx
    exact (hφ.eq_zero_of_not_mem fun h' ↦ hx (Ioo_subset_Icc_self h')).symm

private lemma typeMeasure_preimage_finite_eq_zero {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (ε : ℝ)
    {E : Set ℝ} (hE : E.Finite) :
    typeMeasure a t θ ε (Subtype.val ⁻¹' E) = 0 := by
  rw [typeMeasure_def, ← le_zero_iff]
  calc (volume.comap Subtype.val) (Subtype.val ⁻¹' E)
      ≤ volume (Subtype.val '' (Subtype.val ⁻¹' E)) :=
        Measure.comap_apply_le _ _
          (hE.measurableSet.preimage measurable_subtype_coe).nullMeasurableSet
    _ ≤ volume E := measure_mono (image_preimage_subset _ _)
    _ = 0 := hE.measure_zero volume

/-- Every iterated kernel `iteratedKernel μ m (n + 1)` (`m_{n+2}^ε` for `n ≥ 0`) is jointly
continuous on `T(ε) × T(ε)`. -/
theorem continuous_iteratedKernel_succ {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {ε : ℝ} (hε0 : 0 < ε) (n : ℕ) :
    Continuous (Function.uncurry
      (iteratedKernel (typeMeasure a H.t H.θ ε) (typeKernel H a ε) (n + 1))) := by
  let μ := typeMeasure a H.t H.θ ε
  let m := typeKernel H a ε
  let instFin : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
  have hm_meas : Measurable (Function.uncurry m) := measurable_uncurry_typeKernel H a ε
  have hm_nn : ∀ x y, 0 ≤ m x y := typeKernel_nonneg H ha0.le ε
  let M := fullKernelBound H a
  have hM0 : 0 ≤ M := fullKernelBound_nonneg H ha0.le
  have hM : ∀ x y, m x y ≤ M := typeKernel_le_fullKernelBound H ha0.le ε
  induction n with
  | zero =>
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, y₀⟩
    have hfun : Function.uncurry (iteratedKernel μ m 1) =
        fun p : typeSpace a H.t H.θ ε × typeSpace a H.t H.θ ε ↦ ∫ z, m p.1 z * m z p.2 ∂μ := by
      ext ⟨x, y⟩; simp [iteratedKernel_succ, iteratedKernel_zero]
    rw [hfun]
    refine continuousAt_of_dominated
      (F := fun (p : typeSpace a H.t H.θ ε × typeSpace a H.t H.θ ε) z ↦ m p.1 z * m z p.2)
      (bound := fun _ ↦ M * M) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun p ↦
        ((hm_meas.comp measurable_prodMk_left).mul
          (hm_meas.comp measurable_prodMk_right)).aestronglyMeasurable
    · exact Eventually.of_forall fun p ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hm_nn p.1 z) (hm_nn z p.2))]
        exact mul_le_mul (hM p.1 z) (hM z p.2) (hm_nn z p.2) hM0
    · let E : Set ℝ := ⋃ i : Fin L,
        {(x₀.1 - (H.t i - H.θ i)) / a, (x₀.1 - (H.t i + H.θ i)) / a,
         a * y₀.1 + (H.t i - H.θ i), a * y₀.1 + (H.t i + H.θ i)}
      have hE_fin : E.Finite := Set.finite_iUnion fun _ ↦ by
        exact ((Set.finite_singleton _).insert _).insert _ |>.insert _
      filter_upwards [compl_mem_ae_iff.2 (typeMeasure_preimage_finite_eq_zero a H.t H.θ ε hE_fin)]
        with z hz
      have hxz : ∀ i : Fin L,
          x₀.1 - a * z.1 ≠ H.t i - H.θ i ∧ x₀.1 - a * z.1 ≠ H.t i + H.θ i := fun i ↦ by
        have hzi : z.1 ∉ ({(x₀.1 - (H.t i - H.θ i)) / a, (x₀.1 - (H.t i + H.θ i)) / a,
            a * y₀.1 + (H.t i - H.θ i), a * y₀.1 + (H.t i + H.θ i)} : Set ℝ) := fun h ↦
          hz (mem_iUnion.mpr ⟨i, h⟩)
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzi
        refine ⟨fun heq ↦ hzi.1 ?_, fun heq ↦ hzi.2.1 ?_⟩
        · field_simp [ha0.ne']; linarith
        · field_simp [ha0.ne']; linarith
      have hyz : ∀ i : Fin L,
          z.1 - a * y₀.1 ≠ H.t i - H.θ i ∧ z.1 - a * y₀.1 ≠ H.t i + H.θ i := fun i ↦ by
        have hzi : z.1 ∉ ({(x₀.1 - (H.t i - H.θ i)) / a, (x₀.1 - (H.t i + H.θ i)) / a,
            a * y₀.1 + (H.t i - H.θ i), a * y₀.1 + (H.t i + H.θ i)} : Set ℝ) := fun h ↦
          hz (mem_iUnion.mpr ⟨i, h⟩)
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzi
        exact ⟨fun heq ↦ hzi.2.2.1 (by linarith), fun heq ↦ hzi.2.2.2 (by linarith)⟩
      have hcontL : ContinuousAt
          (fun p : typeSpace a H.t H.θ ε × typeSpace a H.t H.θ ε ↦ m p.1 z) (x₀, y₀) := by
        simp_rw [m, typeKernel_def, fullKernel_def, branchDensity_def]
        refine tendsto_finsetSum Finset.univ fun i _ ↦ continuousAt_const.mul ?_
        exact continuousAt_comp_density (H.isDensity i)
          (((continuous_subtype_val.comp continuous_fst).sub continuous_const).continuousAt)
          (hxz i).1 (hxz i).2
      have hcontR : ContinuousAt
          (fun p : typeSpace a H.t H.θ ε × typeSpace a H.t H.θ ε ↦ m z p.2) (x₀, y₀) := by
        simp_rw [m, typeKernel_def, fullKernel_def, branchDensity_def]
        refine tendsto_finsetSum Finset.univ fun i _ ↦ continuousAt_const.mul ?_
        exact continuousAt_comp_density (H.isDensity i)
          ((continuous_const.sub (continuous_const.mul
            (continuous_subtype_val.comp continuous_snd))).continuousAt)
          (hyz i).1 (hyz i).2
      exact hcontL.mul hcontR
  | succ n ih =>
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, y₀⟩
    have hfun : Function.uncurry (iteratedKernel μ m (n + 2)) =
        fun p : typeSpace a H.t H.θ ε × typeSpace a H.t H.θ ε ↦
          ∫ z, iteratedKernel μ m (n + 1) p.1 z * m z p.2 ∂μ := by
      ext ⟨x, y⟩
      exact iteratedKernel_succ_right hm_meas hm_nn ⟨M, hM⟩ (n + 1) x y
    rw [hfun]
    let B : ℝ := M * (M * μ.real Set.univ) ^ (n + 1)
    have hB0 : 0 ≤ B := mul_nonneg hM0 (pow_nonneg (mul_nonneg hM0 ENNReal.toReal_nonneg) _)
    refine continuousAt_of_dominated
      (F := fun (p : typeSpace a H.t H.θ ε × typeSpace a H.t H.θ ε) z ↦
        iteratedKernel μ m (n + 1) p.1 z * m z p.2)
      (bound := fun _ ↦ B * M) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun p ↦
        (((measurable_iteratedKernel hm_meas (n + 1)).comp measurable_prodMk_left).mul
          (hm_meas.comp measurable_prodMk_right)).aestronglyMeasurable
    · exact Eventually.of_forall fun p ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (iteratedKernel_nonneg μ hm_nn (n + 1) p.1 z)
          (hm_nn z p.2))]
        exact mul_le_mul (iteratedKernel_le hm_meas hm_nn hM0 hM (n + 1) p.1 z) (hM z p.2)
          (hm_nn z p.2) hB0
    · let E : Set ℝ := ⋃ i : Fin L, {a * y₀.1 + (H.t i - H.θ i), a * y₀.1 + (H.t i + H.θ i)}
      have hE_fin : E.Finite := Set.finite_iUnion fun _ ↦ (Set.finite_singleton _).insert _
      filter_upwards [compl_mem_ae_iff.2 (typeMeasure_preimage_finite_eq_zero a H.t H.θ ε hE_fin)]
        with z hz
      have hcontL : ContinuousAt
          (fun p : typeSpace a H.t H.θ ε × typeSpace a H.t H.θ ε ↦
            iteratedKernel μ m (n + 1) p.1 z) (x₀, y₀) :=
        (ih.comp (continuous_fst.prodMk continuous_const)).continuousAt
      have hyz : ∀ i : Fin L,
          z.1 - a * y₀.1 ≠ H.t i - H.θ i ∧ z.1 - a * y₀.1 ≠ H.t i + H.θ i := fun i ↦ by
        have hzi : z.1 ∉ ({a * y₀.1 + (H.t i - H.θ i), a * y₀.1 + (H.t i + H.θ i)} : Set ℝ) :=
          fun h ↦ hz (mem_iUnion.mpr ⟨i, h⟩)
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzi
        exact ⟨fun heq ↦ hzi.1 (by linarith), fun heq ↦ hzi.2 (by linarith)⟩
      have hcontR : ContinuousAt
          (fun p : typeSpace a H.t H.θ ε × typeSpace a H.t H.θ ε ↦ m z p.2) (x₀, y₀) := by
        simp_rw [m, typeKernel_def, fullKernel_def, branchDensity_def]
        refine tendsto_finsetSum Finset.univ fun i _ ↦ continuousAt_const.mul ?_
        exact continuousAt_comp_density (H.isDensity i)
          ((continuous_const.sub (continuous_const.mul
            (continuous_subtype_val.comp continuous_snd))).continuousAt)
          (hyz i).1 (hyz i).2
      exact hcontL.mul hcontR

/-- For `0 < ε < epsGeom`, reachability `y.1 ∈ E_{n+2}^ε(x.1)` implies strict positivity of
`iteratedKernel (typeMeasure a H.t H.θ ε) (typeKernel H a ε) (n + 1) x y`. -/
theorem iteratedKernel_pos_of_mem_reachIter {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < epsGeom a H.t H.θ) :
    ∀ (n : ℕ) (x y : typeSpace a H.t H.θ ε),
      y.1 ∈ reachIter a H.t H.θ ε (n + 2) x.1 →
      0 < iteratedKernel (typeMeasure a H.t H.θ ε) (typeKernel H a ε) (n + 1) x y := by
  let μ := typeMeasure a H.t H.θ ε
  let m := typeKernel H a ε
  let instFin : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  have hm_meas : Measurable (Function.uncurry m) := measurable_uncurry_typeKernel H a ε
  have hm_nn : ∀ u v, 0 ≤ m u v := typeKernel_nonneg H ha0.le ε
  let M := fullKernelBound H a
  have hM0 : 0 ≤ M := fullKernelBound_nonneg H ha0.le
  have hM : ∀ u v, m u v ≤ M := typeKernel_le_fullKernelBound H ha0.le ε
  have hmeas_T := measurableSet_typeSpace hL ha0 ha1 H.t hθ hε0
  have hint_slice : ∀ k (x y : typeSpace a H.t H.θ ε),
      Integrable (fun z ↦ iteratedKernel μ m k x z * m z y) μ := fun k x y ↦ by
    refine Integrable.of_bound
      (((measurable_iteratedKernel hm_meas k).comp measurable_prodMk_left).mul
        (hm_meas.comp measurable_prodMk_right)).aestronglyMeasurable
      ((M * (M * μ.real Set.univ) ^ k) * M) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (iteratedKernel_nonneg μ hm_nn k x z) (hm_nn z y))]
    exact mul_le_mul (iteratedKernel_le hm_meas hm_nn hM0 hM k x z) (hM z y) (hm_nn z y)
      (mul_nonneg hM0 (pow_nonneg (mul_nonneg hM0 ENNReal.toReal_nonneg) k))
  intro n
  induction n with
  | zero =>
    intro x y hy
    rw [iteratedKernel_succ_right hm_meas hm_nn ⟨M, hM⟩ 0 x y,
      integral_pos_iff_support_of_nonneg
        (fun z ↦ mul_nonneg (iteratedKernel_nonneg μ hm_nn 0 x z) (hm_nn z y)) (hint_slice 0 x y)]
    have hvol := volume_pos_of_mem_reachIter_succ hL ha0 ha1 H.t hθ hε0 hε
      (n := 1) (by omega) hy
    let S : Set (typeSpace a H.t H.θ ε) :=
      {z | z.1 ∈ reachIter a H.t H.θ ε 1 x.1 ∧ y.1 ∈ reachStep a H.t H.θ ε z.1}
    have himg : Subtype.val '' S =
        {z ∈ typeSpace a H.t H.θ ε |
          z ∈ reachIter a H.t H.θ ε 1 x.1 ∧ y.1 ∈ reachStep a H.t H.θ ε z} := by
      ext z; simp only [S, mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right]; tauto
    have hS_sub : S ⊆ Function.support (fun z ↦ iteratedKernel μ m 0 x z * m z y) := by
      intro z ⟨hz1, hz2⟩
      rw [reachIter_one_eq] at hz1
      rw [Function.mem_support, iteratedKernel_zero]
      exact (mul_pos ((typeKernel_pos_iff_mem_reachStep H ha0 ε x z).2 hz1)
        ((typeKernel_pos_iff_mem_reachStep H ha0 ε z y).2 hz2)).ne'
    have hS_pos : 0 < μ S := by
      dsimp only [μ]
      rw [typeMeasure_def, (MeasurableEmbedding.subtype_coe hmeas_T).comap_apply, himg]
      exact hvol
    exact lt_of_lt_of_le hS_pos (measure_mono hS_sub)
  | succ n ih =>
    intro x y hy
    rw [iteratedKernel_succ_right hm_meas hm_nn ⟨M, hM⟩ (n + 1) x y,
      integral_pos_iff_support_of_nonneg
        (fun z ↦ mul_nonneg (iteratedKernel_nonneg μ hm_nn (n + 1) x z) (hm_nn z y))
        (hint_slice (n + 1) x y)]
    have hvol := volume_pos_of_mem_reachIter_succ hL ha0 ha1 H.t hθ hε0 hε
      (n := n + 2) (by omega) hy
    let S : Set (typeSpace a H.t H.θ ε) :=
      {z | z.1 ∈ reachIter a H.t H.θ ε (n + 2) x.1 ∧ y.1 ∈ reachStep a H.t H.θ ε z.1}
    have himg : Subtype.val '' S =
        {z ∈ typeSpace a H.t H.θ ε |
          z ∈ reachIter a H.t H.θ ε (n + 2) x.1 ∧ y.1 ∈ reachStep a H.t H.θ ε z} := by
      ext z; simp only [S, mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right]; tauto
    have hS_sub : S ⊆ Function.support (fun z ↦ iteratedKernel μ m (n + 1) x z * m z y) := by
      intro z ⟨hz1, hz2⟩
      rw [Function.mem_support]
      exact (mul_pos (ih x z hz1) ((typeKernel_pos_iff_mem_reachStep H ha0 ε z y).2 hz2)).ne'
    have hS_pos : 0 < μ S := by
      dsimp only [μ]
      rw [typeMeasure_def, (MeasurableEmbedding.subtype_coe hmeas_T).comap_apply, himg]
      exact hvol
    exact lt_of_lt_of_le hS_pos (measure_mono hS_sub)

private lemma exists_pos_iteratedKernel_typeKernel {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < epsGeom a H.t H.θ) :
    ∃ (k₀ : ℕ) (aMin aMax : ℝ), 1 ≤ k₀ ∧ 0 < aMin ∧
      ∀ x y, aMin ≤ iteratedKernel (typeMeasure a H.t H.θ ε) (typeKernel H a ε) k₀ x y ∧
        iteratedKernel (typeMeasure a H.t H.θ ε) (typeKernel H a ε) k₀ x y ≤ aMax := by
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  obtain ⟨n₀, hn₀, hreach⟩ := exists_reachIter_eq_typeSpace hL ha0 ha1 H.t hθ hε0 hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n₀ = k + 2 := ⟨n₀ - 2, by omega⟩
  let k₀ := k + 1
  have hcont := continuous_iteratedKernel_succ H hL ha0 ha1 hε0 k
  have hcomp_T : CompactSpace (typeSpace a H.t H.θ ε) :=
    isCompact_iff_compactSpace.mp (isCompact_typeSpace hL ha0 ha1 H.t hθ hε0)
  have hne_T : Nonempty (typeSpace a H.t H.θ ε) :=
    (typeSpace_nonempty hL ha0 ha1 H.t hθ hε0 hε).coe_sort
  let P := typeSpace a H.t H.θ ε × typeSpace a H.t H.θ ε
  obtain ⟨pMin, _, hpMin⟩ :=
    isCompact_univ.exists_isMinOn (univ_nonempty (α := P)) hcont.continuousOn
  obtain ⟨pMax, _, hpMax⟩ :=
    isCompact_univ.exists_isMaxOn (univ_nonempty (α := P)) hcont.continuousOn
  have hpMin_pos :
      0 < iteratedKernel (typeMeasure a H.t H.θ ε) (typeKernel H a ε) k₀ pMin.1 pMin.2 :=
    iteratedKernel_pos_of_mem_reachIter H hL ha0 ha1 hε0 hε k pMin.1 pMin.2
      (by rw [← hk, hreach pMin.1.1 pMin.1.2]; exact pMin.2.2)
  refine ⟨k₀, _, _, by omega, hpMin_pos, fun x y ↦
    ⟨hpMin (mem_univ (x, y)), hpMax (mem_univ (x, y))⟩⟩

/-- For `0 < ε < epsGeom`, `typeKernel H a ε` satisfies `IsHarrisKernel` with respect to
`typeMeasure a H.t H.θ ε`. -/
theorem isHarrisKernel_typeKernel {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < epsGeom a H.t H.θ) :
    IsHarrisKernel (typeMeasure a H.t H.θ ε) (typeKernel H a ε) := by
  obtain ⟨k₀, aMin, aMax, _, haMin, hb⟩ :=
    exists_pos_iteratedKernel_typeKernel H hL ha0 ha1 hε0 hε
  exact isHarrisKernel_iff.2 ⟨measurable_uncurry_typeKernel H a ε, typeKernel_nonneg H ha0.le ε,
    exists_bound_typeKernel H ha0.le ε, k₀, aMin, aMax, haMin, hb⟩

/-! ### Part 4: Threshold `epsMain`, Lemma `\label{z39}`, and Main Lemma `\label{z80}` -/

/-- Explicit supercritical collar threshold `\widetilde{\varepsilon}`. -/
noncomputable def tildeEps {L : ℕ} (H : RandomIFS L) (a : ℝ) : ℝ :=
  min (epsGeom a H.t H.θ)
    (((L : ℝ) * a - 1) / (4 * fullKernelBound H a * (preTypeCompCount a H.t H.θ : ℝ) + 1))

lemma tildeEps_def {L : ℕ} (H : RandomIFS L) (a : ℝ) :
    tildeEps H a = min (epsGeom a H.t H.θ)
      (((L : ℝ) * a - 1) / (4 * fullKernelBound H a * (preTypeCompCount a H.t H.θ : ℝ) + 1)) :=
  rfl

lemma tildeEps_le_epsGeom {L : ℕ} (H : RandomIFS L) (a : ℝ) :
    tildeEps H a ≤ epsGeom a H.t H.θ :=
  min_le_left _ _

lemma tildeEps_pos {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hLa : 1 < (L : ℝ) * a) : 0 < tildeEps H a := by
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  have hden : 0 < 4 * fullKernelBound H a * (preTypeCompCount a H.t H.θ : ℝ) + 1 := by
    have := fullKernelBound_nonneg H ha0.le
    positivity
  exact lt_min (epsGeom_pos hL ha0 ha1 H.t hθ) (div_pos (sub_pos.2 hLa) hden)

/-- Main collar threshold `\varepsilon_{\mathrm{MAIN}}`. -/
noncomputable def epsMain {L : ℕ} (H : RandomIFS L) (a : ℝ) : ℝ :=
  (a / 10) * min (minStripeWidth H.t H.θ)
    (min (dHat a H.t H.θ) (min (minCompLength a H.t H.θ) (tildeEps H a)))

lemma epsMain_def {L : ℕ} (H : RandomIFS L) (a : ℝ) :
    epsMain H a = (a / 10) * min (minStripeWidth H.t H.θ)
      (min (dHat a H.t H.θ) (min (minCompLength a H.t H.θ) (tildeEps H a))) :=
  rfl

/-- Positivity of the main collar threshold `epsMain H a`. -/
theorem epsMain_pos {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hLa : 1 < (L : ℝ) * a) : 0 < epsMain H a := by
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  exact mul_pos (by linarith) (lt_min (minStripeWidth_pos hL H.t hθ)
    (lt_min (dHat_pos hL ha0 ha1 H.t hθ)
      (lt_min (minCompLength_pos hL ha0 ha1 H.t hθ) (tildeEps_pos H hL ha0 ha1 hLa))))

/-- `epsMain H a` is strictly smaller than `tildeEps H a`. -/
theorem epsMain_lt_tildeEps {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hLa : 1 < (L : ℝ) * a) : epsMain H a < tildeEps H a := by
  have ht := tildeEps_pos H hL ha0 ha1 hLa
  have hle : min (minStripeWidth H.t H.θ)
      (min (dHat a H.t H.θ) (min (minCompLength a H.t H.θ) (tildeEps H a))) ≤ tildeEps H a :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  calc epsMain H a
      ≤ (a / 10) * tildeEps H a := mul_le_mul_of_nonneg_left hle (by linarith)
    _ < 1 * tildeEps H a := mul_lt_mul_of_pos_right (by linarith) ht
    _ = tildeEps H a := one_mul _

/-- `epsMain H a` is strictly smaller than the geometric threshold `epsGeom a H.t H.θ`. -/
theorem epsMain_lt_epsGeom {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) : epsMain H a < epsGeom a H.t H.θ := by
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  have hg := epsGeom_pos hL ha0 ha1 H.t hθ
  have hle : min (minStripeWidth H.t H.θ)
      (min (dHat a H.t H.θ) (min (minCompLength a H.t H.θ) (tildeEps H a))) ≤
      epsGeom a H.t H.θ :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (tildeEps_le_epsGeom H a)))
  calc epsMain H a
      ≤ (a / 10) * epsGeom a H.t H.θ := mul_le_mul_of_nonneg_left hle (by linarith)
    _ < 1 * epsGeom a H.t H.θ := mul_lt_mul_of_pos_right (by linarith) hg
    _ = epsGeom a H.t H.θ := one_mul _

private lemma kernelAdjointOp_typeKernel_one_ge {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {ε : ℝ} (hε0 : 0 < ε) (y : typeSpace a H.t H.θ ε) :
    (L : ℝ) * a - 2 * fullKernelBound H a * (preTypeCompCount a H.t H.θ : ℝ) * ε ≤
      kernelAdjointOp (typeMeasure a H.t H.θ ε) (typeKernel H a ε) (fun _ ↦ 1) y := by
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  have hTε_meas := measurableSet_typeSpace hL ha0 ha1 H.t hθ hε0
  have hT0_meas : MeasurableSet (preTypeSpace a H.t H.θ) :=
    (isOpen_preTypeSpace hL ha0 ha1 H.t hθ).measurableSet
  have hT_sub : typeSpace a H.t H.θ ε ⊆ preTypeSpace a H.t H.θ :=
    typeSpace_subset_preTypeSpace a H.t H.θ ε
  have hint_full : Integrable (fun x ↦ fullKernel H a x y.1) volume := by
    rw [show (fun x ↦ fullKernel H a x y.1) = fun x ↦ ∑ i : Fin L, branchDensity H a i x y.1 from
      funext fun x ↦ fullKernel_def H a x y.1]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      ((H.isDensity i).translate (a * y.1)).integrable.const_mul a
  have hsplit : ∫ x in preTypeSpace a H.t H.θ, fullKernel H a x y.1 =
      (∫ x in typeSpace a H.t H.θ ε, fullKernel H a x y.1) +
        (∫ x in preTypeSpace a H.t H.θ \ typeSpace a H.t H.θ ε, fullKernel H a x y.1) := by
    rw [← setIntegral_union (disjoint_sdiff_self_right) (hT0_meas.diff hTε_meas)
      hint_full.integrableOn hint_full.integrableOn, union_sdiff_cancel hT_sub]
  have hadj_eq : kernelAdjointOp (typeMeasure a H.t H.θ ε) (typeKernel H a ε) (fun _ ↦ 1) y =
      ∫ x in typeSpace a H.t H.θ ε, fullKernel H a x y.1 := by
    rw [kernelAdjointOp_apply]
    simp_rw [one_mul, typeKernel_def]
    exact setIntegral_eq_integral_typeMeasure hL ha0 ha1 H.t hθ hε0 (fun x ↦ fullKernel H a x y.1)
  have hsdiff_fin : volume (preTypeSpace a H.t H.θ \ typeSpace a H.t H.θ ε) < ⊤ :=
    lt_of_le_of_lt (measure_mono (sdiff_subset.trans
      (preTypeSpace_subset_Ioo_tilde hL ha0 ha1 H.t hθ)))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hsdiff_bound :
      ∫ x in preTypeSpace a H.t H.θ \ typeSpace a H.t H.θ ε, fullKernel H a x y.1 ≤
        fullKernelBound H a * (2 * (preTypeCompCount a H.t H.θ : ℝ) * ε) := by
    have hM : ∫ x in preTypeSpace a H.t H.θ \ typeSpace a H.t H.θ ε, fullKernel H a x y.1 ≤
        ∫ _x in preTypeSpace a H.t H.θ \ typeSpace a H.t H.θ ε, fullKernelBound H a :=
      setIntegral_mono_on hint_full.integrableOn
        (integrableOn_const hsdiff_fin.ne) (hT0_meas.diff hTε_meas)
        fun x _ ↦ fullKernel_le_fullKernelBound H ha0.le x y.1
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hM
    exact hM.trans (mul_le_mul_of_nonneg_left
      (typeMeasure_sdiff_preTypeSpace_le hL ha0 ha1 H.t hθ hε0) (fullKernelBound_nonneg H ha0.le))
  have hcons := setIntegral_preTypeSpace_fullKernel H hL ha0 ha1 (hT_sub y.2)
  linarith

/-- **Lemma `\label{z39}` (tilde-`\varepsilon` form)**: for `0 < ε < tildeEps H a`, the Harris
Perron–Frobenius eigenvalue of `typeKernel H a ε` on `typeMeasure a H.t H.θ ε` is `> 1`. -/
theorem one_lt_harrisEigenvalue_of_lt_tildeEps {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) (hdim : 1 < H.simDim)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < tildeEps H a) :
    let _ : IsFiniteMeasure (typeMeasure a H.t H.θ ε) :=
      isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
    1 < harrisEigenvalue
      (typeMeasure_univ_pos H hL ha0 ha1 hε0 (lt_of_lt_of_le hε (tildeEps_le_epsGeom H a)))
      (isHarrisKernel_typeKernel H hL ha0 ha1 hε0
        (lt_of_lt_of_le hε (tildeEps_le_epsGeom H a))) := by
  dsimp only
  let μ := typeMeasure a H.t H.θ ε
  let m := typeKernel H a ε
  let instFin : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
  have hε_geom : ε < epsGeom a H.t H.θ := lt_of_lt_of_le hε (tildeEps_le_epsGeom H a)
  have hμ_pos : 0 < μ Set.univ := typeMeasure_univ_pos H hL ha0 ha1 hε0 hε_geom
  have hm : IsHarrisKernel μ m := isHarrisKernel_typeKernel H hL ha0 ha1 hε0 hε_geom
  have hLa : 1 < (L : ℝ) * a := by
    have hsum := (H.lt_simDim_iff hL).1 hdim
    simpa [hr, abs_of_pos ha0] using hsum
  have hM0 : 0 ≤ fullKernelBound H a := fullKernelBound_nonneg H ha0.le
  have hε_frac : ε < ((L : ℝ) * a - 1) /
      (4 * fullKernelBound H a * (preTypeCompCount a H.t H.θ : ℝ) + 1) :=
    lt_of_lt_of_le hε (min_le_right _ _)
  have hc_gt : 1 < (L : ℝ) * a -
      2 * fullKernelBound H a * (preTypeCompCount a H.t H.θ : ℝ) * ε := by
    have hden_pos : 0 < 4 * fullKernelBound H a * (preTypeCompCount a H.t H.θ : ℝ) + 1 := by
      positivity
    have hmul := (lt_div_iff₀ hden_pos).1 hε_frac
    have hle : 2 * fullKernelBound H a * (preTypeCompCount a H.t H.θ : ℝ) * ε ≤
        (4 * fullKernelBound H a * (preTypeCompCount a H.t H.θ : ℝ) + 1) * ε := by
      nlinarith [hε0.le, (Nat.cast_nonneg (preTypeCompCount a H.t H.θ) : (0 : ℝ) ≤ _)]
    linarith
  rw [harrisEigenvalue_def]
  obtain ⟨f, _, _, _, _, hf_meas, ⟨fMin, fMax, hfMin, hf_b⟩, hf_eig, _⟩ :=
    (harris_perron_frobenius hμ_pos hm.measurable hm.nonneg hm.bdd
      hm.exists_pos_iteratedKernel).choose_spec
  set ρ := (harris_perron_frobenius hμ_pos hm.measurable hm.nonneg hm.bdd
    hm.exists_pos_iteratedKernel).choose
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas.aestronglyMeasurable fMax
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hfMin.le.trans (hf_b x).1)]; exact (hf_b x).2)
  have hf_int_pos : 0 < ∫ y, f y ∂μ := by
    have hV : 0 < μ.real Set.univ :=
      ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ Set.univ)
    have hle := integral_mono (integrable_const fMin) hf_int fun y ↦ (hf_b y).1
    rw [integral_const, smul_eq_mul] at hle
    exact lt_of_lt_of_le (mul_pos hV hfMin) hle
  have hpair := integral_mul_kernelOp hm.measurable hm.nonneg hm.bdd
    (h₁ := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩ hf_int
  have hLHS : ∫ x, (1 : ℝ) * kernelOp μ m f x ∂μ = ρ * ∫ x, f x ∂μ := by
    simp_rw [one_mul, hf_eig, integral_const_mul]
  have hadj_int : Integrable (fun y ↦ kernelAdjointOp μ m (fun _ ↦ 1) y * f y) μ := by
    have hm_flip : Measurable (fun y ↦ kernelAdjointOp μ m (fun _ ↦ 1) y) := by
      simp_rw [kernelAdjointOp_apply, one_mul]
      exact (hm.measurable.stronglyMeasurable.integral_prod_left').measurable
    refine Integrable.of_bound (hm_flip.mul hf_meas).aestronglyMeasurable
      ((fullKernelBound H a * μ.real Set.univ) * fMax) (ae_of_all _ fun y ↦ ?_)
    have hadj_nn : 0 ≤ kernelAdjointOp μ m (fun _ ↦ 1) y :=
      kernelAdjointOp_nonneg (fun x ↦ hm.nonneg x y) (fun _ ↦ zero_le_one)
    have hadj_le : kernelAdjointOp μ m (fun _ ↦ 1) y ≤ fullKernelBound H a * μ.real Set.univ := by
      rw [kernelAdjointOp_apply]
      simp_rw [one_mul]
      have hm_int : Integrable (fun x ↦ m x y) μ :=
        Integrable.of_bound (hm.measurable.comp measurable_prodMk_right).aestronglyMeasurable
          (fullKernelBound H a) (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (hm.nonneg x y)]
            exact typeKernel_le_fullKernelBound H ha0.le ε x y)
      have hle := integral_mono hm_int (integrable_const (fullKernelBound H a)) fun x ↦
        typeKernel_le_fullKernelBound H ha0.le ε x y
      simpa [integral_const, smul_eq_mul, mul_comm] using hle
    rw [Real.norm_of_nonneg (mul_nonneg hadj_nn (hfMin.le.trans (hf_b y).1))]
    exact mul_le_mul hadj_le (hf_b y).2 (hfMin.le.trans (hf_b y).1)
      (mul_nonneg hM0 ENNReal.toReal_nonneg)
  let c := (L : ℝ) * a - 2 * fullKernelBound H a * (preTypeCompCount a H.t H.θ : ℝ) * ε
  have hRHS : c * ∫ y, f y ∂μ ≤ ∫ y, kernelAdjointOp μ m (fun _ ↦ 1) y * f y ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hf_int.const_mul c) hadj_int fun y ↦
      mul_le_mul_of_nonneg_right (kernelAdjointOp_typeKernel_one_ge H hL ha0 ha1 hε0 y)
        (hfMin.le.trans (hf_b y).1)
  have hcrho : c ≤ ρ := le_of_mul_le_mul_right (hRHS.trans_eq (hpair.symm.trans hLHS)) hf_int_pos
  exact lt_of_lt_of_le hc_gt hcrho

/-- **Lemma `\label{z39}`**: for `0 < ε < epsMain H a`, the Harris Perron–Frobenius eigenvalue
of `typeKernel H a ε` on `typeMeasure a H.t H.θ ε` is strictly greater than `1`. -/
theorem one_lt_harrisEigenvalue {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hr : ∀ i, H.r i = a) (hdim : 1 < H.simDim) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < epsMain H a) :
    let _ : IsFiniteMeasure (typeMeasure a H.t H.θ ε) :=
      isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
    1 < harrisEigenvalue
      (typeMeasure_univ_pos H hL ha0 ha1 hε0 (lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1)))
      (isHarrisKernel_typeKernel H hL ha0 ha1 hε0
        (lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1))) :=
  have hLa : 1 < (L : ℝ) * a := by
    have hsum := (H.lt_simDim_iff hL).1 hdim
    simpa [hr, abs_of_pos ha0] using hsum
  one_lt_harrisEigenvalue_of_lt_tildeEps H hL ha0 ha1 hr hdim hε0
    (lt_trans hε (epsMain_lt_tildeEps H hL ha0 ha1 hLa))

/-- Forward invariance of `T(0)` under any finite word iterate `H.iterMap ω w`. -/
theorem iterMap_list_mapsTo_preTypeSpace {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) {ω : SampleSpace L}
    (hω : ω ∈ H.goodSampleSet) (w : List (Fin L)) :
    MapsTo (H.iterMap ω w) (preTypeSpace a H.t H.θ) (preTypeSpace a H.t H.θ) := by
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  induction w generalizing ω with
  | nil => intro x hx; simpa using hx
  | cons i w ih =>
    intro x hx
    have hy : H.iterMap (shiftSample ω [i]) w x ∈ preTypeSpace a H.t H.θ :=
      ih (H.shiftSample_mem_goodSampleSet hω [i]) hx
    have hstep : H.iterMap ω (i :: w) x =
        a * H.iterMap (shiftSample ω [i]) w x + ω [] i := by
      have happ := H.iterMap_append ω [i] w x
      simpa [RandomIFS.iterMap_def, RandomIFS.rWord_cons, RandomIFS.TWord_cons, hr i] using happ
    rw [hstep]
    exact Ioo_subset_preTypeSpace_of_mem hL ha0 ha1 H.t hθ hy i
      ⟨by linarith [(hω [] i).1], by linarith [(hω [] i).2]⟩

/-- Forward invariance of `T(0)` under length-`n` word iterates (`Main Lemma (5)`). -/
theorem iterMap_mapsTo_preTypeSpace {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) {ω : SampleSpace L}
    (hω : ω ∈ H.goodSampleSet) (n : ℕ) (w : Fin n → Fin L) :
    MapsTo (H.iterMap ω (List.ofFn w)) (preTypeSpace a H.t H.θ) (preTypeSpace a H.t H.θ) :=
  iterMap_list_mapsTo_preTypeSpace H hL ha0 ha1 hr hω (List.ofFn w)

/-- Containment `T(0) ⊆ [α, β]` in every supporting interval `[α, β]`. -/
theorem preTypeSpace_subset_supporting_interval {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) {α β : ℝ}
    (hS : H.IsSupportingInterval α β) :
    preTypeSpace a H.t H.θ ⊆ Icc α β := by
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  have hα : ∀ i, α ≤ a * α + H.t i - H.θ i := fun i ↦ by
    by_contra hlt; push Not at hlt
    let δ := min (H.θ i) ((α - (a * α + H.t i - H.θ i)) / 2)
    have hδ : 0 < δ := lt_min (hθ i) (by linarith)
    have hd : H.t i - H.θ i + δ ∈ Ioo (H.t i - H.θ i) (H.t i + H.θ i) :=
      ⟨by linarith, by linarith [min_le_left (H.θ i) ((α - (a * α + H.t i - H.θ i)) / 2), hθ i]⟩
    have hmem := (hS.2 i _ hd).1.1
    rw [hr i] at hmem
    linarith [min_le_right (H.θ i) ((α - (a * α + H.t i - H.θ i)) / 2)]
  have hβ : ∀ i, a * β + H.t i + H.θ i ≤ β := fun i ↦ by
    by_contra hlt; push Not at hlt
    let δ := min (H.θ i) (((a * β + H.t i + H.θ i) - β) / 2)
    have hδ : 0 < δ := lt_min (hθ i) (by linarith)
    have hd : H.t i + H.θ i - δ ∈ Ioo (H.t i - H.θ i) (H.t i + H.θ i) :=
      ⟨by linarith [min_le_left (H.θ i) (((a * β + H.t i + H.θ i) - β) / 2), hθ i], by linarith⟩
    have hmem := (hS.2 i _ hd).2.2
    rw [hr i] at hmem
    linarith [min_le_right (H.θ i) (((a * β + H.t i + H.θ i) - β) / 2)]
  obtain ⟨h1, h2⟩ := tilde_subset_supporting_interval hL ha1 H.t hθ hα hβ
  exact (preTypeSpace_subset_Ioo_tilde hL ha0 ha1 H.t hθ).trans
    (fun _ hx ↦ ⟨le_trans h1 hx.1.le, le_trans hx.2.le h2⟩)

private lemma compRight_le_compLeft_of_lt {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i)
    {i j : Fin (preTypeCompCount a t θ)} (hij : i < j) :
    compRight a t θ i ≤ compLeft a t θ j := by
  have hmono : ∀ (n m : ℕ) (hnm : n < m) (hm : m < preTypeCompCount a t θ),
      compRight a t θ ⟨n, lt_trans hnm hm⟩ ≤ compLeft a t θ ⟨m, hm⟩ := by
    intro n m hnm hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hnm) with hlt | rfl
      · have hm' : m < preTypeCompCount a t θ := Nat.lt_of_succ_lt hm
        exact le_trans (ih hlt hm')
          (le_trans (compLeft_lt_compRight hL ha0 ha1 t hθ ⟨m, hm'⟩).le
            (compRight_le_compLeft_succ hL ha0 ha1 t hθ hm))
      · exact compRight_le_compLeft_succ hL ha0 ha1 t hθ hm
  exact hmono i.1 j.1 hij j.isLt

/-- **Main Lemma**: for a homogeneous RIFS `H` with `0 < L`, common contraction
`a ∈ (0, 1)`, and `H.simDim > 1`, there exists `epsMain H a > 0` such that `T(0) ⊆ [α, β]` for
every supporting interval `[α, β]`, and for every `0 < ε < epsMain H a`:
1. `T(ε)` is compact, nonempty, and equals the disjoint union of `τ = preTypeCompCount` nonempty
   compact intervals `[α_i + ε, β_i - ε]`;
2. some iterate `iteratedKernel (typeMeasure ...) (typeKernel ...) k₀` (`k₀ ≥ 1`) is uniformly
   positive and bounded on `T(ε) × T(ε)`;
3. the Harris Perron–Frobenius eigenvalue `ρ` and the `L²(T(ε))` Gelfand spectral radius of
   `regularKernelCLM (typeKernel H a ε) 2 hreg` agree and satisfy `1 < ρ`;
4. the corresponding right eigenfunction `f : T(ε) → ℝ` is continuous, uniformly positive, and
   solves `kernelOp μ m f x = ρ * f x` everywhere as well as in `L²(μ)`;
5. `H.iterMap ω (List.ofFn w)` maps `T(0)` into `T(0)` for all `n`, `w`, and `ω ∈ goodSampleSet`. -/
theorem main_lemma_typeSpace {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hr : ∀ i, H.r i = a) (hdim : 1 < H.simDim) :
    0 < epsMain H a ∧
    (∀ {α β : ℝ}, H.IsSupportingInterval α β → preTypeSpace a H.t H.θ ⊆ Icc α β) ∧
    (∀ (ε : ℝ) (hε0 : 0 < ε) (hε : ε < epsMain H a),
      let μ := typeMeasure a H.t H.θ ε
      let m := typeKernel H a ε
      let _ : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
      let hμ_pos : 0 < μ Set.univ :=
        typeMeasure_univ_pos H hL ha0 ha1 hε0 (lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1))
      let hm : IsHarrisKernel μ m :=
        isHarrisKernel_typeKernel H hL ha0 ha1 hε0 (lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1))
      let hreg := isRegularKernelLp_two_of_bdd (μ := μ) hm.measurable hm.nonneg hm.bdd
      let ρ := harrisEigenvalue hμ_pos hm
      (IsCompact (typeSpace a H.t H.θ ε) ∧
        (typeSpace a H.t H.θ ε).Nonempty ∧
        typeSpace a H.t H.θ ε = ⋃ i : Fin (preTypeCompCount a H.t H.θ),
          Icc (compLeft a H.t H.θ i + ε) (compRight a H.t H.θ i - ε) ∧
        (∀ i : Fin (preTypeCompCount a H.t H.θ),
          compLeft a H.t H.θ i + ε < compRight a H.t H.θ i - ε) ∧
        Pairwise (fun i j : Fin (preTypeCompCount a H.t H.θ) ↦
          Disjoint (Icc (compLeft a H.t H.θ i + ε) (compRight a H.t H.θ i - ε))
            (Icc (compLeft a H.t H.θ j + ε) (compRight a H.t H.θ j - ε)))) ∧
      (∃ (k₀ : ℕ) (aMin aMax : ℝ), 1 ≤ k₀ ∧ 0 < aMin ∧
        ∀ x y, aMin ≤ iteratedKernel μ m k₀ x y ∧ iteratedKernel μ m k₀ x y ≤ aMax) ∧
      (1 < ρ ∧ gelfandRadius (regularKernelCLM m 2 hreg) = ρ ∧
        1 < gelfandRadius (regularKernelCLM m 2 hreg)) ∧
      (∃ (f : typeSpace a H.t H.θ ε → ℝ) (hf_mem : MemLp f 2 μ) (fMin fMax : ℝ),
        Continuous f ∧ 0 < fMin ∧ (∀ x, fMin ≤ f x ∧ f x ≤ fMax) ∧
        (∀ x, kernelOp μ m f x = ρ * f x) ∧
        hf_mem.toLp f ≠ 0 ∧
        regularKernelCLM m 2 hreg (hf_mem.toLp f) = ρ • hf_mem.toLp f)) ∧
    (∀ (n : ℕ) (w : Fin n → Fin L) {ω : SampleSpace L}, ω ∈ H.goodSampleSet →
      MapsTo (H.iterMap ω (List.ofFn w)) (preTypeSpace a H.t H.θ) (preTypeSpace a H.t H.θ)) := by
  have hθ : ∀ i, 0 < H.θ i := fun i ↦ (H.isDensity i).θ_pos
  have hLa : 1 < (L : ℝ) * a := by
    have hsum := (H.lt_simDim_iff hL).1 hdim
    simpa [hr, abs_of_pos ha0] using hsum
  refine ⟨epsMain_pos H hL ha0 ha1 hLa,
    fun hS ↦ preTypeSpace_subset_supporting_interval H hL ha0 ha1 hr hS,
    fun ε hε0 hε ↦ ?_,
    fun n w _ hω ↦ iterMap_mapsTo_preTypeSpace H hL ha0 ha1 hr hω n w⟩
  have hε_geom : ε < epsGeom a H.t H.θ := lt_trans hε (epsMain_lt_epsGeom H hL ha0 ha1)
  let μ := typeMeasure a H.t H.θ ε
  let m := typeKernel H a ε
  let instFin : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure H hL ha0 ha1 hε0
  have hμ_pos : 0 < μ Set.univ := typeMeasure_univ_pos H hL ha0 ha1 hε0 hε_geom
  have hm : IsHarrisKernel μ m := isHarrisKernel_typeKernel H hL ha0 ha1 hε0 hε_geom
  let hreg := isRegularKernelLp_two_of_bdd (μ := μ) hm.measurable hm.nonneg hm.bdd
  let ρ := harrisEigenvalue hμ_pos hm
  have hdisj : Pairwise (fun i j : Fin (preTypeCompCount a H.t H.θ) ↦
      Disjoint (Icc (compLeft a H.t H.θ i + ε) (compRight a H.t H.θ i - ε))
        (Icc (compLeft a H.t H.θ j + ε) (compRight a H.t H.θ j - ε))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hxi.2, hxj.1, compRight_le_compLeft_of_lt hL ha0 ha1 H.t hθ hlt]
    · linarith [hxi.1, hxj.2, compRight_le_compLeft_of_lt hL ha0 ha1 H.t hθ hgt]
  have hp1 : IsCompact (typeSpace a H.t H.θ ε) ∧
      (typeSpace a H.t H.θ ε).Nonempty ∧
      typeSpace a H.t H.θ ε = ⋃ i : Fin (preTypeCompCount a H.t H.θ),
        Icc (compLeft a H.t H.θ i + ε) (compRight a H.t H.θ i - ε) ∧
      (∀ i : Fin (preTypeCompCount a H.t H.θ),
        compLeft a H.t H.θ i + ε < compRight a H.t H.θ i - ε) ∧
      Pairwise (fun i j : Fin (preTypeCompCount a H.t H.θ) ↦
        Disjoint (Icc (compLeft a H.t H.θ i + ε) (compRight a H.t H.θ i - ε))
          (Icc (compLeft a H.t H.θ j + ε) (compRight a H.t H.θ j - ε))) :=
    ⟨isCompact_typeSpace hL ha0 ha1 H.t hθ hε0,
     typeSpace_nonempty hL ha0 ha1 H.t hθ hε0 hε_geom,
     typeSpace_eq_iUnion_Icc hL ha0 ha1 H.t hθ hε0,
     compLeft_add_eps_lt_compRight_sub_eps hL ha0 ha1 H.t hθ hε0 hε_geom,
     hdisj⟩
  have hp2 := exists_pos_iteratedKernel_typeKernel H hL ha0 ha1 hε0 hε_geom
  have hrho_gt : 1 < ρ := one_lt_harrisEigenvalue H hL ha0 ha1 hr hdim hε0 hε
  have hspec := regularKernelCLM_two_harris_spectral hμ_pos hm
  have hp3 : 1 < ρ ∧ gelfandRadius (regularKernelCLM m 2 hreg) = ρ ∧
      1 < gelfandRadius (regularKernelCLM m 2 hreg) :=
    ⟨hrho_gt, hspec.1, hspec.1.symm ▸ hrho_gt⟩
  obtain ⟨f, _, _, _, _, hf_meas, ⟨fMin, fMax, hfMin, hf_b⟩, hf_eig, _⟩ :=
    (harris_perron_frobenius hμ_pos hm.measurable hm.nonneg hm.bdd
      hm.exists_pos_iteratedKernel).choose_spec
  have hρ_eq : ρ = (harris_perron_frobenius hμ_pos hm.measurable hm.nonneg hm.bdd
      hm.exists_pos_iteratedKernel).choose := harrisEigenvalue_def hμ_pos hm
  have hf_eig' : ∀ x, kernelOp μ m f x = ρ * f x := fun x ↦ hρ_eq ▸ hf_eig x
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas.aestronglyMeasurable fMax
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hfMin.le.trans (hf_b x).1)]; exact (hf_b x).2)
  have hf_cont : Continuous f :=
    continuous_eigenfunction_of_continuous_iteratedKernel hm.measurable hm.nonneg hm.bdd
      (by linarith) hf_int hf_eig'
      (fun y ↦ (continuous_iteratedKernel_succ H hL ha0 ha1 hε0 0).comp
        (continuous_id.prodMk continuous_const))
  obtain ⟨hf_mem, hv_ne, hv_eig⟩ :=
    regularKernelCLM_toLp_eigenfunction hμ_pos hreg hf_meas hfMin hf_b hf_eig'
  exact ⟨hp1, hp2, hp3, f, hf_mem, fMin, fMax, hf_cont, hfMin, hf_b, hf_eig', hv_ne, hv_eig⟩

end Papers.arxiv_2305_00246

end
