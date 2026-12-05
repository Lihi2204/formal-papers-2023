module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Haubold, Sven Beuchler, Joachim
   Schöberl, "High Order Biorthogonal Functions in \({H}\)(curl)", arXiv:2310.06986,
   https://arxiv.org/abs/2310.06986, DOI: https://doi.org/10.1137/23m1606794. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_06986.EuclideanL2

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Reference Elements and Duffy Coordinate Transformations

Develops the reference quadrilateral, triangle, and tetrahedron with convex-hull, compactness, and
almost-everywhere interior identities, together with 2D and 3D Duffy collapsed-coordinate
transformations and Fubini--Duffy integration formulas under standard Lean axioms.

## Main declarations

* Reference quadrilateral: `openRefQuad`, `refQuad`, `refQuad_eq_convexHull`,
  `openRefQuad_ae_eq_refQuad`, `integral_refQuad_eq_iterated`, `integral_refQuad_mul`.
* Reference triangle and planar Duffy transform: `openRefTriangle`, `refTriangle`,
  `refTriangle_eq_convexHull`, `openRefTriangle_ae_eq_refTriangle`, `duffyTri`,
  `integral_refTriangle_eq_duffy`, `integral_refTriangle_duffy_mul`.
* Reference tetrahedron and 3D Duffy transform: `openRefTetrahedron`, `refTetrahedron`,
  `refTetrahedron_eq_convexHull`, `openRefTetrahedron_ae_eq_refTetrahedron`, `duffyTet`,
  `integral_refTetrahedron_eq_duffy`, `integral_refTetrahedron_duffy_mul`.

## Source correspondence

* Master elements `square`, `triangle`, and `blacktriangle`: `main.tex` Section `sec:H1` (lines
  170--209).
* Collapsed Duffy coordinates and Jacobian weights: `main.tex` `Dual:cond` (lines 216--223) and
  Section `sec:Hcurl` (`Tab:DualTet`, line 676).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_06986

open MeasureTheory Set

/-! ### 3. Reference Elements and Duffy Coordinate Transformations -/

private lemma volume_hyperplane_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (w : E) (hw : w ≠ 0) (c : ℝ) : (volume : Measure E) {p : E | inner ℝ w p = c} = 0 := by
  let p₀ : E := (c / inner ℝ w w) • w
  have hw0 : inner ℝ w w ≠ 0 := inner_self_ne_zero.mpr hw
  have hp₀ : inner ℝ w p₀ = c := by
    simp only [p₀, inner_smul_right]; exact div_mul_cancel₀ c hw0
  let K : Submodule ℝ E := LinearMap.ker (InnerProductSpace.toDual ℝ E w).toLinearMap
  have hK_ne_top : K ≠ ⊤ := fun htop ↦
    hw0 (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : w ∈ K))
  have hpre : {p : E | inner ℝ w p = c} = (fun p ↦ p + -p₀) ⁻¹' (K : Set E) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, K, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply, ← sub_eq_add_neg,
      inner_sub_right, hp₀, sub_eq_zero]
  rw [hpre, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume K hK_ne_top

private lemma ae_eq_of_subset_of_diff_null {E : Type*} [MeasureSpace E] {U K : Set E}
    (hsub : U ⊆ K) (hU : MeasurableSet U) (hK_fin : volume K ≠ ⊤) (hnull : volume (K \ U) = 0) :
    U =ᵐ[volume] K := by
  refine ae_eq_of_subset_of_measure_ge hsub ?_ hU.nullMeasurableSet hK_fin
  have hunion : K = U ∪ (K \ U) := (union_sdiff_cancel hsub).symm
  calc volume K ≤ volume U + volume (K \ U) := by
        simpa [← hunion] using measure_union_le U (K \ U)
    _ = volume U := by rw [hnull, add_zero]

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ}
    (h : ∀ x ∈ Ioo (-1 : ℝ) 1, f x = g x) :
    (∫ x in (-1 : ℝ)..1, f x) = ∫ x in (-1 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_indicator_Icc_eq_duffy (g : ℝ → ℝ) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (∫ x in (-1 : ℝ)..1, (Icc (-c) c).indicator g x) = ∫ t in (-1 : ℝ)..1, c * g (t * c) := by
  have hsub : Icc (-c) c ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) hc1
  have hlhs : (∫ x in (-1 : ℝ)..1, (Icc (-c) c).indicator g x) = ∫ x in (-c)..c, g x := by
    rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioc_ae_eq_Icc,
      setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hsub,
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith)]
  have hrhs : (∫ t in (-1 : ℝ)..1, c * g (t * c)) = ∫ x in (-c)..c, g x := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right g hc0.ne',
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul, neg_one_mul, one_mul]
  exact hlhs.trans hrhs.symm

/-- Open reference quadrilateral `(-1, 1)^2` in `Vec2`. -/
@[expose] def openRefQuad : Set Vec2 := {p | p 0 ∈ Ioo (-1 : ℝ) 1 ∧ p 1 ∈ Ioo (-1 : ℝ) 1}

/-- Closed reference quadrilateral `[-1, 1]^2` in `Vec2`. -/
@[expose] def refQuad : Set Vec2 := {p | p 0 ∈ Icc (-1 : ℝ) 1 ∧ p 1 ∈ Icc (-1 : ℝ) 1}

/-- Membership characterization for `openRefQuad`. -/
@[simp] theorem mem_openRefQuad_iff {p : Vec2} :
    p ∈ openRefQuad ↔ p 0 ∈ Ioo (-1 : ℝ) 1 ∧ p 1 ∈ Ioo (-1 : ℝ) 1 := by rfl

/-- Membership characterization for `refQuad`. -/
@[simp] theorem mem_refQuad_iff {p : Vec2} :
    p ∈ refQuad ↔ p 0 ∈ Icc (-1 : ℝ) 1 ∧ p 1 ∈ Icc (-1 : ℝ) 1 := by rfl

/-- `openRefQuad` is an open subset of `Vec2`. -/
theorem isOpen_openRefQuad : IsOpen openRefQuad := by
  exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))

private lemma convex_refQuad : Convex ℝ refQuad := by
  intro p hp q hq a b ha hb hab
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hq.1.1, hq.1.2, hq.2.1, hq.2.2]

/-- `refQuad` is the convex hull of its four vertices `(\pm 1, \pm 1)`. -/
theorem refQuad_eq_convexHull :
    refQuad = convexHull ℝ {vec2 (-1) (-1), vec2 1 (-1), vec2 1 1, vec2 (-1) 1} := by
  refine subset_antisymm ?_ (convex_refQuad.convexHull_subset_iff.mpr ?_)
  · intro p hp
    let z : Fin 4 → Vec2 := ![vec2 (-1) (-1), vec2 1 (-1), vec2 1 1, vec2 (-1) 1]
    let w : Fin 4 → ℝ := ![(1 - p 0) / 2 * ((1 - p 1) / 2), (1 + p 0) / 2 * ((1 - p 1) / 2),
      (1 + p 0) / 2 * ((1 + p 1) / 2), (1 - p 0) / 2 * ((1 + p 1) / 2)]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> dsimp [w] <;>
        exact mul_nonneg (by linarith [hp.1.1, hp.1.2]) (by linarith [hp.2.1, hp.2.2])
    have hsum : ∑ i : Fin 4, w i = 1 := by simp [Fin.sum_univ_four, w]; ring
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        z i ∈ ({vec2 (-1) (-1), vec2 1 (-1), vec2 1 1, vec2 (-1) 1} : Set Vec2) := fun i _ ↦ by
      fin_cases i <;> simp [z]
    have hcm : Finset.univ.centerMass w z = p := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]
      refine ext_vec2 ?_ ?_ <;> simp [Fin.sum_univ_four, w, z] <;> ring
    exact hcm ▸ Finset.univ.centerMass_mem_convexHull hw0 (by linarith) hz
  · intro p hp; simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp

/-- `refQuad` is compact. -/
theorem isCompact_refQuad : IsCompact refQuad := by
  rw [refQuad_eq_convexHull]
  exact ({vec2 (-1) (-1), vec2 1 (-1), vec2 1 1, vec2 (-1) 1} :
    Set Vec2).toFinite.isCompact_convexHull (𝕜 := ℝ)

/-- `openRefQuad` is measurable. -/
theorem measurableSet_openRefQuad : MeasurableSet openRefQuad := isOpen_openRefQuad.measurableSet

/-- `refQuad` is measurable. -/
theorem measurableSet_refQuad : MeasurableSet refQuad := isCompact_refQuad.isClosed.measurableSet

/-- `openRefQuad` and `refQuad` agree almost everywhere under Lebesgue measure on `Vec2`. -/
theorem openRefQuad_ae_eq_refQuad : (openRefQuad : Set Vec2) =ᵐ[volume] refQuad := by
  refine ae_eq_of_subset_of_diff_null
    (fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
    measurableSet_openRefQuad isCompact_refQuad.measure_lt_top.ne ?_
  let H (a b c : ℝ) : Set Vec2 := {p | inner ℝ (vec2 a b) p = c}
  have hsub : refQuad \ openRefQuad ⊆ H 1 0 (-1) ∪ H 1 0 1 ∪ H 0 1 (-1) ∪ H 0 1 1 := by
    intro p ⟨hp, hnot⟩
    simp only [mem_openRefQuad_iff, mem_Ioo, not_and_or, not_lt] at hnot
    have hip (a b : ℝ) : inner ℝ (vec2 a b) p = a * p 0 + b * p 1 := by
      conv_lhs => rw [← vec2_eta p]; rw [inner_vec2]
    rcases hnot with (h | h) | (h | h)
    · exact Or.inl (Or.inl (Or.inl (by dsimp [H]; rw [hip]; linarith [hp.1.1])))
    · exact Or.inl (Or.inl (Or.inr (by dsimp [H]; rw [hip]; linarith [hp.1.2])))
    · exact Or.inl (Or.inr (by dsimp [H]; rw [hip]; linarith [hp.2.1]))
    · exact Or.inr (by dsimp [H]; rw [hip]; linarith [hp.2.2])
  have hv10 : vec2 1 0 ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_arg (fun v : Vec2 ↦ v 0) h)
  have hv01 : vec2 0 1 ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_arg (fun v : Vec2 ↦ v 1) h)
  exact measure_mono_null hsub (measure_union_null (measure_union_null
    (measure_union_null (volume_hyperplane_eq_zero _ hv10 _) (volume_hyperplane_eq_zero _ hv10 _))
    (volume_hyperplane_eq_zero _ hv01 _)) (volume_hyperplane_eq_zero _ hv01 _))

/-- Fubini reduction on `refQuad` to an iterated interval integral over `(-1, 1)`. -/
theorem integral_refQuad_eq_iterated {F : Vec2 → ℝ} (hF : IntegrableOn F refQuad) :
    ∫ p in refQuad, F p = ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, F (vec2 x y) := by
  let e : Vec2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : ∀ x y : ℝ, e.symm (x, y) = vec2 x y := fun x y ↦ ext_vec2 rfl rfl
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)).symm e
  have hpre : e.symm ⁻¹' refQuad = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; simp only [mem_preimage, mem_refQuad_iff, he, vec2_zero, vec2_one, mem_prod]
  have hint : IntegrableOn (fun q ↦ F (e.symm q))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (volume.prod volume) := by
    rw [← hpre]; exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F refQuad, hpre,
    setIntegral_prod _ hint, intervalIntegral.integral_of_le (by norm_num),
    setIntegral_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioc_ae_eq_Icc]
  exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by rw [he]

private lemma integral_refQuad_eq_iterated_swap {F : Vec2 → ℝ} (hF : IntegrableOn F refQuad) :
    ∫ p in refQuad, F p = ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, F (vec2 x y) := by
  let e : Vec2 ≃ᵐ ℝ × ℝ :=
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow).trans
      MeasurableEquiv.prodComm
  have he : ∀ y x : ℝ, e.symm (y, x) = vec2 x y := fun y x ↦ ext_vec2 rfl rfl
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)).trans
      ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩).symm e
  have hpre : e.symm ⁻¹' refQuad = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    ext ⟨y, x⟩; simp only [mem_preimage, mem_refQuad_iff, he, vec2_zero, vec2_one, mem_prod]
    exact and_comm
  have hint : IntegrableOn (fun q ↦ F (e.symm q))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (volume.prod volume) := by
    rw [← hpre]; exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F refQuad, hpre,
    setIntegral_prod _ hint, intervalIntegral.integral_of_le (by norm_num),
    setIntegral_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioc_ae_eq_Icc]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by rw [he]

/-- Tensor-product factorization of integrals on `refQuad` for continuous 1D factors. -/
theorem integral_refQuad_mul (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1) 1))
    (hg : ContinuousOn g (Icc (-1) 1)) :
    ∫ p in refQuad, f (p 0) * g (p 1) =
      (∫ x in (-1 : ℝ)..1, f x) * (∫ y in (-1 : ℝ)..1, g y) := by
  have hc0 : ContinuousOn (fun p : Vec2 ↦ p 0) refQuad :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).continuousOn
  have hc1 : ContinuousOn (fun p : Vec2 ↦ p 1) refQuad :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousOn
  have hcont : ContinuousOn (fun p : Vec2 ↦ f (p 0) * g (p 1)) refQuad :=
    (hf.comp hc0 fun _ hp ↦ hp.1).mul (hg.comp hc1 fun _ hp ↦ hp.2)
  rw [integral_refQuad_eq_iterated (hcont.integrableOn_compact isCompact_refQuad)]
  simp only [vec2_zero, vec2_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]

/-- First vertex `(-1, -1)` of `refTriangle`. -/
noncomputable def triV1 : Vec2 := vec2 (-1) (-1)

/-- Second vertex `(1, -1)` of `refTriangle`. -/
noncomputable def triV2 : Vec2 := vec2 1 (-1)

/-- Third vertex `(0, 1)` of `refTriangle`. -/
noncomputable def triV3 : Vec2 := vec2 0 1

/-- Open reference triangle with vertices `(-1, -1)`, `(1, -1)`, and `(0, 1)`. -/
@[expose] def openRefTriangle : Set Vec2 :=
  {p | -1 < p 1 ∧ p 1 < 1 ∧ -(1 - p 1) / 2 < p 0 ∧ p 0 < (1 - p 1) / 2}

/-- Closed reference triangle with vertices `(-1, -1)`, `(1, -1)`, and `(0, 1)`. -/
@[expose] def refTriangle : Set Vec2 :=
  {p | -1 ≤ p 1 ∧ p 1 ≤ 1 ∧ -(1 - p 1) / 2 ≤ p 0 ∧ p 0 ≤ (1 - p 1) / 2}

/-- Membership characterization for `openRefTriangle`. -/
@[simp] theorem mem_openRefTriangle_iff {p : Vec2} :
    p ∈ openRefTriangle ↔
      -1 < p 1 ∧ p 1 < 1 ∧ -(1 - p 1) / 2 < p 0 ∧ p 0 < (1 - p 1) / 2 := by rfl

/-- Membership characterization for `refTriangle`. -/
@[simp] theorem mem_refTriangle_iff {p : Vec2} :
    p ∈ refTriangle ↔
      -1 ≤ p 1 ∧ p 1 ≤ 1 ∧ -(1 - p 1) / 2 ≤ p 0 ∧ p 0 ≤ (1 - p 1) / 2 := by rfl

/-- `openRefTriangle` is an open subset of `Vec2`. -/
theorem isOpen_openRefTriangle : IsOpen openRefTriangle := by
  have hc0 : Continuous (fun p : Vec2 ↦ p 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun p : Vec2 ↦ p 1) := PiLp.continuous_apply 2 _ 1
  exact (isOpen_lt continuous_const hc1).inter <| (isOpen_lt hc1 continuous_const).inter <|
    (isOpen_lt ((continuous_const.sub hc1).neg.div_const 2) hc0).inter <|
    isOpen_lt hc0 ((continuous_const.sub hc1).div_const 2)

private lemma convex_refTriangle : Convex ℝ refTriangle := by
  intro p ⟨hp1, hp2, hp3, hp4⟩ q ⟨hq1, hq2, hq3, hq4⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith

/-- `refTriangle` equals the convex hull of `triV1`, `triV2`, and `triV3`. -/
theorem refTriangle_eq_convexHull : refTriangle = convexHull ℝ {triV1, triV2, triV3} := by
  refine subset_antisymm ?_ (convex_refTriangle.convexHull_subset_iff.mpr ?_)
  · intro p ⟨hp1, _, hp3, hp4⟩
    let z : Fin 3 → Vec2 := ![triV1, triV2, triV3]
    let w : Fin 3 → ℝ := ![(1 - 2 * p 0 - p 1) / 4, (1 + 2 * p 0 - p 1) / 4, (1 + p 1) / 2]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> dsimp [w] <;> linarith
    have hsum : ∑ i : Fin 3, w i = 1 := by simp [Fin.sum_univ_three, w]; ring
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        z i ∈ ({triV1, triV2, triV3} : Set Vec2) := fun i _ ↦ by fin_cases i <;> simp [z]
    have hcm : Finset.univ.centerMass w z = p := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]
      refine ext_vec2 ?_ ?_ <;> simp [Fin.sum_univ_three, w, z, triV1, triV2, triV3] <;> ring
    exact hcm ▸ Finset.univ.centerMass_mem_convexHull hw0 (by linarith) hz
  · intro p hp; simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> simp [triV1, triV2, triV3]

/-- `refTriangle` is compact. -/
theorem isCompact_refTriangle : IsCompact refTriangle := by
  rw [refTriangle_eq_convexHull]
  exact ({triV1, triV2, triV3} : Set Vec2).toFinite.isCompact_convexHull (𝕜 := ℝ)

/-- `openRefTriangle` is measurable. -/
theorem measurableSet_openRefTriangle : MeasurableSet openRefTriangle :=
  isOpen_openRefTriangle.measurableSet

/-- `refTriangle` is measurable. -/
theorem measurableSet_refTriangle : MeasurableSet refTriangle :=
  isCompact_refTriangle.isClosed.measurableSet

/-- `openRefTriangle` and `refTriangle` agree almost everywhere under Lebesgue measure. -/
theorem openRefTriangle_ae_eq_refTriangle :
    (openRefTriangle : Set Vec2) =ᵐ[volume] refTriangle := by
  refine ae_eq_of_subset_of_diff_null (fun p ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.le, h2.le, h3.le, h4.le⟩)
    measurableSet_openRefTriangle isCompact_refTriangle.measure_lt_top.ne ?_
  let H (a b c : ℝ) : Set Vec2 := {p | inner ℝ (vec2 a b) p = c}
  have hsub : refTriangle \ openRefTriangle ⊆
      H 0 1 (-1) ∪ H 0 1 1 ∪ H 2 (-1) (-1) ∪ H 2 1 1 := by
    intro p ⟨⟨hp1, hp2, hp3, hp4⟩, hnot⟩
    simp only [mem_openRefTriangle_iff, not_and_or, not_lt] at hnot
    have hip (a b : ℝ) : inner ℝ (vec2 a b) p = a * p 0 + b * p 1 := by
      conv_lhs => rw [← vec2_eta p]; rw [inner_vec2]
    rcases hnot with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (by dsimp [H]; rw [hip]; linarith)))
    · exact Or.inl (Or.inl (Or.inr (by dsimp [H]; rw [hip]; linarith)))
    · exact Or.inl (Or.inr (by dsimp [H]; rw [hip]; linarith))
    · exact Or.inr (by dsimp [H]; rw [hip]; linarith)
  have hnull (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : volume (H a b c) = 0 :=
    volume_hyperplane_eq_zero _ (fun hz ↦ h.elim
      (fun ha ↦ ha (by simpa using congr_arg (fun v : Vec2 ↦ v 0) hz))
      (fun hb ↦ hb (by simpa using congr_arg (fun v : Vec2 ↦ v 1) hz))) _
  exact measure_mono_null hsub (measure_union_null (measure_union_null (measure_union_null
    (hnull _ _ _ (Or.inr one_ne_zero)) (hnull _ _ _ (Or.inr one_ne_zero)))
    (hnull _ _ _ (Or.inl two_ne_zero))) (hnull _ _ _ (Or.inl two_ne_zero)))

/-- Planar Duffy collapsed-coordinate map `(\eta, y) \mapsto (\eta (1 - y) / 2, y)`. -/
@[expose] noncomputable def duffyTri (η y : ℝ) : Vec2 := vec2 (η * ((1 - y) / 2)) y

/-- First coordinate of `duffyTri`. -/
@[simp] theorem duffyTri_zero (η y : ℝ) : duffyTri η y 0 = η * ((1 - y) / 2) := by rfl

/-- Second coordinate of `duffyTri`. -/
@[simp] theorem duffyTri_one (η y : ℝ) : duffyTri η y 1 = y := by rfl

/-- `duffyTri` maps `(-1, 1) \times (-1, 1)` into `openRefTriangle`. -/
theorem duffyTri_mem_openRefTriangle {η y : ℝ} (hη : η ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) 1) : duffyTri η y ∈ openRefTriangle := by
  refine ⟨hy.1, hy.2, ?_, ?_⟩ <;> simp only [duffyTri_zero, duffyTri_one] <;>
    nlinarith [hη.1, hη.2, hy.2]

/-- `duffyTri` maps `[-1, 1] \times [-1, 1]` into `refTriangle`. -/
theorem duffyTri_mem_refTriangle {η y : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) : duffyTri η y ∈ refTriangle := by
  refine ⟨hy.1, hy.2, ?_, ?_⟩ <;> simp only [duffyTri_zero, duffyTri_one] <;>
    nlinarith [hη.1, hη.2, hy.2]

/-- Collapsed inverse-coordinate identity `2 x / (1 - y) = \eta` on `duffyTri \eta y`. -/
theorem two_mul_duffyTri_div {η y : ℝ} (hy : y ≠ 1) :
    2 * duffyTri η y 0 / (1 - duffyTri η y 1) = η := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  simp only [duffyTri_zero, duffyTri_one]; field_simp

/-- Fubini--Duffy integration formula over `refTriangle`. -/
theorem integral_refTriangle_eq_duffy {F : Vec2 → ℝ} (hF : IntegrableOn F refTriangle) :
    ∫ p in refTriangle, F p =
      ∫ y in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, ((1 - y) / 2) * F (duffyTri η y) := by
  have hsub : refTriangle ⊆ refQuad := fun p ⟨h1, h2, h3, h4⟩ ↦
    ⟨⟨by linarith, by linarith⟩, ⟨h1, h2⟩⟩
  have hind : IntegrableOn (refTriangle.indicator F) refQuad := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_refTriangle]
    simpa only [IntegrableOn, Measure.restrict_restrict measurableSet_refTriangle,
      inter_eq_self_of_subset_left hsub] using hF
  have hind_eq : ∫ p in refTriangle, F p = ∫ p in refQuad, refTriangle.indicator F p := by
    rw [setIntegral_indicator measurableSet_refTriangle, inter_eq_self_of_subset_right hsub]
  rw [hind_eq, integral_refQuad_eq_iterated_swap hind]
  refine intervalIntegral_congr_Ioo fun y hy ↦ ?_
  let c : ℝ := (1 - y) / 2
  have hc0 : 0 < c := by dsimp [c]; linarith [hy.2]
  have hc1 : c ≤ 1 := by dsimp [c]; linarith [hy.1]
  have hslice : (fun x ↦ refTriangle.indicator F (vec2 x y)) =
      (Icc (-c) c).indicator (fun x ↦ F (vec2 x y)) := by
    ext x
    have hmem : vec2 x y ∈ refTriangle ↔ x ∈ Icc (-c) c := by
      simp only [mem_refTriangle_iff, vec2_zero, vec2_one, mem_Icc, c]
      exact ⟨fun ⟨_, _, h3, h4⟩ ↦ ⟨by linarith, h4⟩,
        fun ⟨h1, h2⟩ ↦ ⟨hy.1.le, hy.2.le, by linarith, h2⟩⟩
    by_cases hx : x ∈ Icc (-c) c
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
  rw [hslice, intervalIntegral_indicator_Icc_eq_duffy _ hc0 hc1]; rfl

/-- Multiplicative Fubini--Duffy factorization on `refTriangle` when `F \circ \mathrm{duffyTri}`
splits as `f(\eta) g(y)` on `(-1, 1)^2`. -/
theorem integral_refTriangle_duffy_mul {F : Vec2 → ℝ} (hF : ContinuousOn F refTriangle)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (heq : ∀ η ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1, F (duffyTri η y) = f η * g y) :
    ∫ p in refTriangle, F p =
      (∫ η in (-1 : ℝ)..1, f η) * (∫ y in (-1 : ℝ)..1, ((1 - y) / 2) * g y) := by
  let g' (y : ℝ) : ℝ := ((1 - y) / 2) * g y
  have hg' : ContinuousOn g' (Icc (-1) 1) :=
    ((continuousOn_const.sub continuousOn_id).div_const 2).mul hg
  have hc0 : ContinuousOn (fun p : Vec2 ↦ p 0) refQuad :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).continuousOn
  have hc1 : ContinuousOn (fun p : Vec2 ↦ p 1) refQuad :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousOn
  have hprod : ContinuousOn (fun p : Vec2 ↦ f (p 0) * g' (p 1)) refQuad :=
    (hf.comp hc0 fun _ hp ↦ hp.1).mul (hg'.comp hc1 fun _ hp ↦ hp.2)
  rw [← integral_refQuad_mul f g' hf hg',
    integral_refQuad_eq_iterated_swap (hprod.integrableOn_compact isCompact_refQuad),
    integral_refTriangle_eq_duffy (hF.integrableOn_compact isCompact_refTriangle)]
  refine intervalIntegral_congr_Ioo fun y hy ↦ intervalIntegral_congr_Ioo fun η hη ↦ ?_
  simp only [vec2_zero, vec2_one, heq η hη y hy, g']; ring

/-- First vertex `(-1, -1, -1)` of `refTetrahedron`. -/
noncomputable def tetV1 : Vec3 := vec3 (-1) (-1) (-1)

/-- Second vertex `(1, -1, -1)` of `refTetrahedron`. -/
noncomputable def tetV2 : Vec3 := vec3 1 (-1) (-1)

/-- Third vertex `(0, 1, -1)` of `refTetrahedron`. -/
noncomputable def tetV3 : Vec3 := vec3 0 1 (-1)

/-- Fourth vertex `(0, 0, 1)` of `refTetrahedron`. -/
noncomputable def tetV4 : Vec3 := vec3 0 0 1

/-- Open reference tetrahedron with vertices `(-1, -1, -1)`, `(1, -1, -1)`, `(0, 1, -1)`, and
`(0, 0, 1)`. -/
@[expose] def openRefTetrahedron : Set Vec3 :=
  {p | -1 < p 2 ∧ p 2 < 1 ∧ -(1 - p 2) / 2 < p 1 ∧ p 1 < (1 - p 2) / 2 ∧
    -(1 - 2 * p 1 - p 2) / 4 < p 0 ∧ p 0 < (1 - 2 * p 1 - p 2) / 4}

/-- Closed reference tetrahedron with vertices `(-1, -1, -1)`, `(1, -1, -1)`, `(0, 1, -1)`, and
`(0, 0, 1)`. -/
@[expose] def refTetrahedron : Set Vec3 :=
  {p | -1 ≤ p 2 ∧ p 2 ≤ 1 ∧ -(1 - p 2) / 2 ≤ p 1 ∧ p 1 ≤ (1 - p 2) / 2 ∧
    -(1 - 2 * p 1 - p 2) / 4 ≤ p 0 ∧ p 0 ≤ (1 - 2 * p 1 - p 2) / 4}

/-- Membership characterization for `openRefTetrahedron`. -/
@[simp] theorem mem_openRefTetrahedron_iff {p : Vec3} :
    p ∈ openRefTetrahedron ↔
      -1 < p 2 ∧ p 2 < 1 ∧ -(1 - p 2) / 2 < p 1 ∧ p 1 < (1 - p 2) / 2 ∧
        -(1 - 2 * p 1 - p 2) / 4 < p 0 ∧ p 0 < (1 - 2 * p 1 - p 2) / 4 := by rfl

/-- Membership characterization for `refTetrahedron`. -/
@[simp] theorem mem_refTetrahedron_iff {p : Vec3} :
    p ∈ refTetrahedron ↔
      -1 ≤ p 2 ∧ p 2 ≤ 1 ∧ -(1 - p 2) / 2 ≤ p 1 ∧ p 1 ≤ (1 - p 2) / 2 ∧
        -(1 - 2 * p 1 - p 2) / 4 ≤ p 0 ∧ p 0 ≤ (1 - 2 * p 1 - p 2) / 4 := by rfl

/-- `openRefTetrahedron` is an open subset of `Vec3`. -/
theorem isOpen_openRefTetrahedron : IsOpen openRefTetrahedron := by
  have hc0 : Continuous (fun p : Vec3 ↦ p 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun p : Vec3 ↦ p 1) := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous (fun p : Vec3 ↦ p 2) := PiLp.continuous_apply 2 _ 2
  have hw : Continuous (fun p : Vec3 ↦ 1 - 2 * p 1 - p 2) :=
    (continuous_const.sub (continuous_const.mul hc1)).sub hc2
  exact (isOpen_lt continuous_const hc2).inter <| (isOpen_lt hc2 continuous_const).inter <|
    (isOpen_lt ((continuous_const.sub hc2).neg.div_const 2) hc1).inter <|
    (isOpen_lt hc1 ((continuous_const.sub hc2).div_const 2)).inter <|
    (isOpen_lt (hw.neg.div_const 4) hc0).inter <| isOpen_lt hc0 (hw.div_const 4)

private lemma convex_refTetrahedron : Convex ℝ refTetrahedron := by
  intro p ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ q ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith

/-- `refTetrahedron` equals the convex hull of `tetV1`, `tetV2`, `tetV3`, and `tetV4`. -/
theorem refTetrahedron_eq_convexHull :
    refTetrahedron = convexHull ℝ {tetV1, tetV2, tetV3, tetV4} := by
  refine subset_antisymm ?_ (convex_refTetrahedron.convexHull_subset_iff.mpr ?_)
  · intro p ⟨hp1, _, hp3, _, hp5, hp6⟩
    let z : Fin 4 → Vec3 := ![tetV1, tetV2, tetV3, tetV4]
    let w : Fin 4 → ℝ := ![(1 - 4 * p 0 - 2 * p 1 - p 2) / 8,
      (1 + 4 * p 0 - 2 * p 1 - p 2) / 8, (1 + 2 * p 1 - p 2) / 4, (1 + p 2) / 2]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> dsimp [w] <;> linarith
    have hsum : ∑ i : Fin 4, w i = 1 := by simp [Fin.sum_univ_four, w]; ring
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        z i ∈ ({tetV1, tetV2, tetV3, tetV4} : Set Vec3) := fun i _ ↦ by fin_cases i <;> simp [z]
    have hcm : Finset.univ.centerMass w z = p := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]
      refine ext_vec3 ?_ ?_ ?_ <;>
        simp [Fin.sum_univ_four, w, z, tetV1, tetV2, tetV3, tetV4] <;> ring
    exact hcm ▸ Finset.univ.centerMass_mem_convexHull hw0 (by linarith) hz
  · intro p hp; simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [tetV1, tetV2, tetV3, tetV4] <;> norm_num

/-- `refTetrahedron` is compact. -/
theorem isCompact_refTetrahedron : IsCompact refTetrahedron := by
  rw [refTetrahedron_eq_convexHull]
  exact ({tetV1, tetV2, tetV3, tetV4} : Set Vec3).toFinite.isCompact_convexHull (𝕜 := ℝ)

/-- `openRefTetrahedron` is measurable. -/
theorem measurableSet_openRefTetrahedron : MeasurableSet openRefTetrahedron :=
  isOpen_openRefTetrahedron.measurableSet

/-- `refTetrahedron` is measurable. -/
theorem measurableSet_refTetrahedron : MeasurableSet refTetrahedron :=
  isCompact_refTetrahedron.isClosed.measurableSet

/-- `openRefTetrahedron` and `refTetrahedron` agree almost everywhere under Lebesgue measure. -/
theorem openRefTetrahedron_ae_eq_refTetrahedron :
    (openRefTetrahedron : Set Vec3) =ᵐ[volume] refTetrahedron := by
  refine ae_eq_of_subset_of_diff_null
    (fun p ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le⟩)
    measurableSet_openRefTetrahedron isCompact_refTetrahedron.measure_lt_top.ne ?_
  let H (a b d c : ℝ) : Set Vec3 := {p | inner ℝ (vec3 a b d) p = c}
  have hsub : refTetrahedron \ openRefTetrahedron ⊆
      H 0 0 1 (-1) ∪ H 0 0 1 1 ∪ H 0 2 (-1) (-1) ∪ H 0 2 1 1 ∪
        H 4 (-2) (-1) (-1) ∪ H 4 2 1 1 := by
    intro p ⟨⟨hp1, hp2, hp3, hp4, hp5, hp6⟩, hnot⟩
    simp only [mem_openRefTetrahedron_iff, not_and_or, not_lt] at hnot
    have hip (a b d : ℝ) : inner ℝ (vec3 a b d) p = a * p 0 + b * p 1 + d * p 2 := by
      conv_lhs => rw [← vec3_eta p]; rw [inner_vec3]
    rcases hnot with h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by dsimp [H]; rw [hip]; linarith)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by dsimp [H]; rw [hip]; linarith)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (by dsimp [H]; rw [hip]; linarith))))
    · exact Or.inl (Or.inl (Or.inr (by dsimp [H]; rw [hip]; linarith)))
    · exact Or.inl (Or.inr (by dsimp [H]; rw [hip]; linarith))
    · exact Or.inr (by dsimp [H]; rw [hip]; linarith)
  have hnull (a b d c : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) : volume (H a b d c) = 0 :=
    volume_hyperplane_eq_zero _ (fun hz ↦ by
      rcases h with ha | hb | hd
      · exact ha (by simpa using congr_arg (fun v : Vec3 ↦ v 0) hz)
      · exact hb (by simpa using congr_arg (fun v : Vec3 ↦ v 1) hz)
      · exact hd (by simpa using congr_arg (fun v : Vec3 ↦ v 2) hz)) _
  exact measure_mono_null hsub (measure_union_null (measure_union_null (measure_union_null
    (measure_union_null (measure_union_null
      (hnull _ _ _ _ (Or.inr (Or.inr one_ne_zero))) (hnull _ _ _ _ (Or.inr (Or.inr one_ne_zero))))
      (hnull _ _ _ _ (Or.inr (Or.inl two_ne_zero)))) (hnull _ _ _ _ (Or.inr (Or.inl two_ne_zero))))
      (hnull _ _ _ _ (Or.inl (by norm_num)))) (hnull _ _ _ _ (Or.inl (by norm_num))))

/-- Three-dimensional Duffy collapsed-coordinate map
`(\eta, \chi, z) \mapsto (\eta \frac{1-\chi}{2} \frac{1-z}{2}, \chi \frac{1-z}{2}, z)`. -/
@[expose] noncomputable def duffyTet (η χ z : ℝ) : Vec3 :=
  vec3 (η * ((1 - χ) / 2) * ((1 - z) / 2)) (χ * ((1 - z) / 2)) z

/-- First coordinate of `duffyTet`. -/
@[simp] theorem duffyTet_zero (η χ z : ℝ) :
    duffyTet η χ z 0 = η * ((1 - χ) / 2) * ((1 - z) / 2) := by rfl

/-- Second coordinate of `duffyTet`. -/
@[simp] theorem duffyTet_one (η χ z : ℝ) : duffyTet η χ z 1 = χ * ((1 - z) / 2) := by rfl

/-- Third coordinate of `duffyTet`. -/
@[simp] theorem duffyTet_two (η χ z : ℝ) : duffyTet η χ z 2 = z := by rfl

/-- Algebraic factorization of `(1 - 2 y - z) / 4` along `duffyTet`. -/
theorem one_sub_two_duffyTet_sub_eq (η χ z : ℝ) :
    (1 - 2 * duffyTet η χ z 1 - duffyTet η χ z 2) / 4 = ((1 - χ) / 2) * ((1 - z) / 2) := by
  simp only [duffyTet_one, duffyTet_two]; ring

/-- `duffyTet` maps `(-1, 1)^3` into `openRefTetrahedron`. -/
theorem duffyTet_mem_openRefTetrahedron {η χ z : ℝ} (hη : η ∈ Ioo (-1 : ℝ) 1)
    (hχ : χ ∈ Ioo (-1 : ℝ) 1) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    duffyTet η χ z ∈ openRefTetrahedron := by
  have hw : 0 < ((1 - χ) / 2) * ((1 - z) / 2) :=
    mul_pos (by linarith [hχ.2]) (by linarith [hz.2])
  rw [mem_openRefTetrahedron_iff, neg_div, one_sub_two_duffyTet_sub_eq]
  refine ⟨hz.1, hz.2, ?_, ?_, ?_, ?_⟩ <;> simp only [duffyTet_zero, duffyTet_one, duffyTet_two]
  · nlinarith [hχ.1, hz.2]
  · nlinarith [hχ.2, hz.2]
  · nlinarith [hη.1, hw]
  · nlinarith [hη.2, hw]

/-- `duffyTet` maps `[-1, 1]^3` into `refTetrahedron`. -/
theorem duffyTet_mem_refTetrahedron {η χ z : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1)
    (hχ : χ ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    duffyTet η χ z ∈ refTetrahedron := by
  have hw : 0 ≤ ((1 - χ) / 2) * ((1 - z) / 2) :=
    mul_nonneg (by linarith [hχ.2]) (by linarith [hz.2])
  rw [mem_refTetrahedron_iff, neg_div, one_sub_two_duffyTet_sub_eq]
  refine ⟨hz.1, hz.2, ?_, ?_, ?_, ?_⟩ <;> simp only [duffyTet_zero, duffyTet_one, duffyTet_two]
  · nlinarith [hχ.1, hz.2]
  · nlinarith [hχ.2, hz.2]
  · nlinarith [hη.1, hw]
  · nlinarith [hη.2, hw]

/-- Collapsed inverse-coordinate identity `4 x / (1 - 2 y - z) = \eta` on `duffyTet \eta \chi z`. -/
theorem four_mul_duffyTet_div {η χ z : ℝ} (hχ : χ ≠ 1) (hz : z ≠ 1) :
    4 * duffyTet η χ z 0 / (1 - 2 * duffyTet η χ z 1 - duffyTet η χ z 2) = η := by
  have h1χ : 1 - χ ≠ 0 := sub_ne_zero.mpr hχ.symm
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hden : 1 - 2 * duffyTet η χ z 1 - duffyTet η χ z 2 = (1 - χ) * (1 - z) := by
    simp only [duffyTet_one, duffyTet_two]; ring
  rw [hden, duffyTet_zero]; field_simp; ring

/-- Collapsed inverse-coordinate identity `2 y / (1 - z) = \chi` on `duffyTet \eta \chi z`. -/
theorem two_mul_duffyTet_div {η χ z : ℝ} (hz : z ≠ 1) :
    2 * duffyTet η χ z 1 / (1 - duffyTet η χ z 2) = χ := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  simp only [duffyTet_one, duffyTet_two]; field_simp

private def refCube : Set Vec3 :=
  {p | p 0 ∈ Icc (-1 : ℝ) 1 ∧ p 1 ∈ Icc (-1 : ℝ) 1 ∧ p 2 ∈ Icc (-1 : ℝ) 1}

private lemma integral_refCube_eq_iterated_zyx {G : Vec3 → ℝ} (hG : IntegrableOn G refCube) :
    ∫ p in refCube, G p =
      ∫ z in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, G (vec3 x y z) := by
  let e0 : Vec3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e1 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow.trans MeasurableEquiv.prodComm
  let e : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) := e0.trans (e1.trans ((MeasurableEquiv.refl ℝ).prodCongr e2))
  have he : ∀ z y x : ℝ, e.symm (z, (y, x)) = vec3 x y z := fun z y x ↦ ext_vec3 rfl rfl rfl
  have hmp2 : MeasurePreserving e2 volume (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).trans ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩
  have hmp : MeasurePreserving e.symm (volume.prod (volume.prod volume)) volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans <|
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans
        ((MeasurePreserving.id volume).prod hmp2)).symm e
  let I : Set ℝ := Icc (-1 : ℝ) 1
  have hpre : e.symm ⁻¹' refCube = I ×ˢ (I ×ˢ I) := by
    ext ⟨z, ⟨y, x⟩⟩
    simp only [mem_preimage, refCube, mem_ofPred_eq, he, vec3_zero, vec3_one, vec3_two, mem_prod, I]
    tauto
  have hint : IntegrableOn (fun q ↦ G (e.symm q)) (I ×ˢ (I ×ˢ I))
      (volume.prod (volume.prod volume)) := by
    rw [← hpre]; exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hG
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding G refCube, hpre,
    setIntegral_prod _ hint, intervalIntegral.integral_of_le (by norm_num),
    setIntegral_congr_set Ioc_ae_eq_Icc]
  have hint_prod : Integrable (fun q ↦ G (e.symm q))
      ((volume.restrict I).prod ((volume.prod volume).restrict (I ×ˢ I))) := by
    rwa [Measure.prod_restrict]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [ae_imp_of_ae_restrict
    ((integrable_prod_iff hint_prod.aestronglyMeasurable).mp hint_prod).1] with z hz hzI
  have hz' : IntegrableOn (fun p ↦ G (e.symm (z, p))) (I ×ˢ I) (volume.prod volume) := hz hzI
  rw [setIntegral_prod _ hz', intervalIntegral.integral_of_le (by norm_num),
    setIntegral_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioc_ae_eq_Icc]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by rw [he]

/-- Fubini--Duffy integration formula over `refTetrahedron`. -/
theorem integral_refTetrahedron_eq_duffy {F : Vec3 → ℝ} (hF : IntegrableOn F refTetrahedron) :
    ∫ p in refTetrahedron, F p =
      ∫ z in (-1 : ℝ)..1, ∫ χ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
        ((1 - χ) / 2) * ((1 - z) / 2) ^ 2 * F (duffyTet η χ z) := by
  have hsub : refTetrahedron ⊆ refCube := fun p ⟨h1, h2, h3, h4, h5, h6⟩ ↦
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨h1, h2⟩⟩
  have hind : IntegrableOn (refTetrahedron.indicator F) refCube := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_refTetrahedron]
    simpa only [IntegrableOn, Measure.restrict_restrict measurableSet_refTetrahedron,
      inter_eq_self_of_subset_left hsub] using hF
  have hind_eq : ∫ p in refTetrahedron, F p = ∫ p in refCube, refTetrahedron.indicator F p := by
    rw [setIntegral_indicator measurableSet_refTetrahedron, inter_eq_self_of_subset_right hsub]
  rw [hind_eq, integral_refCube_eq_iterated_zyx hind]
  refine intervalIntegral_congr_Ioo fun z hz ↦ ?_
  let cz : ℝ := (1 - z) / 2
  have hcz0 : 0 < cz := by dsimp [cz]; linarith [hz.2]
  have hcz1 : cz ≤ 1 := by dsimp [cz]; linarith [hz.1]
  let g (y : ℝ) : ℝ :=
    ∫ η in (-1 : ℝ)..1, ((1 - 2 * y - z) / 4) * F (vec3 (η * ((1 - 2 * y - z) / 4)) y z)
  have hnull_pair : (volume : Measure ℝ) ({-cz, cz} : Set ℝ) = 0 :=
    (Set.toFinite ({-cz, cz} : Set ℝ)).measure_zero volume
  have hy_ae : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ uIoc (-1 : ℝ) 1 →
      (∫ x in (-1 : ℝ)..1, refTetrahedron.indicator F (vec3 x y z)) =
        (Icc (-cz) cz).indicator g y := by
    filter_upwards [compl_mem_ae_iff.mpr hnull_pair] with y hy_ne _
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy_ne
    by_cases hy_mem : y ∈ Icc (-cz) cz
    · have hy_open : -cz < y ∧ y < cz :=
        ⟨lt_of_le_of_ne hy_mem.1 (Ne.symm hy_ne.1), lt_of_le_of_ne hy_mem.2 hy_ne.2⟩
      let cx : ℝ := (1 - 2 * y - z) / 4
      have hcx0 : 0 < cx := by dsimp [cx, cz] at hy_open ⊢; linarith
      have hcx1 : cx ≤ 1 := by dsimp [cx, cz] at hy_open ⊢; linarith [hz.1]
      have hslice : (fun x ↦ refTetrahedron.indicator F (vec3 x y z)) =
          (Icc (-cx) cx).indicator (fun x ↦ F (vec3 x y z)) := by
        ext x
        have hmem : vec3 x y z ∈ refTetrahedron ↔ x ∈ Icc (-cx) cx := by
          simp only [mem_refTetrahedron_iff, vec3_zero, vec3_one, vec3_two, mem_Icc, cx]
          exact ⟨fun ⟨_, _, _, _, h5, h6⟩ ↦ ⟨by linarith, h6⟩, fun ⟨h1, h2⟩ ↦
            ⟨hz.1.le, hz.2.le, by dsimp [cz] at hy_mem; linarith [hy_mem.1],
              by dsimp [cz] at hy_mem; linarith [hy_mem.2], by linarith, h2⟩⟩
        by_cases hx : x ∈ Icc (-cx) cx
        · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
        · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
      rw [hslice, intervalIntegral_indicator_Icc_eq_duffy _ hcx0 hcx1, indicator_of_mem hy_mem]
    · have hzero : ∀ x : ℝ, refTetrahedron.indicator F (vec3 x y z) = 0 := fun x ↦
        indicator_of_notMem (a := vec3 x y z) (fun hm : vec3 x y z ∈ refTetrahedron ↦ by
          simp only [mem_refTetrahedron_iff, vec3_one, vec3_two] at hm
          exact hy_mem ⟨by dsimp [cz]; linarith [hm.2.2.1],
            by dsimp [cz]; linarith [hm.2.2.2.1]⟩) F
      simp_rw [hzero]; rw [intervalIntegral.integral_zero, indicator_of_notMem hy_mem]
  rw [intervalIntegral.integral_congr_ae hy_ae, intervalIntegral_indicator_Icc_eq_duffy g hcz0 hcz1]
  refine intervalIntegral.integral_congr fun χ _ ↦ ?_
  dsimp only [g]; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  have hcx_eq : (1 - 2 * (χ * cz) - z) / 4 = ((1 - χ) / 2) * cz := by dsimp [cz]; ring
  have hv_eq : vec3 (η * (((1 - χ) / 2) * cz)) (χ * cz) z = duffyTet η χ z := by
    dsimp [duffyTet, cz]; rw [mul_assoc]
  rw [hcx_eq, hv_eq]; dsimp [cz]; ring

/-- Multiplicative Fubini--Duffy factorization on `refTetrahedron` when `F \circ \mathrm{duffyTet}`
splits as `f(\eta) g(\chi) h(z)` on `(-1, 1)^3`. -/
theorem integral_refTetrahedron_duffy_mul {F : Vec3 → ℝ} (hF : ContinuousOn F refTetrahedron)
    {f g h : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hh : ContinuousOn h (Icc (-1) 1))
    (heq : ∀ η ∈ Ioo (-1 : ℝ) 1, ∀ χ ∈ Ioo (-1 : ℝ) 1, ∀ z ∈ Ioo (-1 : ℝ) 1,
      F (duffyTet η χ z) = f η * g χ * h z) :
    ∫ p in refTetrahedron, F p =
      (∫ η in (-1 : ℝ)..1, f η) * (∫ χ in (-1 : ℝ)..1, ((1 - χ) / 2) * g χ) *
        (∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ 2 * h z) := by
  let g' (χ : ℝ) : ℝ := ((1 - χ) / 2) * g χ
  let h' (z : ℝ) : ℝ := ((1 - z) / 2) ^ 2 * h z
  have hg' : ContinuousOn g' (Icc (-1) 1) :=
    ((continuousOn_const.sub continuousOn_id).div_const 2).mul hg
  have hh' : ContinuousOn h' (Icc (-1) 1) :=
    (((continuousOn_const.sub continuousOn_id).div_const 2).pow 2).mul hh
  have hcube_compact : IsCompact refCube := by
    have heq_cube : refCube = (fun q : ℝ × ℝ × ℝ ↦ vec3 q.1 q.2.1 q.2.2) ''
        (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
      ext p; exact ⟨fun hp ↦ ⟨(p 0, p 1, p 2), ⟨hp.1, hp.2.1, hp.2.2⟩, vec3_eta p⟩,
        fun ⟨⟨_, _, _⟩, hq, hp⟩ ↦ hp ▸ ⟨hq.1, hq.2.1, hq.2.2⟩⟩
    rw [heq_cube]; exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
      continuous_vec3
  have hc (i : Fin 3) : ContinuousOn (fun p : Vec3 ↦ p i) refCube :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).continuousOn
  have hprod : ContinuousOn (fun p : Vec3 ↦ f (p 0) * g' (p 1) * h' (p 2)) refCube :=
    ((hf.comp (hc 0) fun _ hp ↦ hp.1).mul (hg'.comp (hc 1) fun _ hp ↦ hp.2.1)).mul
      (hh'.comp (hc 2) fun _ hp ↦ hp.2.2)
  have hcube_int : IntegrableOn (fun p : Vec3 ↦ f (p 0) * g' (p 1) * h' (p 2)) refCube volume :=
    hprod.integrableOn_compact hcube_compact
  have hcube_mul : ∫ p in refCube, f (p 0) * g' (p 1) * h' (p 2) =
      (∫ η in (-1 : ℝ)..1, f η) * (∫ χ in (-1 : ℝ)..1, g' χ) * (∫ z in (-1 : ℝ)..1, h' z) := by
    rw [integral_refCube_eq_iterated_zyx hcube_int]
    simp only [vec3_zero, vec3_one, vec3_two, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul]
  rw [← hcube_mul, integral_refCube_eq_iterated_zyx hcube_int,
    integral_refTetrahedron_eq_duffy (hF.integrableOn_compact isCompact_refTetrahedron)]
  refine intervalIntegral_congr_Ioo fun z hz ↦ intervalIntegral_congr_Ioo fun χ hχ ↦
    intervalIntegral_congr_Ioo fun η hη ↦ ?_
  simp only [vec3_zero, vec3_one, vec3_two, heq η hη χ hχ z hz, g', h']; ring


end Papers.arxiv_2310_06986
