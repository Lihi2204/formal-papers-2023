module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivana Pultarova, "Generalized spectrum of
   second order differential operators: 3D problems", arXiv:2306.10604,
   https://arxiv.org/abs/2306.10604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10604.OperatorSetup

import PaperLib.Analysis.InnerProductSpace.NumericalRange
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology

/-!
# Spectral Upper Bound for Preconditioned Second-Order Differential Operators

This module formalizes Lemma 2.5 (`\label{lem25}`) of Ivana Pultarova,
*Generalized spectrum of second order differential operators: 3D problems* (`arXiv:2306.10604`).

Given a bounded open domain `Ω ⊆ ℝ³` (`EuclideanSpace ℝ (Fin 3)`) and a measurable, essentially
bounded diagonal conductivity `K(x) = diag(κ 0 x, κ 1 x, κ 2 x)` whose diagonal entries `κ i`
are continuous on `closure Ω`, the complex spectrum `sp(ℒ⁻¹ 𝒜)` of the preconditioned operator
`preconditionedOpC Ω hΩ hκ` is contained in the convex hull of the union of the images
`⋃ i : Fin 3, κ i '' closure Ω` (embedded into `ℂ` via `algebraMap ℝ ℂ`).

## Main declarations

* `Papers.«arxiv-2306.10604».spectrum_subset_convexHull_image_closure`: spectral upper bound
  `sp(ℒ⁻¹ 𝒜) ⊆ Conv(⋃_{i=1}^3 κ_i(closure Ω))` (Lemma 2.5).

## Source correspondence

* `main.tex` lines 377–394 (`Lemma~\ref{lem25}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10604

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

private theorem subsingleton_h01_of_eq_empty {Ω : Opens Euclid3}
    (hempty : (Ω : Set Euclid3) = ∅) : Subsingleton (H01 Ω) := by
  refine ⟨fun u v ↦ H01.ext (Subtype.ext (TauCeti.W1p.ext_value (Lp.ext ?_)))⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [hempty] at hx
  exact False.elim hx

/-- The Sobolev space `H₀¹(Ω)` equipped with the `ℒ`-energy inner product
`⟪u, v⟫_ℒ = ∫_Ω ∇u · ∇v`. -/
@[ext]
private structure EnergyH01 (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) where
  /-- Underlying `H₀¹(Ω)` element. -/
  toH01 : H01 Ω

private instance {Ω : Opens Euclid3} {hΩ : Bornology.IsBounded (Ω : Set Euclid3)} :
    AddCommGroup (EnergyH01 Ω hΩ) where
  add u v := ⟨u.toH01 + v.toH01⟩
  add_assoc u v w := EnergyH01.ext (add_assoc u.toH01 v.toH01 w.toH01)
  zero := ⟨0⟩
  zero_add u := EnergyH01.ext (zero_add u.toH01)
  add_zero u := EnergyH01.ext (add_zero u.toH01)
  nsmul n u := ⟨n • u.toH01⟩
  nsmul_zero u := EnergyH01.ext (zero_nsmul u.toH01)
  nsmul_succ n u := EnergyH01.ext (succ_nsmul u.toH01 n)
  neg u := ⟨-u.toH01⟩
  sub u v := ⟨u.toH01 - v.toH01⟩
  sub_eq_add_neg u v := EnergyH01.ext (sub_eq_add_neg u.toH01 v.toH01)
  zsmul n u := ⟨n • u.toH01⟩
  zsmul_zero' u := EnergyH01.ext (zero_zsmul u.toH01)
  zsmul_succ' n u := EnergyH01.ext (SubNegMonoid.zsmul_succ' n u.toH01)
  zsmul_neg' n u := EnergyH01.ext (SubNegMonoid.zsmul_neg' n u.toH01)
  neg_add_cancel u := EnergyH01.ext (neg_add_cancel u.toH01)
  add_comm u v := EnergyH01.ext (add_comm u.toH01 v.toH01)

private instance {Ω : Opens Euclid3} {hΩ : Bornology.IsBounded (Ω : Set Euclid3)} :
    Module ℝ (EnergyH01 Ω hΩ) where
  smul c u := ⟨c • u.toH01⟩
  one_smul u := EnergyH01.ext (one_smul ℝ u.toH01)
  mul_smul c d u := EnergyH01.ext (mul_smul c d u.toH01)
  smul_zero c := EnergyH01.ext (smul_zero c)
  smul_add c u v := EnergyH01.ext (smul_add c u.toH01 v.toH01)
  add_smul c d u := EnergyH01.ext (add_smul c d u.toH01)
  zero_smul u := EnergyH01.ext (zero_smul ℝ u.toH01)

@[instance_reducible]
private def energyH01Core (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) :
    InnerProductSpace.Core ℝ (EnergyH01 Ω hΩ) where
  inner u v := dirichletInner Ω u.toH01 v.toH01
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    exact (dirichletInner_comm Ω u.toH01 v.toH01).symm
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact dirichletInner_self_nonneg Ω u.toH01
  add_left u v w := dirichletInner_add_left Ω u.toH01 v.toH01 w.toH01
  smul_left u v r := by
    simp only [RCLike.conj_to_real]
    exact dirichletInner_smul_left Ω r u.toH01 v.toH01
  definite u h := by
    obtain ⟨C, -, hpoinc⟩ := norm_le_mul_dirichletNorm_of_isBounded hΩ
    have hd : dirichletNorm Ω u.toH01 = 0 :=
      sq_eq_zero_iff.mp ((dirichletNorm_sq Ω u.toH01).trans h)
    have hu : ‖u.toH01‖ ≤ 0 := by
      simpa [hd] using hpoinc u.toH01
    exact EnergyH01.ext (norm_le_zero_iff.mp hu)

private instance {Ω : Opens Euclid3} {hΩ : Bornology.IsBounded (Ω : Set Euclid3)} :
    NormedAddCommGroup (EnergyH01 Ω hΩ) :=
  (energyH01Core Ω hΩ).toNormedAddCommGroup

private instance {Ω : Opens Euclid3} {hΩ : Bornology.IsBounded (Ω : Set Euclid3)} :
    InnerProductSpace ℝ (EnergyH01 Ω hΩ) :=
  InnerProductSpace.ofCore (energyH01Core Ω hΩ).toCore

private theorem energyH01_inner_eq {Ω : Opens Euclid3}
    {hΩ : Bornology.IsBounded (Ω : Set Euclid3)} (u v : EnergyH01 Ω hΩ) :
    ⟪u, v⟫_ℝ = dirichletInner Ω u.toH01 v.toH01 :=
  rfl

private theorem energyH01_norm_eq {Ω : Opens Euclid3}
    {hΩ : Bornology.IsBounded (Ω : Set Euclid3)} (u : EnergyH01 Ω hΩ) :
    ‖u‖ = dirichletNorm Ω u.toH01 := by
  have hsq : ‖u‖ ^ 2 = dirichletNorm Ω u.toH01 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, energyH01_inner_eq, dirichletNorm_sq]
  nlinarith [norm_nonneg u, dirichletNorm_nonneg Ω u.toH01]

private def toEnergyH01Linear (Ω : Opens Euclid3)
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) :
    H01 Ω ≃ₗ[ℝ] EnergyH01 Ω hΩ where
  toFun u := ⟨u⟩
  invFun u := u.toH01
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def toEnergyH01 (Ω : Opens Euclid3)
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) :
    H01 Ω ≃L[ℝ] EnergyH01 Ω hΩ :=
  let C : ℝ := (norm_le_mul_dirichletNorm_of_isBounded hΩ).choose
  have hpoinc : ∀ u : H01 Ω, ‖u‖ ≤ C * dirichletNorm Ω u :=
    (norm_le_mul_dirichletNorm_of_isBounded hΩ).choose_spec.2
  { toLinearEquiv := toEnergyH01Linear Ω hΩ
    continuous_toFun :=
      ((toEnergyH01Linear Ω hΩ).toLinearMap.mkContinuous 1 fun u ↦ by
        rw [one_mul]
        change ‖(⟨u⟩ : EnergyH01 Ω hΩ)‖ ≤ ‖u‖
        rw [energyH01_norm_eq, dirichletNorm_eq_norm_gradient, H01.norm_eq]
        exact TauCeti.W1p.norm_gradient_le u.toW1p).continuous
    continuous_invFun :=
      ((toEnergyH01Linear Ω hΩ).symm.toLinearMap.mkContinuous C fun u ↦ by
        change ‖u.toH01‖ ≤ C * ‖u‖
        rw [energyH01_norm_eq]
        exact hpoinc u.toH01).continuous }

private instance {Ω : Opens Euclid3} {hΩ : Bornology.IsBounded (Ω : Set Euclid3)} :
    CompleteSpace (EnergyH01 Ω hΩ) where
  complete {f} hf := by
    have : f.NeBot := hf.1
    let e := toEnergyH01 Ω hΩ
    obtain ⟨y, hy⟩ := cauchy_iff_exists_le_nhds.mp
      (hf.map e.symm.toContinuousLinearMap.uniformContinuous)
    refine ⟨e y, ?_⟩
    have hcont : Filter.Tendsto e (nhds y) (nhds (e y)) := e.continuous.continuousAt
    have hcomp : Filter.Tendsto (fun x : EnergyH01 Ω hΩ ↦ e (e.symm x)) f (nhds (e y)) :=
      hcont.comp hy
    simpa [Filter.Tendsto] using hcomp

private def preconditionedEnergyOp (Ω : Opens Euclid3)
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) :
    EnergyH01 Ω hΩ →L[ℝ] EnergyH01 Ω hΩ :=
  (toEnergyH01 Ω hΩ).toContinuousLinearMap.comp
    ((preconditionedOp Ω hΩ hκ).comp (toEnergyH01 Ω hΩ).symm.toContinuousLinearMap)

private theorem preconditionedEnergyOp_apply_toH01 {Ω : Opens Euclid3}
    {hΩ : Bornology.IsBounded (Ω : Set Euclid3)} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (u : EnergyH01 Ω hΩ) :
    (preconditionedEnergyOp Ω hΩ hκ u).toH01 = preconditionedOp Ω hΩ hκ u.toH01 :=
  rfl

private def preconditionedEnergyOpC (Ω : Opens Euclid3)
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) :
    WithLp 2 (TauCeti.Complexification (EnergyH01 Ω hΩ)) →L[ℂ]
      WithLp 2 (TauCeti.Complexification (EnergyH01 Ω hΩ)) :=
  (preconditionedEnergyOp Ω hΩ hκ).complexifyL2

private def complexifyEquiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) :
    WithLp 2 (TauCeti.Complexification X) ≃L[ℂ] WithLp 2 (TauCeti.Complexification Y) where
  toLinearEquiv :=
    { toFun := e.toContinuousLinearMap.complexifyL2
      invFun := e.symm.toContinuousLinearMap.complexifyL2
      left_inv z := by
        have hcomp : e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ X := by
          ext x; simp
        calc e.symm.toContinuousLinearMap.complexifyL2 (e.toContinuousLinearMap.complexifyL2 z)
          _ = (e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap).complexifyL2 z := by
            rw [ContinuousLinearMap.complexifyL2_comp, ContinuousLinearMap.comp_apply]
          _ = z := by rw [hcomp, ContinuousLinearMap.complexifyL2_id, ContinuousLinearMap.id_apply]
      right_inv z := by
        have hcomp : e.toContinuousLinearMap.comp e.symm.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ Y := by
          ext y; simp
        calc e.toContinuousLinearMap.complexifyL2 (e.symm.toContinuousLinearMap.complexifyL2 z)
          _ = (e.toContinuousLinearMap.comp e.symm.toContinuousLinearMap).complexifyL2 z := by
            rw [ContinuousLinearMap.complexifyL2_comp, ContinuousLinearMap.comp_apply]
          _ = z := by rw [hcomp, ContinuousLinearMap.complexifyL2_id, ContinuousLinearMap.id_apply]
      map_add' := map_add _
      map_smul' := map_smul _ }
  continuous_toFun := e.toContinuousLinearMap.complexifyL2.continuous
  continuous_invFun := e.symm.toContinuousLinearMap.complexifyL2.continuous

private theorem complexifyEquiv_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y)
    (z : WithLp 2 (TauCeti.Complexification X)) :
    complexifyEquiv e z = e.toContinuousLinearMap.complexifyL2 z :=
  rfl

private theorem complexifyEquiv_symm_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y)
    (z : WithLp 2 (TauCeti.Complexification Y)) :
    (complexifyEquiv e).symm z = e.symm.toContinuousLinearMap.complexifyL2 z :=
  rfl

private theorem isUnit_conj_forward {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) {A : X →L[ℂ] X}
    (hA : IsUnit A) :
    IsUnit (e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap)) := by
  obtain ⟨u, rfl⟩ := hA
  let B : Y →L[ℂ] Y :=
    e.toContinuousLinearMap.comp
      (((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X).comp e.symm.toContinuousLinearMap)
  refine isUnit_iff_exists.mpr ⟨B, ?_, ?_⟩
  · ext y
    have hmul : (u : X →L[ℂ] X) (((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) (e.symm y)) = e.symm y :=
      congrArg (fun f : X →L[ℂ] X ↦ f (e.symm y)) u.mul_inv
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, B]
    rw [e.symm_apply_apply, hmul, e.apply_symm_apply]
  · ext y
    have hmul : ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) ((u : X →L[ℂ] X) (e.symm y)) = e.symm y :=
      congrArg (fun f : X →L[ℂ] X ↦ f (e.symm y)) u.inv_mul
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, B]
    rw [e.symm_apply_apply, hmul, e.apply_symm_apply]

private theorem isUnit_conj_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (A : X →L[ℂ] X) :
    IsUnit A ↔ IsUnit (e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap)) := by
  refine ⟨isUnit_conj_forward e, fun h ↦ ?_⟩
  have h' := isUnit_conj_forward e.symm h
  have hback :
      e.symm.toContinuousLinearMap.comp
        ((e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap)).comp
          e.symm.symm.toContinuousLinearMap) = A := by
    ext x
    simp
  rwa [hback] at h'

private theorem spectrum_complexify_preconditionedOp_eq {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) :
    spectrum ℂ (preconditionedOp Ω hΩ hκ).complexifyL2 =
      spectrum ℂ (preconditionedEnergyOpC Ω hΩ hκ) := by
  let eC := complexifyEquiv (toEnergyH01 Ω hΩ)
  have hconj :
      eC.toContinuousLinearMap.comp
        ((preconditionedOp Ω hΩ hκ).complexifyL2.comp eC.symm.toContinuousLinearMap) =
      preconditionedEnergyOpC Ω hΩ hκ := by
    ext z
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext
    · simp [eC, complexifyEquiv_apply, complexifyEquiv_symm_apply, preconditionedEnergyOpC,
        preconditionedEnergyOp]
    · simp [eC, complexifyEquiv_apply, complexifyEquiv_symm_apply, preconditionedEnergyOpC,
        preconditionedEnergyOp]
  ext μ
  simp only [spectrum, Set.mem_compl_iff, resolventSet, Set.mem_ofPred_eq, not_iff_not]
  rw [isUnit_conj_iff eC]
  have hsub :
      eC.toContinuousLinearMap.comp
        ((algebraMap ℂ (WithLp 2 (TauCeti.Complexification (H01 Ω)) →L[ℂ]
            WithLp 2 (TauCeti.Complexification (H01 Ω))) μ -
          (preconditionedOp Ω hΩ hκ).complexifyL2).comp eC.symm.toContinuousLinearMap) =
      algebraMap ℂ (WithLp 2 (TauCeti.Complexification (EnergyH01 Ω hΩ)) →L[ℂ]
          WithLp 2 (TauCeti.Complexification (EnergyH01 Ω hΩ))) μ -
        preconditionedEnergyOpC Ω hΩ hκ := by
    ext z
    simp [Algebra.algebraMap_eq_smul_one, ← hconj]
  rw [hsub]

private theorem integrable_weighted_diag {Ω : Opens Euclid3} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (u : H01 Ω) :
    Integrable
      (fun x ↦ ∑ i : Fin 3,
        κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient u.toW1p x i))
      (volume.restrict (Ω : Set Euclid3)) := by
  have hterm : ∀ i : Fin 3,
      Integrable
        (fun x ↦ κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient u.toW1p x i))
        (volume.restrict (Ω : Set Euclid3)) := by
    intro i
    have hgu := Lp.memLp (TauCeti.W1p.gradient u.toW1p)
    have hmeas : AEStronglyMeasurable (fun x ↦ TauCeti.W1p.gradient u.toW1p x i)
        (volume.restrict (Ω : Set Euclid3)) :=
      (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hgu.aestronglyMeasurable
    have hcoord : MemLp (fun x ↦ TauCeti.W1p.gradient u.toW1p x i) 2
        (volume.restrict (Ω : Set Euclid3)) :=
      hgu.norm.mono' hmeas (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient u.toW1p x) i)
    exact ((isEssBoundedDiagCoeff_iff Ω κ).mp hκ i).integrable_mul
      (memLp_one_iff_integrable.mpr (hcoord.integrable_mul hcoord))
  simp_rw [Fin.sum_univ_three]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

private theorem dirichletInner_eq_integral_sum_sq {Ω : Opens Euclid3} (u : H01 Ω) :
    dirichletInner Ω u u =
      ∫ x in (Ω : Set Euclid3),
        ∑ i : Fin 3, TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient u.toW1p x i := by
  rw [dirichletInner_self_eq_norm_gradient_sq,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private theorem weightedOp_self_bounds {Ω : Opens Euclid3} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) {m M : ℝ}
    (hm : ∀ x ∈ (Ω : Set Euclid3), ∀ i : Fin 3, m ≤ κ i x)
    (hM : ∀ x ∈ (Ω : Set Euclid3), ∀ i : Fin 3, κ i x ≤ M)
    (u : H01 Ω) :
    m * dirichletInner Ω u u ≤ weightedOp Ω hκ u u ∧
      weightedOp Ω hκ u u ≤ M * dirichletInner Ω u u := by
  have hint_sq : Integrable
      (fun x ↦ ∑ i : Fin 3, TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient u.toW1p x i)
      (volume.restrict (Ω : Set Euclid3)) := by
    have hcongr :
        (fun x ↦ ‖TauCeti.W1p.gradient u.toW1p x‖ ^ 2) =
        (fun x ↦ ∑ i : Fin 3,
          TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient u.toW1p x i) := by
      funext x
      dsimp only
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    rw [← hcongr]
    exact (Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.integrable_sq
  have hint_w := integrable_weighted_diag hκ u
  have hae_m : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3),
      m * (∑ i : Fin 3, TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient u.toW1p x i) ≤
      ∑ i : Fin 3,
        κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient u.toW1p x i) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hm x hx i) (mul_self_nonneg _)
  have hae_M : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3),
      (∑ i : Fin 3,
        κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient u.toW1p x i)) ≤
      M * (∑ i : Fin 3, TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient u.toW1p x i) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hM x hx i) (mul_self_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [dirichletInner_eq_integral_sum_sq, weightedOp_apply, ← integral_const_mul]
    exact integral_mono_ae (hint_sq.const_mul m) hint_w hae_m
  · rw [dirichletInner_eq_integral_sum_sq, weightedOp_apply, ← integral_const_mul]
    exact integral_mono_ae hint_w (hint_sq.const_mul M) hae_M

private theorem mem_numericalRange_preconditionedEnergyOpC_subset {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) {m M : ℝ}
    (hm : ∀ x ∈ (Ω : Set Euclid3), ∀ i : Fin 3, m ≤ κ i x)
    (hM : ∀ x ∈ (Ω : Set Euclid3), ∀ i : Fin 3, κ i x ≤ M) :
    (preconditionedEnergyOpC Ω hΩ hκ).numericalRange ⊆ algebraMap ℝ ℂ '' Set.Icc m M := by
  rintro w hw
  obtain ⟨z, hz, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hw
  set x : EnergyH01 Ω hΩ := z.ofLp.re
  set y : EnergyH01 Ω hΩ := z.ofLp.im
  set u : H01 Ω := x.toH01
  set v : H01 Ω := y.toH01
  have hTz_re : ((preconditionedEnergyOpC Ω hΩ hκ z).ofLp).re =
      preconditionedEnergyOp Ω hΩ hκ x := by
    simp [preconditionedEnergyOpC, x]
  have hTz_im : ((preconditionedEnergyOpC Ω hΩ hκ z).ofLp).im =
      preconditionedEnergyOp Ω hΩ hκ y := by
    simp [preconditionedEnergyOpC, y]
  have him : (⟪z, preconditionedEnergyOpC Ω hΩ hκ z⟫_ℂ).im = 0 := by
    rw [WithLp.complexification_im_inner, hTz_re, hTz_im,
      energyH01_inner_eq, energyH01_inner_eq,
      preconditionedEnergyOp_apply_toH01, preconditionedEnergyOp_apply_toH01]
    have hsymm : dirichletInner Ω u (preconditionedOp Ω hΩ hκ v) =
        dirichletInner Ω v (preconditionedOp Ω hΩ hκ u) := by
      rw [← dirichletInner_preconditionedOp_symm, dirichletInner_comm]
    change dirichletInner Ω u (preconditionedOp Ω hΩ hκ v) -
      dirichletInner Ω v (preconditionedOp Ω hΩ hκ u) = 0
    rw [hsymm, sub_self]
  have hnorm1 : dirichletInner Ω u u + dirichletInner Ω v v = 1 := by
    have h1 : ‖z‖ ^ 2 = 1 := by rw [hz, one_pow]
    rw [WithLp.complexification_norm_sq_eq, energyH01_norm_eq, energyH01_norm_eq,
      dirichletNorm_sq, dirichletNorm_sq] at h1
    exact h1
  have hre : (⟪z, preconditionedEnergyOpC Ω hΩ hκ z⟫_ℂ).re =
      weightedOp Ω hκ u u + weightedOp Ω hκ v v := by
    rw [WithLp.complexification_re_inner, hTz_re, hTz_im,
      energyH01_inner_eq, energyH01_inner_eq,
      preconditionedEnergyOp_apply_toH01, preconditionedEnergyOp_apply_toH01]
    change dirichletInner Ω u (preconditionedOp Ω hΩ hκ u) +
      dirichletInner Ω v (preconditionedOp Ω hΩ hκ v) = _
    rw [dirichletInner_comm Ω u _, dirichletInner_comm Ω v _,
      dirichletInner_preconditionedOp_eq, dirichletInner_preconditionedOp_eq]
  obtain ⟨hu_lo, hu_hi⟩ := weightedOp_self_bounds hκ hm hM u
  obtain ⟨hv_lo, hv_hi⟩ := weightedOp_self_bounds hκ hm hM v
  have hre_lo : m ≤ (⟪z, preconditionedEnergyOpC Ω hΩ hκ z⟫_ℂ).re := by
    rw [hre]
    calc m = m * (dirichletInner Ω u u + dirichletInner Ω v v) := by rw [hnorm1, mul_one]
      _ = m * dirichletInner Ω u u + m * dirichletInner Ω v v := mul_add _ _ _
      _ ≤ weightedOp Ω hκ u u + weightedOp Ω hκ v v := add_le_add hu_lo hv_lo
  have hre_hi : (⟪z, preconditionedEnergyOpC Ω hΩ hκ z⟫_ℂ).re ≤ M := by
    rw [hre]
    calc weightedOp Ω hκ u u + weightedOp Ω hκ v v
      _ ≤ M * dirichletInner Ω u u + M * dirichletInner Ω v v := add_le_add hu_hi hv_hi
      _ = M * (dirichletInner Ω u u + dirichletInner Ω v v) := (mul_add _ _ _).symm
      _ = M := by rw [hnorm1, mul_one]
  refine ⟨(⟪z, preconditionedEnergyOpC Ω hΩ hκ z⟫_ℂ).re, ⟨hre_lo, hre_hi⟩, ?_⟩
  apply Complex.ext
  · simp
  · simp [him]

private theorem spectrum_complexify_preconditionedOp_subset_convexHull_image_closure
    (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ)
    (hcont : ∀ i : Fin 3, ContinuousOn (κ i) (closure (Ω : Set Euclid3))) :
    spectrum ℂ (preconditionedOp Ω hΩ hκ).complexifyL2 ⊆
      algebraMap ℝ ℂ '' convexHull ℝ (⋃ i : Fin 3, κ i '' closure (Ω : Set Euclid3)) := by
  by_cases hΩne : (Ω : Set Euclid3).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hΩne
    have := subsingleton_h01_of_eq_empty hΩne
    have : Subsingleton (WithLp 2 (TauCeti.Complexification (H01 Ω))) :=
      ⟨fun z w ↦ WithLp.ofLp_injective 2
        (TauCeti.Complexification.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
    intro μ hμ
    exact False.elim (hμ (isUnit_of_subsingleton _))
  let S : Set ℝ := ⋃ i : Fin 3, κ i '' closure (Ω : Set Euclid3)
  have hcl_compact : IsCompact (closure (Ω : Set Euclid3)) := hΩ.isCompact_closure
  have hcl_ne : (closure (Ω : Set Euclid3)).Nonempty := hΩne.closure
  have hS_compact : IsCompact S :=
    isCompact_iUnion fun i ↦ hcl_compact.image_of_continuousOn (hcont i)
  have hS_ne : S.Nonempty := Set.nonempty_iUnion.mpr ⟨0, hcl_ne.image (κ 0)⟩
  let m : ℝ := sInf S
  let M : ℝ := sSup S
  have hmS : m ∈ S := hS_compact.sInf_mem hS_ne
  have hMS : M ∈ S := hS_compact.sSup_mem hS_ne
  have hm_bound : ∀ x ∈ (Ω : Set Euclid3), ∀ i : Fin 3, m ≤ κ i x := fun x hx i ↦
    csInf_le hS_compact.bddBelow (Set.mem_iUnion.mpr ⟨i, ⟨x, subset_closure hx, rfl⟩⟩)
  have hM_bound : ∀ x ∈ (Ω : Set Euclid3), ∀ i : Fin 3, κ i x ≤ M := fun x hx i ↦
    le_csSup hS_compact.bddAbove (Set.mem_iUnion.mpr ⟨i, ⟨x, subset_closure hx, rfl⟩⟩)
  have hIcc_sub : Set.Icc m M ⊆ convexHull ℝ S :=
    (convex_convexHull ℝ S).ordConnected.out
      (subset_convexHull ℝ S hmS) (subset_convexHull ℝ S hMS)
  have hnr_sub :
      (preconditionedEnergyOpC Ω hΩ hκ).numericalRange ⊆ algebraMap ℝ ℂ '' Set.Icc m M :=
    mem_numericalRange_preconditionedEnergyOpC_subset hΩ hκ hm_bound hM_bound
  have hclosed_img : IsClosed (algebraMap ℝ ℂ '' Set.Icc m M) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hclosure_sub :
      closure (preconditionedEnergyOpC Ω hΩ hκ).numericalRange ⊆ algebraMap ℝ ℂ '' Set.Icc m M :=
    closure_minimal hnr_sub hclosed_img
  rw [spectrum_complexify_preconditionedOp_eq hΩ hκ]
  exact (preconditionedEnergyOpC Ω hΩ hκ).spectrum_subset_closure_numericalRange.trans
    (hclosure_sub.trans (Set.image_mono hIcc_sub))

/-- **Spectral Upper Bound** (Lemma 2.5 of `arXiv:2306.10604`): if `Ω ⊆ ℝ³` is bounded and open
and `K(x) = diag(κ 0 x, κ 1 x, κ 2 x)` is continuous on `closure Ω`, then the complex spectrum
`sp(ℒ⁻¹ 𝒜)` is contained in the convex hull of `⋃ i : Fin 3, κ i '' closure Ω`. -/
theorem spectrum_subset_convexHull_image_closure
    (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ)
    (hcont : ∀ i : Fin 3, ContinuousOn (κ i) (closure (Ω : Set Euclid3))) :
    spectrum ℂ (preconditionedOpC Ω hΩ hκ) ⊆
      algebraMap ℝ ℂ '' convexHull ℝ (⋃ i : Fin 3, κ i '' closure (Ω : Set Euclid3)) :=
  spectrum_complexify_preconditionedOp_subset_convexHull_image_closure Ω hΩ hκ hcont

end Papers.arxiv_2306_10604

end
