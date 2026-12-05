module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hajłasz, Armin Schikorra, "On the
   Gromov non-embedding theorem", arXiv:2303.12960, https://arxiv.org/abs/2303.12960, DOI:
   https://doi.org/10.1090/proc/17688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2303_12960.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.DifferentialForm.Coordinates
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.ProdHalfSpace

/-!
# Explicit Closed Alexander-Duality Form for Sphere Embeddings

This module proves half-space Stokes theorems on Euclidean spaces and formalizes the elementary
Mayer-Vietoris construction of a closed, compactly supported `(k + 1)`-form on `ℝ^m \ f(S^k)`
for a topological embedding `f : S^k → ℝ^m` (`k < m`), together with its non-exactness in
compactly supported de Rham cohomology (Hajłasz-Schikorra, `arXiv:2303.12960`, using standard
Lean axioms).
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology Filter
open scoped ContDiff NNReal Manifold

namespace Papers.arxiv_2303_12960

/-! ### Equatorial Inclusion and Half-Space Stokes Theorems -/

section HalfSpaceStokes

/-- Equatorial inclusion `ℝ^k ↪ ℝ^{k+1}` sending `x' ↦ (x', 0)`. -/
def equatorIncl (k : ℕ) : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp x) 0)
      map_add' := fun _ _ ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      map_smul' := fun _ _ ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp }

/-- Coordinate evaluation of `equatorIncl` on `Fin.castSucc`. -/
@[simp]
theorem equatorIncl_apply_castSucc (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    equatorIncl k x i.castSucc = x i := by simp [equatorIncl]

/-- Coordinate evaluation of `equatorIncl` on `Fin.last`. -/
@[simp]
theorem equatorIncl_apply_last (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    equatorIncl k x (Fin.last k) = 0 := by simp [equatorIncl]

/-- `equatorIncl` preserves the Euclidean norm. -/
@[simp]
theorem norm_equatorIncl (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) : ‖equatorIncl k x‖ = ‖x‖ := by
  have hsq : ‖equatorIncl k x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp
  nlinarith [norm_nonneg (equatorIncl k x), norm_nonneg x]

/-- `equatorIncl` is an isometry. -/
theorem isometry_equatorIncl (k : ℕ) : Isometry (equatorIncl k) :=
  AddMonoidHomClass.isometry_of_norm (equatorIncl k) (norm_equatorIncl k)

private def splitLastEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin k)) where
  toFun x := WithLp.toLp 2 (x (Fin.last k), WithLp.toLp 2 fun i : Fin k ↦ x i.castSucc)
  invFun z := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
    (WithLp.ofLp (WithLp.ofLp z).2) (WithLp.ofLp z).1)
  left_inv _ := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv _ := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_add' _ _ := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; ext <;> simp
  norm_map' x := by
    let z := WithLp.toLp 2 (x (Fin.last k), WithLp.toLp 2 fun i : Fin k ↦ x i.castSucc)
    have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_castSucc]; simp [z, Real.norm_eq_abs]; ring
    change ‖z‖ = ‖x‖; nlinarith [norm_nonneg z, norm_nonneg x]

private def reflectLastEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
    (fun i : Fin k ↦ x i.castSucc) (-x (Fin.last k)))
  invFun x := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
    (fun i : Fin k ↦ x i.castSucc) (-x (Fin.last k)))
  left_inv _ := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv _ := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  map_add' _ _ := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp [add_comm]
  map_smul' _ _ := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  norm_map' x := by
    let y : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2
      (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin k ↦ x i.castSucc) (-x (Fin.last k)))
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp [y]
    change ‖y‖ = ‖x‖; nlinarith [norm_nonneg y, norm_nonneg x]

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    obtain ⟨h2, h2i⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨by convert h1.add h2 using 1; ext x; exact Finset.sum_insert ha, ?_⟩
    simp only [Finset.sum_insert ha]; rw [integral_add h1 h2, h2i]

/-- Half-space Stokes theorem on the upper half-space `{x | 0 < x (Fin.last k)}`. -/
theorem formIntegralOn_upperHalfSpace_extDeriv {k : ℕ}
    {α : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContDiff ℝ 1 α) (hαc : HasCompactSupport α) :
    formIntegralOn {x : EuclideanSpace ℝ (Fin (k + 1)) | 0 < x (Fin.last k)} (extDeriv α) =
      (-1 : ℝ) ^ (k + 1) * formIntegralOn Set.univ (formPullback (equatorIncl k) α) := by
  let v := EuclideanSpace.basisFun (Fin (k + 1)) ℝ
  let E := EuclideanSpace ℝ (Fin k); let e := splitLastEquiv k
  let g : Fin (k + 1) → WithLp 2 (ℝ × E) → ℝ := fun i z ↦
    (-1 : ℝ) ^ i.val * α (e.symm z) (i.removeNth v)
  have hg_cd : ∀ i, ContDiff ℝ 1 (g i) := fun i ↦ contDiff_const.mul
    ((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth v)).contDiff.comp (hα.comp e.symm.contDiff))
  have hg_cs : ∀ i, HasCompactSupport (g i) := fun i ↦
    ((hαc.comp_homeomorph e.symm.toHomeomorph).comp_left
      (g := fun (η : _ [⋀^Fin k]→L[ℝ] ℝ) ↦ η (i.removeNth v)) (by simp)).mul_left
  have hpre : (fun p : ℝ × E ↦ e.symm (WithLp.toLp 2 p)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin (k + 1)) | 0 < x (Fin.last k)} = Ioi (0 : ℝ) ×ˢ Set.univ := by
    ext ⟨t, y⟩; simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioi, mem_univ, and_true]
    change 0 < Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp y) t (Fin.last k) ↔ 0 < t; simp
  have hchange : formIntegralOn {x : EuclideanSpace ℝ (Fin (k + 1)) | 0 < x (Fin.last k)}
      (extDeriv α) = ∫ p : ℝ × E, extDeriv α (e.symm (WithLp.toLp 2 p)) v
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [formIntegralOn_def, ← Measure.restrict_univ (μ := (volume : Measure E)),
      Measure.prod_restrict, ← hpre,
      ← (e.symm.measurePreserving.comp (WithLp.volume_preserving_toLp (U := ℝ) (V := E)))
        |>.setIntegral_preimage_emb (e.symm.toHomeomorph.measurableEmbedding.comp
          (WithLp.homeomorphProd 2 ℝ E).symm.measurableEmbedding)]; rfl
  have hpt : ∀ p : ℝ × E, extDeriv α (e.symm (WithLp.toLp 2 p)) v =
      ∑ i : Fin (k + 1), fderiv ℝ (g i) (WithLp.toLp 2 p) (e (v i)) := fun p ↦ by
    let x := e.symm (WithLp.toLp 2 p); have hdiff := hα.differentiable one_ne_zero x
    have hsum := hdiff.differentiableWithinAt.sum_fderivWithin_signedRemoveNth
      (s := Set.univ) uniqueDiffWithinAt_univ v
    rw [extDerivWithin_univ] at hsum; rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [fderivWithin_univ]
    have h2 := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp x
      (((ContinuousAlternatingMap.signedRemoveNth v).hasFDerivAt.comp x
        hdiff.hasFDerivAt).differentiableAt.hasFDerivAt)
    have hcomp := ((hg_cd i).differentiable one_ne_zero (e x)).hasFDerivAt.comp x e.hasFDerivAt
    have hfun : (ContinuousLinearMap.proj (R := ℝ) i ∘
        (ContinuousAlternatingMap.signedRemoveNth v ∘ α)) = g i ∘ e := by
      ext y; simp [g, e, ContinuousAlternatingMap.signedRemoveNth_apply]
    rw [hfun] at h2; simpa [x, e] using congrArg (fun L ↦ L (v i)) (h2.unique hcomp)
  rw [hchange, integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finset_sum_real Finset.univ fun i _ ↦
      TauCeti.integrable_fderiv_apply_prod (hg_cd i) (hg_cs i) 0 (e (v i)),
    Fin.sum_univ_castSucc]
  have htan : ∑ j : Fin k, ∫ p : ℝ × E, fderiv ℝ (g j.castSucc) (WithLp.toLp 2 p) (e (v j.castSucc))
      ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have hej : e (v j.castSucc) = WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.basisFun (Fin k) ℝ j) := by
      apply WithLp.ofLp_injective 2; ext
      · simp [e, splitLastEquiv, v, Fin.castSucc_ne_last]
      · simp [e, splitLastEquiv, v, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    rw [hej]; exact TauCeti.integral_prod_fderiv_tangent (hg_cd j.castSucc) (hg_cs j.castSucc) 0 _
  have hel : e (v (Fin.last k)) = WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by
    apply WithLp.ofLp_injective 2; ext <;> simp [e, splitLastEquiv, v, Fin.castSucc_ne_last]
  rw [htan, zero_add, hel,
    TauCeti.integral_prod_fderiv_normal (hg_cd (Fin.last k)) (hg_cs (Fin.last k)) 0,
    formIntegralOn_def, Measure.restrict_univ]
  have hint_eq : (fun y : E ↦ g (Fin.last k) (WithLp.toLp 2 (0, y))) = fun y : E ↦
      (-1 : ℝ) ^ k * formPullback (equatorIncl k) α y (EuclideanSpace.basisFun (Fin k) ℝ) := by
    ext y
    have hv_eq : (Fin.last k).removeNth v =
        fun j : Fin k ↦ equatorIncl k (EuclideanSpace.basisFun (Fin k) ℝ j) := by
      ext j r; refine Fin.lastCases ?_ (fun _ ↦ ?_) r
      · simp [v, Fin.removeNth, Fin.succAbove_last, EuclideanSpace.basisFun_apply,
          Fin.castSucc_ne_last]
      · simp [v, Fin.removeNth, Fin.succAbove_last, EuclideanSpace.basisFun_apply,
          PiLp.single_apply]
    change (-1 : ℝ) ^ (Fin.last k).val * α (equatorIncl k y) ((Fin.last k).removeNth v) = _
    simp only [Fin.val_last, hv_eq, formPullback_apply_vec, ContinuousLinearMap.fderiv]
  rw [hint_eq, integral_const_mul, ← neg_mul, pow_succ']; ring

/-- Half-space Stokes theorem on the lower half-space `{x | x (Fin.last k) < 0}`. -/
theorem formIntegralOn_lowerHalfSpace_extDeriv {k : ℕ}
    {α : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContDiff ℝ 1 α) (hαc : HasCompactSupport α) :
    formIntegralOn {x : EuclideanSpace ℝ (Fin (k + 1)) | x (Fin.last k) < 0} (extDeriv α) =
      (-1 : ℝ) ^ k * formIntegralOn Set.univ (formPullback (equatorIncl k) α) := by
  let R := reflectLastEquiv k
  let β := formPullback (R : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))) α
  have hβ_cs : HasCompactSupport β :=
    HasCompactSupport.of_support_subset_isCompact (R.toHomeomorph.isCompact_preimage.2 hαc)
      fun x hx ↦ subset_tsupport α fun h0 ↦ hx (by
        have h0' : α (R x) = 0 := h0; ext v; rw [formPullback_apply_vec, h0']; simp)
  have hupper := formIntegralOn_upperHalfSpace_extDeriv
    (contDiff_formPullback (r := 1) R.contDiff hα) hβ_cs
  have hpb_eq : formPullback (equatorIncl k) β = formPullback (equatorIncl k) α := by
    ext y v
    have hreq : (R : _ → _) ∘ equatorIncl k = equatorIncl k := by
      ext z i; refine Fin.lastCases ?_ ?_ i <;> simp [R, reflectLastEquiv]
    rw [← formPullback_comp (f := equatorIncl k) (g := (R : _ → _)) α
      R.differentiableAt (equatorIncl k).differentiableAt, hreq]
  have hsign : ∀ x, extDeriv β x (EuclideanSpace.basisFun (Fin (k + 1)) ℝ) =
      -extDeriv α (R x) (EuclideanSpace.basisFun (Fin (k + 1)) ℝ) := fun x ↦ by
    rw [extDeriv_formPullback R.contDiff.contDiffAt (hα.differentiable one_ne_zero (R x)),
      formPullback_apply_vec, R.hasFDerivAt.fderiv]
    let b := EuclideanSpace.basisFun (Fin (k + 1)) ℝ
    have hupd : (fun i : Fin (k + 1) ↦ R.toContinuousLinearEquiv.toContinuousLinearMap (b i)) =
        Function.update b (Fin.last k) (-b (Fin.last k)) := by
      ext i j; refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp only [Function.update_self]; refine Fin.lastCases ?_ (fun _ ↦ ?_) j
        · simp [R, reflectLastEquiv, b]
        · simp [R, reflectLastEquiv, b, EuclideanSpace.basisFun_apply, Fin.castSucc_ne_last]
      · rw [Function.update_of_ne (Fin.castSucc_ne_last r)]
        refine Fin.lastCases ?_ (fun _ ↦ ?_) j
        · simp [R, reflectLastEquiv, b, EuclideanSpace.basisFun_apply,
            (Fin.castSucc_ne_last r).symm]
        · simp [R, reflectLastEquiv]
    rw [hupd]
    change (extDeriv α (R x)).toAlternatingMap
        (Function.update b (Fin.last k) (-b (Fin.last k))) = -(extDeriv α (R x)).toAlternatingMap b
    rw [(extDeriv α (R x)).toAlternatingMap.map_update_neg, Function.update_eq_self]
  have hlow : formIntegralOn {x : EuclideanSpace ℝ (Fin (k + 1)) | 0 < x (Fin.last k)}
      (extDeriv β) =
      -formIntegralOn {x : EuclideanSpace ℝ (Fin (k + 1)) | x (Fin.last k) < 0} (extDeriv α) := by
    rw [formIntegralOn_def, formIntegralOn_def,
      integral_congr_ae (Filter.Eventually.of_forall hsign), integral_neg,
      show {x : EuclideanSpace ℝ (Fin (k + 1)) | 0 < x (Fin.last k)} =
        R ⁻¹' {x | x (Fin.last k) < 0} by ext x; simp [R, reflectLastEquiv]]
    congr 1; exact R.measurePreserving.setIntegral_preimage_emb
      R.toHomeomorph.measurableEmbedding (fun y ↦ extDeriv α y _) _
  rw [hlow, hpb_eq] at hupper
  have hneg := congrArg Neg.neg hupper
  simp only [neg_neg, ← neg_mul, pow_succ'] at hneg; linarith

private lemma formIntegralOn_split_last {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin (k + 1)))}
    (hU : MeasurableSet U)
    {η : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hInt : IntegrableOn (fun x ↦ η x (EuclideanSpace.basisFun (Fin (k + 1)) ℝ)) U) :
    formIntegralOn U η = formIntegralOn (U ∩ {x | 0 < x (Fin.last k)}) η +
      formIntegralOn (U ∩ {x | x (Fin.last k) < 0}) η := by
  let F := fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ η x (EuclideanSpace.basisFun (Fin (k + 1)) ℝ)
  let sPos := U ∩ {x | 0 < x (Fin.last k)}; let sNeg := U ∩ {x | x (Fin.last k) < 0}
  have hdisj : Disjoint sPos sNeg := Set.disjoint_left.2 fun x hx1 hx2 ↦ by
    have ha : 0 < x (Fin.last k) := hx1.2; have hb : x (Fin.last k) < 0 := hx2.2
    exact lt_asymm ha hb
  rw [formIntegralOn_def, formIntegralOn_def, formIntegralOn_def]
  change ∫ x in U, F x = (∫ x in sPos, F x) + ∫ x in sNeg, F x
  rw [← setIntegral_union hdisj (hU.inter
      (isOpen_lt (EuclideanSpace.proj (Fin.last k)).continuous continuous_const).measurableSet)
    (hInt.mono_set inter_subset_left) (hInt.mono_set inter_subset_left)]
  refine setIntegral_congr_set ?_
  have hnull : volume {x : EuclideanSpace ℝ (Fin (k + 1)) | x (Fin.last k) = 0} = 0 := by
    let H : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 1))) :=
      LinearMap.ker (EuclideanSpace.proj (Fin.last k)).toLinearMap
    exact Measure.addHaar_submodule volume H fun htop ↦ by
      have hm : EuclideanSpace.basisFun (Fin (k + 1)) ℝ (Fin.last k) ∈ H := htop ▸ trivial
      simp [H] at hm
  have hdiff : U \ (sPos ∪ sNeg) ⊆ {x | x (Fin.last k) = 0} := fun x hx ↦ by
    have hn : ¬ (0 < x (Fin.last k) ∨ x (Fin.last k) < 0) := fun h ↦
      hx.2 (h.elim (fun h1 ↦ Or.inl ⟨hx.1, h1⟩) (fun h2 ↦ Or.inr ⟨hx.1, h2⟩))
    push Not at hn; exact le_antisymm hn.1 hn.2
  rw [MeasureTheory.ae_eq_set]
  exact ⟨measure_mono_null hdiff hnull, measure_mono_null
    (fun _ hx ↦ False.elim (hx.2 (union_subset inter_subset_left inter_subset_left hx.1)))
    measure_empty⟩

/-- Full-space Stokes theorem: the integral of `dα` over `ℝ^{k+1}` vanishes for compactly
supported `C^1` forms. -/
theorem formIntegralOn_univ_extDeriv {k : ℕ}
    {α : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContDiff ℝ 1 α) (hαc : HasCompactSupport α) :
    formIntegralOn Set.univ (extDeriv α) = 0 := by
  have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
      extDeriv α x (EuclideanSpace.basisFun (Fin (k + 1)) ℝ)) :=
    (continuous_iff_continuousAt.2 fun _ ↦ TauCeti.continuousAt_extDeriv_apply hα.contDiffAt _)
      |>.integrable_of_hasCompactSupport
        (hαc.extDeriv.comp_left (g := fun (η : _ [⋀^Fin (k + 1)]→L[ℝ] ℝ) ↦ η _) (by simp))
  rw [formIntegralOn_split_last MeasurableSet.univ hInt.integrableOn, univ_inter, univ_inter,
    formIntegralOn_upperHalfSpace_extDeriv hα hαc,
    formIntegralOn_lowerHalfSpace_extDeriv hα hαc, pow_succ']; ring

end HalfSpaceStokes

/-! ### Support, Cutoff, and Smooth Approximation Helpers -/

section Helpers

private lemma extDeriv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {η₁ η₂ : E → E [⋀^Fin k]→L[ℝ] F} {x : E} (h : η₁ =ᶠ[𝓝 x] η₂) :
    extDeriv η₁ x = extDeriv η₂ x := by simp only [extDeriv, h.fderiv_eq]

private lemma extDeriv_const_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (c : E [⋀^Fin k]→L[ℝ] F) (x : E) :
    extDeriv (fun _ : E ↦ c) x = 0 := by
  ext v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private lemma exists_cutoff_formPullback {k m : ℕ}
    {f : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin m)} (hf : ContDiff ℝ ∞ f)
    {α : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContDiff ℝ 1 α) {S : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hS : IsClosed S)
    (hdisj : Disjoint (f '' (Metric.sphere 0 1 ∩ S)) (tsupport α)) :
    ∃ β : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ,
      ContDiff ℝ 1 β ∧ HasCompactSupport β ∧
      (∀ x ∈ Metric.ball 0 1 ∩ S,
        β x = formPullback f α x ∧ extDeriv β x = formPullback f (extDeriv α) x) ∧
      (∀ x, x ∉ Metric.ball 0 1 → β x = 0 ∧ extDeriv β x = 0) := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ∩ S ∩
    tsupport (formPullback f α)
  have hK_sub : K ⊆ Metric.ball 0 1 := fun x ⟨⟨hx_cb, hx_S⟩, hx_supp⟩ ↦ by
    have hsupp : tsupport (formPullback f α) ⊆ f ⁻¹' tsupport α :=
      closure_minimal (fun _ hx ↦ subset_tsupport α fun h0 ↦
        hx (by ext v; rw [formPullback_apply_vec, h0]; simp))
        ((isClosed_tsupport α).preimage hf.continuous)
    rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hx_cb
    exact lt_of_le_of_ne hx_cb fun heq ↦ Set.disjoint_left.1 hdisj
      ⟨x, ⟨mem_sphere_zero_iff_norm.2 heq, hx_S⟩, rfl⟩ (hsupp hx_supp)
  obtain ⟨r, hr_pos, hr_lt, hK_r⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ K ⊆ Metric.ball 0 r := by
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp [hK_emp]⟩
    · obtain ⟨x₀, hx₀K, hx₀max⟩ := (((isCompact_closedBall 0 1).inter_right hS).inter_right
        (isClosed_tsupport _)).exists_isMaxOn hK_ne continuous_norm.continuousOn
      have hx₀lt : ‖x₀‖ < 1 := mem_ball_zero_iff.1 (hK_sub hx₀K)
      refine ⟨(‖x₀‖ + 1) / 2, by linarith [norm_nonneg x₀], by linarith, fun x hx ↦ ?_⟩
      rw [mem_ball_zero_iff]; linarith [show ‖x‖ ≤ ‖x₀‖ from hx₀max hx]
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin (k + 1))) := ⟨r, (r + 1) / 2, hr_pos, by linarith⟩
  let β := fun x ↦ b x • formPullback f α x
  refine ⟨β, (b.contDiff (n := 1)).smul (contDiff_formPullback (r := 1)
    (hf.of_le (by simp)) hα), b.hasCompactSupport.smul_right, ?_, ?_⟩
  · intro x ⟨hx_ball, hx_S⟩
    have hed_pb : extDeriv (formPullback f α) x = formPullback f (extDeriv α) x :=
      extDeriv_formPullback (hf.contDiffAt.of_le (by simp)) (hα.differentiable one_ne_zero (f x))
    by_cases hxr : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) r
    · have hev : β =ᶠ[𝓝 x] formPullback f α := by
        filter_upwards [isOpen_ball.mem_nhds hxr] with y hy
        simp [β, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
      exact ⟨hev.eq_of_nhds, (extDeriv_eq_of_eventuallyEq hev).trans hed_pb⟩
    · have hev_pb : formPullback f α =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hsupp ↦
        hxr (hK_r ⟨⟨ball_subset_closedBall hx_ball, hx_S⟩, hsupp⟩)
      have hev_β : β =ᶠ[𝓝 x] 0 := by
        filter_upwards [hev_pb] with y hy; simp only [β, Pi.zero_apply, hy, smul_zero]
      exact ⟨hev_β.eq_of_nhds.trans hev_pb.eq_of_nhds.symm, by
        rw [extDeriv_eq_of_eventuallyEq hev_β, ← hed_pb, extDeriv_eq_of_eventuallyEq hev_pb]⟩
  · intro x hx
    have hnot : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) ((r + 1) / 2) :=
      fun hm ↦ hx (mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hm]))
    have hev_β : β =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with y hy
      have h0 : b y = 0 := b.zero_of_le_dist (by
        rw [mem_compl_iff, mem_closedBall_zero_iff] at hy; rw [dist_zero_right]
        dsimp [b]; linarith)
      simp [β, h0]
    exact ⟨hev_β.eq_of_nhds, (extDeriv_eq_of_eventuallyEq hev_β).trans (extDeriv_const_eq_zero 0 x)⟩

private lemma exists_smooth_approx_sphere {k m : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → EuclideanSpace ℝ (Fin m))
    (hf : Continuous f) :
    ∃ f_seq : ℕ → EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin m),
      (∀ i, ContDiff ℝ ∞ (f_seq i)) ∧
      TendstoUniformly (fun i (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ↦
        f_seq i x.1) f atTop := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin (k + 1))) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let F : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin m) := fun x ↦
    if hx : x = 0 then 0 else (1 - b x) • f ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.2 hx), inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩
  have hF_eq : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, F x.1 = f x := by
    rintro ⟨x, hx⟩; have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hne : x ≠ 0 := fun h0 ↦ by subst h0; simp at hnorm
    have hb0 : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right, hnorm]; dsimp [b]; norm_num)
    simp [F, hne, hnorm, hb0]
  have hF_cont : Continuous F := continuous_iff_continuousAt.2 fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      have hev : F =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin (k + 1)))] 0 := by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))]
          with y hy
        have hb1 : b y = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy)
        dsimp only [F]; split_ifs <;> simp [hb1]
      exact (continuousAt_const (y := (0 : EuclideanSpace ℝ (Fin m)))).congr hev.symm
    · have hcontOn : ContinuousOn F {(0 : EuclideanSpace ℝ (Fin (k + 1)))}ᶜ := by
        rw [continuousOn_iff_continuous_domRestrict]
        let g : ({(0 : EuclideanSpace ℝ (Fin (k + 1)))}ᶜ : Set _) →
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := fun z ↦
          ⟨‖z.1‖⁻¹ • z.1, by
            have hz : z.1 ≠ 0 := z.2
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos (norm_pos_iff.2 hz), inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]⟩
        have hg : Continuous g := Continuous.subtype_mk (((continuous_norm.comp
          continuous_subtype_val).inv₀ fun z ↦ norm_ne_zero_iff.2 z.2).smul
            continuous_subtype_val) _
        have heq : Set.domRestrict {(0 : EuclideanSpace ℝ (Fin (k + 1)))}ᶜ F =
            fun z ↦ (1 - b z.1) • f (g z) := by
          funext z; have hz : z.1 ≠ 0 := z.2; simp [Set.domRestrict, F, hz, g]
        rw [heq]
        exact (continuous_const.sub (b.continuous.comp continuous_subtype_val)).smul (hf.comp hg)
      exact hcontOn.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin (k + 1))) :=
    ContDiffBump.shrinking zero_lt_one
  refine ⟨fun i ↦ MeasureTheory.convolution ((ρ i).normed volume) F
      (ContinuousLinearMap.lsmul ℝ ℝ) volume, fun i ↦ ?_, ?_⟩
  · have hcs : HasCompactSupport ((ρ i).normed volume) := by
      rw [HasCompactSupport, (ρ i).tsupport_normed_eq]; exact isCompact_closedBall _ _
    exact hcs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ i).contDiff_normed hF_cont.locallyIntegrable
  · have hsub : thickening 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ⊆
        Metric.closedBall 0 2 := fun y hy ↦ by
      obtain ⟨z, hz, hdz⟩ := Metric.mem_thickening_iff.1 hy
      rw [mem_closedBall_zero_iff]; rw [mem_sphere_zero_iff_norm] at hz
      linarith [dist_triangle y z 0, dist_zero_right y, dist_zero_right z]
    have htu := ContDiffBump.tendstoUniformlyOn_normed_convolution (μ := volume)
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) zero_lt_one
      (((isCompact_closedBall 0 2).uniformContinuousOn_of_continuous hF_cont.continuousOn).mono
        hsub) hF_cont.aestronglyMeasurable
    rw [Metric.tendstoUniformly_iff]; rw [Metric.tendstoUniformlyOn_iff] at htu
    intro ε hε; filter_upwards [htu ε hε] with i hi x; rw [← hF_eq x]; exact hi x.1 x.2

private lemma formIntegralOn_halfBall_eq_equator {k m : ℕ} {s : ℝ} (hs : s ^ 2 = 1)
    {H S : Set (EuclideanSpace ℝ (Fin (k + 2)))} (hH : MeasurableSet H) (hS : IsClosed S)
    (hHS : H ⊆ S) (h0S : ∀ y, equatorIncl (k + 1) y ∈ S)
    {f : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin m)} (hf : ContDiff ℝ ∞ f)
    {η : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    {κ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 2)]→L[ℝ] ℝ}
    (hη : ContDiff ℝ 1 η) (hdisj : Disjoint (f '' (Metric.sphere 0 1 ∩ S)) (tsupport η))
    (hκ : ∀ y, κ y = s • extDeriv η y)
    (hStokes : ∀ α : EuclideanSpace ℝ (Fin (k + 2)) →
        EuclideanSpace ℝ (Fin (k + 2)) [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      ContDiff ℝ 1 α → HasCompactSupport α → formIntegralOn H (extDeriv α) =
        s * formIntegralOn Set.univ (formPullback (equatorIncl (k + 1)) α)) :
    formIntegralOn (Metric.ball 0 1 ∩ H) (formPullback f κ) =
      formIntegralOn (Metric.ball 0 1) (formPullback (f ∘ equatorIncl (k + 1)) η) := by
  obtain ⟨α, hα_cd, hα_cs, hα_in, hα_out⟩ := exists_cutoff_formPullback hf hη hS hdisj
  have h1 : formIntegralOn (Metric.ball 0 1 ∩ H) (formPullback f κ) =
      s * formIntegralOn H (extDeriv α) := by
    rw [formIntegralOn_def, formIntegralOn_def, ← integral_const_mul, inter_comm,
      ← setIntegral_indicator isOpen_ball.measurableSet]
    refine setIntegral_congr_fun hH fun x hx ↦ ?_
    by_cases hxb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1
    · rw [Set.indicator_of_mem hxb, (hα_in x ⟨hxb, hHS hx⟩).2]; simp [hκ]
    · rw [Set.indicator_of_notMem hxb, (hα_out x hxb).2]; simp
  have h2 : formIntegralOn Set.univ (formPullback (equatorIncl (k + 1)) α) =
      formIntegralOn (Metric.ball 0 1) (formPullback (f ∘ equatorIncl (k + 1)) η) := by
    rw [formIntegralOn_def, formIntegralOn_def, Measure.restrict_univ,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
      rw [formPullback_comp η (hf.differentiable (by simp) _)
        (equatorIncl (k + 1)).differentiableAt, formPullback_apply_vec, formPullback_apply_vec,
        (hα_in _ ⟨by simpa [mem_ball_zero_iff] using hy, h0S y⟩).1]
    · intro y hy
      rw [formPullback_apply_vec, (hα_out _ (by simpa [mem_ball_zero_iff] using hy)).1]; simp
  rw [h1, hStokes α hα_cd hα_cs, h2, ← mul_assoc, ← sq, hs, one_mul]

end Helpers

/-! ### Explicit Closed Form for Sphere Embeddings and Non-Exactness -/

section AlexanderDuality

private lemma exists_closedForm_of_sphere_embedding_zero {m : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → EuclideanSpace ℝ (Fin m))
    (hf : Topology.IsEmbedding f) :
    ∃ κ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin 1]→L[ℝ] ℝ,
      ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ Disjoint (tsupport κ) (Set.range f) ∧
      (∀ x, extDeriv κ x = 0) ∧
      ∀ f_seq : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin m),
        (∀ i, ContDiff ℝ ∞ (f_seq i)) →
        TendstoUniformly (fun i (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) ↦
          f_seq i x.1) f atTop →
        ∃ i₀ : ℕ, ∀ i ≥ i₀,
          formIntegralOn (Metric.ball 0 1) (formPullback (f_seq i) κ) = 1 := by
  let pPos : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm]; simp⟩
  let pNeg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 (-1), by rw [mem_sphere_zero_iff_norm]; simp⟩
  have hp_ne : pPos ≠ pNeg := fun h ↦ by
    have h0 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ x.1 0) h
    simp [pPos, pNeg] at h0; norm_num at h0
  have hd_pos : 0 < dist (f pPos) (f pNeg) := dist_pos.2 fun h ↦ hp_ne (hf.injective h)
  let r : ℝ := dist (f pPos) (f pNeg) / 4; have hr_pos : 0 < r := by positivity
  let b : ContDiffBump (f pPos) := ⟨r, 2 * r, hr_pos, by linarith⟩
  let ω₀ := fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin m)) (Fin 0)
    (b y)
  have hω₀_cd : ContDiff ℝ ∞ ω₀ :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
      (F := ℝ) (ι := Fin 0)).contDiff.comp b.contDiff
  have hω₀_cs : HasCompactSupport ω₀ := b.hasCompactSupport.comp_left
    (g := ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin m)) (Fin 0))
    (by ext v; simp)
  have hκ_disj : Disjoint (tsupport (extDeriv ω₀)) (Set.range f) := by
    refine Set.disjoint_right.2 ?_; rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hx_cases : ⟨x, hx⟩ = pPos ∨ ⟨x, hx⟩ = pNeg := by
      rcases (show x 0 = 1 ∨ x 0 = -1 by
        simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs] using mem_sphere_zero_iff_norm.1 hx)
        with h1 | h1
      · exact Or.inl (Subtype.ext <| by ext i; fin_cases i; simp [pPos, h1])
      · exact Or.inr (Subtype.ext <| by ext i; fin_cases i; simp [pNeg, h1])
    rcases hx_cases with h | h <;> rw [h, notMem_tsupport_iff_eventuallyEq]
    · filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with z hz
      exact (extDeriv_eq_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        simp [ω₀, b.one_of_mem_closedBall (ball_subset_closedBall hw)])).trans
        (extDeriv_const_eq_zero
          (ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin m)) (Fin 0) 1) z)
    · have hfar : f pNeg ∈ (Metric.closedBall (f pPos) (2 * r))ᶜ := by
        rw [mem_compl_iff, mem_closedBall, dist_comm]; dsimp [r]; linarith
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hfar] with z hz
      exact (extDeriv_eq_of_eventuallyEq (by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
        have hbw : b w = 0 := b.zero_of_le_dist (by
          rw [mem_compl_iff, mem_closedBall] at hw; dsimp [b]; linarith)
        ext v; simp [ω₀, hbw])).trans (extDeriv_const_eq_zero 0 z)
  refine ⟨extDeriv ω₀, TauCeti.contDiff_extDeriv (r := (∞ : WithTop ℕ∞)) (p := (∞ : WithTop ℕ∞))
    hω₀_cd (by simp), hω₀_cs.extDeriv, hκ_disj,
    fun x ↦ congrFun (extDeriv_extDeriv (r := (∞ : WithTop ℕ∞)) hω₀_cd (by simp)) x,
    fun f_seq hf_seq htend ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 (Metric.tendstoUniformly_iff.1 htend r hr_pos)
  refine ⟨i₀, fun i hi ↦ ?_⟩
  let e₁ : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t ↦ EuclideanSpace.single 0 t, invFun := fun x ↦ x 0,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by ext j; fin_cases j; simp,
      map_add' := fun _ _ ↦ by ext j; fin_cases j; simp,
      map_smul' := fun _ _ ↦ by ext j; fin_cases j; simp, norm_map' := fun _ ↦ by simp }
  let g : ℝ → ℝ := fun t ↦ b (f_seq i (e₁ t))
  have hg_cd : ContDiff ℝ ∞ g := b.contDiff.comp ((hf_seq i).comp e₁.contDiff)
  have hch : formIntegralOn (Metric.ball 0 1) (formPullback (f_seq i) (extDeriv ω₀)) =
      ∫ t in Ioo (-1 : ℝ) 1, deriv g t := by
    rw [formIntegralOn_def,
      ← e₁.measurePreserving.setIntegral_preimage_emb e₁.toHomeomorph.measurableEmbedding,
      show e₁ ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 = Ioo (-1 : ℝ) 1 by
        ext t; simp [e₁, abs_lt]]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have hvec : (fun j : Fin 1 ↦ fderiv ℝ (f_seq i) (e₁ t)
        (EuclideanSpace.basisFun (Fin 1) ℝ j)) = ![fderiv ℝ (f_seq i) (e₁ t) (e₁ 1)] := by
      ext j; fin_cases j; simp [e₁, EuclideanSpace.basisFun_apply]
    rw [formPullback_apply_vec, hvec, show extDeriv ω₀ (f_seq i (e₁ t))
      ![fderiv ℝ (f_seq i) (e₁ t) (e₁ 1)] = fderiv ℝ (b : EuclideanSpace ℝ (Fin m) → ℝ)
        (f_seq i (e₁ t)) (fderiv ℝ (f_seq i) (e₁ t) (e₁ 1)) by simp [ω₀, extDeriv_constOfIsEmpty]]
    have hd1 : HasDerivAt (fun s : ℝ ↦ e₁ s) (e₁ 1) t := by simpa using e₁.hasFDerivAt.hasDerivAt
    exact (((b.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (((hf_seq i).differentiable (by simp) (e₁ t)).hasFDerivAt.comp_hasDerivAt t hd1)).deriv.symm
  rw [hch, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hg_cd.differentiable (by simp) t)
      ((hg_cd.continuous_deriv (by simp)).intervalIntegrable (-1) 1)]
  dsimp only [g]
  rw [b.one_of_mem_closedBall (mem_closedBall.2 (by
      change dist (f_seq i pPos.1) (f pPos) ≤ r; rw [dist_comm]; exact (hi₀ i hi pPos).le)),
    b.zero_of_le_dist (by
      change 2 * r ≤ dist (f_seq i pNeg.1) (f pPos)
      have htri := dist_triangle (f pPos) (f_seq i pNeg.1) (f pNeg)
      rw [dist_comm (f pPos) (f_seq i pNeg.1), dist_comm (f_seq i pNeg.1) (f pNeg)] at htri
      dsimp [r] at *; linarith [hi₀ i hi pNeg]), sub_zero]

/-- For every topological embedding `f : S^k → ℝ^m` (`k < m`), there exists a closed, compactly
supported smooth `(k + 1)`-form `κ` on `ℝ^m \ f(S^k)` whose pullback along any smooth sequence
converging uniformly to `f` on `S^k` integrates to `1` over `B^{k+1}` for all sufficiently large
indices. -/
theorem exists_closedForm_of_sphere_embedding {k m : ℕ} (hkm : k < m)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → EuclideanSpace ℝ (Fin m))
    (hf : Topology.IsEmbedding f) :
    ∃ κ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ Disjoint (tsupport κ) (Set.range f) ∧
      (∀ x, extDeriv κ x = 0) ∧
      ∀ f_seq : ℕ → EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin m),
        (∀ i, ContDiff ℝ ∞ (f_seq i)) →
        TendstoUniformly (fun i (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ↦
          f_seq i x.1) f atTop →
        ∃ i₀ : ℕ, ∀ i ≥ i₀,
          formIntegralOn (Metric.ball 0 1) (formPullback (f_seq i) κ) = 1 := by
  induction k with
  | zero => exact exists_closedForm_of_sphere_embedding_zero f hf
  | succ k ih =>
    let ιS : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 := fun x ↦
      ⟨equatorIncl (k + 1) x.1, by
        rw [mem_sphere_zero_iff_norm, norm_equatorIncl, ← mem_sphere_zero_iff_norm]; exact x.2⟩
    obtain ⟨κt, hκt_cd, hκt_cs, hκt_disj, hκt_closed, hκt_int⟩ := ih (Nat.lt_of_succ_lt hkm)
      (f ∘ ιS) (hf.comp (Isometry.isEmbedding fun x y ↦ isometry_equatorIncl (k + 1) x.1 y.1))
    let SPos : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :=
      {x | 0 ≤ x.1 (Fin.last (k + 1))}
    let SNeg : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :=
      {x | x.1 (Fin.last (k + 1)) ≤ 0}
    have hSPos : IsCompact SPos := (isClosed_le continuous_const
      ((EuclideanSpace.proj (Fin.last (k + 1))).continuous.comp continuous_subtype_val)).isCompact
    have hSNeg : IsCompact SNeg := (isClosed_le
      ((EuclideanSpace.proj (Fin.last (k + 1))).continuous.comp continuous_subtype_val)
      continuous_const).isCompact
    let U : Fin 3 → Set (EuclideanSpace ℝ (Fin m)) :=
      ![(f '' SNeg)ᶜ, (f '' SPos)ᶜ, (tsupport κt)ᶜ]
    have hU_open : ∀ j : Fin 3, IsOpen (U j) := fun j ↦ by
      fin_cases j
      · exact (hSNeg.image hf.continuous).isClosed.isOpen_compl
      · exact (hSPos.image hf.continuous).isClosed.isOpen_compl
      · exact (isClosed_tsupport κt).isOpen_compl
    have hU_cover : (Set.univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ ⋃ j : Fin 3, U j := by
      intro y _; rw [mem_iUnion]
      by_cases h0 : y ∈ U 0; · exact ⟨0, h0⟩
      by_cases h1 : y ∈ U 1; · exact ⟨1, h1⟩
      refine ⟨2, ?_⟩
      simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        mem_compl_iff, not_not] at h0 h1 ⊢
      obtain ⟨a, ha_neg, rfl⟩ := h0; obtain ⟨b, hb_pos, hab⟩ := h1
      have hlast : a.1 (Fin.last (k + 1)) = 0 :=
        le_antisymm ha_neg ((hf.injective hab.symm) ▸ hb_pos)
      let x' : EuclideanSpace ℝ (Fin (k + 1)) :=
        WithLp.toLp 2 (fun j : Fin (k + 1) ↦ a.1 j.castSucc)
      have hx'_eq : equatorIncl (k + 1) x' = a.1 := by
        ext j; refine Fin.lastCases (by rw [equatorIncl_apply_last, hlast])
          (fun _ ↦ equatorIncl_apply_castSucc _ _ _) j
      exact Set.disjoint_right.1 hκt_disj ⟨⟨x', by
        rw [mem_sphere_zero_iff_norm, ← norm_equatorIncl (k + 1) x', hx'_eq,
          ← mem_sphere_zero_iff_norm]; exact a.2⟩,
        by simp only [Function.comp_apply]; congr 1; exact Subtype.ext hx'_eq⟩
    obtain ⟨ψ, hψ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) isClosed_univ U hU_open hU_cover
    let σ := fun y ↦ ψ 0 y • κt y; let δ := fun y ↦ ψ 1 y • κt y
    have hσ_cd : ContDiff ℝ ∞ σ := (contMDiff_iff_contDiff.1 (ψ 0).contMDiff).smul hκt_cd
    have hδ_cd : ContDiff ℝ ∞ δ := (contMDiff_iff_contDiff.1 (ψ 1).contMDiff).smul hκt_cd
    have hσ_cs : HasCompactSupport σ :=
      hκt_cs.of_isClosed_subset (isClosed_tsupport σ) (tsupport_smul_subset_right _ κt)
    have hsum_κt : σ + δ = κt := by
      ext y v
      have hψ2 : ψ 2 y • κt y = 0 := by
        by_cases hy : y ∈ tsupport (ψ 2)
        · simp [image_eq_zero_of_notMem_tsupport (hψ_sub 2 hy)]
        · simp [image_eq_zero_of_notMem_tsupport hy]
      have h1 : ψ 0 y + ψ 1 y + ψ 2 y = 1 := by
        have hs := ψ.sum_eq_one (mem_univ y)
        rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three] at hs; linarith
      have h2 : σ y + δ y = κt y := calc
        σ y + δ y = (ψ 0 y + ψ 1 y + ψ 2 y) • κt y := by
          simp only [σ, δ, add_smul, hψ2, add_zero]
        _ = κt y := by rw [h1, one_smul]
      exact congrArg (fun (η : _ [⋀^Fin (k + 1)]→L[ℝ] ℝ) ↦ η v) h2
    have hed_eq : ∀ y, extDeriv δ y = -extDeriv σ y := fun y ↦ by
      have hadd := extDeriv_add (hσ_cd.differentiable (by simp) y)
        (hδ_cd.differentiable (by simp) y)
      rw [hsum_κt, hκt_closed y] at hadd; exact eq_neg_of_add_eq_zero_right hadd.symm
    let κ := fun y ↦ (-1 : ℝ) ^ (k + 1) • extDeriv σ y
    have hκ_eq_δ : ∀ y, κ y = (-1 : ℝ) ^ (k + 2) • extDeriv δ y := fun y ↦ by
      simp only [κ, hed_eq y, smul_neg, pow_succ, mul_neg_one, neg_smul, neg_neg]
    have hσ_disj : Disjoint (tsupport σ) (f '' SNeg) :=
      Set.disjoint_left.2 fun _ hy ↦ hψ_sub 0 (tsupport_smul_subset_left _ κt hy)
    have hδ_disj : Disjoint (tsupport δ) (f '' SPos) :=
      Set.disjoint_left.2 fun _ hy ↦ hψ_sub 1 (tsupport_smul_subset_left _ κt hy)
    have hκ_disj : Disjoint (tsupport κ) (Set.range f) := by
      refine Set.disjoint_right.2 ?_; rintro _ ⟨x, rfl⟩
      rcases le_total 0 (x.1 (Fin.last (k + 1))) with hxpos | hxneg
      · have hn : f x ∉ tsupport (extDeriv δ) := fun h ↦
          Set.disjoint_right.1 hδ_disj ⟨x, hxpos, rfl⟩ (TauCeti.tsupport_extDeriv_subset h)
        rw [notMem_tsupport_iff_eventuallyEq] at hn ⊢
        filter_upwards [hn] with z hz; simp only [hκ_eq_δ z, hz, Pi.zero_apply, smul_zero]
      · have hn : f x ∉ tsupport (extDeriv σ) := fun h ↦
          Set.disjoint_right.1 hσ_disj ⟨x, hxneg, rfl⟩ (TauCeti.tsupport_extDeriv_subset h)
        rw [notMem_tsupport_iff_eventuallyEq] at hn ⊢
        filter_upwards [hn] with z hz; simp only [κ, hz, Pi.zero_apply, smul_zero]
    have hκ_cd : ContDiff ℝ ∞ κ := (TauCeti.contDiff_extDeriv
      (r := (∞ : WithTop ℕ∞)) (p := (∞ : WithTop ℕ∞)) hσ_cd (by simp)).const_smul _
    refine ⟨κ, hκ_cd, HasCompactSupport.of_support_subset_isCompact hσ_cs.extDeriv
      (fun _ hy ↦ subset_tsupport _ fun h0 ↦ hy (by simp [κ, h0])), hκ_disj,
      fun y ↦ by rw [show extDeriv κ y = (-1 : ℝ) ^ (k + 1) • extDeriv (extDeriv σ) y from
        TauCeti.extDeriv_smul_field _ _,
        congrFun (extDeriv_extDeriv (r := (∞ : WithTop ℕ∞)) hσ_cd (by simp)) y]; simp,
      fun f_seq hf_seq htend ↦ ?_⟩
    obtain ⟨i₁, hi₁⟩ := hκt_int (fun i ↦ f_seq i ∘ equatorIncl (k + 1))
      (fun i ↦ (hf_seq i).comp (equatorIncl (k + 1)).contDiff) (by
        rw [Metric.tendstoUniformly_iff] at htend ⊢
        intro ε hε; filter_upwards [htend ε hε] with i hi x; exact hi (ιS x))
    obtain ⟨ε₁, hε₁, hth₁⟩ := (hSPos.image hf.continuous).exists_thickening_subset_open
      (isClosed_tsupport δ).isOpen_compl (Set.disjoint_right.1 hδ_disj)
    obtain ⟨ε₂, hε₂, hth₂⟩ := (hSNeg.image hf.continuous).exists_thickening_subset_open
      (isClosed_tsupport σ).isOpen_compl (Set.disjoint_right.1 hσ_disj)
    obtain ⟨i₂, hi₂⟩ := Filter.eventually_atTop.1
      (Metric.tendstoUniformly_iff.1 htend (min ε₁ ε₂) (lt_min hε₁ hε₂))
    refine ⟨max i₁ i₂, fun i hi ↦ ?_⟩
    have hi2 : i₂ ≤ i := le_of_max_le_right hi
    have hIntPos := formIntegralOn_halfBall_eq_equator
      (H := {x | 0 < x (Fin.last (k + 1))}) (S := {x | 0 ≤ x (Fin.last (k + 1))}) (κ := κ)
      (by rw [← pow_mul, mul_comm (k + 2) 2, pow_mul]; norm_num)
      (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last (k + 1))).continuous).measurableSet
      (isClosed_le continuous_const (EuclideanSpace.proj (Fin.last (k + 1))).continuous)
      (fun _ hx ↦ Set.mem_ofPred.2 (le_of_lt (Set.mem_ofPred.1 hx))) (fun _ ↦ by simp) (hf_seq i)
      (hδ_cd.of_le (by simp))
      (Set.disjoint_left.2 fun _ ⟨x, ⟨hxs, hxpos⟩, hfx⟩ ↦ hth₁ (hfx ▸ Metric.mem_thickening_iff.2
        ⟨f ⟨x, hxs⟩, ⟨⟨x, hxs⟩, hxpos, rfl⟩,
          by rw [dist_comm]; exact (hi₂ i hi2 ⟨x, hxs⟩).trans_le (min_le_left ε₁ ε₂)⟩))
      hκ_eq_δ (fun _ hcd hcs ↦ formIntegralOn_upperHalfSpace_extDeriv hcd hcs)
    have hIntNeg := formIntegralOn_halfBall_eq_equator
      (H := {x | x (Fin.last (k + 1)) < 0}) (S := {x | x (Fin.last (k + 1)) ≤ 0}) (κ := κ)
      (by rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]; norm_num)
      (isOpen_lt (EuclideanSpace.proj (Fin.last (k + 1))).continuous continuous_const).measurableSet
      (isClosed_le (EuclideanSpace.proj (Fin.last (k + 1))).continuous continuous_const)
      (fun _ hx ↦ Set.mem_ofPred.2 (le_of_lt (Set.mem_ofPred.1 hx))) (fun _ ↦ by simp) (hf_seq i)
      (hσ_cd.of_le (by simp))
      (Set.disjoint_left.2 fun _ ⟨x, ⟨hxs, hxneg⟩, hfx⟩ ↦ hth₂ (hfx ▸ Metric.mem_thickening_iff.2
        ⟨f ⟨x, hxs⟩, ⟨⟨x, hxs⟩, hxneg, rfl⟩,
          by rw [dist_comm]; exact (hi₂ i hi2 ⟨x, hxs⟩).trans_le (min_le_right ε₁ ε₂)⟩))
      (fun _ ↦ rfl) (fun _ hcd hcs ↦ formIntegralOn_lowerHalfSpace_extDeriv hcd hcs)
    have hInt_pb : ∀ {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
        (η : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin d]→L[ℝ] ℝ),
        ContDiff ℝ ∞ g → ContDiff ℝ ∞ η →
        IntegrableOn (fun y ↦ formPullback g η y (EuclideanSpace.basisFun (Fin d) ℝ))
          (Metric.ball 0 1) := fun g η hg hη ↦
      (((ContinuousAlternatingMap.apply ℝ _ ℝ _).continuous.comp
        (contDiff_formPullback (r := (⊤ : ℕ∞)) hg hη).continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    rw [formIntegralOn_split_last isOpen_ball.measurableSet (hInt_pb _ _ (hf_seq i) hκ_cd),
      hIntPos, hIntNeg]
    have hg_cd := (hf_seq i).comp (equatorIncl (k + 1)).contDiff
    have hadd_int : formIntegralOn (Metric.ball 0 1)
        (formPullback (f_seq i ∘ equatorIncl (k + 1)) δ) +
        formIntegralOn (Metric.ball 0 1) (formPullback (f_seq i ∘ equatorIncl (k + 1)) σ) =
        formIntegralOn (Metric.ball 0 1) (formPullback (f_seq i ∘ equatorIncl (k + 1)) κt) := by
      rw [formIntegralOn_def, formIntegralOn_def, formIntegralOn_def,
        ← integral_add (hInt_pb _ _ hg_cd hδ_cd) (hInt_pb _ _ hg_cd hσ_cd)]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun y _ ↦ ?_
      rw [← hsum_κt, formPullback_add]
      simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply]; ring
    rw [hadd_int]; exact hi₁ i (le_of_max_le_left hi)

/-- Any form `κ` satisfying the uniform-approximation integral property for a sphere embedding
`f : S^k → ℝ^m` is not exact in compactly supported cohomology on `ℝ^m \ f(S^k)`. -/
theorem not_exact_closedForm_of_sphere_embedding {k m : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → EuclideanSpace ℝ (Fin m))
    (hf : Topology.IsEmbedding f)
    (κ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (hκ : ∀ f_seq : ℕ → EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin m),
      (∀ i, ContDiff ℝ ∞ (f_seq i)) →
      TendstoUniformly (fun i (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ↦
        f_seq i x.1) f atTop →
      ∃ i₀ : ℕ, ∀ i ≥ i₀,
        formIntegralOn (Metric.ball 0 1) (formPullback (f_seq i) κ) = 1) :
    ¬ ∃ η : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ,
      ContDiff ℝ 1 η ∧ HasCompactSupport η ∧ Disjoint (tsupport η) (Set.range f) ∧
      extDeriv η = κ := by
  rintro ⟨η, hη_cd, _hη_cs, hη_disj, rfl⟩
  obtain ⟨f_seq, hf_seq, htend⟩ := exists_smooth_approx_sphere f hf.continuous
  obtain ⟨i₁, hi₁⟩ := hκ f_seq hf_seq htend
  obtain ⟨ε, hε, hth⟩ := (isCompact_range hf.continuous).exists_thickening_subset_open
    (isClosed_tsupport η).isOpen_compl (Set.disjoint_right.1 hη_disj)
  obtain ⟨i₂, hi₂⟩ := Filter.eventually_atTop.1 (Metric.tendstoUniformly_iff.1 htend ε hε)
  let i := max i₁ i₂
  obtain ⟨β, hβ_cd, hβ_cs, hβ_in, hβ_out⟩ := exists_cutoff_formPullback (hf_seq i) hη_cd
    isClosed_univ (Set.disjoint_left.2 fun _ ⟨x, ⟨hxs, _⟩, hfx⟩ ↦ hth (hfx ▸
      Metric.mem_thickening_iff.2 ⟨f ⟨x, hxs⟩, ⟨⟨x, hxs⟩, rfl⟩,
        by rw [dist_comm]; exact hi₂ i (le_max_right i₁ i₂) ⟨x, hxs⟩⟩))
  have h0 : formIntegralOn (Metric.ball 0 1) (formPullback (f_seq i) (extDeriv η)) = 0 := by
    rw [← formIntegralOn_univ_extDeriv hβ_cd hβ_cs, formIntegralOn_def, formIntegralOn_def,
      Measure.restrict_univ]; symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball 0 1)
      (fun x hx ↦ by rw [(hβ_out x hx).2]; simp)]
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦
      by rw [(hβ_in x ⟨hx, mem_univ x⟩).2]
  linarith [hi₁ i (le_max_left i₁ i₂)]

end AlexanderDuality

end Papers.arxiv_2303_12960
