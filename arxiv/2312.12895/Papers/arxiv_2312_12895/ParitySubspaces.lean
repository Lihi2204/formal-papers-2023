module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.DunklMeasure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# `L^2` Parity Operators and Unitary Subspace Decomposition

Formalization of the `L^2(ℝ, |x|^{2ν} dx)` reflection operator, orthogonal parity projectors, and
unitary decomposition `H = H_+ ⊕ H_-` onto weighted half-line Bessel `L^2` spaces from Sections 1
and 5 (`\eqref{Rdef}`, `\eqref{Projectors}`, `\eqref{Pprop}`, `\eqref{Hpm}`) of Georg Junker,
*"On the Path Integral Formulation of Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`),
under standard Lean axioms.

## Main declarations

* `dunklReflection`: unitary reflection operator on `Lp ℂ 2 (dunklMeasure ν)`.
* `dunklEvenProj`, `dunklOddProj`: bounded self-adjoint orthogonal parity projectors.
* `evenSubspace`, `oddSubspace`: closed orthogonal parity subspaces `H_+ ⟂ H_-`.
* `dunklParityEquiv`, `evenSubspaceEquiv`, `oddSubspaceEquiv`: unitary isometries to
  `L^2((0, ∞), x^{2ν} dx)` and `L^2((0, ∞), x^{2ν+2} dx)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2312_12895

private theorem dunkl_reflection_involution (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    Lp.compMeasurePreserving Neg.neg (measurePreserving_neg_dunklMeasure ν)
      (Lp.compMeasurePreserving Neg.neg (measurePreserving_neg_dunklMeasure ν) f) = f := by
  ext
  have h1 := Lp.coeFn_compMeasurePreserving
    (Lp.compMeasurePreserving Neg.neg (measurePreserving_neg_dunklMeasure ν) f)
    (measurePreserving_neg_dunklMeasure ν)
  have h2 := (measurePreserving_neg_dunklMeasure ν).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_neg_dunklMeasure ν))
  filter_upwards [h1, h2] with y hy1 hy2; simpa [Function.comp_apply] using hy1.trans hy2

/-- Reflection operator on `L^2(ℝ, |x|^{2ν} dx)` as a unitary linear isometry equivalence
(`\eqref{Rdef}`). -/
def dunklReflection (ν : ℝ) :
    Lp ℂ 2 (dunklMeasure ν) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure ν) where
  toLinearEquiv :=
    { __ := Lp.compMeasurePreservingₗ ℂ Neg.neg (measurePreserving_neg_dunklMeasure ν)
      invFun := Lp.compMeasurePreservingₗ ℂ Neg.neg (measurePreserving_neg_dunklMeasure ν)
      left_inv := dunkl_reflection_involution ν
      right_inv := dunkl_reflection_involution ν }
  norm_map' f := Lp.norm_compMeasurePreserving f (measurePreserving_neg_dunklMeasure ν)

/-- Almost-everywhere evaluation of `dunklReflection`. -/
theorem dunklReflection_ae (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    ⇑(dunklReflection ν f) =ᵐ[dunklMeasure ν] fun x ↦ f (-x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_neg_dunklMeasure ν)

/-- `dunklReflection` is self-inverse (`R.symm = R`). -/
@[simp] theorem dunklReflection_symm_eq (ν : ℝ) :
    (dunklReflection ν).symm = dunklReflection ν := by ext; rfl

/-- `dunklReflection` is an involution on `L^2(dunklMeasure ν)`. -/
@[simp] theorem dunklReflection_apply_twice (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklReflection ν (dunklReflection ν f) = f := (dunklReflection ν).left_inv f

/-- `dunklReflection` is self-adjoint on `L^2(dunklMeasure ν)`. -/
theorem isSelfAdjoint_dunklReflection (ν : ℝ) :
    IsSelfAdjoint (dunklReflection ν).toLinearIsometry.toContinuousLinearMap := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [ContinuousLinearMap.coe_coe, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, L2.inner_def, RCLike.inner_apply]
  have h1 : (fun x ↦ g x * starRingEnd ℂ (dunklReflection ν f x)) =ᵐ[dunklMeasure ν]
      fun x ↦ g x * starRingEnd ℂ (f (-x)) :=
    (dunklReflection_ae ν f).mono fun x hx ↦ by simp [hx]
  have h2 : (fun x ↦ dunklReflection ν g x * starRingEnd ℂ (f x)) =ᵐ[dunklMeasure ν]
      fun x ↦ g (-x) * starRingEnd ℂ (f x) :=
    (dunklReflection_ae ν g).mono fun x hx ↦ by simp [hx]
  rw [integral_congr_ae h1, integral_congr_ae h2]
  conv_lhs =>
    rw [← integral_dunklMeasure_comp_neg ν (fun x ↦ g x * starRingEnd ℂ (f (-x)))]
  simp only [neg_neg]

/-- Bounded even parity projector `P_+ = (1/2)(1 + R)` on `L^2(dunklMeasure ν)`
(`\eqref{Projectors}`). -/
def dunklEvenProj (ν : ℝ) : Lp ℂ 2 (dunklMeasure ν) →L[ℂ] Lp ℂ 2 (dunklMeasure ν) :=
  (1 / 2 : ℂ) •
    (ContinuousLinearMap.id ℂ _ + (dunklReflection ν).toLinearIsometry.toContinuousLinearMap)

/-- Bounded odd parity projector `P_- = (1/2)(1 - R)` on `L^2(dunklMeasure ν)`
(`\eqref{Projectors}`). -/
def dunklOddProj (ν : ℝ) : Lp ℂ 2 (dunklMeasure ν) →L[ℂ] Lp ℂ 2 (dunklMeasure ν) :=
  (1 / 2 : ℂ) •
    (ContinuousLinearMap.id ℂ _ - (dunklReflection ν).toLinearIsometry.toContinuousLinearMap)

/-- Definitional unfolding of `dunklEvenProj`. -/
theorem dunklEvenProj_def (ν : ℝ) :
    dunklEvenProj ν = (1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ _ +
      (dunklReflection ν).toLinearIsometry.toContinuousLinearMap) := by rfl

/-- Definitional unfolding of `dunklOddProj`. -/
theorem dunklOddProj_def (ν : ℝ) :
    dunklOddProj ν = (1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ _ -
      (dunklReflection ν).toLinearIsometry.toContinuousLinearMap) := by rfl

/-- Pointwise evaluation of `dunklEvenProj` on `L^2(dunklMeasure ν)`. -/
@[simp] theorem dunklEvenProj_apply (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklEvenProj ν f = (1 / 2 : ℂ) • (f + dunklReflection ν f) := by rfl

/-- Pointwise evaluation of `dunklOddProj` on `L^2(dunklMeasure ν)`. -/
@[simp] theorem dunklOddProj_apply (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklOddProj ν f = (1 / 2 : ℂ) • (f - dunklReflection ν f) := by rfl

/-- Almost-everywhere evaluation of `dunklEvenProj`. -/
theorem dunklEvenProj_ae (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    ⇑(dunklEvenProj ν f) =ᵐ[dunklMeasure ν] evenProj f := by
  rw [dunklEvenProj_apply]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (f + dunklReflection ν f),
    Lp.coeFn_add f (dunklReflection ν f), dunklReflection_ae ν f] with x hsm hadd hr
  rw [hsm, Pi.smul_apply, hadd, Pi.add_apply, hr, evenProj_apply]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]

/-- Almost-everywhere evaluation of `dunklOddProj`. -/
theorem dunklOddProj_ae (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    ⇑(dunklOddProj ν f) =ᵐ[dunklMeasure ν] oddProj f := by
  rw [dunklOddProj_apply]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (f - dunklReflection ν f),
    Lp.coeFn_sub f (dunklReflection ν f), dunklReflection_ae ν f] with x hsm hsub hr
  rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, hr, oddProj_apply]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]

/-- `P_+ ∘ P_+ = P_+` on `L^2(dunklMeasure ν)` (`\eqref{Pprop}`). -/
@[simp] theorem dunklEvenProj_comp_self (ν : ℝ) :
    dunklEvenProj ν ∘L dunklEvenProj ν = dunklEvenProj ν := by
  ext1 f; simp only [ContinuousLinearMap.comp_apply, dunklEvenProj_apply, map_smul, map_add,
    dunklReflection_apply_twice, smul_add, smul_smul]
  norm_num; module

/-- `P_- ∘ P_- = P_-` on `L^2(dunklMeasure ν)` (`\eqref{Pprop}`). -/
@[simp] theorem dunklOddProj_comp_self (ν : ℝ) :
    dunklOddProj ν ∘L dunklOddProj ν = dunklOddProj ν := by
  ext1 f; simp only [ContinuousLinearMap.comp_apply, dunklOddProj_apply, map_smul, map_sub,
    dunklReflection_apply_twice, smul_sub, smul_smul]
  norm_num; module

/-- `P_+ ∘ P_- = 0` on `L^2(dunklMeasure ν)` (`\eqref{Pprop}`). -/
@[simp] theorem dunklEvenProj_comp_oddProj (ν : ℝ) :
    dunklEvenProj ν ∘L dunklOddProj ν = 0 := by
  ext1 f; simp only [ContinuousLinearMap.comp_apply, dunklEvenProj_apply, dunklOddProj_apply,
    zero_apply, map_smul, map_sub, dunklReflection_apply_twice,
    smul_sub, smul_add, smul_smul]
  module

/-- `P_- ∘ P_+ = 0` on `L^2(dunklMeasure ν)` (`\eqref{Pprop}`). -/
@[simp] theorem dunklOddProj_comp_evenProj (ν : ℝ) :
    dunklOddProj ν ∘L dunklEvenProj ν = 0 := by
  ext1 f; simp only [ContinuousLinearMap.comp_apply, dunklEvenProj_apply, dunklOddProj_apply,
    zero_apply, map_smul, map_add, dunklReflection_apply_twice,
    smul_sub, smul_add, smul_smul]
  module

/-- Completeness `P_+ + P_- = id` on `L^2(dunklMeasure ν)` (`\eqref{Pprop}`). -/
@[simp] theorem dunklEvenProj_add_oddProj (ν : ℝ) :
    dunklEvenProj ν + dunklOddProj ν = ContinuousLinearMap.id ℂ _ := by
  ext1 f; simp only [add_apply, dunklEvenProj_apply,
    dunklOddProj_apply, ContinuousLinearMap.id_apply]
  module

/-- `dunklEvenProj` is self-adjoint. -/
theorem isSelfAdjoint_dunklEvenProj (ν : ℝ) : IsSelfAdjoint (dunklEvenProj ν) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hR (a b : Lp ℂ 2 (dunklMeasure ν)) :
      ⟪dunklReflection ν a, b⟫_ℂ = ⟪a, dunklReflection ν b⟫_ℂ :=
    (isSelfAdjoint_dunklReflection ν).isSymmetric a b
  simp only [ContinuousLinearMap.coe_coe, dunklEvenProj_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, hR, hhalf]

/-- `dunklOddProj` is self-adjoint. -/
theorem isSelfAdjoint_dunklOddProj (ν : ℝ) : IsSelfAdjoint (dunklOddProj ν) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hR (a b : Lp ℂ 2 (dunklMeasure ν)) :
      ⟪dunklReflection ν a, b⟫_ℂ = ⟪a, dunklReflection ν b⟫_ℂ :=
    (isSelfAdjoint_dunklReflection ν).isSymmetric a b
  simp only [ContinuousLinearMap.coe_coe, dunklOddProj_apply, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, hR, hhalf]

/-- Orthogonality of even and odd projections in `L^2(dunklMeasure ν)`. -/
theorem inner_dunklEvenProj_oddProj (ν : ℝ) (f g : Lp ℂ 2 (dunklMeasure ν)) :
    ⟪dunklEvenProj ν f, dunklOddProj ν g⟫_ℂ = 0 := by
  have h0 : dunklEvenProj ν (dunklOddProj ν g) = 0 :=
    DFunLike.congr_fun (dunklEvenProj_comp_oddProj ν) g
  simpa [h0] using (isSelfAdjoint_dunklEvenProj ν).isSymmetric f (dunklOddProj ν g)

/-- Even subspace `H_+ = {f ∈ L^2(dunklMeasure ν) | R f = f}` (`\eqref{Hpm}`). -/
def evenSubspace (ν : ℝ) : Submodule ℂ (Lp ℂ 2 (dunklMeasure ν)) where
  carrier := {f | dunklReflection ν f = f}
  add_mem' ha hb := by change dunklReflection ν (_ + _) = _; rw [map_add, ha, hb]
  zero_mem' := by change dunklReflection ν 0 = 0; simp
  smul_mem' c f hf := by change dunklReflection ν (c • f) = c • f; rw [map_smul, hf]

/-- Odd subspace `H_- = {f ∈ L^2(dunklMeasure ν) | R f = -f}` (`\eqref{Hpm}`). -/
def oddSubspace (ν : ℝ) : Submodule ℂ (Lp ℂ 2 (dunklMeasure ν)) where
  carrier := {f | dunklReflection ν f = -f}
  add_mem' ha hb := by
    change dunklReflection ν (_ + _) = -(_ + _); rw [map_add, ha, hb, neg_add]
  zero_mem' := by change dunklReflection ν 0 = -0; simp
  smul_mem' c f hf := by
    change dunklReflection ν (c • f) = -(c • f); rw [map_smul, hf, smul_neg]

/-- Membership in `evenSubspace`. -/
@[simp] theorem mem_evenSubspace_iff (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    f ∈ evenSubspace ν ↔ dunklReflection ν f = f := by rfl

/-- Membership in `oddSubspace`. -/
@[simp] theorem mem_oddSubspace_iff (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    f ∈ oddSubspace ν ↔ dunklReflection ν f = -f := by rfl

/-- `dunklEvenProj ν f` lies in `evenSubspace ν`. -/
theorem dunklEvenProj_mem_evenSubspace (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklEvenProj ν f ∈ evenSubspace ν := by
  rw [mem_evenSubspace_iff, dunklEvenProj_apply, map_smul, map_add, dunklReflection_apply_twice,
    add_comm]

/-- `dunklOddProj ν f` lies in `oddSubspace ν`. -/
theorem dunklOddProj_mem_oddSubspace (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklOddProj ν f ∈ oddSubspace ν := by
  rw [mem_oddSubspace_iff, dunklOddProj_apply, map_smul, map_sub, dunklReflection_apply_twice,
    ← smul_neg, neg_sub]

/-- `f ∈ evenSubspace ν` iff `P_+ f = f`. -/
theorem mem_evenSubspace_iff_proj (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    f ∈ evenSubspace ν ↔ dunklEvenProj ν f = f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf ▸ dunklEvenProj_mem_evenSubspace ν f⟩
  rw [mem_evenSubspace_iff] at hf; rw [dunklEvenProj_apply, hf, ← two_smul ℂ, smul_smul]; norm_num

/-- `f ∈ oddSubspace ν` iff `P_- f = f`. -/
theorem mem_oddSubspace_iff_proj (ν : ℝ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    f ∈ oddSubspace ν ↔ dunklOddProj ν f = f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf ▸ dunklOddProj_mem_oddSubspace ν f⟩
  rw [mem_oddSubspace_iff] at hf
  rw [dunklOddProj_apply, hf, sub_neg_eq_add, ← two_smul ℂ, smul_smul]; norm_num

/-- Orthogonality `H_+ ⟂ H_-` (`\eqref{Hpm}`). -/
theorem evenSubspace_orthogonal_oddSubspace (ν : ℝ) : evenSubspace ν ⟂ oddSubspace ν := by
  intro f hf g hg
  rw [mem_evenSubspace_iff_proj] at hf; rw [mem_oddSubspace_iff_proj] at hg
  rw [← hf, ← hg, ← inner_conj_symm, inner_dunklEvenProj_oddProj, map_zero]

private theorem eq_zero_of_eq_neg_complex {E : Type*} [AddCommGroup E] [Module ℂ E] {x : E}
    (h : x = -x) : x = 0 :=
  (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).mp
    (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h)

/-- Direct-sum decomposition `H = H_+ ⊕ H_-` (`\eqref{Hpm}`). -/
theorem isCompl_evenSubspace_oddSubspace (ν : ℝ) :
    IsCompl (evenSubspace ν) (oddSubspace ν) := by
  refine ⟨disjoint_iff.mpr (Submodule.eq_bot_iff _ |>.mpr fun f hf ↦ ?_),
    codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun f ↦ ?_)⟩
  · exact eq_zero_of_eq_neg_complex (((mem_evenSubspace_iff ν f).mp hf.1).symm.trans
      ((mem_oddSubspace_iff ν f).mp hf.2))
  · have hadd : f = dunklEvenProj ν f + dunklOddProj ν f :=
      (DFunLike.congr_fun (dunklEvenProj_add_oddProj ν) f).symm
    rw [hadd]; exact Submodule.add_mem_sup (dunklEvenProj_mem_evenSubspace ν f)
      (dunklOddProj_mem_oddSubspace ν f)

private theorem L2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast

private theorem besselMeasure1DSub_ae_of_dunkl {ν α : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(dunklMeasure ν), P x) :
    ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub α), P x.val := by
  have hIoi : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), P x :=
    (hP.filter_mono (volume_absolutelyContinuous_dunklMeasure ν).ae_le).filter_mono
      (ae_mono Measure.restrict_le_self)
  have hac : besselMeasure1D α ≪ volume.restrict (Set.Ioi 0) := by
    rw [← besselMeasure1D_restrict_Ioi, besselMeasure1D_def,
      restrict_withDensity measurableSet_Ioi]
    exact withDensity_absolutelyContinuous _ _
  have hb : ∀ᵐ x ∂(besselMeasure1D α), P x := hIoi.filter_mono hac.ae_le
  rw [← map_coe_besselMeasure1DSub α] at hb
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).ae_map_iff.mp hb

private theorem dunkl_ae_of_besselMeasure1DSub {ν α : ℝ} {Q : PosHalfLine → Prop}
    (hQ : ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub α), Q x) :
    ∀ᵐ x ∂(dunklMeasure ν), ∀ hx : 0 < |x|, Q ⟨|x|, hx⟩ := by
  have hme : MeasurableEmbedding (Subtype.val : PosHalfLine → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.mp hQ)
  have hU0 : besselMeasure1D α (Subtype.val '' T) = 0 := by
    rw [← besselMeasure1DSub_apply α hTm, hT0]
  have hac : volume.restrict (Set.Ioi 0) ≪ besselMeasure1D α := by
    rw [← besselMeasure1D_restrict_Ioi, besselMeasure1D_def,
      restrict_withDensity measurableSet_Ioi]
    refine withDensity_absolutelyContinuous'
      (Measurable.ite measurableSet_Ioi
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const α))
        measurable_const).aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    simp [hx0, (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx0 α)).ne']
  have hU_vol : volume (Subtype.val '' T) = 0 := by
    have hsub : Subtype.val '' T ⊆ Set.Ioi 0 := by rintro _ ⟨y, _, rfl⟩; exact y.prop
    have h0 := hac hU0
    rwa [Measure.restrict_apply (hme.measurableSet_image.mpr hTm), inter_eq_left.mpr hsub] at h0
  have hU_neg : volume (Neg.neg ⁻¹' (Subtype.val '' T)) = 0 := by
    rw [← Measure.map_apply measurable_neg (hme.measurableSet_image.mpr hTm),
      (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq, hU_vol]
  have hN0 : dunklMeasure ν (({0} : Set ℝ) ∪ (Subtype.val '' T ∪ Neg.neg ⁻¹' (Subtype.val '' T))) =
      0 :=
    dunklMeasure_absolutelyContinuous ν (measure_union_null (by simp)
      (measure_union_null hU_vol hU_neg))
  filter_upwards [compl_mem_ae_iff.mpr hN0] with x hx hxabs
  have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl (by simp [h]))
  have habs : |x| ∉ Subtype.val '' T := by
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · rw [abs_of_neg hlt]; exact fun h ↦ hx (Or.inr (Or.inr h))
    · rw [abs_of_pos hgt]; exact fun h ↦ hx (Or.inr (Or.inl h))
  exact by_contra fun hQneg ↦ habs ⟨⟨|x|, hxabs⟩, hST hQneg, rfl⟩

private theorem integrable_besselMeasure1DSub_iff {α : ℝ} (g : PosHalfLine → ℂ) :
    Integrable (fun x : PosHalfLine ↦ ‖g x‖ ^ 2) (besselMeasure1DSub α) ↔
      IntegrableOn (fun x : ℝ ↦
        (x ^ α) * (if hx : x ∈ Set.Ioi (0 : ℝ) then ‖g ⟨x, hx⟩‖ ^ 2 else 0)) (Set.Ioi 0) := by
  have hme : MeasurableEmbedding (Subtype.val : PosHalfLine → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have h1 : Integrable (fun x : PosHalfLine ↦ ‖g x‖ ^ 2) (besselMeasure1DSub α) ↔
      Integrable (fun x : ℝ ↦ if hx : x ∈ Set.Ioi (0 : ℝ) then ‖g ⟨x, hx⟩‖ ^ 2 else 0)
        (besselMeasure1D α) := by
    rw [← map_coe_besselMeasure1DSub α, hme.integrable_map_iff]
    exact integrable_congr (ae_of_all _ fun x ↦ by simp [mem_Ioi.mp x.prop])
  have hm : Measurable fun x : ℝ ↦ if 0 < x then ENNReal.ofReal (x ^ α) else 0 :=
    Measurable.ite measurableSet_Ioi
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const α)) measurable_const
  rw [h1, ← besselMeasure1D_restrict_Ioi, besselMeasure1D_def,
    restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff_integrable_smul' hm
      (ae_of_all _ fun x ↦ by split_ifs <;> simp [ENNReal.ofReal_lt_top])]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  simp [hx0, ENNReal.toReal_ofReal (Real.rpow_nonneg hx0.le α), smul_eq_mul]

private def parityFstFun {ν : ℝ} (f : Lp ℂ 2 (dunklMeasure ν)) (x : PosHalfLine) : ℂ :=
  (Real.sqrt 2 : ℂ) * dunklEvenProj ν f x.val

private def paritySndFun {ν : ℝ} (f : Lp ℂ 2 (dunklMeasure ν)) (x : PosHalfLine) : ℂ :=
  ((Real.sqrt 2 : ℂ) / (x.val : ℂ)) * dunklOddProj ν f x.val

private theorem memLp_parityFstFun {ν : ℝ} (f : Lp ℂ 2 (dunklMeasure ν)) :
    MemLp (parityFstFun f) 2 (besselMeasure1DSub (2 * ν)) := by
  have hsm : StronglyMeasurable (parityFstFun f) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable (dunklEvenProj ν f)).comp_measurable
        continuous_subtype_val.measurable)
  rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable, integrable_besselMeasure1DSub_iff]
  have hint := (integrable_dunklMeasure_iff ν _).mp
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (dunklEvenProj ν f)))
  have hpos : IntegrableOn (fun x : ℝ ↦ (x ^ (2 * ν)) * ‖dunklEvenProj ν f x‖ ^ 2)
      (Set.Ioi 0) :=
    hint.integrableOn.congr_fun
      (fun x hx ↦ by simp [abs_of_pos (mem_Ioi.mp hx), smul_eq_mul]) measurableSet_Ioi
  have hmul : IntegrableOn (fun x : ℝ ↦ 2 * ((x ^ (2 * ν)) * ‖dunklEvenProj ν f x‖ ^ 2))
      (Set.Ioi 0) := hpos.const_mul 2
  refine hmul.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  simp only [parityFstFun, dite_eq_left hx, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem memLp_paritySndFun {ν : ℝ} (f : Lp ℂ 2 (dunklMeasure ν)) :
    MemLp (paritySndFun f) 2 (besselMeasure1DSub (2 * ν + 2)) := by
  have hsm : StronglyMeasurable (paritySndFun f) :=
    (continuous_const.div (Complex.continuous_ofReal.comp continuous_subtype_val)
      (fun x ↦ Complex.ofReal_ne_zero.mpr (mem_Ioi.mp x.prop).ne')).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable (dunklOddProj ν f)).comp_measurable
        continuous_subtype_val.measurable)
  rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable, integrable_besselMeasure1DSub_iff]
  have hint := (integrable_dunklMeasure_iff ν _).mp
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (dunklOddProj ν f)))
  have hpos : IntegrableOn (fun x : ℝ ↦ (x ^ (2 * ν)) * ‖dunklOddProj ν f x‖ ^ 2)
      (Set.Ioi 0) :=
    hint.integrableOn.congr_fun
      (fun x hx ↦ by simp [abs_of_pos (mem_Ioi.mp hx), smul_eq_mul]) measurableSet_Ioi
  have hmul : IntegrableOn (fun x : ℝ ↦ 2 * ((x ^ (2 * ν)) * ‖dunklOddProj ν f x‖ ^ 2))
      (Set.Ioi 0) := hpos.const_mul 2
  refine hmul.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := mem_Ioi.mp hx
  simp only [paritySndFun, dite_eq_left hx, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg hx0.le, mul_pow, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.rpow_add hx0, show x ^ (2 : ℝ) = x ^ (2 : ℕ) from Real.rpow_two x]
  field_simp [hx0.ne']

private theorem norm_sq_parityFstFun {ν : ℝ} (f : Lp ℂ 2 (dunklMeasure ν)) :
    ‖(memLp_parityFstFun f).toLp (parityFstFun f)‖ ^ 2 = ‖dunklEvenProj ν f‖ ^ 2 := by
  rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral (dunklEvenProj ν f)]
  have hL : ∫ x : PosHalfLine, ‖(memLp_parityFstFun f).toLp (parityFstFun f) x‖ ^ 2
      ∂(besselMeasure1DSub (2 * ν)) =
      (2 : ℝ) • ∫ x : PosHalfLine, ‖evenProj (⇑f) x.val‖ ^ 2 ∂(besselMeasure1DSub (2 * ν)) := by
    rw [← integral_smul]; refine integral_congr_ae ?_
    filter_upwards [(memLp_parityFstFun f).coeFn_toLp,
      besselMeasure1DSub_ae_of_dunkl (α := 2 * ν) (dunklEvenProj_ae ν f)] with x hx1 hx2
    simp only [hx1, parityFstFun, hx2, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      smul_eq_mul]
  have hmap : ∫ x : PosHalfLine, ‖evenProj (⇑f) x.val‖ ^ 2 ∂(besselMeasure1DSub (2 * ν)) =
      ∫ x, ‖evenProj (⇑f) x‖ ^ 2 ∂(besselMeasure1D (2 * ν)) := by
    rw [← map_coe_besselMeasure1DSub (2 * ν)]
    exact ((MeasurableEmbedding.subtype_coe measurableSet_Ioi).integral_map
      (fun x : ℝ ↦ ‖evenProj (⇑f) x‖ ^ 2)).symm
  have hev : IsEvenFun (fun x : ℝ ↦ ‖evenProj (⇑f) x‖ ^ 2) :=
    (isEvenFun_def _).mpr fun x ↦ by rw [(isEvenFun_def _).mp (isEvenFun_evenProj (⇑f)) x]
  rw [hL, hmap, ← integral_dunklMeasure_of_isEvenFun ν hev]
  exact integral_congr_ae ((dunklEvenProj_ae ν f).mono fun x hx ↦ by dsimp only; rw [hx])

private theorem norm_sq_paritySndFun {ν : ℝ} (f : Lp ℂ 2 (dunklMeasure ν)) :
    ‖(memLp_paritySndFun f).toLp (paritySndFun f)‖ ^ 2 = ‖dunklOddProj ν f‖ ^ 2 := by
  rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral (dunklOddProj ν f)]
  have hL : ∫ x : PosHalfLine, ‖(memLp_paritySndFun f).toLp (paritySndFun f) x‖ ^ 2
      ∂(besselMeasure1DSub (2 * ν + 2)) =
      ∫ x in Set.Ioi (0 : ℝ), (2 : ℝ) * (x ^ (2 * ν) * ‖oddProj (⇑f) x‖ ^ 2) := by
    have hL1 : ∫ x : PosHalfLine, ‖(memLp_paritySndFun f).toLp (paritySndFun f) x‖ ^ 2
        ∂(besselMeasure1DSub (2 * ν + 2)) =
        ∫ x : PosHalfLine, (2 : ℝ) * (x.val ^ (-2 : ℝ) * ‖oddProj (⇑f) x.val‖ ^ 2)
          ∂(besselMeasure1DSub (2 * ν + 2)) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_paritySndFun f).coeFn_toLp,
        besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2) (dunklOddProj_ae ν f)] with x hx1 hx2
      have hx0 : 0 < x.val := mem_Ioi.mp x.prop
      simp only [hx1, paritySndFun, hx2, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg hx0.le, mul_pow, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hx0.le, Real.rpow_two]; ring
    rw [hL1, integral_besselMeasure1DSub_eq_setIntegral (E := ℝ) (2 * ν + 2)
      (fun x : ℝ ↦ (2 : ℝ) * (x ^ (-2 : ℝ) * ‖oddProj (⇑f) x‖ ^ 2))]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := mem_Ioi.mp hx
    rw [smul_eq_mul, Real.rpow_add hx0, Real.rpow_neg hx0.le, Real.rpow_two]; field_simp [hx0.ne']
  have hmap : ∫ x in Set.Ioi (0 : ℝ), (2 : ℝ) * (x ^ (2 * ν) * ‖oddProj (⇑f) x‖ ^ 2) =
      (2 : ℝ) • ∫ x, ‖oddProj (⇑f) x‖ ^ 2 ∂(besselMeasure1D (2 * ν)) := by
    rw [integral_besselMeasure1D_eq_setIntegral, ← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [smul_eq_mul]
  have hev : IsEvenFun (fun x : ℝ ↦ ‖oddProj (⇑f) x‖ ^ 2) :=
    (isEvenFun_def _).mpr fun x ↦ by
      rw [(isOddFun_def _).mp (isOddFun_oddProj (⇑f)) x, norm_neg]
  rw [hL, hmap, ← integral_dunklMeasure_of_isEvenFun ν hev]
  exact integral_congr_ae ((dunklOddProj_ae ν f).mono fun x hx ↦ by dsimp only; rw [hx])

private def extPosFun (g : PosHalfLine → ℂ) : ℝ → ℂ :=
  Function.extend Subtype.val g (fun _ ↦ 0)

private theorem stronglyMeasurable_extPosFun {g : PosHalfLine → ℂ} (hg : StronglyMeasurable g) :
    StronglyMeasurable (extPosFun g) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Ioi).stronglyMeasurable_extend
    hg stronglyMeasurable_const

private theorem extPosFun_of_pos (g : PosHalfLine → ℂ) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    extPosFun g x = g ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply g (fun _ ↦ 0) ⟨x, hx⟩

private theorem extPosFun_of_nonpos (g : PosHalfLine → ℂ) {x : ℝ} (hx : x ≤ 0) :
    extPosFun g x = 0 :=
  Function.extend_apply' g (fun _ ↦ 0) x (fun ⟨y, _⟩ ↦ by linarith [mem_Ioi.mp y.prop])

private theorem memLp_extPosFun {ν : ℝ} (g : Lp ℂ 2 (besselMeasure1DSub (2 * ν))) :
    MemLp (extPosFun g) 2 (dunklMeasure ν) := by
  rw [memLp_two_iff_integrable_sq_norm
    (stronglyMeasurable_extPosFun (Lp.stronglyMeasurable g)).aestronglyMeasurable,
    integrable_dunklMeasure_iff]
  have hg := (integrable_besselMeasure1DSub_iff g).mp
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g))
  refine (integrable_congr (ae_of_all _ fun x ↦ ?_)).mp
    ((integrable_indicator_iff measurableSet_Ioi).mpr hg)
  by_cases hx : 0 < x
  · have hx' : x ∈ Set.Ioi (0 : ℝ) := hx
    rw [Set.indicator_of_mem hx', dite_eq_left hx', abs_of_pos hx, extPosFun_of_pos g hx',
      smul_eq_mul]
  · have hx' : x ∉ Set.Ioi (0 : ℝ) := hx
    rw [Set.indicator_of_notMem hx', extPosFun_of_nonpos g (not_lt.mp hx), norm_zero, zero_pow
      two_ne_zero, smul_zero]

private theorem memLp_mulXExtPosFun {ν : ℝ} (g : Lp ℂ 2 (besselMeasure1DSub (2 * ν + 2))) :
    MemLp (fun x : ℝ ↦ (x : ℂ) * extPosFun g x) 2 (dunklMeasure ν) := by
  have hsm : StronglyMeasurable (fun x : ℝ ↦ (x : ℂ) * extPosFun g x) :=
    Complex.continuous_ofReal.stronglyMeasurable.mul
      (stronglyMeasurable_extPosFun (Lp.stronglyMeasurable g))
  rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable, integrable_dunklMeasure_iff]
  have hg := (integrable_besselMeasure1DSub_iff g).mp
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g))
  refine (integrable_congr (ae_of_all _ fun x ↦ ?_)).mp
    ((integrable_indicator_iff measurableSet_Ioi).mpr hg)
  by_cases hx : 0 < x
  · have hx' : x ∈ Set.Ioi (0 : ℝ) := hx
    rw [Set.indicator_of_mem hx', dite_eq_left hx', smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, mul_pow, extPosFun_of_pos g hx',
      abs_of_pos hx, Real.rpow_add hx, show x ^ (2 : ℝ) = x ^ (2 : ℕ) from Real.rpow_two x]
    ring
  · have hx' : x ∉ Set.Ioi (0 : ℝ) := hx
    rw [Set.indicator_of_notMem hx', extPosFun_of_nonpos g (not_lt.mp hx), mul_zero, norm_zero,
      zero_pow two_ne_zero, smul_zero]

private def parityInvFun {ν : ℝ}
    (p : WithLp 2 (Lp ℂ 2 (besselMeasure1DSub (2 * ν)) ×
      Lp ℂ 2 (besselMeasure1DSub (2 * ν + 2)))) (x : ℝ) : ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) *
    ((extPosFun p.fst x + reflectionOp (extPosFun p.fst) x) +
      ((x : ℂ) * extPosFun p.snd x - reflectionOp (fun y ↦ (y : ℂ) * extPosFun p.snd y) x))

private theorem memLp_parityInvFun {ν : ℝ}
    (p : WithLp 2 (Lp ℂ 2 (besselMeasure1DSub (2 * ν)) ×
      Lp ℂ 2 (besselMeasure1DSub (2 * ν + 2)))) :
    MemLp (parityInvFun p) 2 (dunklMeasure ν) := by
  have hfun : parityInvFun p = (Real.sqrt 2 : ℂ)⁻¹ •
      ((extPosFun p.fst + (extPosFun p.fst ∘ Neg.neg)) +
        ((fun x : ℝ ↦ (x : ℂ) * extPosFun p.snd x) -
          ((fun x : ℝ ↦ (x : ℂ) * extPosFun p.snd x) ∘ Neg.neg))) := by
    ext x; simp [parityInvFun, reflectionOp_apply]
  rw [hfun]
  exact (((memLp_extPosFun p.fst).add ((memLp_extPosFun p.fst).comp_measurePreserving
    (measurePreserving_neg_dunklMeasure ν))).add
    ((memLp_mulXExtPosFun p.snd).sub ((memLp_mulXExtPosFun p.snd).comp_measurePreserving
      (measurePreserving_neg_dunklMeasure ν)))).const_smul ((Real.sqrt 2 : ℂ)⁻¹)

private theorem parity_left_inv {ν : ℝ} (f : Lp ℂ 2 (dunklMeasure ν)) :
    (memLp_parityInvFun (WithLp.toLp 2
      ((memLp_parityFstFun f).toLp (parityFstFun f),
       (memLp_paritySndFun f).toLp (paritySndFun f)))).toLp _ = f := by
  ext
  have hinv := (memLp_parityInvFun (WithLp.toLp 2
    ((memLp_parityFstFun f).toLp (parityFstFun f),
     (memLp_paritySndFun f).toLp (paritySndFun f)))).coeFn_toLp
  have hg1 := dunkl_ae_of_besselMeasure1DSub (ν := ν) (memLp_parityFstFun f).coeFn_toLp
  have hg2 := dunkl_ae_of_besselMeasure1DSub (ν := ν) (memLp_paritySndFun f).coeFn_toLp
  have he := dunklEvenProj_ae ν f
  have he_n := (measurePreserving_neg_dunklMeasure ν).quasiMeasurePreserving.ae_eq_comp he
  have ho := dunklOddProj_ae ν f
  have ho_n := (measurePreserving_neg_dunklMeasure ν).quasiMeasurePreserving.ae_eq_comp ho
  have h0 : ∀ᵐ x ∂(dunklMeasure ν), x ≠ (0 : ℝ) :=
    compl_mem_ae_iff.mpr (dunklMeasure_singleton_zero ν)
  filter_upwards [hinv, hg1, hg2, he, he_n, ho, ho_n, h0] with x hxinv hx1 hx2 hxe hxen hxo
    hxon hx0
  rw [hxinv, parityInvFun]
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hadd : evenProj (⇑f) x + oddProj (⇑f) x = f x := congrFun (evenProj_add_oddProj (⇑f)) x
  dsimp only [Function.comp_apply] at hxen hxon
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · have hxpos : 0 < -x := neg_pos.mpr hlt
    have hq1 : (memLp_parityFstFun f).toLp (parityFstFun f) ⟨-x, hxpos⟩ =
        parityFstFun f ⟨-x, hxpos⟩ := by
      simpa only [abs_of_neg hlt] using hx1 (abs_pos.mpr hx0)
    have hq2 : (memLp_paritySndFun f).toLp (paritySndFun f) ⟨-x, hxpos⟩ =
        paritySndFun f ⟨-x, hxpos⟩ := by
      simpa only [abs_of_neg hlt] using hx2 (abs_pos.mpr hx0)
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, reflectionOp_apply, extPosFun_of_nonpos _ hlt.le,
      extPosFun_of_pos _ hxpos, hq1, hq2, parityFstFun, paritySndFun, zero_add, mul_zero, zero_sub]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlt.ne
    rw [hxen, hxon, (isEvenFun_def _).mp (isEvenFun_evenProj (⇑f)) x,
      (isOddFun_def _).mp (isOddFun_oddProj (⇑f)) x, Complex.ofReal_neg]
    calc (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * evenProj (⇑f) x -
          (-(x : ℂ)) * (((Real.sqrt 2 : ℂ) / (-(x : ℂ))) * (-oddProj (⇑f) x)))
        = evenProj (⇑f) x + oddProj (⇑f) x := by field_simp [hs2, hx_ne]; ring
      _ = f x := hadd
  · have hq1 : (memLp_parityFstFun f).toLp (parityFstFun f) ⟨x, hgt⟩ =
        parityFstFun f ⟨x, hgt⟩ := by
      simpa only [abs_of_pos hgt] using hx1 (abs_pos.mpr hx0)
    have hq2 : (memLp_paritySndFun f).toLp (paritySndFun f) ⟨x, hgt⟩ =
        paritySndFun f ⟨x, hgt⟩ := by
      simpa only [abs_of_pos hgt] using hx2 (abs_pos.mpr hx0)
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, reflectionOp_apply, extPosFun_of_pos _ hgt,
      extPosFun_of_nonpos _ (neg_nonpos.mpr hgt.le), hq1, hq2, parityFstFun, paritySndFun,
      add_zero, mul_zero, sub_zero]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt.ne'
    rw [hxe, hxo]
    calc (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * evenProj (⇑f) x +
          (x : ℂ) * (((Real.sqrt 2 : ℂ) / (x : ℂ)) * oddProj (⇑f) x))
        = evenProj (⇑f) x + oddProj (⇑f) x := by field_simp [hs2, hx_ne]
      _ = f x := hadd

private theorem parity_right_inv {ν : ℝ}
    (p : WithLp 2 (Lp ℂ 2 (besselMeasure1DSub (2 * ν)) ×
      Lp ℂ 2 (besselMeasure1DSub (2 * ν + 2)))) :
    WithLp.toLp 2
      ((memLp_parityFstFun ((memLp_parityInvFun p).toLp (parityInvFun p))).toLp _,
       (memLp_paritySndFun ((memLp_parityInvFun p).toLp (parityInvFun p))).toLp _) = p := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [WithLp.ext_iff]; ext1
  · ext
    have h1 := (memLp_parityFstFun ((memLp_parityInvFun p).toLp (parityInvFun p))).coeFn_toLp
    have h2 := besselMeasure1DSub_ae_of_dunkl (α := 2 * ν)
      (dunklEvenProj_ae ν ((memLp_parityInvFun p).toLp (parityInvFun p)))
    have h3 := besselMeasure1DSub_ae_of_dunkl (α := 2 * ν) (memLp_parityInvFun p).coeFn_toLp
    have h3n := besselMeasure1DSub_ae_of_dunkl (α := 2 * ν)
      ((measurePreserving_neg_dunklMeasure ν).quasiMeasurePreserving.ae_eq_comp
        (memLp_parityInvFun p).coeFn_toLp)
    filter_upwards [h1, h2, h3, h3n] with x hx1 hx2 hx3 hx3n
    dsimp only [Function.comp_apply] at hx3n
    rw [WithLp.ofLp_toLp, hx1, parityFstFun, hx2, evenProj_apply, hx3, hx3n]
    simp only [parityInvFun, reflectionOp_apply, neg_neg, extPosFun_of_pos _ x.prop,
      extPosFun_of_nonpos _ (neg_nonpos.mpr (mem_Ioi.mp x.prop).le), add_zero, zero_add,
      mul_zero, sub_zero, zero_sub, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    change (Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * _) = p.fst x
    have hp : p.fst ⟨x.val, x.prop⟩ = p.fst x := rfl
    rw [hp]; field_simp [hs2]; ring
  · ext
    have h1 := (memLp_paritySndFun ((memLp_parityInvFun p).toLp (parityInvFun p))).coeFn_toLp
    have h2 := besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2)
      (dunklOddProj_ae ν ((memLp_parityInvFun p).toLp (parityInvFun p)))
    have h3 := besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2)
      (memLp_parityInvFun p).coeFn_toLp
    have h3n := besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2)
      ((measurePreserving_neg_dunklMeasure ν).quasiMeasurePreserving.ae_eq_comp
        (memLp_parityInvFun p).coeFn_toLp)
    filter_upwards [h1, h2, h3, h3n] with x hx1 hx2 hx3 hx3n
    dsimp only [Function.comp_apply] at hx3n
    have hx_ne : (x.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp x.prop).ne'
    rw [WithLp.ofLp_toLp, hx1, paritySndFun, hx2, oddProj_apply, hx3, hx3n]
    simp only [parityInvFun, reflectionOp_apply, neg_neg, extPosFun_of_pos _ x.prop,
      extPosFun_of_nonpos _ (neg_nonpos.mpr (mem_Ioi.mp x.prop).le), add_zero, zero_add,
      mul_zero, sub_zero, zero_sub, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    change ((Real.sqrt 2 : ℂ) / (x.val : ℂ)) * ((1 / 2 : ℂ) * _) = p.snd x
    have hp : p.snd ⟨x.val, x.prop⟩ = p.snd x := rfl
    rw [hp]; field_simp [hs2, hx_ne]; ring

private theorem parity_map_add {ν : ℝ} (f g : Lp ℂ 2 (dunklMeasure ν)) :
    WithLp.toLp 2 ((memLp_parityFstFun (f + g)).toLp (parityFstFun (f + g)),
      (memLp_paritySndFun (f + g)).toLp (paritySndFun (f + g))) =
    WithLp.toLp 2 ((memLp_parityFstFun f).toLp (parityFstFun f),
        (memLp_paritySndFun f).toLp (paritySndFun f)) +
      WithLp.toLp 2 ((memLp_parityFstFun g).toLp (parityFstFun g),
        (memLp_paritySndFun g).toLp (paritySndFun g)) := by
  rw [WithLp.ext_iff]; ext1
  · ext; have ha := besselMeasure1DSub_ae_of_dunkl (α := 2 * ν)
      (Lp.coeFn_add (dunklEvenProj ν f) (dunklEvenProj ν g))
    filter_upwards [(memLp_parityFstFun (f + g)).coeFn_toLp,
      (memLp_parityFstFun f).coeFn_toLp, (memLp_parityFstFun g).coeFn_toLp, ha,
      Lp.coeFn_add ((memLp_parityFstFun f).toLp (parityFstFun f))
        ((memLp_parityFstFun g).toLp (parityFstFun g))] with x hx1 hx2 hx3 hxa hxadd
    rw [WithLp.ofLp_toLp, WithLp.ofLp_add, Prod.fst_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      hx1, hxadd, Pi.add_apply, hx2, hx3, parityFstFun, parityFstFun, parityFstFun, map_add]
    rw [Pi.add_apply] at hxa; rw [hxa]; ring
  · ext; have ha := besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2)
      (Lp.coeFn_add (dunklOddProj ν f) (dunklOddProj ν g))
    filter_upwards [(memLp_paritySndFun (f + g)).coeFn_toLp,
      (memLp_paritySndFun f).coeFn_toLp, (memLp_paritySndFun g).coeFn_toLp, ha,
      Lp.coeFn_add ((memLp_paritySndFun f).toLp (paritySndFun f))
        ((memLp_paritySndFun g).toLp (paritySndFun g))] with x hx1 hx2 hx3 hxa hxadd
    rw [WithLp.ofLp_toLp, WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      hx1, hxadd, Pi.add_apply, hx2, hx3, paritySndFun, paritySndFun, paritySndFun, map_add]
    rw [Pi.add_apply] at hxa; rw [hxa]; ring

private theorem parity_map_smul {ν : ℝ} (c : ℂ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    WithLp.toLp 2 ((memLp_parityFstFun (c • f)).toLp (parityFstFun (c • f)),
      (memLp_paritySndFun (c • f)).toLp (paritySndFun (c • f))) =
    c • WithLp.toLp 2 ((memLp_parityFstFun f).toLp (parityFstFun f),
      (memLp_paritySndFun f).toLp (paritySndFun f)) := by
  rw [WithLp.ext_iff]; ext1
  · ext; have hs := besselMeasure1DSub_ae_of_dunkl (α := 2 * ν)
      (Lp.coeFn_smul c (dunklEvenProj ν f))
    filter_upwards [(memLp_parityFstFun (c • f)).coeFn_toLp,
      (memLp_parityFstFun f).coeFn_toLp, hs,
      Lp.coeFn_smul c ((memLp_parityFstFun f).toLp (parityFstFun f))] with x hx1 hx2 hxs hxsm
    rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, Prod.smul_fst, WithLp.ofLp_toLp,
      hx1, hxsm, Pi.smul_apply, hx2, parityFstFun, parityFstFun, map_smul]
    rw [Pi.smul_apply] at hxs; rw [hxs, smul_eq_mul, smul_eq_mul]; ring
  · ext; have hs := besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2)
      (Lp.coeFn_smul c (dunklOddProj ν f))
    filter_upwards [(memLp_paritySndFun (c • f)).coeFn_toLp,
      (memLp_paritySndFun f).coeFn_toLp, hs,
      Lp.coeFn_smul c ((memLp_paritySndFun f).toLp (paritySndFun f))] with x hx1 hx2 hxs hxsm
    rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, Prod.smul_snd, WithLp.ofLp_toLp,
      hx1, hxsm, Pi.smul_apply, hx2, paritySndFun, paritySndFun, map_smul]
    rw [Pi.smul_apply] at hxs; rw [hxs, smul_eq_mul, smul_eq_mul]; ring

private theorem parity_norm_map {ν : ℝ} (f : Lp ℂ 2 (dunklMeasure ν)) :
    ‖WithLp.toLp 2 ((memLp_parityFstFun f).toLp (parityFstFun f),
      (memLp_paritySndFun f).toLp (paritySndFun f))‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    norm_sq_parityFstFun, norm_sq_paritySndFun]
  have hsplit : f = dunklEvenProj ν f + dunklOddProj ν f :=
    (DFunLike.congr_fun (dunklEvenProj_add_oddProj ν) f).symm
  have hnorm_sq : ‖dunklEvenProj ν f + dunklOddProj ν f‖ ^ 2 =
      ‖dunklEvenProj ν f‖ ^ 2 + ‖dunklOddProj ν f‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_dunklEvenProj_oddProj, map_zero, mul_zero, add_zero]
  rw [← hnorm_sq, ← hsplit]

/-- Unitary parity decomposition (`\eqref{Hpm}`):
`L^2(ℝ, |x|^{2ν} dx) ≃ₗᵢ[ℂ] L^2((0, ∞), x^{2ν} dx) ⊕₂ L^2((0, ∞), x^{2ν+2} dx)`,
sending `f` to `((√2) P_+ f|_{>0}, (√2) (P_- f / x)|_{>0})`. -/
def dunklParityEquiv (ν : ℝ) (_hν : -1 / 2 < ν) :
    Lp ℂ 2 (dunklMeasure ν) ≃ₗᵢ[ℂ]
      WithLp 2 (Lp ℂ 2 (besselMeasure1DSub (2 * ν)) ×
        Lp ℂ 2 (besselMeasure1DSub (2 * ν + 2))) where
  toFun f := WithLp.toLp 2
    ((memLp_parityFstFun f).toLp (parityFstFun f),
     (memLp_paritySndFun f).toLp (paritySndFun f))
  invFun p := (memLp_parityInvFun p).toLp (parityInvFun p)
  map_add' := parity_map_add
  map_smul' c f := by simpa only [RingHom.id_apply] using parity_map_smul c f
  left_inv := parity_left_inv
  right_inv := parity_right_inv
  norm_map' := parity_norm_map

/-- Almost-everywhere evaluation of the even component of `dunklParityEquiv`. -/
theorem dunklParityEquiv_fst_ae (ν : ℝ) (hν : -1 / 2 < ν) (f : Lp ℂ 2 (dunklMeasure ν)) :
    ⇑(dunklParityEquiv ν hν f).fst =ᵐ[besselMeasure1DSub (2 * ν)]
      fun x : PosHalfLine ↦ (Real.sqrt 2 : ℂ) * dunklEvenProj ν f x.val :=
  (memLp_parityFstFun f).coeFn_toLp

/-- Almost-everywhere evaluation of the odd component of `dunklParityEquiv`. -/
theorem dunklParityEquiv_snd_ae (ν : ℝ) (hν : -1 / 2 < ν) (f : Lp ℂ 2 (dunklMeasure ν)) :
    ⇑(dunklParityEquiv ν hν f).snd =ᵐ[besselMeasure1DSub (2 * ν + 2)]
      fun x : PosHalfLine ↦ ((Real.sqrt 2 : ℂ) / (x.val : ℂ)) * dunklOddProj ν f x.val :=
  (memLp_paritySndFun f).coeFn_toLp

/-- Action of `dunklParityEquiv` on `dunklReflection`. -/
theorem dunklParityEquiv_reflection (ν : ℝ) (hν : -1 / 2 < ν)
    (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklParityEquiv ν hν (dunklReflection ν f) =
      WithLp.toLp 2 ((dunklParityEquiv ν hν f).fst, -(dunklParityEquiv ν hν f).snd) := by
  have hev : dunklEvenProj ν (dunklReflection ν f) = dunklEvenProj ν f := by
    rw [dunklEvenProj_apply, dunklEvenProj_apply, dunklReflection_apply_twice, add_comm]
  have hodd : dunklOddProj ν (dunklReflection ν f) = -dunklOddProj ν f := by
    rw [dunklOddProj_apply, dunklOddProj_apply, dunklReflection_apply_twice, ← smul_neg, neg_sub]
  rw [WithLp.ext_iff]; ext1
  · ext; filter_upwards [dunklParityEquiv_fst_ae ν hν (dunklReflection ν f),
      dunklParityEquiv_fst_ae ν hν f] with x hx1 hx2
    change (dunklParityEquiv ν hν (dunklReflection ν f)).fst x =
      (dunklParityEquiv ν hν f).fst x
    rw [hx1, hx2, hev]
  · ext; have hae := besselMeasure1DSub_ae_of_dunkl (α := 2 * ν + 2)
      (Lp.coeFn_neg (dunklOddProj ν f))
    filter_upwards [dunklParityEquiv_snd_ae ν hν (dunklReflection ν f),
      dunklParityEquiv_snd_ae ν hν f,
      Lp.coeFn_neg (dunklParityEquiv ν hν f).snd, hae] with x hx1 hx2 hneg hno
    change (dunklParityEquiv ν hν (dunklReflection ν f)).snd x =
      (-(dunklParityEquiv ν hν f).snd) x
    rw [hx1, hneg, Pi.neg_apply, hx2, hodd, hno, Pi.neg_apply, mul_neg]

private theorem evenSubspace_snd_zero {ν : ℝ} (hν : -1 / 2 < ν) (f : evenSubspace ν) :
    (dunklParityEquiv ν hν f.1).snd = 0 := by
  have hR := congrArg WithLp.snd (dunklParityEquiv_reflection ν hν f.1)
  rw [(mem_evenSubspace_iff ν f.1).mp f.2, WithLp.toLp_snd] at hR
  exact eq_zero_of_eq_neg_complex hR

private theorem oddSubspace_fst_zero {ν : ℝ} (hν : -1 / 2 < ν) (f : oddSubspace ν) :
    (dunklParityEquiv ν hν f.1).fst = 0 := by
  have hR := congrArg WithLp.fst (dunklParityEquiv_reflection ν hν f.1)
  rw [(mem_oddSubspace_iff ν f.1).mp f.2, map_neg, WithLp.neg_fst] at hR
  change -((dunklParityEquiv ν hν f.1).fst) = (dunklParityEquiv ν hν f.1).fst at hR
  exact eq_zero_of_eq_neg_complex hR.symm

/-- Isometry between the even subspace `H_+` and `L^2((0, ∞), x^{2ν} dx)` (`\eqref{Hpm}`). -/
def evenSubspaceEquiv (ν : ℝ) (hν : -1 / 2 < ν) :
    evenSubspace ν ≃ₗᵢ[ℂ] Lp ℂ 2 (besselMeasure1DSub (2 * ν)) where
  toFun f := (dunklParityEquiv ν hν f.1).fst
  invFun g := ⟨(dunklParityEquiv ν hν).symm (WithLp.toLp 2 (g, 0)), by
    rw [mem_evenSubspace_iff]; apply (dunklParityEquiv ν hν).injective
    rw [dunklParityEquiv_reflection, (dunklParityEquiv ν hν).apply_symm_apply]; simp⟩
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv f := by
    ext1
    have hp : WithLp.toLp 2 ((dunklParityEquiv ν hν f.1).fst, 0) = dunklParityEquiv ν hν f.1 := by
      rw [WithLp.ext_iff]; ext1 <;> simp [evenSubspace_snd_zero hν f]
    simpa using congrArg (dunklParityEquiv ν hν).symm hp
  right_inv g := by
    have h := (dunklParityEquiv ν hν).apply_symm_apply (WithLp.toLp 2 (g, 0))
    have hf := congrArg WithLp.fst h
    simp only [WithLp.toLp_fst] at hf; exact hf
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hn := (dunklParityEquiv ν hν).norm_map f.1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      evenSubspace_snd_zero hν f, norm_zero, zero_pow two_ne_zero, add_zero] at hn
    exact hn

/-- Isometry between the odd subspace `H_-` and `L^2((0, ∞), x^{2ν+2} dx)` (`\eqref{Hpm}`). -/
def oddSubspaceEquiv (ν : ℝ) (hν : -1 / 2 < ν) :
    oddSubspace ν ≃ₗᵢ[ℂ] Lp ℂ 2 (besselMeasure1DSub (2 * ν + 2)) where
  toFun f := (dunklParityEquiv ν hν f.1).snd
  invFun g := ⟨(dunklParityEquiv ν hν).symm (WithLp.toLp 2 (0, g)), by
    rw [mem_oddSubspace_iff]; apply (dunklParityEquiv ν hν).injective
    rw [dunklParityEquiv_reflection, map_neg, (dunklParityEquiv ν hν).apply_symm_apply]
    rw [WithLp.ext_iff]; ext1 <;> simp⟩
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv f := by
    ext1
    have hp : WithLp.toLp 2 (0, (dunklParityEquiv ν hν f.1).snd) = dunklParityEquiv ν hν f.1 := by
      rw [WithLp.ext_iff]; ext1 <;> simp [oddSubspace_fst_zero hν f]
    simpa using congrArg (dunklParityEquiv ν hν).symm hp
  right_inv g := by
    have h := (dunklParityEquiv ν hν).apply_symm_apply (WithLp.toLp 2 (0, g))
    have hs := congrArg WithLp.snd h
    simp only [WithLp.toLp_snd] at hs; exact hs
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hn := (dunklParityEquiv ν hν).norm_map f.1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      oddSubspace_fst_zero hν f, norm_zero, zero_pow two_ne_zero, zero_add] at hn
    exact hn

end Papers.arxiv_2312_12895

end
