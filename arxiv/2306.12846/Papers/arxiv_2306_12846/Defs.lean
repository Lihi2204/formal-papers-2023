module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "Reflection Representations
   of Coxeter Groups and Homology of Coxeter Graphs", arXiv:2306.12846v2,
   https://arxiv.org/abs/2306.12846v2, DOI: https://doi.org/10.1007/s10468-023-10242-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.GroupTheory.Coxeter.Geometric.Basic
public import TauCeti.GroupTheory.Coxeter.Graph
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.InvariantForm
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Reflections, reflection representations, and the standard geometric representation

This module formalizes the foundational definitions and basic properties from Hongsheng Hu's
*"Reflection Representations of Coxeter Groups and Homology of Coxeter Graphs"*
(`arXiv:2306.12846`), all proved under standard Lean axioms without finite-dimensionality
assumptions on ambient spaces:

* Reflections on arbitrary complex vector spaces (`IsReflectionFor`, `IsReflectionAt`,
  `IsReflection`), direct-sum decomposition `H ⊕ ℂ α`, uniqueness of the reflection hyperplane
  and reflection vector, equivalence with `Module.reflection`, involution property, invariant
  subspace membership, and transport along linear equivalences.
* Reflection representations (`IsReflectionRep`), generalized geometric representations
  (`IsGeneralizedGeometricRep`), and R-representations (`IsRRep`), their inclusions, equivalent
  non-proportionality characterization, transport along representation equivalences, and pullback
  along Coxeter quotient maps.
* Complexification of the standard geometric representation (`stdGeomRep`), its simple-root basis
  (`stdGeomBasis`), and its invariant symmetric bilinear form (`stdGeomForm`), matching the
  defining formulas and proving that `stdGeomRep` is a generalized geometric representation.
-/

public section

namespace Papers.arxiv_2306_12846

open scoped TensorProduct

section Reflections

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A linear endomorphism `T` of a complex vector space `V` is a reflection with reflection vector
`α` and reflection hyperplane `H` if `α ≠ 0`, `V ⧸ H` has dimension `1`, `T α = -α`, and `T` fixes
every vector in `H`. -/
def IsReflectionFor (T : Module.End ℂ V) (α : V) (H : Submodule ℂ V) : Prop :=
  α ≠ 0 ∧ Module.finrank ℂ (V ⧸ H) = 1 ∧ T α = -α ∧ ∀ v ∈ H, T v = v

/-- A linear endomorphism `T` is a reflection with reflection vector `α` if there exists a
reflection hyperplane `H` making `IsReflectionFor T α H` hold. -/
def IsReflectionAt (T : Module.End ℂ V) (α : V) : Prop :=
  ∃ H : Submodule ℂ V, IsReflectionFor T α H

/-- A linear endomorphism `T` is a reflection if there exist a reflection vector `α` and a
reflection hyperplane `H` such that `IsReflectionFor T α H`. -/
def IsReflection (T : Module.End ℂ V) : Prop :=
  ∃ (α : V) (H : Submodule ℂ V), IsReflectionFor T α H

theorem isReflectionFor_iff {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V} :
    IsReflectionFor T α H ↔
      α ≠ 0 ∧ Module.finrank ℂ (V ⧸ H) = 1 ∧ T α = -α ∧ ∀ v ∈ H, T v = v :=
  Iff.rfl

theorem isReflectionAt_iff {T : Module.End ℂ V} {α : V} :
    IsReflectionAt T α ↔ ∃ H : Submodule ℂ V, IsReflectionFor T α H :=
  Iff.rfl

theorem isReflection_iff {T : Module.End ℂ V} :
    IsReflection T ↔ ∃ (α : V) (H : Submodule ℂ V), IsReflectionFor T α H :=
  Iff.rfl

theorem isReflection_iff_exists_isReflectionAt {T : Module.End ℂ V} :
    IsReflection T ↔ ∃ α : V, IsReflectionAt T α :=
  ⟨fun ⟨α, H, h⟩ ↦ ⟨α, H, h⟩, fun ⟨α, H, h⟩ ↦ ⟨α, H, h⟩⟩

namespace IsReflectionFor

theorem ne_zero {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) : α ≠ 0 :=
  h.1

theorem finrank_quot_eq_one {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) : Module.finrank ℂ (V ⧸ H) = 1 :=
  h.2.1

theorem apply_self {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) : T α = -α :=
  h.2.2.1

theorem apply_of_mem {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) {v : V} (hv : v ∈ H) : T v = v :=
  h.2.2.2 v hv

theorem isReflectionAt {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) : IsReflectionAt T α :=
  ⟨H, h⟩

theorem isReflection {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) : IsReflection T :=
  ⟨α, H, h⟩

/-- Scaling a reflection vector by a nonzero complex scalar preserves `IsReflectionFor`. -/
theorem smul {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) {c : ℂ} (hc : c ≠ 0) :
    IsReflectionFor T (c • α) H :=
  ⟨smul_ne_zero hc h.ne_zero, h.finrank_quot_eq_one,
    by rw [map_smul, h.apply_self, smul_neg], h.2.2.2⟩

/-- A reflection vector cannot lie in its reflection hyperplane. -/
theorem notMem {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) : α ∉ H := by
  intro hmem
  have h1 : T α = α := h.apply_of_mem hmem
  have h2 : T α = -α := h.apply_self
  have hzero : (2 : ℂ) • α = 0 := by
    have heq : α = -α := h1.symm.trans h2
    rw [two_smul ℂ α]
    nth_rw 2 [heq]
    exact add_neg_cancel α
  rcases smul_eq_zero.mp hzero with htwo | hα
  · norm_num at htwo
  · exact h.ne_zero hα

/-- The reflection hyperplane and the line spanned by the reflection vector are complementary. -/
theorem isCompl {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) : IsCompl H (Submodule.span ℂ {α}) := by
  rw [isCompl_iff]
  refine ⟨Submodule.disjoint_span_singleton.mpr (fun hmem ↦ absurd hmem h.notMem), ?_⟩
  rw [codisjoint_iff, Submodule.eq_top_iff']
  intro v
  obtain ⟨q₀, _, hq⟩ := (_root_.finrank_eq_one_iff' (K := ℂ) (V := V ⧸ H)).mp h.finrank_quot_eq_one
  have hmkα : H.mkQ α ≠ 0 := by
    rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
    exact h.notMem
  obtain ⟨c₀, hc₀⟩ := hq (H.mkQ α)
  have hc₀_ne : c₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc₀
    exact hmkα hc₀.symm
  obtain ⟨c, hc⟩ := hq (H.mkQ v)
  have hker : v - (c * c₀⁻¹) • α ∈ H := by
    rw [← Submodule.ker_mkQ H, LinearMap.mem_ker, map_sub, map_smul, ← hc₀, smul_smul,
      mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one, hc, sub_self]
  simpa using Submodule.add_mem_sup hker (Submodule.smul_mem _ (c * c₀⁻¹)
    (Submodule.subset_span (Set.mem_singleton α)))

/-- Every vector decomposes as a sum of a vector in `H` and a scalar multiple of `α`. -/
theorem decomp {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) (v : V) :
    ∃ vH ∈ H, ∃ c : ℂ, v = vH + c • α := by
  have hsup : v ∈ H ⊔ Submodule.span ℂ {α} := by
    rw [h.isCompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨vH, hvH, w, hw, rfl⟩ := Submodule.mem_sup.mp hsup
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨vH, hvH, c, rfl⟩

/-- The reflection hyperplane equals the `+1`-eigenspace `ker (T - 1)`. -/
theorem unique_hyperplane {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) : H = LinearMap.ker (T - 1) := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
  refine ⟨fun hv ↦ h.apply_of_mem hv, fun hfix ↦ ?_⟩
  obtain ⟨vH, hvH, c, rfl⟩ := h.decomp v
  have hT : T (vH + c • α) = vH - c • α := by
    rw [map_add, map_smul, h.apply_of_mem hvH, h.apply_self, smul_neg, sub_eq_add_neg]
  have h2 : (2 * c) • α = 0 := by
    have hdiff : (vH + c • α) - (vH - c • α) = 0 := by
      rw [← hT, hfix, sub_self]
    rw [← hdiff]
    module
  rcases smul_eq_zero.mp h2 with hc | hα
  · have hc0 : c = 0 := by
      have : (2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hc).resolve_left this
    simp [hc0, hvH]
  · exact absurd hα h.ne_zero

theorem mem_hyperplane_iff {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) {v : V} : v ∈ H ↔ T v = v := by
  conv_lhs => rw [h.unique_hyperplane]
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]

theorem notMem_hyperplane_iff {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) {v : V} : v ∉ H ↔ T v ≠ v :=
  not_congr h.mem_hyperplane_iff

theorem coe_eq_fixedPoints {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) : (H : Set V) = {v : V | T v = v} := by
  ext v
  exact h.mem_hyperplane_iff

theorem hyperplane_unique {T : Module.End ℂ V} {α α' : V} {H H' : Submodule ℂ V}
    (h : IsReflectionFor T α H) (h' : IsReflectionFor T α' H') : H = H' :=
  h.unique_hyperplane.trans h'.unique_hyperplane.symm

/-- A reflection is an involution. -/
theorem mul_self_eq_one {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) : T * T = 1 := by
  ext v
  obtain ⟨vH, hvH, c, rfl⟩ := h.decomp v
  rw [mul_apply_eq_comp, one_apply_eq_self, map_add, map_smul, h.apply_of_mem hvH,
    h.apply_self, smul_neg, map_add, map_neg, map_smul, h.apply_of_mem hvH, h.apply_self,
    smul_neg, neg_neg]

end IsReflectionFor

namespace IsReflectionAt

theorem ne_zero {T : Module.End ℂ V} {α : V} (h : IsReflectionAt T α) : α ≠ 0 :=
  let ⟨_, hH⟩ := h
  hH.ne_zero

theorem apply_self {T : Module.End ℂ V} {α : V} (h : IsReflectionAt T α) : T α = -α :=
  let ⟨_, hH⟩ := h
  hH.apply_self

theorem isReflection {T : Module.End ℂ V} {α : V} (h : IsReflectionAt T α) : IsReflection T :=
  let ⟨H, hH⟩ := h
  ⟨α, H, hH⟩

theorem smul {T : Module.End ℂ V} {α : V} (h : IsReflectionAt T α) {c : ℂ} (hc : c ≠ 0) :
    IsReflectionAt T (c • α) :=
  let ⟨H, hH⟩ := h
  ⟨H, hH.smul hc⟩

theorem mul_self_eq_one {T : Module.End ℂ V} {α : V} (h : IsReflectionAt T α) : T * T = 1 :=
  let ⟨_, hH⟩ := h
  hH.mul_self_eq_one

theorem apply_apply {T : Module.End ℂ V} {α : V} (h : IsReflectionAt T α) (v : V) :
    T (T v) = v := by
  have := DFunLike.congr_fun h.mul_self_eq_one v
  simpa [mul_apply_eq_comp] using this

/-- The reflection vector of a reflection is unique up to a nonzero scalar multiple. -/
theorem unique_vector {T : Module.End ℂ V} {α α' : V}
    (h : IsReflectionAt T α) (h' : IsReflectionAt T α') :
    ∃ c : ℂˣ, α' = (c : ℂ) • α := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨_, hH'⟩ := h'
  obtain ⟨vH, hvH, a, ha⟩ := hH.decomp α'
  have hT : T α' = vH - a • α := by
    rw [ha, map_add, map_smul, hH.apply_of_mem hvH, hH.apply_self, smul_neg, sub_eq_add_neg]
  have h2vH : (2 : ℂ) • vH = 0 := by
    have hsum : T α' + α' = 0 := by rw [hH'.apply_self, neg_add_cancel]
    rw [hT, ha] at hsum
    rw [← hsum]
    module
  have hvH0 : vH = 0 := by
    rcases smul_eq_zero.mp h2vH with h2 | h0
    · norm_num at h2
    · exact h0
  rw [hvH0, zero_add] at ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact hH'.ne_zero ha
  exact ⟨Units.mk0 a ha0, ha⟩

/-- Every reflection `IsReflectionAt T α` arises from `Module.reflection hf` for a dual functional
`f` with `f α = 2`. -/
theorem exists_dual_eq_reflection {T : Module.End ℂ V} {α : V} (h : IsReflectionAt T α) :
    ∃ (f : Module.Dual ℂ V) (hf : f α = 2), T = (Module.reflection hf).toLinearMap := by
  obtain ⟨H, hH⟩ := h
  let i : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V α
  have hi : Function.Injective i := fun _ _ hxy ↦ smul_left_injective ℂ hH.ne_zero hxy
  have hcompl : IsCompl (LinearMap.range i) H := by
    rw [LinearMap.range_toSpanSingleton]
    exact hH.isCompl.symm
  let g : Module.Dual ℂ V := LinearMap.linearProjOfIsCompl H i hi hcompl
  let f : Module.Dual ℂ V := (2 : ℂ) • g
  have hgα : g α = 1 := by
    simpa [i] using LinearMap.linearProjOfIsCompl_apply_left H i hi hcompl 1
  have hf : f α = 2 := by
    simp [f, hgα]
  refine ⟨f, hf, ?_⟩
  ext v
  obtain ⟨vH, hvH, c, rfl⟩ := hH.decomp v
  have hgvH : g vH = 0 := LinearMap.linearProjOfIsCompl_apply_right' H i hi hcompl vH hvH
  have hfvH : f vH = 0 := by simp [f, hgvH]
  rw [map_add, map_smul, hH.apply_of_mem hvH, hH.apply_self]
  simp only [LinearEquiv.coe_toLinearMap, Module.reflection_apply, map_add, map_smul, hfvH, hf,
    zero_smul, sub_zero, smul_neg]
  module

/-- For any reflection with reflection vector `α` and any `v : V`, `v - T v ∈ ℂ α`. -/
theorem sub_apply_mem_span {T : Module.End ℂ V} {α : V} (h : IsReflectionAt T α) (v : V) :
    v - T v ∈ Submodule.span ℂ {α} := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨vH, hvH, c, rfl⟩ := hH.decomp v
  have hsub : (vH + c • α) - T (vH + c • α) = (2 * c) • α := by
    rw [map_add, map_smul, hH.apply_of_mem hvH, hH.apply_self, smul_neg]
    module
  rw [hsub]
  exact Submodule.smul_mem _ (2 * c) (Submodule.subset_span (Set.mem_singleton α))

theorem apply_sub_mem_span {T : Module.End ℂ V} {α : V} (h : IsReflectionAt T α) (v : V) :
    T v - v ∈ Submodule.span ℂ {α} := by
  rw [← neg_sub]
  exact Submodule.neg_mem _ (h.sub_apply_mem_span v)

theorem exists_sub_apply_eq_smul {T : Module.End ℂ V} {α : V} (h : IsReflectionAt T α) (v : V) :
    ∃ c : ℂ, v - T v = c • α := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h.sub_apply_mem_span v)
  exact ⟨c, hc.symm⟩

theorem exists_apply_sub_eq_smul {T : Module.End ℂ V} {α : V} (h : IsReflectionAt T α) (v : V) :
    ∃ c : ℂ, T v - v = c • α := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h.apply_sub_mem_span v)
  exact ⟨c, hc.symm⟩

theorem ne_self_iff_apply_sub_ne_zero {T : Module.End ℂ V} {α : V}
    (h : IsReflectionAt T α) (v : V) :
    T v ≠ v ↔ ∃ c : ℂ, c ≠ 0 ∧ v - T v = c • α := by
  constructor
  · intro hne
    obtain ⟨c, hc⟩ := h.exists_sub_apply_eq_smul v
    refine ⟨c, ?_, hc⟩
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hc
    exact hne hc.symm
  · rintro ⟨c, hc, hvc⟩ heq
    rw [heq, sub_self] at hvc
    rcases smul_eq_zero.mp hvc.symm with hc0 | hα0
    · exact hc hc0
    · exact h.ne_zero hα0

/-- If `U` is a `T`-invariant subspace containing a vector `v` not fixed by the reflection `T`,
then the reflection vector `α` lies in `U`. -/
theorem alpha_mem_of_not_fixed {T : Module.End ℂ V} {α : V} (h : IsReflectionAt T α)
    {U : Submodule ℂ V} (hU : ∀ x ∈ U, T x ∈ U) {v : V} (hv : v ∈ U) (hne : T v ≠ v) :
    α ∈ U := by
  obtain ⟨c, hc, hvc⟩ := (h.ne_self_iff_apply_sub_ne_zero v).mp hne
  have hsub : v - T v ∈ U := U.sub_mem hv (hU v hv)
  rw [hvc] at hsub
  have hsmul : c⁻¹ • (c • α) ∈ U := U.smul_mem c⁻¹ hsub
  simpa [hc] using hsmul

end IsReflectionAt

/-- Any `Module.reflection hf` over `ℂ` satisfies `IsReflectionFor` with hyperplane `ker f`. -/
theorem isReflectionFor_reflection {α : V} {f : Module.Dual ℂ V} (hf : f α = 2) :
    IsReflectionFor (Module.reflection hf).toLinearMap α (LinearMap.ker f) := by
  have hα : α ≠ 0 := by
    rintro rfl
    simp at hf
  have hsurj : Function.Surjective f := fun c ↦ ⟨(c / 2) • α, by simp [hf]⟩
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have heq : (V ⧸ LinearMap.ker f) ≃ₗ[ℂ] ℂ :=
    (LinearMap.quotKerEquivRange f).trans (LinearEquiv.ofTop (LinearMap.range f) hrange)
  have hdim : Module.finrank ℂ (V ⧸ LinearMap.ker f) = 1 := by
    rw [heq.finrank_eq, Module.finrank_self]
  refine ⟨hα, hdim, ?_, fun v hv ↦ ?_⟩
  · simp [Module.reflection_apply_self hf]
  · have hv0 : f v = 0 := LinearMap.mem_ker.mp hv
    simp [Module.reflection_apply, hv0]

theorem isReflectionAt_reflection {α : V} {f : Module.Dual ℂ V} (hf : f α = 2) :
    IsReflectionAt (Module.reflection hf).toLinearMap α :=
  ⟨LinearMap.ker f, isReflectionFor_reflection hf⟩

theorem isReflectionAt_iff_exists_dual_eq_reflection {T : Module.End ℂ V} {α : V} :
    IsReflectionAt T α ↔
      ∃ (f : Module.Dual ℂ V) (hf : f α = 2), T = (Module.reflection hf).toLinearMap :=
  ⟨IsReflectionAt.exists_dual_eq_reflection,
    fun ⟨_, hf, hT⟩ ↦ hT ▸ isReflectionAt_reflection hf⟩

theorem IsReflection.mul_self_eq_one {T : Module.End ℂ V} (h : IsReflection T) : T * T = 1 :=
  let ⟨_, _, hH⟩ := h
  hH.mul_self_eq_one

/-- Transport `IsReflectionFor` forward along a linear equivalence `e : V ≃ₗ[ℂ] W`. -/
theorem IsReflectionFor.conj {T : Module.End ℂ V} {α : V} {H : Submodule ℂ V}
    (h : IsReflectionFor T α H) (e : V ≃ₗ[ℂ] W) :
    IsReflectionFor (e.conj T) (e α) (H.map e.toLinearMap) := by
  have hα : e α ≠ 0 := by
    intro heq
    exact h.ne_zero (e.injective (heq.trans (map_zero e).symm))
  let f : (V ⧸ H) →ₗ[ℂ] (W ⧸ H.map e.toLinearMap) :=
    H.mapQ (H.map e.toLinearMap) e.toLinearMap (Submodule.le_comap_map e.toLinearMap H)
  let g : (W ⧸ H.map e.toLinearMap) →ₗ[ℂ] (V ⧸ H) :=
    (H.map e.toLinearMap).mapQ H e.symm.toLinearMap
      (fun w ⟨v, hv, hvw⟩ ↦ by simpa [← hvw] using hv)
  let hquot : (W ⧸ H.map e.toLinearMap) ≃ₗ[ℂ] (V ⧸ H) :=
    LinearEquiv.ofLinearMap g f
      (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by simp [f, g])
      (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun w ↦ by simp [f, g])
  have hdim : Module.finrank ℂ (W ⧸ H.map e.toLinearMap) = 1 := by
    rw [hquot.finrank_eq, h.finrank_quot_eq_one]
  refine ⟨hα, hdim, ?_, ?_⟩
  · simp [LinearEquiv.conj_apply_apply, h.apply_self]
  · rintro w ⟨v, hv, rfl⟩
    simp [LinearEquiv.conj_apply_apply, h.apply_of_mem hv]

theorem isReflectionFor_conj_iff (e : V ≃ₗ[ℂ] W) (T : Module.End ℂ V)
    (α : V) (H : Submodule ℂ V) :
    IsReflectionFor (e.conj T) (e α) (H.map e.toLinearMap) ↔ IsReflectionFor T α H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj e⟩
  have h' := h.conj e.symm
  have hT : e.symm.conj (e.conj T) = T := LinearEquiv.conj_symm_conj e T
  have hα : e.symm (e α) = α := e.symm_apply_apply α
  have hH : (H.map e.toLinearMap).map e.symm.toLinearMap = H := by
    ext x
    simp
  rwa [hT, hα, hH] at h'

theorem IsReflectionAt.conj {T : Module.End ℂ V} {α : V}
    (h : IsReflectionAt T α) (e : V ≃ₗ[ℂ] W) :
    IsReflectionAt (e.conj T) (e α) :=
  let ⟨H, hH⟩ := h
  ⟨H.map e.toLinearMap, hH.conj e⟩

theorem isReflectionAt_conj_iff (e : V ≃ₗ[ℂ] W) (T : Module.End ℂ V) (α : V) :
    IsReflectionAt (e.conj T) (e α) ↔ IsReflectionAt T α :=
  ⟨fun h ↦ by simpa using h.conj e.symm, fun h ↦ h.conj e⟩

theorem IsReflection.conj {T : Module.End ℂ V} (h : IsReflection T) (e : V ≃ₗ[ℂ] W) :
    IsReflection (e.conj T) :=
  let ⟨α, H, hH⟩ := h
  ⟨e α, H.map e.toLinearMap, hH.conj e⟩

theorem isReflection_conj_iff (e : V ≃ₗ[ℂ] W) (T : Module.End ℂ V) :
    IsReflection (e.conj T) ↔ IsReflection T :=
  ⟨fun h ↦ by simpa using h.conj e.symm, fun h ↦ h.conj e⟩

end Reflections

section Representations

variable {B W V U : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- A representation `ρ` of a Coxeter system `(W, S)` is a reflection representation if every
simple reflection `s ∈ S` acts on `V` by a reflection. -/
def IsReflectionRep (ρ : Representation ℂ W V) : Prop :=
  ∀ s : B, IsReflection (ρ (cs.simple s))

/-- A representation `ρ` of `(W, S)` is a generalized geometric representation if there is a basis
`b : B → V` of `V` such that each `cs.simple s` acts by a reflection with reflection vector `b s`.
-/
def IsGeneralizedGeometricRep (ρ : Representation ℂ W V) : Prop :=
  ∃ b : Module.Basis B ℂ V, ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (b s)

/-- A representation `ρ` of `(W, S)` is an R-representation if `V` is spanned by reflection vectors
`α s` of the simple generators and any two `α r`, `α t` with `r ≠ t` and `M r t ≠ 0` (meaning
`m_{rt} < ∞`) are linearly independent. -/
def IsRRep (ρ : Representation ℂ W V) : Prop :=
  ∃ α : B → V,
    (∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) ∧
    Submodule.span ℂ (Set.range α) = ⊤ ∧
    ∀ r t : B, r ≠ t → M r t ≠ 0 → LinearIndependent ℂ ![α r, α t]

variable {cs}

theorem isReflectionRep_iff {ρ : Representation ℂ W V} :
    IsReflectionRep cs ρ ↔ ∀ s : B, IsReflection (ρ (cs.simple s)) :=
  Iff.rfl

theorem isGeneralizedGeometricRep_iff {ρ : Representation ℂ W V} :
    IsGeneralizedGeometricRep cs ρ ↔
      ∃ b : Module.Basis B ℂ V, ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (b s) :=
  Iff.rfl

theorem isRRep_iff {ρ : Representation ℂ W V} :
    IsRRep cs ρ ↔
      ∃ α : B → V,
        (∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) ∧
        Submodule.span ℂ (Set.range α) = ⊤ ∧
        ∀ r t : B, r ≠ t → M r t ≠ 0 → LinearIndependent ℂ ![α r, α t] :=
  Iff.rfl

/-- Every generalized geometric representation is an R-representation. -/
theorem IsGeneralizedGeometricRep.isRRep {ρ : Representation ℂ W V}
    (h : IsGeneralizedGeometricRep cs ρ) : IsRRep cs ρ := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, hb, b.span_eq, fun r t hrt _ ↦ ?_⟩
  have hinj : Function.Injective ![r, t] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hcomp : b ∘ ![r, t] = ![b r, b t] := by
    ext i
    fin_cases i <;> rfl
  rw [← hcomp]
  exact b.linearIndependent.comp ![r, t] hinj

/-- Every R-representation is a reflection representation. -/
theorem IsRRep.isReflectionRep {ρ : Representation ℂ W V}
    (h : IsRRep cs ρ) : IsReflectionRep cs ρ :=
  let ⟨_, hα, _, _⟩ := h
  fun s ↦ (hα s).isReflection

/-- Every generalized geometric representation is a reflection representation. -/
theorem IsGeneralizedGeometricRep.isReflectionRep {ρ : Representation ℂ W V}
    (h : IsGeneralizedGeometricRep cs ρ) : IsReflectionRep cs ρ :=
  h.isRRep.isReflectionRep

/-- Linear independence of two vectors `x, y` with `y ≠ 0` is equivalent to `x ≠ c • y`. -/
private theorem linearIndependent_pair_iff_not_smul {x y : V} (hy : y ≠ 0) :
    LinearIndependent ℂ ![x, y] ↔ ∀ c : ℂ, x ≠ c • y := by
  rw [linearIndependent_fin2]
  simp [hy, eq_comm]

/-- For reflection vectors of a Coxeter system, the R-representation condition is equivalent to
requiring `α r ≠ c • α t` for all `c : ℂ` whenever `r ≠ t` and `M r t ≠ 0`. -/
theorem isRRep_iff_not_proportional {ρ : Representation ℂ W V} :
    IsRRep cs ρ ↔
      ∃ α : B → V,
        (∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) ∧
        Submodule.span ℂ (Set.range α) = ⊤ ∧
        ∀ r t : B, r ≠ t → M r t ≠ 0 → ∀ c : ℂ, α r ≠ c • α t := by
  constructor
  · rintro ⟨α, hα, hspan, hli⟩
    exact ⟨α, hα, hspan, fun r t hrt hm ↦
      (linearIndependent_pair_iff_not_smul (hα t).ne_zero).mp (hli r t hrt hm)⟩
  · rintro ⟨α, hα, hspan, hnp⟩
    exact ⟨α, hα, hspan, fun r t hrt hm ↦
      (linearIndependent_pair_iff_not_smul (hα t).ne_zero).mpr (hnp r t hrt hm)⟩

/-- Transport `IsReflectionRep` along a representation equivalence. -/
theorem IsReflectionRep.of_equiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (e : ρ.Equiv σ) (h : IsReflectionRep cs ρ) : IsReflectionRep cs σ := by
  intro s
  rw [← e.conj_apply_self (cs.simple s)]
  exact (h s).conj e.toLinearEquiv

theorem isReflectionRep_iff_of_equiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (e : ρ.Equiv σ) : IsReflectionRep cs ρ ↔ IsReflectionRep cs σ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Transport `IsGeneralizedGeometricRep` along a representation equivalence. -/
theorem IsGeneralizedGeometricRep.of_equiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (e : ρ.Equiv σ) (h : IsGeneralizedGeometricRep cs ρ) : IsGeneralizedGeometricRep cs σ := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b.map e.toLinearEquiv, fun s ↦ ?_⟩
  rw [Module.Basis.map_apply, ← e.conj_apply_self (cs.simple s)]
  exact (hb s).conj e.toLinearEquiv

theorem isGeneralizedGeometricRep_iff_of_equiv {ρ : Representation ℂ W V}
    {σ : Representation ℂ W U} (e : ρ.Equiv σ) :
    IsGeneralizedGeometricRep cs ρ ↔ IsGeneralizedGeometricRep cs σ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Transport `IsRRep` along a representation equivalence. -/
theorem IsRRep.of_equiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (e : ρ.Equiv σ) (h : IsRRep cs ρ) : IsRRep cs σ := by
  obtain ⟨α, hα, hspan, hli⟩ := h
  refine ⟨e.toLinearEquiv ∘ α, fun s ↦ ?_, ?_, fun r t hrt hm ↦ ?_⟩
  · rw [Function.comp_apply, ← e.conj_apply_self (cs.simple s)]
    exact (hα s).conj e.toLinearEquiv
  · rw [Set.range_comp]
    change Submodule.span ℂ ((e.toLinearEquiv : V →ₗ[ℂ] U) '' Set.range α) = ⊤
    rw [← Submodule.map_span, hspan, Submodule.map_top, LinearEquiv.range]
  · have hcomp :
        e.toLinearEquiv ∘ ![α r, α t] = ![(e.toLinearEquiv ∘ α) r, (e.toLinearEquiv ∘ α) t] := by
      ext i
      fin_cases i <;> rfl
    rw [← hcomp]
    exact (hli r t hrt hm).map' e.toLinearEquiv.toLinearMap e.toLinearEquiv.ker

theorem isRRep_iff_of_equiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (e : ρ.Equiv σ) : IsRRep cs ρ ↔ IsRRep cs σ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Pulling back a reflection representation along a homomorphism mapping simple reflections to
simple reflections yields a reflection representation. -/
theorem IsReflectionRep.comp {B' W' : Type*} [Group W'] {M' : CoxeterMatrix B'}
    {cs' : CoxeterSystem M' W'} {ρ' : Representation ℂ W' V}
    (h : IsReflectionRep cs' ρ') (π : W →* W') {f : B → B'}
    (hπ : ∀ s : B, π (cs.simple s) = cs'.simple (f s)) :
    IsReflectionRep cs (ρ'.comp π) := by
  intro s
  simpa [MonoidHom.comp_apply, hπ s] using h (f s)

/-- If `π : W →* W'` sends simple reflections surjectively onto simple reflections of `W'`, then a
pullback `ρ'.comp π` is a reflection representation iff `ρ'` is. -/
theorem isReflectionRep_comp_of_surjective_simple {B' W' : Type*} [Group W'] {M' : CoxeterMatrix B'}
    {cs' : CoxeterSystem M' W'} (ρ' : Representation ℂ W' V) (π : W →* W') {f : B → B'}
    (hf : Function.Surjective f) (hπ : ∀ s : B, π (cs.simple s) = cs'.simple (f s)) :
    IsReflectionRep cs (ρ'.comp π) ↔ IsReflectionRep cs' ρ' := by
  refine ⟨fun h s' ↦ ?_, fun h ↦ h.comp π hπ⟩
  obtain ⟨s, rfl⟩ := hf s'
  simpa [MonoidHom.comp_apply, hπ s] using h s

end Representations

section StandardGeometricRepresentation

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The complexified standard geometric representation `V_geom = ℂ ⊗[ℝ] (B →₀ ℝ)` of a Coxeter
system `(W, S)`. -/
noncomputable def stdGeomRep : Representation ℂ W (ℂ ⊗[ℝ] (B →₀ ℝ)) :=
  cs.geometricRepresentation.baseChange ℂ

/-- The canonical basis `{α_s | s ∈ B}` of the complexified geometric representation `V_geom`. -/
noncomputable def stdGeomBasis (B : Type*) : Module.Basis B ℂ (ℂ ⊗[ℝ] (B →₀ ℝ)) :=
  (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).baseChange ℂ

/-- The complexified canonical symmetric bilinear form `(- | -)` on `V_geom`. -/
noncomputable def stdGeomForm (M : CoxeterMatrix B) :
    LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] (B →₀ ℝ)) :=
  M.geometricForm.baseChange ℂ

theorem stdGeomRep_def :
    stdGeomRep cs = cs.geometricRepresentation.baseChange ℂ :=
  (rfl)

theorem stdGeomBasis_def (B : Type*) :
    stdGeomBasis B = (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).baseChange ℂ :=
  (rfl)

theorem stdGeomForm_def (M : CoxeterMatrix B) :
    stdGeomForm M = M.geometricForm.baseChange ℂ :=
  (rfl)

theorem stdGeomBasis_apply (B : Type*) (s : B) :
    stdGeomBasis B s = (1 : ℂ) ⊗ₜ[ℝ] Finsupp.single s (1 : ℝ) := by
  rw [stdGeomBasis_def, Module.Basis.baseChange_apply, Finsupp.coe_basisSingleOne]

@[simp]
theorem stdGeomBasis_repr_tmul (B : Type*) (a : ℂ) (v : B →₀ ℝ) (s : B) :
    (stdGeomBasis B).repr (a ⊗ₜ[ℝ] v) s = v s • a := by
  rw [stdGeomBasis_def, Module.Basis.baseChange_repr_tmul]
  exact (rfl)

theorem stdGeomRep_apply (w : W) :
    stdGeomRep cs w = (cs.geometricRepresentation w).baseChange ℂ := by
  rw [stdGeomRep_def, Representation.baseChange_apply]

@[simp]
theorem stdGeomRep_tmul (w : W) (a : ℂ) (v : B →₀ ℝ) :
    stdGeomRep cs w (a ⊗ₜ[ℝ] v) = a ⊗ₜ[ℝ] cs.geometricRepresentation w v := by
  rw [stdGeomRep_apply, LinearMap.baseChange_tmul]

@[simp]
theorem stdGeomForm_tmul (M : CoxeterMatrix B) (a b : ℂ) (x y : B →₀ ℝ) :
    stdGeomForm M (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = a * b * (M.geometricForm x y : ℂ) := by
  rw [stdGeomForm_def, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def,
    Complex.coe_algebraMap, mul_comm]

/-- Gram matrix entry of the canonical bilinear form on `V_geom` in the simple-root basis:
`(α_s | α_t) = -cos(π / m_{st})`. -/
@[simp]
theorem stdGeomForm_apply_basis (M : CoxeterMatrix B) (s t : B) :
    stdGeomForm M (stdGeomBasis B s) (stdGeomBasis B t) =
      -(Real.cos (Real.pi / M s t) : ℂ) := by
  rw [stdGeomBasis_apply B s, stdGeomBasis_apply B t, stdGeomForm_tmul,
    CoxeterMatrix.geometricForm_single_single]
  simp

theorem stdGeomForm_apply_basis_self (M : CoxeterMatrix B) (s : B) :
    stdGeomForm M (stdGeomBasis B s) (stdGeomBasis B s) = 1 := by
  simp

/-- When `M s t = 0` (standing for `m_{st} = ∞`), `π / 0 = 0` in Lean, so `-cos(π / ∞) = -1`. -/
theorem stdGeomForm_apply_basis_of_eq_zero (M : CoxeterMatrix B) {s t : B} (h : M s t = 0) :
    stdGeomForm M (stdGeomBasis B s) (stdGeomBasis B t) = -1 := by
  simp [h]

/-- Action of a simple reflection on a simple-root basis vector in `V_geom`:
`s · α_t = α_t + 2 cos(π / m_{st}) α_s`. -/
@[simp]
theorem stdGeomRep_simple_basis (s t : B) :
    stdGeomRep cs (cs.simple s) (stdGeomBasis B t) =
      stdGeomBasis B t + (2 * Real.cos (Real.pi / M s t) : ℂ) • stdGeomBasis B s := by
  have hcoeff : -(2 * -Real.cos (Real.pi / M s t)) = 2 * Real.cos (Real.pi / M s t) := by ring
  rw [stdGeomBasis_apply B t, stdGeomBasis_apply B s, stdGeomRep_tmul,
    CoxeterSystem.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply,
    CoxeterMatrix.geometricForm_single_single, one_mul, one_mul, sub_eq_add_neg,
    ← neg_smul, hcoeff, TensorProduct.tmul_add, TensorProduct.tmul_smul,
    ← IsScalarTower.algebraMap_smul ℂ]
  simp [Complex.coe_algebraMap]

theorem stdGeomRep_simple_basis_self (s : B) :
    stdGeomRep cs (cs.simple s) (stdGeomBasis B s) = -stdGeomBasis B s := by
  simp
  module

/-- Orthogonal reflection formula on all of `V_geom`:
`s · v = v - 2 (α_s | v) α_s`. -/
theorem stdGeomRep_simple_apply (s : B) (v : ℂ ⊗[ℝ] (B →₀ ℝ)) :
    stdGeomRep cs (cs.simple s) v =
      v - (2 * stdGeomForm M (stdGeomBasis B s) v) • stdGeomBasis B s := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add]
    module
  | tmul a x =>
    rw [stdGeomRep_tmul, CoxeterSystem.geometricRepresentation_simple,
      CoxeterMatrix.geometricReflection_apply, stdGeomBasis_apply B s, stdGeomForm_tmul, one_mul,
      TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ,
      Complex.coe_algebraMap]
    have ha : a ⊗ₜ[ℝ] Finsupp.single s (1 : ℝ) = a • ((1 : ℂ) ⊗ₜ[ℝ] Finsupp.single s (1 : ℝ)) := by
      simp [TensorProduct.smul_tmul']
    rw [ha, smul_smul]
    congr 2
    push_cast
    ring

/-- The canonical bilinear form on `V_geom` is `W`-invariant. -/
theorem isInvariantForm_stdGeomForm :
    TauCeti.Representation.IsInvariantForm (stdGeomRep cs) (stdGeomForm M) := by
  rw [TauCeti.Representation.isInvariantForm_iff]
  intro w x y
  simp_rw [stdGeomRep_apply, stdGeomForm_def]
  exact LinearMap.BilinForm.baseChange_baseChange_baseChange
    (cs.geometricForm_geometricRepresentation w) x y

/-- The canonical bilinear form on `V_geom` is symmetric. -/
theorem stdGeomForm_isSymm (M : CoxeterMatrix B) : (stdGeomForm M).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
    | tmul b v =>
      rw [stdGeomForm_tmul, stdGeomForm_tmul, M.geometricForm_comm v u]
      ring

/-- On any nonempty Coxeter index type, `stdGeomForm M` is nonzero. -/
theorem stdGeomForm_ne_zero (M : CoxeterMatrix B) [Nonempty B] : stdGeomForm M ≠ 0 := by
  intro hzero
  obtain ⟨s⟩ := ‹Nonempty B›
  have h1 : stdGeomForm M (stdGeomBasis B s) (stdGeomBasis B s) = 1 :=
    stdGeomForm_apply_basis_self M s
  rw [hzero] at h1
  simp at h1

/-- The standard complex geometric representation `V_geom` is a generalized geometric
representation with respect to `stdGeomBasis B`. -/
theorem isGeneralizedGeometricRep_stdGeomRep :
    IsGeneralizedGeometricRep cs (stdGeomRep cs) := by
  refine ⟨stdGeomBasis B, fun s ↦ ?_⟩
  let f : Module.Dual ℂ (ℂ ⊗[ℝ] (B →₀ ℝ)) := (2 : ℂ) • stdGeomForm M (stdGeomBasis B s)
  have hf : f (stdGeomBasis B s) = 2 := by
    simp [f]
  have hT : stdGeomRep cs (cs.simple s) = (Module.reflection hf).toLinearMap := by
    refine LinearMap.ext fun v ↦ ?_
    rw [stdGeomRep_simple_apply, LinearEquiv.coe_toLinearMap, Module.reflection_apply]
    simp [f]
  rw [hT]
  exact isReflectionAt_reflection hf

theorem isRRep_stdGeomRep : IsRRep cs (stdGeomRep cs) :=
  (isGeneralizedGeometricRep_stdGeomRep cs).isRRep

theorem isReflectionRep_stdGeomRep : IsReflectionRep cs (stdGeomRep cs) :=
  (isGeneralizedGeometricRep_stdGeomRep cs).isReflectionRep

end StandardGeometricRepresentation

end Papers.arxiv_2306_12846
