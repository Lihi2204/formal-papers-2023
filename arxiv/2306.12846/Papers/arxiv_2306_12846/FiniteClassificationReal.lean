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

public import Papers.arxiv_2306_12846.FiniteClassification
public import TauCeti.GroupTheory.Coxeter.Geometric.Basic
public import TauCeti.RepresentationTheory.BaseChange

import PaperLib.Combinatorics.SimpleGraph.IntegralHomology
import PaperLib.RepresentationTheory.Rep.EquivariantEndomorphism
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Classification of Real Generalized Geometric Representations

This module formalizes **Remark 3.14** of Hongsheng Hu, *"Reflection Representations of Coxeter
Groups and Homology of Coxeter Graphs"* (`arXiv:2306.12846`), extending the classification of
generalized geometric representations (when `∀ r t, M r t ≠ 0`, i.e., `m_{rt} < ∞`) to `ℝ`:

* Real reflections (`IsRealReflectionFor`, `IsRealReflectionAt`, `IsRealReflection`), real
  generalized geometric representations (`IsRealGeneralizedGeometricRep`), and real GGR parameter
  tuples `RealGGRCoeff M` with canonical complexification `RealGGRCoeff.toComplex`.
* Explicit real representations `ggrRepReal cs c` on `B →₀ ℝ`, scalar-extension equivalence
  `ggrRepRealBaseChangeEquiv : ((ggrRepReal cs c).baseChange ℂ).Equiv (ggrRep cs c.toComplex)`,
  and extraction `exists_realGgrCoeff_equiv_of_isRealGeneralizedGeometricRep`.
* Real isomorphism classes `RealGGRIsoClass cs`, the real homology character `assocCharReal`,
  real Lemmas 3.8–3.11, and the Remark 3.14 bijection `realGgrClassificationEquiv` between
  `RealGGRIsoClass cs` and
  `(ang : FiniteGGRAngle M) × (Multiplicative ang.assocGraph.FirstHomology →* ℝˣ)`.
* Identification of `cs.geometricRepresentation` with `ggrRepReal cs (oneCoeffReal M hm)`
  (parameterized by `(oneAngle M hm, 1)`), together with `ggrEndSubalgebraRealEquiv` and
  `Representation.IsOfRealType` in the connected case.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

open scoped TensorProduct

/-! ### Real Reflections, Real GGRs, and `RealGGRCoeff` -/

section RealReflections

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A linear endomorphism `T` of a real vector space `V` is a reflection with reflection vector
`α` and reflection hyperplane `H` if `α ≠ 0`, `V ⧸ H` has dimension `1`, `T α = -α`, and `T` fixes
every vector in `H`. -/
def IsRealReflectionFor (T : Module.End ℝ V) (α : V) (H : Submodule ℝ V) : Prop :=
  α ≠ 0 ∧ Module.finrank ℝ (V ⧸ H) = 1 ∧ T α = -α ∧ ∀ v ∈ H, T v = v

/-- A linear endomorphism `T` of a real vector space `V` is a reflection with reflection vector
`α` if there exists a reflection hyperplane `H` making `IsRealReflectionFor T α H` hold. -/
def IsRealReflectionAt (T : Module.End ℝ V) (α : V) : Prop :=
  ∃ H : Submodule ℝ V, IsRealReflectionFor T α H

/-- A linear endomorphism `T` of a real vector space `V` is a reflection if there exist a
reflection vector `α` and a reflection hyperplane `H` such that `IsRealReflectionFor T α H`. -/
def IsRealReflection (T : Module.End ℝ V) : Prop :=
  ∃ (α : V) (H : Submodule ℝ V), IsRealReflectionFor T α H

theorem isRealReflectionFor_iff {T : Module.End ℝ V} {α : V} {H : Submodule ℝ V} :
    IsRealReflectionFor T α H ↔
      α ≠ 0 ∧ Module.finrank ℝ (V ⧸ H) = 1 ∧ T α = -α ∧ ∀ v ∈ H, T v = v := Iff.rfl

theorem isRealReflectionAt_iff {T : Module.End ℝ V} {α : V} :
    IsRealReflectionAt T α ↔ ∃ H : Submodule ℝ V, IsRealReflectionFor T α H := Iff.rfl

theorem isRealReflection_iff {T : Module.End ℝ V} :
    IsRealReflection T ↔ ∃ (α : V) (H : Submodule ℝ V), IsRealReflectionFor T α H := Iff.rfl

namespace IsRealReflectionFor

theorem ne_zero {T : Module.End ℝ V} {α : V} {H : Submodule ℝ V}
    (h : IsRealReflectionFor T α H) : α ≠ 0 := h.1

theorem finrank_quot_eq_one {T : Module.End ℝ V} {α : V} {H : Submodule ℝ V}
    (h : IsRealReflectionFor T α H) : Module.finrank ℝ (V ⧸ H) = 1 := h.2.1

theorem apply_self {T : Module.End ℝ V} {α : V} {H : Submodule ℝ V}
    (h : IsRealReflectionFor T α H) : T α = -α := h.2.2.1

theorem apply_of_mem {T : Module.End ℝ V} {α : V} {H : Submodule ℝ V}
    (h : IsRealReflectionFor T α H) {v : V} (hv : v ∈ H) : T v = v := h.2.2.2 v hv

theorem notMem {T : Module.End ℝ V} {α : V} {H : Submodule ℝ V}
    (h : IsRealReflectionFor T α H) : α ∉ H := by
  intro hmem
  have hzero : (2 : ℝ) • α = 0 := by
    have heq : α = -α := (h.apply_of_mem hmem).symm.trans h.apply_self
    rw [two_smul ℝ α]; nth_rw 2 [heq]; exact add_neg_cancel α
  rcases smul_eq_zero.mp hzero with htwo | hα
  · norm_num at htwo
  · exact h.ne_zero hα

theorem isCompl {T : Module.End ℝ V} {α : V} {H : Submodule ℝ V}
    (h : IsRealReflectionFor T α H) : IsCompl H (Submodule.span ℝ {α}) := by
  rw [isCompl_iff]
  refine ⟨Submodule.disjoint_span_singleton.mpr (fun hmem ↦ absurd hmem h.notMem), ?_⟩
  rw [codisjoint_iff, Submodule.eq_top_iff']
  intro v
  obtain ⟨q₀, _, hq⟩ :=
    (_root_.finrank_eq_one_iff' (K := ℝ) (V := V ⧸ H)).mp h.finrank_quot_eq_one
  have hmkα : H.mkQ α ≠ 0 := by
    rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]; exact h.notMem
  obtain ⟨c₀, hc₀⟩ := hq (H.mkQ α)
  have hc₀_ne : c₀ ≠ 0 := by rintro rfl; rw [zero_smul] at hc₀; exact hmkα hc₀.symm
  obtain ⟨c, hc⟩ := hq (H.mkQ v)
  have hker : v - (c * c₀⁻¹) • α ∈ H := by
    rw [← Submodule.ker_mkQ H, LinearMap.mem_ker, map_sub, map_smul, ← hc₀, smul_smul,
      mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one, hc, sub_self]
  simpa using Submodule.add_mem_sup hker (Submodule.smul_mem _ (c * c₀⁻¹)
    (Submodule.subset_span (Set.mem_singleton α)))

/-- Every vector decomposes as a sum of a vector in `H` and a real multiple of `α`. -/
theorem decomp {T : Module.End ℝ V} {α : V} {H : Submodule ℝ V}
    (h : IsRealReflectionFor T α H) (v : V) :
    ∃ vH ∈ H, ∃ c : ℝ, v = vH + c • α := by
  have hsup : v ∈ H ⊔ Submodule.span ℝ {α} := by
    rw [h.isCompl.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨vH, hvH, w, hw, rfl⟩ := Submodule.mem_sup.mp hsup
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨vH, hvH, c, rfl⟩

theorem mul_self_eq_one {T : Module.End ℝ V} {α : V} {H : Submodule ℝ V}
    (h : IsRealReflectionFor T α H) : T * T = 1 := by
  ext v; obtain ⟨vH, hvH, c, rfl⟩ := h.decomp v
  rw [mul_apply_eq_comp, one_apply_eq_self, map_add, map_smul, h.apply_of_mem hvH,
    h.apply_self, smul_neg, map_add, map_neg, map_smul, h.apply_of_mem hvH, h.apply_self,
    smul_neg, neg_neg]

/-- Transport `IsRealReflectionFor` forward along a real linear equivalence `e : V ≃ₗ[ℝ] W`. -/
theorem conj {T : Module.End ℝ V} {α : V} {H : Submodule ℝ V}
    (h : IsRealReflectionFor T α H) (e : V ≃ₗ[ℝ] W) :
    IsRealReflectionFor (e.conj T) (e α) (H.map e.toLinearMap) := by
  have hα : e α ≠ 0 := fun heq ↦ h.ne_zero (e.injective (heq.trans (map_zero e).symm))
  let f : (V ⧸ H) →ₗ[ℝ] (W ⧸ H.map e.toLinearMap) :=
    H.mapQ (H.map e.toLinearMap) e.toLinearMap (Submodule.le_comap_map e.toLinearMap H)
  let g : (W ⧸ H.map e.toLinearMap) →ₗ[ℝ] (V ⧸ H) :=
    (H.map e.toLinearMap).mapQ H e.symm.toLinearMap
      (fun w ⟨v, hv, hvw⟩ ↦ by simpa [← hvw] using hv)
  let hquot : (W ⧸ H.map e.toLinearMap) ≃ₗ[ℝ] (V ⧸ H) :=
    LinearEquiv.ofLinearMap g f
      (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by simp [f, g])
      (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun w ↦ by simp [f, g])
  refine ⟨hα, by rw [hquot.finrank_eq, h.finrank_quot_eq_one], ?_, ?_⟩
  · simp [LinearEquiv.conj_apply_apply, h.apply_self]
  · rintro w ⟨v, hv, rfl⟩; simp [LinearEquiv.conj_apply_apply, h.apply_of_mem hv]

end IsRealReflectionFor

namespace IsRealReflectionAt

theorem ne_zero {T : Module.End ℝ V} {α : V} (h : IsRealReflectionAt T α) : α ≠ 0 :=
  let ⟨_, hH⟩ := h; hH.ne_zero

theorem apply_self {T : Module.End ℝ V} {α : V} (h : IsRealReflectionAt T α) : T α = -α :=
  let ⟨_, hH⟩ := h; hH.apply_self

theorem mul_self_eq_one {T : Module.End ℝ V} {α : V} (h : IsRealReflectionAt T α) : T * T = 1 :=
  let ⟨_, hH⟩ := h; hH.mul_self_eq_one

theorem conj {T : Module.End ℝ V} {α : V} (h : IsRealReflectionAt T α) (e : V ≃ₗ[ℝ] W) :
    IsRealReflectionAt (e.conj T) (e α) :=
  let ⟨H, hH⟩ := h; ⟨H.map e.toLinearMap, hH.conj e⟩

/-- Every real reflection `IsRealReflectionAt T α` arises from `Module.reflection hf` for a dual
functional `f : Module.Dual ℝ V` with `f α = 2`. -/
theorem exists_dual_eq_reflection {T : Module.End ℝ V} {α : V} (h : IsRealReflectionAt T α) :
    ∃ (f : Module.Dual ℝ V) (hf : f α = 2), T = (Module.reflection hf).toLinearMap := by
  obtain ⟨H, hH⟩ := h
  let i : ℝ →ₗ[ℝ] V := LinearMap.toSpanSingleton ℝ V α
  have hi : Function.Injective i := fun _ _ hxy ↦ smul_left_injective ℝ hH.ne_zero hxy
  have hcompl : IsCompl (LinearMap.range i) H := by
    rw [LinearMap.range_toSpanSingleton]; exact hH.isCompl.symm
  let g : Module.Dual ℝ V := LinearMap.linearProjOfIsCompl H i hi hcompl
  let f : Module.Dual ℝ V := (2 : ℝ) • g
  have hgα : g α = 1 := by
    simpa [i] using LinearMap.linearProjOfIsCompl_apply_left H i hi hcompl 1
  have hf : f α = 2 := by simp [f, hgα]
  refine ⟨f, hf, ?_⟩
  ext v; obtain ⟨vH, hvH, c, rfl⟩ := hH.decomp v
  have hgvH : g vH = 0 := LinearMap.linearProjOfIsCompl_apply_right' H i hi hcompl vH hvH
  have hfvH : f vH = 0 := by simp [f, hgvH]
  rw [map_add, map_smul, hH.apply_of_mem hvH, hH.apply_self]
  simp only [LinearEquiv.coe_toLinearMap, Module.reflection_apply, map_add, map_smul, hfvH, hf,
    zero_smul, sub_zero, smul_neg]
  module

/-- For any real reflection with reflection vector `α` and any `v : V`, `v - T v ∈ ℝ α`. -/
theorem sub_apply_mem_span {T : Module.End ℝ V} {α : V} (h : IsRealReflectionAt T α) (v : V) :
    v - T v ∈ Submodule.span ℝ {α} := by
  obtain ⟨H, hH⟩ := h; obtain ⟨vH, hvH, c, rfl⟩ := hH.decomp v
  have hsub : (vH + c • α) - T (vH + c • α) = (2 * c) • α := by
    rw [map_add, map_smul, hH.apply_of_mem hvH, hH.apply_self, smul_neg]; module
  rw [hsub]; exact Submodule.smul_mem _ (2 * c) (Submodule.subset_span (Set.mem_singleton α))

end IsRealReflectionAt

/-- Any `Module.reflection hf` over `ℝ` satisfies `IsRealReflectionFor` with hyperplane
`LinearMap.ker f`. -/
theorem isRealReflectionFor_reflection {α : V} {f : Module.Dual ℝ V} (hf : f α = 2) :
    IsRealReflectionFor (Module.reflection hf).toLinearMap α (LinearMap.ker f) := by
  have hα : α ≠ 0 := by rintro rfl; simp at hf
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr fun c ↦ ⟨(c / 2) • α, by simp [hf]⟩
  have heq : (V ⧸ LinearMap.ker f) ≃ₗ[ℝ] ℝ :=
    (LinearMap.quotKerEquivRange f).trans (LinearEquiv.ofTop (LinearMap.range f) hrange)
  refine ⟨hα, by rw [heq.finrank_eq, Module.finrank_self], ?_, fun v hv ↦ ?_⟩
  · simp [Module.reflection_apply_self hf]
  · simp [Module.reflection_apply, LinearMap.mem_ker.mp hv]

theorem isRealReflectionAt_reflection {α : V} {f : Module.Dual ℝ V} (hf : f α = 2) :
    IsRealReflectionAt (Module.reflection hf).toLinearMap α :=
  ⟨LinearMap.ker f, isRealReflectionFor_reflection hf⟩

/-- Base-changing a real reflection `T` at `α` to `ℂ` yields a complex reflection at
`(1 : ℂ) ⊗ₜ[ℝ] α`. -/
theorem isReflectionAt_baseChange {T : Module.End ℝ V} {α : V} (h : IsRealReflectionAt T α) :
    IsReflectionAt (T.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℝ] α) := by
  obtain ⟨f, hf, hT⟩ := h.exists_dual_eq_reflection
  let fC : Module.Dual ℂ (ℂ ⊗[ℝ] V) := ((Algebra.linearMap ℝ ℂ).comp f).liftBaseChange ℂ
  have hfC : fC ((1 : ℂ) ⊗ₜ[ℝ] α) = 2 := by simp [fC, hf]
  have hTC : T.baseChange ℂ = (Module.reflection hfC).toLinearMap := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul c v =>
      rw [LinearMap.baseChange_tmul, hT, LinearEquiv.coe_toLinearMap]
      change c ⊗ₜ[ℝ] (Module.reflection hf v) = (Module.reflection hfC) (c ⊗ₜ[ℝ] v)
      dsimp only [fC]
      rw [Module.reflection_apply, Module.reflection_apply, TensorProduct.tmul_sub,
        TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ, LinearMap.liftBaseChange_tmul,
        LinearMap.comp_apply, Algebra.linearMap_apply, Complex.coe_algebraMap]
      change c ⊗ₜ[ℝ] v - (f v : ℂ) • c ⊗ₜ[ℝ] α = c ⊗ₜ[ℝ] v - (c * (f v : ℂ)) • (1 : ℂ) ⊗ₜ[ℝ] α
      rw [mul_comm c _, ← smul_smul]; simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hTC]; exact isReflectionAt_reflection hfC

end RealReflections

section RealGGRDefs

variable {B W V U : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]

/-- A real representation `ρ` of `(W, S)` is a generalized geometric representation if there is a
basis `b : B → V` such that each `cs.simple s` acts by a reflection with reflection vector
`b s`. -/
def IsRealGeneralizedGeometricRep (ρ : Representation ℝ W V) : Prop :=
  ∃ b : Module.Basis B ℝ V, ∀ s : B, IsRealReflectionAt (ρ (cs.simple s)) (b s)

variable {cs}

theorem isRealGeneralizedGeometricRep_iff {ρ : Representation ℝ W V} :
    IsRealGeneralizedGeometricRep cs ρ ↔
      ∃ b : Module.Basis B ℝ V, ∀ s : B, IsRealReflectionAt (ρ (cs.simple s)) (b s) := Iff.rfl

/-- Transport `IsRealGeneralizedGeometricRep` along a real representation equivalence. -/
theorem IsRealGeneralizedGeometricRep.of_equiv {ρ : Representation ℝ W V}
    {σ : Representation ℝ W U} (e : ρ.Equiv σ) (h : IsRealGeneralizedGeometricRep cs ρ) :
    IsRealGeneralizedGeometricRep cs σ := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b.map e.toLinearEquiv, fun s ↦ ?_⟩
  rw [Module.Basis.map_apply, ← e.conj_apply_self (cs.simple s)]
  exact (hb s).conj e.toLinearEquiv

theorem isRealGeneralizedGeometricRep_iff_of_equiv {ρ : Representation ℝ W V}
    {σ : Representation ℝ W U} (e : ρ.Equiv σ) :
    IsRealGeneralizedGeometricRep cs ρ ↔ IsRealGeneralizedGeometricRep cs σ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end RealGGRDefs

/-- The full real finite GGR parameters `(k_{rt}, a_r^t)` determining a real generalized geometric
representation on `B →₀ ℝ`, normalized on the diagonal by `k r r = 0` and `a r r = 1`. -/
@[ext]
structure RealGGRCoeff {B : Type*} (M : CoxeterMatrix B) extends FiniteGGRAngle M where
  /-- Nonzero real gluing scalar `a_r^t ∈ ℝˣ`. -/
  a : B → B → ℝˣ
  /-- Canonical diagonal normalization `a_r^r = 1`. -/
  a_diag : ∀ r, a r r = 1

section RealGGRCoeffAPI

variable {B : Type*} {M : CoxeterMatrix B}

theorem RealGGRCoeff.ext_iff' {c₁ c₂ : RealGGRCoeff M} :
    c₁ = c₂ ↔ (∀ r t, c₁.k r t = c₂.k r t) ∧ (∀ r t, c₁.a r t = c₂.a r t) :=
  ⟨fun h ↦ ⟨fun _ _ ↦ h ▸ rfl, fun _ _ ↦ h ▸ rfl⟩, fun ⟨hk, ha⟩ ↦ by
    ext r t; exacts [hk r t, Units.val_inj.mpr (ha r t)]⟩

@[simp]
theorem RealGGRCoeff.a_diag_eq (c : RealGGRCoeff M) (r : B) : c.a r r = 1 := c.a_diag r

/-- Canonical complexification of real GGR parameters `c : RealGGRCoeff M`. -/
@[expose] def RealGGRCoeff.toComplex (c : RealGGRCoeff M) : FiniteGGRCoeff M where
  toFiniteGGRAngle := c.toFiniteGGRAngle
  a r t := Units.map Complex.ofRealHom.toMonoidHom (c.a r t)
  a_diag r := by simp

@[simp]
theorem RealGGRCoeff.toComplex_toFiniteGGRAngle (c : RealGGRCoeff M) :
    c.toComplex.toFiniteGGRAngle = c.toFiniteGGRAngle := rfl

theorem RealGGRCoeff.toComplex_k (c : RealGGRCoeff M) (r t : B) :
    c.toComplex.k r t = c.k r t := rfl

@[simp]
theorem RealGGRCoeff.toComplex_a (c : RealGGRCoeff M) (r t : B) :
    c.toComplex.a r t = Units.map Complex.ofRealHom.toMonoidHom (c.a r t) := rfl

theorem RealGGRCoeff.toComplex_injective :
    Function.Injective (RealGGRCoeff.toComplex (M := M)) := by
  intro c₁ c₂ h; rw [RealGGRCoeff.ext_iff']
  exact ⟨fun r t ↦ congrArg (fun c : FiniteGGRCoeff M ↦ c.k r t) h, fun r t ↦
    Units.map_injective Complex.ofReal_injective
      (congrArg (fun c : FiniteGGRCoeff M ↦ c.a r t) h)⟩

end RealGGRCoeffAPI

/-! ### Construction of `ggrRepReal`, Base Change to `ℂ`, and Parameter Extraction -/

section RealGGRConstruction

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private noncomputable def ggrDualReal (c : RealGGRCoeff M) (r : B) : Module.Dual ℝ (B →₀ ℝ) := by
  classical exact Finsupp.linearCombination ℝ fun t : B ↦
    if r = t then (2 : ℝ) else
      -(2 * ((c.a r t : ℝ) / (c.a t r : ℝ)) * Real.cos ((c.k r t : ℝ) * Real.pi / M r t))

private lemma ggrDualReal_single_self (c : RealGGRCoeff M) (r : B) :
    ggrDualReal c r (Finsupp.single r (1 : ℝ)) = 2 := by classical simp [ggrDualReal]

private lemma ggrDualReal_single_of_ne (c : RealGGRCoeff M) {r t : B} (hrt : r ≠ t) :
    ggrDualReal c r (Finsupp.single t (1 : ℝ)) =
      -(2 * ((c.a r t : ℝ) / (c.a t r : ℝ)) * Real.cos ((c.k r t : ℝ) * Real.pi / M r t)) := by
  classical simp [ggrDualReal, hrt]

/-- The real simple-reflection endomorphism on `B →₀ ℝ` defined by `c : RealGGRCoeff M`. -/
noncomputable def ggrSimpleEndReal (c : RealGGRCoeff M) (r : B) : Module.End ℝ (B →₀ ℝ) :=
  (Module.reflection (ggrDualReal_single_self c r)).toLinearMap

@[simp]
theorem ggrSimpleEndReal_single_self (c : RealGGRCoeff M) (r : B) :
    ggrSimpleEndReal c r (Finsupp.single r 1) = -Finsupp.single r 1 := by
  simp [ggrSimpleEndReal, Module.reflection_apply_self]

@[simp]
theorem ggrSimpleEndReal_single_of_ne (c : RealGGRCoeff M) {r t : B} (hrt : r ≠ t) :
    ggrSimpleEndReal c r (Finsupp.single t 1) =
      Finsupp.single t 1 +
        (2 * ((c.a r t : ℝ) / (c.a t r : ℝ)) *
          Real.cos ((c.k r t : ℝ) * Real.pi / M r t)) • Finsupp.single r 1 := by
  rw [ggrSimpleEndReal, LinearEquiv.coe_toLinearMap, Module.reflection_apply,
    ggrDualReal_single_of_ne c hrt, neg_smul, sub_neg_eq_add]

theorem ggrSimpleEndReal_mul_self (c : RealGGRCoeff M) (r : B) :
    ggrSimpleEndReal c r * ggrSimpleEndReal c r = 1 :=
  (isRealReflectionAt_reflection (ggrDualReal_single_self c r)).mul_self_eq_one

theorem isRealReflectionAt_ggrSimpleEndReal (c : RealGGRCoeff M) (r : B) :
    IsRealReflectionAt (ggrSimpleEndReal c r) (Finsupp.single r 1) :=
  isRealReflectionAt_reflection (ggrDualReal_single_self c r)

private noncomputable def finsuppOfReal (B : Type*) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℂ) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap ℝ ℂ)

private lemma finsuppOfReal_injective (B : Type*) : Function.Injective (finsuppOfReal B) := by
  intro x y h; ext b; have hb := DFunLike.congr_fun h b
  simp only [finsuppOfReal, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    Algebra.linearMap_apply, Complex.coe_algebraMap] at hb
  exact Complex.ofReal_injective hb

private lemma finsuppOfReal_single (s : B) :
    finsuppOfReal B (Finsupp.single s 1) = Finsupp.single s (1 : ℂ) := by
  ext b; by_cases hb : s = b <;> simp [finsuppOfReal, hb, Complex.coe_algebraMap]

private lemma finsuppOfReal_ggrSimpleEndReal (c : RealGGRCoeff M) (r : B) (x : B →₀ ℝ) :
    finsuppOfReal B (ggrSimpleEndReal c r x) =
      ggrSimpleEnd c.toComplex r (finsuppOfReal B x) := by
  have hlin : (finsuppOfReal B).comp (ggrSimpleEndReal c r) =
      ((ggrSimpleEnd c.toComplex r).restrictScalars ℝ).comp (finsuppOfReal B) := by
    refine Finsupp.basisSingleOne.ext fun t ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.coe_basisSingleOne, LinearMap.coe_restrictScalars,
      finsuppOfReal_single]
    by_cases hrt : r = t
    · subst hrt; rw [ggrSimpleEndReal_single_self, map_neg, finsuppOfReal_single,
        ggrSimpleEnd_single_self]
    · rw [ggrSimpleEndReal_single_of_ne c hrt, map_add, map_smul, finsuppOfReal_single,
        finsuppOfReal_single, ggrSimpleEnd_single_of_ne c.toComplex hrt,
        ← IsScalarTower.algebraMap_smul ℂ]
      simp [Complex.coe_algebraMap, Units.coe_map]
  exact LinearMap.congr_fun hlin x

/-- The real simple reflections `ggrSimpleEndReal c` satisfy the Coxeter relations of `M`,
deduced by embedding `B →₀ ℝ` into `B →₀ ℂ` via `Finsupp.mapRange`. -/
theorem isLiftable_ggrSimpleEndReal (c : RealGGRCoeff M) : M.IsLiftable (ggrSimpleEndReal c) := by
  intro r t; refine LinearMap.ext fun x ↦ finsuppOfReal_injective B ?_
  have hpow : ∀ (n : ℕ) (v : B →₀ ℝ),
      finsuppOfReal B (((ggrSimpleEndReal c r * ggrSimpleEndReal c t) ^ n) v) =
        ((ggrSimpleEnd c.toComplex r * ggrSimpleEnd c.toComplex t) ^ n) (finsuppOfReal B v) := by
    intro n; induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        finsuppOfReal_ggrSimpleEndReal, finsuppOfReal_ggrSimpleEndReal, ih,
        ← mul_apply_eq_comp, ← mul_apply_eq_comp]
  rw [hpow, isLiftable_ggrSimpleEnd c.toComplex r t, one_apply_eq_self, one_apply_eq_self]

/-- The real generalized geometric representation of `(W, S)` on `B →₀ ℝ` associated to
`c : RealGGRCoeff M` (`§3.3`, Remark 3.14). -/
noncomputable def ggrRepReal (cs : CoxeterSystem M W) (c : RealGGRCoeff M) :
    Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨ggrSimpleEndReal c, isLiftable_ggrSimpleEndReal c⟩

@[simp]
theorem ggrRepReal_simple (cs : CoxeterSystem M W) (c : RealGGRCoeff M) (r : B) :
    ggrRepReal cs c (cs.simple r) = ggrSimpleEndReal c r :=
  cs.lift_apply_simple (isLiftable_ggrSimpleEndReal c) r

theorem ggrRepReal_simple_single_self (cs : CoxeterSystem M W) (c : RealGGRCoeff M) (r : B) :
    ggrRepReal cs c (cs.simple r) (Finsupp.single r 1) = -Finsupp.single r 1 := by simp

theorem ggrRepReal_simple_single_of_ne (cs : CoxeterSystem M W) (c : RealGGRCoeff M)
    {r t : B} (hrt : r ≠ t) :
    ggrRepReal cs c (cs.simple r) (Finsupp.single t 1) =
      Finsupp.single t 1 +
        (2 * ((c.a r t : ℝ) / (c.a t r : ℝ)) *
          Real.cos ((c.k r t : ℝ) * Real.pi / M r t)) • Finsupp.single r 1 := by simp [hrt]

theorem isRealReflectionAt_ggrRepReal_simple (cs : CoxeterSystem M W) (c : RealGGRCoeff M)
    (r : B) : IsRealReflectionAt (ggrRepReal cs c (cs.simple r)) (Finsupp.single r 1) := by
  rw [ggrRepReal_simple]; exact isRealReflectionAt_ggrSimpleEndReal c r

/-- `ggrRepReal cs c` is a real generalized geometric representation with reflection basis
`Finsupp.basisSingleOne`. -/
theorem isRealGeneralizedGeometricRep_ggrRepReal (cs : CoxeterSystem M W) (c : RealGGRCoeff M) :
    IsRealGeneralizedGeometricRep cs (ggrRepReal cs c) :=
  isRealGeneralizedGeometricRep_iff.mpr ⟨Finsupp.basisSingleOne, fun r ↦ by
    simpa [Finsupp.coe_basisSingleOne] using isRealReflectionAt_ggrRepReal_simple cs c r⟩

/-- Base-changing `ggrRepReal cs c` to `ℂ` yields a representation canonically equivalent to
`ggrRep cs c.toComplex`. -/
noncomputable def ggrRepRealBaseChangeEquiv (cs : CoxeterSystem M W) (c : RealGGRCoeff M) :
    ((ggrRepReal cs c).baseChange ℂ).Equiv (ggrRep cs c.toComplex) :=
  let eLin : (ℂ ⊗[ℝ] (B →₀ ℝ)) ≃ₗ[ℂ] (B →₀ ℂ) :=
    (stdGeomBasis B).equiv Finsupp.basisSingleOne (Equiv.refl B)
  have heLin : ∀ s : B, eLin ((1 : ℂ) ⊗ₜ[ℝ] Finsupp.single s (1 : ℝ)) =
      Finsupp.single s (1 : ℂ) := fun s ↦ by rw [← stdGeomBasis_apply B s]; simp [eLin]
  Representation.Equiv.mk eLin fun w ↦ by
    refine cs.simple_induction
      (p := fun y ↦ eLin.toLinearMap ∘ₗ ((ggrRepReal cs c).baseChange ℂ) y =
        ggrRep cs c.toComplex y ∘ₗ eLin.toLinearMap) w
      (fun r ↦ (stdGeomBasis B).ext fun t ↦ ?_) (by simp [Module.End.one_eq_id])
      (fun w₁ w₂ h₁ h₂ ↦ by
        rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, stdGeomBasis_apply,
      Representation.baseChange_apply, LinearMap.baseChange_tmul, heLin]
    by_cases hrt : r = t
    · subst hrt; rw [ggrRepReal_simple_single_self, TensorProduct.tmul_neg, map_neg, heLin,
        ggrRep_simple_single_self]
    · rw [ggrRepReal_simple_single_of_ne cs c hrt, TensorProduct.tmul_add,
        TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ, map_add, map_smul,
        heLin, heLin, ggrRep_simple_single_of_ne cs c.toComplex hrt]
      simp [Complex.coe_algebraMap, Units.coe_map]

@[simp]
theorem ggrRepRealBaseChangeEquiv_one_tmul_single (cs : CoxeterSystem M W) (c : RealGGRCoeff M)
    (s : B) : ggrRepRealBaseChangeEquiv cs c ((1 : ℂ) ⊗ₜ[ℝ] Finsupp.single s (1 : ℝ)) =
      Finsupp.single s (1 : ℂ) := by
  dsimp only [ggrRepRealBaseChangeEquiv, Representation.Equiv.mk_apply]
  rw [← stdGeomBasis_apply B s]; simp

@[simp]
theorem ggrRepRealBaseChangeEquiv_symm_single (cs : CoxeterSystem M W) (c : RealGGRCoeff M)
    (s : B) : (ggrRepRealBaseChangeEquiv cs c).symm (Finsupp.single s (1 : ℂ)) =
      (1 : ℂ) ⊗ₜ[ℝ] Finsupp.single s (1 : ℝ) := by
  rw [← ggrRepRealBaseChangeEquiv_one_tmul_single cs c s, Representation.Equiv.symm_apply_apply]

end RealGGRConstruction

/-! ### Real Homology Characters, Gauge Equivalences, and Lemmas 3.8–3.11 -/

section RealCharactersAndLemmas

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The real multiplicative `1`-cocycle on `c.assocGraph` sending an oriented edge `(r, t)` to
`a_t^r / a_r^t ∈ ℝˣ`. -/
@[expose] def RealGGRCoeff.assocOneCocycleReal (c : RealGGRCoeff M) :
    c.assocGraph.OneCocycle ℝˣ where
  toFun d := c.a d.snd d.fst * (c.a d.fst d.snd)⁻¹
  map_symm' d := by
    change c.a d.fst d.snd * (c.a d.snd d.fst)⁻¹ = (c.a d.snd d.fst * (c.a d.fst d.snd)⁻¹)⁻¹
    rw [mul_inv, inv_inv, mul_comm]

@[simp]
theorem RealGGRCoeff.assocOneCocycleReal_apply (c : RealGGRCoeff M) (d : c.assocGraph.Dart) :
    c.assocOneCocycleReal d = c.a d.snd d.fst * (c.a d.fst d.snd)⁻¹ := rfl

/-- The real associated character `χ : H₁(\widetilde{G}) → ℝˣ` of `c : RealGGRCoeff M`. -/
@[expose] noncomputable def RealGGRCoeff.assocCharReal (c : RealGGRCoeff M) :
    Multiplicative c.assocGraph.FirstHomology →* ℝˣ :=
  c.assocOneCocycleReal.toHomologyChar

theorem RealGGRCoeff.assocCharReal_def (c : RealGGRCoeff M) :
    c.assocCharReal = c.assocOneCocycleReal.toHomologyChar := rfl

@[simp]
theorem RealGGRCoeff.assocCharReal_ofAdd_toFirstHomology (c : RealGGRCoeff M)
    {u : B} (p : c.assocGraph.Walk u u) :
    c.assocCharReal (Multiplicative.ofAdd p.toFirstHomology) = c.assocOneCocycleReal.walkProd p :=
  c.assocOneCocycleReal.toHomologyChar_ofAdd_toFirstHomology p

theorem RealGGRCoeff.toComplex_assocChar (c : RealGGRCoeff M) :
    c.toComplex.assocChar = (Units.map Complex.ofRealHom.toMonoidHom).comp c.assocCharReal := by
  refine SimpleGraph.homologyChar_eq_iff_forall_isCycle.mpr fun u p _ ↦ ?_
  have hwalk : ∀ {x y : B} (q : c.toComplex.assocGraph.Walk x y),
      c.toComplex.assocOneCocycle.walkProd q =
        (Units.map Complex.ofRealHom.toMonoidHom) (c.assocOneCocycleReal.walkProd q) := by
    intro x y q; induction q with
    | nil =>
      exact (SimpleGraph.OneCocycle.walkProd_nil _ _).trans
        ((map_one _).symm.trans (congrArg (Units.map Complex.ofRealHom.toMonoidHom)
          (SimpleGraph.OneCocycle.walkProd_nil _ _)).symm)
    | cons h q' ih =>
      refine (SimpleGraph.OneCocycle.walkProd_cons _ h q').trans
        ((congrArg₂ (· * ·) (by rw [FiniteGGRCoeff.assocOneCocycle_apply]; simp :
          c.toComplex.assocOneCocycle ⟨(_, _), h⟩ =
            (Units.map Complex.ofRealHom.toMonoidHom) (c.assocOneCocycleReal ⟨(_, _), h⟩))
          ih).trans ?_)
      rw [← map_mul]; exact congrArg (Units.map Complex.ofRealHom.toMonoidHom)
        (SimpleGraph.OneCocycle.walkProd_cons c.assocOneCocycleReal h q').symm
  exact (FiniteGGRCoeff.assocChar_ofAdd_toFirstHomology c.toComplex p).trans
    ((hwalk p).trans (congrArg (Units.map Complex.ofRealHom.toMonoidHom)
      (RealGGRCoeff.assocCharReal_ofAdd_toFirstHomology c p).symm))

private noncomputable def diagLinearEquivReal (f : B → ℝˣ) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  LinearEquiv.ofLinearMap
    (Finsupp.linearCombination ℝ fun s : B ↦ (f s : ℝ) • Finsupp.single s 1)
    (Finsupp.linearCombination ℝ fun s : B ↦ (((f s)⁻¹ : ℝˣ) : ℝ) • Finsupp.single s 1)
    (Finsupp.lhom_ext fun s r ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.linearCombination_single,
        map_smul, smul_smul]; simp [Finsupp.smul_single])
    (Finsupp.lhom_ext fun s r ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.linearCombination_single,
        map_smul, smul_smul]; simp [Finsupp.smul_single])

private lemma diagLinearEquivReal_single (f : B → ℝˣ) (s : B) :
    diagLinearEquivReal f (Finsupp.single s 1) = (f s : ℝ) • Finsupp.single s 1 := by
  change (Finsupp.linearCombination ℝ fun s ↦ (f s : ℝ) • Finsupp.single s 1)
    (Finsupp.single s 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- **Lemma 3.8 (real case)**: Equivalent real generalized geometric representations
`ggrRepReal cs c₁` and `ggrRepReal cs c₂` have the same angle parameters. -/
theorem ggrRepReal_equiv_angle_eq (cs : CoxeterSystem M W) {c₁ c₂ : RealGGRCoeff M}
    (e : (ggrRepReal cs c₁).Equiv (ggrRepReal cs c₂)) :
    c₁.toFiniteGGRAngle = c₂.toFiniteGGRAngle :=
  ggrRep_equiv_angle_eq cs ((ggrRepRealBaseChangeEquiv cs c₁).symm.trans
    ((e.baseChange ℂ).trans (ggrRepRealBaseChangeEquiv cs c₂)))

/-- **Lemma 3.9 (real case)**: Equivalent real generalized geometric representations with the same
angle parameters determine the same real homology character `assocCharReal`. -/
theorem ggrRepReal_equiv_assocCharReal_eq (cs : CoxeterSystem M W) {ang : FiniteGGRAngle M}
    {a₁ a₂ : B → B → ℝˣ} {ha₁ : ∀ r, a₁ r r = 1} {ha₂ : ∀ r, a₂ r r = 1}
    (e : (ggrRepReal cs ⟨ang, a₁, ha₁⟩).Equiv (ggrRepReal cs ⟨ang, a₂, ha₂⟩)) :
    (⟨ang, a₁, ha₁⟩ : RealGGRCoeff M).assocCharReal =
      (⟨ang, a₂, ha₂⟩ : RealGGRCoeff M).assocCharReal := by
  let c₁ : RealGGRCoeff M := ⟨ang, a₁, ha₁⟩
  let c₂ : RealGGRCoeff M := ⟨ang, a₂, ha₂⟩
  let eC : (ggrRep cs c₁.toComplex).Equiv (ggrRep cs c₂.toComplex) :=
    (ggrRepRealBaseChangeEquiv cs c₁).symm.trans
      ((e.baseChange ℂ).trans (ggrRepRealBaseChangeEquiv cs c₂))
  have hC : c₁.toComplex.assocChar = c₂.toComplex.assocChar := by
    dsimp only [RealGGRCoeff.toComplex] at eC ⊢
    exact ggrRep_equiv_assocChar_eq cs (ang := ang) eC
  rw [RealGGRCoeff.toComplex_assocChar, RealGGRCoeff.toComplex_assocChar] at hC
  exact MonoidHom.ext fun z ↦
    Units.map_injective (f := Complex.ofRealHom.toMonoidHom) Complex.ofReal_injective
      (DFunLike.congr_fun hC z)

/-- Combined parameter invariance of real **Lemmas 3.8 and 3.9**. -/
theorem ggrRepReal_equiv_sigma_eq (cs : CoxeterSystem M W) {c₁ c₂ : RealGGRCoeff M}
    (e : (ggrRepReal cs c₁).Equiv (ggrRepReal cs c₂)) :
    (⟨c₁.toFiniteGGRAngle, c₁.assocCharReal⟩ :
        (ang : FiniteGGRAngle M) × (Multiplicative ang.assocGraph.FirstHomology →* ℝˣ)) =
      ⟨c₂.toFiniteGGRAngle, c₂.assocCharReal⟩ := by
  have hang : c₁.toFiniteGGRAngle = c₂.toFiniteGGRAngle := ggrRepReal_equiv_angle_eq cs e
  cases c₁ with | mk ang₁ a₁ ha₁ => cases c₂ with | mk ang₂ a₂ ha₂ =>
  dsimp only at hang e; subst hang
  exact Sigma.ext rfl (heq_of_eq (ggrRepReal_equiv_assocCharReal_eq cs e))

/-- **Lemma 3.10 (real case)**: Every pair `(ang, χ)` of angle parameters and a real homology
character on `ang.assocGraph` is realized by explicit real GGR coefficients `(ang, a)`. -/
theorem exists_realGgrCoeff_of_angle_char (ang : FiniteGGRAngle M)
    (χ : Multiplicative ang.assocGraph.FirstHomology →* ℝˣ) :
    ∃ (a : B → B → ℝˣ) (ha : ∀ r, a r r = 1),
      (⟨ang, a, ha⟩ : RealGGRCoeff M).assocCharReal = χ := by
  classical
  obtain ⟨w, hw⟩ :=
    SimpleGraph.OneCocycle.toHomologyChar_surjective (G := ang.assocGraph) (Γ := ℝˣ) χ
  let a : B → B → ℝˣ := fun r t ↦
    if h : ang.assocGraph.Adj r t ∧ WellOrderingRel t r then w ⟨(t, r), h.1.symm⟩ else 1
  have ha : ∀ r, a r r = 1 := fun r ↦ by
    simp only [a, SimpleGraph.irrefl (G := ang.assocGraph), false_and, ↓reduceDIte]
  refine ⟨a, ha, ?_⟩
  rw [← hw, RealGGRCoeff.assocCharReal_def]; congr 1; ext ⟨⟨r, t⟩, hadj⟩
  simp only [RealGGRCoeff.assocOneCocycleReal_apply]
  rcases trichotomous_of WellOrderingRel r t with hrt | rfl | htr
  · have har : a r t = 1 :=
      dite_eq_right_iff.mpr fun h ↦ absurd h.2 (asymm_of WellOrderingRel hrt)
    have hat : a t r = w ⟨(r, t), hadj⟩ := by
      dsimp only [a]; split_ifs with h
      · rfl
      · exact absurd ⟨hadj.symm, hrt⟩ h
    simp [har, hat]
  · exact absurd rfl hadj.ne
  · have har : a r t = w ⟨(t, r), hadj.symm⟩ := by
      dsimp only [a]; split_ifs with h
      · rfl
      · exact absurd ⟨hadj, htr⟩ h
    have hat : a t r = 1 :=
      dite_eq_right_iff.mpr fun h ↦ absurd h.2 (asymm_of WellOrderingRel htr)
    have hsym : (⟨(t, r), hadj.symm⟩ : ang.assocGraph.Dart) =
        (⟨(r, t), hadj⟩ : ang.assocGraph.Dart).symm := rfl
    rw [har, hat, hsym, w.map_symm, one_mul, inv_inv]

/-- Sigma-type form of real **Lemma 3.10**. -/
theorem exists_realGgrCoeff_sigma_eq (ang : FiniteGGRAngle M)
    (χ : Multiplicative ang.assocGraph.FirstHomology →* ℝˣ) :
    ∃ c : RealGGRCoeff M,
      (⟨c.toFiniteGGRAngle, c.assocCharReal⟩ :
          (ang' : FiniteGGRAngle M) × (Multiplicative ang'.assocGraph.FirstHomology →* ℝˣ)) =
        ⟨ang, χ⟩ := by
  obtain ⟨a, ha, hχ⟩ := exists_realGgrCoeff_of_angle_char ang χ
  exact ⟨⟨ang, a, ha⟩, Sigma.ext rfl (heq_of_eq hχ)⟩

private lemma cos_k_pi_div_m_pos {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m) :
    0 < Real.cos ((k : ℝ) * Real.pi / m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ0 : 0 < (k : ℝ) * Real.pi / m := by positivity
  have hθpi2 : (k : ℝ) * Real.pi / m < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hm0 zero_lt_two]; have : (2 * k : ℝ) < m := by exact_mod_cast hkm
    nlinarith [Real.pi_pos]
  exact Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)).trans hθ0, hθpi2⟩

private lemma cos_k_pi_div_m_eq_zero_of_not_adj {ang : FiniteGGRAngle M} {r t : B}
    (hrt : r ≠ t) (hnadj : ¬ ang.assocGraph.Adj r t) :
    Real.cos ((ang.k r t : ℝ) * Real.pi / M r t) = 0 := by
  have h2le := ang.two_mul_le hrt
  have hnotlt : ¬ 2 * ang.k r t < M r t := fun hlt ↦
    hnadj (ang.assocGraph_adj_iff.mpr ⟨hrt, hlt⟩)
  have h2eq : 2 * ang.k r t = M r t := by omega
  have hmr : (M r t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ang.matrix_ne_zero r t)
  have h2r : 2 * (ang.k r t : ℝ) = M r t := by exact_mod_cast h2eq
  have hang : (ang.k r t : ℝ) * Real.pi / M r t = Real.pi / 2 := by field_simp; linarith
  rw [hang, Real.cos_pi_div_two]

/-- **Lemma 3.11 (real case)**: Two real GGR parameter tuples with the same angles and the same
real homology character define equivalent real generalized geometric representations via a
diagonal basis rescaling. -/
noncomputable def ggrRepRealEquivOfAssocCharEq (cs : CoxeterSystem M W) {ang : FiniteGGRAngle M}
    {a₁ a₂ : B → B → ℝˣ} {ha₁ : ∀ r, a₁ r r = 1} {ha₂ : ∀ r, a₂ r r = 1}
    (hχ : (⟨ang, a₁, ha₁⟩ : RealGGRCoeff M).assocCharReal =
      (⟨ang, a₂, ha₂⟩ : RealGGRCoeff M).assocCharReal) :
    (ggrRepReal cs ⟨ang, a₁, ha₁⟩).Equiv (ggrRepReal cs ⟨ang, a₂, ha₂⟩) := by
  let c₁ : RealGGRCoeff M := ⟨ang, a₁, ha₁⟩
  let c₂ : RealGGRCoeff M := ⟨ang, a₂, ha₂⟩
  have hgauge := (SimpleGraph.OneCocycle.toHomologyChar_eq_iff_gauge
    c₁.assocOneCocycleReal c₂.assocOneCocycleReal).mp hχ
  let f : B → ℝˣ := hgauge.choose
  have hf : ∀ d : ang.assocGraph.Dart,
      f d.fst * c₂.assocOneCocycleReal d = f d.snd * c₁.assocOneCocycleReal d :=
    hgauge.choose_spec
  refine Representation.Equiv.mk (diagLinearEquivReal f) fun w ↦ ?_
  refine cs.simple_induction
    (p := fun y ↦ (diagLinearEquivReal f).toLinearMap ∘ₗ ggrRepReal cs c₁ y =
      ggrRepReal cs c₂ y ∘ₗ (diagLinearEquivReal f).toLinearMap) w
    (fun r ↦ Finsupp.basisSingleOne.ext fun t ↦ ?_) (by simp [Module.End.one_eq_id])
    (fun w₁ w₂ h₁ h₂ ↦ by
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.coe_basisSingleOne]
  by_cases hrt : r = t
  · subst hrt; rw [diagLinearEquivReal_single, ggrRepReal_simple_single_self, map_neg,
      diagLinearEquivReal_single, map_smul, ggrRepReal_simple_single_self, smul_neg]
  · rw [ggrRepReal_simple_single_of_ne cs c₁ hrt, map_add, map_smul, diagLinearEquivReal_single,
      diagLinearEquivReal_single, map_smul, ggrRepReal_simple_single_of_ne cs c₂ hrt,
      smul_add, smul_smul, smul_smul]
    congr 2
    by_cases hadj : ang.assocGraph.Adj r t
    · have hd := congrArg Units.val (hf ⟨(r, t), hadj⟩)
      simp only [RealGGRCoeff.assocOneCocycleReal_apply, c₁, c₂, Units.val_mul,
        Units.val_inv_eq_inv_val] at hd
      have h11 : (a₁ t r : ℝ) ≠ 0 := Units.ne_zero _
      have h21 : (a₂ t r : ℝ) ≠ 0 := Units.ne_zero _
      have hc : (f r : ℝ) * ((a₁ r t : ℝ) / (a₁ t r : ℝ)) =
          (f t : ℝ) * ((a₂ r t : ℝ) / (a₂ t r : ℝ)) := by
        field_simp at hd ⊢; linear_combination hd
      dsimp only [c₁, c₂]
      linear_combination 2 * Real.cos ((ang.k r t : ℝ) * Real.pi / M r t) * hc
    · dsimp only [c₁, c₂]; rw [cos_k_pi_div_m_eq_zero_of_not_adj hrt hadj]; ring

/-- Unbundled equivalence characterization for `ggrRepReal cs c₁` and `ggrRepReal cs c₂`. -/
theorem ggrRepReal_equiv_iff (cs : CoxeterSystem M W) {c₁ c₂ : RealGGRCoeff M} :
    Nonempty ((ggrRepReal cs c₁).Equiv (ggrRepReal cs c₂)) ↔
      (⟨c₁.toFiniteGGRAngle, c₁.assocCharReal⟩ :
          (ang : FiniteGGRAngle M) × (Multiplicative ang.assocGraph.FirstHomology →* ℝˣ)) =
        ⟨c₂.toFiniteGGRAngle, c₂.assocCharReal⟩ := by
  refine ⟨fun ⟨e⟩ ↦ ggrRepReal_equiv_sigma_eq cs e, fun h ↦ ?_⟩
  cases c₁ with | mk ang₁ a₁ ha₁ => cases c₂ with | mk ang₂ a₂ ha₂ =>
  have hang : ang₁ = ang₂ := congrArg Sigma.fst h; subst hang
  exact ⟨ggrRepRealEquivOfAssocCharEq cs (eq_of_heq ((Sigma.ext_iff.mp h).2))⟩

end RealCharactersAndLemmas

/-! ### Parameter Extraction for Arbitrary Real GGRs and Remark 3.14 -/

section RealExtractionAndClassification

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Any real generalized geometric representation (when `∀ r t, M r t ≠ 0`) is equivalent to
`ggrRepReal cs c` for some `c : RealGGRCoeff M`. -/
theorem exists_realGgrCoeff_equiv_of_isRealGeneralizedGeometricRep
    (hm : ∀ r t, M r t ≠ 0) {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : Representation ℝ W V} (hρ : IsRealGeneralizedGeometricRep cs ρ) :
    ∃ c : RealGGRCoeff M, Nonempty (ρ.Equiv (ggrRepReal cs c)) := by
  classical
  obtain ⟨b, hb⟩ := isRealGeneralizedGeometricRep_iff.mp hρ
  let bC : Module.Basis B ℂ (ℂ ⊗[ℝ] V) := b.baseChange ℂ
  have hbC : ∀ s : B, IsReflectionAt ((ρ.baseChange ℂ) (cs.simple s)) (bC s) := fun s ↦ by
    rw [Representation.baseChange_apply, Module.Basis.baseChange_apply]
    exact isReflectionAt_baseChange (hb s)
  obtain ⟨c', hc'⟩ := exists_ggrCoeff_of_basis cs hm bC hbC
  have hmat : ∀ {r t : B}, r ≠ t →
      ((b.repr (ρ (cs.simple r) (b t)) r : ℝ) : ℂ) =
        2 * ((c'.a r t : ℂ) / (c'.a t r : ℂ)) *
          (Real.cos ((c'.k r t : ℝ) * Real.pi / M r t) : ℂ) ∧
      ρ (cs.simple r) (b t) = b t + (b.repr (ρ (cs.simple r) (b t)) r) • b r := by
    intro r t hrt
    have heq := LinearMap.congr_fun (hc' (cs.simple r)) ((1 : ℂ) ⊗ₜ[ℝ] b t)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.baseChange_apply,
      LinearMap.baseChange_tmul] at heq
    have hbt : bC.repr ((1 : ℂ) ⊗ₜ[ℝ] b t) = Finsupp.single t (1 : ℂ) := by
      rw [← Module.Basis.baseChange_apply, bC.repr_self]
    rw [hbt, ggrRep_simple_single_of_ne cs c' hrt] at heq
    have hcoord : ∀ s : B, ((b.repr (ρ (cs.simple r) (b t)) s : ℝ) : ℂ) =
        (Finsupp.single t (1 : ℂ) +
          (2 * ((c'.a r t : ℂ) / (c'.a t r : ℂ)) *
            (Real.cos ((c'.k r t : ℝ) * Real.pi / M r t) : ℂ)) •
            Finsupp.single r (1 : ℂ)) s := fun s ↦ by
      simpa [bC, Module.Basis.baseChange_repr_tmul] using DFunLike.congr_fun heq s
    have hcr := hcoord r
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
      hrt.symm, ↓reduceIte, zero_add, smul_eq_mul, mul_one] at hcr
    have hdecomp : b.repr (ρ (cs.simple r) (b t)) =
        Finsupp.single t (1 : ℝ) +
          (b.repr (ρ (cs.simple r) (b t)) r) • Finsupp.single r (1 : ℝ) := by
      ext s; refine Complex.ofReal_injective ?_; rw [hcoord s]
      by_cases hst : t = s <;> by_cases hsr : r = s
      · exact absurd (hsr.trans hst.symm) hrt
      · simp [hst, hsr]
      · subst hsr; simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
          hst, ↓reduceIte, zero_add, smul_eq_mul, mul_one]; exact hcr.symm
      · simp [hst, hsr]
    refine ⟨hcr, b.repr.injective ?_⟩; nth_rw 1 [hdecomp]; simp [b.repr_self]
  let β : B → B → ℝ := fun r t ↦
    b.repr (ρ (cs.simple r) (b t)) r / (2 * Real.cos ((c'.k r t : ℝ) * Real.pi / M r t))
  have hβC : ∀ d : c'.toFiniteGGRAngle.assocGraph.Dart,
      (β d.snd d.fst : ℂ) = ((c'.assocOneCocycle d : ℂˣ) : ℂ) := fun d ↦ by
    have hadj := c'.toFiniteGGRAngle.assocGraph_adj_iff.mp d.adj
    have h2k : 2 * c'.k d.snd d.fst < M d.snd d.fst := by
      simpa [c'.k_symm d.snd d.fst, M.symmetric d.snd d.fst] using hadj.2
    have hcos_ne : (Real.cos ((c'.k d.snd d.fst : ℝ) * Real.pi / M d.snd d.fst) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (cos_k_pi_div_m_pos (c'.one_le hadj.1.symm) h2k).ne'
    simp only [β, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      (hmat hadj.1.symm).1, FiniteGGRCoeff.assocOneCocycle_apply, Units.val_mul,
      Units.val_inv_eq_inv_val]
    field_simp [hcos_ne]
  let wReal : c'.toFiniteGGRAngle.assocGraph.OneCocycle ℝˣ :=
    { toFun := fun d ↦ Units.mk0 (β d.snd d.fst) fun hz ↦ by
        have hzC : (β d.snd d.fst : ℂ) = 0 := by simp [hz]
        rw [hβC d] at hzC; exact Units.ne_zero _ hzC
      map_symm' := fun d ↦ Units.ext <| Complex.ofReal_injective <| by
        simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Complex.ofReal_inv, hβC,
          c'.assocOneCocycle.map_symm] }
  obtain ⟨a, ha, hc⟩ := exists_realGgrCoeff_of_angle_char c'.toFiniteGGRAngle wReal.toHomologyChar
  let c : RealGGRCoeff M := ⟨c'.toFiniteGGRAngle, a, ha⟩
  have hgauge := (SimpleGraph.OneCocycle.toHomologyChar_eq_iff_gauge
    wReal c.assocOneCocycleReal).mp hc.symm
  let f : B → ℝˣ := hgauge.choose
  have hf : ∀ d : c.assocGraph.Dart,
      f d.fst * c.assocOneCocycleReal d = f d.snd * wReal d := hgauge.choose_spec
  let eLin : V ≃ₗ[ℝ] (B →₀ ℝ) := b.repr.trans (diagLinearEquivReal f)
  refine ⟨c, ⟨Representation.Equiv.mk eLin fun g ↦ ?_⟩⟩
  refine cs.simple_induction
    (p := fun y ↦ eLin.toLinearMap ∘ₗ ρ y = ggrRepReal cs c y ∘ₗ eLin.toLinearMap) g
    (fun r ↦ b.ext fun t ↦ ?_) (by simp [Module.End.one_eq_id])
    (fun w₁ w₂ h₁ h₂ ↦ by
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])
  have heLin_b : ∀ s : B, eLin (b s) = (f s : ℝ) • Finsupp.single s 1 := fun s ↦ by
    simp [eLin, diagLinearEquivReal_single]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  by_cases hrt : r = t
  · subst hrt
    rw [(hb r).apply_self, map_neg, heLin_b r, map_smul, ggrRepReal_simple_single_self, smul_neg]
  · obtain ⟨hmat_c, hmat_vec⟩ := hmat hrt
    rw [hmat_vec, map_add, map_smul, heLin_b t, heLin_b r, map_smul,
      ggrRepReal_simple_single_of_ne cs c hrt, smul_add, smul_smul, smul_smul]
    congr 2
    by_cases hadj : c.assocGraph.Adj t r
    · have hd := congrArg Units.val (hf ⟨(t, r), hadj⟩)
      simp only [RealGGRCoeff.assocOneCocycleReal_apply, c, Units.val_mul,
        Units.val_inv_eq_inv_val] at hd
      have h2k : 2 * c.k r t < M r t := by
        simpa [c.k_symm r t, M.symmetric r t] using (c.assocGraph_adj_iff.mp hadj).2
      have hcos_ne : Real.cos ((c'.k r t : ℝ) * Real.pi / M r t) ≠ 0 :=
        (cos_k_pi_div_m_pos (c.one_le hrt) h2k).ne'
      have hw : (wReal ⟨(t, r), hadj⟩ : ℝ) = β r t := rfl
      rw [hw] at hd; dsimp only [β] at hd
      have h10 : (a t r : ℝ) ≠ 0 := Units.ne_zero _
      change b.repr (ρ (cs.simple r) (b t)) r * (f r : ℝ) =
        (f t : ℝ) * (2 * ((a r t : ℝ) / (a t r : ℝ)) *
          Real.cos ((c'.k r t : ℝ) * Real.pi / M r t))
      field_simp [h10, hcos_ne] at hd ⊢; linarith
    · have hcos := cos_k_pi_div_m_eq_zero_of_not_adj (Ne.symm hrt) hadj
      rw [c.k_symm t r, M.symmetric t r] at hcos
      have hbr0 : b.repr (ρ (cs.simple r) (b t)) r = 0 := by
        apply Complex.ofReal_injective
        rw [hmat_c, show Real.cos ((c'.k r t : ℝ) * Real.pi / M r t) =
          Real.cos ((c.k r t : ℝ) * Real.pi / M r t) from rfl, hcos, Complex.ofReal_zero]; ring
      change b.repr (ρ (cs.simple r) (b t)) r * (f r : ℝ) =
        (f t : ℝ) * (2 * ((a r t : ℝ) / (a t r : ℝ)) *
          Real.cos ((c.k r t : ℝ) * Real.pi / M r t))
      rw [hbr0, hcos]; ring

/-- Setoid of representation equivalence on real generalized geometric representations on
`B →₀ ℝ`. -/
@[expose] def realGgrIsoClassSetoid :
    Setoid {ρ : Representation ℝ W (B →₀ ℝ) // IsRealGeneralizedGeometricRep cs ρ} where
  r ρ₁ ρ₂ := Nonempty (ρ₁.1.Equiv ρ₂.1)
  iseqv :=
    { refl := fun _ ↦ ⟨Representation.Equiv.refl _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes of real generalized geometric representations of `(W, S)` on
`B →₀ ℝ`. -/
@[expose] def RealGGRIsoClass : Type _ := Quotient (realGgrIsoClassSetoid cs)

/-- Canonical class in `RealGGRIsoClass cs` of a real generalized geometric representation on
`B →₀ ℝ`. -/
def RealGGRIsoClass.mk (ρ : Representation ℝ W (B →₀ ℝ))
    (hρ : IsRealGeneralizedGeometricRep cs ρ) : RealGGRIsoClass cs :=
  Quotient.mk (realGgrIsoClassSetoid cs) ⟨ρ, hρ⟩

theorem RealGGRIsoClass.mk_eq_iff {ρ₁ ρ₂ : Representation ℝ W (B →₀ ℝ)}
    (h₁ : IsRealGeneralizedGeometricRep cs ρ₁) (h₂ : IsRealGeneralizedGeometricRep cs ρ₂) :
    RealGGRIsoClass.mk cs ρ₁ h₁ = RealGGRIsoClass.mk cs ρ₂ h₂ ↔ Nonempty (ρ₁.Equiv ρ₂) :=
  Quotient.eq (r := realGgrIsoClassSetoid cs)

/-- Isomorphism class in `RealGGRIsoClass cs` determined by `c : RealGGRCoeff M`. -/
noncomputable def realGgrRepIsoClass (c : RealGGRCoeff M) : RealGGRIsoClass cs :=
  RealGGRIsoClass.mk cs (ggrRepReal cs c) (isRealGeneralizedGeometricRep_ggrRepReal cs c)

private noncomputable def repOfLinearEquivReal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ W V) (e : V ≃ₗ[ℝ] (B →₀ ℝ)) : Representation ℝ W (B →₀ ℝ) where
  toFun w := e.toLinearMap ∘ₗ ρ w ∘ₗ e.symm.toLinearMap
  map_one' := by ext x; simp
  map_mul' w₁ w₂ := by
    ext x; simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]

private noncomputable def equivRepOfLinearEquivReal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ W V) (e : V ≃ₗ[ℝ] (B →₀ ℝ)) : ρ.Equiv (repOfLinearEquivReal ρ e) :=
  Representation.Equiv.mk e fun w ↦ by ext x; simp [repOfLinearEquivReal]

/-- Canonical map sending any real generalized geometric representation `(V, ρ)` to its
isomorphism class in `RealGGRIsoClass cs`. -/
noncomputable def toRealGgrIsoClass {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : Representation ℝ W V} (hρ : IsRealGeneralizedGeometricRep cs ρ) : RealGGRIsoClass cs :=
  let b := (isRealGeneralizedGeometricRep_iff.mp hρ).choose
  RealGGRIsoClass.mk cs (repOfLinearEquivReal ρ b.repr)
    (hρ.of_equiv (equivRepOfLinearEquivReal ρ b.repr))

theorem toRealGgrIsoClass_eq_iff {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {ρ₁ : Representation ℝ W V₁}
    {ρ₂ : Representation ℝ W V₂} (h₁ : IsRealGeneralizedGeometricRep cs ρ₁)
    (h₂ : IsRealGeneralizedGeometricRep cs ρ₂) :
    toRealGgrIsoClass cs h₁ = toRealGgrIsoClass cs h₂ ↔ Nonempty (ρ₁.Equiv ρ₂) := by
  dsimp only [toRealGgrIsoClass]; rw [RealGGRIsoClass.mk_eq_iff]
  let e₁ := equivRepOfLinearEquivReal ρ₁ (isRealGeneralizedGeometricRep_iff.mp h₁).choose.repr
  let e₂ := equivRepOfLinearEquivReal ρ₂ (isRealGeneralizedGeometricRep_iff.mp h₂).choose.repr
  exact ⟨fun ⟨f⟩ ↦ ⟨e₁.trans (f.trans e₂.symm)⟩, fun ⟨f⟩ ↦ ⟨e₁.symm.trans (f.trans e₂)⟩⟩

@[simp]
theorem toRealGgrIsoClass_mk {ρ : Representation ℝ W (B →₀ ℝ)}
    (hρ : IsRealGeneralizedGeometricRep cs ρ) :
    toRealGgrIsoClass cs hρ = RealGGRIsoClass.mk cs ρ hρ := by
  dsimp only [toRealGgrIsoClass]; rw [RealGGRIsoClass.mk_eq_iff]
  exact ⟨(equivRepOfLinearEquivReal ρ (isRealGeneralizedGeometricRep_iff.mp hρ).choose.repr).symm⟩

theorem toRealGgrIsoClass_ggrRepReal (c : RealGGRCoeff M) :
    toRealGgrIsoClass cs (isRealGeneralizedGeometricRep_ggrRepReal cs c) =
      realGgrRepIsoClass cs c :=
  toRealGgrIsoClass_mk cs (isRealGeneralizedGeometricRep_ggrRepReal cs c)

theorem exists_realGgrCoeff_toRealGgrIsoClass_eq (hm : ∀ r t, M r t ≠ 0) {V : Type*}
    [AddCommGroup V] [Module ℝ V] {ρ : Representation ℝ W V}
    (hρ : IsRealGeneralizedGeometricRep cs ρ) :
    ∃ c : RealGGRCoeff M, toRealGgrIsoClass cs hρ = realGgrRepIsoClass cs c := by
  obtain ⟨c, hc⟩ := exists_realGgrCoeff_equiv_of_isRealGeneralizedGeometricRep cs hm hρ
  exact ⟨c, by rw [← toRealGgrIsoClass_ggrRepReal, toRealGgrIsoClass_eq_iff]; exact hc⟩

/-- **Remark 3.14 (Classification over `ℝ`)**: Explicit bijection between isomorphism classes of
real generalized geometric representations `RealGGRIsoClass cs` and pairs `(ang, χ)` of angle
data and real homology characters `Multiplicative ang.assocGraph.FirstHomology →* ℝˣ`. -/
noncomputable def realGgrClassificationEquiv (hm : ∀ r t, M r t ≠ 0) :
    RealGGRIsoClass cs ≃
      (ang : FiniteGGRAngle M) × (Multiplicative ang.assocGraph.FirstHomology →* ℝˣ) where
  toFun := Quotient.lift
    (fun ρ ↦
      let c := (exists_realGgrCoeff_equiv_of_isRealGeneralizedGeometricRep cs hm ρ.2).choose
      ⟨c.toFiniteGGRAngle, c.assocCharReal⟩)
    (fun ρ₁ ρ₂ ⟨e⟩ ↦ by
      obtain ⟨e₁⟩ :=
        (exists_realGgrCoeff_equiv_of_isRealGeneralizedGeometricRep cs hm ρ₁.2).choose_spec
      obtain ⟨e₂⟩ :=
        (exists_realGgrCoeff_equiv_of_isRealGeneralizedGeometricRep cs hm ρ₂.2).choose_spec
      exact ggrRepReal_equiv_sigma_eq cs (e₁.symm.trans (e.trans e₂)))
  invFun p := realGgrRepIsoClass cs (exists_realGgrCoeff_sigma_eq p.1 p.2).choose
  left_inv q := Quotient.inductionOn q fun ρ ↦ by
    dsimp only
    let c₁ := (exists_realGgrCoeff_equiv_of_isRealGeneralizedGeometricRep cs hm ρ.2).choose
    obtain ⟨e₁⟩ :=
      (exists_realGgrCoeff_equiv_of_isRealGeneralizedGeometricRep cs hm ρ.2).choose_spec
    obtain ⟨e₂⟩ := (ggrRepReal_equiv_iff cs).mpr
      (exists_realGgrCoeff_sigma_eq c₁.toFiniteGGRAngle c₁.assocCharReal).choose_spec
    exact (RealGGRIsoClass.mk_eq_iff cs _ _).mpr ⟨e₂.trans e₁.symm⟩
  right_inv p := by
    rcases p with ⟨ang, χ⟩; dsimp only
    let c₁ := (exists_realGgrCoeff_sigma_eq ang χ).choose
    obtain ⟨e₂⟩ := (exists_realGgrCoeff_equiv_of_isRealGeneralizedGeometricRep cs hm
      (isRealGeneralizedGeometricRep_ggrRepReal cs c₁)).choose_spec
    exact (ggrRepReal_equiv_sigma_eq cs e₂.symm).trans
      (exists_realGgrCoeff_sigma_eq ang χ).choose_spec

@[simp]
theorem realGgrClassificationEquiv_realGgrRepIsoClass (hm : ∀ r t, M r t ≠ 0)
    (c : RealGGRCoeff M) : realGgrClassificationEquiv cs hm (realGgrRepIsoClass cs c) =
      ⟨c.toFiniteGGRAngle, c.assocCharReal⟩ := by
  dsimp only [realGgrClassificationEquiv, realGgrRepIsoClass, RealGGRIsoClass.mk]
  obtain ⟨e⟩ := (exists_realGgrCoeff_equiv_of_isRealGeneralizedGeometricRep cs hm
    (isRealGeneralizedGeometricRep_ggrRepReal cs c)).choose_spec
  exact ggrRepReal_equiv_sigma_eq cs e.symm

theorem realGgrClassificationEquiv_toRealGgrIsoClass_ggrRepReal (hm : ∀ r t, M r t ≠ 0)
    (c : RealGGRCoeff M) : realGgrClassificationEquiv cs hm
        (toRealGgrIsoClass cs (isRealGeneralizedGeometricRep_ggrRepReal cs c)) =
      ⟨c.toFiniteGGRAngle, c.assocCharReal⟩ := by
  rw [toRealGgrIsoClass_ggrRepReal, realGgrClassificationEquiv_realGgrRepIsoClass]

@[simp]
theorem realGgrClassificationEquiv_symm_apply_realGgrCoeff (hm : ∀ r t, M r t ≠ 0)
    (c : RealGGRCoeff M) :
    (realGgrClassificationEquiv cs hm).symm ⟨c.toFiniteGGRAngle, c.assocCharReal⟩ =
      realGgrRepIsoClass cs c := by
  apply (realGgrClassificationEquiv cs hm).injective
  rw [Equiv.apply_symm_apply, realGgrClassificationEquiv_realGgrRepIsoClass]

end RealExtractionAndClassification

/-! ### Canonical Bridge to `cs.geometricRepresentation` and Real `endSubalgebra` -/

section RealGeometricBridgeAndEndSubalgebra

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- TauCeti's canonical real geometric representation `cs.geometricRepresentation` is a real
generalized geometric representation with basis `Finsupp.basisSingleOne`. -/
theorem isRealGeneralizedGeometricRep_geometricRepresentation :
    IsRealGeneralizedGeometricRep cs cs.geometricRepresentation := by
  refine isRealGeneralizedGeometricRep_iff.mpr ⟨Finsupp.basisSingleOne, fun s ↦ ?_⟩
  let f : Module.Dual ℝ (B →₀ ℝ) := (2 : ℝ) • M.geometricForm (Finsupp.single s 1)
  have hf : f (Finsupp.basisSingleOne s) = 2 := by simp [f, Finsupp.coe_basisSingleOne]
  have hT : cs.geometricRepresentation (cs.simple s) = (Module.reflection hf).toLinearMap := by
    refine LinearMap.ext fun v ↦ ?_
    rw [CoxeterSystem.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply,
      LinearEquiv.coe_toLinearMap, Module.reflection_apply]; simp [f, Finsupp.coe_basisSingleOne]
  rw [hT]; exact isRealReflectionAt_reflection hf

/-- The trivial-cocycle real GGR parameters `(k = 1, a = 1)` corresponding to
`cs.geometricRepresentation`. -/
@[expose] noncomputable def oneCoeffReal {B : Type*} (M : CoxeterMatrix B)
    (hm : ∀ r t, M r t ≠ 0) : RealGGRCoeff M where
  toFiniteGGRAngle := oneAngle M hm
  a _ _ := 1
  a_diag _ := rfl

@[simp]
theorem oneCoeffReal_assocCharReal {B : Type*} (M : CoxeterMatrix B) (hm : ∀ r t, M r t ≠ 0) :
    (oneCoeffReal M hm).assocCharReal = 1 := by
  have hc : (oneCoeffReal M hm).assocOneCocycleReal = 1 := by
    ext d : 2; rw [RealGGRCoeff.assocOneCocycleReal_apply, SimpleGraph.OneCocycle.one_apply]
    simp [oneCoeffReal]
  rw [RealGGRCoeff.assocCharReal_def, hc, SimpleGraph.OneCocycle.toHomologyChar_one]

/-- TauCeti's canonical `cs.geometricRepresentation` coincides on the nose with
`ggrRepReal cs (oneCoeffReal M hm)`. -/
theorem geometricRepresentation_eq_ggrRepReal (hm : ∀ r t, M r t ≠ 0) :
    cs.geometricRepresentation = ggrRepReal cs (oneCoeffReal M hm) := by
  refine cs.ext_simple fun r ↦ Finsupp.basisSingleOne.ext fun t ↦ ?_
  simp only [Finsupp.coe_basisSingleOne, CoxeterSystem.geometricRepresentation_simple,
    CoxeterMatrix.geometricReflection_apply, CoxeterMatrix.geometricForm_single_single,
    one_mul, mul_neg]
  by_cases hrt : r = t
  · subst hrt; simp only [CoxeterMatrix.diagonal, Nat.cast_one, div_one, Real.cos_pi, mul_neg,
      mul_one, ggrRepReal_simple_single_self]; module
  · rw [ggrRepReal_simple_single_of_ne cs (oneCoeffReal M hm) hrt]
    simp [oneCoeffReal, hrt, sub_eq_add_neg]

/-- `cs.geometricRepresentation` maps to `(oneAngle M hm, 1)` under
`realGgrClassificationEquiv`. -/
theorem realGgrClassificationEquiv_toRealGgrIsoClass_geometricRepresentation
    (hm : ∀ r t, M r t ≠ 0) : realGgrClassificationEquiv cs hm
        (toRealGgrIsoClass cs (isRealGeneralizedGeometricRep_geometricRepresentation cs)) =
      ⟨oneAngle M hm, 1⟩ := by
  have heq :
      toRealGgrIsoClass cs (isRealGeneralizedGeometricRep_geometricRepresentation cs) =
        realGgrRepIsoClass cs (oneCoeffReal M hm) := by
    rw [← toRealGgrIsoClass_ggrRepReal, toRealGgrIsoClass_eq_iff,
      geometricRepresentation_eq_ggrRepReal cs hm]
    exact ⟨Representation.Equiv.refl _⟩
  rw [heq, realGgrClassificationEquiv_realGgrRepIsoClass, oneCoeffReal_assocCharReal]; rfl

private lemma endSubalgebraReal_single_eq_smul (c : RealGGRCoeff M)
    (f : (ggrRepReal cs c).endSubalgebra) (s : B) :
    f.1 (Finsupp.single s 1) = (f.1 (Finsupp.single s 1) s) • Finsupp.single s 1 := by
  have hact : ggrRepReal cs c (cs.simple s) (f.1 (Finsupp.single s 1)) =
      -(f.1 (Finsupp.single s 1)) := by
    have h1 := LinearMap.congr_fun
      ((Representation.mem_endSubalgebra_iff.mp f.2) (cs.simple s)) (Finsupp.single s 1)
    simp only [LinearMap.comp_apply, ggrRepReal_simple_single_self, map_neg] at h1; exact h1.symm
  have hmem : f.1 (Finsupp.single s 1) ∈ Submodule.span ℝ {Finsupp.single s (1 : ℝ)} := by
    have hs := (isRealReflectionAt_ggrRepReal_simple cs c s).sub_apply_mem_span
      (f.1 (Finsupp.single s 1))
    rw [hact, sub_neg_eq_add, ← two_smul ℝ _] at hs
    simpa using (Submodule.span ℝ {Finsupp.single s (1 : ℝ)}).smul_mem (2⁻¹ : ℝ) hs
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hmem
  have heval := congrArg (fun g : B →₀ ℝ ↦ g s) hμ
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at heval
  exact hμ.symm.trans (by rw [heval])

private lemma endSubalgebraReal_coeff_eq_of_reachable (c : RealGGRCoeff M)
    (f : (ggrRepReal cs c).endSubalgebra) {r t : B} (h : c.assocGraph.Reachable r t) :
    f.1 (Finsupp.single r 1) r = f.1 (Finsupp.single t 1) t := by
  let fBC : ((ggrRepReal cs c).baseChange ℂ).endSubalgebra :=
    ⟨f.1.baseChange ℂ, (Representation.mem_endSubalgebra_iff).mpr fun w ↦ by
      rw [Representation.baseChange_apply, ← LinearMap.baseChange_comp,
        ← LinearMap.baseChange_comp, (Representation.mem_endSubalgebra_iff.mp f.2) w]⟩
  let fC : (ggrRep cs c.toComplex).endSubalgebra :=
    Representation.endSubalgebraAlgEquivOfEquiv (ggrRepRealBaseChangeEquiv cs c) fBC
  have hfC : ∀ s : B,
      fC.1 (Finsupp.single s (1 : ℂ)) s = (f.1 (Finsupp.single s 1) s : ℂ) := fun s ↦ by
    have hs := endSubalgebraReal_single_eq_smul cs c f s; dsimp only [fC]
    rw [Representation.coe_endSubalgebraAlgEquivOfEquiv_apply,
      ggrRepRealBaseChangeEquiv_symm_single]
    change ((ggrRepRealBaseChangeEquiv cs c)
      ((f.1.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℝ] Finsupp.single s (1 : ℝ)))) s = _
    rw [LinearMap.baseChange_tmul, hs, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ,
      map_smul, ggrRepRealBaseChangeEquiv_one_tmul_single, Finsupp.smul_apply,
      Finsupp.single_eq_same]
    simp [Complex.coe_algebraMap]
  have hC : fC.1 (Finsupp.single r 1) r = fC.1 (Finsupp.single t 1) t := by
    rw [← ggrEndSubalgebraEquiv_apply cs c.toComplex fC r,
      ← ggrEndSubalgebraEquiv_apply cs c.toComplex fC t]
    have h' : c.toComplex.assocGraph.Reachable r t := by
      dsimp only [RealGGRCoeff.toComplex]; exact h
    exact congrArg (ggrEndSubalgebraEquiv cs c.toComplex fC)
      (SimpleGraph.ConnectedComponent.sound h')
  rw [hfC r, hfC t] at hC; exact Complex.ofReal_injective hC

private noncomputable def diagConnectedEndReal (c : RealGGRCoeff M)
    (φ : c.assocGraph.ConnectedComponent → ℝ) : (ggrRepReal cs c).endSubalgebra where
  val := Finsupp.linearCombination ℝ fun s : B ↦
    φ (c.assocGraph.connectedComponentMk s) • Finsupp.single s 1
  property := (Representation.mem_endSubalgebra_iff).mpr fun g ↦ by
    refine cs.simple_induction
      (p := fun y ↦
        (Finsupp.linearCombination ℝ fun s : B ↦
          φ (c.assocGraph.connectedComponentMk s) • Finsupp.single s 1) ∘ₗ ggrRepReal cs c y =
        ggrRepReal cs c y ∘ₗ (Finsupp.linearCombination ℝ fun s : B ↦
          φ (c.assocGraph.connectedComponentMk s) • Finsupp.single s 1)) g
      (fun r ↦ Finsupp.basisSingleOne.ext fun t ↦ ?_) (by simp [Module.End.one_eq_id])
      (fun w₁ w₂ h₁ h₂ ↦ by
        rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h₁,
          LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])
    simp only [LinearMap.comp_apply, Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single,
      one_smul]
    by_cases hrt : r = t
    · subst hrt; rw [ggrRepReal_simple_single_self, map_neg, Finsupp.linearCombination_single,
        one_smul, map_smul, ggrRepReal_simple_single_self, smul_neg]
    · rw [ggrRepReal_simple_single_of_ne cs c hrt, map_add, map_smul, map_smul,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
        ggrRepReal_simple_single_of_ne cs c hrt, smul_add, smul_smul, smul_smul]
      congr 2
      by_cases hadj : c.assocGraph.Adj r t
      · rw [SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable, mul_comm]
      · rw [cos_k_pi_div_m_eq_zero_of_not_adj hrt hadj]; ring

/-- **Corollary 3.17 (real case)**: Explicit `ℝ`-algebra isomorphism identifying
`(ggrRepReal cs c).endSubalgebra` with `c.assocGraph.ConnectedComponent → ℝ`. -/
noncomputable def ggrEndSubalgebraRealEquiv (c : RealGGRCoeff M) :
    (ggrRepReal cs c).endSubalgebra ≃ₐ[ℝ] (c.assocGraph.ConnectedComponent → ℝ) where
  toFun f C := Quot.liftOn C (fun s ↦ f.1 (Finsupp.single s 1) s) fun _ _ h ↦
    endSubalgebraReal_coeff_eq_of_reachable cs c f (SimpleGraph.ConnectedComponent.exact
      (SimpleGraph.ConnectedComponent.sound h))
  invFun φ := diagConnectedEndReal cs c φ
  left_inv f := Subtype.ext <| Finsupp.basisSingleOne.ext fun s ↦ by
    simp only [Finsupp.coe_basisSingleOne]
    change (Finsupp.linearCombination ℝ fun s' : B ↦
      f.1 (Finsupp.single s' 1) s' • Finsupp.single s' 1) (Finsupp.single s 1) =
        f.1 (Finsupp.single s 1)
    rw [Finsupp.linearCombination_single, one_smul]
    exact (endSubalgebraReal_single_eq_smul cs c f s).symm
  right_inv φ := funext fun C ↦ C.ind fun s ↦ by
    change (diagConnectedEndReal cs c φ).1 (Finsupp.single s 1) s =
      φ (c.assocGraph.connectedComponentMk s); simp [diagConnectedEndReal]
  map_mul' f₁ f₂ := funext fun C ↦ C.ind fun s ↦ by
    change (f₁.1 (f₂.1 (Finsupp.single s 1))) s =
      f₁.1 (Finsupp.single s 1) s * f₂.1 (Finsupp.single s 1) s
    nth_rw 1 [endSubalgebraReal_single_eq_smul cs c f₂ s]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  map_add' f₁ f₂ := funext fun C ↦ C.ind fun s ↦ by
    change (f₁.1 + f₂.1) (Finsupp.single s 1) s =
      f₁.1 (Finsupp.single s 1) s + f₂.1 (Finsupp.single s 1) s; simp
  commutes' a := funext fun C ↦ C.ind fun s ↦ by
    change (algebraMap ℝ (ggrRepReal cs c).endSubalgebra a : Module.End ℝ (B →₀ ℝ))
      (Finsupp.single s 1) s = a
    rw [Representation.coe_algebraMap_endSubalgebra_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]

@[simp]
theorem ggrEndSubalgebraRealEquiv_apply (c : RealGGRCoeff M)
    (f : (ggrRepReal cs c).endSubalgebra) (s : B) :
    ggrEndSubalgebraRealEquiv cs c f (c.assocGraph.connectedComponentMk s) =
      f.1 (Finsupp.single s 1) s := by dsimp only [ggrEndSubalgebraRealEquiv]; rfl

@[simp]
theorem ggrEndSubalgebraRealEquiv_symm_apply_single (c : RealGGRCoeff M)
    (φ : c.assocGraph.ConnectedComponent → ℝ) (s : B) :
    ((ggrEndSubalgebraRealEquiv cs c).symm φ : Module.End ℝ (B →₀ ℝ)) (Finsupp.single s 1) =
      φ (c.assocGraph.connectedComponentMk s) • Finsupp.single s 1 := by
  change (diagConnectedEndReal cs c φ).1 (Finsupp.single s 1) = _; simp [diagConnectedEndReal]

/-- When `c.assocGraph` is connected, every `W`-equivariant `ℝ`-endomorphism of `ggrRepReal cs c`
is a real scalar multiplication (`Representation.IsOfRealType`). -/
theorem isOfRealType_ggrRepReal_of_connected
    (c : RealGGRCoeff M) (hconn : c.assocGraph.Connected) :
    (ggrRepReal cs c).IsOfRealType := by
  have : Nonempty B := hconn.nonempty
  let pt : c.assocGraph.ConnectedComponent :=
    c.assocGraph.connectedComponentMk (Classical.arbitrary B)
  have hsub : ∀ C : c.assocGraph.ConnectedComponent, C = pt := fun C ↦
    C.ind fun u ↦ SimpleGraph.ConnectedComponent.sound (hconn u (Classical.arbitrary B))
  let eScalar : (c.assocGraph.ConnectedComponent → ℝ) ≃ₐ[ℝ] ℝ :=
    { toFun := fun φ ↦ φ pt, invFun := fun r _ ↦ r
      left_inv := fun φ ↦ funext fun C ↦ by rw [hsub C], right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  exact (Representation.isOfRealType_iff_nonempty_algEquiv_self _).mpr
    ⟨((ggrEndSubalgebraRealEquiv cs c).trans eScalar).symm⟩

/-- When `M.graph` is connected and all `M r t ≠ 0`, every `W`-equivariant `ℝ`-endomorphism of
`cs.geometricRepresentation` is scalar multiplication (`Representation.IsOfRealType`). -/
theorem isOfRealType_geometricRepresentation_of_connected (hm : ∀ r t, M r t ≠ 0)
    (hconn : M.graph.Connected) : cs.geometricRepresentation.IsOfRealType := by
  rw [geometricRepresentation_eq_ggrRepReal cs hm]
  exact isOfRealType_ggrRepReal_of_connected cs (oneCoeffReal M hm)
    (by simpa [oneCoeffReal, oneAngle_assocGraph] using hconn)

end RealGeometricBridgeAndEndSubalgebra

end Papers.arxiv_2306_12846
