module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Embeddings and hyperplanes
   of the Lie incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$", arXiv:2306.17079 (v2),
   https://arxiv.org/abs/2306.17079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17079.PointLineEmbeddings
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.LinearAlgebra.Matrix.Dual

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# The Lie Incidence Geometry $A_{n,\{1,n\}}(\mathbb{F})$ of Point-Hyperplane Flags

This file develops the point-hyperplane flag geometry $A_{n,\{1,n\}}(\mathbb{F})$ of
$\mathrm{PG}(n,\mathbb{F})$ for $n \ge 2$ over an arbitrary field $\mathbb{F}$, its
collinearity graph and diameter, the classification of maximal singular subspaces, and
quasi-singular and singular hyperplanes under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_17079.StdVec`, `Papers.arxiv_2306_17079.hyperplaneOfDualPoint`,
  `Papers.arxiv_2306_17079.kerHyperplane`, `Papers.arxiv_2306_17079.PointHyperplaneFlag`:
  ambient vector space $\mathbb{F}^{n+1}$, dual-point and kernel hyperplanes, and
  point-hyperplane flags $(p, H)$ of $\mathrm{PG}(n, \mathbb{F})$.
* `Papers.arxiv_2306_17079.lieFlagGeometry`, `Papers.arxiv_2306_17079.pointLine`,
  `Papers.arxiv_2306_17079.hyperplaneLine`: the connected point-line geometry
  $A_{n,\{1,n\}}(\mathbb{F})$ ($2 \le n$), its collinearity characterization, exact shortest-path
  distances (`0, 1, 2, 3`), and diameter `3`.
* `Papers.arxiv_2306_17079.PointLineGeometry.IsSingularSubspace`,
  `Papers.arxiv_2306_17079.PointLineGeometry.IsMaximalSingularSubspace`,
  `Papers.arxiv_2306_17079.pointBasedMaxSingular`,
  `Papers.arxiv_2306_17079.hyperplaneBasedMaxSingular`: singular subspaces and complete
  classification of maximal singular subspaces into point-based and hyperplane-based families.
* `Papers.arxiv_2306_17079.quasiSingularHyperplane`,
  `Papers.arxiv_2306_17079.IsQuasiSingularHyperplane`,
  `Papers.arxiv_2306_17079.IsSingularHyperplane`: quasi-singular and singular hyperplanes,
  collinearity and distance characterizations, geometric hyperplane property, connected complement
  (hence maximality), and connectedness for all $n \ge 2$ and all fields $\mathbb{F}$.

## Source correspondence

* Section 1.1: `PointHyperplaneFlag`, `pointLine`, `hyperplaneLine`, `lieFlagGeometry`,
  `lieFlagGeometry_collinearGraph_adj`, `lieFlagGeometry_dist_eq_two_iff`,
  `lieFlagGeometry_dist_eq_three_iff`, `diam_lieFlagGeometry_eq_three`.
* Section 1.1.1: `PointLineGeometry.IsSingularSubspace`,
  `PointLineGeometry.IsMaximalSingularSubspace`, `pointBasedMaxSingular`,
  `hyperplaneBasedMaxSingular`, `isMaximalSingularSubspace_iff`,
  `subsingleton_inter_of_isMaximalSingularSubspace_ne`,
  `subsingleton_collinear_of_isMaximalSingularSubspace_of_notMem`.
* Section 1.1.3: `quasiSingularHyperplane`,
  `mem_quasiSingularHyperplane_iff_exists_collinearOrEq`, `IsQuasiSingularHyperplane`,
  `IsSingularHyperplane`, `mem_quasiSingularHyperplane_flag_iff_dist_le_two`,
  `isGeometricHyperplane_quasiSingularHyperplane`, `isMaximalSubspace_quasiSingularHyperplane`,
  `connected_quasiSingularHyperplane`.
-/

@[expose] public section

namespace Papers.arxiv_2306_17079

open scoped LinearAlgebra.Projectivization Matrix

/-! ### Ambient projective space `PG(n, F)`, kernel hyperplanes, and point-hyperplane flags -/

/-- Ambient `(n + 1)`-dimensional coordinate vector space over `F`. -/
abbrev StdVec (n : ℕ) (F : Type*) := Fin (n + 1) → F

/-- Dimension of the ambient coordinate vector space `StdVec n F` is `n + 1`. -/
theorem finrank_stdVec (n : ℕ) (F : Type*) [Field F] : Module.finrank F (StdVec n F) = n + 1 :=
  Module.finrank_fin_fun F

section AmbientProjectiveSpace

variable {n : ℕ} {F : Type*} [Field F]

theorem isProjHyperplane_iff_finrank_eq {H : Projectivization.Subspace F (StdVec n F)} :
    IsProjHyperplane H ↔ Module.finrank F H.submodule = n := by
  rw [isProjHyperplane_iff_finrank_quotient_eq_one]
  have hsum := Submodule.finrank_quotient_add_finrank H.submodule
  rw [finrank_stdVec] at hsum; omega

theorem mem_span_singleton_iff_eq {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {p q : ℙ K V} : q ∈ Projectivization.Subspace.span {p} ↔ q = p := by
  constructor
  · intro hq
    have hle : Projectivization.Subspace.span {q} ≤ Projectivization.Subspace.span {p} :=
      Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hq)
    have : Module.Finite K (Projectivization.Subspace.span {p}).submodule := by
      rw [Projectivization.Subspace.submodule_span_singleton]; infer_instance
    have hsub := Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone hle) (by
        rw [Projectivization.Subspace.submodule_span_singleton,
          Projectivization.Subspace.submodule_span_singleton, Projectivization.finrank_submodule,
          Projectivization.finrank_submodule])
    rw [Projectivization.Subspace.submodule_span_singleton,
      Projectivization.Subspace.submodule_span_singleton] at hsub
    exact Projectivization.submodule_injective hsub
  · rintro rfl; exact Projectivization.Subspace.subset_span {q} rfl

/-- The hyperplane in `ℙ F (StdVec n F)` corresponding to a dual projective point `ξ`. -/
noncomputable def hyperplaneOfDualPoint (ξ : ℙ F (Module.Dual F (StdVec n F))) :
    Projectivization.Subspace F (StdVec n F) :=
  (Projectivization.Subspace.span {ξ}).dualCoannihilator

theorem hyperplaneOfDualPoint_def (ξ : ℙ F (Module.Dual F (StdVec n F))) :
    hyperplaneOfDualPoint ξ = (Projectivization.Subspace.span {ξ}).dualCoannihilator := rfl

@[simp]
theorem dualAnnihilator_hyperplaneOfDualPoint (ξ : ℙ F (Module.Dual F (StdVec n F))) :
    (hyperplaneOfDualPoint ξ).dualAnnihilator = Projectivization.Subspace.span {ξ} := by
  rw [hyperplaneOfDualPoint_def, Projectivization.Subspace.dualAnnihilator_dualCoannihilator]

theorem isProjHyperplane_hyperplaneOfDualPoint (ξ : ℙ F (Module.Dual F (StdVec n F))) :
    IsProjHyperplane (hyperplaneOfDualPoint ξ) := by
  rw [isProjHyperplane_iff_finrank_eq]
  have h := Projectivization.Subspace.finrank_submodule_add_finrank_dualCoannihilator
    (Projectivization.Subspace.span {ξ})
  rw [Projectivization.Subspace.submodule_span_singleton, Projectivization.finrank_submodule,
    finrank_stdVec, ← hyperplaneOfDualPoint_def] at h
  omega

@[simp, grind =]
theorem mem_hyperplaneOfDualPoint_iff {ξ : ℙ F (Module.Dual F (StdVec n F))}
    {p : ℙ F (StdVec n F)} :
    p ∈ hyperplaneOfDualPoint ξ ↔
      ξ ∈ (Projectivization.Subspace.span {p}).dualAnnihilator := by
  have h1 : p ∈ hyperplaneOfDualPoint ξ ↔
      Projectivization.Subspace.span {p} ≤ hyperplaneOfDualPoint ξ := by
    rw [Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff]; rfl
  have h2 : ξ ∈ (Projectivization.Subspace.span {p}).dualAnnihilator ↔
      Projectivization.Subspace.span {ξ} ≤
        (Projectivization.Subspace.span {p}).dualAnnihilator := by
    rw [Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff]; rfl
  rw [h1, h2, ← Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
    dualAnnihilator_hyperplaneOfDualPoint]

theorem hyperplaneOfDualPoint_injective :
    Function.Injective (hyperplaneOfDualPoint (n := n) (F := F)) := by
  intro ξ₁ ξ₂ hEq
  have h := congrArg Projectivization.Subspace.dualAnnihilator hEq
  rw [dualAnnihilator_hyperplaneOfDualPoint, dualAnnihilator_hyperplaneOfDualPoint] at h
  exact Projectivization.submodule_injective <| by
    have := congrArg Projectivization.Subspace.submodule h
    simpa [Projectivization.Subspace.submodule_span_singleton] using this

theorem exists_dualPoint_hyperplaneOfDualPoint {H : Projectivization.Subspace F (StdVec n F)}
    (hH : IsProjHyperplane H) :
    ∃ ξ : ℙ F (Module.Dual F (StdVec n F)), H = hyperplaneOfDualPoint ξ := by
  have hfin1 : Module.finrank F H.dualAnnihilator.submodule = 1 := by
    have h := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator H
    rw [finrank_stdVec, isProjHyperplane_iff_finrank_eq.mp hH] at h; omega
  obtain ⟨φ, hφ_mem, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := H.dualAnnihilator.submodule)
    (fun hb ↦ by rw [hb, finrank_bot] at hfin1; exact Nat.zero_ne_one hfin1)
  refine ⟨Projectivization.mk F φ hφ0, ?_⟩
  have hspan : (Projectivization.Subspace.span {Projectivization.mk F φ hφ0}).submodule =
      H.dualAnnihilator.submodule :=
    Submodule.eq_of_le_of_finrank_eq
      (by rw [Projectivization.Subspace.submodule_span_singleton, Projectivization.submodule_mk]
          exact (Submodule.span_singleton_le_iff_mem _ _).mpr hφ_mem)
      (by rw [Projectivization.Subspace.submodule_span_singleton,
            Projectivization.finrank_submodule, hfin1])
  have hco := congrArg Projectivization.Subspace.dualCoannihilator
    (Projectivization.Subspace.submodule.injective hspan)
  rw [Projectivization.Subspace.dualCoannihilator_dualAnnihilator,
    ← hyperplaneOfDualPoint_def] at hco
  exact hco.symm

/-- The projective hyperplane in `ℙ F (StdVec n F)` cut out by `α ⬝ᵥ x = 0` for `α ≠ 0`. -/
noncomputable def kerHyperplane (α : StdVec n F) (_hα : α ≠ 0) :
    Projectivization.Subspace F (StdVec n F) :=
  (LinearMap.ker (dotProductEquiv F (Fin (n + 1)) α)).projectivization

theorem kerHyperplane_def (α : StdVec n F) (hα : α ≠ 0) :
    kerHyperplane α hα =
      (LinearMap.ker (dotProductEquiv F (Fin (n + 1)) α)).projectivization := rfl

@[simp]
theorem submodule_kerHyperplane (α : StdVec n F) (hα : α ≠ 0) :
    (kerHyperplane α hα).submodule = LinearMap.ker (dotProductEquiv F (Fin (n + 1)) α) :=
  Projectivization.Subspace.submodule.apply_symm_apply _

@[simp, grind =]
theorem mk_mem_kerHyperplane_iff {α : StdVec n F} (hα : α ≠ 0) {x : StdVec n F} (hx : x ≠ 0) :
    Projectivization.mk F x hx ∈ kerHyperplane α hα ↔ α ⬝ᵥ x = 0 := by
  rw [kerHyperplane_def, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker,
    dotProductEquiv_apply_apply]

theorem mem_kerHyperplane_iff {α : StdVec n F} (hα : α ≠ 0) {p : ℙ F (StdVec n F)} :
    p ∈ kerHyperplane α hα ↔ α ⬝ᵥ p.rep = 0 := by
  conv_lhs => rw [← p.mk_rep]
  exact mk_mem_kerHyperplane_iff hα p.rep_ne_zero

theorem dotProductEquiv_ne_zero {α : StdVec n F} (hα : α ≠ 0) :
    dotProductEquiv F (Fin (n + 1)) α ≠ 0 :=
  (map_ne_zero_iff (dotProductEquiv F (Fin (n + 1)))
    (dotProductEquiv F (Fin (n + 1))).injective).mpr hα

theorem kerHyperplane_eq_hyperplaneOfDualPoint (α : StdVec n F) (hα : α ≠ 0) :
    kerHyperplane α hα = hyperplaneOfDualPoint
      (Projectivization.mk F (dotProductEquiv F (Fin (n + 1)) α) (dotProductEquiv_ne_zero hα)) := by
  apply Projectivization.Subspace.submodule.injective
  rw [submodule_kerHyperplane, hyperplaneOfDualPoint_def,
    Projectivization.Subspace.submodule_dualCoannihilator,
    Projectivization.Subspace.submodule_span_singleton, Projectivization.submodule_mk]
  ext x
  rw [LinearMap.mem_ker, dotProductEquiv_apply_apply, Submodule.mem_dualCoannihilator]
  exact ⟨fun hx φ hφ ↦ by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hφ; simp [hx],
    fun h ↦ h (dotProductEquiv F (Fin (n + 1)) α) (Submodule.mem_span_singleton_self _)⟩

theorem isProjHyperplane_kerHyperplane (α : StdVec n F) (hα : α ≠ 0) :
    IsProjHyperplane (kerHyperplane α hα) := by
  rw [kerHyperplane_eq_hyperplaneOfDualPoint]; exact isProjHyperplane_hyperplaneOfDualPoint _

theorem exists_vec_kerHyperplane {H : Projectivization.Subspace F (StdVec n F)}
    (hH : IsProjHyperplane H) :
    ∃ (α : StdVec n F) (hα : α ≠ 0), H = kerHyperplane α hα := by
  obtain ⟨ξ, rfl⟩ := exists_dualPoint_hyperplaneOfDualPoint hH
  let α : StdVec n F := (dotProductEquiv F (Fin (n + 1))).symm ξ.rep
  have hα : α ≠ 0 := (map_ne_zero_iff (dotProductEquiv F (Fin (n + 1))).symm
    (dotProductEquiv F (Fin (n + 1))).symm.injective).mpr ξ.rep_ne_zero
  refine ⟨α, hα, ?_⟩
  rw [kerHyperplane_eq_hyperplaneOfDualPoint]
  exact congrArg hyperplaneOfDualPoint
    (((Projectivization.mk_eq_mk_iff' F _ _ _ ξ.rep_ne_zero).mpr ⟨1, by
      rw [one_smul]
      exact ((dotProductEquiv F (Fin (n + 1))).apply_symm_apply _).symm⟩).trans ξ.mk_rep).symm

theorem kerHyperplane_eq_iff {α β : StdVec n F} (hα : α ≠ 0) (hβ : β ≠ 0) :
    kerHyperplane α hα = kerHyperplane β hβ ↔ ∃ c : Fˣ, β = c • α := by
  rw [kerHyperplane_eq_hyperplaneOfDualPoint, kerHyperplane_eq_hyperplaneOfDualPoint,
    hyperplaneOfDualPoint_injective.eq_iff, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c⁻¹, (dotProductEquiv F (Fin (n + 1))).injective <| by
      have h1 : dotProductEquiv F (Fin (n + 1)) β = (c⁻¹ : Fˣ) •
          dotProductEquiv F (Fin (n + 1)) α := by
        simpa [Units.smul_def] using ((inv_smul_eq_iff₀ (Units.ne_zero c)).mpr hc.symm).symm
      simpa [Units.smul_def] using h1⟩
  · rintro ⟨c, rfl⟩; exact ⟨c⁻¹, by simp [Units.smul_def]⟩

theorem finrank_inf_of_isProjHyperplane_ne {H₁ H₂ : Projectivization.Subspace F (StdVec n F)}
    (hH₁ : IsProjHyperplane H₁) (hH₂ : IsProjHyperplane H₂) (hne : H₁ ≠ H₂) :
    Module.finrank F (H₁ ⊓ H₂).submodule = n - 1 := by
  have hsup : H₁ ⊔ H₂ = ⊤ := hH₁.eq_top_of_lt (lt_of_le_of_ne le_sup_left fun hEq ↦ hne <|
    (Projectivization.Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone (le_sup_right.trans_eq hEq.symm))
      ((isProjHyperplane_iff_finrank_eq.mp hH₂).trans
        (isProjHyperplane_iff_finrank_eq.mp hH₁).symm))).symm)
  have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq H₁ H₂
  rw [hsup, Projectivization.Subspace.submodule.map_top, finrank_top, finrank_stdVec,
    isProjHyperplane_iff_finrank_eq.mp hH₁, isProjHyperplane_iff_finrank_eq.mp hH₂] at hgrass
  omega

theorem exists_two_points_of_finrank_ge_two {W : Type*} [AddCommGroup W] [Module F W]
    {S : Projectivization.Subspace F W} [Module.Finite F S.submodule]
    (hS : 2 ≤ Module.finrank F S.submodule) :
    ∃ p₁ p₂ : ℙ F W, p₁ ∈ S ∧ p₂ ∈ S ∧ p₁ ≠ p₂ := by
  let b := Module.finBasis F S.submodule
  have h0 : (b ⟨0, by omega⟩ : W) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero ⟨0, by omega⟩)
  have h1 : (b ⟨1, by omega⟩ : W) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero ⟨1, by omega⟩)
  refine ⟨Projectivization.mk F _ h0, Projectivization.mk F _ h1,
    (Projectivization.Subspace.mem_submodule_iff S h0).mp (b ⟨0, by omega⟩).2,
    (Projectivization.Subspace.mem_submodule_iff S h1).mp (b ⟨1, by omega⟩).2, fun hEq ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ h0 h1).mp hEq
  have hcoeff := congrArg (fun u ↦ b.repr u ⟨0, by omega⟩)
    (Subtype.ext hc : c • b ⟨1, by omega⟩ = b ⟨0, by omega⟩)
  simp at hcoeff

theorem joinLine_eq_of_finrank_eq_two {W : Type*} [AddCommGroup W] [Module F W]
    {ℓ : Projectivization.Subspace F W} (hℓ : Module.finrank F ℓ.submodule = 2)
    {p q : ℙ F W} (hp : p ∈ ℓ) (hq : q ∈ ℓ) (hpq : p ≠ q) :
    ℓ = Projectivization.joinLine p q := by
  have : Module.Finite F ℓ.submodule := Module.finite_of_finrank_pos (by omega)
  exact (Projectivization.Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
    (Projectivization.Subspace.submodule.monotone (Projectivization.joinLine_le_iff.mpr ⟨hp, hq⟩))
    ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpq).trans hℓ.symm))).symm

theorem add_mem_notMem_iff {W : Type*} [AddCommGroup W] [Module F W]
    {A : Submodule F W} {u w : W} (huA : u ∉ A) (hwA : w ∈ A) (hw0 : w ≠ 0) :
    ∃ (hu0 : u ≠ 0) (huw0 : u + w ≠ 0),
      Projectivization.mk F u hu0 ≠ Projectivization.mk F (u + w) huw0 ∧
      Projectivization.mk F u hu0 ∉ A.projectivization ∧
      Projectivization.mk F (u + w) huw0 ∉ A.projectivization := by
  have hu0 : u ≠ 0 := fun h0 ↦ huA (h0 ▸ A.zero_mem)
  have huw0 : u + w ≠ 0 := fun h0 ↦ huA ((eq_neg_of_add_eq_zero_left h0) ▸ A.neg_mem hwA)
  refine ⟨hu0, huw0, fun hEq ↦ ?_,
    fun hmem ↦ huA ((Submodule.mk_mem_projectivization_iff A hu0).mp hmem), fun hmem ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ hu0 huw0).mp hEq
    by_cases hc1 : c = 1
    · subst hc1; rw [one_smul] at hc; exact hw0 (add_eq_left.mp hc)
    · rw [smul_add] at hc
      have hmul : (c - 1) • u = -(c • w) := by
        calc (c - 1) • u = c • u - u := by rw [sub_smul, one_smul]
        _ = (u - c • w) - u := by rw [eq_sub_of_add_eq hc]
        _ = -(c • w) := by abel
      have hu_in := A.smul_mem (c - 1)⁻¹ (A.neg_mem (A.smul_mem c hwA))
      rw [← hmul, inv_smul_smul₀ (sub_ne_zero.mpr hc1)] at hu_in; exact huA hu_in
  · exact huA
      (by simpa using A.sub_mem ((Submodule.mk_mem_projectivization_iff A huw0).mp hmem) hwA)

theorem exists_hyperplane_ge_and_notMem {J : Projectivization.Subspace F (StdVec n F)}
    {a : ℙ F (StdVec n F)} (haJ : a ∉ J) :
    ∃ M : Projectivization.Subspace F (StdVec n F), IsProjHyperplane M ∧ J ≤ M ∧ a ∉ M := by
  have hlt : J.dualAnnihilator ⊓ (Projectivization.Subspace.span {a}).dualAnnihilator <
      J.dualAnnihilator :=
    lt_of_le_of_ne (fun _ h ↦ h.1) fun hEq ↦ haJ <| by
      have hle : J.dualAnnihilator ≤ (Projectivization.Subspace.span {a}).dualAnnihilator :=
        fun x hx ↦ (hEq ▸ hx).2
      rwa [Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
        Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff] at hle
  obtain ⟨v, hv_in, hv_not⟩ := IsConcreteLE.exists_of_lt
    (Projectivization.Subspace.submodule.strictMono hlt)
  have hv0 : v ≠ 0 := fun h0 ↦ hv_not (h0 ▸ Submodule.zero_mem _)
  let ξ := Projectivization.mk F v hv0
  have hξJ : ξ ∈ J.dualAnnihilator := (Projectivization.Subspace.mem_submodule_iff _ hv0).mp hv_in
  have hξa : ξ ∉ (Projectivization.Subspace.span {a}).dualAnnihilator := fun hmem ↦ hv_not <| by
    rw [Projectivization.Subspace.submodule_inf]
    exact ⟨hv_in, (Projectivization.Subspace.mem_submodule_iff _ hv0).mpr hmem⟩
  refine ⟨hyperplaneOfDualPoint ξ, isProjHyperplane_hyperplaneOfDualPoint ξ, ?_,
    fun ha ↦ hξa (mem_hyperplaneOfDualPoint_iff.mp ha)⟩
  rw [← Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
    dualAnnihilator_hyperplaneOfDualPoint, Projectivization.Subspace.span_le_subspace_iff,
    Set.singleton_subset_iff]
  exact hξJ

end AmbientProjectiveSpace

/-- A point-hyperplane flag `(p, H)` of `PG(n, F)`, consisting of a projective point
`point : ℙ F (StdVec n F)`, a projective hyperplane `hyperplane`, and the incidence `point ∈
hyperplane`. -/
@[ext]
structure PointHyperplaneFlag (n : ℕ) (F : Type*) [Field F] where
  /-- The projective point of the flag. -/
  point : ℙ F (StdVec n F)
  /-- The projective hyperplane of the flag. -/
  hyperplane : Projectivization.Subspace F (StdVec n F)
  /-- Proof that `hyperplane` is a projective hyperplane (`IsCoatom`). -/
  isHyperplane : IsProjHyperplane hyperplane
  /-- Incidence condition `point ∈ hyperplane`. -/
  incident : point ∈ hyperplane

namespace PointHyperplaneFlag

variable {n : ℕ} {F : Type*} [Field F]

/-- Construct a `PointHyperplaneFlag n F` from representative nonzero vectors `x` and `α` with
`α ⬝ᵥ x = 0`. -/
noncomputable def mkOfVec {x α : StdVec n F} (hx : x ≠ 0) (hα : α ≠ 0)
    (hinc : α ⬝ᵥ x = 0) : PointHyperplaneFlag n F where
  point := Projectivization.mk F x hx
  hyperplane := kerHyperplane α hα
  isHyperplane := isProjHyperplane_kerHyperplane α hα
  incident := (mk_mem_kerHyperplane_iff hα hx).mpr hinc

@[simp]
theorem mkOfVec_point {x α : StdVec n F} (hx : x ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ x = 0) :
    (mkOfVec hx hα hinc).point = Projectivization.mk F x hx := rfl

@[simp]
theorem mkOfVec_hyperplane {x α : StdVec n F} (hx : x ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ x = 0) :
    (mkOfVec hx hα hinc).hyperplane = kerHyperplane α hα := rfl

theorem exists_vec_rep (P : PointHyperplaneFlag n F) :
    ∃ (x α : StdVec n F) (hx : x ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ x = 0),
      P = mkOfVec hx hα hinc := by
  obtain ⟨α, hα, hH⟩ := exists_vec_kerHyperplane P.isHyperplane
  have hinc : α ⬝ᵥ P.point.rep = 0 := by rw [← mem_kerHyperplane_iff hα, ← hH]; exact P.incident
  refine ⟨P.point.rep, α, P.point.rep_ne_zero, hα, hinc, ?_⟩
  ext1 <;> [exact P.point.mk_rep.symm; exact hH]

theorem mkOfVec_eq_iff {x x' α α' : StdVec n F} (hx : x ≠ 0) (hx' : x' ≠ 0)
    (hα : α ≠ 0) (hα' : α' ≠ 0) (hinc : α ⬝ᵥ x = 0) (hinc' : α' ⬝ᵥ x' = 0) :
    mkOfVec hx hα hinc = mkOfVec hx' hα' hinc' ↔
      ∃ c d : Fˣ, x' = c • x ∧ α' = d • α := by
  constructor
  · intro hEq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ hx hx').mp
      (congrArg PointHyperplaneFlag.point hEq)
    obtain ⟨d, hd⟩ := (kerHyperplane_eq_iff hα hα').mp
      (congrArg PointHyperplaneFlag.hyperplane hEq)
    refine ⟨c⁻¹, d, ?_, hd⟩
    rw [← hc, Units.smul_def, Units.smul_def, smul_smul, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ (Units.ne_zero c), one_smul]
  · rintro ⟨c, d, rfl, rfl⟩
    ext1
    · exact ((Projectivization.mk_eq_mk_iff F _ _ hx _).mpr ⟨c⁻¹, by
        rw [Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val,
          inv_smul_smul₀ (Units.ne_zero c)]⟩)
    · exact (kerHyperplane_eq_iff hα (smul_ne_zero (Units.ne_zero d) hα)).mpr ⟨d, rfl⟩

end PointHyperplaneFlag

theorem nonempty_pointHyperplaneFlag {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] :
    Nonempty (PointHyperplaneFlag n F) := by
  let i0 : Fin (n + 1) := ⟨0, by omega⟩; let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let x : StdVec n F := Pi.single i0 (1 : F); let α : StdVec n F := Pi.single i1 (1 : F)
  have hx : x ≠ 0 := fun h ↦ by have h0 := congr_fun h i0; simp [x] at h0
  have hα : α ≠ 0 := fun h ↦ by have h1 := congr_fun h i1; simp [α] at h1
  have hinc : α ⬝ᵥ x = 0 := Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : k = i0 <;> simp [α, x, hk, h01.symm]
  exact ⟨PointHyperplaneFlag.mkOfVec hx hα hinc⟩

/-! ### The Lie incidence geometry `A_{n,{1,n}}(F)`, collinearity, distances, and diameter -/

section LieFlagGeometry

/-- Point-pencil line `{(p, H) | p ∈ ℓ ∧ H = H₀}` determined by a projective line `ℓ` and a
hyperplane `H` containing `ℓ`. -/
def pointLine {n : ℕ} {F : Type*} [Field F] (ℓ H : Projectivization.Subspace F (StdVec n F)) :
    Set (PointHyperplaneFlag n F) :=
  {P | P.point ∈ ℓ ∧ P.hyperplane = H}

theorem pointLine_def {n : ℕ} {F : Type*} [Field F]
    (ℓ H : Projectivization.Subspace F (StdVec n F)) :
    pointLine ℓ H = {P : PointHyperplaneFlag n F | P.point ∈ ℓ ∧ P.hyperplane = H} := rfl

@[simp, grind =]
theorem mem_pointLine_iff {n : ℕ} {F : Type*} [Field F]
    {ℓ H : Projectivization.Subspace F (StdVec n F)} {P : PointHyperplaneFlag n F} :
    P ∈ pointLine ℓ H ↔ P.point ∈ ℓ ∧ P.hyperplane = H := Iff.rfl

/-- Hyperplane-pencil line `{(p, H) | p = p₀ ∧ L ≤ H}` determined by a sub-hyperplane `L` and a
point `p ∈ L`. -/
def hyperplaneLine {n : ℕ} {F : Type*} [Field F]
    (p : ℙ F (StdVec n F)) (L : Projectivization.Subspace F (StdVec n F)) :
    Set (PointHyperplaneFlag n F) :=
  {P | P.point = p ∧ L ≤ P.hyperplane}

theorem hyperplaneLine_def {n : ℕ} {F : Type*} [Field F]
    (p : ℙ F (StdVec n F)) (L : Projectivization.Subspace F (StdVec n F)) :
    hyperplaneLine p L = {P : PointHyperplaneFlag n F | P.point = p ∧ L ≤ P.hyperplane} := rfl

@[simp, grind =]
theorem mem_hyperplaneLine_iff {n : ℕ} {F : Type*} [Field F]
    {p : ℙ F (StdVec n F)} {L : Projectivization.Subspace F (StdVec n F)}
    {P : PointHyperplaneFlag n F} :
    P ∈ hyperplaneLine p L ↔ P.point = p ∧ L ≤ P.hyperplane := Iff.rfl

private def flagLines (n : ℕ) (F : Type*) [Field F] : Set (Set (PointHyperplaneFlag n F)) :=
  {S | (∃ ℓ H, Module.finrank F ℓ.submodule = 2 ∧ IsProjHyperplane H ∧ ℓ ≤ H ∧
      S = pointLine ℓ H) ∨
    (∃ p L, Module.finrank F L.submodule = n - 1 ∧ p ∈ L ∧ S = hyperplaneLine p L)}

private lemma flagLines_two_le {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {S : Set (PointHyperplaneFlag n F)} (hS : S ∈ flagLines n F) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  rcases hS with ⟨ℓ, H, hℓ, hH, hℓH, rfl⟩ | ⟨p, L, hL, hpL, rfl⟩
  · obtain ⟨p₁, p₂, hp₁, hp₂, h12⟩ := exists_two_points_of_finrank_ge_two (S := ℓ) (by omega)
    exact ⟨⟨p₁, H, hH, hℓH hp₁⟩, ⟨hp₁, rfl⟩, ⟨p₂, H, hH, hℓH hp₂⟩, ⟨hp₂, rfl⟩,
      fun h ↦ h12 (congrArg PointHyperplaneFlag.point h)⟩
  · have hdual := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator L
    rw [finrank_stdVec, hL] at hdual
    obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, h12⟩ :=
      exists_two_points_of_finrank_ge_two (S := L.dualAnnihilator) (by omega)
    have hLle : ∀ ξ ∈ L.dualAnnihilator, L ≤ hyperplaneOfDualPoint ξ := fun ξ hξ ↦ by
      rw [← Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
        dualAnnihilator_hyperplaneOfDualPoint, Projectivization.Subspace.span_le_subspace_iff,
        Set.singleton_subset_iff]; exact hξ
    exact ⟨⟨p, hyperplaneOfDualPoint ξ₁, isProjHyperplane_hyperplaneOfDualPoint ξ₁,
        hLle ξ₁ hξ₁ hpL⟩, ⟨rfl, hLle ξ₁ hξ₁⟩,
      ⟨p, hyperplaneOfDualPoint ξ₂, isProjHyperplane_hyperplaneOfDualPoint ξ₂,
        hLle ξ₂ hξ₂ hpL⟩, ⟨rfl, hLle ξ₂ hξ₂⟩,
      fun h ↦ h12 (hyperplaneOfDualPoint_injective (congrArg PointHyperplaneFlag.hyperplane h))⟩

private lemma exists_flagLine_of_ne_share {n : ℕ} (_hn : 2 ≤ n) {F : Type*} [Field F]
    {P Q : PointHyperplaneFlag n F}
    (hPQ : P ≠ Q) (hsh : P.point = Q.point ∨ P.hyperplane = Q.hyperplane) :
    ∃ S ∈ flagLines n F, P ∈ S ∧ Q ∈ S := by
  rcases hsh with hp | hh
  · have hhne : P.hyperplane ≠ Q.hyperplane := fun h ↦ hPQ (PointHyperplaneFlag.ext hp h)
    exact ⟨hyperplaneLine P.point (P.hyperplane ⊓ Q.hyperplane),
      Or.inr ⟨P.point, P.hyperplane ⊓ Q.hyperplane,
        finrank_inf_of_isProjHyperplane_ne P.isHyperplane Q.isHyperplane hhne,
        ⟨P.incident, hp ▸ Q.incident⟩, rfl⟩,
      ⟨rfl, fun _ h ↦ h.1⟩, ⟨hp.symm, fun _ h ↦ h.2⟩⟩
  · have hpne : P.point ≠ Q.point := fun h ↦ hPQ (PointHyperplaneFlag.ext h hh)
    let ℓ := Projectivization.joinLine P.point Q.point
    exact ⟨pointLine ℓ P.hyperplane,
      Or.inl ⟨ℓ, P.hyperplane, Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpne,
        P.isHyperplane, Projectivization.joinLine_le_iff.mpr ⟨P.incident, hh ▸ Q.incident⟩, rfl⟩,
      ⟨Projectivization.mem_joinLine_left _ _, rfl⟩,
      ⟨Projectivization.mem_joinLine_right _ _, hh.symm⟩⟩

private lemma flagLines_walk_le_three {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    (P Q : PointHyperplaneFlag n F) :
    ∃ w : (SimpleGraph.fromRel
      (fun a b : PointHyperplaneFlag n F ↦
        a ≠ b ∧ ∃ S ∈ flagLines n F, a ∈ S ∧ b ∈ S)).Walk P Q, w.length ≤ 3 := by
  let G := SimpleGraph.fromRel
    (fun a b : PointHyperplaneFlag n F ↦ a ≠ b ∧ ∃ S ∈ flagLines n F, a ∈ S ∧ b ∈ S)
  have adj_of : ∀ {A B : PointHyperplaneFlag n F}, A ≠ B →
      (A.point = B.point ∨ A.hyperplane = B.hyperplane) → G.Adj A B := fun hne hsh ↦
    ⟨hne, Or.inl ⟨hne, exists_flagLine_of_ne_share hn hne hsh⟩⟩
  by_cases hPQ : P = Q
  · subst hPQ; exact ⟨.nil, by simp⟩
  by_cases hsh : P.point = Q.point ∨ P.hyperplane = Q.hyperplane
  · exact ⟨(adj_of hPQ hsh).toWalk, by simp⟩
  push Not at hsh
  by_cases hpQ : P.point ∈ Q.hyperplane
  · let R : PointHyperplaneFlag n F := ⟨P.point, Q.hyperplane, Q.isHyperplane, hpQ⟩
    have hPR : P ≠ R := fun h ↦ hsh.2 (by rw [h])
    have hRQ : R ≠ Q := fun h ↦ hsh.1 (by rw [← h])
    exact ⟨.cons (adj_of hPR (Or.inl rfl)) (.cons (adj_of hRQ (Or.inr rfl)) .nil), by simp⟩
  by_cases hqP : Q.point ∈ P.hyperplane
  · let R : PointHyperplaneFlag n F := ⟨Q.point, P.hyperplane, P.isHyperplane, hqP⟩
    have hPR : P ≠ R := fun h ↦ hsh.1 (by rw [h])
    have hRQ : R ≠ Q := fun h ↦ hsh.2 (by rw [← h])
    exact ⟨.cons (adj_of hPR (Or.inr rfl)) (.cons (adj_of hRQ (Or.inl rfl)) .nil), by simp⟩
  have hinter : ((P.hyperplane : Set (ℙ F (StdVec n F))) ∩ Q.hyperplane).Nonempty := by
    refine Projectivization.Subspace.nonempty_inter_of_finrank_lt_add ?_
    rw [finrank_stdVec, isProjHyperplane_iff_finrank_eq.mp P.isHyperplane,
      isProjHyperplane_iff_finrank_eq.mp Q.isHyperplane]; omega
  obtain ⟨r, hrP, hrQ⟩ := hinter
  let R₁ : PointHyperplaneFlag n F := ⟨r, P.hyperplane, P.isHyperplane, hrP⟩
  let R₂ : PointHyperplaneFlag n F := ⟨r, Q.hyperplane, Q.isHyperplane, hrQ⟩
  have hPR₁ : P ≠ R₁ := fun h ↦ hpQ (by rw [h]; exact hrQ)
  have hR₁R₂ : R₁ ≠ R₂ := fun h ↦ hsh.2 (by rw [PointHyperplaneFlag.ext_iff] at h; exact h.2)
  have hR₂Q : R₂ ≠ Q := fun h ↦ hqP (by rw [← h]; exact hrP)
  exact ⟨.cons (adj_of hPR₁ (Or.inr rfl))
    (.cons (adj_of hR₁R₂ (Or.inl rfl)) (.cons (adj_of hR₂Q (Or.inr rfl)) .nil)), by simp⟩

/-- The Lie incidence geometry `A_{n,{1,n}}(F)` of point-hyperplane flags of `PG(n, F)` for
`2 ≤ n`. -/
def lieFlagGeometry (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] :
    PointLineGeometry (PointHyperplaneFlag n F) where
  lines := {S | (∃ ℓ H, Module.finrank F ℓ.submodule = 2 ∧ IsProjHyperplane H ∧ ℓ ≤ H ∧
      S = pointLine ℓ H) ∨
    (∃ p L, Module.finrank F L.submodule = n - 1 ∧ p ∈ L ∧ S = hyperplaneLine p L)}
  nonempty_points := nonempty_pointHyperplaneFlag (by omega) F
  two_le_line := by intro _ hS; exact flagLines_two_le hn hS
  connected := by
    intro P Q; obtain ⟨w, _⟩ := flagLines_walk_le_three hn P Q; clear ‹_ ≤ 3›
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons u v z huv _ ih =>
      rcases huv.2 with ⟨hne, S, hS, huS, hvS⟩ | ⟨hne, S, hS, hvS, huS⟩
      · exact (Relation.ReflTransGen.single ⟨hne, S, hS, huS, hvS⟩).trans ih
      · exact (Relation.ReflTransGen.single ⟨hne.symm, S, hS, huS, hvS⟩).trans ih

@[simp, grind =]
theorem mem_lieFlagGeometry_lines_iff {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {S : Set (PointHyperplaneFlag n F)} :
    S ∈ (lieFlagGeometry n hn F).lines ↔
      (∃ ℓ H, Module.finrank F ℓ.submodule = 2 ∧ IsProjHyperplane H ∧ ℓ ≤ H ∧
        S = pointLine ℓ H) ∨
      (∃ p L, Module.finrank F L.submodule = n - 1 ∧ p ∈ L ∧ S = hyperplaneLine p L) := Iff.rfl

theorem pointLine_mem_lines {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {ℓ H : Projectivization.Subspace F (StdVec n F)}
    (hℓ : Module.finrank F ℓ.submodule = 2) (hH : IsProjHyperplane H) (hℓH : ℓ ≤ H) :
    pointLine ℓ H ∈ (lieFlagGeometry n hn F).lines := Or.inl ⟨ℓ, H, hℓ, hH, hℓH, rfl⟩

theorem hyperplaneLine_mem_lines {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {p : ℙ F (StdVec n F)}
    {L : Projectivization.Subspace F (StdVec n F)} (hL : Module.finrank F L.submodule = n - 1)
    (hpL : p ∈ L) :
    hyperplaneLine p L ∈ (lieFlagGeometry n hn F).lines := Or.inr ⟨p, L, hL, hpL, rfl⟩

/-- Two flags in $A_{n,\{1,n\}}(\mathbb{F})$ are collinear (adjacent in `collinearGraph`) if and
only if they are distinct and share either their point or their hyperplane. -/
@[grind =]
theorem lieFlagGeometry_collinearGraph_adj {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {P Q : PointHyperplaneFlag n F} :
    (lieFlagGeometry n hn F).collinearGraph.Adj P Q ↔
      P ≠ Q ∧ (P.point = Q.point ∨ P.hyperplane = Q.hyperplane) := by
  rw [PointLineGeometry.collinearGraph_adj]
  refine ⟨fun ⟨hne, S, hS, hPS, hQS⟩ ↦ ⟨hne, ?_⟩,
    fun ⟨hne, hsh⟩ ↦ ⟨hne, exists_flagLine_of_ne_share hn hne hsh⟩⟩
  rcases (mem_lieFlagGeometry_lines_iff hn).mp hS with
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact Or.inr (hPS.2.trans hQS.2.symm)
  · exact Or.inl (hPS.1.trans hQS.1.symm)

@[simp, grind =]
theorem lieFlagGeometry_collinearOrEq_iff {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {P Q : PointHyperplaneFlag n F} :
    (lieFlagGeometry n hn F).CollinearOrEq P Q ↔
      P.point = Q.point ∨ P.hyperplane = Q.hyperplane := by
  rw [PointLineGeometry.collinearOrEq_iff, lieFlagGeometry_collinearGraph_adj hn]
  by_cases hPQ : P = Q
  · subst hPQ; simp
  · simp [hPQ]

private lemma lieFlagGeometry_edist_le_three {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    (P Q : PointHyperplaneFlag n F) :
    (lieFlagGeometry n hn F).collinearGraph.edist P Q ≤ 3 := by
  obtain ⟨w, hw⟩ := flagLines_walk_le_three hn P Q
  have hle : ∀ {u v}, (SimpleGraph.fromRel (fun a b : PointHyperplaneFlag n F ↦
      a ≠ b ∧ ∃ S ∈ flagLines n F, a ∈ S ∧ b ∈ S)).Adj u v →
      (lieFlagGeometry n hn F).collinearGraph.Adj u v := by
    rintro u v ⟨hne, ⟨_, S, hS, hu, hv⟩ | ⟨_, S, hS, hv, hu⟩⟩
    · exact (PointLineGeometry.collinearGraph_adj _).mpr ⟨hne, S, hS, hu, hv⟩
    · exact (PointLineGeometry.collinearGraph_adj _).mpr ⟨hne, S, hS, hu, hv⟩
  exact le_trans (SimpleGraph.edist_le (w.map ⟨_root_.id, hle⟩)) (by simpa using hw)

theorem lieFlagGeometry_dist_le_three {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    (P Q : PointHyperplaneFlag n F) :
    (lieFlagGeometry n hn F).collinearGraph.dist P Q ≤ 3 := by
  have hr := (lieFlagGeometry n hn F).connected_collinearGraph P Q
  have h := lieFlagGeometry_edist_le_three hn P Q
  rw [← hr.coe_dist_eq_edist] at h; exact Nat.cast_le.mp h

theorem lieFlagGeometry_dist_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {P Q : PointHyperplaneFlag n F} :
    (lieFlagGeometry n hn F).collinearGraph.dist P Q = 0 ↔ P = Q :=
  (lieFlagGeometry n hn F).connected_collinearGraph.dist_eq_zero_iff

theorem lieFlagGeometry_dist_eq_one_iff {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {P Q : PointHyperplaneFlag n F} :
    (lieFlagGeometry n hn F).collinearGraph.dist P Q = 1 ↔
      P ≠ Q ∧ (P.point = Q.point ∨ P.hyperplane = Q.hyperplane) :=
  SimpleGraph.dist_eq_one_iff_adj.trans (lieFlagGeometry_collinearGraph_adj hn)

theorem lieFlagGeometry_dist_eq_two_iff {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {P Q : PointHyperplaneFlag n F} :
    (lieFlagGeometry n hn F).collinearGraph.dist P Q = 2 ↔
      P.point ≠ Q.point ∧ P.hyperplane ≠ Q.hyperplane ∧
        (P.point ∈ Q.hyperplane ∨ Q.point ∈ P.hyperplane) := by
  let G := (lieFlagGeometry n hn F).collinearGraph
  have h2_iff : G.dist P Q = 2 ↔ G.edist P Q = 2 := by
    rw [← ((lieFlagGeometry n hn F).connected_collinearGraph P Q).coe_dist_eq_edist]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by exact_mod_cast h⟩
  rw [h2_iff, SimpleGraph.edist_eq_two_iff]
  simp only [G, lieFlagGeometry_collinearGraph_adj hn, ne_eq, not_and, not_or]
  constructor
  · rintro ⟨hPQ, hnadj, R, hPR, hQR⟩
    have hPR' := (lieFlagGeometry_collinearGraph_adj hn).mp hPR
    have hQR' := (lieFlagGeometry_collinearGraph_adj hn).mp hQR
    have hsh : ¬P.point = Q.point ∧ ¬P.hyperplane = Q.hyperplane := hnadj hPQ
    refine ⟨hsh.1, hsh.2, ?_⟩
    rcases hPR'.2 with hpR | hhR <;> rcases hQR'.2 with hpQ | hhQ
    · exact False.elim (hsh.1 (hpR.trans hpQ.symm))
    · exact Or.inl (by rw [hpR, hhQ]; exact R.incident)
    · exact Or.inr (by rw [hpQ, hhR]; exact R.incident)
    · exact False.elim (hsh.2 (hhR.trans hhQ.symm))
  · rintro ⟨hp, hh, hinc⟩
    refine ⟨fun h ↦ hp (congrArg PointHyperplaneFlag.point h), fun _ ↦ ⟨hp, hh⟩, ?_⟩
    rcases hinc with hpQ | hqP
    · let R : PointHyperplaneFlag n F := ⟨P.point, Q.hyperplane, Q.isHyperplane, hpQ⟩
      have hPR : P ≠ R := fun h ↦ hh (by rw [h])
      have hRQ : R ≠ Q := fun h ↦ hp (by rw [← h])
      refine ⟨R, ?_⟩
      rw [SimpleGraph.mem_commonNeighbors]
      exact ⟨(lieFlagGeometry_collinearGraph_adj hn).mpr ⟨hPR, Or.inl rfl⟩,
        (lieFlagGeometry_collinearGraph_adj hn).mpr ⟨hRQ.symm, Or.inr rfl⟩⟩
    · let R : PointHyperplaneFlag n F := ⟨Q.point, P.hyperplane, P.isHyperplane, hqP⟩
      have hPR : P ≠ R := fun h ↦ hp (by rw [h])
      have hRQ : R ≠ Q := fun h ↦ hh (by rw [← h])
      refine ⟨R, ?_⟩
      rw [SimpleGraph.mem_commonNeighbors]
      exact ⟨(lieFlagGeometry_collinearGraph_adj hn).mpr ⟨hPR, Or.inr rfl⟩,
        (lieFlagGeometry_collinearGraph_adj hn).mpr ⟨hRQ.symm, Or.inl rfl⟩⟩

theorem lieFlagGeometry_dist_eq_three_iff {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {P Q : PointHyperplaneFlag n F} :
    (lieFlagGeometry n hn F).collinearGraph.dist P Q = 3 ↔
      P.point ∉ Q.hyperplane ∧ Q.point ∉ P.hyperplane := by
  have hle := lieFlagGeometry_dist_le_three hn P Q
  have hd0 := lieFlagGeometry_dist_eq_zero_iff hn (P := P) (Q := Q)
  have hd1 := lieFlagGeometry_dist_eq_one_iff hn (P := P) (Q := Q)
  have hd2 := lieFlagGeometry_dist_eq_two_iff hn (P := P) (Q := Q)
  constructor
  · intro h3
    have hn0 : (lieFlagGeometry n hn F).collinearGraph.dist P Q ≠ 0 := by omega
    have hn1 : (lieFlagGeometry n hn F).collinearGraph.dist P Q ≠ 1 := by omega
    have hn2 : (lieFlagGeometry n hn F).collinearGraph.dist P Q ≠ 2 := by omega
    rw [ne_eq, hd0] at hn0; rw [ne_eq, hd1] at hn1; rw [ne_eq, hd2] at hn2
    push Not at hn1 hn2
    exact hn2 (hn1 hn0).1 (hn1 hn0).2
  · rintro ⟨hpQ, hqP⟩
    have hn0 := hd0.not.mpr (fun h ↦ hpQ (h ▸ P.incident))
    have hn1 := hd1.not.mpr (not_and.mpr fun _ h ↦ h.elim (fun hp ↦ hpQ (hp ▸ Q.incident))
      (fun hh ↦ hpQ (hh ▸ P.incident)))
    have hn2 := hd2.not.mpr (not_and.mpr fun _ h ↦ not_and.mpr (fun _ hinc ↦ hinc.elim hpQ hqP) h)
    omega

theorem exists_lieFlagGeometry_dist_eq_three {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    ∃ P Q : PointHyperplaneFlag n F, (lieFlagGeometry n hn F).collinearGraph.dist P Q = 3 := by
  let i0 : Fin (n + 1) := ⟨0, by omega⟩; let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let e0 : StdVec n F := Pi.single i0 (1 : F); let e1 : StdVec n F := Pi.single i1 (1 : F)
  have he0 : e0 ≠ 0 := fun h ↦ by have h0 := congr_fun h i0; simp [e0] at h0
  have he1 : e1 ≠ 0 := fun h ↦ by have h1 := congr_fun h i1; simp [e1] at h1
  have he01 : e0 ⬝ᵥ e1 = 0 := Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : k = i0 <;> simp [e0, e1, hk, h01]
  have he10 : e1 ⬝ᵥ e0 = 0 := by rw [dotProduct_comm]; exact he01
  have he00 : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
  have he11 : e1 ⬝ᵥ e1 = 1 := by simp [e1, dotProduct, Pi.single_apply]
  let P : PointHyperplaneFlag n F := PointHyperplaneFlag.mkOfVec he0 he1 he10
  let Q : PointHyperplaneFlag n F := PointHyperplaneFlag.mkOfVec he1 he0 he01
  exact ⟨P, Q, (lieFlagGeometry_dist_eq_three_iff hn).mpr
    ⟨by simp [P, Q, mk_mem_kerHyperplane_iff, he00],
     by simp [P, Q, mk_mem_kerHyperplane_iff, he11]⟩⟩

theorem ediam_lieFlagGeometry_eq_three {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    (lieFlagGeometry n hn F).collinearGraph.ediam = 3 := by
  apply le_antisymm (SimpleGraph.ediam_le_of_edist_le (lieFlagGeometry_edist_le_three hn))
  obtain ⟨P, Q, h3⟩ := exists_lieFlagGeometry_dist_eq_three hn F
  have h : (lieFlagGeometry n hn F).collinearGraph.edist P Q ≤ _ := SimpleGraph.edist_le_ediam
  rwa [← ((lieFlagGeometry n hn F).connected_collinearGraph P Q).coe_dist_eq_edist, h3] at h

theorem diam_lieFlagGeometry_eq_three {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    (lieFlagGeometry n hn F).collinearGraph.diam = 3 := by
  rw [SimpleGraph.diam, ediam_lieFlagGeometry_eq_three hn F]; rfl

end LieFlagGeometry

/-! ### Singular subspaces and maximal singular subspaces -/

namespace PointLineGeometry

variable {P : Type*} (Γ : PointLineGeometry P)

/-- A subset `M` of `Γ` is a *singular subspace* if `M` is a subspace of `Γ` whose points are
pairwise collinear or equal. -/
def IsSingularSubspace (M : Set P) : Prop :=
  Γ.IsSubspace M ∧ ∀ x ∈ M, ∀ y ∈ M, Γ.CollinearOrEq x y

theorem isSingularSubspace_def (M : Set P) :
    Γ.IsSingularSubspace M ↔ Γ.IsSubspace M ∧ ∀ x ∈ M, ∀ y ∈ M, Γ.CollinearOrEq x y := Iff.rfl

@[simp, grind =]
theorem isSingularSubspace_iff {M : Set P} :
    Γ.IsSingularSubspace M ↔ Γ.IsSubspace M ∧ ∀ x ∈ M, ∀ y ∈ M, Γ.CollinearOrEq x y := Iff.rfl

/-- A singular subspace `M` of `Γ` is *maximal* if no strictly larger singular subspace contains
`M`. -/
def IsMaximalSingularSubspace (M : Set P) : Prop :=
  Γ.IsSingularSubspace M ∧ ∀ N : Set P, Γ.IsSingularSubspace N → M ⊆ N → N = M

theorem isMaximalSingularSubspace_def (M : Set P) :
    Γ.IsMaximalSingularSubspace M ↔
      Γ.IsSingularSubspace M ∧ ∀ N : Set P, Γ.IsSingularSubspace N → M ⊆ N → N = M := Iff.rfl

@[simp, grind =]
theorem isMaximalSingularSubspace_iff {M : Set P} :
    Γ.IsMaximalSingularSubspace M ↔
      Γ.IsSingularSubspace M ∧ ∀ N : Set P, Γ.IsSingularSubspace N → M ⊆ N → N = M := Iff.rfl

end PointLineGeometry

section MaximalSingularSubspaces

variable {n : ℕ} {F : Type*} [Field F]

/-- Point-based maximal singular subspace `\mathcal{M}_a = {(a, H) | a ∈ H}`. -/
def pointBasedMaxSingular (a : ℙ F (StdVec n F)) : Set (PointHyperplaneFlag n F) :=
  {P | P.point = a}

theorem pointBasedMaxSingular_def (a : ℙ F (StdVec n F)) :
    pointBasedMaxSingular a = {P : PointHyperplaneFlag n F | P.point = a} := rfl

@[simp, grind =]
theorem mem_pointBasedMaxSingular_iff {a : ℙ F (StdVec n F)} {P : PointHyperplaneFlag n F} :
    P ∈ pointBasedMaxSingular a ↔ P.point = a := Iff.rfl

/-- Hyperplane-based maximal singular subspace `\mathcal{M}_A = {(p, A) | p ∈ A}`. -/
def hyperplaneBasedMaxSingular (A : Projectivization.Subspace F (StdVec n F))
    (_hA : IsProjHyperplane A) : Set (PointHyperplaneFlag n F) :=
  {P | P.hyperplane = A}

theorem hyperplaneBasedMaxSingular_def (A : Projectivization.Subspace F (StdVec n F))
    (hA : IsProjHyperplane A) :
    hyperplaneBasedMaxSingular A hA = {P : PointHyperplaneFlag n F | P.hyperplane = A} := rfl

@[simp, grind =]
theorem mem_hyperplaneBasedMaxSingular_iff {A : Projectivization.Subspace F (StdVec n F)}
    {hA : IsProjHyperplane A} {P : PointHyperplaneFlag n F} :
    P ∈ hyperplaneBasedMaxSingular A hA ↔ P.hyperplane = A := Iff.rfl

private lemma exists_hyperplanes_through_point (hn : 2 ≤ n) (a : ℙ F (StdVec n F)) :
    ∃ H₁ H₂ : Projectivization.Subspace F (StdVec n F),
      IsProjHyperplane H₁ ∧ IsProjHyperplane H₂ ∧ H₁ ≠ H₂ ∧ a ∈ H₁ ∧ a ∈ H₂ := by
  have hSfin : Module.finrank F
      (Projectivization.Subspace.span {a}).dualAnnihilator.submodule = n := by
    have h := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator
      (Projectivization.Subspace.span {a})
    rw [Projectivization.Subspace.submodule_span_singleton, Projectivization.finrank_submodule,
      finrank_stdVec] at h; omega
  obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, hne⟩ := exists_two_points_of_finrank_ge_two
    (S := (Projectivization.Subspace.span {a}).dualAnnihilator) (by omega)
  exact ⟨hyperplaneOfDualPoint ξ₁, hyperplaneOfDualPoint ξ₂,
    isProjHyperplane_hyperplaneOfDualPoint ξ₁, isProjHyperplane_hyperplaneOfDualPoint ξ₂,
    hyperplaneOfDualPoint_injective.ne hne,
    mem_hyperplaneOfDualPoint_iff.mpr hξ₁, mem_hyperplaneOfDualPoint_iff.mpr hξ₂⟩

private lemma exists_points_in_hyperplane (hn : 2 ≤ n)
    {A : Projectivization.Subspace F (StdVec n F)} (hA : IsProjHyperplane A) :
    ∃ p₁ p₂ : ℙ F (StdVec n F), p₁ ∈ A ∧ p₂ ∈ A ∧ p₁ ≠ p₂ :=
  exists_two_points_of_finrank_ge_two (by rw [isProjHyperplane_iff_finrank_eq.mp hA]; exact hn)

theorem isMaximalSingularSubspace_pointBased (hn : 2 ≤ n) (a : ℙ F (StdVec n F)) :
    (lieFlagGeometry n hn F).IsMaximalSingularSubspace (pointBasedMaxSingular a) := by
  refine ⟨⟨?_, fun x hx y hy ↦ (lieFlagGeometry_collinearOrEq_iff hn).mpr
    (Or.inl (hx.trans hy.symm))⟩, fun N hN hsub ↦ ?_⟩
  · rw [PointLineGeometry.isSubspace_def]
    rintro S hS ⟨P, ⟨hPS, hPa⟩, Q, ⟨hQS, hQa⟩, hPQ⟩ R hRS
    rcases (mem_lieFlagGeometry_lines_iff hn).mp hS with
        ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · exact False.elim (hPQ (PointHyperplaneFlag.ext (hPa.trans hQa.symm)
        (hPS.2.trans hQS.2.symm)))
    · exact (hRS.1.trans hPS.1.symm).trans hPa
  · refine Set.Subset.antisymm (fun Q hQN ↦ ?_) hsub
    obtain ⟨H₁, H₂, hH₁, hH₂, hne, ha₁, ha₂⟩ := exists_hyperplanes_through_point hn a
    by_cases hQ1 : Q.hyperplane = H₁
    · exact ((lieFlagGeometry_collinearOrEq_iff hn).mp
        (hN.2 ⟨a, H₂, hH₂, ha₂⟩ (hsub rfl) Q hQN)).elim (·.symm)
        fun h ↦ False.elim (hne (h.trans hQ1).symm)
    · exact ((lieFlagGeometry_collinearOrEq_iff hn).mp
        (hN.2 ⟨a, H₁, hH₁, ha₁⟩ (hsub rfl) Q hQN)).elim (·.symm)
        fun h ↦ False.elim (hQ1 h.symm)

theorem isMaximalSingularSubspace_hyperplaneBased (hn : 2 ≤ n)
    (A : Projectivization.Subspace F (StdVec n F)) (hA : IsProjHyperplane A) :
    (lieFlagGeometry n hn F).IsMaximalSingularSubspace (hyperplaneBasedMaxSingular A hA) := by
  refine ⟨⟨?_, fun x hx y hy ↦ (lieFlagGeometry_collinearOrEq_iff hn).mpr
    (Or.inr (hx.trans hy.symm))⟩, fun N hN hsub ↦ ?_⟩
  · rw [PointLineGeometry.isSubspace_def]
    rintro S hS ⟨P, ⟨hPS, hPA⟩, Q, ⟨hQS, hQA⟩, hPQ⟩ R hRS
    rcases (mem_lieFlagGeometry_lines_iff hn).mp hS with
        ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · exact (hRS.2.trans hPS.2.symm).trans hPA
    · exact False.elim (hPQ (PointHyperplaneFlag.ext (hPS.1.trans hQS.1.symm)
        (hPA.trans hQA.symm)))
  · refine Set.Subset.antisymm (fun Q hQN ↦ ?_) hsub
    obtain ⟨p₁, p₂, hp₁, hp₂, hne⟩ := exists_points_in_hyperplane hn hA
    by_cases hQ1 : Q.point = p₁
    · exact ((lieFlagGeometry_collinearOrEq_iff hn).mp
        (hN.2 ⟨p₂, A, hA, hp₂⟩ (hsub rfl) Q hQN)).elim
        (fun h ↦ False.elim (hne (h.trans hQ1).symm)) (·.symm)
    · exact ((lieFlagGeometry_collinearOrEq_iff hn).mp
        (hN.2 ⟨p₁, A, hA, hp₁⟩ (hsub rfl) Q hQN)).elim
        (fun h ↦ False.elim (hQ1 h.symm)) (·.symm)

theorem isMaximalSingularSubspace_iff (hn : 2 ≤ n) {M : Set (PointHyperplaneFlag n F)} :
    (lieFlagGeometry n hn F).IsMaximalSingularSubspace M ↔
      (∃ a : ℙ F (StdVec n F), M = pointBasedMaxSingular a) ∨
      (∃ (A : Projectivization.Subspace F (StdVec n F)) (hA : IsProjHyperplane A),
        M = hyperplaneBasedMaxSingular A hA) := by
  constructor
  · intro hM
    by_cases hpt : ∃ a : ℙ F (StdVec n F), ∀ P ∈ M, P.point = a
    · obtain ⟨a, ha⟩ := hpt
      exact Or.inl ⟨a, (hM.2 (pointBasedMaxSingular a)
        (isMaximalSingularSubspace_pointBased hn a).1 fun P hP ↦ ha P hP).symm⟩
    · by_cases hhyp : ∃ A : Projectivization.Subspace F (StdVec n F), ∀ P ∈ M, P.hyperplane = A
      · obtain ⟨A, hA_all⟩ := hhyp
        have hMne : M.Nonempty := by
          by_contra! hEmpty; subst hEmpty
          obtain ⟨P₀⟩ := (lieFlagGeometry n hn F).nonempty_points
          have hsub := hM.2 (pointBasedMaxSingular P₀.point)
            (isMaximalSingularSubspace_pointBased hn P₀.point).1 (Set.empty_subset _)
          exact (hsub ▸ (rfl : P₀ ∈ pointBasedMaxSingular P₀.point) : P₀ ∈ (∅ : Set _))
        obtain ⟨P₀, hP₀⟩ := hMne
        have hA : IsProjHyperplane A := hA_all P₀ hP₀ ▸ P₀.isHyperplane
        exact Or.inr ⟨A, hA, (hM.2 (hyperplaneBasedMaxSingular A hA)
          (isMaximalSingularSubspace_hyperplaneBased hn A hA).1 fun P hP ↦ hA_all P hP).symm⟩
      · push Not at hpt hhyp; exfalso
        have hMne : M.Nonempty := by
          by_contra! hEmpty; subst hEmpty; obtain ⟨P₀⟩ := (lieFlagGeometry n hn F).nonempty_points
          obtain ⟨P, hP, _⟩ := hpt P₀.point; exact hP
        obtain ⟨P, hPM⟩ := hMne; obtain ⟨Q, hQM, hQp⟩ := hpt P.point
        obtain ⟨R, hRM, hRh⟩ := hhyp P.hyperplane
        have hPQh := ((lieFlagGeometry_collinearOrEq_iff hn).mp
          (hM.1.2 P hPM Q hQM)).resolve_left (Ne.symm hQp)
        have hPRp := ((lieFlagGeometry_collinearOrEq_iff hn).mp
          (hM.1.2 P hPM R hRM)).resolve_right (Ne.symm hRh)
        rcases (lieFlagGeometry_collinearOrEq_iff hn).mp (hM.1.2 Q hQM R hRM) with hQRp | hQRh
        · exact hQp (hQRp.trans hPRp.symm)
        · exact hRh (hPQh.trans hQRh).symm
  · rintro (⟨a, rfl⟩ | ⟨A, hA, rfl⟩)
    · exact isMaximalSingularSubspace_pointBased hn a
    · exact isMaximalSingularSubspace_hyperplaneBased hn A hA

theorem pointBasedMaxSingular_injective (hn : 2 ≤ n) :
    Function.Injective (pointBasedMaxSingular (n := n) (F := F)) := by
  intro a b hEq; obtain ⟨H₁, _, hH₁, _, _, ha₁, _⟩ := exists_hyperplanes_through_point hn a
  exact (show (⟨a, H₁, hH₁, ha₁⟩ : PointHyperplaneFlag n F) ∈ pointBasedMaxSingular b from
    hEq ▸ rfl)

theorem hyperplaneBasedMaxSingular_injective (hn : 2 ≤ n)
    {A B : Projectivization.Subspace F (StdVec n F)}
    (hA : IsProjHyperplane A) (hB : IsProjHyperplane B)
    (hEq : hyperplaneBasedMaxSingular A hA = hyperplaneBasedMaxSingular B hB) :
    A = B := by
  obtain ⟨p₁, _, hp₁, _, _⟩ := exists_points_in_hyperplane hn hA
  exact show (⟨p₁, A, hA, hp₁⟩ : PointHyperplaneFlag n F) ∈ hyperplaneBasedMaxSingular B hB from
    hEq ▸ rfl

theorem pointBasedMaxSingular_ne_hyperplaneBasedMaxSingular (hn : 2 ≤ n)
    (a : ℙ F (StdVec n F)) (A : Projectivization.Subspace F (StdVec n F))
    (hA : IsProjHyperplane A) :
    pointBasedMaxSingular a ≠ hyperplaneBasedMaxSingular A hA := by
  intro hEq; obtain ⟨H₁, H₂, hH₁, hH₂, hne, ha₁, ha₂⟩ := exists_hyperplanes_through_point hn a
  exact hne ((show (⟨a, H₁, hH₁, ha₁⟩ : PointHyperplaneFlag n F) ∈
    hyperplaneBasedMaxSingular A hA from hEq ▸ rfl).trans
    (show (⟨a, H₂, hH₂, ha₂⟩ : PointHyperplaneFlag n F) ∈
      hyperplaneBasedMaxSingular A hA from hEq ▸ rfl).symm)

theorem pointBasedMaxSingular_inter_pointBasedMaxSingular_of_ne {a b : ℙ F (StdVec n F)}
    (hab : a ≠ b) : pointBasedMaxSingular a ∩ pointBasedMaxSingular b = ∅ := by
  ext P; simp only [Set.mem_inter_iff, mem_pointBasedMaxSingular_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  exact fun ha hb ↦ hab (ha.symm.trans hb)

theorem hyperplaneBasedMaxSingular_inter_hyperplaneBasedMaxSingular_of_ne
    {A B : Projectivization.Subspace F (StdVec n F)} (hA : IsProjHyperplane A)
    (hB : IsProjHyperplane B) (hAB : A ≠ B) :
    hyperplaneBasedMaxSingular A hA ∩ hyperplaneBasedMaxSingular B hB = ∅ := by
  ext P; simp only [Set.mem_inter_iff, mem_hyperplaneBasedMaxSingular_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun ha hb ↦ hAB (ha.symm.trans hb)

theorem mem_pointBased_inter_hyperplaneBased_iff {a : ℙ F (StdVec n F)}
    {A : Projectivization.Subspace F (StdVec n F)} {hA : IsProjHyperplane A}
    {P : PointHyperplaneFlag n F} :
    P ∈ pointBasedMaxSingular a ∩ hyperplaneBasedMaxSingular A hA ↔
      P.point = a ∧ P.hyperplane = A := Iff.rfl

theorem subsingleton_inter_of_isMaximalSingularSubspace_ne (hn : 2 ≤ n)
    {M₁ M₂ : Set (PointHyperplaneFlag n F)}
    (hM₁ : (lieFlagGeometry n hn F).IsMaximalSingularSubspace M₁)
    (hM₂ : (lieFlagGeometry n hn F).IsMaximalSingularSubspace M₂) (hne : M₁ ≠ M₂) :
    Subsingleton ↑(M₁ ∩ M₂) := by
  refine ⟨fun ⟨P, hP⟩ ⟨Q, hQ⟩ ↦ Subtype.ext ?_⟩
  rcases (isMaximalSingularSubspace_iff hn).mp hM₁ with ⟨a₁, rfl⟩ | ⟨A₁, hA₁, rfl⟩ <;>
    rcases (isMaximalSingularSubspace_iff hn).mp hM₂ with ⟨a₂, rfl⟩ | ⟨A₂, hA₂, rfl⟩
  · exact False.elim (hne (congrArg pointBasedMaxSingular (hP.1.symm.trans hP.2)))
  · exact PointHyperplaneFlag.ext (hP.1.trans hQ.1.symm) (hP.2.trans hQ.2.symm)
  · exact PointHyperplaneFlag.ext (hP.2.trans hQ.2.symm) (hP.1.trans hQ.1.symm)
  · exfalso; apply hne; have hEq : A₁ = A₂ := hP.1.symm.trans hP.2; subst hEq; rfl

theorem inter_nonempty_iff_opposite_of_isMaximalSingularSubspace_ne (hn : 2 ≤ n)
    {M₁ M₂ : Set (PointHyperplaneFlag n F)}
    (hM₁ : (lieFlagGeometry n hn F).IsMaximalSingularSubspace M₁)
    (hM₂ : (lieFlagGeometry n hn F).IsMaximalSingularSubspace M₂) (hne : M₁ ≠ M₂) :
    (M₁ ∩ M₂).Nonempty →
      ((∃ a A hA, M₁ = pointBasedMaxSingular a ∧
          M₂ = hyperplaneBasedMaxSingular A hA ∧ a ∈ A) ∨
       (∃ a A hA, M₁ = hyperplaneBasedMaxSingular A hA ∧
          M₂ = pointBasedMaxSingular a ∧ a ∈ A)) := by
  rintro ⟨P, hP₁, hP₂⟩
  rcases (isMaximalSingularSubspace_iff hn).mp hM₁ with ⟨a₁, rfl⟩ | ⟨A₁, hA₁, rfl⟩ <;>
    rcases (isMaximalSingularSubspace_iff hn).mp hM₂ with ⟨a₂, rfl⟩ | ⟨A₂, hA₂, rfl⟩
  · exact False.elim (hne (congrArg pointBasedMaxSingular (hP₁.symm.trans hP₂)))
  · exact Or.inl ⟨a₁, A₂, hA₂, rfl, rfl, hP₁ ▸ hP₂ ▸ P.incident⟩
  · exact Or.inr ⟨a₂, A₁, hA₁, rfl, rfl, hP₂ ▸ hP₁ ▸ P.incident⟩
  · exfalso; apply hne; have hEq : A₁ = A₂ := hP₁.symm.trans hP₂; subst hEq; rfl

theorem subsingleton_collinear_of_isMaximalSingularSubspace_of_notMem (hn : 2 ≤ n)
    {M : Set (PointHyperplaneFlag n F)}
    (hM : (lieFlagGeometry n hn F).IsMaximalSingularSubspace M)
    {P : PointHyperplaneFlag n F} (hPM : P ∉ M) :
    Subsingleton {Q : PointHyperplaneFlag n F |
      Q ∈ M ∧ (lieFlagGeometry n hn F).collinearGraph.Adj P Q} := by
  refine ⟨fun ⟨Q₁, hQ₁M, hQ₁adj⟩ ⟨Q₂, hQ₂M, hQ₂adj⟩ ↦ Subtype.ext ?_⟩
  rw [lieFlagGeometry_collinearGraph_adj hn] at hQ₁adj hQ₂adj
  rcases (isMaximalSingularSubspace_iff hn).mp hM with ⟨a, rfl⟩ | ⟨A, hA, rfl⟩
  · have hPa : P.point ≠ a := fun h ↦ hPM h
    exact PointHyperplaneFlag.ext (hQ₁M.trans hQ₂M.symm)
      ((hQ₁adj.2.resolve_left (fun h ↦ hPa (h.trans hQ₁M))).symm.trans
        (hQ₂adj.2.resolve_left (fun h ↦ hPa (h.trans hQ₂M))))
  · have hPA : P.hyperplane ≠ A := fun h ↦ hPM h
    exact PointHyperplaneFlag.ext
      ((hQ₁adj.2.resolve_right (fun h ↦ hPA (h.trans hQ₁M))).symm.trans
        (hQ₂adj.2.resolve_right (fun h ↦ hPA (h.trans hQ₂M))))
      (hQ₁M.trans hQ₂M.symm)

end MaximalSingularSubspaces

/-! ### Quasi-singular and singular hyperplanes -/

section QuasiSingularHyperplanes

/-- The quasi-singular hyperplane `\mathcal{H}_{a,A} = {(p, H) | p ∈ A ∨ a ∈ H}` determined by
a point `a` and a projective hyperplane `A` (possibly `a ∉ A`). -/
def quasiSingularHyperplane {n : ℕ} {F : Type*} [Field F] (a : ℙ F (StdVec n F))
    (A : Projectivization.Subspace F (StdVec n F)) : Set (PointHyperplaneFlag n F) :=
  {P | P.point ∈ A ∨ a ∈ P.hyperplane}

theorem quasiSingularHyperplane_def {n : ℕ} {F : Type*} [Field F] (a : ℙ F (StdVec n F))
    (A : Projectivization.Subspace F (StdVec n F)) :
    quasiSingularHyperplane a A = {P : PointHyperplaneFlag n F | P.point ∈ A ∨ a ∈ P.hyperplane} :=
  rfl

@[simp, grind =]
theorem mem_quasiSingularHyperplane_iff {n : ℕ} {F : Type*} [Field F] {a : ℙ F (StdVec n F)}
    {A : Projectivization.Subspace F (StdVec n F)} {P : PointHyperplaneFlag n F} :
    P ∈ quasiSingularHyperplane a A ↔ P.point ∈ A ∨ a ∈ P.hyperplane := Iff.rfl

/-- A subset `H` of `PointHyperplaneFlag n F` is a *quasi-singular hyperplane* if `H =
quasiSingularHyperplane a A` for some point `a` and projective hyperplane `A`. -/
def IsQuasiSingularHyperplane (n : ℕ) (F : Type*) [Field F]
    (H : Set (PointHyperplaneFlag n F)) : Prop :=
  ∃ (a : ℙ F (StdVec n F)) (A : Projectivization.Subspace F (StdVec n F)),
    IsProjHyperplane A ∧ H = quasiSingularHyperplane a A

theorem isQuasiSingularHyperplane_def {n : ℕ} {F : Type*} [Field F]
    (H : Set (PointHyperplaneFlag n F)) :
    IsQuasiSingularHyperplane n F H ↔
      ∃ (a : ℙ F (StdVec n F)) (A : Projectivization.Subspace F (StdVec n F)),
        IsProjHyperplane A ∧ H = quasiSingularHyperplane a A := Iff.rfl

/-- A subset `H` of `PointHyperplaneFlag n F` is a *singular hyperplane* if `H =
quasiSingularHyperplane P₀.point P₀.hyperplane` for some flag `P₀`. -/
def IsSingularHyperplane (n : ℕ) (F : Type*) [Field F]
    (H : Set (PointHyperplaneFlag n F)) : Prop :=
  ∃ P₀ : PointHyperplaneFlag n F, H = quasiSingularHyperplane P₀.point P₀.hyperplane

theorem isSingularHyperplane_def {n : ℕ} {F : Type*} [Field F]
    (H : Set (PointHyperplaneFlag n F)) :
    IsSingularHyperplane n F H ↔
      ∃ P₀ : PointHyperplaneFlag n F, H = quasiSingularHyperplane P₀.point P₀.hyperplane := Iff.rfl

variable {n : ℕ} {F : Type*} [Field F]

theorem mem_quasiSingularHyperplane_iff_exists_collinearOrEq (hn : 2 ≤ n)
    {a : ℙ F (StdVec n F)} {A : Projectivization.Subspace F (StdVec n F)}
    (hA : IsProjHyperplane A) (P : PointHyperplaneFlag n F) :
    P ∈ quasiSingularHyperplane a A ↔
      ∃ Q ∈ pointBasedMaxSingular a ∪ hyperplaneBasedMaxSingular A hA,
        (lieFlagGeometry n hn F).CollinearOrEq P Q := by
  constructor
  · rintro (hpA | haH)
    · exact ⟨⟨P.point, A, hA, hpA⟩, Or.inr rfl,
        (lieFlagGeometry_collinearOrEq_iff hn).mpr (Or.inl rfl)⟩
    · exact ⟨⟨a, P.hyperplane, P.isHyperplane, haH⟩, Or.inl rfl,
        (lieFlagGeometry_collinearOrEq_iff hn).mpr (Or.inr rfl)⟩
  · rintro ⟨Q, (hQa | hQA), hcol⟩
    · rcases (lieFlagGeometry_collinearOrEq_iff hn).mp hcol with hp | hh
      · exact Or.inr (by rw [← hQa, ← hp]; exact P.incident)
      · exact Or.inr (by rw [hh, ← hQa]; exact Q.incident)
    · rcases (lieFlagGeometry_collinearOrEq_iff hn).mp hcol with hp | hh
      · exact Or.inl (by rw [hp, ← hQA]; exact Q.incident)
      · exact Or.inl (by rw [← hQA, ← hh]; exact P.incident)

theorem isQuasiSingularHyperplane_of_isSingularHyperplane {H : Set (PointHyperplaneFlag n F)}
    (hH : IsSingularHyperplane n F H) : IsQuasiSingularHyperplane n F H :=
  let ⟨P₀, hP₀⟩ := hH; ⟨P₀.point, P₀.hyperplane, P₀.isHyperplane, hP₀⟩

theorem mem_quasiSingularHyperplane_flag_iff_dist_le_two (hn : 2 ≤ n)
    {P₀ P : PointHyperplaneFlag n F} :
    P ∈ quasiSingularHyperplane P₀.point P₀.hyperplane ↔
      (lieFlagGeometry n hn F).collinearGraph.dist P P₀ ≤ 2 := by
  have hle := lieFlagGeometry_dist_le_three hn P P₀
  have h3 := lieFlagGeometry_dist_eq_three_iff hn (P := P) (Q := P₀)
  rw [mem_quasiSingularHyperplane_iff]
  exact ⟨fun h ↦ by by_contra! hgt; have hEq := h3.mp (by omega); exact h.elim hEq.1 hEq.2,
    fun hle2 ↦ by by_contra! hnot; have := h3.mpr hnot; omega⟩

theorem isGeometricHyperplane_quasiSingularHyperplane (hn : 2 ≤ n)
    (a : ℙ F (StdVec n F)) {A : Projectivization.Subspace F (StdVec n F)}
    (hA : IsProjHyperplane A) :
    (lieFlagGeometry n hn F).IsGeometricHyperplane (quasiSingularHyperplane a A) := by
  classical
  rw [PointLineGeometry.isGeometricHyperplane_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [PointLineGeometry.isSubspace_def]
    rintro S hS ⟨P, ⟨hPS, hPQ_P⟩, Q, ⟨hQS, hPQ_Q⟩, hPQ⟩ R hRS
    rcases (mem_lieFlagGeometry_lines_iff hn).mp hS with
        ⟨ℓ, H, hℓ, hH, hℓH, rfl⟩ | ⟨p, L, hL, hpL, rfl⟩
    · by_cases haH : a ∈ H
      · exact Or.inr (hRS.2.symm ▸ haH)
      · have hpne : P.point ≠ Q.point := fun h ↦
          hPQ (PointHyperplaneFlag.ext h (hPS.2.trans hQS.2.symm))
        exact Or.inl ((joinLine_eq_of_finrank_eq_two hℓ hPS.1 hQS.1 hpne ▸
          Projectivization.joinLine_le_iff.mpr ⟨hPQ_P.resolve_right (hPS.2.symm ▸ haH),
            hPQ_Q.resolve_right (hQS.2.symm ▸ haH)⟩) hRS.1)
    · by_cases hpA : p ∈ A
      · exact Or.inl (hRS.1.symm ▸ hpA)
      · have hhne : P.hyperplane ≠ Q.hyperplane := fun h ↦
          hPQ (PointHyperplaneFlag.ext (hPS.1.trans hQS.1.symm) h)
        have hleL : L ≤ P.hyperplane ⊓ Q.hyperplane := fun x hx ↦ ⟨hPS.2 hx, hQS.2 hx⟩
        have hL_eq : L = P.hyperplane ⊓ Q.hyperplane :=
          Projectivization.Subspace.submodule.injective
            (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hleL)
              (hL.trans
                (finrank_inf_of_isProjHyperplane_ne P.isHyperplane Q.isHyperplane hhne).symm))
        exact Or.inr (hRS.2 (hL_eq ▸ ⟨hPQ_P.resolve_left (hPS.1.symm ▸ hpA),
          hPQ_Q.resolve_left (hQS.1.symm ▸ hpA)⟩))
  · intro huniv
    obtain ⟨v, hvA⟩ : ∃ v : StdVec n F, v ∉ A.submodule := by
      by_contra! hall
      exact hA.ne_top (Projectivization.Subspace.submodule.injective
        ((eq_top_iff.mpr fun x _ ↦ hall x).trans Projectivization.Subspace.submodule.map_top.symm))
    have hAfin : Module.finrank F A.submodule = n := isProjHyperplane_iff_finrank_eq.mp hA
    have hpos : 0 < Module.finrank F A.submodule := by omega
    obtain ⟨w, hwA, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := A.submodule)
      (fun hb ↦ by rw [hb, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos)
    obtain ⟨hv0, hvw0, hp12, hp₁, hp₂⟩ := add_mem_notMem_iff hvA hwA hw0
    simp only [Projectivization.Subspace.submodule.symm_apply_apply] at hp₁ hp₂
    let p₁ := Projectivization.mk F v hv0
    let p₂ := Projectivization.mk F (v + w) hvw0
    let p : ℙ F (StdVec n F) := if p₁ = a then p₂ else p₁
    have hpA : p ∉ A := by dsimp [p]; split_ifs <;> assumption
    have hpa : p ≠ a := by
      dsimp [p]; split_ifs with h <;> [exact fun h2 ↦ hp12 (h.trans h2.symm); exact h]
    obtain ⟨H, hH, hpH, haH⟩ := exists_hyperplane_ge_and_notMem
      (J := Projectivization.Subspace.span {p})
      (fun ha ↦ hpa (mem_span_singleton_iff_eq.mp ha).symm)
    exact (Set.eq_univ_iff_forall.mp huniv
      ⟨p, H, hH, hpH (Projectivization.Subspace.subset_span {p} rfl)⟩).elim hpA haH
  · intro S hS
    rcases (mem_lieFlagGeometry_lines_iff hn).mp hS with
        ⟨ℓ, H, hℓ, hH, hℓH, rfl⟩ | ⟨p, L, hL, hpL, rfl⟩
    · obtain ⟨p₁, p₂, hp₁, hp₂, h12⟩ := exists_two_points_of_finrank_ge_two (S := ℓ) (by omega)
      obtain ⟨r, hrA, hrJ⟩ := hA.inter_joinLine_nonempty h12
      have hrℓ : r ∈ ℓ := by rw [joinLine_eq_of_finrank_eq_two hℓ hp₁ hp₂ h12]; exact hrJ
      exact ⟨⟨r, H, hH, hℓH hrℓ⟩, ⟨hrℓ, rfl⟩, Or.inl hrA⟩
    · by_cases haL : a ∈ L
      · obtain ⟨P, hP, _⟩ := (lieFlagGeometry n hn F).two_le_line _ hS
        exact ⟨P, hP, Or.inr (hP.2 haL)⟩
      · let H := L ⊔ Projectivization.Subspace.span {a}
        have hHfin : Module.finrank F H.submodule = n := by
          have ha_not : a.submodule ⊓ L.submodule = ⊥ := by
            rw [Submodule.eq_bot_iff]; intro v ⟨hva, hvL⟩; by_contra hv0
            have hva_pt : Projectivization.mk F v hv0 = a := Projectivization.submodule_injective
              (Submodule.eq_of_le_of_finrank_eq
                (by rw [Projectivization.submodule_mk]
                    exact (Submodule.span_singleton_le_iff_mem _ _).mpr hva)
                ((Projectivization.finrank_submodule _).trans
                  (Projectivization.finrank_submodule a).symm))
            exact haL (hva_pt ▸ (Projectivization.Subspace.mem_submodule_iff L hv0).mp hvL)
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq a.submodule L.submodule
          rw [ha_not, finrank_bot, add_zero, Projectivization.finrank_submodule, hL] at hsup
          change Module.finrank F (L ⊔ Projectivization.Subspace.span {a}).submodule = n
          rw [map_sup Projectivization.Subspace.submodule,
            Projectivization.Subspace.submodule_span_singleton, sup_comm]; omega
        exact ⟨⟨p, H, isProjHyperplane_iff_finrank_eq.mpr hHfin,
          (le_sup_left : L ≤ H) hpL⟩, ⟨rfl, le_sup_left⟩,
          Or.inr ((le_sup_right : Projectivization.Subspace.span {a} ≤ H)
            (Projectivization.Subspace.subset_span {a} rfl))⟩

theorem compl_connected_quasiSingularHyperplane (hn : 2 ≤ n)
    (a : ℙ F (StdVec n F)) {A : Projectivization.Subspace F (StdVec n F)}
    (hA : IsProjHyperplane A) :
    ∀ P ∈ (quasiSingularHyperplane a A)ᶜ, ∀ Q ∈ (quasiSingularHyperplane a A)ᶜ,
      Relation.ReflTransGen
        (fun x y ↦ x ∈ (quasiSingularHyperplane a A)ᶜ ∧ y ∈ (quasiSingularHyperplane a A)ᶜ ∧
          (lieFlagGeometry n hn F).collinearGraph.Adj x y) P Q := by
  let C := (quasiSingularHyperplane a A)ᶜ
  let rel : PointHyperplaneFlag n F → PointHyperplaneFlag n F → Prop :=
    fun x y ↦ x ∈ C ∧ y ∈ C ∧ (lieFlagGeometry n hn F).collinearGraph.Adj x y
  have step : ∀ {X Y : PointHyperplaneFlag n F}, X ∈ C → Y ∈ C → X ≠ Y →
      (X.point = Y.point ∨ X.hyperplane = Y.hyperplane) → Relation.ReflTransGen rel X Y :=
    fun hXC hYC hne hsh ↦ Relation.ReflTransGen.single
      ⟨hXC, hYC, (lieFlagGeometry_collinearGraph_adj hn).mpr ⟨hne, hsh⟩⟩
  have hbridge : ∀ {P Q : PointHyperplaneFlag n F}, P ∈ C → Q ∈ C →
      P.point ≠ Q.point → P.hyperplane ≠ Q.hyperplane →
      a ∉ Projectivization.joinLine P.point Q.point → Relation.ReflTransGen rel P Q := by
    intro P Q hPC hQC hpne _ haJ
    obtain ⟨M, hM, hJM, haM⟩ := exists_hyperplane_ge_and_notMem haJ
    let R₁ : PointHyperplaneFlag n F :=
      ⟨P.point, M, hM, hJM (Projectivization.mem_joinLine_left _ _)⟩
    let R₂ : PointHyperplaneFlag n F :=
      ⟨Q.point, M, hM, hJM (Projectivization.mem_joinLine_right _ _)⟩
    have hR₁C : R₁ ∈ C := by rintro (h | h) <;> [exact hPC (Or.inl h); exact haM h]
    have hR₂C : R₂ ∈ C := by rintro (h | h) <;> [exact hQC (Or.inl h); exact haM h]
    have hR₁R₂ : R₁ ≠ R₂ := fun h ↦ hpne (by rw [PointHyperplaneFlag.ext_iff] at h; exact h.1)
    have hPR₁ : Relation.ReflTransGen rel P R₁ := by
      by_cases h : P = R₁
      · rw [h]
      · exact step hPC hR₁C h (Or.inl rfl)
    have hR₂Q : Relation.ReflTransGen rel R₂ Q := by
      by_cases h : R₂ = Q
      · rw [h]
      · exact step hR₂C hQC h (Or.inl rfl)
    exact (hPR₁.trans (step hR₁C hR₂C hR₁R₂ (Or.inr rfl))).trans hR₂Q
  intro P hPC Q hQC
  by_cases hPQ : P = Q
  · subst hPQ; exact Relation.ReflTransGen.refl
  by_cases hsh : P.point = Q.point ∨ P.hyperplane = Q.hyperplane
  · exact step hPC hQC hPQ hsh
  push Not at hsh
  by_cases hpQ : P.point ∈ Q.hyperplane
  · let R : PointHyperplaneFlag n F := ⟨P.point, Q.hyperplane, Q.isHyperplane, hpQ⟩
    have hRC : R ∈ C := by rintro (h | h) <;> [exact hPC (Or.inl h); exact hQC (Or.inr h)]
    have hPR : P ≠ R := fun h ↦ hsh.2 (by rw [h])
    have hRQ : R ≠ Q := fun h ↦ hsh.1 (by rw [← h])
    exact (step hPC hRC hPR (Or.inl rfl)).trans (step hRC hQC hRQ (Or.inr rfl))
  by_cases hqP : Q.point ∈ P.hyperplane
  · let R : PointHyperplaneFlag n F := ⟨Q.point, P.hyperplane, P.isHyperplane, hqP⟩
    have hRC : R ∈ C := by rintro (h | h) <;> [exact hQC (Or.inl h); exact hPC (Or.inr h)]
    have hPR : P ≠ R := fun h ↦ hsh.1 (by rw [h])
    have hRQ : R ≠ Q := fun h ↦ hsh.2 (by rw [← h])
    exact (step hPC hRC hPR (Or.inr rfl)).trans (step hRC hQC hRQ (Or.inl rfl))
  by_cases haJ : a ∉ Projectivization.joinLine P.point Q.point
  · exact hbridge hPC hQC hsh.1 hsh.2 haJ
  rw [not_not] at haJ
  have hKA : P.hyperplane ≠ A := fun h ↦ hPC (Or.inl (h ▸ P.incident))
  have hfinKA := finrank_inf_of_isProjHyperplane_ne P.isHyperplane hA hKA
  have hpos : 0 < Module.finrank F (P.hyperplane ⊓ A).submodule := by omega
  obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := (P.hyperplane ⊓ A).submodule)
    (fun hb ↦ by rw [hb, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos)
  rw [Projectivization.Subspace.submodule_inf] at hw_mem
  have hvP : P.point.rep ∈ P.hyperplane.submodule :=
    (Projectivization.Subspace.mem_submodule_iff _ P.point.rep_ne_zero).mpr
      (P.point.mk_rep.symm ▸ P.incident)
  have hvnotA : P.point.rep ∉ A.submodule := fun hmem ↦ hPC <| Or.inl <|
    P.point.mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff A P.point.rep_ne_zero).mp hmem
  obtain ⟨hv0, hvw0, hp0', _, hp'notA⟩ := add_mem_notMem_iff hvnotA hw_mem.2 hw0
  simp only [Projectivization.Subspace.submodule.symm_apply_apply] at hp'notA
  let p' := Projectivization.mk F (P.point.rep + w) hvw0
  have hp'K : p' ∈ P.hyperplane :=
    (Projectivization.Subspace.mem_submodule_iff P.hyperplane hvw0).mp
      (P.hyperplane.submodule.add_mem hvP hw_mem.1)
  have hp'ne : p' ≠ P.point := by
    have h0eq : Projectivization.mk F P.point.rep hv0 = P.point :=
      ((Projectivization.mk_eq_mk_iff' F _ _ hv0 P.point.rep_ne_zero).mpr ⟨1, one_smul _ _⟩).trans
        P.point.mk_rep
    exact h0eq ▸ hp0'.symm
  let R' : PointHyperplaneFlag n F := ⟨p', P.hyperplane, P.isHyperplane, hp'K⟩
  have hR'C : R' ∈ C := by rintro (h | h) <;> [exact hp'notA h; exact hPC (Or.inr h)]
  have hp'q : p' ≠ Q.point := fun h ↦ hqP (h ▸ hp'K)
  have haJ' : a ∉ Projectivization.joinLine p' Q.point := by
    intro ha'; have haq : a ≠ Q.point := fun h ↦ hQC (Or.inr (h ▸ Q.incident))
    have hJ1 := joinLine_eq_of_finrank_eq_two
      (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hsh.1) haJ
      (Projectivization.mem_joinLine_right _ _) haq
    have hJ2 := joinLine_eq_of_finrank_eq_two
      (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hp'q) ha'
      (Projectivization.mem_joinLine_right _ _) haq
    have hJ3 := (joinLine_eq_of_finrank_eq_two
      (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr haq)
      (hJ1 ▸ Projectivization.mem_joinLine_left _ _)
      (hJ2 ▸ Projectivization.mem_joinLine_left _ _) hp'ne.symm).symm
    exact hPC (Or.inr ((Projectivization.joinLine_le_iff.mpr ⟨P.incident, hp'K⟩)
      (hJ3.symm ▸ Projectivization.mem_joinLine_left _ _)))
  have hPR' : P ≠ R' := fun h ↦ hp'ne (congrArg PointHyperplaneFlag.point h : P.point = p').symm
  exact (step hPC hR'C hPR' (Or.inr rfl)).trans (hbridge hR'C hQC hp'q hsh.2 haJ')

theorem isMaximalSubspace_quasiSingularHyperplane (hn : 2 ≤ n)
    (a : ℙ F (StdVec n F)) {A : Projectivization.Subspace F (StdVec n F)}
    (hA : IsProjHyperplane A) :
    (lieFlagGeometry n hn F).IsMaximalSubspace (quasiSingularHyperplane a A) :=
  (lieFlagGeometry n hn F).isMaximalSubspace_of_isGeometricHyperplane_of_compl_connected
    (isGeometricHyperplane_quasiSingularHyperplane hn a hA)
    (compl_connected_quasiSingularHyperplane hn a hA)

theorem connected_quasiSingularHyperplane (hn : 2 ≤ n)
    (a : ℙ F (StdVec n F)) {A : Projectivization.Subspace F (StdVec n F)}
    (hA : IsProjHyperplane A) :
    ∀ x y : quasiSingularHyperplane a A,
      Relation.ReflTransGen
        (fun u v : quasiSingularHyperplane a A ↦
          (lieFlagGeometry n hn F).collinearGraph.Adj u.1 v.1) x y := by
  let S := quasiSingularHyperplane a A
  let rel : S → S → Prop := fun u v ↦ (lieFlagGeometry n hn F).collinearGraph.Adj u.1 v.1
  have rel_symm : ∀ {x y : S}, Relation.ReflTransGen rel x y → Relation.ReflTransGen rel y x := by
    intro x y h; induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih => exact (Relation.ReflTransGen.single (r := rel) huv.symm).trans ih
  have step : ∀ {x y : S}, x ≠ y → (x.1.point = y.1.point ∨ x.1.hyperplane = y.1.hyperplane) →
      Relation.ReflTransGen rel x y := fun hne hsh ↦
    Relation.ReflTransGen.single ((lieFlagGeometry_collinearGraph_adj hn).mpr
      ⟨Subtype.coe_ne_coe.mpr hne, hsh⟩)
  obtain ⟨r, _, hrA, _, _⟩ := exists_points_in_hyperplane hn hA
  let R_A : S := ⟨⟨r, A, hA, hrA⟩, Or.inl hrA⟩
  obtain ⟨H_ar, hHar, hrH, haH⟩ :
      ∃ H : Projectivization.Subspace F (StdVec n F), IsProjHyperplane H ∧ r ∈ H ∧ a ∈ H := by
    by_cases har : r = a
    · subst har; obtain ⟨H, _, hH, _, _, ha, _⟩ := exists_hyperplanes_through_point hn r
      exact ⟨H, hH, ha, ha⟩
    · have hJfin : Module.finrank F (Projectivization.joinLine r a).dualAnnihilator.submodule =
          n - 1 := by
        have h := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator
          (Projectivization.joinLine r a)
        rw [Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr har, finrank_stdVec] at h
        omega
      have hpos :
          0 < Module.finrank F (Projectivization.joinLine r a).dualAnnihilator.submodule := by
        omega
      obtain ⟨φ, hφ_mem, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := (Projectivization.joinLine r a).dualAnnihilator.submodule)
        (fun hb ↦ by rw [hb, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos)
      let ξ := Projectivization.mk F φ hφ0
      have hJM : Projectivization.joinLine r a ≤ hyperplaneOfDualPoint ξ := by
        rw [← Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
          dualAnnihilator_hyperplaneOfDualPoint, Projectivization.Subspace.span_le_subspace_iff,
          Set.singleton_subset_iff]
        exact (Projectivization.Subspace.mem_submodule_iff _ hφ0).mp hφ_mem
      exact ⟨hyperplaneOfDualPoint ξ, isProjHyperplane_hyperplaneOfDualPoint ξ,
        hJM (Projectivization.mem_joinLine_left _ _), hJM (Projectivization.mem_joinLine_right _ _)⟩
  let M_mid : S := ⟨⟨r, H_ar, hHar, hrH⟩, Or.inl hrA⟩
  let R_a : S := ⟨⟨a, H_ar, hHar, haH⟩, Or.inr haH⟩
  have hMid : Relation.ReflTransGen rel R_A M_mid := by
    by_cases h : R_A = M_mid <;> [rw [h]; exact step h (Or.inl rfl)]
  have hMid2 : Relation.ReflTransGen rel M_mid R_a := by
    by_cases h : M_mid = R_a <;> [rw [h]; exact step h (Or.inr rfl)]
  have hRa_A := hMid.trans hMid2
  have to_R_A : ∀ x : S, Relation.ReflTransGen rel x R_A := by
    intro x
    rcases x.2 with hxA | hxa
    · let X₁ : S := ⟨⟨x.1.point, A, hA, hxA⟩, Or.inl hxA⟩
      have h1 : Relation.ReflTransGen rel x X₁ := by
        by_cases h : x = X₁ <;> [rw [h]; exact step h (Or.inl rfl)]
      have h2 : Relation.ReflTransGen rel X₁ R_A := by
        by_cases h : X₁ = R_A <;> [rw [h]; exact step h (Or.inr rfl)]
      exact h1.trans h2
    · let X₁ : S := ⟨⟨a, x.1.hyperplane, x.1.isHyperplane, hxa⟩, Or.inr hxa⟩
      have h1 : Relation.ReflTransGen rel x X₁ := by
        by_cases h : x = X₁ <;> [rw [h]; exact step h (Or.inr rfl)]
      have h2 : Relation.ReflTransGen rel X₁ R_a := by
        by_cases h : X₁ = R_a <;> [rw [h]; exact step h (Or.inl rfl)]
      exact (h1.trans h2).trans (rel_symm hRa_A)
  intro x y; exact (to_R_A x).trans (rel_symm (to_R_A y))

end QuasiSingularHyperplanes

end Papers.arxiv_2306_17079
