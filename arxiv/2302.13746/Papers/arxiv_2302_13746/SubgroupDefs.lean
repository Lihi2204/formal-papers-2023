module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynal Pashaei, Necat Gorentas, Roghayeh
   Abdi, "Topologized standard construction and locally quasinormal subgroups",
   arXiv:2302.13746, https://arxiv.org/abs/2302.13746. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.SubgroupQuotient
public import TauCeti.Topology.Homotopy.Path
import Mathlib.Tactic.Group
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Topologized Standard Construction and Locally Quasinormal Subgroups: Subgroup Lattices and
Coverings

This module is the first part of the foundational definitions for Zeynal Pashaei, Necat Gorentas,
and Roghayeh Abdi,
*"Topologized standard construction and locally quasinormal subgroups"* (`arXiv:2302.13746`),
under standard Lean axioms. It formalizes the path-concatenation algebra in `FundamentalGroup`,
open-loop, path-loop, Spanier, path-Spanier, and small-loop subgroups, and the standard
construction `X̃_H` with its whisker and lasso topologies.

## Multiplication-order convention

In Mathlib, `FundamentalGroup X x₀` is `CategoryTheory.End (FundamentalGroupoid.mk x₀)`, whose
multiplication reverses path concatenation:
`FundamentalGroup.fromPath ⟦u.trans v⟧ =
  FundamentalGroup.fromPath ⟦v⟧ * FundamentalGroup.fromPath ⟦u⟧`.
Accordingly, where the source paper writes left cosets `H [β]` or set products `H i_# π₁(U, x₀)`
in path-concatenation order, the corresponding group-theoretic expressions in
`FundamentalGroup X x₀` appear with reversed factor order (`[α * β⁻¹] ∈ H`,
`openLoopSubgroup U hx₀ * H`, and left translates `g • H`). Basepoint change along
`γ : Path x₀ x₁` via `FundamentalGroup.basepointChangeSubgroup γ H` sends `[h]` to `[γ⁻¹ * h * γ]`,
matching `H_γ = [γ̄ H γ]`, while subgroup commutation `H * K = K * H` is symmetric.

## Main declarations

* `Papers.arxiv_2302_13746.fromPath_refl`, `fromPath_mk_refl`, `fromPath_trans`,
  `fromPath_mk_trans`, `fromPath_symm`, `fromPath_mk_symm`: path-concatenation algebra lemmas for
  `FundamentalGroup.fromPath` under Mathlib's reverse composition convention.
* `Papers.arxiv_2302_13746.openLoopSubgroup`, `pathLoopSubgroup`, `spanierSubgroup`,
  `pathSpanierSubgroup`, `spanierGroup`, `smallLoopGroup`: open-loop, path-loop, Spanier,
  path-Spanier, Spanier intersection, and small-loop subgroups of `π₁(X, x₀)`, together with
  `smallLoopGroup_le_spanierGroup`.
* `Papers.arxiv_2302_13746.mkBasedQuotient`, `mkQuotient`, `whiskerBasicOpen`, `whiskerTopology`,
  `lassoBasicOpen`, `lassoTopology`, `whiskerTopology_le_lassoTopology`: the standard construction
  `X̃_H` on `TauCeti.UniversalCover.SubgroupQuotient x₀ H` and its whisker and lasso topologies.

## Source correspondence

* Section 2 preliminaries (`main.tex` lines 239–278): `openLoopSubgroup`, `pathLoopSubgroup`,
  `spanierSubgroup`, `whiskerTopology` (Definition 2.2), `lassoTopology` (Definition 2.3),
  `pathSpanierSubgroup`.
* Section 3 (`main.tex` line 451): `spanierGroup`, `smallLoopGroup`, and
  `smallLoopGroup_le_spanierGroup`.
-/

@[expose] public section
noncomputable section

open scoped Pointwise unitInterval
open Set Filter Topology TauCeti

namespace Papers.arxiv_2302_13746

/-! ### Path-concatenation algebra in `FundamentalGroup` -/

theorem fromPath_refl {X : Type*} [TopologicalSpace X] (x : X) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl x) = 1 :=
  rfl

theorem fromPath_mk_refl {X : Type*} [TopologicalSpace X] (x : X) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) = 1 := by
  rw [Path.Homotopic.Quotient.mk_refl, fromPath_refl]

theorem fromPath_trans {X : Type*} [TopologicalSpace X] {x : X}
    (p q : Path.Homotopic.Quotient x x) :
    FundamentalGroup.fromPath (p.trans q) =
      FundamentalGroup.fromPath q * FundamentalGroup.fromPath p :=
  rfl

theorem fromPath_mk_trans {X : Type*} [TopologicalSpace X] {x : X}
    (γ δ : Path x x) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans δ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  rw [Path.Homotopic.Quotient.mk_trans, fromPath_trans]

theorem fromPath_symm {X : Type*} [TopologicalSpace X] {x : X}
    (p : Path.Homotopic.Quotient x x) :
    FundamentalGroup.fromPath p.symm = (FundamentalGroup.fromPath p)⁻¹ :=
  rfl

theorem fromPath_mk_symm {X : Type*} [TopologicalSpace X] {x : X}
    (γ : Path x x) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ := by
  rw [Path.Homotopic.Quotient.mk_symm, fromPath_symm]

theorem mulEquivOfPath_fromPath {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (α : Path x₀ x₁) (γ : Path x₀ x₀) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath α
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((α.symm.trans γ).trans α)) := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

theorem mulEquivOfPath_symm_fromPath {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (α : Path x₀ x₁) (γ : Path x₁ x₁) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((α.trans γ).trans α.symm)) := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

theorem mulEquivOfPath_eq_of_homotopic {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {α β : Path x₀ x₁} (h : α.Homotopic β) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath α =
      FundamentalGroup.fundamentalGroupMulEquivOfPath β := by
  ext g
  simp only [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
    Path.Homotopic.Quotient.eq.mpr h]

theorem basepointChangeSubgroup_refl {X : Type*} [TopologicalSpace X] {x : X}
    (H : Subgroup (FundamentalGroup X x)) :
    FundamentalGroup.basepointChangeSubgroup (Path.refl x) H = H := by
  ext g
  simp

theorem basepointChangeSubgroup_trans {X : Type*} [TopologicalSpace X] {x₀ x₁ x₂ : X}
    (α : Path x₀ x₁) (β : Path x₁ x₂) (H : Subgroup (FundamentalGroup X x₀)) :
    FundamentalGroup.basepointChangeSubgroup (α.trans β) H =
      FundamentalGroup.basepointChangeSubgroup β
        (FundamentalGroup.basepointChangeSubgroup α H) := by
  ext g
  simp

theorem basepointChangeSubgroup_symm_apply {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (α : Path x₀ x₁) (H : Subgroup (FundamentalGroup X x₀)) :
    FundamentalGroup.basepointChangeSubgroup α.symm
        (FundamentalGroup.basepointChangeSubgroup α H) = H := by
  ext g
  simp only [FundamentalGroup.mem_basepointChangeSubgroup_iff,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm, MulEquiv.symm_symm]
  rw [MulEquiv.symm_apply_apply]

theorem basepointChangeSubgroup_apply_symm {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (α : Path x₀ x₁) (H : Subgroup (FundamentalGroup X x₁)) :
    FundamentalGroup.basepointChangeSubgroup α
        (FundamentalGroup.basepointChangeSubgroup α.symm H) = H := by
  ext g
  simp only [FundamentalGroup.mem_basepointChangeSubgroup_iff,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm, MulEquiv.symm_symm]
  rw [MulEquiv.apply_symm_apply]

theorem basepointChangeSubgroup_eq_of_homotopic {X : Type*} [TopologicalSpace X]
    {x₀ x₁ : X} {α β : Path x₀ x₁} (h : α.Homotopic β)
    (H : Subgroup (FundamentalGroup X x₀)) :
    FundamentalGroup.basepointChangeSubgroup α H =
      FundamentalGroup.basepointChangeSubgroup β H := by
  ext g
  simp [mulEquivOfPath_eq_of_homotopic h]

/-! ### Section 1: Open-loop, path-loop, Spanier, path-Spanier, and small-loop subgroups -/

/-- The subgroup `i_# π₁(U, x) ≤ π₁(X, x)` of homotopy classes of loops based at `x` having a
representative entirely contained in `U`. -/
def openLoopSubgroup {X : Type*} [TopologicalSpace X] (U : Set X) {x : X} (hx : x ∈ U) :
    Subgroup (FundamentalGroup X x) :=
  (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x, hx⟩).range

/-- Unfolding lemma for `openLoopSubgroup`. -/
theorem openLoopSubgroup_def {X : Type*} [TopologicalSpace X] (U : Set X) {x : X} (hx : x ∈ U) :
    openLoopSubgroup U hx =
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x, hx⟩).range :=
  rfl

/-- An element of `π₁(X, x)` lies in `openLoopSubgroup U hx` if and only if it is represented by
a loop at `x` whose image lies in `U`. -/
theorem mem_openLoopSubgroup_iff {X : Type*} [TopologicalSpace X] {U : Set X} {x : X}
    {hx : x ∈ U} {g : FundamentalGroup X x} :
    g ∈ openLoopSubgroup U hx ↔
      ∃ γ : Path x x, (∀ t, γ t ∈ U) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g := by
  rw [openLoopSubgroup_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨γ₀, hγ₀⟩ := Quotient.exists_rep k.toPath
    refine ⟨γ₀.map continuous_subtype_val, fun t ↦ (γ₀ t).2, ?_⟩
    have hk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀) = k :=
      congrArg CategoryTheory.End.of hγ₀
    rw [← hk, TauCeti.FundamentalGroup.map_fromPath]
  · rintro ⟨γ, hγ, rfl⟩
    let γU : Path (⟨x, hx⟩ : U) ⟨x, hx⟩ := Path.codRestrict γ hγ
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γU), ?_⟩
    rw [TauCeti.FundamentalGroup.map_fromPath]
    simp [γU]

/-- A loop at `x` staying inside `U` defines an element of `openLoopSubgroup U hx`. -/
theorem fromPath_mem_openLoopSubgroup {X : Type*} [TopologicalSpace X] {U : Set X} {x : X}
    (hx : x ∈ U) {γ : Path x x} (hγ : ∀ t, γ t ∈ U) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ openLoopSubgroup U hx :=
  mem_openLoopSubgroup_iff.mpr ⟨γ, hγ, rfl⟩

/-- Monotonicity of `openLoopSubgroup` in the ambient subset `U`. -/
theorem openLoopSubgroup_mono {X : Type*} [TopologicalSpace X] {U V : Set X} (hUV : U ⊆ V)
    {x : X} (hxU : x ∈ U) (hxV : x ∈ V := hUV hxU) :
    openLoopSubgroup U hxU ≤ openLoopSubgroup V hxV := by
  intro g hg
  obtain ⟨γ, hγ, rfl⟩ := mem_openLoopSubgroup_iff.mp hg
  exact fromPath_mem_openLoopSubgroup hxV fun t ↦ hUV (hγ t)

/-- The path-conjugate open-loop subgroup `π(α, V) = (i_# π₁(V, x))_{ᾱ} ≤ π₁(X, x₀)` generated by
lassos `α * γ * ᾱ` with `γ` a loop in `V` at `x`. -/
def pathLoopSubgroup {X : Type*} [TopologicalSpace X] {x₀ x : X} (α : Path x₀ x) (V : Set X)
    (hx : x ∈ V) : Subgroup (FundamentalGroup X x₀) :=
  FundamentalGroup.basepointChangeSubgroup α.symm (openLoopSubgroup V hx)

/-- Unfolding lemma for `pathLoopSubgroup`. -/
theorem pathLoopSubgroup_def {X : Type*} [TopologicalSpace X] {x₀ x : X} (α : Path x₀ x)
    (V : Set X) (hx : x ∈ V) :
    pathLoopSubgroup α V hx =
      FundamentalGroup.basepointChangeSubgroup α.symm (openLoopSubgroup V hx) :=
  rfl

/-- An element of `π₁(X, x₀)` lies in `pathLoopSubgroup α V hx` if and only if it is represented by
`α * γ * ᾱ` for a loop `γ` at `x` in `V`. -/
theorem mem_pathLoopSubgroup_iff {X : Type*} [TopologicalSpace X] {x₀ x : X} {α : Path x₀ x}
    {V : Set X} {hx : x ∈ V} {g : FundamentalGroup X x₀} :
    g ∈ pathLoopSubgroup α V hx ↔
      ∃ γ : Path x x, (∀ t, γ t ∈ V) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((α.trans γ).trans α.symm)) = g := by
  rw [pathLoopSubgroup_def, FundamentalGroup.mem_basepointChangeSubgroup]
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_openLoopSubgroup_iff.mp hh
    refine ⟨γ, hγ, ?_⟩
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm, mulEquivOfPath_symm_fromPath]
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ),
      fromPath_mem_openLoopSubgroup hx hγ, ?_⟩
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm, mulEquivOfPath_symm_fromPath]

/-- At the constant path, `pathLoopSubgroup` reduces to `openLoopSubgroup`. -/
@[simp]
theorem pathLoopSubgroup_refl {X : Type*} [TopologicalSpace X] {x : X} (V : Set X) (hx : x ∈ V) :
    pathLoopSubgroup (Path.refl x) V hx = openLoopSubgroup V hx := by
  rw [pathLoopSubgroup_def, Path.refl_symm, basepointChangeSubgroup_refl]

/-- Monotonicity of `pathLoopSubgroup` in the neighborhood `V`. -/
theorem pathLoopSubgroup_mono {X : Type*} [TopologicalSpace X] {x₀ x : X} (α : Path x₀ x)
    {U V : Set X} (hUV : U ⊆ V) (hxU : x ∈ U) (hxV : x ∈ V := hUV hxU) :
    pathLoopSubgroup α U hxU ≤ pathLoopSubgroup α V hxV :=
  FundamentalGroup.basepointChangeSubgroup_mono α.symm (openLoopSubgroup_mono hUV hxU hxV)

/-- Basepoint change along `α` strips the initial prefix `α` from `pathLoopSubgroup (α.trans δ)`. -/
theorem basepointChangeSubgroup_pathLoopSubgroup {X : Type*} [TopologicalSpace X] {x₀ x y : X}
    (α : Path x₀ x) (δ : Path x y) (V : Set X) (hy : y ∈ V) :
    FundamentalGroup.basepointChangeSubgroup α (pathLoopSubgroup (α.trans δ) V hy) =
      pathLoopSubgroup δ V hy := by
  rw [pathLoopSubgroup_def, Path.trans_symm, basepointChangeSubgroup_trans,
    basepointChangeSubgroup_apply_symm, pathLoopSubgroup_def]

/-- Basepoint change along `α.symm` prepends `α` to `pathLoopSubgroup δ V hy`. -/
theorem basepointChangeSubgroup_symm_pathLoopSubgroup {X : Type*} [TopologicalSpace X] {x₀ x y : X}
    (α : Path x₀ x) (δ : Path x y) (V : Set X) (hy : y ∈ V) :
    FundamentalGroup.basepointChangeSubgroup α.symm (pathLoopSubgroup δ V hy) =
      pathLoopSubgroup (α.trans δ) V hy := by
  rw [pathLoopSubgroup_def, pathLoopSubgroup_def, Path.trans_symm, basepointChangeSubgroup_trans]

/-- Invariance of `pathLoopSubgroup` under endpoint-preserving homotopy of the stem path. -/
theorem pathLoopSubgroup_eq_of_homotopic {X : Type*} [TopologicalSpace X] {x₀ x : X}
    {α β : Path x₀ x} (h : α.Homotopic β) (V : Set X) (hx : x ∈ V) :
    pathLoopSubgroup α V hx = pathLoopSubgroup β V hx := by
  rw [pathLoopSubgroup_def, pathLoopSubgroup_def]
  exact basepointChangeSubgroup_eq_of_homotopic h.symm₂ (openLoopSubgroup V hx)

/-- Predicate stating that a family `𝒰` of subsets of `X` is an open cover of `X`. -/
def IsOpenCover {X : Type*} [TopologicalSpace X] (𝒰 : Set (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ

/-- Unfolding equivalence for `IsOpenCover`. -/
@[simp, grind =]
theorem isOpenCover_iff {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)} :
    IsOpenCover 𝒰 ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ :=
  Iff.rfl

/-- The Spanier subgroup `π(𝒰, x₀) ≤ π₁(X, x₀)` with respect to a family `𝒰` of subsets of `X`,
generated by all path-loop subgroups `π(α, U)` for `U ∈ 𝒰` and paths `α` from `x₀` into `U`. -/
def spanierSubgroup {X : Type*} [TopologicalSpace X] (𝒰 : Set (Set X)) (x₀ : X) :
    Subgroup (FundamentalGroup X x₀) :=
  ⨆ (U : Set X) (_ : U ∈ 𝒰) (x : X) (hx : x ∈ U) (α : Path x₀ x), pathLoopSubgroup α U hx

/-- Unfolding lemma for `spanierSubgroup`. -/
theorem spanierSubgroup_def {X : Type*} [TopologicalSpace X] (𝒰 : Set (Set X)) (x₀ : X) :
    spanierSubgroup 𝒰 x₀ =
      ⨆ (U : Set X) (_ : U ∈ 𝒰) (x : X) (hx : x ∈ U) (α : Path x₀ x), pathLoopSubgroup α U hx :=
  rfl

/-- Every `pathLoopSubgroup α U hx` with `U ∈ 𝒰` lies in `spanierSubgroup 𝒰 x₀`. -/
theorem pathLoopSubgroup_le_spanierSubgroup {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)}
    {U : Set X} (hU : U ∈ 𝒰) {x₀ x : X} (α : Path x₀ x) (hx : x ∈ U) :
    pathLoopSubgroup α U hx ≤ spanierSubgroup 𝒰 x₀ := by
  rw [spanierSubgroup_def]
  exact le_iSup_of_le U (le_iSup_of_le hU (le_iSup_of_le x
    (le_iSup_of_le hx (le_iSup (fun β : Path x₀ x ↦ pathLoopSubgroup β U hx) α))))

/-- Universal property of `spanierSubgroup 𝒰 x₀` as a supremum of `pathLoopSubgroup`s. -/
theorem spanierSubgroup_le_iff {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)} {x₀ : X}
    {K : Subgroup (FundamentalGroup X x₀)} :
    spanierSubgroup 𝒰 x₀ ≤ K ↔
      ∀ (U : Set X), U ∈ 𝒰 → ∀ (x : X) (hx : x ∈ U) (α : Path x₀ x),
        pathLoopSubgroup α U hx ≤ K := by
  simp [spanierSubgroup_def]

private theorem closure_induction_of_inv_closed {G : Type*} [Group G] {S : Set G}
    (hinv : ∀ g ∈ S, g⁻¹ ∈ S) {P : G → Prop}
    (hgen : ∀ g ∈ S, P g) (hone : P 1) (hmul : ∀ {g₁ g₂}, P g₁ → P g₂ → P (g₁ * g₂))
    {g : G} (hg : g ∈ Subgroup.closure S) : P g := by
  let M : Submonoid G := Submonoid.closure S
  have hM_inv : ∀ k ∈ M, k⁻¹ ∈ M := by
    intro k hk
    exact Submonoid.closure_induction (motive := fun y _ ↦ y⁻¹ ∈ M)
      (fun y hy ↦ Submonoid.subset_closure (hinv y hy))
      (by simp)
      (fun a b _ _ ha hb ↦ by rw [mul_inv_rev]; exact M.mul_mem hb ha) hk
  let K : Subgroup G := { M with inv_mem' := fun {k} hk ↦ hM_inv k hk }
  have hle : Subgroup.closure S ≤ K := (Subgroup.closure_le K).mpr Submonoid.subset_closure
  exact Submonoid.closure_induction (motive := fun k _ ↦ P k)
    (fun k hk ↦ hgen k hk) hone (fun _ _ _ _ ha hb ↦ hmul ha hb) (hle hg)

/-- Induction principle for elements of `spanierSubgroup 𝒰 x₀`: since each generator subgroup
`pathLoopSubgroup α U hx` is already closed under inverses, it suffices to check generators, `1`,
and multiplication. -/
theorem spanierSubgroup_induction {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)} {x₀ : X}
    {P : FundamentalGroup X x₀ → Prop}
    (hgen : ∀ (U : Set X), U ∈ 𝒰 → ∀ (x : X) (hx : x ∈ U) (α : Path x₀ x)
      {g : FundamentalGroup X x₀}, g ∈ pathLoopSubgroup α U hx → P g)
    (hone : P 1)
    (hmul : ∀ {g₁ g₂}, P g₁ → P g₂ → P (g₁ * g₂))
    {g : FundamentalGroup X x₀} (hg : g ∈ spanierSubgroup 𝒰 x₀) : P g := by
  let S : Set (FundamentalGroup X x₀) :=
    ⋃ (U : Set X) (_ : U ∈ 𝒰) (x : X) (hx : x ∈ U) (α : Path x₀ x),
      (pathLoopSubgroup α U hx : Set (FundamentalGroup X x₀))
  have hle : spanierSubgroup 𝒰 x₀ ≤ Subgroup.closure S := by
    rw [spanierSubgroup_le_iff]
    intro U hU x hx α k hk
    exact Subgroup.subset_closure (by simp only [S, mem_iUnion]; exact ⟨U, hU, x, hx, α, hk⟩)
  refine closure_induction_of_inv_closed ?_ ?_ hone hmul (hle hg)
  · intro k hk
    simp only [S, mem_iUnion, SetLike.mem_coe] at hk ⊢
    obtain ⟨U, hU, x, hx, α, hk⟩ := hk
    exact ⟨U, hU, x, hx, α, (pathLoopSubgroup α U hx).inv_mem hk⟩
  · intro k hk
    simp only [S, mem_iUnion, SetLike.mem_coe] at hk
    obtain ⟨U, hU, x, hx, α, hk⟩ := hk
    exact hgen U hU x hx α hk

/-- Changing basepoint along `α : Path x₀ x` carries `spanierSubgroup 𝒰 x₀` onto
`spanierSubgroup 𝒰 x`. -/
@[simp]
theorem basepointChangeSubgroup_spanierSubgroup {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) {x₀ x : X} (α : Path x₀ x) :
    FundamentalGroup.basepointChangeSubgroup α (spanierSubgroup 𝒰 x₀) = spanierSubgroup 𝒰 x := by
  have hsub : ∀ {y₀ y₁ : X} (γ : Path y₀ y₁),
      FundamentalGroup.basepointChangeSubgroup γ (spanierSubgroup 𝒰 y₀) ≤ spanierSubgroup 𝒰 y₁ := by
    intro y₀ y₁ γ
    rw [FundamentalGroup.basepointChangeSubgroup_le_iff, spanierSubgroup_le_iff]
    intro U hU z hz β k hk
    rw [Subgroup.mem_comap]
    change FundamentalGroup.fundamentalGroupMulEquivOfPath γ k ∈ spanierSubgroup 𝒰 y₁
    have hmem : FundamentalGroup.fundamentalGroupMulEquivOfPath γ k ∈
        FundamentalGroup.basepointChangeSubgroup γ (pathLoopSubgroup β U hz) :=
      (FundamentalGroup.mem_basepointChangeSubgroup γ _ _).mpr ⟨k, hk, rfl⟩
    have htrans : FundamentalGroup.basepointChangeSubgroup γ (pathLoopSubgroup β U hz) =
        pathLoopSubgroup (γ.symm.trans β) U hz := by
      rw [pathLoopSubgroup_def, pathLoopSubgroup_def, Path.trans_symm,
        basepointChangeSubgroup_trans]
      exact basepointChangeSubgroup_eq_of_homotopic
        ((Path.symm_symm γ).symm ▸ Path.Homotopic.refl γ) _
    rw [htrans] at hmem
    exact pathLoopSubgroup_le_spanierSubgroup hU (γ.symm.trans β) hz hmem
  apply le_antisymm (hsub α)
  calc
    spanierSubgroup 𝒰 x =
        FundamentalGroup.basepointChangeSubgroup α
          (FundamentalGroup.basepointChangeSubgroup α.symm (spanierSubgroup 𝒰 x)) :=
      (basepointChangeSubgroup_apply_symm α _).symm
    _ ≤ FundamentalGroup.basepointChangeSubgroup α (spanierSubgroup 𝒰 x₀) :=
      FundamentalGroup.basepointChangeSubgroup_mono α (hsub α.symm)

/-- Predicate stating that `V : BasedPath x₀ → Set X` assigns to each based path `α` an open
neighborhood `V α` of its endpoint `α(1)`. -/
def IsPathOpenCover {X : Type*} [TopologicalSpace X] {x₀ : X} (V : BasedPath x₀ → Set X) : Prop :=
  ∀ α : BasedPath x₀, IsOpen (V α) ∧ BasedPath.endpoint α ∈ V α

/-- Unfolding equivalence for `IsPathOpenCover`. -/
@[simp, grind =]
theorem isPathOpenCover_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {V : BasedPath x₀ → Set X} :
    IsPathOpenCover V ↔ ∀ α : BasedPath x₀, IsOpen (V α) ∧ BasedPath.endpoint α ∈ V α :=
  Iff.rfl

/-- The path-Spanier subgroup `π̃(V, x₀) ≤ π₁(X, x₀)` generated by `π(α, V_α)` across all based
paths `α` out of `x₀` whose endpoint lies in `V α`. -/
def pathSpanierSubgroup {X : Type*} [TopologicalSpace X] {x₀ : X} (V : BasedPath x₀ → Set X) :
    Subgroup (FundamentalGroup X x₀) :=
  ⨆ (α : BasedPath x₀) (hx : BasedPath.endpoint α ∈ V α), pathLoopSubgroup α.toPath (V α) hx

/-- Unfolding lemma for `pathSpanierSubgroup`. -/
theorem pathSpanierSubgroup_def {X : Type*} [TopologicalSpace X] {x₀ : X}
    (V : BasedPath x₀ → Set X) :
    pathSpanierSubgroup V =
      ⨆ (α : BasedPath x₀) (hx : BasedPath.endpoint α ∈ V α), pathLoopSubgroup α.toPath (V α) hx :=
  rfl

/-- Every generator subgroup `pathLoopSubgroup α.toPath (V α) hx` lies in
`pathSpanierSubgroup V`. -/
theorem pathLoopSubgroup_le_pathSpanierSubgroup {X : Type*} [TopologicalSpace X] {x₀ : X}
    {V : BasedPath x₀ → Set X} (α : BasedPath x₀) (hx : BasedPath.endpoint α ∈ V α) :
    pathLoopSubgroup α.toPath (V α) hx ≤ pathSpanierSubgroup V := by
  rw [pathSpanierSubgroup_def]
  exact le_iSup_of_le α (le_iSup (fun h : BasedPath.endpoint α ∈ V α ↦
    pathLoopSubgroup α.toPath (V α) h) hx)

/-- Universal property of `pathSpanierSubgroup V` as a supremum of `pathLoopSubgroup`s. -/
theorem pathSpanierSubgroup_le_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {V : BasedPath x₀ → Set X} {K : Subgroup (FundamentalGroup X x₀)} :
    pathSpanierSubgroup V ≤ K ↔
      ∀ (α : BasedPath x₀) (hx : BasedPath.endpoint α ∈ V α),
        pathLoopSubgroup α.toPath (V α) hx ≤ K := by
  simp [pathSpanierSubgroup_def]

/-- Induction principle for elements of `pathSpanierSubgroup V`. -/
theorem pathSpanierSubgroup_induction {X : Type*} [TopologicalSpace X] {x₀ : X}
    {V : BasedPath x₀ → Set X} {P : FundamentalGroup X x₀ → Prop}
    (hgen : ∀ (α : BasedPath x₀) (hx : BasedPath.endpoint α ∈ V α)
      {g : FundamentalGroup X x₀}, g ∈ pathLoopSubgroup α.toPath (V α) hx → P g)
    (hone : P 1)
    (hmul : ∀ {g₁ g₂}, P g₁ → P g₂ → P (g₁ * g₂))
    {g : FundamentalGroup X x₀} (hg : g ∈ pathSpanierSubgroup V) : P g := by
  let S : Set (FundamentalGroup X x₀) :=
    ⋃ (α : BasedPath x₀) (hx : BasedPath.endpoint α ∈ V α),
      (pathLoopSubgroup α.toPath (V α) hx : Set (FundamentalGroup X x₀))
  have hle : pathSpanierSubgroup V ≤ Subgroup.closure S := by
    rw [pathSpanierSubgroup_le_iff]
    intro α hx k hk
    exact Subgroup.subset_closure (by simp only [S, mem_iUnion]; exact ⟨α, hx, hk⟩)
  refine closure_induction_of_inv_closed ?_ ?_ hone hmul (hle hg)
  · intro k hk
    simp only [S, mem_iUnion, SetLike.mem_coe] at hk ⊢
    obtain ⟨α, hx, hk⟩ := hk
    exact ⟨α, hx, (pathLoopSubgroup α.toPath (V α) hx).inv_mem hk⟩
  · intro k hk
    simp only [S, mem_iUnion, SetLike.mem_coe] at hk
    obtain ⟨α, hx, hk⟩ := hk
    exact hgen α hx hk

/-- The Spanier group `π₁^{sp}(X, x₀) ≤ π₁(X, x₀)`, defined as the intersection of the Spanier
subgroups `π(𝒰, x₀)` over all open covers `𝒰` of `X`. -/
def spanierGroup (X : Type*) [TopologicalSpace X] (x₀ : X) :
    Subgroup (FundamentalGroup X x₀) :=
  ⨅ (𝒰 : Set (Set X)) (_ : IsOpenCover 𝒰), spanierSubgroup 𝒰 x₀

/-- Unfolding lemma for `spanierGroup`. -/
theorem spanierGroup_def (X : Type*) [TopologicalSpace X] (x₀ : X) :
    spanierGroup X x₀ = ⨅ (𝒰 : Set (Set X)) (_ : IsOpenCover 𝒰), spanierSubgroup 𝒰 x₀ :=
  rfl

/-- Membership in `spanierGroup X x₀` unfolds to membership in `spanierSubgroup 𝒰 x₀` for every
open cover `𝒰`. -/
@[simp, grind =]
theorem mem_spanierGroup_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {g : FundamentalGroup X x₀} :
    g ∈ spanierGroup X x₀ ↔ ∀ 𝒰 : Set (Set X), IsOpenCover 𝒰 → g ∈ spanierSubgroup 𝒰 x₀ := by
  simp [spanierGroup_def]

/-- The small-loop subgroup `π₁^s(X, x₀) ≤ π₁(X, x₀)`, defined as the intersection of
`openLoopSubgroup U hx₀` over all open neighborhoods `U` of `x₀`. -/
def smallLoopGroup (X : Type*) [TopologicalSpace X] (x₀ : X) :
    Subgroup (FundamentalGroup X x₀) :=
  ⨅ (U : Set X) (_ : IsOpen U) (hx₀ : x₀ ∈ U), openLoopSubgroup U hx₀

/-- Unfolding lemma for `smallLoopGroup`. -/
theorem smallLoopGroup_def (X : Type*) [TopologicalSpace X] (x₀ : X) :
    smallLoopGroup X x₀ = ⨅ (U : Set X) (_ : IsOpen U) (hx₀ : x₀ ∈ U), openLoopSubgroup U hx₀ :=
  rfl

/-- Membership in `smallLoopGroup X x₀` unfolds to having a loop representative inside every open
neighborhood of `x₀`. -/
@[simp, grind =]
theorem mem_smallLoopGroup_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {g : FundamentalGroup X x₀} :
    g ∈ smallLoopGroup X x₀ ↔
      ∀ (U : Set X), IsOpen U → ∀ (hx₀ : x₀ ∈ U), g ∈ openLoopSubgroup U hx₀ := by
  simp [smallLoopGroup_def]

/-- Every small loop lies in the Spanier group: `π₁^s(X, x₀) ≤ π₁^{sp}(X, x₀)`. -/
theorem smallLoopGroup_le_spanierGroup (X : Type*) [TopologicalSpace X] (x₀ : X) :
    smallLoopGroup X x₀ ≤ spanierGroup X x₀ := by
  intro g hg
  rw [mem_spanierGroup_iff]
  intro 𝒰 ⟨hopen, hcov⟩
  have hx₀_mem : x₀ ∈ ⋃₀ 𝒰 := hcov ▸ mem_univ x₀
  obtain ⟨U, hU, hx₀⟩ := mem_sUnion.mp hx₀_mem
  have hgU : g ∈ openLoopSubgroup U hx₀ := mem_smallLoopGroup_iff.mp hg U (hopen U hU) hx₀
  rw [← pathLoopSubgroup_refl U hx₀] at hgU
  exact pathLoopSubgroup_le_spanierSubgroup hU (Path.refl x₀) hx₀ hgU

/-! ### Section 2: Standard construction, whisker topology, and lasso topology -/

/-- The quotient map `BasedPath x₀ → SubgroupQuotient x₀ H` sending a based path `α` to its class
`[α]_H` in the standard construction `X̃_H`. -/
def mkBasedQuotient {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : BasedPath x₀) :
    TauCeti.UniversalCover.SubgroupQuotient x₀ H :=
  TauCeti.UniversalCover.subgroupQuotientMap x₀ H (TauCeti.UniversalCover.ofBasedPath x₀ α)

/-- Unfolding lemma for `mkBasedQuotient`. -/
theorem mkBasedQuotient_def {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : BasedPath x₀) :
    mkBasedQuotient H α =
      TauCeti.UniversalCover.subgroupQuotientMap x₀ H (TauCeti.UniversalCover.ofBasedPath x₀ α) :=
  rfl

/-- The class `[α]_H` of a path `α : Path x₀ x` in the standard construction `X̃_H`. -/
def mkQuotient {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    TauCeti.UniversalCover.SubgroupQuotient x₀ H :=
  mkBasedQuotient H (BasedPath.ofPath α)

/-- Unfolding lemma for `mkQuotient`. -/
theorem mkQuotient_def {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    mkQuotient H α = mkBasedQuotient H (BasedPath.ofPath α) :=
  rfl

/-- `mkBasedQuotient` applied to `BasedPath.ofPath α` is `mkQuotient H α`. -/
@[simp, grind =]
theorem mkBasedQuotient_ofPath {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    mkBasedQuotient H (BasedPath.ofPath α) = mkQuotient H α :=
  rfl

/-- `mkBasedQuotient H` is a topological quotient map onto `SubgroupQuotient x₀ H` equipped with
its default quotient topology `X̃_H^{top}`. -/
theorem isQuotientMap_mkBasedQuotient {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) :
    IsQuotientMap (mkBasedQuotient (x₀ := x₀) H) := by
  have heq : TauCeti.UniversalCover.subgroupQuotientMap x₀ H =
      @Quotient.mk'' _ (MulAction.orbitRel H (TauCeti.UniversalCover x₀)) := by
    funext e
    exact TauCeti.UniversalCover.subgroupQuotientMap_apply x₀ H e
  have h1 : IsQuotientMap (TauCeti.UniversalCover.subgroupQuotientMap x₀ H) := by
    rw [heq]
    exact isQuotientMap_quotient_mk'
  exact h1.comp (TauCeti.UniversalCover.isQuotientMap_ofBasedPath x₀)

/-- `mkBasedQuotient H` is continuous into the quotient topology `X̃_H^{top}`. -/
@[fun_prop]
theorem continuous_mkBasedQuotient {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) :
    Continuous (mkBasedQuotient (x₀ := x₀) H) :=
  (isQuotientMap_mkBasedQuotient H).continuous

/-- The class of the constant path at `x₀` is the distinguished basepoint `x̃_H`. -/
@[simp, grind =]
theorem mkQuotient_refl {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) :
    mkQuotient H (Path.refl x₀) = TauCeti.UniversalCover.SubgroupQuotient.basepoint x₀ H := by
  rw [mkQuotient_def, mkBasedQuotient_def, TauCeti.UniversalCover.ofBasedPath_ofPath,
    TauCeti.UniversalCover.subgroupQuotientMap_apply,
    TauCeti.UniversalCover.SubgroupQuotient.basepoint_eq_mk, Path.Homotopic.Quotient.mk_refl]

/-- The endpoint projection of `mkBasedQuotient H α` is `BasedPath.endpoint α`. -/
@[simp, grind =]
theorem subgroupQuotientProj_mkBasedQuotient {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : BasedPath x₀) :
    TauCeti.UniversalCover.subgroupQuotientProj x₀ H (mkBasedQuotient H α) =
      BasedPath.endpoint α := by
  rw [mkBasedQuotient_def, TauCeti.UniversalCover.subgroupQuotientMap_apply,
    TauCeti.UniversalCover.subgroupQuotientProj_mk, TauCeti.UniversalCover.proj_ofBasedPath]

/-- The endpoint projection of `mkQuotient H α` is the endpoint `x` of `α : Path x₀ x`. -/
@[simp, grind =]
theorem subgroupQuotientProj_mkQuotient {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    TauCeti.UniversalCover.subgroupQuotientProj x₀ H (mkQuotient H α) = x := by
  rw [← mkBasedQuotient_ofPath, subgroupQuotientProj_mkBasedQuotient, BasedPath.endpoint_ofPath]

/-- Every point `q` of `SubgroupQuotient x₀ H` is represented as `mkQuotient H α` for some path
`α : Path x₀ (subgroupQuotientProj x₀ H q)`. -/
theorem exists_rep_mkQuotient {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) :
    ∃ α : Path x₀ (TauCeti.UniversalCover.subgroupQuotientProj x₀ H q), q = mkQuotient H α := by
  obtain ⟨β, hβ⟩ := (isQuotientMap_mkBasedQuotient H).surjective q
  have hend : TauCeti.UniversalCover.subgroupQuotientProj x₀ H q = BasedPath.endpoint β := by
    rw [← hβ, subgroupQuotientProj_mkBasedQuotient]
  refine ⟨β.toPath.cast rfl hend, ?_⟩
  rw [← mkBasedQuotient_ofPath, BasedPath.ofPath_cast, BasedPath.ofPath_toPath_self, hβ]

/-- Reindexing the endpoint of a path via `Path.cast` preserves `mkQuotient`. -/
@[simp]
theorem mkQuotient_cast {X : Type*} [TopologicalSpace X] {x₀ x y : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) (h : y = x) :
    mkQuotient H (α.cast rfl h) = mkQuotient H α := by
  rw [mkQuotient_def, BasedPath.ofPath_cast, mkQuotient_def]

/-- Endpoint-preserving homotopic paths represent the same element in `SubgroupQuotient x₀ H`. -/
theorem mkQuotient_eq_of_homotopic {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) {α β : Path x₀ x} (h : α.Homotopic β) :
    mkQuotient H α = mkQuotient H β := by
  rw [mkQuotient_def, mkQuotient_def, mkBasedQuotient_def, mkBasedQuotient_def,
    TauCeti.UniversalCover.ofBasedPath_ofPath, TauCeti.UniversalCover.ofBasedPath_ofPath,
    Path.Homotopic.Quotient.eq.mpr h]

/-- Two paths `α, β : Path x₀ x` have the same `H`-class `[α]_H = [β]_H` if and only if the loop
`α * β̄` represents an element of `H`. -/
@[simp, grind =]
theorem mkQuotient_eq_iff {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) {α β : Path x₀ x} :
    mkQuotient H α = mkQuotient H β ↔
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans β.symm)) ∈ H := by
  rw [mkQuotient_def, mkQuotient_def, mkBasedQuotient_def, mkBasedQuotient_def,
    TauCeti.UniversalCover.ofBasedPath_ofPath, TauCeti.UniversalCover.ofBasedPath_ofPath,
    TauCeti.UniversalCover.subgroupQuotientMap_eq_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨h, hh⟩, heq⟩
    change h • TauCeti.UniversalCover.mk x (Path.Homotopic.Quotient.mk β) =
      TauCeti.UniversalCover.mk x (Path.Homotopic.Quotient.mk α) at heq
    rw [TauCeti.UniversalCover.smul_mk] at heq
    have hpath : h⁻¹.toPath.trans (Path.Homotopic.Quotient.mk β) =
        Path.Homotopic.Quotient.mk α :=
      eq_of_heq ((TauCeti.UniversalCover.mk.injEq _ _ _ _).mp heq).2
    have hloop : Path.Homotopic.Quotient.mk (α.trans β.symm) = h⁻¹.toPath := by
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, ← hpath,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]
    have hfrom : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans β.symm)) = h⁻¹ :=
      congrArg CategoryTheory.End.of hloop
    rw [hfrom]
    exact H.inv_mem hh
  · intro hh
    let g : FundamentalGroup X x₀ :=
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans β.symm)))⁻¹
    refine ⟨⟨g, H.inv_mem hh⟩, ?_⟩
    change g • TauCeti.UniversalCover.mk x (Path.Homotopic.Quotient.mk β) =
      TauCeti.UniversalCover.mk x (Path.Homotopic.Quotient.mk α)
    rw [TauCeti.UniversalCover.smul_mk, inv_inv]
    apply congrArg (TauCeti.UniversalCover.mk x)
    change (Path.Homotopic.Quotient.mk (α.trans β.symm)).trans (Path.Homotopic.Quotient.mk β) =
      Path.Homotopic.Quotient.mk α
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]

private theorem trans_symm_trans_cancel {X : Type*} [TopologicalSpace X] {a b c : X}
    (q : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient a c) :
    q.trans (q.symm.trans r) = r := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

private theorem symm_trans_trans_cancel {X : Type*} [TopologicalSpace X] {a b c : X}
    (q : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b c) :
    q.symm.trans (q.trans r) = r := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

private theorem cancel_inner_quot {X : Type*} [TopologicalSpace X] {a b c d : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c)
    (r : Path.Homotopic.Quotient b d) :
    (p.trans q).trans (q.symm.trans r) = p.trans r := by
  rw [Path.Homotopic.Quotient.trans_assoc, trans_symm_trans_cancel]

/-- Basic whisker neighborhood `N_H(q, U)` in the standard construction `X̃_H`, consisting of
classes `[α * δ]_H` where `q = [α]_H` and `δ` is a path in `U` starting at `α(1)`. -/
def whiskerBasicOpen {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀))
    (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) (U : Set X) :
    Set (TauCeti.UniversalCover.SubgroupQuotient x₀ H) :=
  { r | ∃ (x y : X) (α : Path x₀ x) (δ : Path x y),
    q = mkQuotient H α ∧ (∀ t, δ t ∈ U) ∧ r = mkQuotient H (α.trans δ) }

/-- Unfolding lemma for `whiskerBasicOpen`. -/
theorem whiskerBasicOpen_def {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀))
    (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) (U : Set X) :
    whiskerBasicOpen H q U =
      { r | ∃ (x y : X) (α : Path x₀ x) (δ : Path x y),
        q = mkQuotient H α ∧ (∀ t, δ t ∈ U) ∧ r = mkQuotient H (α.trans δ) } :=
  rfl

/-- Membership in `whiskerBasicOpen H (mkQuotient H α) U` is independent of the chosen
representative `α` of the center `mkQuotient H α`. -/
theorem mem_whiskerBasicOpen_mkQuotient_iff {X : Type*} [TopologicalSpace X] {x₀ x : X}
    {H : Subgroup (FundamentalGroup X x₀)} {α : Path x₀ x} {U : Set X}
    {r : TauCeti.UniversalCover.SubgroupQuotient x₀ H} :
    r ∈ whiskerBasicOpen H (mkQuotient H α) U ↔
      ∃ (y : X) (δ : Path x y), (∀ t, δ t ∈ U) ∧ r = mkQuotient H (α.trans δ) := by
  rw [whiskerBasicOpen_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x', y, α', δ, hq, hδ, rfl⟩
    have hx : x = x' := by
      simpa using congrArg (TauCeti.UniversalCover.subgroupQuotientProj x₀ H) hq
    subst hx
    refine ⟨y, δ, hδ, ?_⟩
    rw [mkQuotient_eq_iff]
    have hα' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α'.trans α.symm)) ∈ H :=
      (mkQuotient_eq_iff H).mp hq.symm
    have hhom : Path.Homotopic.Quotient.mk ((α'.trans δ).trans (α.trans δ).symm) =
        Path.Homotopic.Quotient.mk (α'.trans α.symm) := by
      simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm]
      exact cancel_inner_quot _ _ _
    rwa [hhom]
  · rintro ⟨y, δ, hδ, rfl⟩
    exact ⟨x, y, α, δ, rfl, hδ, rfl⟩

/-- Every point `q` with endpoint in `U` lies in its own whisker basic neighborhood
`whiskerBasicOpen H q U`. -/
theorem mem_whiskerBasicOpen_self {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} {q : TauCeti.UniversalCover.SubgroupQuotient x₀ H}
    {U : Set X} (hq : TauCeti.UniversalCover.subgroupQuotientProj x₀ H q ∈ U) :
    q ∈ whiskerBasicOpen H q U := by
  obtain ⟨α, hqα⟩ := exists_rep_mkQuotient H q
  rw [hqα, mem_whiskerBasicOpen_mkQuotient_iff]
  refine ⟨_, Path.refl _, fun _ ↦ hq, ?_⟩
  exact (mkQuotient_eq_of_homotopic H (Path.Homotopic.trans_refl α)).symm

/-- Monotonicity of `whiskerBasicOpen` in the open set `U`. -/
theorem whiskerBasicOpen_mono {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H)
    {U V : Set X} (hUV : U ⊆ V) :
    whiskerBasicOpen H q U ⊆ whiskerBasicOpen H q V := by
  rintro r ⟨x, y, α, δ, hq, hδ, rfl⟩
  exact ⟨x, y, α, δ, hq, fun t ↦ hUV (hδ t), rfl⟩

/-- Every point of `whiskerBasicOpen H q U` projects into `U`. -/
theorem subgroupQuotientProj_mem_of_mem_whiskerBasicOpen {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} {q r : TauCeti.UniversalCover.SubgroupQuotient x₀ H}
    {U : Set X} (hr : r ∈ whiskerBasicOpen H q U) :
    TauCeti.UniversalCover.subgroupQuotientProj x₀ H r ∈ U := by
  obtain ⟨x, y, α, δ, -, hδ, rfl⟩ := hr
  rw [subgroupQuotientProj_mkQuotient]
  exact δ.target ▸ hδ 1

/-- Re-centering property of whisker basic neighborhoods: if `r ∈ whiskerBasicOpen H q U`, then
`whiskerBasicOpen H r U = whiskerBasicOpen H q U`. -/
theorem whiskerBasicOpen_eq_of_mem {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} {q r : TauCeti.UniversalCover.SubgroupQuotient x₀ H}
    {U : Set X} (hr : r ∈ whiskerBasicOpen H q U) :
    whiskerBasicOpen H r U = whiskerBasicOpen H q U := by
  obtain ⟨x, y, α, δ, rfl, hδ, rfl⟩ := hr
  ext s
  rw [mem_whiskerBasicOpen_mkQuotient_iff, mem_whiskerBasicOpen_mkQuotient_iff]
  constructor
  · rintro ⟨z, η, hη, rfl⟩
    refine ⟨z, δ.trans η, ?_, ?_⟩
    · intro t
      rw [Path.trans_apply]
      split_ifs <;> [exact hδ _; exact hη _]
    · exact mkQuotient_eq_of_homotopic H (Path.Homotopic.trans_assoc α δ η)
  · rintro ⟨z, η, hη, rfl⟩
    refine ⟨z, δ.symm.trans η, ?_, ?_⟩
    · intro t
      rw [Path.trans_apply]
      split_ifs
      · rw [Path.symm_apply]
        exact hδ _
      · exact hη _
    · rw [mkQuotient_eq_iff]
      have hhom : Path.Homotopic.Quotient.mk
          ((α.trans η).trans ((α.trans δ).trans (δ.symm.trans η)).symm) =
          Path.Homotopic.Quotient.refl x₀ := by
        simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
          trans_symm_trans_cancel, Path.Homotopic.Quotient.trans_symm]
      rw [hhom, fromPath_refl]
      exact H.one_mem

/-- The whisker topology `X̃_H^{wh}` on `TauCeti.UniversalCover.SubgroupQuotient x₀ H`, generated
by the basic whisker sets `whiskerBasicOpen H q U` for open neighborhoods `U` of `p_H(q)`. -/
@[instance_reducible]
def whiskerTopology {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    TopologicalSpace (TauCeti.UniversalCover.SubgroupQuotient x₀ H) :=
  TopologicalSpace.generateFrom
    { S | ∃ (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) (U : Set X),
      IsOpen U ∧ TauCeti.UniversalCover.subgroupQuotientProj x₀ H q ∈ U ∧
        S = whiskerBasicOpen H q U }

/-- Unfolding lemma for `whiskerTopology`. -/
theorem whiskerTopology_def {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    whiskerTopology x₀ H =
      TopologicalSpace.generateFrom
        { S | ∃ (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) (U : Set X),
          IsOpen U ∧ TauCeti.UniversalCover.subgroupQuotientProj x₀ H q ∈ U ∧
            S = whiskerBasicOpen H q U } :=
  rfl

/-- The family of whisker basic sets `N_H(q, U)` forms a topological basis for
`whiskerTopology x₀ H`. -/
theorem isTopologicalBasis_whiskerBasicOpen {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    @TopologicalSpace.IsTopologicalBasis _ (whiskerTopology x₀ H)
      { S | ∃ (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) (U : Set X),
        IsOpen U ∧ TauCeti.UniversalCover.subgroupQuotientProj x₀ H q ∈ U ∧
          S = whiskerBasicOpen H q U } := by
  refine @TopologicalSpace.IsTopologicalBasis.mk _ (whiskerTopology x₀ H) _ ?_ ?_ rfl
  · rintro _ ⟨q₁, U₁, hU₁, _, rfl⟩ _ ⟨q₂, U₂, hU₂, _, rfl⟩ r ⟨hr₁, hr₂⟩
    have hrU₁ := subgroupQuotientProj_mem_of_mem_whiskerBasicOpen hr₁
    have hrU₂ := subgroupQuotientProj_mem_of_mem_whiskerBasicOpen hr₂
    refine ⟨whiskerBasicOpen H r (U₁ ∩ U₂), ⟨r, U₁ ∩ U₂, hU₁.inter hU₂, ⟨hrU₁, hrU₂⟩, rfl⟩,
      mem_whiskerBasicOpen_self ⟨hrU₁, hrU₂⟩, ?_⟩
    rw [← whiskerBasicOpen_eq_of_mem hr₁, ← whiskerBasicOpen_eq_of_mem hr₂]
    exact subset_inter (whiskerBasicOpen_mono H r inter_subset_left)
      (whiskerBasicOpen_mono H r inter_subset_right)
  · rw [sUnion_eq_univ_iff]
    intro q
    exact ⟨whiskerBasicOpen H q univ, ⟨q, univ, isOpen_univ, mem_univ _, rfl⟩,
      mem_whiskerBasicOpen_self (mem_univ _)⟩

/-- Every basic whisker neighborhood `whiskerBasicOpen H q U` with `U` open and `p_H(q) ∈ U` is
open in `whiskerTopology x₀ H`. -/
theorem isOpen_whiskerBasicOpen {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀))
    (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) {U : Set X}
    (hU : IsOpen U) (hq : TauCeti.UniversalCover.subgroupQuotientProj x₀ H q ∈ U) :
    IsOpen[whiskerTopology x₀ H] (whiskerBasicOpen H q U) :=
  @TopologicalSpace.IsTopologicalBasis.isOpen _ (whiskerTopology x₀ H) _ _
    (isTopologicalBasis_whiskerBasicOpen x₀ H) ⟨q, U, hU, hq, rfl⟩

/-- Characterization of open sets in `whiskerTopology x₀ H` via whisker basic neighborhoods. -/
theorem isOpen_whiskerTopology_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)}
    {S : Set (TauCeti.UniversalCover.SubgroupQuotient x₀ H)} :
    IsOpen[whiskerTopology x₀ H] S ↔
      ∀ q ∈ S, ∃ U : Set X, IsOpen U ∧
        TauCeti.UniversalCover.subgroupQuotientProj x₀ H q ∈ U ∧
        whiskerBasicOpen H q U ⊆ S := by
  rw [@TopologicalSpace.IsTopologicalBasis.isOpen_iff _ (whiskerTopology x₀ H) _ _
    (isTopologicalBasis_whiskerBasicOpen x₀ H)]
  constructor
  · intro h q hq
    obtain ⟨_, ⟨q', U, hU, _, rfl⟩, hq', hsub⟩ := h q hq
    refine ⟨U, hU, subgroupQuotientProj_mem_of_mem_whiskerBasicOpen hq', ?_⟩
    rwa [whiskerBasicOpen_eq_of_mem hq']
  · intro h q hq
    obtain ⟨U, hU, hqU, hsub⟩ := h q hq
    exact ⟨whiskerBasicOpen H q U, ⟨q, U, hU, hqU, rfl⟩, mem_whiskerBasicOpen_self hqU, hsub⟩

/-- Basic lasso neighborhood `N_H(q, 𝒰, U)` in the standard construction `X̃_H`, consisting of
classes `[α * γ * δ]_H` where `q = [α]_H`, `[γ] ∈ π(𝒰, α(1))`, and `δ` stays in `U`. -/
def lassoBasicOpen {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀))
    (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) (𝒰 : Set (Set X)) (U : Set X) :
    Set (TauCeti.UniversalCover.SubgroupQuotient x₀ H) :=
  { r | ∃ (x y : X) (α : Path x₀ x) (γ : Path x x) (δ : Path x y),
    q = mkQuotient H α ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ spanierSubgroup 𝒰 x ∧
      (∀ t, δ t ∈ U) ∧
      r = mkQuotient H ((α.trans γ).trans δ) }

/-- Unfolding lemma for `lassoBasicOpen`. -/
theorem lassoBasicOpen_def {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀))
    (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) (𝒰 : Set (Set X)) (U : Set X) :
    lassoBasicOpen H q 𝒰 U =
      { r | ∃ (x y : X) (α : Path x₀ x) (γ : Path x x) (δ : Path x y),
        q = mkQuotient H α ∧
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ spanierSubgroup 𝒰 x ∧
          (∀ t, δ t ∈ U) ∧
          r = mkQuotient H ((α.trans γ).trans δ) } :=
  rfl

/-- Membership in `lassoBasicOpen H (mkQuotient H α) 𝒰 U` is independent of the chosen
representative `α` of `mkQuotient H α`. -/
theorem mem_lassoBasicOpen_mkQuotient_iff {X : Type*} [TopologicalSpace X] {x₀ x : X}
    {H : Subgroup (FundamentalGroup X x₀)} {α : Path x₀ x} {𝒰 : Set (Set X)} {U : Set X}
    {r : TauCeti.UniversalCover.SubgroupQuotient x₀ H} :
    r ∈ lassoBasicOpen H (mkQuotient H α) 𝒰 U ↔
      ∃ (y : X) (γ : Path x x) (δ : Path x y),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ spanierSubgroup 𝒰 x ∧
        (∀ t, δ t ∈ U) ∧ r = mkQuotient H ((α.trans γ).trans δ) := by
  rw [lassoBasicOpen_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x', y, α', γ, δ, hq, hγ, hδ, rfl⟩
    have hx : x = x' := by
      simpa using congrArg (TauCeti.UniversalCover.subgroupQuotientProj x₀ H) hq
    subst hx
    refine ⟨y, γ, δ, hγ, hδ, ?_⟩
    rw [mkQuotient_eq_iff]
    have hα' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α'.trans α.symm)) ∈ H :=
      (mkQuotient_eq_iff H).mp hq.symm
    have hhom : Path.Homotopic.Quotient.mk
          (((α'.trans γ).trans δ).trans ((α.trans γ).trans δ).symm) =
        Path.Homotopic.Quotient.mk (α'.trans α.symm) := by
      simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm]
      rw [cancel_inner_quot, cancel_inner_quot]
    rwa [hhom]
  · rintro ⟨y, γ, δ, hγ, hδ, rfl⟩
    exact ⟨x, y, α, γ, δ, rfl, hγ, hδ, rfl⟩

/-- Every basic whisker neighborhood is contained in the corresponding lasso neighborhood. -/
theorem whiskerBasicOpen_subset_lassoBasicOpen {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀))
    (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) (𝒰 : Set (Set X)) (U : Set X) :
    whiskerBasicOpen H q U ⊆ lassoBasicOpen H q 𝒰 U := by
  rintro r ⟨x, y, α, δ, rfl, hδ, rfl⟩
  rw [mem_lassoBasicOpen_mkQuotient_iff]
  refine ⟨y, Path.refl x, δ, ?_, hδ, ?_⟩
  · rw [fromPath_mk_refl]
    exact (spanierSubgroup 𝒰 x).one_mem
  · exact (mkQuotient_eq_of_homotopic H ((Path.Homotopic.trans_refl α).hcomp (.refl δ))).symm

/-- Every point `q` with endpoint in `U` lies in `lassoBasicOpen H q 𝒰 U`. -/
theorem mem_lassoBasicOpen_self {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} {q : TauCeti.UniversalCover.SubgroupQuotient x₀ H}
    (𝒰 : Set (Set X)) {U : Set X}
    (hq : TauCeti.UniversalCover.subgroupQuotientProj x₀ H q ∈ U) :
    q ∈ lassoBasicOpen H q 𝒰 U :=
  whiskerBasicOpen_subset_lassoBasicOpen H q 𝒰 U (mem_whiskerBasicOpen_self hq)

/-- Every point of `lassoBasicOpen H q 𝒰 U` projects into `U`. -/
theorem subgroupQuotientProj_mem_of_mem_lassoBasicOpen {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} {q r : TauCeti.UniversalCover.SubgroupQuotient x₀ H}
    {𝒰 : Set (Set X)} {U : Set X} (hr : r ∈ lassoBasicOpen H q 𝒰 U) :
    TauCeti.UniversalCover.subgroupQuotientProj x₀ H r ∈ U := by
  obtain ⟨x, y, α, γ, δ, -, -, hδ, rfl⟩ := hr
  rw [subgroupQuotientProj_mkQuotient]
  exact δ.target ▸ hδ 1

/-- Every lasso basic neighborhood decomposes as a union of whisker basic neighborhoods centered at
Spanier-loop translates. -/
theorem lassoBasicOpen_eq_iUnion_whiskerBasicOpen {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) (𝒰 : Set (Set X)) (U : Set X) :
    lassoBasicOpen H (mkQuotient H α) 𝒰 U =
      ⋃ (γ : Path x x)
        (_ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ spanierSubgroup 𝒰 x),
        whiskerBasicOpen H (mkQuotient H (α.trans γ)) U := by
  ext r
  rw [mem_lassoBasicOpen_mkQuotient_iff, mem_iUnion]
  simp only [mem_iUnion, mem_whiskerBasicOpen_mkQuotient_iff]
  constructor
  · rintro ⟨y, γ, δ, hγ, hδ, hr⟩
    exact ⟨γ, hγ, y, δ, hδ, hr⟩
  · rintro ⟨γ, hγ, y, δ, hδ, hr⟩
    exact ⟨y, γ, δ, hγ, hδ, hr⟩

/-- Re-centering property of lasso basic neighborhoods: if `r ∈ lassoBasicOpen H q 𝒰 U`, then
`lassoBasicOpen H r 𝒰 U = lassoBasicOpen H q 𝒰 U`. -/
theorem lassoBasicOpen_eq_of_mem {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} {q r : TauCeti.UniversalCover.SubgroupQuotient x₀ H}
    {𝒰 : Set (Set X)} {U : Set X} (hr : r ∈ lassoBasicOpen H q 𝒰 U) :
    lassoBasicOpen H r 𝒰 U = lassoBasicOpen H q 𝒰 U := by
  obtain ⟨x, y, α, γ, δ, rfl, hγ, hδ, rfl⟩ := hr
  ext s
  rw [mem_lassoBasicOpen_mkQuotient_iff, mem_lassoBasicOpen_mkQuotient_iff]
  constructor
  · rintro ⟨z, γ', δ', hγ', hδ', rfl⟩
    let γ₀ : Path x x := γ.trans ((δ.trans γ').trans δ.symm)
    have hγ₀ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀) ∈ spanierSubgroup 𝒰 x := by
      change FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.trans ((δ.trans γ').trans δ.symm))) ∈ spanierSubgroup 𝒰 x
      rw [fromPath_mk_trans]
      refine (spanierSubgroup 𝒰 x).mul_mem ?_ hγ
      rw [← mulEquivOfPath_symm_fromPath δ γ', ← FundamentalGroup.mem_basepointChangeSubgroup_iff,
        basepointChangeSubgroup_spanierSubgroup]
      exact hγ'
    refine ⟨z, γ₀, δ.trans δ', hγ₀, ?_, ?_⟩
    · intro t
      rw [Path.trans_apply]
      split_ifs <;> [exact hδ _; exact hδ' _]
    · rw [mkQuotient_eq_iff]
      have hhom : Path.Homotopic.Quotient.mk
          ((((((α.trans γ).trans δ).trans γ').trans δ').trans
            ((α.trans γ₀).trans (δ.trans δ')).symm)) =
          Path.Homotopic.Quotient.refl x₀ := by
        simp only [γ₀, Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
          trans_symm_trans_cancel, symm_trans_trans_cancel, Path.Homotopic.Quotient.trans_symm]
      rw [hhom, fromPath_refl]
      exact H.one_mem
  · rintro ⟨z, γ', δ', hγ', hδ', rfl⟩
    let γ₁ : Path y y := (δ.symm.trans (γ.symm.trans γ')).trans δ
    have hγ₁ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁) ∈ spanierSubgroup 𝒰 y := by
      have hinner : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.symm.trans γ')) ∈
          spanierSubgroup 𝒰 x := by
        rw [fromPath_mk_trans, fromPath_mk_symm]
        exact (spanierSubgroup 𝒰 x).mul_mem hγ' ((spanierSubgroup 𝒰 x).inv_mem hγ)
      rw [← basepointChangeSubgroup_spanierSubgroup 𝒰 δ,
        FundamentalGroup.mem_basepointChangeSubgroup]
      exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.symm.trans γ')),
        hinner, mulEquivOfPath_fromPath δ (γ.symm.trans γ')⟩
    refine ⟨z, γ₁, δ.symm.trans δ', hγ₁, ?_, ?_⟩
    · intro t
      rw [Path.trans_apply]
      split_ifs
      · rw [Path.symm_apply]
        exact hδ _
      · exact hδ' _
    · rw [mkQuotient_eq_iff]
      have hhom : Path.Homotopic.Quotient.mk
          (((α.trans γ').trans δ').trans
            ((((α.trans γ).trans δ).trans γ₁).trans (δ.symm.trans δ')).symm) =
          Path.Homotopic.Quotient.refl x₀ := by
        simp only [γ₁, Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
          trans_symm_trans_cancel, Path.Homotopic.Quotient.trans_symm]
      rw [hhom, fromPath_refl]
      exact H.one_mem

/-- If every member of `𝒲` is contained in some member of `𝒰`, then `spanierSubgroup 𝒲 x₀ ≤
spanierSubgroup 𝒰 x₀`. -/
theorem spanierSubgroup_mono_of_refinement {X : Type*} [TopologicalSpace X]
    {𝒲 𝒰 : Set (Set X)} (href : ∀ W ∈ 𝒲, ∃ U ∈ 𝒰, W ⊆ U) (x₀ : X) :
    spanierSubgroup 𝒲 x₀ ≤ spanierSubgroup 𝒰 x₀ := by
  rw [spanierSubgroup_le_iff]
  intro W hW x hx α
  obtain ⟨U, hU, hWU⟩ := href W hW
  exact (pathLoopSubgroup_mono α hWU hx).trans (pathLoopSubgroup_le_spanierSubgroup hU α (hWU hx))

/-- Monotonicity of `lassoBasicOpen` under cover refinement and neighborhood inclusion. -/
theorem lassoBasicOpen_mono {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀))
    (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H)
    {𝒲 𝒰 : Set (Set X)} (href : ∀ W ∈ 𝒲, ∃ U ∈ 𝒰, W ⊆ U)
    {W U : Set X} (hWU : W ⊆ U) :
    lassoBasicOpen H q 𝒲 W ⊆ lassoBasicOpen H q 𝒰 U := by
  rintro r ⟨x, y, α, γ, δ, hq, hγ, hδ, rfl⟩
  exact ⟨x, y, α, γ, δ, hq, spanierSubgroup_mono_of_refinement href x hγ,
    fun t ↦ hWU (hδ t), rfl⟩

/-- The lasso topology `X̃_H^l` on `TauCeti.UniversalCover.SubgroupQuotient x₀ H`, generated by
`lassoBasicOpen H q 𝒰 U` over open covers `𝒰`, `U ∈ 𝒰`, and `p_H(q) ∈ U`. -/
@[instance_reducible]
def lassoTopology {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    TopologicalSpace (TauCeti.UniversalCover.SubgroupQuotient x₀ H) :=
  TopologicalSpace.generateFrom
    { S | ∃ (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) (𝒰 : Set (Set X)) (U : Set X),
      IsOpenCover 𝒰 ∧ U ∈ 𝒰 ∧ TauCeti.UniversalCover.subgroupQuotientProj x₀ H q ∈ U ∧
        S = lassoBasicOpen H q 𝒰 U }

/-- Unfolding lemma for `lassoTopology`. -/
theorem lassoTopology_def {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    lassoTopology x₀ H =
      TopologicalSpace.generateFrom
        { S | ∃ (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) (𝒰 : Set (Set X)) (U : Set X),
          IsOpenCover 𝒰 ∧ U ∈ 𝒰 ∧ TauCeti.UniversalCover.subgroupQuotientProj x₀ H q ∈ U ∧
            S = lassoBasicOpen H q 𝒰 U } :=
  rfl

/-- The family of lasso basic sets `N_H(q, 𝒰, U)` forms a topological basis for
`lassoTopology x₀ H`. -/
theorem isTopologicalBasis_lassoBasicOpen {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    @TopologicalSpace.IsTopologicalBasis _ (lassoTopology x₀ H)
      { S | ∃ (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) (𝒰 : Set (Set X)) (U : Set X),
        IsOpenCover 𝒰 ∧ U ∈ 𝒰 ∧ TauCeti.UniversalCover.subgroupQuotientProj x₀ H q ∈ U ∧
          S = lassoBasicOpen H q 𝒰 U } := by
  refine @TopologicalSpace.IsTopologicalBasis.mk _ (lassoTopology x₀ H) _ ?_ ?_ rfl
  · rintro _ ⟨q₁, 𝒰₁, U₁, ⟨hO₁, hC₁⟩, hU₁, _, rfl⟩
      _ ⟨q₂, 𝒰₂, U₂, ⟨hO₂, hC₂⟩, hU₂, _, rfl⟩ r ⟨hr₁, hr₂⟩
    have hrU₁ := subgroupQuotientProj_mem_of_mem_lassoBasicOpen hr₁
    have hrU₂ := subgroupQuotientProj_mem_of_mem_lassoBasicOpen hr₂
    let 𝒲 : Set (Set X) := { W | ∃ V₁ ∈ 𝒰₁, ∃ V₂ ∈ 𝒰₂, W = V₁ ∩ V₂ }
    have h𝒲_open : IsOpenCover 𝒲 := by
      refine ⟨?_, ?_⟩
      · rintro W ⟨V₁, hV₁, V₂, hV₂, rfl⟩
        exact (hO₁ V₁ hV₁).inter (hO₂ V₂ hV₂)
      · rw [sUnion_eq_univ_iff]
        intro z
        obtain ⟨V₁, hV₁, hz₁⟩ := mem_sUnion.mp (hC₁ ▸ mem_univ z)
        obtain ⟨V₂, hV₂, hz₂⟩ := mem_sUnion.mp (hC₂ ▸ mem_univ z)
        exact ⟨V₁ ∩ V₂, ⟨V₁, hV₁, V₂, hV₂, rfl⟩, hz₁, hz₂⟩
    have hU₁₂ : U₁ ∩ U₂ ∈ 𝒲 := ⟨U₁, hU₁, U₂, hU₂, rfl⟩
    refine ⟨lassoBasicOpen H r 𝒲 (U₁ ∩ U₂),
      ⟨r, 𝒲, U₁ ∩ U₂, h𝒲_open, hU₁₂, ⟨hrU₁, hrU₂⟩, rfl⟩,
      mem_lassoBasicOpen_self 𝒲 ⟨hrU₁, hrU₂⟩, ?_⟩
    rw [← lassoBasicOpen_eq_of_mem hr₁, ← lassoBasicOpen_eq_of_mem hr₂]
    refine subset_inter (lassoBasicOpen_mono H r ?_ inter_subset_left)
      (lassoBasicOpen_mono H r ?_ inter_subset_right)
    · rintro W ⟨V₁, hV₁, V₂, _, rfl⟩
      exact ⟨V₁, hV₁, inter_subset_left⟩
    · rintro W ⟨V₁, _, V₂, hV₂, rfl⟩
      exact ⟨V₂, hV₂, inter_subset_right⟩
  · rw [sUnion_eq_univ_iff]
    intro q
    have hcov : IsOpenCover ({univ} : Set (Set X)) :=
      ⟨by rintro U rfl; exact isOpen_univ, by simp⟩
    exact ⟨lassoBasicOpen H q {univ} univ,
      ⟨q, {univ}, univ, hcov, rfl, mem_univ _, rfl⟩,
      mem_lassoBasicOpen_self {univ} (mem_univ _)⟩

/-- Every basic lasso neighborhood `lassoBasicOpen H q 𝒰 U` with `IsOpenCover 𝒰`, `U ∈ 𝒰`, and
`p_H(q) ∈ U` is open in `lassoTopology x₀ H`. -/
theorem isOpen_lassoBasicOpen {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀))
    (q : TauCeti.UniversalCover.SubgroupQuotient x₀ H) {𝒰 : Set (Set X)} {U : Set X}
    (h𝒰 : IsOpenCover 𝒰) (hU : U ∈ 𝒰)
    (hq : TauCeti.UniversalCover.subgroupQuotientProj x₀ H q ∈ U) :
    IsOpen[lassoTopology x₀ H] (lassoBasicOpen H q 𝒰 U) :=
  @TopologicalSpace.IsTopologicalBasis.isOpen _ (lassoTopology x₀ H) _ _
    (isTopologicalBasis_lassoBasicOpen x₀ H) ⟨q, 𝒰, U, h𝒰, hU, hq, rfl⟩

/-- Characterization of open sets in `lassoTopology x₀ H` via lasso basic neighborhoods. -/
theorem isOpen_lassoTopology_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)}
    {S : Set (TauCeti.UniversalCover.SubgroupQuotient x₀ H)} :
    IsOpen[lassoTopology x₀ H] S ↔
      ∀ q ∈ S, ∃ (𝒰 : Set (Set X)) (U : Set X), IsOpenCover 𝒰 ∧ U ∈ 𝒰 ∧
        TauCeti.UniversalCover.subgroupQuotientProj x₀ H q ∈ U ∧
        lassoBasicOpen H q 𝒰 U ⊆ S := by
  rw [@TopologicalSpace.IsTopologicalBasis.isOpen_iff _ (lassoTopology x₀ H) _ _
    (isTopologicalBasis_lassoBasicOpen x₀ H)]
  constructor
  · intro h q hq
    obtain ⟨_, ⟨q', 𝒰, U, h𝒰, hU, _, rfl⟩, hq', hsub⟩ := h q hq
    refine ⟨𝒰, U, h𝒰, hU, subgroupQuotientProj_mem_of_mem_lassoBasicOpen hq', ?_⟩
    rwa [lassoBasicOpen_eq_of_mem hq']
  · intro h q hq
    obtain ⟨𝒰, U, h𝒰, hU, hqU, hsub⟩ := h q hq
    exact ⟨lassoBasicOpen H q 𝒰 U, ⟨q, 𝒰, U, h𝒰, hU, hqU, rfl⟩,
      mem_lassoBasicOpen_self 𝒰 hqU, hsub⟩

/-- The lasso topology is coarser than the whisker topology (`whiskerTopology ≤ lassoTopology` in
Mathlib's order on `TopologicalSpace`, so every lasso-open set is whisker-open). -/
theorem whiskerTopology_le_lassoTopology {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    whiskerTopology x₀ H ≤ lassoTopology x₀ H := by
  rw [lassoTopology_def, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨q, 𝒰, U, ⟨hO, -⟩, hU, hqU, rfl⟩
  obtain ⟨α, hqα⟩ := exists_rep_mkQuotient H q
  rw [hqα, subgroupQuotientProj_mkQuotient] at hqU
  rw [hqα, lassoBasicOpen_eq_iUnion_whiskerBasicOpen]
  apply @isOpen_iUnion _ _ (whiskerTopology x₀ H)
  intro γ
  apply @isOpen_iUnion _ _ (whiskerTopology x₀ H)
  intro _
  refine isOpen_whiskerBasicOpen H (mkQuotient H (α.trans γ)) (hO U hU) ?_
  simpa using hqU

end Papers.arxiv_2302_13746
