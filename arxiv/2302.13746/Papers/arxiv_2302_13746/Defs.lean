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

public import Papers.arxiv_2302_13746.WhiskerSpace
import Mathlib.Tactic.Group
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Topologized Standard Construction and Locally Quasinormal Subgroups: Coverings, Homotopy
Hausdorffness, H-SLT, and Locally Quasinormal Subgroups

This module is the third part of the foundational definitions for Zeynal Pashaei, Necat Gorentas,
and Roghayeh Abdi,
*"Topologized standard construction and locally quasinormal subgroups"* (`arXiv:2302.13746`),
under standard Lean axioms. It re-exports `SubgroupDefs` and `WhiskerSpace` and formalizes
covering/semicovering/generalized covering predicates, relative homotopically (path-)Hausdorff
predicates, (strong) `H`-small loop transfer spaces, and locally quasinormal subgroups.

## Main declarations

* `Papers.arxiv_2302_13746.IsCoveringSubgroup`, `HasUniquePathLifting`, `IsSemicoveringMap`,
  `IsSemicoveringSubgroup`, `IsGeneralizedCoveringMap`: covering and generalized covering notions.
* `Papers.arxiv_2302_13746.IsHomotopicallyHausdorffRel`, `IsHomotopicallyPathHausdorffRel`,
  `IsHomotopicallyPathHausdorffRel.isHomotopicallyHausdorffRel`: homotopy separation properties.
* `Papers.arxiv_2302_13746.IsHSLTAt`, `IsHSLT`, `IsSLTAt`, `IsSLT`, `IsStrongHSLTAt`,
  `IsStrongHSLT`, `IsStrongSLTAt`, `IsStrongSLT`: (strong) `H`-small loop transfer spaces.
* `Papers.arxiv_2302_13746.IsLocallyQuasinormal`, `IsLocallyQuasinormal.basepointChange`,
  `IsLocallyQuasinormal.exists_openLoopSubgroup_mul_comm`, `mul_subgroup_of_comm`: locally
  quasinormal subgroups, basepoint-change invariance, local open-loop commutation, and the
  permutable-product subgroup constructor.

## Source correspondence

* Section 2 preliminaries (`main.tex` lines 273–338): `IsSemicoveringMap`,
  `IsSemicoveringSubgroup`, `IsGeneralizedCoveringMap` (Definition 2.5),
  `IsHomotopicallyHausdorffRel` (Definition 2.6), `IsHomotopicallyPathHausdorffRel`
  (Definition 2.7), `IsHSLTAt` / `IsHSLT` (Definition 2.11), and `IsStrongHSLTAt` /
  `IsStrongHSLT` (Definition 2.12).
* Section 3 opening (`main.tex` lines 350–366):
  `IsHomotopicallyPathHausdorffRel.isHomotopicallyHausdorffRel`, `IsLocallyQuasinormal`
  (Definition 3.1), `IsLocallyQuasinormal.basepointChange` (Lemma 3.2), and
  `IsLocallyQuasinormal.exists_openLoopSubgroup_mul_comm` (Remark 3.3).

## Formalization Notes

* In Definition 2.5 (`main.tex` lines 281–286, `arXiv:2302.13746v1`), item 2 omits the Peano
  hypothesis on the test domain `(Z, z)` (compare Brazas, *Generalized covering space theories*,
  Definition 5.1); without connectedness and local path connectedness of `Z`, unique continuous
  lifting fails even for `(Circle, 1)` over disconnected or non-locally-path-connected test spaces.
  `IsGeneralizedCoveringMap` includes `[ConnectedSpace Z] [LocallyPathConnectedSpace Z]` matching
  the cited definition.
-/

@[expose] public section
noncomputable section

open scoped Pointwise unitInterval
open Set Filter Topology TauCeti

namespace Papers.arxiv_2302_13746

universe u v

/-! ### Section 3: Coverings, homotopy Hausdorffness, H-SLT, and locally quasinormal subgroups -/

/-- A subgroup `H ≤ π₁(X, x₀)` is a covering subgroup if `H = p_# π₁(E, e₀)` for some pointed
covering map `p : (E, e₀) → (X, x₀)`. -/
def IsCoveringSubgroup {X : Type u} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E) (e₀ : E) (p : C(E, X)) (hp : p e₀ = x₀),
    IsCoveringMap p ∧ (FundamentalGroup.mapOfEq p hp).range = H

/-- Unfolding equivalence for `IsCoveringSubgroup`. -/
@[simp, grind =]
theorem isCoveringSubgroup_iff {X : Type u} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsCoveringSubgroup H ↔
      ∃ (E : Type u) (_ : TopologicalSpace E) (e₀ : E) (p : C(E, X)) (hp : p e₀ = x₀),
        IsCoveringMap p ∧ (FundamentalGroup.mapOfEq p hp).range = H :=
  Iff.rfl

/-- Unique path-lifting property for a map `p : E → X`: any two continuous paths in `E` with the
same starting point and the same projection to `X` coincide. -/
def HasUniquePathLifting {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) : Prop :=
  ∀ ⦃e : E⦄ ⦃γ : C(I, X)⦄, γ 0 = p e →
    ∀ ⦃γ₁ γ₂ : C(I, E)⦄, γ₁ 0 = e → γ₂ 0 = e → p ∘ γ₁ = γ → p ∘ γ₂ = γ → γ₁ = γ₂

/-- Unfolding equivalence for `HasUniquePathLifting`. -/
@[simp, grind =]
theorem hasUniquePathLifting_iff {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} :
    HasUniquePathLifting p ↔
      ∀ ⦃e : E⦄ ⦃γ : C(I, X)⦄, γ 0 = p e →
        ∀ ⦃γ₁ γ₂ : C(I, E)⦄, γ₁ 0 = e → γ₂ 0 = e → p ∘ γ₁ = γ → p ∘ γ₂ = γ → γ₁ = γ₂ :=
  Iff.rfl

/-- Pointwise `Path` form of `HasUniquePathLifting`: for a continuous map `p : E → X` with unique
path lifting, two `Path`s starting at `e : E` whose projections agree pointwise agree at every
parameter `t : I`. -/
theorem HasUniquePathLifting.path_eq {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp_cont : Continuous p) (hp : HasUniquePathLifting p) {e e₁ e₂ : E}
    (γ₁ : Path e e₁) (γ₂ : Path e e₂) (hcomp : ∀ t, p (γ₁ t) = p (γ₂ t)) (t : I) :
    γ₁ t = γ₂ t := by
  let c : C(I, X) := ⟨fun s ↦ p (γ₁ s), hp_cont.comp γ₁.continuous⟩
  have h0 : c 0 = p e := by simp [c]
  have heq : γ₁.toContinuousMap = γ₂.toContinuousMap :=
    hp h0 γ₁.source γ₂.source rfl (funext fun s ↦ (hcomp s).symm)
  exact DFunLike.congr_fun heq t

/-- Brazas's semicovering map predicate: a local homeomorphism with continuous path lifting, unique
path lifting, and endpoint-preserving path-homotopy lifting. -/
def IsSemicoveringMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) : Prop :=
  IsLocalHomeomorph p ∧
    (∀ ⦃e : E⦄ ⦃x y : X⦄ (γ : Path x y), p e = x →
      ∃ γl : C(I, E), γl 0 = e ∧ p ∘ γl = γ) ∧
    HasUniquePathLifting p ∧
    (∀ ⦃x y : X⦄ ⦃γ₀ γ₁ : Path x y⦄ (F : γ₀.Homotopy γ₁) (e : E), p e = x →
      ∃ Fl : C(I × I, E), Fl (0, 0) = e ∧ (∀ s, Fl (s, 0) = e) ∧
        (∀ s, Fl (s, 1) = Fl (0, 1)) ∧ p ∘ Fl = F)

/-- Unfolding equivalence for `IsSemicoveringMap`. -/
@[simp, grind =]
theorem isSemicoveringMap_iff {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} :
    IsSemicoveringMap p ↔
      IsLocalHomeomorph p ∧
        (∀ ⦃e : E⦄ ⦃x y : X⦄ (γ : Path x y), p e = x →
          ∃ γl : C(I, E), γl 0 = e ∧ p ∘ γl = γ) ∧
        HasUniquePathLifting p ∧
        (∀ ⦃x y : X⦄ ⦃γ₀ γ₁ : Path x y⦄ (F : γ₀.Homotopy γ₁) (e : E), p e = x →
          ∃ Fl : C(I × I, E), Fl (0, 0) = e ∧ (∀ s, Fl (s, 0) = e) ∧
            (∀ s, Fl (s, 1) = Fl (0, 1)) ∧ p ∘ Fl = F) :=
  Iff.rfl

/-- A subgroup `H ≤ π₁(X, x₀)` is a semicovering subgroup if `H = p_# π₁(E, e₀)` for some pointed
semicovering map `p : (E, e₀) → (X, x₀)`. -/
def IsSemicoveringSubgroup {X : Type u} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E) (e₀ : E) (p : C(E, X)) (hp : p e₀ = x₀),
    IsSemicoveringMap p ∧ (FundamentalGroup.mapOfEq p hp).range = H

/-- Unfolding equivalence for `IsSemicoveringSubgroup`. -/
@[simp, grind =]
theorem isSemicoveringSubgroup_iff {X : Type u} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsSemicoveringSubgroup H ↔
      ∃ (E : Type u) (_ : TopologicalSpace E) (e₀ : E) (p : C(E, X)) (hp : p e₀ = x₀),
        IsSemicoveringMap p ∧ (FundamentalGroup.mapOfEq p hp).range = H :=
  Iff.rfl

/-- Generalized covering map `p : (E, e₀) → (X, x₀)` in the sense of Fischer–Zastrow and Brazas:
`E` is a Peano space (connected and locally path-connected), `p e₀ = x₀`, and every pointed map
`g : (Z, z₀) → (X, x₀)` from a Peano space `Z` with `g_# π₁(Z, z₀) ≤ p_# π₁(E, e₀)` admits a unique
pointed continuous lift `gl : (Z, z₀) → (E, e₀)`. -/
def IsGeneralizedCoveringMap {X : Type u} {E : Type v}
    [TopologicalSpace X] [TopologicalSpace E]
    (p : C(E, X)) (e₀ : E) (x₀ : X) : Prop :=
  ∃ hp : p e₀ = x₀, ConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
    ∀ {Z : Type u} [TopologicalSpace Z] [ConnectedSpace Z] [LocallyPathConnectedSpace Z]
      (z₀ : Z) (g : C(Z, X)) (hg : g z₀ = x₀),
      (FundamentalGroup.mapOfEq g hg).range ≤ (FundamentalGroup.mapOfEq p hp).range →
      ∃! gl : C(Z, E), gl z₀ = e₀ ∧ p.comp gl = g

/-- Unfolding equivalence for `IsGeneralizedCoveringMap`. -/
@[simp, grind =]
theorem isGeneralizedCoveringMap_iff {X : Type u} {E : Type v}
    [TopologicalSpace X] [TopologicalSpace E]
    {p : C(E, X)} {e₀ : E} {x₀ : X} :
    IsGeneralizedCoveringMap p e₀ x₀ ↔
      ∃ hp : p e₀ = x₀, ConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
        ∀ {Z : Type u} [TopologicalSpace Z] [ConnectedSpace Z] [LocallyPathConnectedSpace Z]
          (z₀ : Z) (g : C(Z, X)) (hg : g z₀ = x₀),
          (FundamentalGroup.mapOfEq g hg).range ≤ (FundamentalGroup.mapOfEq p hp).range →
          ∃! gl : C(Z, E), gl z₀ = e₀ ∧ p.comp gl = g :=
  Iff.rfl

/-- A space `X` is homotopically Hausdorff relative to `H ≤ π₁(X, x₀)` if for every path
`α : Path x₀ x` and every `g ∉ H`, there is an open neighborhood `U` of `x` such that
`pathLoopSubgroup α U hx` is disjoint from the coset `g • H` (corresponding to `H g` in
path-concatenation order). -/
def IsHomotopicallyHausdorffRel (X : Type*) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃g : FundamentalGroup X x₀⦄, g ∉ H →
    ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U),
      Disjoint (pathLoopSubgroup α U hx : Set (FundamentalGroup X x₀))
        (g • (H : Set (FundamentalGroup X x₀)))

/-- Unfolding equivalence for `IsHomotopicallyHausdorffRel`. -/
@[simp, grind =]
theorem isHomotopicallyHausdorffRel_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsHomotopicallyHausdorffRel X x₀ H ↔
      ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃g : FundamentalGroup X x₀⦄, g ∉ H →
        ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U),
          Disjoint (pathLoopSubgroup α U hx : Set (FundamentalGroup X x₀))
            (g • (H : Set (FundamentalGroup X x₀))) :=
  Iff.rfl

/-- Elementwise characterization of `IsHomotopicallyHausdorffRel`: for every `α : Path x₀ x` and
`g ∉ H`, there is an open neighborhood `U` of `x` such that `g⁻¹ * d ∉ H` for all
`d ∈ pathLoopSubgroup α U hx`. -/
theorem isHomotopicallyHausdorffRel_iff_forall_notMem {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsHomotopicallyHausdorffRel X x₀ H ↔
      ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃g : FundamentalGroup X x₀⦄, g ∉ H →
        ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U),
          ∀ d ∈ pathLoopSubgroup α U hx, g⁻¹ * d ∉ H := by
  rw [isHomotopicallyHausdorffRel_iff]
  refine forall₃_congr fun x α g ↦ imp_congr_right fun _ ↦ exists₃_congr fun U _ hx ↦ ?_
  rw [disjoint_left]
  refine forall₂_congr fun d _ ↦ ?_
  rw [mem_smul_set]
  constructor
  · intro h hmem
    refine h ⟨g⁻¹ * d, hmem, ?_⟩
    change g * (g⁻¹ * d) = d
    group
  · intro h ⟨k, hk, hgk⟩
    have heq : g⁻¹ * d = k := by
      rw [← hgk]
      change g⁻¹ * (g * k) = k
      group
    exact h (heq ▸ hk)

/-- Right-multiplication form of `IsHomotopicallyHausdorffRel`: for every `α : Path x₀ x` and
`g ∉ H`, there is an open neighborhood `U` of `x` such that `d * g ∉ H` for all
`d ∈ pathLoopSubgroup α U hx`. -/
theorem isHomotopicallyHausdorffRel_iff_forall_mul_notMem {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsHomotopicallyHausdorffRel X x₀ H ↔
      ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃g : FundamentalGroup X x₀⦄, g ∉ H →
        ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U),
          ∀ d ∈ pathLoopSubgroup α U hx, d * g ∉ H := by
  rw [isHomotopicallyHausdorffRel_iff_forall_notMem]
  constructor
  · intro h x α g hg
    obtain ⟨U, hU, hx, hdisj⟩ := h α hg
    refine ⟨U, hU, hx, fun d hd hmem ↦ ?_⟩
    have hdinv : d⁻¹ ∈ pathLoopSubgroup α U hx := (pathLoopSubgroup α U hx).inv_mem hd
    refine hdisj d⁻¹ hdinv ?_
    rw [← mul_inv_rev]
    exact H.inv_mem hmem
  · intro h x α g hg
    obtain ⟨U, hU, hx, hdisj⟩ := h α hg
    refine ⟨U, hU, hx, fun d hd hmem ↦ ?_⟩
    have hdinv : d⁻¹ ∈ pathLoopSubgroup α U hx := (pathLoopSubgroup α U hx).inv_mem hd
    refine hdisj d⁻¹ hdinv ?_
    have heq : d⁻¹ * g = (g⁻¹ * d)⁻¹ := by
      rw [mul_inv_rev, inv_inv]
    rw [heq]
    exact H.inv_mem hmem

/-- A space `X` is homotopically path-Hausdorff relative to `H ≤ π₁(X, x₀)` if whenever
`α, β : Path x₀ x` satisfy `[α * β̄] ∉ H`, there exist a strict partition `0 = t₀ < t₁ < ⋯ < tₙ = 1`
of `I` and open sets `U₀, …, U_{n-1}` covering the segments of `α` such that every path
`γ : Path x₀ x` agreeing with `α` at all `tⱼ` and mapping `[tᵢ, t_{i+1}]` into `Uᵢ` also satisfies
`[γ * β̄] ∉ H`. -/
def IsHomotopicallyPathHausdorffRel (X : Type*) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∀ ⦃x : X⦄ (α β : Path x₀ x),
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans β.symm)) ∉ H →
    ∃ (n : ℕ) (t : Fin (n + 1) → I) (U : Fin n → Set X),
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      (∀ i, IsOpen (U i)) ∧
      (∀ i : Fin n, Set.MapsTo α (Set.Icc (t i.castSucc) (t i.succ)) (U i)) ∧
      ∀ (γ : Path x₀ x),
        (∀ i : Fin n, Set.MapsTo γ (Set.Icc (t i.castSucc) (t i.succ)) (U i)) →
        (∀ j : Fin (n + 1), γ (t j) = α (t j)) →
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans β.symm)) ∉ H

/-- Unfolding equivalence for `IsHomotopicallyPathHausdorffRel`. -/
@[simp, grind =]
theorem isHomotopicallyPathHausdorffRel_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsHomotopicallyPathHausdorffRel X x₀ H ↔
      ∀ ⦃x : X⦄ (α β : Path x₀ x),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans β.symm)) ∉ H →
        ∃ (n : ℕ) (t : Fin (n + 1) → I) (U : Fin n → Set X),
          StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
          (∀ i, IsOpen (U i)) ∧
          (∀ i : Fin n, Set.MapsTo α (Set.Icc (t i.castSucc) (t i.succ)) (U i)) ∧
          ∀ (γ : Path x₀ x),
            (∀ i : Fin n, Set.MapsTo γ (Set.Icc (t i.castSucc) (t i.succ)) (U i)) →
            (∀ j : Fin (n + 1), γ (t j) = α (t j)) →
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans β.symm)) ∉ H :=
  Iff.rfl

private theorem strictMono_subpartition_of_partition {n : ℕ} (part : unitInterval.Partition n) :
    ∃ (m : ℕ) (f : Fin (m + 1) → Fin (n + 1)) (g : Fin m → Fin n) (r : Fin (n + 1) → Fin (m + 1)),
      StrictMono (part.t ∘ f) ∧ f 0 = 0 ∧ f (Fin.last m) = Fin.last n ∧
      (∀ j : Fin (n + 1), part.t j = part.t (f (r j))) ∧
      (∀ i : Fin m, part.t (f i.castSucc) = part.t (g i).castSucc ∧
        part.t (f i.succ) = part.t (g i).succ) ∧
      (∀ k : Fin n, part.t k.castSucc < part.t k.succ →
        ∃ i : Fin m, g i = k) := by
  suffices hgen : ∀ (k : ℕ) (t : Fin (k + 1) → I), Monotone t → t 0 < t (Fin.last k) →
      ∃ (m : ℕ) (f : Fin (m + 1) → Fin (k + 1)) (g : Fin m → Fin k)
        (r : Fin (k + 1) → Fin (m + 1)),
        StrictMono (t ∘ f) ∧ f 0 = 0 ∧ f (Fin.last m) = Fin.last k ∧
        (∀ j : Fin (k + 1), t j = t (f (r j))) ∧
        (∀ i : Fin m, t (f i.castSucc) = t (g i).castSucc ∧
          t (f i.succ) = t (g i).succ) ∧
        (∀ p : Fin k, t p.castSucc < t p.succ → ∃ i : Fin m, g i = p) by
    refine hgen n part.t part.mono ?_
    rw [part.t_zero, part.t_last]
    exact zero_lt_one
  intro k
  induction k with
  | zero =>
    intro t _ hlt
    exact absurd hlt (lt_irrefl _)
  | succ k ih =>
    intro t hmono hlt
    have hcast_mono : Monotone (t ∘ Fin.castSucc) :=
      fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
    by_cases hlast : t (Fin.last k).castSucc = t (Fin.last (k + 1))
    · have hlt' : t 0 < t (Fin.last k).castSucc := hlast ▸ hlt
      obtain ⟨m, f₀, g₀, r₀, hstrict, hf₀0, hf₀last, hr₀, hseg, hbij⟩ :=
        ih (t ∘ Fin.castSucc) hcast_mono hlt'
      let f : Fin (m + 1) → Fin (k + 2) := fun j ↦
        if j = Fin.last m then Fin.last (k + 1) else (f₀ j).castSucc
      have htf : ∀ j, t (f j) = (t ∘ Fin.castSucc) (f₀ j) := by
        intro j
        dsimp only [f, Function.comp_apply]
        split_ifs with hj
        · rw [hj, hf₀last, hlast]
        · rfl
      have hcomp : t ∘ f = (t ∘ Fin.castSucc) ∘ f₀ := funext htf
      let r : Fin (k + 2) → Fin (m + 1) :=
        Fin.snoc r₀ (Fin.last m)
      refine ⟨m, f, fun i ↦ (g₀ i).castSucc, r, hcomp ▸ hstrict, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [f]
        have hne : (0 : Fin (m + 1)) ≠ Fin.last m := by
          intro heq
          have : (t ∘ Fin.castSucc) (f₀ 0) < (t ∘ Fin.castSucc) (f₀ (Fin.last m)) := by
            rw [hf₀0, hf₀last]
            exact hlt'
          rw [heq] at this
          exact lt_irrefl _ this
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hf₀0]
        rfl
      · simp [f]
      · intro j
        refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · dsimp only [r]
          rw [Fin.snoc_last, htf, hf₀last]
          exact hlast.symm
        · dsimp only [r]
          rw [Fin.snoc_castSucc, htf]
          exact hr₀ j₀
      · intro i
        rw [htf, htf]
        exact hseg i
      · intro p hp
        revert hp
        refine Fin.lastCases ?_ (fun p₀ ↦ ?_) p
        · intro hp
          have hp' : t (Fin.last k).castSucc < t (Fin.last (k + 1)) := by
            simpa only [Fin.succ_last] using hp
          exact absurd hlast hp'.ne
        · intro hp
          have hp' : (t ∘ Fin.castSucc) p₀.castSucc < (t ∘ Fin.castSucc) p₀.succ := by
            change t p₀.castSucc.castSucc < t p₀.succ.castSucc
            simpa only [Fin.val_castSucc, Fin.val_succ, Fin.castSucc_succ] using hp
          obtain ⟨i, hi⟩ := hbij p₀ hp'
          exact ⟨i, congrArg Fin.castSucc hi⟩
    · have hlt_step : t (Fin.last k).castSucc < t (Fin.last (k + 1)) :=
        lt_of_le_of_ne (hmono (Fin.castSucc_le_succ (Fin.last k))) hlast
      by_cases h0 : t 0 = t (Fin.last k).castSucc
      · refine ⟨1, ![0, Fin.last (k + 1)], fun _ ↦ Fin.last k,
          Fin.snoc (fun _ ↦ 0) 1, ?_, rfl, rfl, ?_, ?_, ?_⟩
        · rw [Fin.strictMono_iff_lt_succ]
          intro i
          fin_cases i
          simpa [h0] using hlt_step
        · intro j
          refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp
          · rw [Fin.snoc_castSucc]
            simp only [Matrix.cons_val_zero]
            exact le_antisymm (h0 ▸ hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j₀)))
              (hmono (Fin.zero_le _))
        · intro i
          fin_cases i
          exact ⟨h0, rfl⟩
        · intro p hp
          revert hp
          refine Fin.lastCases (fun _ ↦ ⟨0, rfl⟩) (fun p₀ hp ↦ ?_) p
          have hp_lt : t p₀.castSucc.castSucc < t p₀.succ.castSucc := by
            simpa only [Fin.castSucc_succ] using hp
          have hle1 : t p₀.succ.castSucc ≤ t (Fin.last k).castSucc :=
            hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
          have hle2 : t 0 ≤ t p₀.castSucc.castSucc := hmono (Fin.zero_le _)
          have hle3 : t p₀.castSucc.castSucc ≤ t p₀.succ.castSucc :=
            hmono (Fin.castSucc_le_castSucc_iff.mpr p₀.castSucc_le_succ)
          exact absurd (le_antisymm (hle3.trans (hle1.trans h0.symm.le)) hle2)
            (ne_of_lt (lt_of_lt_of_le hp_lt (hle1.trans h0.symm.le)))
      · have hlt' : t 0 < t (Fin.last k).castSucc :=
          lt_of_le_of_ne (hmono (Fin.zero_le _)) h0
        obtain ⟨m, f₀, g₀, r₀, hstrict, hf₀0, hf₀last, hr₀, hseg, hbij⟩ :=
          ih (t ∘ Fin.castSucc) hcast_mono hlt'
        let f : Fin (m + 2) → Fin (k + 2) :=
          Fin.snoc (fun j : Fin (m + 1) ↦ (f₀ j).castSucc) (Fin.last (k + 1))
        let g : Fin (m + 1) → Fin (k + 1) :=
          Fin.snoc (fun i : Fin m ↦ (g₀ i).castSucc) (Fin.last k)
        let r : Fin (k + 2) → Fin (m + 2) :=
          Fin.snoc (fun j₀ : Fin (k + 1) ↦ (r₀ j₀).castSucc) (Fin.last (m + 1))
        refine ⟨m + 1, f, g, r, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Fin.strictMono_iff_lt_succ]
          intro i
          refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
          · change t (f (Fin.last m).castSucc) < t (f (Fin.last m).succ)
            have h1 : f (Fin.last m).castSucc = (f₀ (Fin.last m)).castSucc :=
              Fin.snoc_castSucc _ _ (Fin.last m)
            have h2 : f (Fin.last m).succ = Fin.last (k + 1) := by
              rw [Fin.succ_last]; exact Fin.snoc_last _ _
            rw [h1, h2, hf₀last]
            exact hlt_step
          · dsimp only [f, Function.comp_apply]
            rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
            exact hstrict i₀.castSucc_lt_succ
        · dsimp only [f]
          rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hf₀0, Fin.castSucc_zero]
        · dsimp only [f]
          exact Fin.snoc_last _ _
        · intro j
          refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · dsimp only [r, f]
            rw [Fin.snoc_last, Fin.snoc_last]
          · dsimp only [r, f]
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hr₀ j₀
        · intro i
          refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
          · have h1 : f (Fin.last m).castSucc = (f₀ (Fin.last m)).castSucc :=
              Fin.snoc_castSucc _ _ (Fin.last m)
            have h2 : f (Fin.last m).succ = Fin.last (k + 1) := by
              rw [Fin.succ_last]; exact Fin.snoc_last _ _
            have h3 : g (Fin.last m) = Fin.last k := Fin.snoc_last _ _
            rw [h1, h2, h3, hf₀last, Fin.succ_last]
            exact ⟨rfl, rfl⟩
          · dsimp only [f, g]
            rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hseg i₀
        · intro p hp
          revert hp
          refine Fin.lastCases (fun _ ↦ ⟨Fin.last m, Fin.snoc_last _ _⟩) (fun p₀ hp ↦ ?_) p
          have hp' : (t ∘ Fin.castSucc) p₀.castSucc < (t ∘ Fin.castSucc) p₀.succ := by
            change t p₀.castSucc.castSucc < t p₀.succ.castSucc
            simpa only [Fin.castSucc_succ] using hp
          obtain ⟨i, hi⟩ := hbij p₀ hp'
          exact ⟨i.castSucc, by dsimp only [g]; rw [Fin.snoc_castSucc, hi]⟩

/-- Equivalent formulation of `IsHomotopicallyPathHausdorffRel` over monotone partitions
`unitInterval.Partition n` (eliminating zero-length intervals automatically when needed). -/
theorem isHomotopicallyPathHausdorffRel_iff_partition {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsHomotopicallyPathHausdorffRel X x₀ H ↔
      ∀ ⦃x : X⦄ (α β : Path x₀ x),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans β.symm)) ∉ H →
        ∃ (n : ℕ) (part : unitInterval.Partition n) (U : Fin n → Set X),
          (∀ i, IsOpen (U i)) ∧
          (∀ i : Fin n, Set.MapsTo α (Set.Icc (part.t i.castSucc) (part.t i.succ)) (U i)) ∧
          ∀ (γ : Path x₀ x),
            (∀ i : Fin n, Set.MapsTo γ (Set.Icc (part.t i.castSucc) (part.t i.succ)) (U i)) →
            (∀ j : Fin (n + 1), γ (part.t j) = α (part.t j)) →
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans β.symm)) ∉ H := by
  rw [isHomotopicallyPathHausdorffRel_iff]
  constructor
  · intro h x α β hαβ
    obtain ⟨n, t, U, hstrict, ht0, htn, hU_open, hαU, hγ⟩ := h α β hαβ
    exact ⟨n, ⟨t, hstrict.monotone, ht0, htn⟩, U, hU_open, hαU, hγ⟩
  · intro h x α β hαβ
    obtain ⟨n, part, U, hU_open, hαU, hγ⟩ := h α β hαβ
    obtain ⟨m, f, g, r, hstrict, hf0, hflast, hr, hseg, hbij⟩ :=
      strictMono_subpartition_of_partition part
    refine ⟨m, part.t ∘ f, fun i ↦ U (g i), hstrict, ?_, ?_, fun i ↦ hU_open (g i), ?_, ?_⟩
    · simp [hf0]
    · simp [hflast]
    · intro i
      dsimp only [Function.comp_apply]
      rw [(hseg i).1, (hseg i).2]
      exact hαU (g i)
    · intro γ hγ_maps hγ_pts
      apply hγ γ
      · intro k
        by_cases hk : part.t k.castSucc = part.t k.succ
        · intro s hs
          have hs_eq : s = part.t k.castSucc := le_antisymm (hk ▸ hs.2) hs.1
          have hpt : γ (part.t (f (r k.castSucc))) = α (part.t (f (r k.castSucc))) :=
            hγ_pts (r k.castSucc)
          rw [hs_eq, hr k.castSucc, hpt, ← hr k.castSucc]
          exact hαU k ⟨le_rfl, part.t_castSucc_le_succ k⟩
        · have hlt : part.t k.castSucc < part.t k.succ :=
            lt_of_le_of_ne (part.t_castSucc_le_succ k) hk
          obtain ⟨i, rfl⟩ := hbij k hlt
          have hmaps := hγ_maps i
          dsimp only [Function.comp_apply] at hmaps
          rwa [(hseg i).1, (hseg i).2] at hmaps
      · intro j
        rw [hr j]
        exact hγ_pts (r j)

/-- Every space that is homotopically path-Hausdorff relative to `H` is homotopically Hausdorff
relative to `H`. -/
theorem IsHomotopicallyPathHausdorffRel.isHomotopicallyHausdorffRel {X : Type*}
    [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (h : IsHomotopicallyPathHausdorffRel X x₀ H) :
    IsHomotopicallyHausdorffRel X x₀ H := by
  rw [isHomotopicallyHausdorffRel_iff_forall_notMem]
  intro x α g hg
  have hginv : g⁻¹ ∉ H := fun hmem ↦ hg (inv_inv g ▸ H.inv_mem hmem)
  obtain ⟨κ, hκ⟩ := Quotient.exists_rep g.toPath
  have hg_mk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk κ) = g :=
    congrArg CategoryTheory.End.of hκ
  let β : Path x₀ x := κ.trans α
  have hαβ_eq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans β.symm)) = g⁻¹ := by
    have hq : Path.Homotopic.Quotient.mk (α.trans β.symm) =
        (Path.Homotopic.Quotient.mk κ).symm := by
      simp only [β, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm]
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    rw [hq, fromPath_symm, hg_mk]
  have hαβ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans β.symm)) ∉ H := by
    rwa [hαβ_eq]
  obtain ⟨n, t, U, hstrict, ht0, htn, hU_open, hαU, hγ⟩ := h α β hαβ
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    have : (0 : I) = 1 := ht0.symm.trans htn
    exact zero_ne_one this
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hilast_succ : ilast.succ = Fin.last n := by
    ext
    change n - 1 + 1 = n
    omega
  have hxU : x ∈ U ilast := by
    have h1 : α (t ilast.succ) ∈ U ilast :=
      hαU ilast ⟨(hstrict ilast.castSucc_lt_succ).le, le_rfl⟩
    rwa [hilast_succ, htn, α.target] at h1
  refine ⟨U ilast, hU_open ilast, hxU, fun d hd hmem ↦ ?_⟩
  obtain ⟨δ, hδ, rfl⟩ := mem_pathLoopSubgroup_iff.mp hd
  let a : I := t ilast.castSucc
  have ha1 : (a : ℝ) < 1 := by
    have hlt : a < t ilast.succ := hstrict ilast.castSucc_lt_succ
    rwa [hilast_succ, htn] at hlt
  let seg : Path (α a) x := (α.subpath a 1).cast rfl α.target.symm
  let segδ : Path (α a) x := seg.trans δ
  let φ : ℝ → X := fun s ↦
    if s ≤ a then α.extend s else segδ.extend ((s - a) / (1 - a))
  have hφ_cont : Continuous φ := by
    refine Continuous.if_le α.continuous_extend (segδ.continuous_extend.comp (by fun_prop))
      continuous_id continuous_const ?_
    rintro s rfl
    simp [α.extend_apply a.2]
  let γ : Path x₀ x :=
    { toFun := fun s ↦ φ s
      continuous_toFun := hφ_cont.comp continuous_subtype_val
      source' := by
        simp [φ, a.2.1]
      target' := by
        have hnot : ¬ ((1 : ℝ) ≤ a) := not_le.mpr ha1
        have hdiv : ((1 : ℝ) - a) / (1 - a) = 1 := div_self (sub_ne_zero.mpr ha1.ne')
        simp [φ, hnot, hdiv] }
  have hγ_maps : ∀ i : Fin n, Set.MapsTo γ (Set.Icc (t i.castSucc) (t i.succ)) (U i) := by
    intro i s hs
    by_cases hi : i = ilast
    · subst hi
      by_cases hsa : (s : ℝ) ≤ a
      · change φ s ∈ U ilast
        simp only [φ, hsa, ite_true, α.extend_apply s.2]
        exact hαU ilast hs
      · change φ s ∈ U ilast
        simp only [φ, hsa, ite_false]
        have hmem_I : ((s : ℝ) - a) / (1 - a) ∈ I :=
          ⟨div_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr a.2.2),
           (div_le_one (sub_pos.mpr ha1)).mpr (sub_le_sub_right s.2.2 _)⟩
        rw [segδ.extend_apply hmem_I]
        let u : I := ⟨((s : ℝ) - a) / (1 - a), hmem_I⟩
        change seg.trans δ u ∈ U ilast
        rw [Path.trans_apply]
        split_ifs with hu
        · simp only [seg, Path.cast_coe, Path.coe_subpath, Function.comp_apply]
          apply hαU ilast
          rw [hilast_succ, htn]
          refine ⟨?_, unitInterval.le_one _⟩
          have hu_mem : 2 * (u : ℝ) ∈ I := ⟨by linarith [u.2.1], by linarith⟩
          have hconv : (a : ℝ) ≤ ((Icc.convexComb a 1 ⟨2 * (u : ℝ), hu_mem⟩ : I) : ℝ) := by
            rw [Icc.coe_convexComb]
            simp only [Icc.coe_one]
            nlinarith [a.2.2, u.2.1]
          exact hconv
        · exact hδ _
    · have hi_le : i.succ ≤ ilast.castSucc := by
        have hlt_val : i.val < n - 1 :=
          lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) (fun heq ↦ hi (Fin.ext heq))
        exact Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt_val)
      have hsa : (s : ℝ) ≤ a := le_trans hs.2 (hstrict.monotone hi_le)
      change φ s ∈ U i
      simp only [φ, hsa, ite_true, α.extend_apply s.2]
      exact hαU i hs
  have hγ_pts : ∀ j : Fin (n + 1), γ (t j) = α (t j) := by
    intro j
    by_cases hj : j = Fin.last n
    · rw [hj, htn, γ.target, α.target]
    · have hj_le : j ≤ ilast.castSucc := by
        have hlt_val : j.val < n :=
          lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun heq ↦ hj (Fin.ext heq))
        exact Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt hlt_val)
      have hta : (t j : ℝ) ≤ a := hstrict.monotone hj_le
      change φ (t j) = α (t j)
      simp [φ, hta, α.extend_apply (t j).2]
  have hγ_hom : γ.Homotopic (α.trans δ) := by
    have hγ_a : γ a = α a := by
      change φ a = α a
      simp [φ, α.extend_apply a.2]
    have hsub1 : (γ.subpath 0 a).Homotopic ((α.subpath 0 a).cast (by simp) hγ_a) := by
      have heq_path : γ.subpath 0 a = (α.subpath 0 a).cast (by simp) hγ_a := by
        ext u
        simp only [Path.cast_coe, Path.coe_subpath, Function.comp_apply]
        have hu_le : ((Icc.convexComb 0 a u : I) : ℝ) ≤ a := by
          rw [Icc.coe_convexComb]
          simp only [Icc.coe_zero, mul_zero, zero_add]
          exact mul_le_of_le_one_left a.2.1 u.2.2
        change φ (Icc.convexComb 0 a u) = α (Icc.convexComb 0 a u)
        simp only [φ, hu_le, ite_true]
        exact α.extend_apply (Icc.convexComb 0 a u).2
      rw [heq_path]
    have hsub2 : (γ.subpath a 1).Homotopic (segδ.cast hγ_a γ.target) := by
      have heq_path : γ.subpath a 1 = segδ.cast hγ_a γ.target := by
        ext u
        simp only [Path.cast_coe, Path.coe_subpath, Function.comp_apply]
        by_cases hu0 : u = 0
        · subst hu0
          simp [hγ_a]
        · have hu_pos : (0 : ℝ) < u := lt_of_le_of_ne u.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr hu0))
          have hconv_gt : (a : ℝ) < (Icc.convexComb a 1 u : I) := by
            rw [Icc.coe_convexComb]
            have h1 : (1 - (u : ℝ)) * a + u * 1 = a + u * (1 - a) := by ring
            simp only [Icc.coe_one]
            rw [h1]
            linarith [mul_pos hu_pos (sub_pos.mpr ha1)]
          have hnot : ¬ (((Icc.convexComb a 1 u : I) : ℝ) ≤ a) := not_le.mpr hconv_gt
          change φ (Icc.convexComb a 1 u) = segδ u
          simp only [φ, hnot, ite_false]
          have hcalc : (((Icc.convexComb a 1 u : I) : ℝ) - a) / (1 - a) = u := by
            rw [Icc.coe_convexComb]
            simp only [Icc.coe_one]
            have hne : (1 : ℝ) - a ≠ 0 := sub_ne_zero.mpr ha1.ne'
            field_simp [hne]
            ring
          rw [hcalc, segδ.extend_apply u.2]
      rw [heq_path]
    have hq_eq : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk (α.trans δ) := by
      have h1 : Path.Homotopic.Quotient.mk (γ.subpath 0 1) =
          (Path.Homotopic.Quotient.mk (γ.subpath 0 a)).trans
            (Path.Homotopic.Quotient.mk (γ.subpath a 1)) :=
        (Path.Homotopic.mk_subpath_trans_mk_subpath γ 0 a 1).symm
      rw [Path.Homotopic.Quotient.eq.mpr hsub1, Path.Homotopic.Quotient.eq.mpr hsub2] at h1
      have hcast_lhs :
          (Path.Homotopic.Quotient.mk (γ.subpath 0 1)).cast γ.source.symm γ.target.symm =
          Path.Homotopic.Quotient.mk γ := by
        rw [Path.Homotopic.Quotient.subpath_zero_one, Path.Homotopic.Quotient.cast_cast,
          Path.Homotopic.Quotient.cast_rfl_rfl]
      rw [← hcast_lhs, h1]
      have hα_split : Path.Homotopic.Quotient.mk α =
          (Path.Homotopic.Quotient.mk ((α.subpath 0 a).cast α.source.symm rfl)).trans
            (Path.Homotopic.Quotient.mk seg) := by
        have hsplit := (Path.Homotopic.Quotient.subpath_cast_trans α 0 a 1 α.source.symm rfl
          α.target.symm).symm
        have hfull : Path.Homotopic.Quotient.mk ((α.subpath 0 1).cast α.source.symm α.target.symm) =
            Path.Homotopic.Quotient.mk α := by
          rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.subpath_zero_one,
            Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
        rw [← hfull]
        exact hsplit
      rw [Path.Homotopic.Quotient.mk_trans, hα_split, Path.Homotopic.Quotient.trans_assoc]
      change ((Path.Homotopic.Quotient.mk ((α.subpath 0 a).cast (by simp) hγ_a)).trans
          (Path.Homotopic.Quotient.mk (segδ.cast hγ_a γ.target))).cast
          γ.source.symm γ.target.symm =
        (Path.Homotopic.Quotient.mk ((α.subpath 0 a).cast α.source.symm rfl)).trans
          ((Path.Homotopic.Quotient.mk seg).trans (Path.Homotopic.Quotient.mk δ))
      rw [← Path.Homotopic.Quotient.mk_trans seg δ, ← Path.Homotopic.Quotient.mk_trans]
      apply eq_of_heq
      refine (Path.Homotopic.Quotient.cast_heq γ.source.symm γ.target.symm).trans ?_
      rw [← Path.Homotopic.Quotient.mk_trans]
      apply Path.Homotopic.hpath_hext
      intro s
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl
    exact Path.Homotopic.Quotient.exact hq_eq
  refine hγ γ hγ_maps hγ_pts ?_
  have hloop_eq : Path.Homotopic.Quotient.mk (γ.trans β.symm) =
      (Path.Homotopic.Quotient.mk ((α.trans δ).trans α.symm)).trans
        (Path.Homotopic.Quotient.mk κ).symm := by
    rw [Path.Homotopic.Quotient.eq.mpr (hγ_hom.hcomp (.refl β.symm))]
    simp only [β, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  have hfg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans β.symm)) =
      g⁻¹ * FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((α.trans δ).trans α.symm)) := by
    rw [hloop_eq, fromPath_trans, fromPath_symm, hg_mk]
  rwa [hfg]

/-- `H`-small loop transfer at `x₀`: for every path `α : Path x₀ x` and every open neighborhood
`U` of `x₀`, there exists an open neighborhood `V` of `x` such that `pathLoopSubgroup α V hx` is
contained in `openLoopSubgroup U hx₀ * H` (corresponding to `H i_# π₁(U, x₀)` in path order). -/
def IsHSLTAt (X : Type*) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃U : Set X⦄, IsOpen U → ∀ (hx₀ : x₀ ∈ U),
    ∃ (V : Set X) (_ : IsOpen V) (hx : x ∈ V),
      (pathLoopSubgroup α V hx : Set (FundamentalGroup X x₀)) ⊆
        (openLoopSubgroup U hx₀ : Set (FundamentalGroup X x₀)) *
          (H : Set (FundamentalGroup X x₀))

/-- Unfolding equivalence for `IsHSLTAt`. -/
@[simp, grind =]
theorem isHSLTAt_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsHSLTAt X x₀ H ↔
      ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃U : Set X⦄, IsOpen U → ∀ (hx₀ : x₀ ∈ U),
        ∃ (V : Set X) (_ : IsOpen V) (hx : x ∈ V),
          (pathLoopSubgroup α V hx : Set (FundamentalGroup X x₀)) ⊆
            (openLoopSubgroup U hx₀ : Set (FundamentalGroup X x₀)) *
              (H : Set (FundamentalGroup X x₀)) :=
  Iff.rfl

/-- `H`-small loop transfer (`H-SLT`) space: for every path `δ : Path x₀ x`, `X` is `H_δ`-SLT at
`x`. -/
def IsHSLT (X : Type*) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∀ ⦃x : X⦄ (δ : Path x₀ x), IsHSLTAt X x (FundamentalGroup.basepointChangeSubgroup δ H)

/-- Unfolding equivalence for `IsHSLT`. -/
@[simp, grind =]
theorem isHSLT_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsHSLT X x₀ H ↔
      ∀ ⦃x : X⦄ (δ : Path x₀ x), IsHSLTAt X x (FundamentalGroup.basepointChangeSubgroup δ H) :=
  Iff.rfl

/-- If `X` is `H-SLT`, then `X` is `H-SLT` at the basepoint `x₀`. -/
theorem IsHSLT.isHSLTAt {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (h : IsHSLT X x₀ H) : IsHSLTAt X x₀ H := by
  simpa [basepointChangeSubgroup_refl] using h (Path.refl x₀)

/-- If `X` is `H-SLT`, then `X` is `H_δ`-SLT at `x` for every path `δ : Path x₀ x`. -/
theorem IsHSLT.basepointChange {X : Type*} [TopologicalSpace X] {x₀ x : X}
    {H : Subgroup (FundamentalGroup X x₀)} (h : IsHSLT X x₀ H) (δ : Path x₀ x) :
    IsHSLT X x (FundamentalGroup.basepointChangeSubgroup δ H) := by
  intro y η
  rw [← basepointChangeSubgroup_trans]
  exact h (δ.trans η)

/-- Small loop transfer (`SLT`) at `x₀`, the special case `H = ⊥` of `IsHSLTAt`. -/
abbrev IsSLTAt (X : Type*) [TopologicalSpace X] (x₀ : X) : Prop :=
  IsHSLTAt X x₀ ⊥

/-- Small loop transfer (`SLT`) space, the special case `H = ⊥` of `IsHSLT`. -/
abbrev IsSLT (X : Type*) [TopologicalSpace X] (x₀ : X) : Prop :=
  IsHSLT X x₀ ⊥

/-- Strong `H`-small loop transfer at `x₀`: for every `x : X` and open neighborhood `U` of `x₀`,
there exists an open neighborhood `V` of `x` (independent of `α`) such that
`pathLoopSubgroup α V hx ⊆ openLoopSubgroup U hx₀ * H` for every path `α : Path x₀ x`. -/
def IsStrongHSLTAt (X : Type*) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∀ (x : X) ⦃U : Set X⦄, IsOpen U → ∀ (hx₀ : x₀ ∈ U),
    ∃ (V : Set X) (_ : IsOpen V) (hx : x ∈ V), ∀ (α : Path x₀ x),
      (pathLoopSubgroup α V hx : Set (FundamentalGroup X x₀)) ⊆
        (openLoopSubgroup U hx₀ : Set (FundamentalGroup X x₀)) *
          (H : Set (FundamentalGroup X x₀))

/-- Unfolding equivalence for `IsStrongHSLTAt`. -/
@[simp, grind =]
theorem isStrongHSLTAt_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsStrongHSLTAt X x₀ H ↔
      ∀ (x : X) ⦃U : Set X⦄, IsOpen U → ∀ (hx₀ : x₀ ∈ U),
        ∃ (V : Set X) (_ : IsOpen V) (hx : x ∈ V), ∀ (α : Path x₀ x),
          (pathLoopSubgroup α V hx : Set (FundamentalGroup X x₀)) ⊆
            (openLoopSubgroup U hx₀ : Set (FundamentalGroup X x₀)) *
              (H : Set (FundamentalGroup X x₀)) :=
  Iff.rfl

/-- Strong `H`-small loop transfer (`strong H-SLT`) space: for every path `δ : Path x₀ x`, `X` is
strong `H_δ`-SLT at `x`. -/
def IsStrongHSLT (X : Type*) [TopologicalSpace X] (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∀ ⦃x : X⦄ (δ : Path x₀ x), IsStrongHSLTAt X x (FundamentalGroup.basepointChangeSubgroup δ H)

/-- Unfolding equivalence for `IsStrongHSLT`. -/
@[simp, grind =]
theorem isStrongHSLT_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsStrongHSLT X x₀ H ↔
      ∀ ⦃x : X⦄ (δ : Path x₀ x),
        IsStrongHSLTAt X x (FundamentalGroup.basepointChangeSubgroup δ H) :=
  Iff.rfl

/-- If `X` is strong `H-SLT`, then `X` is strong `H-SLT` at the basepoint `x₀`. -/
theorem IsStrongHSLT.isStrongHSLTAt {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (h : IsStrongHSLT X x₀ H) : IsStrongHSLTAt X x₀ H := by
  simpa [basepointChangeSubgroup_refl] using h (Path.refl x₀)

/-- If `X` is strong `H-SLT`, then `X` is strong `H_δ`-SLT at `x` for every `δ : Path x₀ x`. -/
theorem IsStrongHSLT.basepointChange {X : Type*} [TopologicalSpace X] {x₀ x : X}
    {H : Subgroup (FundamentalGroup X x₀)} (h : IsStrongHSLT X x₀ H) (δ : Path x₀ x) :
    IsStrongHSLT X x (FundamentalGroup.basepointChangeSubgroup δ H) := by
  intro y η
  rw [← basepointChangeSubgroup_trans]
  exact h (δ.trans η)

/-- Strong `H-SLT` at `x₀` implies `H-SLT` at `x₀`. -/
theorem IsStrongHSLTAt.isHSLTAt {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (h : IsStrongHSLTAt X x₀ H) : IsHSLTAt X x₀ H := by
  intro x α U hU hx₀
  obtain ⟨V, hV, hxV, hsub⟩ := h x hU hx₀
  exact ⟨V, hV, hxV, hsub α⟩

/-- Strong `H-SLT` implies `H-SLT`. -/
theorem IsStrongHSLT.isHSLT {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (h : IsStrongHSLT X x₀ H) : IsHSLT X x₀ H :=
  fun _ δ ↦ (h δ).isHSLTAt

/-- Strong small loop transfer (`strong SLT`) at `x₀`, the special case `H = ⊥` of
`IsStrongHSLTAt`. -/
abbrev IsStrongSLTAt (X : Type*) [TopologicalSpace X] (x₀ : X) : Prop :=
  IsStrongHSLTAt X x₀ ⊥

/-- Strong small loop transfer (`strong SLT`) space, the special case `H = ⊥` of `IsStrongHSLT`. -/
abbrev IsStrongSLT (X : Type*) [TopologicalSpace X] (x₀ : X) : Prop :=
  IsStrongHSLT X x₀ ⊥

/-- Locally quasinormal subgroup: `H ≤ π₁(X, x₀)` is locally quasinormal if for every path
`α : Path x₀ x` and every open neighborhood `U` of `x`, there is an open neighborhood `V ⊆ U` of
`x` such that `H` and `pathLoopSubgroup α V hx` commute as sets (`H * π(α, V) = π(α, V) * H`). -/
def IsLocallyQuasinormal {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃U : Set X⦄, IsOpen U → x ∈ U →
    ∃ (V : Set X) (_ : IsOpen V) (hx : x ∈ V), V ⊆ U ∧
      (H : Set (FundamentalGroup X x₀)) *
        (pathLoopSubgroup α V hx : Set (FundamentalGroup X x₀)) =
      (pathLoopSubgroup α V hx : Set (FundamentalGroup X x₀)) *
        (H : Set (FundamentalGroup X x₀))

/-- Unfolding equivalence for `IsLocallyQuasinormal`. -/
@[simp, grind =]
theorem isLocallyQuasinormal_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsLocallyQuasinormal H ↔
      ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃U : Set X⦄, IsOpen U → x ∈ U →
        ∃ (V : Set X) (_ : IsOpen V) (hx : x ∈ V), V ⊆ U ∧
          (H : Set (FundamentalGroup X x₀)) *
            (pathLoopSubgroup α V hx : Set (FundamentalGroup X x₀)) =
          (pathLoopSubgroup α V hx : Set (FundamentalGroup X x₀)) *
            (H : Set (FundamentalGroup X x₀)) :=
  Iff.rfl

/-- Every normal subgroup of `π₁(X, x₀)` is locally quasinormal. -/
theorem IsLocallyQuasinormal.of_normal {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (hH : H.Normal) :
    IsLocallyQuasinormal H := by
  intro x α U hU hx
  refine ⟨U, hU, hx, Subset.rfl, ?_⟩
  ext g
  simp only [Set.mem_mul, SetLike.mem_coe]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨k, hk, k⁻¹ * h * k, by simpa [mul_assoc] using hH.conj_mem' h hh k, by group⟩
  · rintro ⟨k, hk, h, hh, rfl⟩
    exact ⟨k * h * k⁻¹, hH.conj_mem h hh k, k, hk, by group⟩

/-- The trivial subgroup `⊥ ≤ π₁(X, x₀)` is locally quasinormal. -/
theorem isLocallyQuasinormal_bot {X : Type*} [TopologicalSpace X] (x₀ : X) :
    IsLocallyQuasinormal (⊥ : Subgroup (FundamentalGroup X x₀)) :=
  IsLocallyQuasinormal.of_normal Subgroup.normal_bot

private theorem basepointChangeSubgroup_coe_eq_image {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (α : Path x₀ x) (K : Subgroup (FundamentalGroup X x₀)) :
    (FundamentalGroup.basepointChangeSubgroup α K : Set (FundamentalGroup X x)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath α ''
        (K : Set (FundamentalGroup X x₀)) := by
  ext g
  rw [SetLike.mem_coe, FundamentalGroup.mem_basepointChangeSubgroup_iff, Set.mem_image]
  constructor
  · intro hg
    refine ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm g, hg, ?_⟩
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath α).apply_symm_apply g
  · rintro ⟨k, hk, rfl⟩
    exact (MulEquiv.symm_apply_apply (FundamentalGroup.fundamentalGroupMulEquivOfPath α) k).symm ▸
      hk

/-- Basepoint-change invariance of local quasinormality: if `H ≤ π₁(X, x₀)` is locally
quasinormal, then `H_α` is locally quasinormal in `π₁(X, x)` for every path `α : Path x₀ x`. -/
theorem IsLocallyQuasinormal.basepointChange {X : Type*} [TopologicalSpace X] {x₀ x : X}
    {H : Subgroup (FundamentalGroup X x₀)} (hH : IsLocallyQuasinormal H) (α : Path x₀ x) :
    IsLocallyQuasinormal (FundamentalGroup.basepointChangeSubgroup α H) := by
  intro y δ U hU hy
  obtain ⟨V, hV, hyV, hVU, hcomm⟩ := hH (α.trans δ) hU hy
  refine ⟨V, hV, hyV, hVU, ?_⟩
  rw [← basepointChangeSubgroup_pathLoopSubgroup α δ V hyV]
  let φ := FundamentalGroup.fundamentalGroupMulEquivOfPath α
  rw [basepointChangeSubgroup_coe_eq_image, basepointChangeSubgroup_coe_eq_image]
  rw [← Set.image_mul φ, ← Set.image_mul φ, hcomm]

/-- Local open-loop commutation at the endpoint of `α : Path x₀ x`: for a locally quasinormal
subgroup `H` and open neighborhood `U` of `x`, there is an open neighborhood `V ⊆ U` of `x` such
that `H_α` and `openLoopSubgroup V hxV` commute. -/
theorem IsLocallyQuasinormal.exists_openLoopSubgroup_mul_comm {X : Type*} [TopologicalSpace X]
    {x₀ x : X} {H : Subgroup (FundamentalGroup X x₀)} (hH : IsLocallyQuasinormal H)
    (α : Path x₀ x) {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ (V : Set X) (_ : IsOpen V) (hxV : x ∈ V), V ⊆ U ∧
      (FundamentalGroup.basepointChangeSubgroup α H : Set (FundamentalGroup X x)) *
        (openLoopSubgroup V hxV : Set (FundamentalGroup X x)) =
      (openLoopSubgroup V hxV : Set (FundamentalGroup X x)) *
        (FundamentalGroup.basepointChangeSubgroup α H : Set (FundamentalGroup X x)) := by
  obtain ⟨V, hV, hxV, hVU, hcomm⟩ := (hH.basepointChange α) (Path.refl x) hU hx
  rw [pathLoopSubgroup_refl] at hcomm
  exact ⟨V, hV, hxV, hVU, hcomm⟩

/-- Specialization of `IsLocallyQuasinormal.exists_openLoopSubgroup_mul_comm` at the basepoint
`x₀`. -/
theorem IsLocallyQuasinormal.exists_openLoopSubgroup_mul_comm_base {X : Type*} [TopologicalSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} (hH : IsLocallyQuasinormal H)
    {U : Set X} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ (V : Set X) (_ : IsOpen V) (hxV : x₀ ∈ V), V ⊆ U ∧
      (H : Set (FundamentalGroup X x₀)) *
        (openLoopSubgroup V hxV : Set (FundamentalGroup X x₀)) =
      (openLoopSubgroup V hxV : Set (FundamentalGroup X x₀)) *
        (H : Set (FundamentalGroup X x₀)) := by
  simpa [basepointChangeSubgroup_refl] using
    hH.exists_openLoopSubgroup_mul_comm (Path.refl x₀) hU hx₀

/-- Product subgroup `K * H` associated to two permutable subgroups `H, K ≤ G` satisfying
`(H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)`. -/
def mul_subgroup_of_comm {G : Type*} [Group G] (H K : Subgroup G)
    (hcomm : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) : Subgroup G where
  carrier := (K : Set G) * (H : Set G)
  one_mem' := ⟨1, K.one_mem, 1, H.one_mem, mul_one 1⟩
  mul_mem' := by
    rintro _ _ ⟨k₁, hk₁, h₁, hh₁, rfl⟩ ⟨k₂, hk₂, h₂, hh₂, rfl⟩
    have hmid : h₁ * k₂ ∈ (K : Set G) * (H : Set G) := by
      rw [← hcomm]
      exact ⟨h₁, hh₁, k₂, hk₂, rfl⟩
    obtain ⟨k', hk', h', hh', hmid_eq⟩ := hmid
    refine ⟨k₁ * k', K.mul_mem hk₁ hk', h' * h₂, H.mul_mem hh' hh₂, ?_⟩
    have hmid_eq' : k' * h' = h₁ * k₂ := hmid_eq
    calc
      (k₁ * k') * (h' * h₂) = k₁ * (k' * h') * h₂ := by group
      _ = k₁ * (h₁ * k₂) * h₂ := by rw [hmid_eq']
      _ = (k₁ * h₁) * (k₂ * h₂) := by group
  inv_mem' := by
    rintro _ ⟨k, hk, h, hh, rfl⟩
    have hinv : h⁻¹ * k⁻¹ ∈ (K : Set G) * (H : Set G) := by
      rw [← hcomm]
      exact ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, rfl⟩
    simpa [mul_inv_rev] using hinv

/-- Membership in `mul_subgroup_of_comm H K hcomm` unfolds to `(K : Set G) * (H : Set G)`. -/
@[simp, grind =]
theorem mem_mul_subgroup_of_comm_iff {G : Type*} [Group G] (H K : Subgroup G)
    (hcomm : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) {g : G} :
    g ∈ mul_subgroup_of_comm H K hcomm ↔ g ∈ (K : Set G) * (H : Set G) :=
  Iff.rfl

/-- Alternative membership in `mul_subgroup_of_comm H K hcomm` as `(H : Set G) * (K : Set G)`. -/
theorem mem_mul_subgroup_of_comm_iff' {G : Type*} [Group G] (H K : Subgroup G)
    (hcomm : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) {g : G} :
    g ∈ mul_subgroup_of_comm H K hcomm ↔ g ∈ (H : Set G) * (K : Set G) := by
  rw [mem_mul_subgroup_of_comm_iff, hcomm]

end Papers.arxiv_2302_13746
