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

public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2302_13746.BackgroundTheorems
public import Papers.arxiv_2302_13746.LocallyQuasinormal
public import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.WedgeSum
import Mathlib.Tactic.Group
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Topologized Standard Construction and Locally Quasinormal Subgroups: Quotient Topology
Comparisons, Path-Spanier Examples, and Intended-Domain Witnesses

This module formalizes the quotient-versus-whisker closedness and unique path-lifting corollaries,
the local quasinormality of path-Spanier subgroups, a concrete non-normal locally quasinormal
path-Spanier subgroup on the figure-eight space `S¹ ∨ S¹`, and intended-domain joint consistency
witnesses (including the non-semilocally-simply-connected Peano topological group `ℕ → Circle`) for
Zeynal Pashaei, Necat Gorentas, and Roghayeh Abdi,
*"Topologized standard construction and locally quasinormal subgroups"* (`arXiv:2302.13746`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_13746.isClosed_whisker_of_isClosed_qtop`,
  `isClosed_qtop_basepointChange_iff_isClosed_whisker`,
  `isClosed_qtop_iff_isClosed_whisker`: equivalence between closedness of `H_α` in
  `π₁^{qtop}(X, x)` and closedness in `π₁^{wh}(X, x)` for locally path-connected `H`-SLT spaces
  with locally quasinormal `H`.
* `Papers.arxiv_2302_13746.isClosed_qtop_basepointChange_iff_hasUniquePathLifting`,
  `isClosed_qtop_iff_hasUniquePathLifting`: equivalence between closedness of `H_α` in
  `π₁^{qtop}(X, x)` and the unique path-lifting property of `whiskerProj x H_α`.
* `Papers.arxiv_2302_13746.isLocallyQuasinormal_pathSpanierSubgroup`: every path-Spanier subgroup
  associated to a path open cover is locally quasinormal.
* `Papers.arxiv_2302_13746.FigureEight`, `figureEightBase`, `figureEightIndexThreeSubgroup`,
  `figureEightPathCover`, `figureEightLocallyQuasinormalSubgroup`,
  `isPathOpenCover_figureEightPathCover`,
  `isLocallyQuasinormal_figureEightLocallyQuasinormalSubgroup`,
  `not_normal_figureEightLocallyQuasinormalSubgroup`: explicit non-normal locally quasinormal
  path-Spanier subgroup on `S¹ ∨ S¹`.
* `Papers.arxiv_2302_13746.figureEight_joint_main_hypotheses_and_conclusions`: simultaneous
  verification on `(FigureEight, figureEightBase, figureEightLocallyQuasinormalSubgroup)` of the
  Peano hypotheses, non-normal local quasinormality, strong `H`-SLT, relative homotopical (path-)
  Hausdorffness, closedness in `π₁^{qtop}` and `π₁^{wh}`, unique path lifting, generalized
  covering projection, and coincidence of lasso and whisker topologies along all paths.
* `Papers.arxiv_2302_13746.InfiniteTorus`, `infiniteTorusBase`, `isStrongSLT_infiniteTorus`,
  `not_semilocallySimplyConnectedSpace_infiniteTorus`,
  `smallLoopGroup_eq_spanierGroup_infiniteTorus`,
  `infiniteTorus_joint_peano_strongSLT_witness`: Peano topological group witness `ℕ → Circle`
  that is strong SLT without being semilocally simply connected, satisfying
  `π₁^s(ℕ → Circle, 1) = π₁^{sp}(ℕ → Circle, 1)`.

## Source correspondence

* Section 3 (`main.tex` lines 400–406, Corollary 3.8):
  `isClosed_whisker_of_isClosed_qtop`, `isClosed_qtop_basepointChange_iff_isClosed_whisker`,
  `isClosed_qtop_iff_isClosed_whisker`.
* Section 3 (`main.tex` lines 410–419, Corollary 3.9):
  `isClosed_qtop_basepointChange_iff_hasUniquePathLifting`,
  `isClosed_qtop_iff_hasUniquePathLifting`.
* Section 3 (`main.tex` lines 470–472, Example 3.14):
  `isLocallyQuasinormal_pathSpanierSubgroup`, `figureEightLocallyQuasinormalSubgroup`,
  `isLocallyQuasinormal_figureEightLocallyQuasinormalSubgroup`,
  `not_normal_figureEightLocallyQuasinormalSubgroup`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped Pointwise unitInterval
open Set Filter Topology TauCeti

namespace Papers.arxiv_2302_13746

/-! ### Closedness in `π₁^{qtop}` versus `π₁^{wh}` and unique path lifting -/

/-- Unconditional forward comparison: every subgroup `K ≤ π₁(X, x)` that is closed in
`π₁^{qtop}(X, x)` is also closed in `π₁^{wh}(X, x)`. -/
theorem isClosed_whisker_of_isClosed_qtop
    {X : Type*} [TopologicalSpace X] {x : X} {K : Subgroup (FundamentalGroup X x)}
    (h : IsClosed[qtopTopology x] (K : Set (FundamentalGroup X x))) :
    IsClosed[whiskerGroupTopology x] (K : Set (FundamentalGroup X x)) :=
  isClosed_whisker_of_isHomotopicallyHausdorffRel
    (isHomotopicallyPathHausdorffRel_of_isClosed_qtop h).isHomotopicallyHausdorffRel

/-- In a locally path-connected `H`-SLT space `X` with locally quasinormal subgroup
`H ≤ π₁(X, x₀)`, the transported subgroup `H_α` along any path `α : Path x₀ x` is closed in
`π₁^{qtop}(X, x)` if and only if `H_α` is closed in `π₁^{wh}(X, x)`. -/
theorem isClosed_qtop_basepointChange_iff_isClosed_whisker
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)}
    (hSLT : IsHSLT X x₀ H) (hQN : IsLocallyQuasinormal H) {x : X} (α : Path x₀ x) :
    IsClosed[qtopTopology x]
        (FundamentalGroup.basepointChangeSubgroup α H : Set (FundamentalGroup X x)) ↔
      IsClosed[whiskerGroupTopology x]
        (FundamentalGroup.basepointChangeSubgroup α H : Set (FundamentalGroup X x)) :=
  ⟨isClosed_whisker_of_isClosed_qtop, fun hwh ↦
    isClosed_qtop_of_isHomotopicallyPathHausdorffRel
      (isHomotopicallyPathHausdorffRel_basepointChange hQN hSLT α
        ((isHomotopicallyHausdorffRel_basepointChange_iff_isClosed_whisker hSLT α).mpr hwh))⟩

/-- Basepoint specialization: in a locally path-connected space `X` that is `H`-SLT at `x₀` with
locally quasinormal `H ≤ π₁(X, x₀)`, `H` is closed in `π₁^{qtop}(X, x₀)` if and only if `H` is
closed in `π₁^{wh}(X, x₀)`. -/
theorem isClosed_qtop_iff_isClosed_whisker
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)}
    (hSLT : IsHSLTAt X x₀ H) (hQN : IsLocallyQuasinormal H) :
    IsClosed[qtopTopology x₀] (H : Set (FundamentalGroup X x₀)) ↔
      IsClosed[whiskerGroupTopology x₀] (H : Set (FundamentalGroup X x₀)) :=
  ⟨isClosed_whisker_of_isClosed_qtop, fun hwh ↦
    isClosed_qtop_of_isHomotopicallyPathHausdorffRel
      (isHomotopicallyPathHausdorffRel_of_isHomotopicallyHausdorffRel hSLT hQN
        (isHomotopicallyHausdorffRel_of_isClosed_whisker hSLT hwh))⟩

/-- In a locally path-connected `H`-SLT space `X` with locally quasinormal subgroup
`H ≤ π₁(X, x₀)`, the transported subgroup `H_α` along any path `α : Path x₀ x` is closed in
`π₁^{qtop}(X, x)` if and only if the whisker endpoint projection `whiskerProj x H_α` has the unique
path-lifting property. -/
theorem isClosed_qtop_basepointChange_iff_hasUniquePathLifting
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)}
    (hSLT : IsHSLT X x₀ H) (hQN : IsLocallyQuasinormal H) {x : X} (α : Path x₀ x) :
    IsClosed[qtopTopology x]
        (FundamentalGroup.basepointChangeSubgroup α H : Set (FundamentalGroup X x)) ↔
      HasUniquePathLifting
        (whiskerProj x (FundamentalGroup.basepointChangeSubgroup α H)) :=
  ⟨hasUniquePathLifting_whiskerProj_of_isClosed_qtop, fun hupl ↦
    isClosed_qtop_of_isHomotopicallyPathHausdorffRel
      (isHomotopicallyPathHausdorffRel_basepointChange hQN hSLT α
        (isHomotopicallyHausdorffRel_of_hasUniquePathLifting_whiskerProj hupl))⟩

/-- Basepoint specialization: in a locally path-connected space `X` that is `H`-SLT at `x₀` with
locally quasinormal `H ≤ π₁(X, x₀)`, `H` is closed in `π₁^{qtop}(X, x₀)` if and only if
`whiskerProj x₀ H` has the unique path-lifting property. -/
theorem isClosed_qtop_iff_hasUniquePathLifting
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)}
    (hSLT : IsHSLTAt X x₀ H) (hQN : IsLocallyQuasinormal H) :
    IsClosed[qtopTopology x₀] (H : Set (FundamentalGroup X x₀)) ↔
      HasUniquePathLifting (whiskerProj x₀ H) :=
  ⟨hasUniquePathLifting_whiskerProj_of_isClosed_qtop, fun hupl ↦
    isClosed_qtop_of_isHomotopicallyPathHausdorffRel
      (isHomotopicallyPathHausdorffRel_of_isHomotopicallyHausdorffRel hSLT hQN
        (isHomotopicallyHausdorffRel_of_hasUniquePathLifting_whiskerProj hupl))⟩

/-! ### Local quasinormality of path-Spanier subgroups -/

private theorem coe_mul_eq_self_of_le {G : Type*} [Group G] {K H : Subgroup G} (hKH : K ≤ H) :
    (H : Set G) * (K : Set G) = (H : Set G) ∧
      (K : Set G) * (H : Set G) = (H : Set G) := by
  constructor
  · apply Subset.antisymm
    · rintro _ ⟨h, hh, k, hk, rfl⟩
      exact H.mul_mem hh (hKH hk)
    · exact fun h hh ↦ ⟨h, hh, 1, K.one_mem, mul_one h⟩
  · apply Subset.antisymm
    · rintro _ ⟨k, hk, h, hh, rfl⟩
      exact H.mul_mem (hKH hk) hh
    · exact fun h hh ↦ ⟨1, K.one_mem, h, hh, one_mul h⟩

/-- Every path-Spanier subgroup `π̃(V, x₀)` associated to a path open cover `V` of `(X, x₀)` is
locally quasinormal in `π₁(X, x₀)`. -/
theorem isLocallyQuasinormal_pathSpanierSubgroup
    {X : Type*} [TopologicalSpace X] {x₀ : X} {V : BasedPath x₀ → Set X}
    (hV : IsPathOpenCover V) :
    IsLocallyQuasinormal (pathSpanierSubgroup V) := by
  intro x α U hU hxU
  let α_bp : BasedPath x₀ := BasedPath.ofPath α
  obtain ⟨hV_open, hV_mem⟩ := isPathOpenCover_iff.mp hV α_bp
  have hend : BasedPath.endpoint α_bp = x := BasedPath.endpoint_ofPath α
  have hxV : x ∈ V α_bp := hend ▸ hV_mem
  let W : Set X := U ∩ V α_bp
  have hW_open : IsOpen W := hU.inter hV_open
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  have hle : pathLoopSubgroup α W hxW ≤ pathSpanierSubgroup V := by
    refine (pathLoopSubgroup_mono α inter_subset_right hxW hxV).trans ?_
    intro g hg
    obtain ⟨β, hβ, rfl⟩ := mem_pathLoopSubgroup_iff.mp hg
    apply pathLoopSubgroup_le_pathSpanierSubgroup α_bp hV_mem
    rw [mem_pathLoopSubgroup_iff]
    refine ⟨β.cast hend hend, hβ, ?_⟩
    apply congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr ?_)
    apply Path.Homotopic.Quotient.exact
    congr 1
  obtain ⟨hmul₁, hmul₂⟩ := coe_mul_eq_self_of_le hle
  exact ⟨W, hW_open, hxW, inter_subset_left, hmul₁.trans hmul₂.symm⟩

/-! ### Non-normal locally quasinormal path-Spanier subgroup on `S¹ ∨ S¹` -/

/-- The figure-eight space `S¹ ∨ S¹`, realized as the wedge sum of two unit circles indexed by
`Bool` at basepoint `1 : Circle`. -/
abbrev FigureEight : Type := TauCeti.WedgeSum (fun _ : Bool ↦ (1 : Circle))

/-- The wedge basepoint of `FigureEight`. -/
@[expose] def figureEightBase : FigureEight := TauCeti.WedgeSum.base _

/-- Definitional unfolding of `figureEightBase`. -/
theorem figureEightBase_def :
    figureEightBase = TauCeti.WedgeSum.base (fun _ : Bool ↦ (1 : Circle)) := by
  rfl

private instance instLocallyPathConnectedSpaceFigureEight :
    LocallyPathConnectedSpace FigureEight :=
  (TauCeti.WedgeSum.isQuotientMap_sumElim
    (x := fun _ : Bool ↦ (1 : Circle))).locallyPathConnectedSpace

/-- Group homomorphism `π₁(S¹ ∨ S¹, x₀) →* Perm (Fin 3)` sending the `true` circle generator to the
transposition `(0 1)` and the `false` circle generator to `(1 2)`. -/
def figureEightPermHom :
    FundamentalGroup FigureEight figureEightBase →* Equiv.Perm (Fin 3) :=
  (FreeGroup.lift fun b : Bool ↦
      if b then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2).comp
    (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv Bool).toMonoidHom

/-- Definitional unfolding of `figureEightPermHom`. -/
theorem figureEightPermHom_def :
    figureEightPermHom =
      (FreeGroup.lift fun b : Bool ↦
          if b then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2).comp
        (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv Bool).toMonoidHom := by
  rfl

/-- Index-three non-normal subgroup of `π₁(S¹ ∨ S¹, x₀)`, defined as the stabilizer of `0 : Fin 3`
under `figureEightPermHom`. -/
def figureEightIndexThreeSubgroup :
    Subgroup (FundamentalGroup FigureEight figureEightBase) :=
  (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).comap figureEightPermHom

/-- Definitional unfolding of `figureEightIndexThreeSubgroup`. -/
theorem figureEightIndexThreeSubgroup_def :
    figureEightIndexThreeSubgroup =
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).comap figureEightPermHom := by
  rfl

/-- Membership in `figureEightIndexThreeSubgroup` unfolds to fixing `0 : Fin 3` under
`figureEightPermHom`. -/
@[simp, grind =]
theorem mem_figureEightIndexThreeSubgroup_iff
    {g : FundamentalGroup FigureEight figureEightBase} :
    g ∈ figureEightIndexThreeSubgroup ↔ figureEightPermHom g 0 = 0 := by
  rfl

private def figureEightGen (b : Bool) : FundamentalGroup FigureEight figureEightBase :=
  FundamentalGroup.mapOfEq (TauCeti.WedgeSum.incl (fun _ : Bool ↦ (1 : Circle)) b)
    (TauCeti.WedgeSum.incl_apply_self b)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop))

private theorem figureEightPermHom_gen (b : Bool) :
    figureEightPermHom (figureEightGen b) =
      if b then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2 := by
  change FreeGroup.lift (fun b : Bool ↦
      if b then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2)
    (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv Bool
      (FundamentalGroup.mapOfEq (TauCeti.WedgeSum.incl (fun _ : Bool ↦ (1 : Circle)) b)
        (TauCeti.WedgeSum.incl_apply_self b)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)))) = _
  rw [TauCeti.WedgeSum.circleFundamentalGroupMulEquiv_expLoop]
  simp

private theorem figureEightGen_false_mem :
    figureEightGen false ∈ figureEightIndexThreeSubgroup := by
  rw [mem_figureEightIndexThreeSubgroup_iff, figureEightPermHom_gen]
  decide

private theorem conj_figureEightGen_notMem :
    figureEightGen true * figureEightGen false * (figureEightGen true)⁻¹ ∉
      figureEightIndexThreeSubgroup := by
  rw [mem_figureEightIndexThreeSubgroup_iff, map_mul, map_mul, map_inv,
    figureEightPermHom_gen, figureEightPermHom_gen]
  decide

/-- Summand subsets on `Circle` for `figureEightFalseOpen`: the punctured circle `{z | z ≠ -1}` on
`true` and all of `Circle` on `false`. -/
abbrev figureEightFalseSummands (b : Bool) : Set Circle :=
  if b then { z : Circle | z ≠ -1 } else Set.univ

/-- Both summands of `figureEightFalseSummands` contain the basepoint `1 : Circle`. -/
theorem one_mem_figureEightFalseSummands (b : Bool) :
    (1 : Circle) ∈ figureEightFalseSummands b := by
  cases b
  · exact mem_univ 1
  · exact (Circle.neg_ne_self 1).symm

private theorem isOpen_figureEightFalseSummands (b : Bool) :
    IsOpen (figureEightFalseSummands b) := by
  cases b
  · exact isOpen_univ
  · exact isOpen_ne

/-- Open neighborhood of `figureEightBase` in `FigureEight` consisting of the `false` circle wedged
with the punctured `true` circle `{z : Circle | z ≠ -1}`. -/
def figureEightFalseOpen : Set FigureEight :=
  Set.range (TauCeti.WedgeSum.subtypeVal one_mem_figureEightFalseSummands)

/-- Definitional unfolding of `figureEightFalseOpen`. -/
theorem figureEightFalseOpen_def :
    figureEightFalseOpen =
      Set.range (TauCeti.WedgeSum.subtypeVal one_mem_figureEightFalseSummands) := by
  rfl

private theorem isOpen_figureEightFalseOpen : IsOpen figureEightFalseOpen :=
  (TauCeti.WedgeSum.isOpenEmbedding_subtypeVal one_mem_figureEightFalseSummands
    isOpen_figureEightFalseSummands).isOpen_range

private theorem figureEightBase_mem_figureEightFalseOpen :
    figureEightBase ∈ figureEightFalseOpen :=
  TauCeti.WedgeSum.base_mem_range_subtypeVal one_mem_figureEightFalseSummands

private theorem figureEightGen_false_mem_openLoopSubgroup :
    figureEightGen false ∈
      openLoopSubgroup figureEightFalseOpen figureEightBase_mem_figureEightFalseOpen := by
  let x_circ : Bool → Circle := fun _ ↦ 1
  let hbase_incl : figureEightBase = TauCeti.WedgeSum.incl x_circ false 1 :=
    figureEightBase_def.trans (TauCeti.WedgeSum.incl_apply_self false).symm
  let γ : Path figureEightBase figureEightBase :=
    (Circle.expLoop.map (TauCeti.WedgeSum.incl x_circ false).continuous).cast hbase_incl hbase_incl
  have hγ_eq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = figureEightGen false := by
    dsimp only [γ, figureEightGen, figureEightBase]
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
  rw [← hγ_eq]
  refine fromPath_mem_openLoopSubgroup figureEightBase_mem_figureEightFalseOpen fun t ↦ ?_
  change TauCeti.WedgeSum.incl x_circ false (Circle.expLoop t) ∈ figureEightFalseOpen
  rw [figureEightFalseOpen, TauCeti.WedgeSum.incl_mem_range_subtypeVal_iff]
  exact mem_univ _

private theorem openLoopSubgroup_figureEightFalseOpen_le :
    openLoopSubgroup figureEightFalseOpen figureEightBase_mem_figureEightFalseOpen ≤
      figureEightIndexThreeSubgroup := by
  let x_circ : Bool → Circle := fun _ ↦ 1
  let x_sub : ∀ b : Bool, figureEightFalseSummands b :=
    fun b ↦ ⟨1, one_mem_figureEightFalseSummands b⟩
  let W_sub := TauCeti.WedgeSum x_sub
  let he := TauCeti.WedgeSum.isOpenEmbedding_subtypeVal one_mem_figureEightFalseSummands
    isOpen_figureEightFalseSummands
  let φ : figureEightFalseOpen ≃ₜ W_sub := he.toIsEmbedding.toHomeomorph.symm
  have hval_φ : ∀ u : figureEightFalseOpen,
      TauCeti.WedgeSum.subtypeVal one_mem_figureEightFalseSummands (φ u) = u.1 := fun u ↦
    congrArg Subtype.val (he.toIsEmbedding.toHomeomorph.apply_symm_apply u)
  have hφ_base : φ ⟨figureEightBase, figureEightBase_mem_figureEightFalseOpen⟩ =
      TauCeti.WedgeSum.base x_sub := by
    apply TauCeti.WedgeSum.subtypeVal_injective one_mem_figureEightFalseSummands
    rw [hval_φ, TauCeti.WedgeSum.subtypeVal_base]
    rfl
  let f_branch : ∀ b : Bool, C(I × figureEightFalseSummands b, FigureEight) := fun b ↦
    match b with
    | false => (TauCeti.WedgeSum.incl x_circ false).comp
        ⟨fun p ↦ p.2.1, continuous_subtype_val.comp continuous_snd⟩
    | true => (TauCeti.WedgeSum.incl x_circ true).comp
        (ContinuousMap.mk Subtype.val continuous_subtype_val |>.comp
          TauCeti.circleChordHomotopy.toContinuousMap)
  have hf_base : ∀ (b : Bool) (t : I),
      f_branch b (t, x_sub b) = (ContinuousMap.const I figureEightBase) t := by
    intro b t
    cases b
    · exact TauCeti.WedgeSum.incl_apply_self false
    · change TauCeti.WedgeSum.incl x_circ true
        (TauCeti.circleChordHomotopy (t, ⟨1, (Circle.neg_ne_self 1).symm⟩)).1 = figureEightBase
      rw [TauCeti.circleChordHomotopy.eq_fst t rfl]
      exact TauCeti.WedgeSum.incl_apply_self true
  let H_ret : C(I × W_sub, FigureEight) :=
    TauCeti.WedgeSum.liftProd f_branch (ContinuousMap.const I figureEightBase) hf_base
  have hH_zero : ∀ w : W_sub,
      H_ret (0, w) = TauCeti.WedgeSum.subtypeVal one_mem_figureEightFalseSummands w := by
    intro w
    induction w using TauCeti.WedgeSum.ind with
    | base =>
      change TauCeti.WedgeSum.liftProd f_branch (ContinuousMap.const I figureEightBase) hf_base
        (0, TauCeti.WedgeSum.base x_sub) = _
      rw [TauCeti.WedgeSum.liftProd_base, TauCeti.WedgeSum.subtypeVal_base]
      rfl
    | incl b a =>
      change TauCeti.WedgeSum.liftProd f_branch (ContinuousMap.const I figureEightBase) hf_base
        (0, TauCeti.WedgeSum.incl x_sub b a) = _
      rw [TauCeti.WedgeSum.liftProd_incl, TauCeti.WedgeSum.subtypeVal_incl]
      cases b
      · rfl
      · change TauCeti.WedgeSum.incl x_circ true (TauCeti.circleChordHomotopy (0, a)).1 =
          TauCeti.WedgeSum.incl x_circ true a.1
        simp
  have hH_one : ∀ w : W_sub,
      H_ret (1, w) = TauCeti.WedgeSum.incl x_circ false
        (TauCeti.WedgeSum.proj x_circ false
          (TauCeti.WedgeSum.subtypeVal one_mem_figureEightFalseSummands w)) := by
    intro w
    induction w using TauCeti.WedgeSum.ind with
    | base =>
      change TauCeti.WedgeSum.liftProd f_branch (ContinuousMap.const I figureEightBase) hf_base
        (1, TauCeti.WedgeSum.base x_sub) = _
      rw [TauCeti.WedgeSum.liftProd_base, TauCeti.WedgeSum.subtypeVal_base,
        TauCeti.WedgeSum.proj_base, TauCeti.WedgeSum.incl_apply_self]
      rfl
    | incl b a =>
      change TauCeti.WedgeSum.liftProd f_branch (ContinuousMap.const I figureEightBase) hf_base
        (1, TauCeti.WedgeSum.incl x_sub b a) = _
      rw [TauCeti.WedgeSum.liftProd_incl, TauCeti.WedgeSum.subtypeVal_incl]
      cases b
      · change TauCeti.WedgeSum.incl x_circ false a.1 =
          TauCeti.WedgeSum.incl x_circ false
            (TauCeti.WedgeSum.proj x_circ false (TauCeti.WedgeSum.incl x_circ false a.1))
        rw [TauCeti.WedgeSum.proj_incl_self]
      · have htf : (true : Bool) ≠ false := by decide
        rw [TauCeti.WedgeSum.proj_incl_of_ne htf]
        change TauCeti.WedgeSum.incl x_circ true (TauCeti.circleChordHomotopy (1, a)).1 =
          TauCeti.WedgeSum.incl x_circ false (x_circ false)
        simp [x_circ]
  intro g hg
  obtain ⟨γ, hγ, rfl⟩ := mem_openLoopSubgroup_iff.mp hg
  let γU : Path (⟨figureEightBase, figureEightBase_mem_figureEightFalseOpen⟩ : figureEightFalseOpen)
      ⟨figureEightBase, figureEightBase_mem_figureEightFalseOpen⟩ := γ.codRestrict hγ
  have hp_base : (1 : Circle) = TauCeti.WedgeSum.proj x_circ false figureEightBase := by
    rw [figureEightBase_def]
    exact (TauCeti.WedgeSum.proj_base (x := x_circ) false).symm
  let γ_proj : Path (1 : Circle) 1 :=
    (γ.map (TauCeti.WedgeSum.proj x_circ false).continuous).cast hp_base hp_base
  let hbase_incl : figureEightBase = TauCeti.WedgeSum.incl x_circ false 1 :=
    figureEightBase_def.trans (TauCeti.WedgeSum.incl_apply_self false).symm
  let γ_incl : Path figureEightBase figureEightBase :=
    (γ_proj.map (TauCeti.WedgeSum.incl x_circ false).continuous).cast hbase_incl hbase_incl
  have hhom : γ.Homotopic γ_incl := by
    refine ⟨{
      toFun := fun ts ↦ H_ret (ts.1, φ (γU ts.2))
      continuous_toFun := H_ret.continuous.comp
        (continuous_fst.prodMk (φ.continuous.comp (γU.continuous.comp continuous_snd)))
      map_zero_left := fun s ↦ by rw [hH_zero, hval_φ]; simp [γU]
      map_one_left := fun s ↦ by rw [hH_one, hval_φ]; simp [γU, γ_incl, γ_proj]
      prop' := fun t s hs ↦ by
        rcases hs with rfl | rfl
        · change H_ret (t, φ (γU 0)) = γ 0
          rw [γU.source, γ.source, hφ_base]
          exact TauCeti.WedgeSum.liftProd_base f_branch _ hf_base t
        · change H_ret (t, φ (γU 1)) = γ 1
          rw [γU.target, γ.target, hφ_base]
          exact TauCeti.WedgeSum.liftProd_base f_branch _ hf_base t }⟩
  have hfg_eq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.mapOfEq (TauCeti.WedgeSum.incl x_circ false)
        (TauCeti.WedgeSum.incl_apply_self false)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_proj)) := by
    rw [Path.Homotopic.Quotient.eq.mpr hhom]
    dsimp only [γ_incl, figureEightBase]
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
  have htop : Subgroup.zpowers
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)) = ⊤ :=
    Circle.zpowers_fromPath_eq_top_of_degree_map_eq_one (d := ContinuousMap.id Circle)
      (by rw [FundamentalGroup.map_id]; exact Function.injective_id)
      (by simp)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
    (htop.symm ▸ Subgroup.mem_top (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ_proj)))
  rw [hfg_eq, ← hn, map_zpow]
  exact figureEightIndexThreeSubgroup.zpow_mem figureEightGen_false_mem n

/-- Contractible open neighborhood assigned to each point `y : FigureEight`: at `figureEightBase`
the wedge of two punctured circles `{z : Circle | z ≠ -1}`, and away from `figureEightBase` the
punctured summand circle containing `y`. -/
def figureEightSmallOpen (y : FigureEight) : Set FigureEight := by
  classical
  exact
    if y = figureEightBase then
      Set.range (TauCeti.WedgeSum.subtypeVal
        (x := fun _ : Bool ↦ (1 : Circle))
        (S := fun _ ↦ { z : Circle | z ≠ -1 })
        (fun _ ↦ (Circle.neg_ne_self 1).symm))
    else if TauCeti.WedgeSum.proj (fun _ : Bool ↦ (1 : Circle)) true y ≠ 1 then
      TauCeti.WedgeSum.proj (fun _ : Bool ↦ (1 : Circle)) true ⁻¹' { w : Circle | w ≠ 1 }
    else
      TauCeti.WedgeSum.proj (fun _ : Bool ↦ (1 : Circle)) false ⁻¹' { w : Circle | w ≠ 1 }

/-- Definitional unfolding of `figureEightSmallOpen`. -/
theorem figureEightSmallOpen_def (y : FigureEight) :
    figureEightSmallOpen y =
      by
        classical
        exact
          if y = figureEightBase then
            Set.range (TauCeti.WedgeSum.subtypeVal
              (x := fun _ : Bool ↦ (1 : Circle))
              (S := fun _ ↦ { z : Circle | z ≠ -1 })
              (fun _ ↦ (Circle.neg_ne_self 1).symm))
          else if TauCeti.WedgeSum.proj (fun _ : Bool ↦ (1 : Circle)) true y ≠ 1 then
            TauCeti.WedgeSum.proj (fun _ : Bool ↦ (1 : Circle)) true ⁻¹' { w : Circle | w ≠ 1 }
          else
            TauCeti.WedgeSum.proj (fun _ : Bool ↦ (1 : Circle)) false ⁻¹'
              { w : Circle | w ≠ 1 } := by
  rfl

private theorem contractibleSpace_punctured_one_circle :
    ContractibleSpace { w : Circle | w ≠ 1 } := by
  have _ : ContractibleSpace { z : Circle | z ≠ -1 } :=
    (contractible_iff_id_nullhomotopic _).mpr
      ⟨⟨1, (Circle.neg_ne_self 1).symm⟩, ⟨TauCeti.circleChordHomotopy.toHomotopy⟩⟩
  let negHomeo : { z : Circle | z ≠ -1 } ≃ₜ { w : Circle | w ≠ 1 } :=
    { toFun := fun z ↦ ⟨-z.1, fun h ↦ z.2 (by rw [← neg_neg z.1, h])⟩
      invFun := fun w ↦ ⟨-w.1, fun h ↦ w.2 (neg_inj.mp h)⟩
      left_inv := fun z ↦ Subtype.ext (neg_neg z.1)
      right_inv := fun w ↦ Subtype.ext (neg_neg w.1)
      continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _ }
  exact negHomeo.symm.contractibleSpace

private theorem contractibleSpace_preimage_punctured_circle (b : Bool) :
    ContractibleSpace
      (TauCeti.WedgeSum.proj (fun _ : Bool ↦ (1 : Circle)) b ⁻¹' { w : Circle | w ≠ 1 }) := by
  have _ : ContractibleSpace { w : Circle | w ≠ 1 } := contractibleSpace_punctured_one_circle
  let x_circ : Bool → Circle := fun _ ↦ 1
  let P_open : Set FigureEight := TauCeti.WedgeSum.proj x_circ b ⁻¹' { w : Circle | w ≠ 1 }
  have hmem_incl : ∀ w : { w : Circle | w ≠ 1 }, TauCeti.WedgeSum.incl x_circ b w.1 ∈ P_open := by
    intro w
    change TauCeti.WedgeSum.proj x_circ b (TauCeti.WedgeSum.incl x_circ b w.1) ≠ 1
    rw [TauCeti.WedgeSum.proj_incl_self]
    exact w.2
  let hhomeo : { w : Circle | w ≠ 1 } ≃ₜ P_open :=
    { toFun := fun w ↦ ⟨TauCeti.WedgeSum.incl x_circ b w.1, hmem_incl w⟩
      invFun := fun u ↦ ⟨TauCeti.WedgeSum.proj x_circ b u.1, u.2⟩
      left_inv := fun w ↦ Subtype.ext (TauCeti.WedgeSum.proj_incl_self (x := x_circ) b w.1)
      right_inv := fun u ↦ Subtype.ext (TauCeti.WedgeSum.incl_proj_of_proj_ne u.2)
      continuous_toFun :=
        ((TauCeti.WedgeSum.incl x_circ b).continuous.comp continuous_subtype_val).subtype_mk
          hmem_incl
      continuous_invFun :=
        ((TauCeti.WedgeSum.proj x_circ b).continuous.comp continuous_subtype_val).subtype_mk
          fun u ↦ u.2 }
  exact hhomeo.symm.contractibleSpace

private theorem isOpen_mem_contractible_figureEightSmallOpen (y : FigureEight) :
    IsOpen (figureEightSmallOpen y) ∧ y ∈ figureEightSmallOpen y ∧
      ContractibleSpace (figureEightSmallOpen y) := by
  classical
  by_cases hy : y = figureEightBase
  · subst hy
    have heq : figureEightSmallOpen figureEightBase =
        Set.range (TauCeti.WedgeSum.subtypeVal
          (x := fun _ : Bool ↦ (1 : Circle))
          (S := fun _ ↦ { z : Circle | z ≠ -1 })
          (fun _ ↦ (Circle.neg_ne_self 1).symm)) := by
      simp [figureEightSmallOpen]
    rw [heq]
    let hxV : ∀ _ : Bool, (1 : Circle) ∈ { z : Circle | z ≠ -1 } :=
      fun _ ↦ (Circle.neg_ne_self 1).symm
    let he := TauCeti.WedgeSum.isOpenEmbedding_subtypeVal hxV (fun _ ↦ isOpen_ne)
    have _ : ContractibleSpace
        (TauCeti.WedgeSum fun _ : Bool ↦
          (⟨1, (Circle.neg_ne_self 1).symm⟩ : { z : Circle | z ≠ -1 })) :=
      TauCeti.WedgeSum.contractibleSpace fun _ ↦ ⟨TauCeti.circleChordHomotopy⟩
    exact ⟨he.isOpen_range, TauCeti.WedgeSum.base_mem_range_subtypeVal hxV,
      he.toIsEmbedding.toHomeomorph.symm.contractibleSpace⟩
  · by_cases htrue : TauCeti.WedgeSum.proj (fun _ : Bool ↦ (1 : Circle)) true y ≠ 1
    · have heq : figureEightSmallOpen y =
          TauCeti.WedgeSum.proj (fun _ : Bool ↦ (1 : Circle)) true ⁻¹' { w : Circle | w ≠ 1 } := by
        simp [figureEightSmallOpen, hy, htrue]
      rw [heq]
      exact ⟨isOpen_ne.preimage (TauCeti.WedgeSum.proj _ true).continuous, htrue,
        contractibleSpace_preimage_punctured_circle true⟩
    · have heq : figureEightSmallOpen y =
          TauCeti.WedgeSum.proj (fun _ : Bool ↦ (1 : Circle)) false ⁻¹'
            { w : Circle | w ≠ 1 } := by
        simp [figureEightSmallOpen, hy, htrue]
      rw [heq]
      have hfalse : TauCeti.WedgeSum.proj (fun _ : Bool ↦ (1 : Circle)) false y ≠ 1 := by
        intro hf0
        apply hy
        rw [figureEightBase_def]
        apply TauCeti.WedgeSum.proj_injective (x := fun _ : Bool ↦ (1 : Circle))
        funext b
        cases b
        · exact hf0.trans
            (TauCeti.WedgeSum.proj_base (x := fun _ : Bool ↦ (1 : Circle)) false).symm
        · exact (not_ne_iff.mp htrue).trans
            (TauCeti.WedgeSum.proj_base (x := fun _ : Bool ↦ (1 : Circle)) true).symm
      exact ⟨isOpen_ne.preimage (TauCeti.WedgeSum.proj _ false).continuous, hfalse,
        contractibleSpace_preimage_punctured_circle false⟩

private theorem openLoopSubgroup_figureEightSmallOpen_eq_bot (y : FigureEight)
    (hy : y ∈ figureEightSmallOpen y) :
    openLoopSubgroup (figureEightSmallOpen y) hy = ⊥ := by
  have _ : ContractibleSpace (figureEightSmallOpen y) :=
    (isOpen_mem_contractible_figureEightSmallOpen y).2.2
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨γ, hγ, rfl⟩ := mem_openLoopSubgroup_iff.mp hg
  have hnull : γ.Homotopic (Path.refl y) :=
    Path.homotopic_refl_of_forall_mem_of_subsingleton (x := ⟨y, hy⟩) γ hγ
  rw [Path.Homotopic.Quotient.eq.mpr hnull, fromPath_mk_refl]
  exact Subgroup.mem_bot.mpr rfl

/-- Explicit path open cover on `FigureEight` assigning `figureEightFalseOpen` to based loops in
`figureEightIndexThreeSubgroup` and `figureEightSmallOpen (BasedPath.endpoint α)` to all other
based paths `α`. -/
def figureEightPathCover (α : BasedPath figureEightBase) : Set FigureEight := by
  classical
  exact
    if ∃ h : figureEightBase = BasedPath.endpoint α,
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.toPath.cast rfl h)) ∈
          figureEightIndexThreeSubgroup then
      figureEightFalseOpen
    else
      figureEightSmallOpen (BasedPath.endpoint α)

/-- Definitional unfolding of `figureEightPathCover`. -/
theorem figureEightPathCover_def (α : BasedPath figureEightBase) :
    figureEightPathCover α =
      by
        classical
        exact
          if ∃ h : figureEightBase = BasedPath.endpoint α,
              FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.toPath.cast rfl h)) ∈
                figureEightIndexThreeSubgroup then
            figureEightFalseOpen
          else
            figureEightSmallOpen (BasedPath.endpoint α) := by
  rfl

/-- `figureEightPathCover` is a valid path open cover of `(FigureEight, figureEightBase)`. -/
theorem isPathOpenCover_figureEightPathCover : IsPathOpenCover figureEightPathCover := by
  classical
  intro α
  dsimp only [figureEightPathCover]
  split_ifs with h
  · rcases h with ⟨hend, -⟩
    exact ⟨isOpen_figureEightFalseOpen, hend ▸ figureEightBase_mem_figureEightFalseOpen⟩
  · exact ⟨(isOpen_mem_contractible_figureEightSmallOpen _).1,
      (isOpen_mem_contractible_figureEightSmallOpen _).2.1⟩

/-- Non-normal locally quasinormal subgroup of `π₁(FigureEight, figureEightBase)`, constructed as
the path-Spanier subgroup of `figureEightPathCover`. -/
def figureEightLocallyQuasinormalSubgroup :
    Subgroup (FundamentalGroup FigureEight figureEightBase) :=
  pathSpanierSubgroup figureEightPathCover

/-- Definitional unfolding of `figureEightLocallyQuasinormalSubgroup`. -/
theorem figureEightLocallyQuasinormalSubgroup_def :
    figureEightLocallyQuasinormalSubgroup = pathSpanierSubgroup figureEightPathCover := by
  rfl

/-- `figureEightLocallyQuasinormalSubgroup` is locally quasinormal in
`π₁(FigureEight, figureEightBase)`. -/
theorem isLocallyQuasinormal_figureEightLocallyQuasinormalSubgroup :
    IsLocallyQuasinormal figureEightLocallyQuasinormalSubgroup :=
  isLocallyQuasinormal_pathSpanierSubgroup isPathOpenCover_figureEightPathCover

private theorem figureEightLocallyQuasinormalSubgroup_le_indexThree :
    figureEightLocallyQuasinormalSubgroup ≤ figureEightIndexThreeSubgroup := by
  classical
  rw [figureEightLocallyQuasinormalSubgroup_def, pathSpanierSubgroup_le_iff]
  intro α hx g hg
  obtain ⟨β, hβ, rfl⟩ := mem_pathLoopSubgroup_iff.mp hg
  dsimp only [figureEightPathCover] at hx hβ
  split_ifs at hx hβ with h
  · rcases h with ⟨hend, hα_mem⟩
    let α₀ : Path figureEightBase figureEightBase := α.toPath.cast rfl hend
    let β₀ : Path figureEightBase figureEightBase := β.cast hend hend
    have hpath_eq : (α.toPath.trans β).trans α.toPath.symm = (α₀.trans β₀).trans α₀.symm := by
      ext t
      simp [α₀, β₀, Path.trans_apply]
    have hβ₀_mem : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β₀) ∈
        figureEightIndexThreeSubgroup :=
      openLoopSubgroup_figureEightFalseOpen_le
        (fromPath_mem_openLoopSubgroup figureEightBase_mem_figureEightFalseOpen hβ)
    rw [hpath_eq, fromPath_mk_trans, fromPath_mk_trans, fromPath_mk_symm]
    exact figureEightIndexThreeSubgroup.mul_mem
      (figureEightIndexThreeSubgroup.inv_mem hα_mem)
      (figureEightIndexThreeSubgroup.mul_mem hβ₀_mem hα_mem)
  · have hβ_bot : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) = 1 := by
      rw [← Subgroup.mem_bot, ← openLoopSubgroup_figureEightSmallOpen_eq_bot α.endpoint hx]
      exact fromPath_mem_openLoopSubgroup hx hβ
    have hβ_null : β.Homotopic (Path.refl α.endpoint) :=
      Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath hβ_bot)
    have hloop_refl : Path.Homotopic.Quotient.mk ((α.toPath.trans β).trans α.toPath.symm) =
        Path.Homotopic.Quotient.refl figureEightBase := by
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.eq.mpr hβ_null,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.trans_symm]
    rw [hloop_refl, fromPath_refl]
    exact figureEightIndexThreeSubgroup.one_mem

private theorem figureEightGen_false_mem_locallyQuasinormalSubgroup :
    figureEightGen false ∈ figureEightLocallyQuasinormalSubgroup := by
  classical
  let α₀ : BasedPath figureEightBase := BasedPath.ofPath (Path.refl figureEightBase)
  have hend : figureEightBase = BasedPath.endpoint α₀ := (BasedPath.endpoint_ofPath _).symm
  have hcond : ∃ h : figureEightBase = BasedPath.endpoint α₀,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α₀.toPath.cast rfl h)) ∈
        figureEightIndexThreeSubgroup := by
    refine ⟨hend, ?_⟩
    have hrefl : α₀.toPath.cast rfl hend = Path.refl figureEightBase := by
      ext t
      rfl
    rw [hrefl, fromPath_mk_refl]
    exact figureEightIndexThreeSubgroup.one_mem
  have hcov_eq : figureEightPathCover α₀ = figureEightFalseOpen := by
    dsimp only [figureEightPathCover]
    split_ifs
    rfl
  have hx₀ : BasedPath.endpoint α₀ ∈ figureEightPathCover α₀ := by
    rw [hcov_eq, ← hend]
    exact figureEightBase_mem_figureEightFalseOpen
  apply pathLoopSubgroup_le_pathSpanierSubgroup α₀ hx₀
  obtain ⟨γ, hγ, hγ_eq⟩ := mem_openLoopSubgroup_iff.mp figureEightGen_false_mem_openLoopSubgroup
  rw [← hγ_eq, mem_pathLoopSubgroup_iff]
  refine ⟨γ.cast hend.symm hend.symm, fun t ↦ hcov_eq ▸ hγ t, ?_⟩
  have hpath_eq : (α₀.toPath.trans (γ.cast hend.symm hend.symm)).trans α₀.toPath.symm =
      ((Path.refl figureEightBase).trans γ).trans (Path.refl figureEightBase).symm := by
    ext t
    simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe]
    rfl
  rw [hpath_eq, Path.refl_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]

/-- `figureEightLocallyQuasinormalSubgroup` is not normal in
`π₁(FigureEight, figureEightBase)`. -/
theorem not_normal_figureEightLocallyQuasinormalSubgroup :
    ¬ figureEightLocallyQuasinormalSubgroup.Normal := by
  intro hN
  have hconj : figureEightGen true * figureEightGen false * (figureEightGen true)⁻¹ ∈
      figureEightLocallyQuasinormalSubgroup :=
    hN.conj_mem _ figureEightGen_false_mem_locallyQuasinormalSubgroup (figureEightGen true)
  exact conj_figureEightGen_notMem (figureEightLocallyQuasinormalSubgroup_le_indexThree hconj)

/-! ### Intended-domain non-vacuity on `(FigureEight, figureEightLocallyQuasinormalSubgroup)` -/

private theorem isStrongHSLT_of_semilocallySimplyConnectedSpace
    {X : Type*} [TopologicalSpace X] [SemilocallySimplyConnectedSpace X]
    (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    IsStrongHSLT X x₀ H := by
  intro x δ y U _ hxU
  obtain ⟨V, hV_open, hyV, hV_loops⟩ := semilocallySimplyConnectedAt_iff.mp
    (SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt y)
  refine ⟨V, hV_open, hyV, fun α g hg ↦ ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := mem_pathLoopSubgroup_iff.mp hg
  have hnull : γ.Homotopic (Path.refl y) := hV_loops γ (range_subset_iff.mpr hγ)
  have hloop : Path.Homotopic.Quotient.mk ((α.trans γ).trans α.symm) =
      Path.Homotopic.Quotient.refl x := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.eq.mpr hnull,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.trans_symm]
  rw [hloop, fromPath_refl]
  exact ⟨1, (openLoopSubgroup U hxU).one_mem, 1,
    (FundamentalGroup.basepointChangeSubgroup δ H).one_mem, mul_one 1⟩

private theorem isHomotopicallyHausdorffRel_of_semilocallySimplyConnectedSpace
    {X : Type*} [TopologicalSpace X] [SemilocallySimplyConnectedSpace X]
    (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    IsHomotopicallyHausdorffRel X x₀ H := by
  rw [isHomotopicallyHausdorffRel_iff_forall_notMem]
  intro x α g hg
  obtain ⟨U, hU_open, hxU, hU_loops⟩ := semilocallySimplyConnectedAt_iff.mp
    (SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt x)
  refine ⟨U, hU_open, hxU, fun d hd hmem ↦ hg ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := mem_pathLoopSubgroup_iff.mp hd
  have hnull : γ.Homotopic (Path.refl x) := hU_loops γ (range_subset_iff.mpr hγ)
  have hloop : Path.Homotopic.Quotient.mk ((α.trans γ).trans α.symm) =
      Path.Homotopic.Quotient.refl x₀ := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.eq.mpr hnull,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.trans_symm]
  rw [hloop, fromPath_refl, mul_one] at hmem
  simpa using H.inv_mem hmem

/-- Simultaneous intended-domain non-vacuity witness on the Peano space `FigureEight = S¹ ∨ S¹`
with non-abelian free fundamental group `F₂` and the genuinely non-normal locally quasinormal
subgroup `figureEightLocallyQuasinormalSubgroup`, verifying all hypotheses and conclusions of the
relative homotopy Hausdorffness, topologized fundamental group, generalized covering, and
lasso/whisker coincidence theorems. -/
theorem figureEight_joint_main_hypotheses_and_conclusions :
    ConnectedSpace FigureEight ∧
      PathConnectedSpace FigureEight ∧
      LocallyPathConnectedSpace FigureEight ∧
      IsLocallyQuasinormal figureEightLocallyQuasinormalSubgroup ∧
      ¬ figureEightLocallyQuasinormalSubgroup.Normal ∧
      IsStrongHSLT FigureEight figureEightBase figureEightLocallyQuasinormalSubgroup ∧
      IsHSLT FigureEight figureEightBase figureEightLocallyQuasinormalSubgroup ∧
      IsHomotopicallyHausdorffRel FigureEight figureEightBase
        figureEightLocallyQuasinormalSubgroup ∧
      IsHomotopicallyPathHausdorffRel FigureEight figureEightBase
        figureEightLocallyQuasinormalSubgroup ∧
      IsClosed[qtopTopology figureEightBase]
        (figureEightLocallyQuasinormalSubgroup :
          Set (FundamentalGroup FigureEight figureEightBase)) ∧
      IsClosed[whiskerGroupTopology figureEightBase]
        (figureEightLocallyQuasinormalSubgroup :
          Set (FundamentalGroup FigureEight figureEightBase)) ∧
      HasUniquePathLifting
        (whiskerProj figureEightBase figureEightLocallyQuasinormalSubgroup) ∧
      IsGeneralizedCoveringMap
        (whiskerProj figureEightBase figureEightLocallyQuasinormalSubgroup)
        (whiskerBasepoint figureEightBase figureEightLocallyQuasinormalSubgroup)
        figureEightBase ∧
      (∀ ⦃x : FigureEight⦄ (α : Path figureEightBase x),
        lassoTopology x
            (FundamentalGroup.basepointChangeSubgroup α figureEightLocallyQuasinormalSubgroup) =
          whiskerTopology x
            (FundamentalGroup.basepointChangeSubgroup α figureEightLocallyQuasinormalSubgroup)) :=
  by
    have hQN : IsLocallyQuasinormal figureEightLocallyQuasinormalSubgroup :=
      isLocallyQuasinormal_figureEightLocallyQuasinormalSubgroup
    have hSSLT : IsStrongHSLT FigureEight figureEightBase figureEightLocallyQuasinormalSubgroup :=
      isStrongHSLT_of_semilocallySimplyConnectedSpace figureEightBase
        figureEightLocallyQuasinormalSubgroup
    have hSLT : IsHSLT FigureEight figureEightBase figureEightLocallyQuasinormalSubgroup :=
      hSSLT.isHSLT
    have hhH : IsHomotopicallyHausdorffRel FigureEight figureEightBase
        figureEightLocallyQuasinormalSubgroup :=
      isHomotopicallyHausdorffRel_of_semilocallySimplyConnectedSpace figureEightBase
        figureEightLocallyQuasinormalSubgroup
    have hhpH : IsHomotopicallyPathHausdorffRel FigureEight figureEightBase
        figureEightLocallyQuasinormalSubgroup :=
      isHomotopicallyPathHausdorffRel_of_isHomotopicallyHausdorffRel hSLT.isHSLTAt hQN hhH
    have hwh : IsClosed[whiskerGroupTopology figureEightBase]
        (figureEightLocallyQuasinormalSubgroup :
          Set (FundamentalGroup FigureEight figureEightBase)) :=
      isClosed_whisker_of_isHomotopicallyHausdorffRel hhH
    have hqtop : IsClosed[qtopTopology figureEightBase]
        (figureEightLocallyQuasinormalSubgroup :
          Set (FundamentalGroup FigureEight figureEightBase)) :=
      (isClosed_qtop_iff_isClosed_whisker hSLT.isHSLTAt hQN).mpr hwh
    have hupl : HasUniquePathLifting
        (whiskerProj figureEightBase figureEightLocallyQuasinormalSubgroup) :=
      (isClosed_qtop_iff_hasUniquePathLifting hSLT.isHSLTAt hQN).mp hqtop
    have hgcov : IsGeneralizedCoveringMap
        (whiskerProj figureEightBase figureEightLocallyQuasinormalSubgroup)
        (whiskerBasepoint figureEightBase figureEightLocallyQuasinormalSubgroup)
        figureEightBase :=
      (isGeneralizedCoveringMap_whiskerProj_iff_hasUniquePathLifting
        figureEightLocallyQuasinormalSubgroup).mpr hupl
    have hlasso : ∀ ⦃x : FigureEight⦄ (α : Path figureEightBase x),
        lassoTopology x
            (FundamentalGroup.basepointChangeSubgroup α figureEightLocallyQuasinormalSubgroup) =
          whiskerTopology x
            (FundamentalGroup.basepointChangeSubgroup α figureEightLocallyQuasinormalSubgroup) :=
      (isStrongHSLT_iff_lassoTopology_eq_whiskerTopology hQN).mp hSSLT
    exact ⟨inferInstance, inferInstance, inferInstance, hQN,
      not_normal_figureEightLocallyQuasinormalSubgroup, hSSLT, hSLT, hhH, hhpH, hqtop, hwh, hupl,
      hgcov, hlasso⟩

/-! ### Non-semilocally-simply-connected Peano topological group witness `ℕ → Circle` -/

/-- The countably infinite torus `ℕ → Circle` with the product topology: a connected,
path-connected, locally path-connected compact abelian topological group that is not semilocally
simply connected. -/
abbrev InfiniteTorus : Type := ℕ → Circle

/-- The identity basepoint `fun _ ↦ 1` of `InfiniteTorus`. -/
@[expose] def infiniteTorusBase : InfiniteTorus := fun _ ↦ (1 : Circle)

/-- Definitional unfolding of `infiniteTorusBase`. -/
theorem infiniteTorusBase_def : infiniteTorusBase = fun _ : ℕ ↦ (1 : Circle) := by
  rfl

/-- Coordinate evaluation of `infiniteTorusBase`. -/
@[simp, grind =]
theorem infiniteTorusBase_apply (n : ℕ) : infiniteTorusBase n = 1 := by
  rfl

private theorem isStrongSLT_of_isTopologicalGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (x₀ : G) : IsStrongSLT G x₀ := by
  intro x δ y U hU hxU
  have hbot : FundamentalGroup.basepointChangeSubgroup δ (⊥ : Subgroup (FundamentalGroup G x₀)) =
      ⊥ := by
    ext g
    rw [FundamentalGroup.mem_basepointChangeSubgroup_iff, Subgroup.mem_bot, Subgroup.mem_bot]
    exact MulEquiv.map_eq_one_iff _
  rw [hbot]
  let φ : G ≃ₜ G := Homeomorph.mulLeft (y * x⁻¹)
  let V : Set G := φ '' U
  have hV_open : IsOpen V := φ.isOpenMap U hU
  have hyV : y ∈ V := ⟨x, hxU, by dsimp [φ]; group⟩
  refine ⟨V, hV_open, hyV, fun α g hg ↦ ?_⟩
  obtain ⟨γ, hγV, rfl⟩ := mem_pathLoopSubgroup_iff.mp hg
  let δ₁ : Path (1 : G) 1 :=
    { toFun := fun t ↦ y⁻¹ * γ t
      continuous_toFun := continuous_const.mul γ.continuous
      source' := by rw [γ.source, inv_mul_cancel]
      target' := by rw [γ.target, inv_mul_cancel] }
  let δ_x : Path x x :=
    { toFun := fun t ↦ x * (y⁻¹ * γ t)
      continuous_toFun := continuous_const.mul (continuous_const.mul γ.continuous)
      source' := by rw [γ.source, inv_mul_cancel, mul_one]
      target' := by rw [γ.target, inv_mul_cancel, mul_one] }
  have hδ_x_mem : ∀ t : I, δ_x t ∈ U := by
    intro t
    obtain ⟨u, huU, hu_eq⟩ := hγV t
    have hcalc : x * (y⁻¹ * ((y * x⁻¹) * u)) = u := by group
    change x * (y⁻¹ * γ t) ∈ U
    rw [← hu_eq]
    dsimp [φ]
    rwa [hcalc]
  let f₀ : C(G, G) := ⟨fun w ↦ x * w, continuous_const.mul continuous_id⟩
  let f₁ : C(G, G) := ⟨fun w ↦ y * w, continuous_const.mul continuous_id⟩
  let H : f₀.Homotopy f₁ :=
    { toFun := fun sw ↦ α sw.1 * sw.2
      continuous_toFun := (α.continuous.comp continuous_fst).mul continuous_snd
      map_zero_left := fun w ↦ by simp [f₀, α.source]
      map_one_left := fun w ↦ by simp [f₁, α.target] }
  have htrace := H.fundamentalGroupMulEquivOfPath_evalAt_map (1 : G)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ₁))
  rw [TauCeti.FundamentalGroup.map_fromPath, TauCeti.FundamentalGroup.map_fromPath] at htrace
  have hsymm : (FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt 1)).symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ₁.map f₁.continuous))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ₁.map f₀.continuous)) := by
    rw [← htrace, MulEquiv.symm_apply_apply]
  rw [mulEquivOfPath_symm_fromPath] at hsymm
  have hhom₁ : (((H.evalAt 1).trans (δ₁.map f₁.continuous)).trans (H.evalAt 1).symm).Homotopic
      (δ₁.map f₀.continuous) :=
    Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath hsymm)
  have hx1 : x = f₀ 1 := (mul_one x).symm
  have hhom₂ := hhom₁.pathCast hx1 hx1
  have hlhs : (((H.evalAt 1).trans (δ₁.map f₁.continuous)).trans (H.evalAt 1).symm).cast hx1 hx1 =
      (α.trans γ).trans α.symm := by
    ext t
    simp only [Path.cast_coe, Path.trans_apply, Path.symm_apply,
      ContinuousMap.Homotopy.evalAt_apply]
    split_ifs
    · exact mul_one _
    · change y * (y⁻¹ * γ _) = γ _
      group
    · exact mul_one _
  have hrhs : (δ₁.map f₀.continuous).cast hx1 hx1 = δ_x := by
    ext t
    rfl
  rw [hlhs, hrhs] at hhom₂
  rw [Path.Homotopic.Quotient.eq.mpr hhom₂]
  exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ_x),
    fromPath_mem_openLoopSubgroup hxU hδ_x_mem, 1, Subgroup.mem_bot.mpr rfl, mul_one _⟩

/-- `InfiniteTorus = ℕ → Circle` is a strong small loop transfer (`strong SLT`) space at
`infiniteTorusBase`. -/
theorem isStrongSLT_infiniteTorus : IsStrongSLT InfiniteTorus infiniteTorusBase :=
  isStrongSLT_of_isTopologicalGroup infiniteTorusBase

/-- `InfiniteTorus = ℕ → Circle` is not semilocally simply connected: every neighborhood of
`infiniteTorusBase` unrestricted in some coordinate `n : ℕ` contains an essential circle loop in
coordinate `n`. -/
theorem not_semilocallySimplyConnectedSpace_infiniteTorus :
    ¬ SemilocallySimplyConnectedSpace InfiniteTorus := by
  classical
  intro h
  obtain ⟨U, hU_nhds, hU_loops⟩ := semilocallySimplyConnectedAt_def.mp
    (SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt infiniteTorusBase)
  rw [nhds_pi, Filter.mem_pi] at hU_nhds
  obtain ⟨S, hS_fin, t, ht_nhds, htU⟩ := hU_nhds
  obtain ⟨n, -, hnS⟩ := (infinite_univ.sdiff hS_fin).nonempty
  let incl_n : C(Circle, InfiniteTorus) :=
    ⟨fun z i ↦ if i = n then z else 1,
      continuous_pi fun i ↦ by split_ifs <;> [exact continuous_id; exact continuous_const]⟩
  let proj_n : C(InfiniteTorus, Circle) := ⟨fun f ↦ f n, continuous_apply n⟩
  have hincl_one : incl_n 1 = infiniteTorusBase := by
    ext i
    simp [incl_n]
  let γ_n : Path infiniteTorusBase infiniteTorusBase :=
    (Circle.expLoop.map incl_n.continuous).cast hincl_one.symm hincl_one.symm
  have hγ_range : Set.range γ_n ⊆ U := by
    rintro _ ⟨s, rfl⟩
    apply htU
    intro i hiS
    have hin : i ≠ n := fun heq ↦ hnS (heq ▸ hiS)
    change (if i = n then Circle.expLoop s else 1) ∈ t i
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hin]
    exact mem_of_mem_nhds (ht_nhds i)
  have hnull_torus : γ_n.Homotopic (Path.refl infiniteTorusBase) := hU_loops γ_n hγ_range
  have hnull_proj := hnull_torus.map proj_n
  have hlhs : γ_n.map proj_n.continuous = Circle.expLoop := by
    apply Path.ext
    funext s
    change (if n = n then Circle.expLoop s else 1) = Circle.expLoop s
    simp
  have hrhs : (Path.refl infiniteTorusBase).map proj_n.continuous = Path.refl (1 : Circle) := by
    apply Path.ext
    funext s
    rfl
  rw [hlhs, hrhs] at hnull_proj
  have hmk : Path.Homotopic.Quotient.mk Circle.expLoop =
      Path.Homotopic.Quotient.mk (Path.refl (1 : Circle)) :=
    Path.Homotopic.Quotient.eq.mpr hnull_proj
  have heq_int :=
    congrArg (fun q ↦ Circle.fundamentalGroupMulEquiv 1 (FundamentalGroup.fromPath q)) hmk
  rw [Circle.fundamentalGroupMulEquiv_expLoop, fromPath_mk_refl,
    (Circle.fundamentalGroupMulEquiv 1).map_one] at heq_int
  have h10 : (1 : ℤ) = 0 := by simpa using congrArg Multiplicative.toAdd heq_int
  exact one_ne_zero h10

/-- On the non-semilocally-simply-connected Peano topological group `InfiniteTorus = ℕ → Circle`,
the small-loop subgroup and the Spanier group coincide:
`π₁^s(InfiniteTorus, infiniteTorusBase) = π₁^{sp}(InfiniteTorus, infiniteTorusBase)`. -/
theorem smallLoopGroup_eq_spanierGroup_infiniteTorus :
    smallLoopGroup InfiniteTorus infiniteTorusBase =
      spanierGroup InfiniteTorus infiniteTorusBase :=
  smallLoopGroup_eq_spanierGroup_of_isStrongSLTAt isStrongSLT_infiniteTorus.isStrongHSLTAt

/-- Simultaneous intended-domain witness on `InfiniteTorus = ℕ → Circle` establishing that the
Peano and strong-SLT hypotheses of the lasso/whisker and small-loop/Spanier theorems hold strictly
beyond semilocally simply connected spaces. -/
theorem infiniteTorus_joint_peano_strongSLT_witness :
    ConnectedSpace InfiniteTorus ∧
      PathConnectedSpace InfiniteTorus ∧
      LocallyPathConnectedSpace InfiniteTorus ∧
      ¬ SemilocallySimplyConnectedSpace InfiniteTorus ∧
      IsStrongSLT InfiniteTorus infiniteTorusBase ∧
      whiskerGroupTopology infiniteTorusBase = lassoGroupTopology infiniteTorusBase ∧
      smallLoopGroup InfiniteTorus infiniteTorusBase =
        spanierGroup InfiniteTorus infiniteTorusBase :=
  ⟨inferInstance, inferInstance, inferInstance, not_semilocallySimplyConnectedSpace_infiniteTorus,
    isStrongSLT_infiniteTorus,
    whiskerGroupTopology_eq_lassoGroupTopology_of_isStrongSLT isStrongSLT_infiniteTorus,
    smallLoopGroup_eq_spanierGroup_infiniteTorus⟩

end Papers.arxiv_2302_13746
