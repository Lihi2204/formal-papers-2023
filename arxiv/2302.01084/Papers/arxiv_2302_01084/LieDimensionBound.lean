module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Satomi, "Inequality on the optimal
   constant of Young's convolution inequality for locally compact groups and their closed
   subgroups", arXiv:2302.01084, https://arxiv.org/abs/2302.01084, DOI:
   https://doi.org/10.1007/s10231-023-01382-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.LocallyCompactGroupLie.MalcevIwasawa
public import Papers.arxiv_2302_01084.EuclideanComparison

import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.Subgroup.Center
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Lie-Group Dimension Bound and the Optimal Young Constant

This module formalizes Section 5 (`sec:non-compact-dimension`) and Corollary 1.3
(`cor:Young-non-compact-dimension`) of Takashi Satomi, *Inequality on the optimal constant of
Young's convolution inequality for locally compact groups and their closed subgroups*:

1. Class $\mathcal{A}$ (`IsFiniteSemisimpleCenterLieGroup`): connected finite-dimensional real Lie
   groups $G$ whose semisimple quotient $G / R$ has finite center, with isomorphism invariance,
   closure under solvable radicals and semisimple quotients, and membership of connected solvable
   Lie groups.
2. Maximal-compact dimension reductions (`lem:non-compact-dimension-deduce`), including a concrete
   counterexample (`maxCompactDim_additive_normal_counterexample`) showing the connectedness
   omission for normal subgroups $H \trianglelefteq G$ in part (1), the sharp connected-normal
   repair (`maxCompactDim_eq_add_quotient_of_connected`), codimension-one solvable reduction
   (`exists_closed_normal_inA_of_isSolvable`), and the Iwasawa $AN$ reduction when no nontrivial
   proper connected normal factor exists (`exists_closed_iwasawa_subgroup_of_not_normal_factor`).
3. Inductive dimension-inequality machinery (`nonCompactDimIneq`, `nonCompactDimIneq_of_isSolvable`,
   `nonCompactDimIneq_of_order_reversing`) and its equality specialization
   (`nonCompactDimEq_of_isSolvable`, `maxCompactDim_eq_freeRank_ker_projHom_of_isSolvable`).
4. The non-compact dimension upper bound (`youngConst_noncompact_dim_bound`) on $Y(p_1, p_2; G)$
   for every $G \in \mathcal{A}$.

All results in Section 5(1)--(3), Lemma 5.3(1)--(2), and Lemma 5.1(1)--(2) are proved under
standard Lean axioms; Lemma 5.3(3), Lemma 5.1(3), Example 5.2(2), and Corollary 1.3 additionally
use the published Malcev--Iwasawa, Hilgert--Neeb, Knapp--Iwasawa, and Cartan structure
megatheorems from `PaperLib.Topology.LocallyCompactGroupLie.MalcevIwasawa`.
-/

public section

namespace Papers.arxiv_2302_01084

open Filter MeasureTheory Set Topology
open scoped ENNReal

universe u

private def topContinuousMulEquiv (G : Type*) [Group G] [TopologicalSpace G] :
    (⊤ : Subgroup G) ≃ₜ* G :=
  { toFun := Subtype.val
    invFun := fun x ↦ ⟨x, trivial⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_id.subtype_mk _ }

private def botContinuousMulEquivOfSubsingleton (G : Type*) [Group G] [TopologicalSpace G]
    [Subsingleton G] : (⊥ : Subgroup G) ≃ₜ* G :=
  { toFun := Subtype.val
    invFun := fun _ ↦ 1
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ Subsingleton.elim _ _
    map_mul' := fun _ _ ↦ rfl
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_const }

/-! ### Class $\mathcal{A}$: Connected Lie Groups with Finite-Center Semisimple Quotient -/

/-- A group equipped with a topology belongs to class $\mathcal{A}$ if it is a connected
finite-dimensional smooth real Lie group whose quotient by its connected solvable radical has
finite center. -/
def IsFiniteSemisimpleCenterLieGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  TopologicalGroup.IsFiniteDimRealLieGroup G ∧
    ConnectedSpace G ∧
    Finite (Subgroup.center (G ⧸ TopologicalGroup.lieRadical G))

/-- Unapplied definitional equation for `IsFiniteSemisimpleCenterLieGroup`. -/
theorem isFiniteSemisimpleCenterLieGroup_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsFiniteSemisimpleCenterLieGroup G =
      (TopologicalGroup.IsFiniteDimRealLieGroup G ∧
        ConnectedSpace G ∧
        Finite (Subgroup.center (G ⧸ TopologicalGroup.lieRadical G))) := by
  rfl

/-- Characterization of `IsFiniteSemisimpleCenterLieGroup`. -/
@[simp, grind =]
theorem isFiniteSemisimpleCenterLieGroup_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsFiniteSemisimpleCenterLieGroup G ↔
      TopologicalGroup.IsFiniteDimRealLieGroup G ∧
        ConnectedSpace G ∧
        Finite (Subgroup.center (G ⧸ TopologicalGroup.lieRadical G)) := by
  rfl

section ClassA

/-- Every group in class $\mathcal{A}$ is a finite-dimensional smooth real Lie group. -/
theorem IsFiniteSemisimpleCenterLieGroup.isFiniteDimRealLieGroup {G : Type*} [Group G]
    [TopologicalSpace G] (h : IsFiniteSemisimpleCenterLieGroup G) :
    TopologicalGroup.IsFiniteDimRealLieGroup G :=
  h.1

/-- Every group in class $\mathcal{A}$ is connected. -/
theorem IsFiniteSemisimpleCenterLieGroup.connectedSpace {G : Type*} [Group G] [TopologicalSpace G]
    (h : IsFiniteSemisimpleCenterLieGroup G) : ConnectedSpace G :=
  h.2.1

/-- For any group in class $\mathcal{A}$, the center of $G / R$ is finite. -/
theorem IsFiniteSemisimpleCenterLieGroup.finite_center_quotient {G : Type*} [Group G]
    [TopologicalSpace G] (h : IsFiniteSemisimpleCenterLieGroup G) :
    Finite (Subgroup.center (G ⧸ TopologicalGroup.lieRadical G)) :=
  h.2.2

/-- Every group in class $\mathcal{A}$ is a topological group. -/
theorem IsFiniteSemisimpleCenterLieGroup.isTopologicalGroup {G : Type*} [Group G]
    [TopologicalSpace G] (h : IsFiniteSemisimpleCenterLieGroup G) : IsTopologicalGroup G :=
  h.isFiniteDimRealLieGroup.isTopologicalGroup

/-- Every group in class $\mathcal{A}$ is Hausdorff. -/
theorem IsFiniteSemisimpleCenterLieGroup.t2Space {G : Type*} [Group G] [TopologicalSpace G]
    (h : IsFiniteSemisimpleCenterLieGroup G) : T2Space G :=
  h.isFiniteDimRealLieGroup.t2Space

/-- Every group in class $\mathcal{A}$ is locally compact. -/
theorem IsFiniteSemisimpleCenterLieGroup.locallyCompactSpace {G : Type*} [Group G]
    [TopologicalSpace G] (h : IsFiniteSemisimpleCenterLieGroup G) : LocallyCompactSpace G :=
  h.isFiniteDimRealLieGroup.locallyCompactSpace

/-- Every group in class $\mathcal{A}$ has a second-countable topology. -/
theorem IsFiniteSemisimpleCenterLieGroup.secondCountableTopology {G : Type*} [Group G]
    [TopologicalSpace G] (h : IsFiniteSemisimpleCenterLieGroup G) :
    SecondCountableTopology G := by
  have _ := h.connectedSpace
  exact h.isFiniteDimRealLieGroup.secondCountableTopology_of_connected

/-- Transporting `IsFiniteSemisimpleCenterLieGroup` along a continuous multiplicative
equivalence `e : H ≃ₜ* G`. -/
theorem IsFiniteSemisimpleCenterLieGroup.of_continuousMulEquiv {G H : Type*} [Group G]
    [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hG : IsFiniteSemisimpleCenterLieGroup G) (e : H ≃ₜ* G) :
    IsFiniteSemisimpleCenterLieGroup H := by
  have hH_lie := hG.isFiniteDimRealLieGroup.of_continuousMulEquiv e
  have _ := hG.connectedSpace
  have hH_conn : ConnectedSpace H :=
    e.symm.toHomeomorph.surjective.connectedSpace e.symm.continuous
  let eqQuot :
      (H ⧸ TopologicalGroup.lieRadical H) ≃* (G ⧸ TopologicalGroup.lieRadical G) :=
    QuotientGroup.congr (TopologicalGroup.lieRadical H) (TopologicalGroup.lieRadical G)
      e.toMulEquiv (TopologicalGroup.lieRadical_map_continuousMulEquiv e)
  let eqCent := Subgroup.centerCongr eqQuot
  have _ := hG.finite_center_quotient
  exact ⟨hH_lie, hH_conn, (Equiv.finite_iff eqCent.toEquiv).mpr inferInstance⟩

/-- Invariance of `IsFiniteSemisimpleCenterLieGroup` under topological group isomorphisms. -/
theorem isFiniteSemisimpleCenterLieGroup_congr {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : H ≃ₜ* G) :
    IsFiniteSemisimpleCenterLieGroup H ↔ IsFiniteSemisimpleCenterLieGroup G :=
  ⟨fun h ↦ h.of_continuousMulEquiv e.symm, fun h ↦ h.of_continuousMulEquiv e⟩

/-- Every connected solvable finite-dimensional real Lie group belongs to class $\mathcal{A}$. -/
theorem IsFiniteSemisimpleCenterLieGroup.of_isSolvable {G : Type*} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G] [Group.IsSolvable G] :
    IsFiniteSemisimpleCenterLieGroup G := by
  have htop : TopologicalGroup.lieRadical G = ⊤ :=
    (TopologicalGroup.lieRadical_eq_top_iff_isSolvable hG).mpr inferInstance
  let eqQuot : (G ⧸ TopologicalGroup.lieRadical G) ≃* (G ⧸ (⊤ : Subgroup G)) :=
    QuotientGroup.congr (TopologicalGroup.lieRadical G) (⊤ : Subgroup G)
      (MulEquiv.refl G) (by simp [htop])
  let eqCent := Subgroup.centerCongr eqQuot
  have _ : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_iff.mpr rfl
  exact ⟨hG, inferInstance, (Equiv.finite_iff eqCent.toEquiv).mpr inferInstance⟩

/-- Every subsingleton topological group belongs to class $\mathcal{A}$. -/
theorem isFiniteSemisimpleCenterLieGroup_subsingleton {G : Type*} [Group G] [TopologicalSpace G]
    [Subsingleton G] : IsFiniteSemisimpleCenterLieGroup G := by
  have _ : ConnectedSpace G := ⟨⟨1⟩⟩
  have _ : Group.IsSolvable G := Group.isSolvable_of_comm (fun _ _ ↦ Subsingleton.elim _ _)
  exact .of_isSolvable (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G)

/-- `Multiplicative ℝ` belongs to class $\mathcal{A}$. -/
theorem isFiniteSemisimpleCenterLieGroup_multiplicative_real :
    IsFiniteSemisimpleCenterLieGroup (Multiplicative ℝ) := by
  have _ : ConnectedSpace (Multiplicative ℝ) :=
    Multiplicative.ofAdd.surjective.connectedSpace continuous_ofAdd
  exact .of_isSolvable TopologicalGroup.isFiniteDimRealLieGroup_multiplicative_real

/-- `Circle` belongs to class $\mathcal{A}$. -/
theorem isFiniteSemisimpleCenterLieGroup_circle : IsFiniteSemisimpleCenterLieGroup Circle :=
  .of_isSolvable TopologicalGroup.isFiniteDimRealLieGroup_circle

/-- The connected solvable radical of any finite-dimensional real Lie group lies in
class $\mathcal{A}$. -/
theorem IsFiniteSemisimpleCenterLieGroup.lieRadical {G : Type*} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsFiniteSemisimpleCenterLieGroup (TopologicalGroup.lieRadical G) := by
  have _ := TopologicalGroup.connectedSpace_lieRadical hG
  have _ := TopologicalGroup.isSolvable_lieRadical hG
  exact .of_isSolvable (hG.isClosed_subgroup (TopologicalGroup.isClosed_lieRadical hG))

/-- The semisimple quotient $G / R$ of a group in class $\mathcal{A}$ belongs to
class $\mathcal{A}$. -/
theorem IsFiniteSemisimpleCenterLieGroup.quotient_lieRadical {G : Type*} [Group G]
    [TopologicalSpace G] (hA : IsFiniteSemisimpleCenterLieGroup G) :
    IsFiniteSemisimpleCenterLieGroup (G ⧸ TopologicalGroup.lieRadical G) := by
  let R := TopologicalGroup.lieRadical G
  have hG := hA.isFiniteDimRealLieGroup
  have _ := hA.connectedSpace
  have _ := hA.isTopologicalGroup
  have hQ_lie := hG.quotient_normal R (TopologicalGroup.isClosed_lieRadical hG)
  have hQ_conn : ConnectedSpace (G ⧸ R) :=
    (QuotientGroup.mk'_surjective R).connectedSpace continuous_quotient_mk'
  have hR_bot : TopologicalGroup.lieRadical (G ⧸ R) = ⊥ :=
    TopologicalGroup.lieRadical_quotient_lieRadical_eq_bot hG
  let e₁ : ((G ⧸ R) ⧸ TopologicalGroup.lieRadical (G ⧸ R)) ≃*
      ((G ⧸ R) ⧸ (⊥ : Subgroup (G ⧸ R))) :=
    QuotientGroup.congr (TopologicalGroup.lieRadical (G ⧸ R)) (⊥ : Subgroup (G ⧸ R))
      (MulEquiv.refl (G ⧸ R)) (by simp [hR_bot])
  let e₂ : ((G ⧸ R) ⧸ (⊥ : Subgroup (G ⧸ R))) ≃* (G ⧸ R) :=
    QuotientGroup.quotientBotContinuousMulEquiv.toMulEquiv
  let eqCent := Subgroup.centerCongr (e₁.trans e₂)
  have _ := hA.finite_center_quotient
  exact ⟨hQ_lie, hQ_conn, (Equiv.finite_iff eqCent.toEquiv).mpr inferInstance⟩

/-- The full subgroup `(⊤ : Subgroup G)` of a group in class $\mathcal{A}$ belongs to
class $\mathcal{A}$. -/
theorem IsFiniteSemisimpleCenterLieGroup.top {G : Type*} [Group G] [TopologicalSpace G]
    (hA : IsFiniteSemisimpleCenterLieGroup G) :
    IsFiniteSemisimpleCenterLieGroup (⊤ : Subgroup G) :=
  hA.of_continuousMulEquiv (topContinuousMulEquiv G)

end ClassA

/-! ### Maximal-Compact Dimension Reductions and Erratum Counterexample -/

section DimensionReductions

/-- Counterexample demonstrating that additivity of maximal-compact dimension across closed normal
subgroups fails in general when the normal subgroup is disconnected (here `ℤ ≤ ℝ`). -/
theorem maxCompactDim_additive_normal_counterexample :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      TopologicalGroup.IsFiniteDimRealLieGroup G ∧
      ConnectedSpace G ∧
      ∃ (H : Subgroup G) (_ : H.Normal),
        IsClosed (H : Set G) ∧
        TopologicalGroup.maxCompactDim G ≠
          TopologicalGroup.maxCompactDim H + TopologicalGroup.maxCompactDim (G ⧸ H) := by
  have _ : ConnectedSpace (Multiplicative ℝ) :=
    Multiplicative.ofAdd.surjective.connectedSpace continuous_ofAdd
  exact ⟨Multiplicative ℝ, inferInstance, inferInstance,
    TopologicalGroup.isFiniteDimRealLieGroup_multiplicative_real, inferInstance,
    TopologicalGroup.intSubgroupReal, inferInstance,
    TopologicalGroup.isClosed_intSubgroupReal,
    TopologicalGroup.maxCompactDim_intSubgroupReal_counterexample⟩

/-- Explicit failure `0 ≠ 0 + 1` of maximal-compact dimension additivity for the closed discrete
normal subgroup `ℤ ≤ ℝ`. -/
theorem maxCompactDim_multiplicative_real_intSubgroupReal_ne :
    TopologicalGroup.maxCompactDim (Multiplicative ℝ) ≠
      TopologicalGroup.maxCompactDim TopologicalGroup.intSubgroupReal +
        TopologicalGroup.maxCompactDim (Multiplicative ℝ ⧸ TopologicalGroup.intSubgroupReal) :=
  TopologicalGroup.maxCompactDim_intSubgroupReal_counterexample

/-- Sharp repaired additivity of maximal-compact dimension for connected closed normal subgroups
of a connected finite-dimensional real Lie group. -/
theorem maxCompactDim_eq_add_quotient_of_connected {G : Type*} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) [ConnectedSpace H] :
    TopologicalGroup.maxCompactDim G =
      TopologicalGroup.maxCompactDim H + TopologicalGroup.maxCompactDim (G ⧸ H) :=
  TopologicalGroup.maxCompactDim_eq_add_quotient hG H hH

/-- Every connected solvable finite-dimensional real Lie group of dimension at least `2` admits a
closed normal subgroup $H \trianglelefteq G$ with $H, G / H \in \mathcal{A}$ and
$1 \le \dim H < \dim G$. -/
theorem exists_closed_normal_inA_of_isSolvable {G : Type*} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G] [Group.IsSolvable G]
    (hdim : 2 ≤ TopologicalGroup.lieDim G) :
    ∃ (H : Subgroup G) (_ : H.Normal), IsClosed (H : Set G) ∧
      IsFiniteSemisimpleCenterLieGroup H ∧ IsFiniteSemisimpleCenterLieGroup (G ⧸ H) ∧
      1 ≤ TopologicalGroup.lieDim H ∧ TopologicalGroup.lieDim H < TopologicalGroup.lieDim G := by
  obtain ⟨H, hHn, hHcl, hHconn, hHsolv, hQcomm, hdimQ, hdimG⟩ :=
    TopologicalGroup.exists_closed_normal_connected_codim_one_of_isSolvable hG (by omega)
  have _ := hHn; have _ := hHconn; have _ := hHsolv; have _ := hQcomm
  have _ := hG.isTopologicalGroup
  have hH_lie := hG.isClosed_subgroup hHcl
  have hQ_lie := hG.quotient_normal H hHcl
  have _ : ConnectedSpace (G ⧸ H) :=
    (QuotientGroup.mk'_surjective H).connectedSpace continuous_quotient_mk'
  have _ : Group.IsSolvable (G ⧸ H) := Group.isSolvable_of_comm IsMulCommutative.is_comm.1
  exact ⟨H, inferInstance, hHcl, .of_isSolvable hH_lie, .of_isSolvable hQ_lie,
    by omega, by omega⟩

/-- If $G \in \mathcal{A}$ has dimension at least `2` and admits no proper nontrivial closed normal
factorization in $\mathcal{A}$, then $G$ is semisimple with finite center and its Iwasawa $AN$
subgroup provides a closed subgroup $H \in \mathcal{A}$ of strictly smaller dimension with the
same noncompact dimension $\dim H - r(H) = \dim G - r(G)$. -/
theorem exists_closed_iwasawa_subgroup_of_not_normal_factor {G : Type*} [Group G]
    [TopologicalSpace G] (hA : IsFiniteSemisimpleCenterLieGroup G)
    (hdim : 2 ≤ TopologicalGroup.lieDim G)
    (hnot : ¬ ∃ (H : Subgroup G) (_ : H.Normal), IsClosed (H : Set G) ∧
      IsFiniteSemisimpleCenterLieGroup H ∧ IsFiniteSemisimpleCenterLieGroup (G ⧸ H) ∧
      1 ≤ TopologicalGroup.lieDim H ∧ TopologicalGroup.lieDim H < TopologicalGroup.lieDim G) :
    ∃ H : Subgroup G, IsClosed (H : Set G) ∧ IsFiniteSemisimpleCenterLieGroup H ∧
      TopologicalGroup.lieDim H < TopologicalGroup.lieDim G ∧
      TopologicalGroup.lieDim H - TopologicalGroup.maxCompactDim H =
        TopologicalGroup.lieDim G - TopologicalGroup.maxCompactDim G := by
  let R := TopologicalGroup.lieRadical G
  have hG := hA.isFiniteDimRealLieGroup
  have _ := hA.connectedSpace
  have _ := hA.isTopologicalGroup
  have hnot_solv : ¬ Group.IsSolvable G := fun _ ↦
    hnot (exists_closed_normal_inA_of_isSolvable hG hdim)
  have hR_ne_top : R ≠ ⊤ :=
    mt (TopologicalGroup.lieRadical_eq_top_iff_isSolvable hG).mp hnot_solv
  have hR_cl := TopologicalGroup.isClosed_lieRadical hG
  have _ := TopologicalGroup.connectedSpace_lieRadical hG
  have hR_lt : TopologicalGroup.lieDim R < TopologicalGroup.lieDim G :=
    lt_of_le_of_ne (TopologicalGroup.lieDim_subgroup_le hG hR_cl) fun heq ↦
      hR_ne_top (TopologicalGroup.eq_top_of_isClosed_connected_lieDim_eq hG hR_cl heq)
  have hR_dim0 : TopologicalGroup.lieDim R = 0 := by
    by_contra hne
    exact hnot ⟨R, inferInstance, hR_cl, .lieRadical hG, hA.quotient_lieRadical,
      Nat.pos_of_ne_zero hne, hR_lt⟩
  have hR_lie := hG.isClosed_subgroup hR_cl
  have _ : Subsingleton R :=
    TopologicalGroup.subsingleton_of_lieDim_eq_zero_of_connected hR_lie hR_dim0
  have hR_bot : R = ⊥ := eq_bot_iff.mpr fun x hx ↦
    Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : R) 1))
  let e₁ : (G ⧸ R) ≃* (G ⧸ (⊥ : Subgroup G)) :=
    QuotientGroup.congr R (⊥ : Subgroup G) (MulEquiv.refl G) (by simp [hR_bot])
  let e₂ : (G ⧸ (⊥ : Subgroup G)) ≃* G :=
    QuotientGroup.quotientBotContinuousMulEquiv.toMulEquiv
  let eqCent := Subgroup.centerCongr (e₁.trans e₂)
  have _ := hA.finite_center_quotient
  have hZ : Finite (Subgroup.center G) := (Equiv.finite_iff eqCent.toEquiv).mp inferInstance
  obtain ⟨K, S, hS_cl, hK_max, hS_solv, hS_sc, _, hdim_KS⟩ :=
    TopologicalGroup.knapp_iwasawa_semisimple_finite_center G hG hR_bot hZ
  have _ := hS_solv
  have _ := hS_sc
  have hS_lie := hG.isClosed_subgroup hS_cl
  have hS_A : IsFiniteSemisimpleCenterLieGroup S := .of_isSolvable hS_lie
  have hS_max0 : TopologicalGroup.maxCompactDim S = 0 :=
    TopologicalGroup.maxCompactDim_eq_zero_of_simplyConnected_isSolvable hS_lie
  have hS_lt : TopologicalGroup.lieDim S < TopologicalGroup.lieDim G := by
    refine lt_of_le_of_ne (TopologicalGroup.lieDim_subgroup_le hG hS_cl) fun heq ↦ ?_
    have hS_top : S = ⊤ :=
      TopologicalGroup.eq_top_of_isClosed_connected_lieDim_eq hG hS_cl heq
    have _ : Group.IsSolvable (⊤ : Subgroup G) := hS_top ▸ hS_solv
    exact hnot_solv (Group.isSolvable_of_surjective
      (f := (topContinuousMulEquiv G).toMulEquiv.toMonoidHom)
      (topContinuousMulEquiv G).surjective)
  have hG_max := TopologicalGroup.maxCompactDim_eq_lieDim_of_isMaximalCompact hG hK_max
  exact ⟨S, hS_cl, hS_A, hS_lt, by omega⟩

end DimensionReductions

/-! ### Inductive Non-Compact Dimension Inequality -/

/-- The noncompact-dimension inequality $I(G)$ for a real-valued group functional $d$:
$d_{\mathbb{R}} \dim G + (d_{\mathbb{T}} - d_{\mathbb{R}}) r(G) \le d(G)$. -/
def nonCompactDimIneq (d : ∀ (H : Type u) [Group H] [TopologicalSpace H], ℝ)
    (dR dT : ℝ) (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  dR * (TopologicalGroup.lieDim G : ℝ) +
    (dT - dR) * (TopologicalGroup.maxCompactDim G : ℝ) ≤ d G

/-- Unapplied definitional equation for `nonCompactDimIneq`. -/
theorem nonCompactDimIneq_def (d : ∀ (H : Type u) [Group H] [TopologicalSpace H], ℝ)
    (dR dT : ℝ) (G : Type u) [Group G] [TopologicalSpace G] :
    nonCompactDimIneq d dR dT G =
      (dR * (TopologicalGroup.lieDim G : ℝ) +
        (dT - dR) * (TopologicalGroup.maxCompactDim G : ℝ) ≤ d G) := by
  rfl

/-- Characterization of `nonCompactDimIneq`. -/
@[simp, grind =]
theorem nonCompactDimIneq_iff (d : ∀ (H : Type u) [Group H] [TopologicalSpace H], ℝ)
    (dR dT : ℝ) (G : Type u) [Group G] [TopologicalSpace G] :
    nonCompactDimIneq d dR dT G ↔
      dR * (TopologicalGroup.lieDim G : ℝ) +
        (dT - dR) * (TopologicalGroup.maxCompactDim G : ℝ) ≤ d G := by
  rfl

section DimensionBound

/-- Closed-normal-quotient inheritance step for `nonCompactDimIneq`. -/
theorem nonCompactDimIneq_of_normal_quotient
    {d : ∀ (H : Type u) [Group H] [TopologicalSpace H], ℝ} {dR dT : ℝ}
    (hd_normal : ∀ {K : Type u} [Group K] [TopologicalSpace K],
      IsFiniteSemisimpleCenterLieGroup K → ∀ (H : Subgroup K) [H.Normal],
      IsClosed (H : Set K) → IsFiniteSemisimpleCenterLieGroup H →
      IsFiniteSemisimpleCenterLieGroup (K ⧸ H) → d H + d (K ⧸ H) ≤ d K)
    {G : Type u} [Group G] [TopologicalSpace G] (hA : IsFiniteSemisimpleCenterLieGroup G)
    (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G))
    (hHA : IsFiniteSemisimpleCenterLieGroup H)
    (hQA : IsFiniteSemisimpleCenterLieGroup (G ⧸ H))
    (hIH : nonCompactDimIneq d dR dT H) (hIQ : nonCompactDimIneq d dR dT (G ⧸ H)) :
    nonCompactDimIneq d dR dT G := by
  have hG := hA.isFiniteDimRealLieGroup
  have _ := hA.connectedSpace
  have _ := hHA.connectedSpace
  have hdim : (TopologicalGroup.lieDim G : ℝ) =
      (TopologicalGroup.lieDim H : ℝ) + (TopologicalGroup.lieDim (G ⧸ H) : ℝ) := by
    exact_mod_cast TopologicalGroup.lieDim_eq_add_quotient hG H hH
  have hmax : (TopologicalGroup.maxCompactDim G : ℝ) =
      (TopologicalGroup.maxCompactDim H : ℝ) +
        (TopologicalGroup.maxCompactDim (G ⧸ H) : ℝ) := by
    exact_mod_cast TopologicalGroup.maxCompactDim_eq_add_quotient hG H hH
  have hdn := hd_normal hA H hH hHA hQA
  rw [nonCompactDimIneq_iff] at hIH hIQ ⊢
  have hlin : dR * (TopologicalGroup.lieDim G : ℝ) +
      (dT - dR) * (TopologicalGroup.maxCompactDim G : ℝ) =
      (dR * (TopologicalGroup.lieDim H : ℝ) +
        (dT - dR) * (TopologicalGroup.maxCompactDim H : ℝ)) +
      (dR * (TopologicalGroup.lieDim (G ⧸ H) : ℝ) +
        (dT - dR) * (TopologicalGroup.maxCompactDim (G ⧸ H) : ℝ)) := by
    rw [hdim, hmax]; ring
  linarith

private theorem nonCompactDimIneq_of_isSolvable_aux
    {d : ∀ (H : Type u) [Group H] [TopologicalSpace H], ℝ} {dR dT : ℝ}
    (hd_real : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Multiplicative ℝ) → d H = dR)
    (hd_circle : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Circle) → d H = dT)
    (hd_normal : ∀ {K : Type u} [Group K] [TopologicalSpace K],
      IsFiniteSemisimpleCenterLieGroup K → ∀ (H : Subgroup K) [H.Normal],
      IsClosed (H : Set K) → IsFiniteSemisimpleCenterLieGroup H →
      IsFiniteSemisimpleCenterLieGroup (K ⧸ H) → d H + d (K ⧸ H) ≤ d K) :
    ∀ (n : ℕ) {G : Type u} [Group G] [TopologicalSpace G],
      TopologicalGroup.IsFiniteDimRealLieGroup G → ∀ [ConnectedSpace G] [Group.IsSolvable G]
      [Nontrivial G], TopologicalGroup.lieDim G = n → nonCompactDimIneq d dR dT G
  | n, G, _, _, hG, _, _, _, hn => by
    by_cases hn0 : n = 0
    · subst hn0
      have _ := TopologicalGroup.subsingleton_of_lieDim_eq_zero_of_connected hG hn
      exact absurd (inferInstance : Nontrivial G) (not_nontrivial G)
    · by_cases hn1 : n = 1
      · subst hn1
        have hA : IsFiniteSemisimpleCenterLieGroup G := .of_isSolvable hG
        rcases TopologicalGroup.nonempty_continuousMulEquiv_real_or_circle_of_lieDim_eq_one
            hG hn with hR | hC
        · obtain ⟨eR⟩ := hR
          rw [nonCompactDimIneq_iff, hn, hd_real hA ⟨eR⟩,
            TopologicalGroup.maxCompactDim_congr eR,
            TopologicalGroup.maxCompactDim_multiplicative_real]
          simp
        · obtain ⟨eC⟩ := hC
          rw [nonCompactDimIneq_iff, hn, hd_circle hA ⟨eC⟩,
            TopologicalGroup.maxCompactDim_congr eC, TopologicalGroup.maxCompactDim_circle]
          norm_num
      · obtain ⟨H, hHn, hHcl, hHconn, hHsolv, hQcomm, hdimQ, hdimG⟩ :=
          TopologicalGroup.exists_closed_normal_connected_codim_one_of_isSolvable hG (by omega)
        have _ := hHn; have _ := hHconn; have _ := hHsolv; have _ := hQcomm
        have _ := hG.isTopologicalGroup
        have hH_lie := hG.isClosed_subgroup hHcl
        have hQ_lie := hG.quotient_normal H hHcl
        have _ : ConnectedSpace (G ⧸ H) :=
          (QuotientGroup.mk'_surjective H).connectedSpace continuous_quotient_mk'
        have _ : Group.IsSolvable (G ⧸ H) :=
          Group.isSolvable_of_comm IsMulCommutative.is_comm.1
        have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ ↦ by
          have h0 := TopologicalGroup.lieDim_subsingleton (G := H); omega
        have _ : Nontrivial (G ⧸ H) := not_subsingleton_iff_nontrivial.mp fun _ ↦ by
          have h0 := TopologicalGroup.lieDim_subsingleton (G := G ⧸ H); omega
        have hIH := nonCompactDimIneq_of_isSolvable_aux hd_real hd_circle hd_normal
          (TopologicalGroup.lieDim H) hH_lie rfl
        have hIQ := nonCompactDimIneq_of_isSolvable_aux hd_real hd_circle hd_normal
          (TopologicalGroup.lieDim (G ⧸ H)) hQ_lie rfl
        exact nonCompactDimIneq_of_normal_quotient hd_normal (.of_isSolvable hG) H hHcl
          (.of_isSolvable hH_lie) (.of_isSolvable hQ_lie) hIH hIQ
termination_by n => n
decreasing_by all_goals omega

/-- Every nontrivial connected solvable finite-dimensional real Lie group satisfies the inductive
noncompact-dimension inequality `nonCompactDimIneq d dR dT G`. -/
theorem nonCompactDimIneq_of_isSolvable
    {d : ∀ (H : Type u) [Group H] [TopologicalSpace H], ℝ} {dR dT : ℝ}
    (hd_real : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Multiplicative ℝ) → d H = dR)
    (hd_circle : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Circle) → d H = dT)
    (hd_normal : ∀ {K : Type u} [Group K] [TopologicalSpace K],
      IsFiniteSemisimpleCenterLieGroup K → ∀ (H : Subgroup K) [H.Normal],
      IsClosed (H : Set K) → IsFiniteSemisimpleCenterLieGroup H →
      IsFiniteSemisimpleCenterLieGroup (K ⧸ H) → d H + d (K ⧸ H) ≤ d K)
    {G : Type u} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    [Group.IsSolvable G] [Nontrivial G] :
    nonCompactDimIneq d dR dT G :=
  nonCompactDimIneq_of_isSolvable_aux hd_real hd_circle hd_normal (TopologicalGroup.lieDim G) hG rfl

private theorem nonCompactDimIneq_of_order_reversing_aux
    {d : ∀ (H : Type u) [Group H] [TopologicalSpace H], ℝ} {dR : ℝ}
    (hd_real : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Multiplicative ℝ) → d H = dR)
    (hd_circle_zero : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Circle) → d H = 0)
    (hd_normal : ∀ {K : Type u} [Group K] [TopologicalSpace K],
      IsFiniteSemisimpleCenterLieGroup K → ∀ (H : Subgroup K) [H.Normal],
      IsClosed (H : Set K) → IsFiniteSemisimpleCenterLieGroup H →
      IsFiniteSemisimpleCenterLieGroup (K ⧸ H) → d H + d (K ⧸ H) ≤ d K)
    (hd_order : ∀ {K : Type u} [Group K] [TopologicalSpace K],
      IsFiniteSemisimpleCenterLieGroup K → ∀ (H : Subgroup K),
      IsClosed (H : Set K) → IsFiniteSemisimpleCenterLieGroup H → 0 ≤ d H ∧ d H ≤ d K) :
    ∀ (n : ℕ) {G : Type u} [Group G] [TopologicalSpace G],
      IsFiniteSemisimpleCenterLieGroup G → TopologicalGroup.lieDim G = n →
      nonCompactDimIneq d dR 0 G
  | n, G, _, _, hA, hn => by
    have hG := hA.isFiniteDimRealLieGroup
    have _ := hA.connectedSpace
    have _ := hA.isTopologicalGroup
    by_cases hn0 : n = 0
    · subst hn0
      have _ : Subsingleton G :=
        TopologicalGroup.subsingleton_of_lieDim_eq_zero_of_connected hG hn
      have hmax0 : TopologicalGroup.maxCompactDim G = 0 :=
        TopologicalGroup.maxCompactDim_subsingleton G
      obtain ⟨h0, hle⟩ := hd_order hA (⊤ : Subgroup G) isClosed_univ hA.top
      rw [nonCompactDimIneq_iff, hn, hmax0]
      simpa using h0.trans hle
    · by_cases hn1 : n = 1
      · subst hn1
        have _ : IsMulCommutative G :=
          TopologicalGroup.isMulCommutative_of_lieDim_le_one_of_connected hG (by omega)
        have _ : Group.IsSolvable G := Group.isSolvable_of_comm IsMulCommutative.is_comm.1
        have _ : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun _ ↦ by
          have h0 := TopologicalGroup.lieDim_subsingleton (G := G); omega
        exact nonCompactDimIneq_of_isSolvable hd_real hd_circle_zero hd_normal hG
      · by_cases hcond : ∃ (H : Subgroup G) (_ : H.Normal), IsClosed (H : Set G) ∧
            IsFiniteSemisimpleCenterLieGroup H ∧ IsFiniteSemisimpleCenterLieGroup (G ⧸ H) ∧
            1 ≤ TopologicalGroup.lieDim H ∧ TopologicalGroup.lieDim H < TopologicalGroup.lieDim G
        · obtain ⟨H, hHn, hHcl, hHA, hQA, hH1, hHlt⟩ := hcond
          have _ := hHn
          have hdim : TopologicalGroup.lieDim G =
              TopologicalGroup.lieDim H + TopologicalGroup.lieDim (G ⧸ H) :=
            TopologicalGroup.lieDim_eq_add_quotient hG H hHcl
          have hIH := nonCompactDimIneq_of_order_reversing_aux hd_real hd_circle_zero hd_normal
            hd_order (TopologicalGroup.lieDim H) hHA rfl
          have hIQ := nonCompactDimIneq_of_order_reversing_aux hd_real hd_circle_zero hd_normal
            hd_order (TopologicalGroup.lieDim (G ⧸ H)) hQA rfl
          exact nonCompactDimIneq_of_normal_quotient hd_normal hA H hHcl hHA hQA hIH hIQ
        · obtain ⟨H, hHcl, hHA, hHlt, hdiff⟩ :=
            exists_closed_iwasawa_subgroup_of_not_normal_factor hA (by omega) hcond
          have hIH := nonCompactDimIneq_of_order_reversing_aux hd_real hd_circle_zero hd_normal
            hd_order (TopologicalGroup.lieDim H) hHA rfl
          have hle_ord := (hd_order hA H hHcl hHA).2
          have _ := hHA.connectedSpace
          have hG_max := TopologicalGroup.maxCompactDim_le_lieDim hG
          have hH_max := TopologicalGroup.maxCompactDim_le_lieDim hHA.isFiniteDimRealLieGroup
          have hNat : TopologicalGroup.lieDim H + TopologicalGroup.maxCompactDim G =
              TopologicalGroup.lieDim G + TopologicalGroup.maxCompactDim H := by omega
          have hReal : (TopologicalGroup.lieDim H : ℝ) - (TopologicalGroup.maxCompactDim H : ℝ) =
              (TopologicalGroup.lieDim G : ℝ) - (TopologicalGroup.maxCompactDim G : ℝ) := by
            have hNatR : (TopologicalGroup.lieDim H : ℝ) + (TopologicalGroup.maxCompactDim G : ℝ) =
                (TopologicalGroup.lieDim G : ℝ) + (TopologicalGroup.maxCompactDim H : ℝ) := by
              exact_mod_cast hNat
            linarith
          have h1 : dR * (TopologicalGroup.lieDim G : ℝ) +
              (0 - dR) * (TopologicalGroup.maxCompactDim G : ℝ) =
              dR * ((TopologicalGroup.lieDim G : ℝ) -
                (TopologicalGroup.maxCompactDim G : ℝ)) := by ring
          have h2 : dR * (TopologicalGroup.lieDim H : ℝ) +
              (0 - dR) * (TopologicalGroup.maxCompactDim H : ℝ) =
              dR * ((TopologicalGroup.lieDim H : ℝ) -
                (TopologicalGroup.maxCompactDim H : ℝ)) := by ring
          rw [nonCompactDimIneq_iff] at hIH ⊢
          rw [h1, ← hReal, ← h2]
          exact hIH.trans hle_ord
termination_by n => n
decreasing_by all_goals omega

/-- Order-reversing monotonicity together with vanishing on the circle extends the noncompact
dimension bound $d_{\mathbb{R}}(\dim G - r(G)) \le d(G)$ to all $G \in \mathcal{A}$. -/
theorem nonCompactDimIneq_of_order_reversing
    {d : ∀ (H : Type u) [Group H] [TopologicalSpace H], ℝ} {dR : ℝ}
    (hd_real : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Multiplicative ℝ) → d H = dR)
    (hd_circle_zero : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Circle) → d H = 0)
    (hd_normal : ∀ {K : Type u} [Group K] [TopologicalSpace K],
      IsFiniteSemisimpleCenterLieGroup K → ∀ (H : Subgroup K) [H.Normal],
      IsClosed (H : Set K) → IsFiniteSemisimpleCenterLieGroup H →
      IsFiniteSemisimpleCenterLieGroup (K ⧸ H) → d H + d (K ⧸ H) ≤ d K)
    (hd_order : ∀ {K : Type u} [Group K] [TopologicalSpace K],
      IsFiniteSemisimpleCenterLieGroup K → ∀ (H : Subgroup K),
      IsClosed (H : Set K) → IsFiniteSemisimpleCenterLieGroup H → 0 ≤ d H ∧ d H ≤ d K)
    {G : Type u} [Group G] [TopologicalSpace G] (hA : IsFiniteSemisimpleCenterLieGroup G) :
    nonCompactDimIneq d dR 0 G :=
  nonCompactDimIneq_of_order_reversing_aux hd_real hd_circle_zero hd_normal hd_order
    (TopologicalGroup.lieDim G) hA rfl

/-- Simplified natural-difference form $d_{\mathbb{R}} (\dim G - r(G)) \le d(G)$ under the
hypotheses of `nonCompactDimIneq_of_order_reversing`. -/
theorem nonCompactDimIneq_sub_of_order_reversing
    {d : ∀ (H : Type u) [Group H] [TopologicalSpace H], ℝ} {dR : ℝ}
    (hd_real : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Multiplicative ℝ) → d H = dR)
    (hd_circle_zero : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Circle) → d H = 0)
    (hd_normal : ∀ {K : Type u} [Group K] [TopologicalSpace K],
      IsFiniteSemisimpleCenterLieGroup K → ∀ (H : Subgroup K) [H.Normal],
      IsClosed (H : Set K) → IsFiniteSemisimpleCenterLieGroup H →
      IsFiniteSemisimpleCenterLieGroup (K ⧸ H) → d H + d (K ⧸ H) ≤ d K)
    (hd_order : ∀ {K : Type u} [Group K] [TopologicalSpace K],
      IsFiniteSemisimpleCenterLieGroup K → ∀ (H : Subgroup K),
      IsClosed (H : Set K) → IsFiniteSemisimpleCenterLieGroup H → 0 ≤ d H ∧ d H ≤ d K)
    {G : Type u} [Group G] [TopologicalSpace G] (hA : IsFiniteSemisimpleCenterLieGroup G) :
    dR * ((TopologicalGroup.lieDim G - TopologicalGroup.maxCompactDim G : ℕ) : ℝ) ≤ d G := by
  have _ := hA.connectedSpace
  have hle := TopologicalGroup.maxCompactDim_le_lieDim hA.isFiniteDimRealLieGroup
  have hineq := (nonCompactDimIneq_iff d dR 0 G).mp
    (nonCompactDimIneq_of_order_reversing hd_real hd_circle_zero hd_normal hd_order hA)
  rw [Nat.cast_sub hle]
  linarith

end DimensionBound

/-! ### Equality Specialization and Maximal-Compact Dimension via Universal Cover -/

section Example52

/-- Equality case of the noncompact-dimension formula on connected solvable real Lie groups:
whenever $d$ is additive on closed normal factorizations in $\mathcal{A}$, one has
$d(G) = d_{\mathbb{R}} \dim G + (d_{\mathbb{T}} - d_{\mathbb{R}}) r(G)$. -/
theorem nonCompactDimEq_of_isSolvable
    {d : ∀ (H : Type u) [Group H] [TopologicalSpace H], ℝ} {dR dT : ℝ}
    (hd_congr : ∀ {H₁ H₂ : Type u} [Group H₁] [TopologicalSpace H₁]
      [Group H₂] [TopologicalSpace H₂],
      IsFiniteSemisimpleCenterLieGroup H₁ → IsFiniteSemisimpleCenterLieGroup H₂ →
      Nonempty (H₁ ≃ₜ* H₂) → d H₁ = d H₂)
    (hd_real : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Multiplicative ℝ) → d H = dR)
    (hd_circle : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Circle) → d H = dT)
    (hd_normal_eq : ∀ {K : Type u} [Group K] [TopologicalSpace K],
      IsFiniteSemisimpleCenterLieGroup K → ∀ (H : Subgroup K) [H.Normal],
      IsClosed (H : Set K) → IsFiniteSemisimpleCenterLieGroup H →
      IsFiniteSemisimpleCenterLieGroup (K ⧸ H) → d H + d (K ⧸ H) = d K)
    {G : Type u} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    [Group.IsSolvable G] :
    d G = dR * (TopologicalGroup.lieDim G : ℝ) +
      (dT - dR) * (TopologicalGroup.maxCompactDim G : ℝ) := by
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · have hA : IsFiniteSemisimpleCenterLieGroup G := .of_isSolvable hG
    have _ := hG.t2Space
    have hbot_cl : IsClosed ((⊥ : Subgroup G) : Set G) := by
      rw [Subgroup.coe_bot]; exact isClosed_singleton
    have _ : Subsingleton (G ⧸ (⊥ : Subgroup G)) :=
      (QuotientGroup.mk'_surjective _).subsingleton
    have hbot_A : IsFiniteSemisimpleCenterLieGroup (⊥ : Subgroup G) :=
      isFiniteSemisimpleCenterLieGroup_subsingleton
    have hQ_A : IsFiniteSemisimpleCenterLieGroup (G ⧸ (⊥ : Subgroup G)) :=
      isFiniteSemisimpleCenterLieGroup_subsingleton
    have hd_bot : d (⊥ : Subgroup G) = d G :=
      hd_congr hbot_A hA ⟨botContinuousMulEquivOfSubsingleton G⟩
    have hd_Q : d (G ⧸ (⊥ : Subgroup G)) = d G :=
      hd_congr hQ_A hA ⟨QuotientGroup.quotientBotContinuousMulEquiv⟩
    have heq := hd_normal_eq hA (⊥ : Subgroup G) hbot_cl hbot_A hQ_A
    rw [hd_bot, hd_Q] at heq
    have hdG : d G = 0 := by linarith
    rw [hdG, TopologicalGroup.lieDim_subsingleton, TopologicalGroup.maxCompactDim_subsingleton]
    simp
  · have hle := (nonCompactDimIneq_iff d dR dT G).mp
      (nonCompactDimIneq_of_isSolvable hd_real hd_circle
        (fun {K} _ _ hK H _ hHcl hHA hQA ↦ (hd_normal_eq hK H hHcl hHA hQA).le) hG)
    have hge := (nonCompactDimIneq_iff (fun H _ _ ↦ -d H) (-dR) (-dT) G).mp
      (nonCompactDimIneq_of_isSolvable
        (d := fun H _ _ ↦ -d H) (dR := -dR) (dT := -dT)
        (fun hH e ↦ by simp [hd_real hH e])
        (fun hH e ↦ by simp [hd_circle hH e])
        (fun {K} _ _ hK H _ hHcl hHA hQA ↦ by linarith [hd_normal_eq hK H hHcl hHA hQA]) hG)
    linarith

private theorem freeRank_fundamentalGroup_multiplicative_real
    (hFG : Group.FG (FundamentalGroup (Multiplicative ℝ) 1)) :
    @CommGroup.freeRank (FundamentalGroup (Multiplicative ℝ) 1) _ hFG = 0 := by
  let _ := hFG
  let e : Multiplicative ℝ ≃ₜ ℝ :=
    { Multiplicative.toAdd with
      continuous_toFun := continuous_toAdd, continuous_invFun := continuous_ofAdd }
  let eq1 : FundamentalGroup (Multiplicative ℝ) 1 ≃* FundamentalGroup ℝ 0 :=
    FundamentalGroup.homeomorphMulEquivOfEq e rfl
  have _ : Subsingleton (FundamentalGroup (Multiplicative ℝ) 1) := eq1.toEquiv.subsingleton
  exact @CommGroup.freeRank_eq_zero_of_finite (FundamentalGroup (Multiplicative ℝ) 1) _ _

private theorem freeRank_multiplicative_int :
    CommGroup.freeRank (Multiplicative ℤ) = 1 := by
  have htor : CommGroup.torsion (Multiplicative ℤ) = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ by
      obtain ⟨n, hn_pos, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp
        ((CommGroup.mem_torsion (G := Multiplicative ℤ) x).mp hx)
      have hmul : (n : ℤ) * Multiplicative.toAdd x = 0 := by
        simpa [toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd hxn
      rcases mul_eq_zero.mp hmul with hn0 | hx0
      · exact False.elim (hn_pos.ne' (Int.ofNat.inj hn0))
      · exact Subgroup.mem_bot.mpr (Multiplicative.toAdd.injective hx0)
  have hcl :
      Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ by
      have hpow : x = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x := by
        apply Multiplicative.toAdd.injective; simp
      rw [hpow]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) _
  let _ : Group.FG (Multiplicative ℤ) :=
    Group.fg_iff.mpr ⟨{Multiplicative.ofAdd (1 : ℤ)}, hcl, Set.finite_singleton _⟩
  let eqTor : (Multiplicative ℤ ⧸ CommGroup.torsion (Multiplicative ℤ)) ≃* Multiplicative ℤ :=
    (QuotientGroup.congr _ _ (MulEquiv.refl _) (by simp [htor])).trans QuotientGroup.quotientBot
  rw [CommGroup.freeRank_def, Group.rank_congr eqTor]
  have hle : Group.rank (Multiplicative ℤ) ≤ 1 := by
    simpa using Group.rank_le
      (S := ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)))
      (by simpa using hcl)
  have hne0 : Group.rank (Multiplicative ℤ) ≠ 0 :=
    fun h0 ↦ absurd (Group.rank_eq_zero_iff.mp h0) (not_subsingleton (Multiplicative ℤ))
  omega

private theorem freeRank_fundamentalGroup_circle
    (hFG : Group.FG (FundamentalGroup Circle 1)) :
    @CommGroup.freeRank (FundamentalGroup Circle 1) _ hFG = 1 := by
  let _ := hFG
  let _ : Group.FG (Multiplicative ℤ) := Group.fg_of_surjective
    (f := (Circle.fundamentalGroupMulEquiv 1).toMonoidHom)
    (Circle.fundamentalGroupMulEquiv 1).surjective
  rw [CommGroup.freeRank_congr (Circle.fundamentalGroupMulEquiv 1)]
  exact freeRank_multiplicative_int

/-- For any connected solvable finite-dimensional real Lie group $G$, the maximal-compact
dimension equals the free rank of $\ker(\tilde{G} \to G)$ (via `nonCompactDimEq_of_isSolvable`). -/
theorem maxCompactDim_eq_freeRank_ker_projHom_of_isSolvable
    {G : Type u} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    [Group.IsSolvable G] :
    let _ : IsTopologicalGroup G := hG.isTopologicalGroup
    let _ : Group.FG (FundamentalGroup G 1) :=
      (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient G hG).1
    let K := (TauCeti.UniversalCover.projHom (G := G) :
      TauCeti.UniversalCover (1 : G) →* G).ker
    let _ : CommGroup K :=
      { (inferInstance : Group K) with
        mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp
          (TauCeti.UniversalCover.ker_projHom_le_center b.2) a.1) }
    let _ : Group.FG K := Group.fg_of_surjective
      (f := (TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (G := G)).symm.toMonoidHom)
      (TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (G := G)).symm.surjective
    TopologicalGroup.maxCompactDim G = CommGroup.freeRank K := by
  classical
  intro _ _ K _ _
  let d : ∀ (H : Type u) [Group H] [TopologicalSpace H], ℝ := fun H _ _ ↦
    if h : IsFiniteSemisimpleCenterLieGroup H then
      let _ := h.isTopologicalGroup
      let _ := h.connectedSpace
      let _ : Group.FG (FundamentalGroup H 1) :=
        (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient H
          h.isFiniteDimRealLieGroup).1
      let KH := (TauCeti.UniversalCover.projHom (G := H) :
        TauCeti.UniversalCover (1 : H) →* H).ker
      let _ : CommGroup KH :=
        { (inferInstance : Group KH) with
          mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp
            (TauCeti.UniversalCover.ker_projHom_le_center b.2) a.1) }
      let _ : Group.FG KH := Group.fg_of_surjective
        (f := (TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (G := H)).symm.toMonoidHom)
        (TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (G := H)).symm.surjective
      (CommGroup.freeRank KH : ℝ)
    else 0
  have hd_eq_pi1 : ∀ {H : Type u} [Group H] [TopologicalSpace H]
      (h : IsFiniteSemisimpleCenterLieGroup H),
      let _ := h.isTopologicalGroup
      let _ := h.connectedSpace
      let _ : Group.FG (FundamentalGroup H 1) :=
        (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient H
          h.isFiniteDimRealLieGroup).1
      d H = (CommGroup.freeRank (FundamentalGroup H 1) : ℝ) := fun {H} _ _ h ↦ by
    let _ := h.isTopologicalGroup
    let _ := h.connectedSpace
    let _ : Group.FG (FundamentalGroup H 1) :=
      (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient H
        h.isFiniteDimRealLieGroup).1
    let KH := (TauCeti.UniversalCover.projHom (G := H) :
      TauCeti.UniversalCover (1 : H) →* H).ker
    let instC : CommGroup KH :=
      { (inferInstance : Group KH) with
        mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp
          (TauCeti.UniversalCover.ker_projHom_le_center b.2) a.1) }
    let instFG : Group.FG KH := Group.fg_of_surjective
      (f := (TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (G := H)).symm.toMonoidHom)
      (TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (G := H)).symm.surjective
    dsimp only [d]
    rw [dite_eq_left h]
    congr 1
    exact @CommGroup.freeRank_congr KH (FundamentalGroup H 1) instC _ instFG _
      TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup
  have hd_congr : ∀ {H₁ H₂ : Type u} [Group H₁] [TopologicalSpace H₁]
      [Group H₂] [TopologicalSpace H₂],
      IsFiniteSemisimpleCenterLieGroup H₁ → IsFiniteSemisimpleCenterLieGroup H₂ →
      Nonempty (H₁ ≃ₜ* H₂) → d H₁ = d H₂ := fun {H₁ H₂} _ _ _ _ h₁ h₂ ⟨e⟩ ↦ by
    let _ := h₁.isTopologicalGroup; let _ := h₂.isTopologicalGroup
    let _ := h₁.connectedSpace; let _ := h₂.connectedSpace
    let _ : Group.FG (FundamentalGroup H₁ 1) :=
      (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient H₁
        h₁.isFiniteDimRealLieGroup).1
    let _ : Group.FG (FundamentalGroup H₂ 1) :=
      (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient H₂
        h₂.isFiniteDimRealLieGroup).1
    rw [hd_eq_pi1 h₁, hd_eq_pi1 h₂]
    exact congrArg Nat.cast
      (CommGroup.freeRank_congr (TopologicalGroup.fundamentalGroupMulEquiv e))
  have hd_real : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Multiplicative ℝ) → d H = 0 :=
    fun {H} _ _ h ⟨e⟩ ↦ by
      let _ := h.isTopologicalGroup; let _ := h.connectedSpace
      let _ : Group.FG (FundamentalGroup H 1) :=
        (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient H
          h.isFiniteDimRealLieGroup).1
      let hFG_R : Group.FG (FundamentalGroup (Multiplicative ℝ) 1) :=
        Group.fg_of_surjective (f := (TopologicalGroup.fundamentalGroupMulEquiv e).toMonoidHom)
          (TopologicalGroup.fundamentalGroupMulEquiv e).surjective
      rw [hd_eq_pi1 h, CommGroup.freeRank_congr (TopologicalGroup.fundamentalGroupMulEquiv e),
        freeRank_fundamentalGroup_multiplicative_real hFG_R, Nat.cast_zero]
  have hd_circle : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Circle) → d H = 1 :=
    fun {H} _ _ h ⟨e⟩ ↦ by
      let _ := h.isTopologicalGroup; let _ := h.connectedSpace
      let _ : Group.FG (FundamentalGroup H 1) :=
        (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient H
          h.isFiniteDimRealLieGroup).1
      let hFG_C : Group.FG (FundamentalGroup Circle 1) :=
        Group.fg_of_surjective (f := (TopologicalGroup.fundamentalGroupMulEquiv e).toMonoidHom)
          (TopologicalGroup.fundamentalGroupMulEquiv e).surjective
      rw [hd_eq_pi1 h, CommGroup.freeRank_congr (TopologicalGroup.fundamentalGroupMulEquiv e),
        freeRank_fundamentalGroup_circle hFG_C, Nat.cast_one]
  have hd_normal_eq : ∀ {M : Type u} [Group M] [TopologicalSpace M],
      IsFiniteSemisimpleCenterLieGroup M → ∀ (H : Subgroup M) [H.Normal],
      IsClosed (H : Set M) → IsFiniteSemisimpleCenterLieGroup H →
      IsFiniteSemisimpleCenterLieGroup (M ⧸ H) → d H + d (M ⧸ H) = d M :=
    fun {M} _ _ hM H {_} hHcl hHA hQA ↦ by
      let _ := hM.isTopologicalGroup; let _ := hM.connectedSpace
      let _ := hHA.isTopologicalGroup; let _ := hHA.connectedSpace
      let _ := hQA.isTopologicalGroup; let _ := hQA.connectedSpace
      let _ : Group.FG (FundamentalGroup M 1) :=
        (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient M
          hM.isFiniteDimRealLieGroup).1
      let _ : Group.FG (FundamentalGroup H 1) :=
        (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient H
          hHA.isFiniteDimRealLieGroup).1
      let _ : Group.FG (FundamentalGroup (M ⧸ H) 1) :=
        (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient (M ⧸ H)
          hQA.isFiniteDimRealLieGroup).1
      rw [hd_eq_pi1 hHA, hd_eq_pi1 hQA, hd_eq_pi1 hM]
      exact_mod_cast (TopologicalGroup.freeRank_fundamentalGroup_eq_add_quotient
        hM.isFiniteDimRealLieGroup H hHcl).symm
  have heq := nonCompactDimEq_of_isSolvable hd_congr hd_real hd_circle hd_normal_eq hG
  have hdG_eq : d G = (CommGroup.freeRank K : ℝ) := by
    have hA : IsFiniteSemisimpleCenterLieGroup G := .of_isSolvable hG
    dsimp only [d]; rw [dite_eq_left hA]
  rw [hdG_eq] at heq
  have hcast : (CommGroup.freeRank K : ℝ) = (TopologicalGroup.maxCompactDim G : ℝ) := by
    linarith
  exact (Nat.cast_injective hcast).symm

/-- For any connected solvable finite-dimensional real Lie group $G$, the maximal-compact
dimension equals the free rank of $\pi_1(G, 1)$, derived via `nonCompactDimEq_of_isSolvable`. -/
theorem maxCompactDim_eq_freeRank_fundamentalGroup_of_isSolvable_via_bound
    {G : Type u} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    [Group.IsSolvable G] :
    let _ : IsTopologicalGroup G := hG.isTopologicalGroup
    let _ : Group.FG (FundamentalGroup G 1) :=
      (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient G hG).1
    TopologicalGroup.maxCompactDim G = CommGroup.freeRank (FundamentalGroup G 1) := by
  intro _ _
  let K := (TauCeti.UniversalCover.projHom (G := G) :
    TauCeti.UniversalCover (1 : G) →* G).ker
  let _ : CommGroup K :=
    { (inferInstance : Group K) with
      mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp
        (TauCeti.UniversalCover.ker_projHom_le_center b.2) a.1) }
  let _ : Group.FG K := Group.fg_of_surjective
    (f := (TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (G := G)).symm.toMonoidHom)
    (TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (G := G)).symm.surjective
  have hker := maxCompactDim_eq_freeRank_ker_projHom_of_isSolvable hG
  dsimp only at hker
  exact hker.trans (@CommGroup.freeRank_congr K (FundamentalGroup G 1) _ _ _ _
    TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup)

end Example52

/-! ### Corollary 1.3: Non-Compact Dimension Bound for `youngConst` -/

section Corollary13

private noncomputable def youngConstA (p₁ p₂ : ℝ≥0∞) (H : Type*) [Group H] [TopologicalSpace H]
    (hH : IsFiniteSemisimpleCenterLieGroup H) : ℝ :=
  let _ := hH.isTopologicalGroup
  let _ := hH.locallyCompactSpace
  let _ : MeasurableSpace H := borel H
  let _ : BorelSpace H := ⟨rfl⟩
  youngConst p₁ p₂ H

private lemma youngConstA_pos {p₁ p₂ : ℝ≥0∞} (H : Type*) [Group H] [TopologicalSpace H]
    (hH : IsFiniteSemisimpleCenterLieGroup H) (h : IsValidYoungExponents p₁ p₂) :
    0 < youngConstA p₁ p₂ H hH := by
  let _ := hH.isTopologicalGroup; let _ := hH.locallyCompactSpace
  let _ := hH.t2Space; let _ := hH.secondCountableTopology
  let _ : MeasurableSpace H := borel H; let _ : BorelSpace H := ⟨rfl⟩
  exact youngConst_pos h

private lemma youngConstA_le_one {p₁ p₂ : ℝ≥0∞} (H : Type*) [Group H] [TopologicalSpace H]
    (hH : IsFiniteSemisimpleCenterLieGroup H) (h : IsValidYoungExponents p₁ p₂) :
    youngConstA p₁ p₂ H hH ≤ 1 := by
  let _ := hH.isTopologicalGroup; let _ := hH.locallyCompactSpace
  let _ := hH.t2Space; let _ := hH.secondCountableTopology
  let _ : MeasurableSpace H := borel H; let _ : BorelSpace H := ⟨rfl⟩
  exact youngConst_le_one h

private lemma youngConstA_eq {p₁ p₂ : ℝ≥0∞} (H : Type*) [Group H] [TopologicalSpace H]
    (hH : IsFiniteSemisimpleCenterLieGroup H) [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (h : IsValidYoungExponents p₁ p₂) :
    youngConstA p₁ p₂ H hH = youngConst p₁ p₂ H :=
  @youngConst_congr H H _ _ hH.isTopologicalGroup hH.locallyCompactSpace (borel H)
    (@BorelSpace.mk H _ (borel H) rfl) _ _ inferInstance inferInstance inferInstance
    inferInstance (ContinuousMulEquiv.refl H) p₁ p₂ h

/-- For any group $G \in \mathcal{A}$ and valid Young exponents $(p_1, p_2)$,
$Y(p_1, p_2; G) \le Y(p_1, p_2; \mathbb{R})^{\dim G - r(G)}$. -/
theorem youngConst_noncompact_dim_bound {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hA : IsFiniteSemisimpleCenterLieGroup G) {p₁ p₂ : ℝ≥0∞}
    (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ G ≤
      youngConst p₁ p₂ (Multiplicative ℝ) ^
        (TopologicalGroup.lieDim G - TopologicalGroup.maxCompactDim G) := by
  classical
  let d : ∀ (H : Type u) [Group H] [TopologicalSpace H], ℝ := fun H _ _ ↦
    if hH : IsFiniteSemisimpleCenterLieGroup H then (-Real.log (youngConstA p₁ p₂ H hH)) else 0
  let dR : ℝ := -Real.log (youngConst p₁ p₂ (Multiplicative ℝ))
  have hd_real : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Multiplicative ℝ) → d H = dR :=
    fun {H} _ _ hH ⟨e⟩ ↦ by
      let _ := hH.isTopologicalGroup; let _ := hH.locallyCompactSpace
      let _ : MeasurableSpace H := borel H; let _ : BorelSpace H := ⟨rfl⟩
      dsimp only [d, dR]; rw [dite_eq_left hH, youngConstA_eq H hH h, youngConst_congr e h]
  have hd_circle_zero : ∀ {H : Type u} [Group H] [TopologicalSpace H],
      IsFiniteSemisimpleCenterLieGroup H → Nonempty (H ≃ₜ* Circle) → d H = 0 :=
    fun {H} _ _ hH ⟨e⟩ ↦ by
      let _ := hH.isTopologicalGroup; let _ := hH.locallyCompactSpace
      let _ := hH.t2Space; let _ := hH.secondCountableTopology
      let _ : CompactSpace H := e.symm.toHomeomorph.compactSpace
      let _ : MeasurableSpace H := borel H; let _ : BorelSpace H := ⟨rfl⟩
      have h1 : youngConst p₁ p₂ H = 1 := youngConst_eq_one_of_compactSpace (G := H) h
      dsimp only [d]; rw [dite_eq_left hH, youngConstA_eq H hH h, h1, Real.log_one, neg_zero]
  have hd_normal : ∀ {K : Type u} [Group K] [TopologicalSpace K],
      IsFiniteSemisimpleCenterLieGroup K → ∀ (H : Subgroup K) [H.Normal],
      IsClosed (H : Set K) → IsFiniteSemisimpleCenterLieGroup H →
      IsFiniteSemisimpleCenterLieGroup (K ⧸ H) → d H + d (K ⧸ H) ≤ d K :=
    fun {K} _ _ hKA H {_} hHcl hHA hQA ↦ by
      have hmul : youngConstA p₁ p₂ K hKA ≤
          youngConstA p₁ p₂ H hHA * youngConstA p₁ p₂ (K ⧸ H) hQA := by
        let _ := hKA.isTopologicalGroup; let _ := hKA.locallyCompactSpace
        let _ := hKA.t2Space; let _ := hKA.secondCountableTopology
        let _ : MeasurableSpace K := borel K; let _ : BorelSpace K := ⟨rfl⟩
        have h0 := youngConst_le_mul_quotient (G := K) H hHcl h
        dsimp only at h0
        let _ : LocallyCompactSpace H := hHcl.locallyCompactSpace
        let _ : LocallyCompactSpace (K ⧸ H) := locallyCompactSpace_quotientGroup H
        let _ : BorelSpace (K ⧸ H) := borelSpace_quotientGroup H hHcl
        rwa [← youngConstA_eq K hKA h, ← youngConstA_eq H hHA h,
          ← youngConstA_eq (K ⧸ H) hQA h] at h0
      have hlog := Real.log_le_log (youngConstA_pos K hKA h) hmul
      rw [Real.log_mul (youngConstA_pos H hHA h).ne' (youngConstA_pos (K ⧸ H) hQA h).ne']
        at hlog
      dsimp only [d]; rw [dite_eq_left hHA, dite_eq_left hQA, dite_eq_left hKA]
      linarith
  have hd_order : ∀ {K : Type u} [Group K] [TopologicalSpace K],
      IsFiniteSemisimpleCenterLieGroup K → ∀ (H : Subgroup K),
      IsClosed (H : Set K) → IsFiniteSemisimpleCenterLieGroup H → 0 ≤ d H ∧ d H ≤ d K :=
    fun {K} _ _ hKA H hHcl hHA ↦ by
      have hsub : youngConstA p₁ p₂ K hKA ≤ youngConstA p₁ p₂ H hHA := by
        let _ := hKA.isTopologicalGroup; let _ := hKA.locallyCompactSpace
        let _ := hKA.t2Space; let _ := hKA.secondCountableTopology
        let _ : MeasurableSpace K := borel K; let _ : BorelSpace K := ⟨rfl⟩
        have h0 := youngConst_le_subgroup (G := K) H hHcl h
        dsimp only at h0
        let _ : LocallyCompactSpace H := hHcl.locallyCompactSpace
        rwa [← youngConstA_eq K hKA h, ← youngConstA_eq H hHA h] at h0
      dsimp only [d]; rw [dite_eq_left hHA, dite_eq_left hKA]
      refine ⟨?_, ?_⟩
      · have := Real.log_nonpos (youngConstA_pos H hHA h).le (youngConstA_le_one H hHA h)
        linarith
      · have := Real.log_le_log (youngConstA_pos K hKA h) hsub
        linarith
  have hineq :=
    nonCompactDimIneq_sub_of_order_reversing hd_real hd_circle_zero hd_normal hd_order hA
  have hdG_eq : d G = -Real.log (youngConst p₁ p₂ G) := by
    dsimp only [d]; rw [dite_eq_left hA, youngConstA_eq G hA h]
  rw [hdG_eq] at hineq
  let _ := hA.t2Space; let _ := hA.secondCountableTopology
  have hposG : 0 < youngConst p₁ p₂ G := youngConst_pos h
  have hposR : 0 < youngConst p₁ p₂ (Multiplicative ℝ) := youngConst_pos h
  have hlog_pow : Real.log (youngConst p₁ p₂ G) ≤
      Real.log (youngConst p₁ p₂ (Multiplicative ℝ) ^
        (TopologicalGroup.lieDim G - TopologicalGroup.maxCompactDim G)) := by
    rw [Real.log_pow]; dsimp only [dR] at hineq; linarith
  have hexp := Real.exp_le_exp.mpr hlog_pow
  rwa [Real.exp_log hposG, Real.exp_log (pow_pos hposR _)] at hexp

end Corollary13

end Papers.arxiv_2302_01084
