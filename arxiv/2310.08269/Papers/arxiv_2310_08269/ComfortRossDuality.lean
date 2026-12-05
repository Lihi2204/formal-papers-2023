module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dekui Peng, "The Lattice of Group
   Topologies", arXiv:2310.08269, https://arxiv.org/abs/2310.08269. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.Group.BohrTopology
public import PaperLib.Topology.Algebra.Group.ComfortRoss
public import Papers.arxiv_2310_08269.Preliminaries

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Comfort–Ross Duality for Precompact Group Topologies

This module formalizes Comfort–Ross duality from Section 2 (lines 629–645) of Dekui Peng,
*"On The Lattice of Group Topologies"* (`arXiv:2310.08269`), establishing the order isomorphism
$\mathcal{S}(\widehat{G}) \simeq_o \mathcal{PK}_G$ between subgroups of the Pontryagin dual of
a discrete abelian group $G$ and precompact group topologies on $G$, together with the equivalence
between density in $\widehat{G}$ and Hausdorffness on $G$.

## Main declarations

- `AddGroupTopologyLattice.IsPrecompact`, `PrecompactAddGroupTopologyLattice`: the sublattice
  $\mathcal{PK}_G$ of precompact additive group topologies on $G$.
- `PontryaginDual`, `compactSpace_pontryaginDual`: the Pontryagin dual $\widehat{G}$ of a
  discrete abelian group $G$ as a compact Hausdorff topological group.
- `initialTopOfDualSubgroup`, `continuousDualSubgroup`, `comfortRossSubgroupOrderIso`,
  `dense_iff_isHausdorff_comfortRossSubgroupOrderIso`: Comfort–Ross duality order isomorphism
  $\mathcal{S}(\widehat{G}) \simeq_o \mathcal{PK}_G$ and density–Hausdorffness equivalence.

## Source correspondence

In `lattice.tex` (Section 2, lines 629–645):

- Sublattice $\mathcal{PK}_G$ of precompact group topologies and Comfort–Ross duality
  $\mathcal{S}(\widehat{G}) \simeq_o \mathcal{PK}_G$ with Hausdorffness $\leftrightarrow$
  density (`Theorem [Comfort-Ross Duality]`, lines 629–645):
  `AddGroupTopologyLattice.IsPrecompact`, `PrecompactAddGroupTopologyLattice`,
  `PontryaginDual`, `comfortRossSubgroupOrderIso`,
  `dense_iff_isHausdorff_comfortRossSubgroupOrderIso`.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped Pointwise Real

namespace Papers.arxiv_2310_08269

/-! ### Comfort–Ross Duality for Precompact Group Topologies -/

section ComfortRossSubgroupDuality

namespace AddGroupTopologyLattice

/-- Predicate expressing that `τ : AddGroupTopologyLattice G` is precompact. -/
def IsPrecompact {G : Type*} [AddGroup G] (τ : AddGroupTopologyLattice G) : Prop :=
  @TopologicalAddGroup.IsPrecompact G _ τ.toTopSpace τ.isTopologicalAddGroup_toTopSpace

lemma isPrecompact_bot (G : Type*) [AddGroup G] :
    (⊥ : AddGroupTopologyLattice G).IsPrecompact := by
  let _ : TopologicalSpace G := ⊤
  have _ : IsTopologicalAddGroup G :=
    (⊥ : AddGroupTopologyLattice G).isTopologicalAddGroup_toTopSpace
  have _ : CompactSpace G := ⟨by
    rw [isCompact_iff_finite_subcover]
    intro ι U hU hcov
    obtain ⟨i, hi0⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (0 : G)))
    have hUi : U i = Set.univ :=
      ((TopologicalSpace.isOpen_top_iff (U i)).mp (hU i)).resolve_left
        fun hemp ↦ Set.not_nonempty_empty (hemp ▸ (⟨0, hi0⟩ : (U i).Nonempty))
    exact ⟨{i}, by simp [hUi]⟩⟩
  exact TopologicalAddGroup.IsPrecompact.of_compactSpace G

private lemma isTopologicalAddGroup_prod_inst {G H : Type*} [AddGroup G] [AddGroup H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalAddGroup G] [IsTopologicalAddGroup H] :
    IsTopologicalAddGroup (G × H) :=
  inferInstance

private lemma isPrecompact_prod_inst {G H : Type*} [AddGroup G] [AddGroup H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalAddGroup G] [IsTopologicalAddGroup H]
    (hG : TopologicalAddGroup.IsPrecompact G) (hH : TopologicalAddGroup.IsPrecompact H) :
    TopologicalAddGroup.IsPrecompact (G × H) :=
  TopologicalAddGroup.instIsPrecompactProd

private lemma isPrecompact_of_isInducing_inst {G H : Type*} [AddGroup G] [AddGroup H]
    [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace H] [IsTopologicalAddGroup H]
    (f : G →+ H) (hf : IsInducing f) (hH : TopologicalAddGroup.IsPrecompact H) :
    TopologicalAddGroup.IsPrecompact G :=
  TopologicalAddGroup.IsPrecompact.of_isInducing f hf hH

private lemma isPrecompact_of_surjective_inst {G H : Type*} [AddGroup G] [AddGroup H]
    [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace H] [IsTopologicalAddGroup H]
    (hG : TopologicalAddGroup.IsPrecompact G) (f : G →+ H) (hf : Continuous f)
    (hsurj : Function.Surjective f) :
    TopologicalAddGroup.IsPrecompact H :=
  hG.of_surjective (f := f) hf hsurj

lemma IsPrecompact.sup {G : Type*} [AddGroup G] {σ τ : AddGroupTopologyLattice G}
    (hσ : σ.IsPrecompact) (hτ : τ.IsPrecompact) : (σ ⊔ τ).IsPrecompact := by
  let tProd : TopologicalSpace (G × G) := @instTopologicalSpaceProd G G σ.toTopSpace τ.toTopSpace
  have hprod_grp : @IsTopologicalAddGroup (G × G) tProd _ :=
    @isTopologicalAddGroup_prod_inst G G _ _ σ.toTopSpace τ.toTopSpace
      σ.isTopologicalAddGroup_toTopSpace τ.isTopologicalAddGroup_toTopSpace
  have hprod_pre : @TopologicalAddGroup.IsPrecompact (G × G) _ tProd hprod_grp :=
    @isPrecompact_prod_inst _ _ _ _ σ.toTopSpace τ.toTopSpace
      σ.isTopologicalAddGroup_toTopSpace τ.isTopologicalAddGroup_toTopSpace hσ hτ
  let diag : G →+ G × G := AddMonoidHom.prod (AddMonoidHom.id G) (AddMonoidHom.id G)
  have hind : @IsInducing G (G × G) (σ ⊔ τ).toTopSpace tProd diag := by
    refine @IsInducing.mk G (G × G) (σ ⊔ τ).toTopSpace tProd diag ?_
    have heq : tProd.induced (fun g : G ↦ (g, g)) = σ.toTopSpace ⊓ τ.toTopSpace := by
      simp only [tProd, instTopologicalSpaceProd, induced_inf, induced_compose]
      exact congrArg₂ (· ⊓ ·) (@induced_id G σ.toTopSpace) (@induced_id G τ.toTopSpace)
    exact heq.symm
  exact @isPrecompact_of_isInducing_inst _ _ _ _ (σ ⊔ τ).toTopSpace
    (σ ⊔ τ).isTopologicalAddGroup_toTopSpace tProd hprod_grp diag hind hprod_pre

lemma IsPrecompact.of_le {G : Type*} [AddGroup G] {σ τ : AddGroupTopologyLattice G}
    (hστ : σ ≤ τ) (hτ : τ.IsPrecompact) : σ.IsPrecompact := by
  have hcont : @Continuous G G τ.toTopSpace σ.toTopSpace (AddMonoidHom.id G) :=
    continuous_id_iff_le.mpr hστ
  exact @isPrecompact_of_surjective_inst _ _ _ _ τ.toTopSpace
    τ.isTopologicalAddGroup_toTopSpace σ.toTopSpace σ.isTopologicalAddGroup_toTopSpace
    hτ (AddMonoidHom.id G) hcont Function.surjective_id

lemma IsPrecompact.inf_left {G : Type*} [AddGroup G] {σ τ : AddGroupTopologyLattice G}
    (hσ : σ.IsPrecompact) : (σ ⊓ τ).IsPrecompact :=
  hσ.of_le inf_le_left

end AddGroupTopologyLattice

/-- The sublattice $\mathcal{PK}_G$ of precompact additive group topologies on `G`. -/
abbrev PrecompactAddGroupTopologyLattice (G : Type*) [AddGroup G] : Type _ :=
  {τ : AddGroupTopologyLattice G // τ.IsPrecompact}

namespace PrecompactAddGroupTopologyLattice

variable {G : Type*} [AddGroup G]

instance instBot : Bot (PrecompactAddGroupTopologyLattice G) where
  bot := ⟨⊥, AddGroupTopologyLattice.isPrecompact_bot G⟩

instance instOrderBot : OrderBot (PrecompactAddGroupTopologyLattice G) where
  bot := ⊥
  bot_le _ := @bot_le (AddGroupTopologyLattice G) _ _ _

instance instMax : Max (PrecompactAddGroupTopologyLattice G) where
  max σ τ := ⟨σ.1 ⊔ τ.1, σ.2.sup τ.2⟩

instance instMin : Min (PrecompactAddGroupTopologyLattice G) where
  min σ τ := ⟨σ.1 ⊓ τ.1, σ.2.inf_left⟩

instance instLattice : Lattice (PrecompactAddGroupTopologyLattice G) :=
  Subtype.coe_injective.lattice Subtype.val
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
lemma coe_bot : ((⊥ : PrecompactAddGroupTopologyLattice G) : AddGroupTopologyLattice G) = ⊥ := rfl

@[simp]
lemma coe_sup (σ τ : PrecompactAddGroupTopologyLattice G) :
    ((σ ⊔ τ : PrecompactAddGroupTopologyLattice G) : AddGroupTopologyLattice G) = σ.1 ⊔ τ.1 :=
  rfl

@[simp]
lemma coe_inf (σ τ : PrecompactAddGroupTopologyLattice G) :
    ((σ ⊓ τ : PrecompactAddGroupTopologyLattice G) : AddGroupTopologyLattice G) = σ.1 ⊓ τ.1 :=
  rfl

end PrecompactAddGroupTopologyLattice

/-- The Pontryagin dual $\widehat{G}$ of a discrete abelian group `G`: the group of all characters
`G →+ AddCircle (1 : ℝ)` equipped with the topology of pointwise convergence. -/
abbrev PontryaginDual (G : Type*) [AddCommGroup G] : Type _ :=
  @TopologicalAddGroup.PointwiseAddCharacterGroup G _ ⊥

/-- For any discrete abelian group `G`, its Pontryagin dual `PontryaginDual G` is compact. -/
theorem compactSpace_pontryaginDual (G : Type*) [AddCommGroup G] :
    CompactSpace (PontryaginDual G) := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let f : PontryaginDual G → (G → AddCircle (1 : ℝ)) := fun χ g ↦ χ.1 g
  have hind : IsInducing f :=
    PointwiseContinuousMap.isInducing_coeFn.comp IsInducing.subtypeVal
  have hinj : Function.Injective f := fun χ₁ χ₂ h ↦
    Subtype.ext (PointwiseContinuousMap.ext (congrFun h))
  have hclosed : IsClosed (Set.range f) := by
    have hrng : Set.range f =
        {φ : G → AddCircle (1 : ℝ) | φ 0 = 0 ∧ ∀ x y, φ (x + y) = φ x + φ y} := by
      ext φ
      refine ⟨?_, fun ⟨h0, hadd⟩ ↦ ?_⟩
      · rintro ⟨χ, rfl⟩
        exact ⟨χ.2.1, χ.2.2⟩
      · refine ⟨⟨PointwiseContinuousMap.ofContinuousMap
          ⟨φ, continuous_of_discreteTopology⟩, ⟨h0, hadd⟩⟩, rfl⟩
    rw [hrng]
    have heq : {φ : G → AddCircle (1 : ℝ) | φ 0 = 0 ∧ ∀ x y, φ (x + y) = φ x + φ y} =
        {φ : G → AddCircle (1 : ℝ) | φ 0 = 0} ∩
          ⋂ x : G, ⋂ y : G, {φ : G → AddCircle (1 : ℝ) | φ (x + y) = φ x + φ y} := by
      ext φ; simp
    rw [heq]
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter ?_
    refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
    exact isClosed_eq (continuous_apply (x + y))
      ((continuous_apply x).add (continuous_apply y))
  have hce : IsClosedEmbedding f := ⟨⟨hind, hinj⟩, hclosed⟩
  exact hce.compactSpace

/-- Evaluation homomorphism `G →+ (H → AddCircle (1 : ℝ))` for a subgroup `H` of
`PontryaginDual G`. -/
def evalDualSubgroupHom {G : Type*} [AddCommGroup G] (H : AddSubgroup (PontryaginDual G)) :
    G →+ (H → AddCircle (1 : ℝ)) where
  toFun g χ := χ.1.1 g
  map_zero' := funext fun χ ↦ χ.1.2.1
  map_add' g₁ g₂ := funext fun χ ↦ χ.1.2.2 g₁ g₂

/-- The precompact additive group topology on `G` induced by a subgroup `H` of
`PontryaginDual G`. -/
def initialTopOfDualSubgroup {G : Type*} [AddCommGroup G] (H : AddSubgroup (PontryaginDual G)) :
    PrecompactAddGroupTopologyLattice G :=
  let τ : AddGroupTopologyLattice G :=
    AddGroupTopologyLattice.comapHom (evalDualSubgroupHom H)
      (AddGroupTopologyLattice.mk' Pi.topologicalSpace inferInstance)
  ⟨τ, by
    let _ : TopologicalSpace G := τ.toTopSpace
    have _ : IsTopologicalAddGroup G := τ.isTopologicalAddGroup_toTopSpace
    exact TopologicalAddGroup.IsPrecompact.of_isInducing (evalDualSubgroupHom H) ⟨rfl⟩
      (TopologicalAddGroup.IsPrecompact.of_compactSpace (H → AddCircle (1 : ℝ)))⟩

/-- The subgroup of `PontryaginDual G` consisting of characters continuous with respect to
`τ : PrecompactAddGroupTopologyLattice G`. -/
def continuousDualSubgroup {G : Type*} [AddCommGroup G]
    (τ : PrecompactAddGroupTopologyLattice G) : AddSubgroup (PontryaginDual G) where
  carrier := {χ : PontryaginDual G | @Continuous G (AddCircle (1 : ℝ)) τ.1.toTopSpace _ χ.1}
  zero_mem' := @continuous_const G (AddCircle (1 : ℝ)) τ.1.toTopSpace _ 0
  add_mem' {χ₁ χ₂} h₁ h₂ := by
    let _ : TopologicalSpace G := τ.1.toTopSpace
    have _ : IsTopologicalAddGroup G := τ.1.isTopologicalAddGroup_toTopSpace
    exact h₁.add h₂
  neg_mem' {χ} h := by
    let _ : TopologicalSpace G := τ.1.toTopSpace
    have _ : IsTopologicalAddGroup G := τ.1.isTopologicalAddGroup_toTopSpace
    exact h.neg

private def dualToCircleHom {G : Type*} [AddCommGroup G] (χ : PontryaginDual G) :
    Multiplicative G →* Circle where
  toFun x := Additive.toMul
    (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle (χ.1 (Multiplicative.toAdd x)))
  map_one' := by
    change Additive.toMul (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle (χ.1 0)) = 1
    rw [χ.2.1, TopologicalAddGroup.unitAddCircleEquivAdditiveCircle_apply, AddCircle.toCircle_zero]
  map_mul' x y := by
    change Additive.toMul (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle
      (χ.1 (Multiplicative.toAdd x + Multiplicative.toAdd y))) = _
    rw [χ.2.2, TopologicalAddGroup.unitAddCircleEquivAdditiveCircle_apply,
      TopologicalAddGroup.unitAddCircleEquivAdditiveCircle_apply,
      TopologicalAddGroup.unitAddCircleEquivAdditiveCircle_apply, AddCircle.toCircle_add]

private lemma dualToCircleHom_injective {G : Type*} [AddCommGroup G] :
    Function.Injective (dualToCircleHom (G := G)) := by
  let _ : TopologicalSpace G := ⊥
  intro χ₁ χ₂ h
  refine Subtype.ext (PointwiseContinuousMap.ext fun g ↦ ?_)
  have hg := congrArg Additive.ofMul (DFunLike.congr_fun h (Multiplicative.ofAdd g))
  exact EquivLike.injective TopologicalAddGroup.unitAddCircleEquivAdditiveCircle hg

private lemma dualToCircleHom_zero {G : Type*} [AddCommGroup G] (x : Multiplicative G) :
    dualToCircleHom (0 : PontryaginDual G) x = 1 := by
  change Additive.toMul
    (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle ((0 : PontryaginDual G).1 _)) = 1
  rw [show (0 : PontryaginDual G).1 (Multiplicative.toAdd x) = 0 from rfl,
    TopologicalAddGroup.unitAddCircleEquivAdditiveCircle_apply, AddCircle.toCircle_zero]

private lemma dualToCircleHom_add {G : Type*} [AddCommGroup G]
    (χ₁ χ₂ : PontryaginDual G) (x : Multiplicative G) :
    dualToCircleHom (χ₁ + χ₂) x = dualToCircleHom χ₁ x * dualToCircleHom χ₂ x := by
  change Additive.toMul (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle
    (χ₁.1 (Multiplicative.toAdd x) + χ₂.1 (Multiplicative.toAdd x))) = _
  rw [map_add, toMul_add]
  rfl

private lemma dualToCircleHom_zsmul {G : Type*} [AddCommGroup G] (k : ℤ) (χ : PontryaginDual G)
    (x : Multiplicative G) :
    dualToCircleHom (k • χ) x = (dualToCircleHom χ x) ^ k := by
  have heq : (k • χ).1 (Multiplicative.toAdd x) = k • χ.1 (Multiplicative.toAdd x) := rfl
  change Additive.toMul
    (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle ((k • χ).1 (Multiplicative.toAdd x))) = _
  rw [heq, map_zsmul, toMul_zsmul]
  rfl

private lemma centeredArc_sq_mem' {z : Circle} {s : ℝ} (hz : z ∈ Circle.centeredArc s) :
    z ^ 2 ∈ Circle.centeredArc (2 * s) := by
  rcases hz with ⟨t, ht, rfl⟩
  refine ⟨2 * t, ?_, by rw [← Circle.exp_natCast_mul]; norm_cast⟩
  change |2 * t| < 2 * s
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  exact mul_lt_mul_of_pos_left ht (by positivity)

private lemma dual_centeredArc_halving {G : Type*} [AddCommGroup G] {n : ℕ}
    {χs : Fin n → PontryaginDual G} (ψ : PontryaginDual G) {r : ℝ} (hr : 0 < r)
    (hbase : ∀ x : Multiplicative G,
      (∀ i : Fin n, dualToCircleHom (χs i) x ∈ Circle.centeredArc r) →
      dualToCircleHom ψ x ∈ Circle.centeredArc (π / 2)) :
    ∀ (m : ℕ) (x : Multiplicative G),
      (∀ i : Fin n, dualToCircleHom (χs i) x ∈ Circle.centeredArc (r / 2 ^ m)) →
      dualToCircleHom ψ x ∈ Circle.centeredArc (π / 2 ^ (m + 1)) := by
  intro m
  induction m with
  | zero => intro x hx; simpa using hbase x (by simpa using hx)
  | succ m ih =>
    intro x hx
    have hhalf_le : r / 2 ^ (m + 1) ≤ r / 2 ^ m :=
      div_le_div_of_nonneg_left hr.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
    have h1 : dualToCircleHom ψ x ∈ Circle.centeredArc (π / 2) :=
      Circle.centeredArc_mono (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (by simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (Nat.succ_le_succ (Nat.zero_le m)))))
        (ih x fun i ↦ Circle.centeredArc_mono hhalf_le (hx i))
    have h2 : (dualToCircleHom ψ x) ^ 2 ∈ Circle.centeredArc (π / 2 ^ (m + 1)) := by
      rw [← map_pow]
      refine ih (x ^ 2) fun i ↦ ?_
      rw [map_pow, show r / 2 ^ m = 2 * (r / 2 ^ (m + 1)) by rw [pow_succ]; ring]
      exact centeredArc_sq_mem' (hx i)
    have hdiv := Circle.mem_centeredArc_div (n := 2) (s := π / 2 ^ (m + 1))
      (div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))) (by simpa using h1) h2
    simpa [div_div, ← pow_succ] using hdiv

private lemma exists_extension_fin_circle {n : ℕ} (S : Subgroup (Fin n → Circle))
    (ψ : S →ₜ* Circle) :
    ∃ ψExt : S.topologicalClosure →ₜ* Circle,
      ∀ z : S, ψExt ⟨z.1, Subgroup.le_topologicalClosure _ z.2⟩ = ψ z := by
  let H := S.topologicalClosure
  have _ : CompactSpace H :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure S).isCompact
  let ι : S →ₜ* H :=
    { toFun := fun z ↦ ⟨z.1, Subgroup.le_topologicalClosure _ z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _ }
  have hι_ind : IsInducing ι :=
    IsInducing.of_comp (map_continuous ι) continuous_subtype_val IsInducing.subtypeVal
  have hι_dense : DenseRange ι := fun y ↦ by
    rw [mem_closure_iff_nhds]
    intro V hV
    rw [nhds_induced] at hV
    rcases mem_comap.mp hV with ⟨W, hW_nhds, hW_sub⟩
    rcases mem_closure_iff_nhds.mp y.2 W hW_nhds with ⟨z, hzW, hzS⟩
    exact ⟨⟨z, Subgroup.le_topologicalClosure _ hzS⟩, hW_sub hzW, ⟨⟨z, hzS⟩, rfl⟩⟩
  let eComp : RaikovCompletion S ≃ₜ* H := RaikovCompletion.equivOfDenseInducing ι hι_ind hι_dense
  refine ⟨(RaikovCompletion.extend ψ).comp (eComp.symm : H →ₜ* RaikovCompletion S), fun z ↦ ?_⟩
  change RaikovCompletion.extend ψ (eComp.symm (ι z)) = ψ z
  rw [RaikovCompletion.equivOfDenseInducing_symm_apply, RaikovCompletion.extend_coeHom]

lemma continuousDualSubgroup_initialTopOfDualSubgroup {G : Type*} [AddCommGroup G]
    (H : AddSubgroup (PontryaginDual G)) :
    continuousDualSubgroup (initialTopOfDualSubgroup H) = H := by
  refine le_antisymm (fun ψ hψ ↦ ?_) (fun χ hχ ↦ ?_)
  · let tG : TopologicalSpace G := (initialTopOfDualSubgroup H).1.toTopSpace
    have hψ_cont : @Continuous G (AddCircle (1 : ℝ)) tG _ ψ.1 := hψ
    let toC : AddCircle (1 : ℝ) → Circle := fun u ↦
      Additive.toMul (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle u)
    have htoC_cont : Continuous toC := (AddCircle.homeomorphCircle one_ne_zero).continuous
    have hU_mem : Circle.centeredArc (π / 2) ∈ 𝓝 (1 : Circle) :=
      (Circle.isOpen_centeredArc (π / 2)).mem_nhds ⟨0, by simp [Real.pi_pos], Circle.exp_zero⟩
    have hpre : (fun g : G ↦ toC (ψ.1 g)) ⁻¹' Circle.centeredArc (π / 2) ∈ @nhds G tG 0 :=
      (htoC_cont.comp hψ_cont).continuousAt.preimage_mem_nhds
        (by simp [toC, ψ.2.1, hU_mem])
    change (fun g : G ↦ toC (ψ.1 g)) ⁻¹' Circle.centeredArc (π / 2) ∈
      @nhds G (Pi.topologicalSpace.induced (evalDualSubgroupHom H)) 0 at hpre
    rw [nhds_induced, nhds_pi, Filter.mem_comap] at hpre
    simp_rw [Filter.mem_pi] at hpre
    rcases hpre with ⟨W, ⟨I, hI_fin, t, ht_nhds, ht_sub⟩, hW_sub⟩
    let F : Finset H := hI_fin.toFinset
    let eF : Fin F.card ≃ F := F.equivFin.symm
    let χs : Fin F.card → PontryaginDual G := fun i ↦ (eF i).1.1
    have hsub_t : ∀ i : Fin F.card,
        ∃ m : ℕ, toC ⁻¹' Circle.centeredArc (π / 2 ^ (m + 1)) ⊆ t (eF i).1 := by
      intro i
      have hbas : (𝓝 (0 : AddCircle (1 : ℝ))).HasBasis (fun _ : ℕ ↦ True)
          (fun m : ℕ ↦ toC ⁻¹' Circle.centeredArc (π / 2 ^ (m + 1))) := by
        let hhomeo : Homeomorph (AddCircle (1 : ℝ)) Circle :=
          AddCircle.homeomorphCircle one_ne_zero
        have h0 : hhomeo 0 = 1 :=
          (AddCircle.homeomorphCircle_apply one_ne_zero 0).trans AddCircle.toCircle_zero
        have hb := hhomeo.isInducing.nhds_eq_comap (x := (0 : AddCircle (1 : ℝ)))
        rw [h0] at hb; rw [hb]
        exact Circle.hasBasis_centeredArc_div_two_pow.comap hhomeo
      have hti : t (eF i).1 ∈ 𝓝 (0 : AddCircle (1 : ℝ)) :=
        (eF i).1.1.2.1 ▸ ht_nhds (eF i).1
      exact (hbas.mem_iff.mp hti).imp fun _ ⟨_, hm⟩ ↦ hm
    choose ms hms using hsub_t
    let M : ℕ := Finset.univ.sup ms
    let r : ℝ := π / 2 ^ (M + 1)
    have hr_pos : 0 < r := by positivity
    have hbase : ∀ x : Multiplicative G,
        (∀ i : Fin F.card, dualToCircleHom (χs i) x ∈ Circle.centeredArc r) →
        dualToCircleHom ψ x ∈ Circle.centeredArc (π / 2) := by
      intro x hx
      refine hW_sub (ht_sub fun χ hχI ↦ ?_)
      have hχF : χ ∈ F := hI_fin.mem_toFinset.mpr hχI
      let i : Fin F.card := eF.symm ⟨χ, hχF⟩
      have hχ_eq : (eF i).1 = χ := congrArg Subtype.val (eF.apply_symm_apply ⟨χ, hχF⟩)
      have hr_le : r ≤ π / 2 ^ (ms i + 1) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ i))))
      have hmem_t : (χs i).1 (Multiplicative.toAdd x) ∈ t (eF i).1 :=
        hms i (Circle.centeredArc_mono hr_le (hx i))
      simpa [evalDualSubgroupHom, χs, hχ_eq] using hmem_t
    have hstep := dual_centeredArc_halving ψ hr_pos hbase
    let E : Multiplicative G →* (Fin F.card → Circle) :=
      { toFun := fun x i ↦ dualToCircleHom (χs i) x
        map_one' := funext fun _ ↦ map_one _
        map_mul' := fun _ _ ↦ funext fun _ ↦ map_mul _ _ _ }
    have hker : ∀ x : Multiplicative G, E x = 1 → dualToCircleHom ψ x = 1 := fun x hE ↦
      Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ ↦ by
        rw [← map_pow]
        refine hbase (x ^ k) fun i ↦ ?_
        have hi : (dualToCircleHom (χs i) x) ^ k = 1 := by
          have := congrFun hE i; change dualToCircleHom (χs i) x = 1 at this; simp [this]
        rw [map_pow, hi]; exact ⟨0, by simpa using hr_pos, Circle.exp_zero⟩
    have hwell : ∀ x₁ x₂ : Multiplicative G,
        E x₁ = E x₂ → dualToCircleHom ψ x₁ = dualToCircleHom ψ x₂ :=
      fun x₁ x₂ hEq ↦ eq_of_mul_inv_eq_one <| by
        have h2 := hker (x₁ * x₂⁻¹) (by rw [map_mul, map_inv, hEq, mul_inv_cancel])
        simpa [map_mul, map_inv] using h2
    let φFun : E.range → Circle := fun z ↦ dualToCircleHom ψ z.2.choose
    have hφ_apply : ∀ x : Multiplicative G, φFun ⟨E x, ⟨x, rfl⟩⟩ = dualToCircleHom ψ x := fun x ↦
      hwell _ x (⟨x, rfl⟩ : E x ∈ E.range).choose_spec
    let φHom : E.range →* Circle :=
      { toFun := φFun
        map_one' := by
          rw [show (1 : E.range) = ⟨E 1, ⟨1, rfl⟩⟩ from Subtype.ext (map_one E).symm,
            hφ_apply 1, map_one]
        map_mul' := fun ⟨_, ⟨x₁, rfl⟩⟩ ⟨_, ⟨x₂, rfl⟩⟩ ↦ by
          rw [show (⟨E x₁, ⟨x₁, rfl⟩⟩ : E.range) * ⟨E x₂, ⟨x₂, rfl⟩⟩ =
              ⟨E (x₁ * x₂), ⟨x₁ * x₂, rfl⟩⟩ from Subtype.ext (map_mul E x₁ x₂).symm,
            hφ_apply, hφ_apply, hφ_apply, map_mul] }
    have hφ_cont : Continuous φHom := continuous_of_continuousAt_one φHom <| by
      rw [ContinuousAt, map_one, Circle.hasBasis_centeredArc_div_two_pow.tendsto_right_iff]
      intro m _
      have hU_fin : (Set.univ.pi fun _ : Fin F.card ↦ Circle.centeredArc (r / 2 ^ m)) ∈
          𝓝 (1 : Fin F.card → Circle) :=
        (isOpen_set_pi Set.finite_univ fun _ _ ↦ Circle.isOpen_centeredArc _).mem_nhds
          fun _ _ ↦ ⟨0, by rw [Set.mem_ofPred_eq, abs_zero]; positivity, Circle.exp_zero⟩
      refine Filter.mem_of_superset
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hU_fin) ?_
      rintro ⟨_, ⟨x, rfl⟩⟩ hmem
      change φFun ⟨E x, ⟨x, rfl⟩⟩ ∈ Circle.centeredArc (π / 2 ^ (m + 1))
      rw [hφ_apply]; exact hstep m x fun i ↦ hmem i trivial
    obtain ⟨φExt, hφExt⟩ := exists_extension_fin_circle E.range ⟨φHom, hφ_cont⟩
    obtain ⟨k, hk⟩ := TopologicalGroup.exists_monomial_eq_of_isClosed_subgroup_fin_circle
      E.range.topologicalClosure (Subgroup.isClosed_topologicalClosure _) φExt
    have hψ_eq : ψ = ∑ i : Fin F.card, k i • χs i := by
      refine dualToCircleHom_injective (MonoidHom.ext fun x ↦ ?_)
      have hsum : dualToCircleHom (∑ i : Fin F.card, k i • χs i) x =
          ∏ i : Fin F.card, (dualToCircleHom (χs i) x) ^ (k i) := by
        have hlin : ∀ s : Finset (Fin F.card),
            dualToCircleHom (∑ i ∈ s, k i • χs i) x =
              ∏ i ∈ s, (dualToCircleHom (χs i) x) ^ (k i) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [dualToCircleHom_zero]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.prod_insert ha,
              dualToCircleHom_add, dualToCircleHom_zsmul, ih]
        exact hlin Finset.univ
      rw [hsum, ← hφ_apply x]
      change (⟨φHom, hφ_cont⟩ : E.range →ₜ* Circle) ⟨E x, ⟨x, rfl⟩⟩ = _
      rw [← hφExt ⟨E x, ⟨x, rfl⟩⟩, hk ⟨E x, Subgroup.le_topologicalClosure _ ⟨x, rfl⟩⟩]
      rfl
    rw [hψ_eq]; exact sum_mem fun i _ ↦ H.zsmul_mem ((eF i).1).2 (k i)
  · let _ : TopologicalSpace G := Pi.topologicalSpace.induced (evalDualSubgroupHom H)
    change Continuous χ.1
    have hfac : (χ.1 : G → AddCircle (1 : ℝ)) =
        (Function.eval (⟨χ, hχ⟩ : H)) ∘ evalDualSubgroupHom H := rfl
    have happ : Continuous (Function.eval (⟨χ, hχ⟩ : H) :
        (H → AddCircle (1 : ℝ)) → AddCircle (1 : ℝ)) :=
      continuous_apply (⟨χ, hχ⟩ : H)
    rw [hfac]
    exact happ.comp continuous_induced_dom

private lemma isInducing_quotient_mk_closure_zero {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] :
    IsInducing (QuotientAddGroup.mk' (⊥ : AddSubgroup G).topologicalClosure) := by
  let N : AddSubgroup G := (⊥ : AddSubgroup G).topologicalClosure
  let qmk : G →+ G ⧸ N := QuotientAddGroup.mk' N
  have hN_sub_nhds : ∀ V ∈ 𝓝 (0 : G), (N : Set G) ⊆ V := by
    intro V hV z hz
    have hV_neg : -V ∈ 𝓝 (0 : G) := neg_mem_nhds_zero G hV
    have hnhds : {y : G | -z + y ∈ -V} ∈ 𝓝 z :=
      (continuous_const_add (-z)).continuousAt.preimage_mem_nhds (by simpa using hV_neg)
    obtain ⟨w, hwV, hw0⟩ := mem_closure_iff_nhds.mp hz _ hnhds
    rw [AddSubgroup.coe_bot, Set.mem_singleton_iff] at hw0; subst hw0
    simp only [Set.mem_ofPred_eq, add_zero, Set.mem_neg, neg_neg] at hwV
    exact hwV
  rw [isInducing_iff]
  refine le_antisymm (QuotientAddGroup.continuous_mk.le_induced) ?_
  intro U hU; rw [isOpen_induced_iff]
  refine ⟨qmk '' U, QuotientAddGroup.isOpenMap_coe U hU, ?_⟩
  ext x; simp only [Set.mem_preimage, Set.mem_image]
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨u, huU, hux⟩
  have hdiff : x - u ∈ N := by
    rw [sub_eq_add_neg, add_comm]
    exact QuotientAddGroup.eq.mp (by simpa [qmk] using hux)
  have hshift : (fun z : G ↦ u + z) ⁻¹' U ∈ 𝓝 (0 : G) :=
    (continuous_const_add u).continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds huU)
  simpa [add_sub_cancel] using hN_sub_nhds _ hshift hdiff

private def precompToPontryaginDual {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    (f : G →+ Q) (ψ : Q →+ AddCircle (1 : ℝ)) : PontryaginDual G :=
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  ⟨PointwiseContinuousMap.ofContinuousMap ⟨ψ.comp f, continuous_of_discreteTopology⟩,
    ⟨map_zero (ψ.comp f), map_add (ψ.comp f)⟩⟩

lemma initialTopOfDualSubgroup_continuousDualSubgroup {G : Type*} [AddCommGroup G]
    (τ : PrecompactAddGroupTopologyLattice G) :
    initialTopOfDualSubgroup (continuousDualSubgroup τ) = τ := by
  apply Subtype.ext; apply AddGroupTopologyLattice.toTopSpace_injective
  let tG : TopologicalSpace G := τ.1.toTopSpace
  have _ : IsTopologicalAddGroup G := τ.1.isTopologicalAddGroup_toTopSpace
  have _ : TopologicalAddGroup.IsPrecompact G := τ.2
  let H := continuousDualSubgroup τ
  change Pi.topologicalSpace.induced (evalDualSubgroupHom H) = tG
  refine le_antisymm ?_ ?_
  · let N : AddSubgroup G := (⊥ : AddSubgroup G).topologicalClosure
    let Q := G ⧸ N
    have h0_closed : IsClosed ({0} : Set Q) := by
      rw [← (QuotientAddGroup.isQuotientMap_mk N).isClosed_preimage]
      have hpre : (QuotientAddGroup.mk : G → Q) ⁻¹' {0} = (N : Set G) := by
        ext x; simp [QuotientAddGroup.eq_zero_iff]
      rw [hpre]; exact AddSubgroup.isClosed_topologicalClosure _
    have _ : T2Space Q := IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr h0_closed
    have _ : TopologicalAddGroup.IsPrecompact Q :=
      TopologicalAddGroup.IsPrecompact.quotient ‹TopologicalAddGroup.IsPrecompact G› N
    have hembQ := TopologicalAddGroup.isEmbedding_evalAddCharacterHom_of_isPrecompact Q
    let evalQ : Q → (TopologicalAddGroup.PointwiseAddCharacterGroup Q → AddCircle (1 : ℝ)) :=
      fun q ψ ↦ ψ.1 q
    have hind_evalQ : IsInducing evalQ :=
      (PointwiseContinuousMap.isInducing_coeFn.comp IsInducing.subtypeVal).comp hembQ.isInducing
    let qmk : G →+ Q := QuotientAddGroup.mk' N
    have hind_comp : IsInducing (evalQ ∘ qmk) := hind_evalQ.comp isInducing_quotient_mk_closure_zero
    let liftChar : TopologicalAddGroup.PointwiseAddCharacterGroup Q → H := fun ψ ↦
      ⟨precompToPontryaginDual qmk
          { toFun := fun q ↦ ψ.1 q, map_zero' := ψ.2.1, map_add' := ψ.2.2 },
       ψ.1.continuous.comp QuotientAddGroup.continuous_mk⟩
    let proj : (H → AddCircle (1 : ℝ)) →
        (TopologicalAddGroup.PointwiseAddCharacterGroup Q → AddCircle (1 : ℝ)) :=
      fun f ψ ↦ f (liftChar ψ)
    have hproj_cont : Continuous proj := continuous_pi fun ψ ↦ continuous_apply (liftChar ψ)
    have hfac : proj ∘ evalDualSubgroupHom H = evalQ ∘ qmk := funext fun _ ↦ rfl
    rw [hind_comp.1, ← hfac, ← induced_compose]
    exact induced_mono hproj_cont.le_induced
  · rw [← continuous_id_iff_le, continuous_induced_rng]
    exact continuous_pi fun χ ↦ χ.2

/-- **Comfort–Ross Duality Theorem** (`lattice.tex`, lines 639–645): for any discrete abelian
group $G$, mapping a subgroup $H \le \widehat{G}$ to the initial topology induced on $G$ by $H$
defines an order isomorphism $\mathcal{S}(\widehat{G}) \simeq_o \mathcal{PK}_G$ (and hence a
lattice isomorphism) onto the sublattice of precompact additive group topologies on $G$. -/
def comfortRossSubgroupOrderIso (G : Type*) [AddCommGroup G] :
    AddSubgroup (PontryaginDual G) ≃o PrecompactAddGroupTopologyLattice G where
  toFun := initialTopOfDualSubgroup
  invFun := continuousDualSubgroup
  left_inv := continuousDualSubgroup_initialTopOfDualSubgroup
  right_inv := initialTopOfDualSubgroup_continuousDualSubgroup
  map_rel_iff' {H₁ H₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsub : continuousDualSubgroup (initialTopOfDualSubgroup H₁) ≤
          continuousDualSubgroup (initialTopOfDualSubgroup H₂) := fun χ hχ ↦
        @Continuous.comp G G (AddCircle (1 : ℝ))
          (initialTopOfDualSubgroup H₂).1.toTopSpace (initialTopOfDualSubgroup H₁).1.toTopSpace _
          _ _ hχ (continuous_id_iff_le.mpr h)
      rwa [continuousDualSubgroup_initialTopOfDualSubgroup,
        continuousDualSubgroup_initialTopOfDualSubgroup] at hsub
    · change (initialTopOfDualSubgroup H₁).1 ≤ (initialTopOfDualSubgroup H₂).1
      rw [AddGroupTopologyLattice.le_iff_toTopSpace]
      change Pi.topologicalSpace.induced (evalDualSubgroupHom H₂) ≤
        Pi.topologicalSpace.induced (evalDualSubgroupHom H₁)
      let res : (H₂ → AddCircle (1 : ℝ)) → (H₁ → AddCircle (1 : ℝ)) :=
        fun f χ ↦ f ⟨χ.1, h χ.2⟩
      have hres_cont : Continuous res :=
        continuous_pi fun χ ↦ continuous_apply (⟨χ.1, h χ.2⟩ : H₂)
      have hfac : res ∘ evalDualSubgroupHom H₂ = evalDualSubgroupHom H₁ := rfl
      rw [← hfac, ← induced_compose]
      exact induced_mono hres_cont.le_induced

/-- **Density–Hausdorffness equivalence** (`lattice.tex`, line 644): for a subgroup $H \le
\widehat{G}$, the initial topology $\varphi(H)$ on $G$ is Hausdorff if and only if $H$ is dense
in $\widehat{G}$. -/
theorem dense_iff_isHausdorff_comfortRossSubgroupOrderIso {G : Type*} [AddCommGroup G]
    (H : AddSubgroup (PontryaginDual G)) :
    Dense (H : Set (PontryaginDual G)) ↔ (comfortRossSubgroupOrderIso G H).1.IsHausdorff := by
  let tG : TopologicalSpace G := (comfortRossSubgroupOrderIso G H).1.toTopSpace
  have hind : @IsInducing G (H → AddCircle (1 : ℝ)) tG Pi.topologicalSpace
      (evalDualSubgroupHom H) := ⟨rfl⟩
  have hHaus_iff_inj : (comfortRossSubgroupOrderIso G H).1.IsHausdorff ↔
      Function.Injective (evalDualSubgroupHom H) := by
    refine ⟨fun hT2 ↦ ?_, fun hinj ↦ ?_⟩
    · have _ : @T2Space G tG := hT2
      exact hind.injective
    · exact @IsEmbedding.t2Space G (H → AddCircle (1 : ℝ)) tG Pi.topologicalSpace _
        (evalDualSubgroupHom H) ⟨hind, hinj⟩
  rw [hHaus_iff_inj]
  refine ⟨fun hdense ↦ (injective_iff_map_eq_zero (evalDualSubgroupHom H)).mpr fun g hg ↦ ?_,
    fun hinj ↦ ?_⟩
  · by_contra hg0
    obtain ⟨ψ, hψg⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero hg0
    let _ : TopologicalSpace G := ⊥
    have _ : DiscreteTopology G := ⟨rfl⟩
    let ψDual : PontryaginDual G :=
      ⟨PointwiseContinuousMap.ofContinuousMap ⟨ψ, continuous_of_discreteTopology⟩,
        ⟨map_zero ψ, map_add ψ⟩⟩
    have hev_cont : Continuous (fun χ : PontryaginDual G ↦ χ.1 g) :=
      (PointwiseContinuousMap.continuous_eval_const g).comp continuous_subtype_val
    have hcl_sub : closure (H : Set (PontryaginDual G)) ⊆
        {χ : PontryaginDual G | χ.1 g = 0} :=
      (isClosed_singleton.preimage hev_cont).closure_subset_iff.mpr fun χ hχ ↦
        congrFun hg ⟨χ, hχ⟩
    exact hψg (hcl_sub (hdense ψDual))
  · by_contra hnot_dense
    let K : AddSubgroup (PontryaginDual G) := H.topologicalClosure
    have hK_ne_top : K ≠ ⊤ := by
      intro htop; apply hnot_dense; intro χ
      have hmem : χ ∈ (⊤ : AddSubgroup (PontryaginDual G)) := AddSubgroup.mem_top χ
      rw [← htop] at hmem; exact hmem
    obtain ⟨χ₀, _, hχ₀⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hK_ne_top)
    let Q := PontryaginDual G ⧸ K
    have _ : CompactSpace (PontryaginDual G) := compactSpace_pontryaginDual G
    have hQ_comp : IsCompact (Set.univ : Set Q) := by
      rw [← QuotientAddGroup.mk_surjective.range_eq, ← Set.image_univ]
      exact isCompact_univ.image QuotientAddGroup.continuous_mk
    have _ : CompactSpace Q := isCompact_univ_iff.mp hQ_comp
    have _ : TopologicalAddGroup.IsPrecompact Q :=
      TopologicalAddGroup.IsPrecompact.of_compactSpace Q
    have h0_closed : IsClosed ({0} : Set Q) := by
      rw [← (QuotientAddGroup.isQuotientMap_mk K).isClosed_preimage]
      have hpre : (QuotientAddGroup.mk : PontryaginDual G → Q) ⁻¹' {0} =
          (K : Set (PontryaginDual G)) := by ext χ; simp [QuotientAddGroup.eq_zero_iff]
      rw [hpre]; exact AddSubgroup.isClosed_topologicalClosure H
    have _ : T2Space Q := IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr h0_closed
    have hq₀_ne : (QuotientAddGroup.mk χ₀ : Q) ≠ 0 := fun h0 ↦
      hχ₀ ((QuotientAddGroup.eq_zero_iff χ₀).mp h0)
    obtain ⟨Φ, hΦ⟩ := TopologicalAddGroup.exists_addCharacter_apply_ne_of_isPrecompact
      (x := (QuotientAddGroup.mk χ₀ : Q)) (y := 0) hq₀_ne
    rw [map_zero] at hΦ
    let _ : TopologicalSpace G := ⊥
    let Ψ : @TopologicalAddGroup.PointwiseAddCharacterGroup (PontryaginDual G) _ _ :=
      TopologicalAddGroup.PointwiseAddCharacterGroup.ofContinuousAddMonoidHom
        (Φ.comp ⟨QuotientAddGroup.mk' K, QuotientAddGroup.continuous_mk⟩)
    obtain ⟨g, hg⟩ := TopologicalAddGroup.surjective_evalAddCharacterHom G Ψ
    have hg_zero : evalDualSubgroupHom H g = 0 := by
      funext χ
      have hχ_eval : (TopologicalAddGroup.evalAddCharacterHom G g).1 (χ : PontryaginDual G) =
          (χ : PontryaginDual G).1 g := rfl
      change (χ : PontryaginDual G).1 g = 0; rw [← hχ_eval, hg]
      change Φ (QuotientAddGroup.mk (χ : PontryaginDual G)) = 0
      have hq_zero : (QuotientAddGroup.mk (χ : PontryaginDual G) : Q) = 0 :=
        (QuotientAddGroup.eq_zero_iff (χ : PontryaginDual G)).mpr
          (AddSubgroup.le_topologicalClosure H χ.2)
      rw [hq_zero, map_zero]
    have hg_ne : g ≠ 0 := by
      intro hg0
      have hχ₀_eval : (TopologicalAddGroup.evalAddCharacterHom G g).1 χ₀ = χ₀.1 g := rfl
      have hval : χ₀.1 g = 0 := by rw [hg0, χ₀.2.1]
      rw [← hχ₀_eval, hg] at hval; exact hΦ hval
    exact hg_ne (hinj (hg_zero.trans (map_zero (evalDualSubgroupHom H)).symm))

end ComfortRossSubgroupDuality


end Papers.arxiv_2310_08269
