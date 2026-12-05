module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
   arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.SetTheory.Ordinal.Topology
public import Papers.arxiv_2312_13047.GapBlocks
public import Papers.arxiv_2312_13047.LCantorvalConstruction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.SuccPred
import TauCeti.Topology.ConnectedComponents

/-!
# Countable Ordinal Realization by `L`-Cantorvals (`arXiv:2312.13047`, Section 4)

This module formalizes the topological invariance of the free-endpoint-free component subspace
$\mathcal{Z}_X \subseteq \mathcal{C}_X$, the two minor Section 4 errata observations, and Lemma 16
(the countable ordinal subset realization lemma) from Section 4 of Wojciech Bielas, Mateusz Kula,
and Szymon Plewik, *On compact subsets of the reals* (`arXiv:2312.13047v1`), proved under standard
Lean axioms:

1. `image_noFreeEndpointComponents_componentSpaceHomeomorph` and
   `noFreeEndpointComponentsHomeomorph`: any homeomorphism $f : X \simeq_t Y$ maps
   $\mathcal{Z}_X$ onto $\mathcal{Z}_Y$ and induces a homeomorphism
   $\mathcal{Z}_X \simeq_t \mathcal{Z}_Y$.
2. `not_isCompact_Iio_omega0` and `nontrivial_connectedComponentIn_sInf_of_isLCantorval`:
   $\omega = [0, \omega)$ is not compact in the order topology (one passes to the compact
   closed initial segment $[0, \alpha]$ / successor $\alpha + 1$), and the minimum of an
   `L`-Cantorval always lies in a nontrivial connected component (so open gaps in the realization
   construction are filled by `affineRightHalf` blocks via `gapBlocks` before applying Theorem 9
   (`\label{thm11}`)).
3. `exists_isLCantorval_homeomorph_noFreeEndpointComponents_of_ordinal_subset` and
   `exists_isLCantorval_homeomorph_noFreeEndpointComponents_of_subset_Iio`: for every countable
   ordinal $\alpha$ and every subset $A \subseteq [0, \alpha)$, there exists an `L`-Cantorval
   $X \subseteq \mathbb{R}$ such that $\mathcal{Z}_X$ is homeomorphic to $A$.

## Source correspondence (`main.tex`, `arXiv:2312.13047v1`)

- Section 4, lines 475--479: `image_noFreeEndpointComponents_componentSpaceHomeomorph`,
  `noFreeEndpointComponentsHomeomorph`.
- Section 4, lines 486, 494 (errata remarks): `not_isCompact_Iio_omega0`,
  `nontrivial_connectedComponentIn_sInf_of_isLCantorval`.
- Section 4, Lemma 16 (lines 480--495):
  `exists_isLCantorval_homeomorph_noFreeEndpointComponents_of_ordinal_subset`,
  `exists_isLCantorval_homeomorph_noFreeEndpointComponents_of_subset_Iio`.

## Source discrepancies (`arXiv:2312.13047v1`)

- Line 486 writes "We may assume that $\alpha \subseteq [0, 1]$ is equipped with the topology
  inherited from $[0, 1]$ is compact"; for a nonzero limit ordinal such as $\alpha = \omega$,
  `Set.Iio Ordinal.omega0` is noncompact (`not_isCompact_Iio_omega0`), so one embeds the compact
  successor segment `Set.Iic α` (`\alpha + 1`) with $\alpha \notin A$.
- Line 494 replaces each open gap component by "a special $L$-Cantorval such that its minimum and
  maximum are its trivial components"; no `L`-Cantorval has a trivial minimum component
  (`nontrivial_connectedComponentIn_sInf_of_isLCantorval`). Packing open gaps with `gapBlocks` of
  `affineRightHalf` blocks (which have trivial minimum and maximum components and satisfy the
  hypotheses of Theorem 9 (`\label{thm11}`)) and then applying Theorem 9 (`\label{thm11}`) yields
  the exact `L`-Cantorval statement of Lemma 16. See `README.md#formalization-notes`.
-/

public section

open Filter Function Metric Order Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

universe u

/-! ### Topological invariance of `noFreeEndpointComponents` -/

section ComponentSpaceInvariance

/-- Under `componentSpaceHomeomorph f`, membership in `noFreeEndpointComponents` is preserved and
reflected. -/
theorem mem_noFreeEndpointComponents_componentSpaceHomeomorph_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) (C : ComponentSpace X) :
    componentSpaceHomeomorph f C ∈ noFreeEndpointComponents Y ↔
      C ∈ noFreeEndpointComponents X := by
  simp only [mem_noFreeEndpointComponents_iff, toSet_componentSpaceHomeomorph]
  refine and_congr ?_ (not_congr ?_)
  · constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, huv⟩
      exact ⟨p, hp, q, hq, fun hpq ↦ huv (congrArg f hpq)⟩
    · exact fun hnt ↦ hnt.image f.injective
  · refine ⟨fun ⟨e, he⟩ ↦ ⟨f.symm e, ?_⟩,
      fun ⟨a, ha⟩ ↦ ⟨f a, (homeomorph_isFreeEndpoint_iff f).mpr ha⟩⟩
    refine (homeomorph_isFreeEndpoint_iff f).mp ?_
    rwa [f.apply_symm_apply]

/-- A homeomorphism $f : X \simeq_t Y$ maps `noFreeEndpointComponents X` onto
`noFreeEndpointComponents Y` under `componentSpaceHomeomorph f`. -/
theorem image_noFreeEndpointComponents_componentSpaceHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) :
    componentSpaceHomeomorph f '' noFreeEndpointComponents X = noFreeEndpointComponents Y := by
  ext D
  obtain ⟨C, rfl⟩ := (componentSpaceHomeomorph f).surjective D
  rw [(componentSpaceHomeomorph f).injective.mem_set_image,
    mem_noFreeEndpointComponents_componentSpaceHomeomorph_iff]

/-- Induced homeomorphism between the subspaces of nontrivial connected components without free
endpoints associated to homeomorphic topological spaces. -/
@[expose] def noFreeEndpointComponentsHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X ≃ₜ Y) :
    ↥(noFreeEndpointComponents X) ≃ₜ ↥(noFreeEndpointComponents Y) where
  toFun C := ⟨componentSpaceHomeomorph f C.1,
    (mem_noFreeEndpointComponents_componentSpaceHomeomorph_iff f C.1).mpr C.2⟩
  invFun D := ⟨(componentSpaceHomeomorph f).symm D.1, by
    have hEq : componentSpaceHomeomorph f.symm D.1 = (componentSpaceHomeomorph f).symm D.1 := rfl
    rw [← hEq]
    exact (mem_noFreeEndpointComponents_componentSpaceHomeomorph_iff f.symm D.1).mpr D.2⟩
  left_inv C := Subtype.ext ((componentSpaceHomeomorph f).left_inv C.1)
  right_inv D := Subtype.ext ((componentSpaceHomeomorph f).right_inv D.1)
  continuous_toFun := Continuous.subtype_mk
    ((componentSpaceHomeomorph f).continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((componentSpaceHomeomorph f).symm.continuous.comp continuous_subtype_val) _

/-- Coercing `noFreeEndpointComponentsHomeomorph f` to `ComponentSpace Y` agrees with
`componentSpaceHomeomorph f`. -/
@[simp, grind =]
lemma coe_noFreeEndpointComponentsHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X ≃ₜ Y) (C : ↥(noFreeEndpointComponents X)) :
    (noFreeEndpointComponentsHomeomorph f C : ComponentSpace Y) =
      componentSpaceHomeomorph f C.1 := rfl

end ComponentSpaceInvariance

/-! ### Errata counterexamples on noncompact limit ordinals and `L`-Cantorval minima -/

section ErrataObservations

/-- The open ordinal initial segment $[0, \omega)$ is not compact in the order topology. -/
theorem not_isCompact_Iio_omega0 : ¬ IsCompact (Set.Iio Ordinal.omega0.{u}) := by
  intro hc
  have hcov : Set.Iio Ordinal.omega0.{u} ⊆ ⋃ n : ℕ, Set.Iio (n : Ordinal.{u}) := by
    intro x hx
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hx
    exact mem_iUnion.mpr ⟨n + 1, mem_Iio.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n))⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun n : ℕ ↦ Set.Iio (n : Ordinal.{u}))
    (fun _ ↦ isOpen_Iio) hcov
  let M : ℕ := t.sup id
  have hM : (M : Ordinal.{u}) ∈ ⋃ n ∈ t, Set.Iio (n : Ordinal.{u}) :=
    ht (Ordinal.natCast_lt_omega0 M)
  simp only [mem_iUnion, mem_Iio, Nat.cast_lt] at hM
  obtain ⟨n, hnt, hMn⟩ := hM
  exact (not_lt_of_ge (Finset.le_sup (f := id) hnt)) hMn

/-- In every `L`-Cantorval $X \subseteq \mathbb{R}$, the connected component of $\inf X$ is
nontrivial. -/
theorem nontrivial_connectedComponentIn_sInf_of_isLCantorval {X : Set ℝ} (hX : IsLCantorval X) :
    (connectedComponentIn X (sInf X)).Nontrivial := by
  obtain ⟨I, hI, hsInf_eq⟩ := hX.exists_interval_sInf_eq
  have hI' := mem_intervalsOf_iff.mp hI
  have hsInf_mem : sInf X ∈ I := hsInf_eq ▸ (hI'.isCompact hX.2.1).sInf_mem hI'.nonempty
  obtain ⟨⟨x, _, rfl⟩, hnt⟩ := isIntervalOf_iff.mp hI'
  rwa [connectedComponentIn_eq hsInf_mem] at hnt

end ErrataObservations

/-! ### Clopen-isolated `affineRightHalf` blocks inside a compact real subset -/

section IsolatedAffineBlock

private lemma isolated_affineRightHalf_transfer {K : Set ℝ} (hKc : IsCompact K) {c d p q : ℝ}
    (hcd : c < d) (hsub : affineRightHalf c d ⊆ K)
    (hisol : K ∩ Ioo p q = affineRightHalf c d) :
    (∀ W : Set ↥K, IsClopen W →
      (W ∩ Subtype.val ⁻¹' affineRightHalf c d).Nonempty →
      ∃ x : ↥K, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
        ∃! e : ↥K, IsFreeEndpoint (connectedComponent x) e) ∧
    (∀ y : ↥K, y.1 ∈ affineRightHalf c d →
      ComponentSpace.ofPoint y ∉ noFreeEndpointComponents ↥K) := by
  let B : Set ℝ := affineRightHalf c d
  have hisolB : K ∩ Ioo p q = B := hisol
  have hBc : IsCompact B := isCompact_affineRightHalf c d
  have _ : CompactSpace ↥B := isCompact_iff_compactSpace.mp hBc
  let j : ↥B → ↥K := fun x ↦ ⟨x.1, hsub x.2⟩
  have hj_cont : Continuous j := Continuous.subtype_mk continuous_subtype_val _
  have hj_inj : Injective j := fun x y h ↦ Subtype.ext (congrArg (Subtype.val : ↥K → ℝ) h)
  have hj_emb : Topology.IsEmbedding j := (hj_cont.isClosedEmbedding hj_inj).isEmbedding
  have hj_rng : range j = (Subtype.val ⁻¹' B : Set ↥K) := by
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y.1, hy⟩, rfl⟩⟩
  have hj_rng_open_eq : range j = (Subtype.val ⁻¹' Ioo p q : Set ↥K) := by
    rw [hj_rng]
    ext y
    change y.1 ∈ B ↔ y.1 ∈ Ioo p q
    rw [← hisolB]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨y.2, h⟩⟩
  have hj_clopen : IsClopen (range j) :=
    ⟨hj_rng ▸ hBc.isClosed.preimage continuous_subtype_val,
      hj_rng_open_eq ▸ isOpen_Ioo.preimage continuous_subtype_val⟩
  have hj_open : IsOpenMap j := by
    intro U hU
    obtain ⟨V, hVo, rfl⟩ := hj_emb.isInducing.isOpen_iff.mp hU
    have heq : j '' (j ⁻¹' V) = V ∩ range j := by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨hxy ▸ hx, ⟨x, hxy⟩⟩,
        fun ⟨hyV, x, hxy⟩ ↦ ⟨x, show j x ∈ V from hxy ▸ hyV, hxy⟩⟩
    rw [heq]
    exact hVo.inter hj_clopen.isOpen
  have hj_comp : ∀ x : ↥B, j '' connectedComponent x = connectedComponent (j x) := fun x ↦ by
    refine Subset.antisymm ?_ ?_
    · exact (isPreconnected_connectedComponent.image j
        hj_cont.continuousOn).subset_connectedComponent
        (mem_image_of_mem j mem_connectedComponent)
    · intro y hy
      have hy_rng : y ∈ range j :=
        hj_clopen.connectedComponent_subset (mem_range_self x) hy
      obtain ⟨z, rfl⟩ := hy_rng
      refine mem_image_of_mem j ?_
      have hpre_conn : IsPreconnected (j ⁻¹' connectedComponent (j x)) := by
        refine hj_emb.isInducing.isPreconnected_image.mp ?_
        have himg : j '' (j ⁻¹' connectedComponent (j x)) = connectedComponent (j x) := by
          ext w
          exact ⟨fun ⟨u, hu, huw⟩ ↦ huw ▸ hu, fun hw ↦
            let ⟨u, hu⟩ := hj_clopen.connectedComponent_subset (mem_range_self x) hw
            ⟨u, show j u ∈ connectedComponent (j x) from hu ▸ hw, hu⟩⟩
        rw [himg]
        exact isPreconnected_connectedComponent
      exact hpre_conn.subset_connectedComponent mem_connectedComponent hy
  have hj_int : ∀ S : Set ↥B, j '' interior S = interior (j '' S) := fun S ↦ by
    refine Subset.antisymm
      ((hj_open _ isOpen_interior).subset_interior_iff.mpr (image_mono interior_subset)) ?_
    intro y hy
    obtain ⟨x, rfl⟩ : y ∈ range j := (interior_subset.trans (image_subset_range j S)) hy
    refine mem_image_of_mem j ?_
    have hpre_open : IsOpen (j ⁻¹' interior (j '' S)) := isOpen_interior.preimage hj_cont
    have hpre_sub : j ⁻¹' interior (j '' S) ⊆ S := fun u hu ↦
      (hj_inj.mem_set_image).mp (interior_subset hu)
    exact hpre_open.subset_interior_iff.mpr hpre_sub hy
  have hj_end : ∀ S : Set ↥B, j '' subEndPoints S = subEndPoints (j '' S) := fun S ↦ by
    have htB : ∀ t : ↥(j '' S), t.1.1 ∈ B := fun t ↦ by
      obtain ⟨u, _, hu⟩ := t.2
      exact congrArg (Subtype.val : ↥K → ℝ) hu ▸ u.2
    have htS : ∀ t : ↥(j '' S), (⟨t.1.1, htB t⟩ : ↥B) ∈ S := fun t ↦ by
      obtain ⟨u, huS, hu⟩ := t.2
      have hju : j ⟨t.1.1, htB t⟩ = t.1 := Subtype.ext rfl
      exact hj_inj (hju.trans hu.symm) ▸ huS
    let eS : ↥S ≃ₜ ↥(j '' S) :=
      { toFun := fun s ↦ ⟨j s.1, mem_image_of_mem j s.2⟩
        invFun := fun t ↦ ⟨⟨t.1.1, htB t⟩, htS t⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl
        continuous_toFun := Continuous.subtype_mk (hj_cont.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) htB) htS }
    rw [subEndPoints_def, subEndPoints_def, ← eS.image_endPoints, ← image_comp, ← image_comp]
    rfl
  have hArcB : HasArcOpenComponents ↥B := hasArcOpenComponents_of_isCompact_real hBc
  have hArcK : HasArcOpenComponents ↥K := hasArcOpenComponents_of_isCompact_real hKc
  have hj_free : ∀ x e : ↥B,
      IsFreeEndpoint (connectedComponent (j x)) (j e) ↔
        IsFreeEndpoint (connectedComponent x) e := fun x e ↦ by
    simp only [isFreeEndpoint_iff, hArcB, hArcK, true_and, ← hj_comp x,
      ← hj_end (connectedComponent x), ← hj_int (connectedComponent x), hj_inj.mem_set_image]
    refine and_congr ?_ (and_congr ?_ Iff.rfl)
    · exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ ⟨j x, hj_comp x⟩⟩
    · constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, huv⟩
        exact ⟨a, ha, b, hb, fun h ↦ huv (congrArg j h)⟩
      · exact fun hnt ↦ hnt.image hj_inj
  refine ⟨fun W hW hWne ↦ ?_, fun y hyB hmem ↦ ?_⟩
  · obtain ⟨y₀, hy₀W, hy₀B⟩ := hWne
    have hpre_ne : (j ⁻¹' W).Nonempty := ⟨⟨y₀.1, hy₀B⟩, hy₀W⟩
    have hpre_cl : IsClopen (j ⁻¹' W) := hW.preimage hj_cont
    obtain ⟨x, hx_sub, hx_nt, e₀, he₀, he₀_u⟩ :=
      affineRightHalf_clopen_unique_free hcd (j ⁻¹' W) hpre_ne hpre_cl
    refine ⟨j x, ?_, ?_, j e₀, (hj_free x e₀).mpr he₀, fun e' he' ↦ ?_⟩
    · rw [← hj_comp x, image_subset_iff]
      exact hx_sub
    · rw [← hj_comp x]
      exact hx_nt.image hj_inj
    · have he'_mem : e' ∈ range j :=
        (hj_clopen.connectedComponent_subset (mem_range_self x))
          (interior_subset (isFreeEndpoint_iff.mp he').2.2.2.2)
      obtain ⟨e₁, rfl⟩ := he'_mem
      exact congrArg j (he₀_u e₁ ((hj_free x e₁).mp he'))
  · let x : ↥B := ⟨y.1, hyB⟩
    have hjx : j x = y := Subtype.ext rfl
    rw [← hjx] at hmem
    obtain ⟨hnt_K, hno_K⟩ := mem_noFreeEndpointComponents_iff.mp hmem
    rw [ComponentSpace.toSet_ofPoint, ← hj_comp x] at hnt_K
    have hnt_B : (connectedComponent x).Nontrivial := by
      obtain ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, huv⟩ := hnt_K
      exact ⟨a, ha, b, hb, fun h ↦ huv (congrArg j h)⟩
    have hnot_B : ComponentSpace.ofPoint x ∉ noFreeEndpointComponents ↥B := by
      rw [affineRightHalf_noFreeEndpointComponents hcd]
      exact notMem_empty _
    simp only [mem_noFreeEndpointComponents_iff, ComponentSpace.toSet_ofPoint, not_and,
      not_not] at hnot_B
    obtain ⟨e, he⟩ := hnot_B hnt_B
    exact hno_K ⟨j e, by rw [ComponentSpace.toSet_ofPoint]; exact (hj_free x e).mpr he⟩

end IsolatedAffineBlock

/-! ### Countable ordinal realization construction -/

section RealizationConstruction

private def liftSet {α : Ordinal.{u}} (A : Set ↥(Set.Iio α)) : Set ↥(Set.Iic α) :=
  {γ : ↥(Set.Iic α) | ∃ h : γ.1 < α, ⟨γ.1, mem_Iio.mpr h⟩ ∈ A}

private abbrev zeroIic (α : Ordinal.{u}) : ↥(Set.Iic α) :=
  ⟨0, mem_Iic.mpr zero_le⟩

private abbrev topIic (α : Ordinal.{u}) : ↥(Set.Iic α) :=
  ⟨α, mem_Iic.mpr le_rfl⟩

private abbrev toIic {α : Ordinal.{u}} (β : ↥(Set.Iio α)) : ↥(Set.Iic α) :=
  ⟨β.1, mem_Iic.mpr (mem_Iio.mp β.2).le⟩

private noncomputable abbrev succIic {α : Ordinal.{u}} (β : ↥(Set.Iio α)) : ↥(Set.Iic α) :=
  ⟨Order.succ β.1, mem_Iic.mpr (Order.succ_le_of_lt (mem_Iio.mp β.2))⟩

private noncomputable def ordGapLen {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (γ : ↥(Set.Iic α)) : ℝ :=
  (1 / 2 : ℝ) ^ (enum γ + 1)

private noncomputable def ordWidth {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) : ℝ :=
  (liftSet A).indicator (ordGapLen enum) γ

private noncomputable def ordStep {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) : ℝ :=
  ordWidth enum A γ + ordGapLen enum γ

private noncomputable def ordLeft {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) : ℝ :=
  ∑' δ : ↥(Set.Iic α), if δ < γ then ordStep enum A δ else 0

private noncomputable def ordRight {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) : ℝ :=
  ordLeft enum A γ + ordWidth enum A γ

private noncomputable def ordCore {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) : Set ℝ :=
  ⋃ γ : ↥(Set.Iic α), Icc (ordLeft enum A γ) (ordRight enum A γ)

private noncomputable def ordGapPair {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) : Bool ⊕ ↥(Set.Iio α) → ℝ × ℝ
  | Sum.inl false => (-1, 0)
  | Sum.inl true => (ordRight enum A (topIic α), ordRight enum A (topIic α) + 1)
  | Sum.inr β => (ordRight enum A (toIic β), ordLeft enum A (succIic β))

private noncomputable def ordSpace {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) : Set ℝ :=
  {-1, ordRight enum A (topIic α) + 1} ∪ ordCore enum A ∪
    ⋃ i : Bool ⊕ ↥(Set.Iio α),
      gapBlocks (ordGapPair enum A i).1 (ordGapPair enum A i).2

private lemma ordGapLen_pos {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (γ : ↥(Set.Iic α)) : 0 < ordGapLen enum γ := by
  dsimp only [ordGapLen]
  positivity

private lemma ordWidth_nonneg {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) : 0 ≤ ordWidth enum A γ := by
  classical
  rw [ordWidth, Set.indicator_apply]
  split_ifs
  · exact (ordGapLen_pos enum γ).le
  · exact le_rfl

private lemma ordWidth_le_ordGapLen {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) :
    ordWidth enum A γ ≤ ordGapLen enum γ := by
  classical
  rw [ordWidth, Set.indicator_apply]
  split_ifs
  · exact le_rfl
  · exact (ordGapLen_pos enum γ).le

private lemma ordStep_nonneg {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) : 0 ≤ ordStep enum A γ :=
  add_nonneg (ordWidth_nonneg enum A γ) (ordGapLen_pos enum γ).le

private lemma summable_ordStep {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) :
    Summable (ordStep enum A) := by
  refine Summable.of_nonneg_of_le (ordStep_nonneg enum A) (fun γ ↦ ?_)
    (summable_geometric_two.comp_injective henum)
  have hw := ordWidth_le_ordGapLen enum A γ
  dsimp only [ordStep, ordGapLen, Function.comp_apply] at hw ⊢
  rw [pow_succ] at hw ⊢
  linarith

private lemma summable_of_le_ordStep {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) {g : ↥(Set.Iic α) → ℝ}
    (hg0 : ∀ δ, 0 ≤ g δ) (hgle : ∀ δ, g δ ≤ ordStep enum A δ) :
    Summable g :=
  Summable.of_nonneg_of_le hg0 hgle (summable_ordStep henum A)

private lemma ordLeft_zeroIic {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) : ordLeft enum A (zeroIic α) = 0 := by
  have hzero : ∀ δ : ↥(Set.Iic α), ¬ δ < zeroIic α :=
    fun δ hlt ↦ not_lt_of_ge zero_le (Subtype.mk_lt_mk.mp hlt)
  simp [ordLeft, hzero]

private lemma ordRight_topIic {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) :
    ordRight enum A (topIic α) = ordLeft enum A (topIic α) := by
  have hnot : topIic α ∉ liftSet A := fun ⟨hlt, _⟩ ↦ lt_irrefl α hlt
  simp [ordRight, ordWidth, Set.indicator_of_notMem hnot]

private lemma ordLeft_nonneg {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) : 0 ≤ ordLeft enum A γ :=
  tsum_nonneg fun δ ↦ by split_ifs; exacts [ordStep_nonneg enum A δ, le_rfl]

private lemma ordLeft_le_ordRight {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) :
    ordLeft enum A γ ≤ ordRight enum A γ := by
  dsimp only [ordRight]
  linarith [ordWidth_nonneg enum A γ]

private lemma ordLeft_lt_ordRight_iff {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) :
    ordLeft enum A γ < ordRight enum A γ ↔ γ ∈ liftSet A := by
  classical
  dsimp only [ordRight, ordWidth]
  rw [Set.indicator_apply]
  split_ifs with h
  · simp [h, ordGapLen_pos enum γ]
  · simp [h]

private lemma ordLeft_eq_add_of_lt {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) {γ γ' : ↥(Set.Iic α)} (h : γ < γ') :
    ordLeft enum A γ' = ordRight enum A γ + ordGapLen enum γ +
      ∑' δ : ↥(Set.Iic α), if γ < δ ∧ δ < γ' then ordStep enum A δ else 0 := by
  let f₁ : ↥(Set.Iic α) → ℝ := fun δ ↦ if δ < γ then ordStep enum A δ else 0
  let f₂ : ↥(Set.Iic α) → ℝ := fun δ ↦ if δ = γ then ordStep enum A γ else 0
  let f₃ : ↥(Set.Iic α) → ℝ := fun δ ↦ if γ < δ ∧ δ < γ' then ordStep enum A δ else 0
  have hpt : (fun δ : ↥(Set.Iic α) ↦ if δ < γ' then ordStep enum A δ else 0) =
      fun δ ↦ f₁ δ + f₂ δ + f₃ δ := by
    ext δ
    dsimp only [f₁, f₂, f₃]
    rcases lt_trichotomy δ γ with hδγ | rfl | hγδ
    · have hδγ' : δ < γ' := hδγ.trans h
      simp [hδγ, hδγ', hδγ.ne, not_lt.mpr hδγ.le]
    · simp [h]
    · simp [not_lt.mpr hγδ.le, hγδ.ne', hγδ]
  have hs₁ : Summable f₁ := summable_of_le_ordStep henum A
    (fun δ ↦ by dsimp only [f₁]; split_ifs; exacts [ordStep_nonneg enum A δ, le_rfl])
    (fun δ ↦ by dsimp only [f₁]; split_ifs; exacts [le_rfl, ordStep_nonneg enum A δ])
  have hs₂ : Summable f₂ := (hasSum_ite_eq γ (ordStep enum A γ)).summable
  have hs₃ : Summable f₃ := summable_of_le_ordStep henum A
    (fun δ ↦ by dsimp only [f₃]; split_ifs; exacts [ordStep_nonneg enum A δ, le_rfl])
    (fun δ ↦ by dsimp only [f₃]; split_ifs; exacts [le_rfl, ordStep_nonneg enum A δ])
  change (∑' δ, if δ < γ' then ordStep enum A δ else 0) = _
  rw [hpt, (hs₁.add hs₂).tsum_add hs₃, hs₁.tsum_add hs₂]
  simp only [f₂, tsum_ite_eq]
  dsimp only [ordRight, ordStep, ordLeft, f₁, f₃]
  ring

private lemma ordRight_add_gap_le_ordLeft {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) {γ γ' : ↥(Set.Iic α)} (h : γ < γ') :
    ordRight enum A γ + ordGapLen enum γ ≤ ordLeft enum A γ' := by
  rw [ordLeft_eq_add_of_lt henum A h]
  have hnn : 0 ≤ ∑' δ : ↥(Set.Iic α), if γ < δ ∧ δ < γ' then ordStep enum A δ else 0 :=
    tsum_nonneg fun δ ↦ by split_ifs; exacts [ordStep_nonneg enum A δ, le_rfl]
  linarith

private lemma ordRight_lt_ordLeft {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) {γ γ' : ↥(Set.Iic α)} (h : γ < γ') :
    ordRight enum A γ < ordLeft enum A γ' :=
  lt_of_lt_of_le (by linarith [ordGapLen_pos enum γ]) (ordRight_add_gap_le_ordLeft henum A h)

private lemma ordLeft_mono {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) {γ γ' : ↥(Set.Iic α)} (h : γ ≤ γ') :
    ordLeft enum A γ ≤ ordLeft enum A γ' := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (ordLeft_le_ordRight enum A γ).trans (ordRight_lt_ordLeft henum A hlt).le

private lemma ordRight_mono {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) {γ γ' : ↥(Set.Iic α)} (h : γ ≤ γ') :
    ordRight enum A γ ≤ ordRight enum A γ' := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (ordRight_lt_ordLeft henum A hlt).le.trans (ordLeft_le_ordRight enum A γ')

private lemma le_topIic {α : Ordinal.{u}} (γ : ↥(Set.Iic α)) : γ ≤ topIic α :=
  Subtype.mk_le_mk.mpr (mem_Iic.mp γ.2)

private lemma ordLeft_succIic {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) (β : ↥(Set.Iio α)) :
    ordLeft enum A (succIic β) =
      ordRight enum A (toIic β) + ordGapLen enum (toIic β) := by
  have hlt : toIic β < succIic β := Subtype.mk_lt_mk.mpr (Order.lt_succ β.1)
  rw [ordLeft_eq_add_of_lt henum A hlt]
  have hempty : ∀ δ : ↥(Set.Iic α), ¬ (toIic β < δ ∧ δ < succIic β) :=
    fun δ ⟨h1, h2⟩ ↦ not_lt_of_ge (Order.succ_le_of_lt (Subtype.mk_lt_mk.mp h1))
      (Subtype.mk_lt_mk.mp h2)
  simp [hempty]

private lemma exists_ordLeft_gt_of_isSuccLimit {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) {γ : ↥(Set.Iic α)}
    (hlim : IsSuccLimit γ.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ↥(Set.Iic α), δ < γ ∧ ordLeft enum A γ - ε < ordLeft enum A δ := by
  let f : ↥(Set.Iic α) → ℝ := fun δ ↦ if δ < γ then ordStep enum A δ else 0
  have hf_sum : HasSum f (ordLeft enum A γ) :=
    (summable_of_le_ordStep henum A
      (fun δ ↦ by dsimp only [f]; split_ifs; exacts [ordStep_nonneg enum A δ, le_rfl])
      (fun δ ↦ by dsimp only [f]; split_ifs; exacts [le_rfl, ordStep_nonneg enum A δ])).hasSum
  have hev := hf_sum.eventually (isOpen_Ioi.mem_nhds (by linarith : ordLeft enum A γ - ε <
    ordLeft enum A γ))
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp hev
  have hs_lt : ordLeft enum A γ - ε < ∑ δ ∈ s, f δ := hs s le_rfl
  let s' : Finset ↥(Set.Iic α) := s.filter (· < γ)
  have hsum_eq : ∑ δ ∈ s, f δ = ∑ δ ∈ s', ordStep enum A δ := by
    rw [Finset.sum_filter]
  rw [hsum_eq] at hs_lt
  by_cases hs' : s'.Nonempty
  · let m : ↥(Set.Iic α) := s'.max' hs'
    have hm_lt : m.1 < γ.1 := Subtype.mk_lt_mk.mp (Finset.mem_filter.mp (s'.max'_mem hs')).2
    have hsucc_lt : Order.succ m.1 < γ.1 := hlim.succ_lt hm_lt
    let δ : ↥(Set.Iic α) := ⟨Order.succ m.1, mem_Iic.mpr (hsucc_lt.le.trans (mem_Iic.mp γ.2))⟩
    refine ⟨δ, Subtype.mk_lt_mk.mpr hsucc_lt, lt_of_lt_of_le hs_lt ?_⟩
    have hsub : ∑ x ∈ s', ordStep enum A x =
        ∑ x ∈ s', (if x < δ then ordStep enum A x else 0) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_lt : x < δ := Subtype.mk_lt_mk.mpr
        ((Subtype.mk_le_mk.mp (s'.le_max' x hx)).trans_lt (Order.lt_succ m.1))
      simp [hx_lt]
    rw [hsub]
    have hsδ : Summable (fun x : ↥(Set.Iic α) ↦ if x < δ then ordStep enum A x else 0) :=
      summable_of_le_ordStep henum A
        (fun x ↦ by split_ifs; exacts [ordStep_nonneg enum A x, le_rfl])
        (fun x ↦ by split_ifs; exacts [le_rfl, ordStep_nonneg enum A x])
    exact hsδ.sum_le_tsum s' fun x _ ↦
      by split_ifs; exacts [ordStep_nonneg enum A x, le_rfl]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs'
    rw [hs', Finset.sum_empty] at hs_lt
    refine ⟨zeroIic α, Subtype.mk_lt_mk.mpr hlim.pos, ?_⟩
    rwa [ordLeft_zeroIic]

private lemma sdiff_ordCore_eq {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) :
    Icc 0 (ordRight enum A (topIic α)) \ ordCore enum A =
      ⋃ β : ↥(Set.Iio α),
        Ioo (ordRight enum A (toIic β)) (ordLeft enum A (succIic β)) := by
  refine Subset.antisymm (fun x ⟨hx_cc, hx_not⟩ ↦ ?_) (fun x hx ↦ ?_)
  · let S : Set Ordinal.{u} :=
      {ξ : Ordinal.{u} | ∃ hξ : ξ ≤ α, x < ordLeft enum A ⟨ξ, mem_Iic.mpr hξ⟩}
    have hSne : S.Nonempty := by
      refine ⟨α, le_rfl, lt_of_le_of_ne (hx_cc.2.trans (ordRight_topIic enum A).le) fun heq ↦ ?_⟩
      exact hx_not (mem_iUnion.mpr ⟨topIic α, heq.ge, heq.le.trans
        (ordLeft_le_ordRight enum A (topIic α))⟩)
    let ξ₀ : Ordinal.{u} := wellFounded_lt.min S hSne
    obtain ⟨hξ₀, hx_lt⟩ := wellFounded_lt.min_mem S hSne
    let γ₀ : ↥(Set.Iic α) := ⟨ξ₀, mem_Iic.mpr hξ₀⟩
    have hmin : ∀ ζ < ξ₀, ζ ∉ S := fun ζ hζ hζS ↦ wellFounded_lt.not_lt_min S hζS hζ
    rcases Order.isMin_or_mem_range_succ_or_isSuccLimit ξ₀ with hmin₀ | ⟨β₀, hsucc⟩ | hlim
    · have hξ₀_zero : ξ₀ = 0 := isMin_iff_eq_bot.mp hmin₀
      have hγ₀_eq : γ₀ = zeroIic α := Subtype.ext hξ₀_zero
      change x < ordLeft enum A γ₀ at hx_lt
      rw [hγ₀_eq, ordLeft_zeroIic] at hx_lt
      exact absurd hx_lt (not_lt_of_ge hx_cc.1)
    · have hβ₀_lt : β₀ < ξ₀ := hsucc ▸ Order.lt_succ β₀
      let β : ↥(Set.Iio α) := ⟨β₀, mem_Iio.mpr (hβ₀_lt.trans_le hξ₀)⟩
      have hnot_S : β₀ ∉ S := hmin β₀ hβ₀_lt
      have hle_x : ordLeft enum A (toIic β) ≤ x :=
        not_lt.mp fun hlt ↦ hnot_S ⟨(mem_Iio.mp β.2).le, hlt⟩
      have hgt_R : ordRight enum A (toIic β) < x :=
        not_le.mp fun hle ↦ hx_not (mem_iUnion.mpr ⟨toIic β, hle_x, hle⟩)
      have hsucc_eq : succIic β = γ₀ := Subtype.ext hsucc
      exact mem_iUnion.mpr ⟨β, hgt_R, hsucc_eq ▸ hx_lt⟩
    · obtain ⟨δ, hδ_lt, hδ_gt⟩ :=
        exists_ordLeft_gt_of_isSuccLimit (γ := γ₀) henum A hlim (sub_pos.mpr hx_lt)
      have hx_lt_δ : x < ordLeft enum A δ := by linarith
      exact absurd ⟨mem_Iic.mp δ.2, hx_lt_δ⟩ (hmin δ.1 (Subtype.mk_lt_mk.mp hδ_lt))
  · obtain ⟨β, hxβ⟩ := mem_iUnion.mp hx
    refine ⟨⟨?_, ?_⟩, fun hx_core ↦ ?_⟩
    · exact ((ordLeft_nonneg enum A (toIic β)).trans
        (ordLeft_le_ordRight enum A (toIic β))).trans hxβ.1.le
    · exact hxβ.2.le.trans ((ordLeft_le_ordRight enum A (succIic β)).trans
        (ordRight_mono henum A (le_topIic (succIic β))))
    · obtain ⟨γ, hxγ⟩ := mem_iUnion.mp hx_core
      rcases le_or_gt γ.1 β.1 with hle | hgt
      · exact not_lt_of_ge
          (hxγ.2.trans (ordRight_mono henum A (Subtype.mk_le_mk.mpr hle))) hxβ.1
      · have hsucc_le : succIic β ≤ γ := Subtype.mk_le_mk.mpr (Order.succ_le_of_lt hgt)
        exact not_lt_of_ge ((ordLeft_mono henum A hsucc_le).trans hxγ.1) hxβ.2

private lemma ordGapPair_lt {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) (i : Bool ⊕ ↥(Set.Iio α)) :
    (ordGapPair enum A i).1 < (ordGapPair enum A i).2 := by
  rcases i with (_ | _) | β
  · norm_num [ordGapPair]
  · dsimp only [ordGapPair]; linarith
  · dsimp only [ordGapPair]
    rw [ordLeft_succIic henum A β]
    linarith [ordGapLen_pos enum (toIic β)]

private lemma ordGapPair_bounds {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) (i : Bool ⊕ ↥(Set.Iio α)) :
    -1 ≤ (ordGapPair enum A i).1 ∧
      (ordGapPair enum A i).2 ≤ ordRight enum A (topIic α) + 1 := by
  have htop_nn : 0 ≤ ordRight enum A (topIic α) :=
    (ordLeft_nonneg enum A (topIic α)).trans (ordLeft_le_ordRight enum A (topIic α))
  rcases i with (_ | _) | β
  · dsimp only [ordGapPair]; exact ⟨le_rfl, by linarith⟩
  · dsimp only [ordGapPair]; exact ⟨by linarith, le_rfl⟩
  · dsimp only [ordGapPair]
    have h1 : 0 ≤ ordRight enum A (toIic β) :=
      (ordLeft_nonneg enum A (toIic β)).trans (ordLeft_le_ordRight enum A (toIic β))
    have h2 : ordLeft enum A (succIic β) ≤ ordRight enum A (topIic α) :=
      (ordLeft_le_ordRight enum A (succIic β)).trans
        (ordRight_mono henum A (le_topIic (succIic β)))
    exact ⟨by linarith, by linarith⟩

private lemma ordGapPair_disjoint {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) :
    Pairwise (Disjoint on fun i : Bool ⊕ ↥(Set.Iio α) ↦
      Ioo (ordGapPair enum A i).1 (ordGapPair enum A i).2) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_iff]
  rintro x ⟨hxi, hxj⟩
  have htop_nn : 0 ≤ ordRight enum A (topIic α) :=
    (ordLeft_nonneg enum A (topIic α)).trans (ordLeft_le_ordRight enum A (topIic α))
  rcases i with (_ | _) | β₁ <;> rcases j with (_ | _) | β₂
  · exact hij rfl
  · dsimp only [ordGapPair] at hxi hxj; linarith [hxi.2, hxj.1]
  · dsimp only [ordGapPair] at hxi hxj
    have h0 : 0 ≤ ordRight enum A (toIic β₂) :=
      (ordLeft_nonneg enum A (toIic β₂)).trans (ordLeft_le_ordRight enum A (toIic β₂))
    linarith [hxi.2, hxj.1]
  · dsimp only [ordGapPair] at hxi hxj; linarith [hxi.1, hxj.2]
  · exact hij rfl
  · dsimp only [ordGapPair] at hxi hxj
    have htop : ordLeft enum A (succIic β₂) ≤ ordRight enum A (topIic α) :=
      (ordLeft_le_ordRight enum A (succIic β₂)).trans
        (ordRight_mono henum A (le_topIic (succIic β₂)))
    linarith [hxi.1, hxj.2]
  · dsimp only [ordGapPair] at hxi hxj
    have h0 : 0 ≤ ordRight enum A (toIic β₁) :=
      (ordLeft_nonneg enum A (toIic β₁)).trans (ordLeft_le_ordRight enum A (toIic β₁))
    linarith [hxi.1, hxj.2]
  · dsimp only [ordGapPair] at hxi hxj
    have htop : ordLeft enum A (succIic β₁) ≤ ordRight enum A (topIic α) :=
      (ordLeft_le_ordRight enum A (succIic β₁)).trans
        (ordRight_mono henum A (le_topIic (succIic β₁)))
    linarith [hxi.2, hxj.1]
  · dsimp only [ordGapPair] at hxi hxj
    rcases lt_trichotomy β₁.1 β₂.1 with hlt | heq | hgt
    · have hle : ordLeft enum A (succIic β₁) ≤ ordRight enum A (toIic β₂) :=
        (ordLeft_mono henum A (Subtype.mk_le_mk.mpr (Order.succ_le_of_lt hlt))).trans
          (ordLeft_le_ordRight enum A (toIic β₂))
      linarith [hxi.2, hxj.1]
    · exact hij (congrArg Sum.inr (Subtype.ext heq))
    · have hle : ordLeft enum A (succIic β₂) ≤ ordRight enum A (toIic β₁) :=
        (ordLeft_mono henum A (Subtype.mk_le_mk.mpr (Order.succ_le_of_lt hgt))).trans
          (ordLeft_le_ordRight enum A (toIic β₁))
      linarith [hxi.1, hxj.2]

private lemma ordSpace_inter_gap_Ioo {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) (i : Bool ⊕ ↥(Set.Iio α)) :
    ordSpace enum A ∩ Ioo (ordGapPair enum A i).1 (ordGapPair enum A i).2 =
      gapBlocks (ordGapPair enum A i).1 (ordGapPair enum A i).2 := by
  refine Subset.antisymm (fun x ⟨hxS, hx_oo⟩ ↦ ?_) (fun x hx ↦
    ⟨Or.inr (mem_iUnion.mpr ⟨i, hx⟩), gapBlocks_subset_Ioo (ordGapPair_lt henum A i) hx⟩)
  have hbds := ordGapPair_bounds henum A i
  rcases hxS with ((rfl | rfl) | hx_core) | hx_gaps
  · linarith [hx_oo.1, hbds.1]
  · linarith [hx_oo.2, hbds.2]
  · obtain ⟨γ, hxγ⟩ := mem_iUnion.mp hx_core
    have hx_0 : 0 ≤ x := (ordLeft_nonneg enum A γ).trans hxγ.1
    have hx_top : x ≤ ordRight enum A (topIic α) :=
      hxγ.2.trans (ordRight_mono henum A (le_topIic γ))
    rcases i with (_ | _) | β
    · dsimp only [ordGapPair] at hx_oo; linarith [hx_oo.2]
    · dsimp only [ordGapPair] at hx_oo; linarith [hx_oo.1]
    · dsimp only [ordGapPair] at hx_oo
      have hmem : x ∈ Icc 0 (ordRight enum A (topIic α)) \ ordCore enum A := by
        rw [sdiff_ordCore_eq henum A]
        exact mem_iUnion.mpr ⟨β, hx_oo⟩
      exact absurd hx_core hmem.2
  · obtain ⟨j, hxj⟩ := mem_iUnion.mp hx_gaps
    by_cases hji : j = i
    · exact hji ▸ hxj
    · have hxj_oo := gapBlocks_subset_Ioo (ordGapPair_lt henum A j) hxj
      exact False.elim (Set.disjoint_left.mp (ordGapPair_disjoint henum A hji) hxj_oo hx_oo)

private lemma ordSpace_subset_Icc {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) :
    ordSpace enum A ⊆ Icc (-1) (ordRight enum A (topIic α) + 1) := by
  have htop_nn : 0 ≤ ordRight enum A (topIic α) :=
    (ordLeft_nonneg enum A (topIic α)).trans (ordLeft_le_ordRight enum A (topIic α))
  intro x hx
  rcases hx with ((rfl | rfl) | hx_core) | hx_gaps
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨by linarith, le_rfl⟩
  · obtain ⟨γ, hxγ⟩ := mem_iUnion.mp hx_core
    have hx0 : 0 ≤ x := (ordLeft_nonneg enum A γ).trans hxγ.1
    have hx1 : x ≤ ordRight enum A (topIic α) :=
      hxγ.2.trans (ordRight_mono henum A (le_topIic γ))
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx_gaps
    have hx_oo := gapBlocks_subset_Ioo (ordGapPair_lt henum A i) hxi
    have hbds := ordGapPair_bounds henum A i
    exact ⟨hbds.1.trans hx_oo.1.le, hx_oo.2.le.trans hbds.2⟩

private lemma isCompact_ordSpace {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) :
    IsCompact (ordSpace enum A) := by
  refine isCompact_Icc.of_isClosed_subset ?_ (ordSpace_subset_Icc henum A)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hx_cc : x ∈ Icc (-1) (ordRight enum A (topIic α) + 1)
  · have hx_ne1 : x ≠ -1 := fun h ↦ hx (Or.inl (Or.inl (Or.inl h)))
    have hx_ne2 : x ≠ ordRight enum A (topIic α) + 1 :=
      fun h ↦ hx (Or.inl (Or.inl (Or.inr h)))
    have hx_not_core : x ∉ ordCore enum A := fun h ↦ hx (Or.inl (Or.inr h))
    have hx_gap : ∃ i : Bool ⊕ ↥(Set.Iio α),
        x ∈ Ioo (ordGapPair enum A i).1 (ordGapPair enum A i).2 := by
      rcases lt_or_ge x 0 with hlt0 | hge0
      · exact ⟨Sum.inl false, lt_of_le_of_ne hx_cc.1 (Ne.symm hx_ne1), hlt0⟩
      · rcases lt_or_ge (ordRight enum A (topIic α)) x with hgt | hle
        · exact ⟨Sum.inl true, hgt, lt_of_le_of_ne hx_cc.2 hx_ne2⟩
        · have hsdiff : x ∈ Icc 0 (ordRight enum A (topIic α)) \ ordCore enum A :=
            ⟨⟨hge0, hle⟩, hx_not_core⟩
          rw [sdiff_ordCore_eq henum A] at hsdiff
          obtain ⟨β, hxβ⟩ := mem_iUnion.mp hsdiff
          exact ⟨Sum.inr β, hxβ⟩
    obtain ⟨i, hxi⟩ := hx_gap
    let u := (ordGapPair enum A i).1
    let v := (ordGapPair enum A i).2
    have huv : u < v := ordGapPair_lt henum A i
    have hx_not_cl : x ∉ gapBlocks u v ∪ {u, v} := by
      rintro (hxg | rfl | rfl)
      · exact hx (Or.inr (mem_iUnion.mpr ⟨i, hxg⟩))
      · exact hxi.1.ne rfl
      · exact hxi.2.ne rfl
    have hopen : IsOpen (Ioo u v ∩ (gapBlocks u v ∪ {u, v})ᶜ) :=
      isOpen_Ioo.inter (isClosed_gapBlocks_union_endpoints huv).isOpen_compl
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨hxi, hx_not_cl⟩) fun y ⟨hy_oo, hy_not⟩ hyS ↦ ?_
    have hy_gb : y ∈ gapBlocks u v :=
      (ordSpace_inter_gap_Ioo henum A i) ▸ ⟨hyS, hy_oo⟩
    exact hy_not (Or.inl hy_gb)
  · exact Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds hx_cc)
      (compl_subset_compl.mpr (ordSpace_subset_Icc henum A))

private lemma exists_gapBlock_right_of_ordRight {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (i : Bool ⊕ ↥(Set.Iio α)) (z : ℤ),
      gapBlockAt (ordGapPair enum A i).1 (ordGapPair enum A i).2 z ⊆
        Ioo (ordRight enum A γ) (ordRight enum A γ + δ) := by
  rcases eq_or_lt_of_le (mem_Iic.mp γ.2) with heq | hlt
  · have hγ_top : γ = topIic α := Subtype.ext heq
    rw [hγ_top]
    obtain ⟨z, hz⟩ := exists_gapBlockAt_subset_Ioo_left
      (ordGapPair_lt henum A (Sum.inl true)) hδ
    exact ⟨Sum.inl true, z, hz⟩
  · let β : ↥(Set.Iio α) := ⟨γ.1, mem_Iio.mpr hlt⟩
    obtain ⟨z, hz⟩ := exists_gapBlockAt_subset_Ioo_left
      (ordGapPair_lt henum A (Sum.inr β)) hδ
    exact ⟨Sum.inr β, z, hz⟩

private lemma exists_compl_right_of_ordRight {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w ∈ Ioo (ordRight enum A γ) (ordRight enum A γ + δ), w ∉ ordSpace enum A := by
  let i : Bool ⊕ ↥(Set.Iio α) :=
    if hlt : γ.1 < α then Sum.inr ⟨γ.1, mem_Iio.mpr hlt⟩ else Sum.inl true
  have hu_eq : (ordGapPair enum A i).1 = ordRight enum A γ := by
    dsimp only [i]
    split_ifs with hlt
    · rfl
    · have hγ : γ = topIic α := Subtype.ext (le_antisymm (mem_Iic.mp γ.2) (not_lt.mp hlt))
      rw [hγ]; rfl
  have huv := ordGapPair_lt henum A i
  obtain ⟨w, hw_oo, hw_not⟩ := exists_gapBlocks_compl_left huv hδ
  have hw_in_gap : w ∈ Ioo (ordGapPair enum A i).1 (ordGapPair enum A i).2 :=
    ⟨hw_oo.1, hw_oo.2.trans_le (min_le_left _ _)⟩
  refine ⟨w, ⟨hu_eq ▸ hw_oo.1, hu_eq ▸ (hw_oo.2.trans_le (min_le_right _ _))⟩, fun hwS ↦ ?_⟩
  exact hw_not ((ordSpace_inter_gap_Ioo henum A i) ▸ ⟨hwS, hw_in_gap⟩)

private lemma exists_compl_left_of_ordLeft {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w ∈ Ioo (ordLeft enum A γ - δ) (ordLeft enum A γ), w ∉ ordSpace enum A := by
  rcases Order.isMin_or_mem_range_succ_or_isSuccLimit γ.1 with hmin | ⟨β₀, hsucc⟩ | hlim
  · have hγ_zero : γ = zeroIic α := Subtype.ext (isMin_iff_eq_bot.mp hmin)
    rw [hγ_zero, ordLeft_zeroIic]
    have huv := ordGapPair_lt henum A (Sum.inl false)
    obtain ⟨w, hw_oo, hw_not⟩ := exists_gapBlocks_compl_right huv hδ
    have hw_in_gap : w ∈ Ioo (-1) 0 := ⟨(le_max_left _ _).trans_lt hw_oo.1, hw_oo.2⟩
    refine ⟨w, ⟨(le_max_right _ _).trans_lt hw_oo.1, hw_oo.2⟩, fun hwS ↦ ?_⟩
    exact hw_not ((ordSpace_inter_gap_Ioo henum A (Sum.inl false)) ▸ ⟨hwS, hw_in_gap⟩)
  · have hβ₀_lt : β₀ < α := (hsucc ▸ Order.lt_succ β₀).trans_le (mem_Iic.mp γ.2)
    let β : ↥(Set.Iio α) := ⟨β₀, mem_Iio.mpr hβ₀_lt⟩
    have hsucc_eq : succIic β = γ := Subtype.ext hsucc
    have huv := ordGapPair_lt henum A (Sum.inr β)
    obtain ⟨w, hw_oo, hw_not⟩ := exists_gapBlocks_compl_right huv hδ
    have hw_in_gap : w ∈ Ioo (ordGapPair enum A (Sum.inr β)).1
        (ordGapPair enum A (Sum.inr β)).2 :=
      ⟨(le_max_left _ _).trans_lt hw_oo.1, hw_oo.2⟩
    dsimp only [ordGapPair] at hw_oo
    rw [hsucc_eq] at hw_oo
    refine ⟨w, ⟨(le_max_right _ _).trans_lt hw_oo.1, hw_oo.2⟩, fun hwS ↦ ?_⟩
    exact hw_not ((ordSpace_inter_gap_Ioo henum A (Sum.inr β)) ▸ ⟨hwS, hw_in_gap⟩)
  · obtain ⟨η, hη_lt, hη_gt⟩ := exists_ordLeft_gt_of_isSuccLimit henum A hlim hδ
    let β : ↥(Set.Iio α) :=
      ⟨η.1, mem_Iio.mpr ((Subtype.mk_lt_mk.mp hη_lt).trans_le (mem_Iic.mp γ.2))⟩
    have huv := ordGapPair_lt henum A (Sum.inr β)
    obtain ⟨w, hw_oo, hw_not⟩ := exists_gapBlocks_compl_left huv zero_lt_one
    have hw_in_gap : w ∈ Ioo (ordGapPair enum A (Sum.inr β)).1
        (ordGapPair enum A (Sum.inr β)).2 :=
      ⟨hw_oo.1, hw_oo.2.trans_le (min_le_left _ _)⟩
    have hR_ge : ordLeft enum A η ≤ (ordGapPair enum A (Sum.inr β)).1 :=
      ordLeft_le_ordRight enum A η
    have hL_le : (ordGapPair enum A (Sum.inr β)).2 ≤ ordLeft enum A γ :=
      ordLeft_mono henum A
        (Subtype.mk_le_mk.mpr (Order.succ_le_of_lt (Subtype.mk_lt_mk.mp hη_lt)))
    refine ⟨w, ⟨by linarith [hw_in_gap.1], hw_in_gap.2.trans_le hL_le⟩, fun hwS ↦ ?_⟩
    exact hw_not ((ordSpace_inter_gap_Ioo henum A (Sum.inr β)) ▸ ⟨hwS, hw_in_gap⟩)

private lemma exists_mem_left_of_ordLeft {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ Ioo (ordLeft enum A γ - δ) (ordLeft enum A γ), y ∈ ordSpace enum A := by
  rcases Order.isMin_or_mem_range_succ_or_isSuccLimit γ.1 with hmin | ⟨β₀, hsucc⟩ | hlim
  · have hγ_zero : γ = zeroIic α := Subtype.ext (isMin_iff_eq_bot.mp hmin)
    rw [hγ_zero, ordLeft_zeroIic]
    obtain ⟨z, hz⟩ := exists_gapBlockAt_subset_Ioo_right
      (ordGapPair_lt henum A (Sum.inl false)) hδ
    let y := (gapBlockBounds (-1) 0 z).1
    have hy_blk : y ∈ gapBlockAt (-1) 0 z := left_mem_affineRightHalf _ _
    exact ⟨y, hz hy_blk,
      Or.inr (mem_iUnion.mpr ⟨Sum.inl false, mem_gapBlocks_iff.mpr ⟨z, hy_blk⟩⟩)⟩
  · have hβ₀_lt : β₀ < α := (hsucc ▸ Order.lt_succ β₀).trans_le (mem_Iic.mp γ.2)
    let β : ↥(Set.Iio α) := ⟨β₀, mem_Iio.mpr hβ₀_lt⟩
    have hsucc_eq : succIic β = γ := Subtype.ext hsucc
    obtain ⟨z, hz⟩ := exists_gapBlockAt_subset_Ioo_right
      (ordGapPair_lt henum A (Sum.inr β)) hδ
    let u := (ordGapPair enum A (Sum.inr β)).1
    let v := (ordGapPair enum A (Sum.inr β)).2
    let y := (gapBlockBounds u v z).1
    have hy_blk : y ∈ gapBlockAt u v z := left_mem_affineRightHalf _ _
    have hy_oo : y ∈ Ioo (v - δ) v := hz hy_blk
    have hv_eq : v = ordLeft enum A γ := by dsimp only [v, ordGapPair]; rw [hsucc_eq]
    exact ⟨y, hv_eq ▸ hy_oo,
      Or.inr (mem_iUnion.mpr ⟨Sum.inr β, mem_gapBlocks_iff.mpr ⟨z, hy_blk⟩⟩)⟩
  · obtain ⟨η, hη_lt, hη_gt⟩ := exists_ordLeft_gt_of_isSuccLimit henum A hlim hδ
    have hlt_L : ordLeft enum A η < ordLeft enum A γ :=
      (ordLeft_le_ordRight enum A η).trans_lt (ordRight_lt_ordLeft henum A hη_lt)
    exact ⟨ordLeft enum A η, ⟨hη_gt, hlt_L⟩,
      Or.inl (Or.inr (mem_iUnion.mpr ⟨η, le_rfl, ordLeft_le_ordRight enum A η⟩))⟩

private lemma connectedComponentIn_ordSpace_eq_Icc {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) {x : ℝ}
    (hx : x ∈ Icc (ordLeft enum A γ) (ordRight enum A γ)) :
    connectedComponentIn (ordSpace enum A) x = Icc (ordLeft enum A γ) (ordRight enum A γ) := by
  have hsub : Icc (ordLeft enum A γ) (ordRight enum A γ) ⊆ ordSpace enum A :=
    fun y hy ↦ Or.inl (Or.inr (mem_iUnion.mpr ⟨γ, hy⟩))
  refine Subset.antisymm (fun y hy ↦ ⟨?_, ?_⟩)
    (isPreconnected_Icc.subset_connectedComponentIn hx hsub)
  · by_contra hlt
    have hy_lt : y < ordLeft enum A γ := not_le.mp hlt
    obtain ⟨w, hw_oo, hw_not⟩ :=
      exists_compl_left_of_ordLeft henum A γ (sub_pos.mpr hy_lt)
    have hw_ord : w ∈ Icc y x := ⟨by linarith [hw_oo.1], hw_oo.2.le.trans hx.1⟩
    exact hw_not (connectedComponentIn_subset _ _
      (isPreconnected_connectedComponentIn.ordConnected.out hy
        (mem_connectedComponentIn (hsub hx)) hw_ord))
  · by_contra hgt
    have hy_gt : ordRight enum A γ < y := not_le.mp hgt
    obtain ⟨w, hw_oo, hw_not⟩ :=
      exists_compl_right_of_ordRight henum A γ (sub_pos.mpr hy_gt)
    have hw_ord : w ∈ Icc x y := ⟨hx.2.trans hw_oo.1.le, by linarith [hw_oo.2]⟩
    exact hw_not (connectedComponentIn_subset _ _
      (isPreconnected_connectedComponentIn.ordConnected.out
        (mem_connectedComponentIn (hsub hx)) hy hw_ord))

private lemma connectedComponentIn_ordSpace_neg_one {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) :
    connectedComponentIn (ordSpace enum A) (-1) = {-1} := by
  have hmem : (-1 : ℝ) ∈ ordSpace enum A := Or.inl (Or.inl (Or.inl rfl))
  refine Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr ?_)
    (singleton_subset_iff.mpr (mem_connectedComponentIn hmem))
  have hy_ge : -1 ≤ y := (ordSpace_subset_Icc henum A (connectedComponentIn_subset _ _ hy)).1
  refine le_antisymm ?_ hy_ge
  by_contra hgt
  obtain ⟨w, hw_oo, hw_not⟩ := exists_gapBlocks_compl_left
    (ordGapPair_lt henum A (Sum.inl false)) (sub_pos.mpr (not_le.mp hgt))
  have hw_in_gap : w ∈ Ioo (-1) 0 := ⟨hw_oo.1, hw_oo.2.trans_le (min_le_left _ _)⟩
  have hw_not_S : w ∉ ordSpace enum A := fun hwS ↦
    hw_not ((ordSpace_inter_gap_Ioo henum A (Sum.inl false)) ▸ ⟨hwS, hw_in_gap⟩)
  have hw_lt_y : w < y := by
    have h2 := hw_oo.2.trans_le (min_le_right _ _)
    dsimp only [ordGapPair] at h2
    linarith
  exact hw_not_S (connectedComponentIn_subset _ _
    (isPreconnected_connectedComponentIn.ordConnected.out (mem_connectedComponentIn hmem) hy
      ⟨hw_oo.1.le, hw_lt_y.le⟩))

private lemma connectedComponentIn_ordSpace_top_add_one {α : Ordinal.{u}}
    {enum : ↥(Set.Iic α) → ℕ} (henum : Injective enum) (A : Set ↥(Set.Iio α)) :
    connectedComponentIn (ordSpace enum A) (ordRight enum A (topIic α) + 1) =
      {ordRight enum A (topIic α) + 1} := by
  let M := ordRight enum A (topIic α) + 1
  have hmem : M ∈ ordSpace enum A := Or.inl (Or.inl (Or.inr rfl))
  refine Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr ?_)
    (singleton_subset_iff.mpr (mem_connectedComponentIn hmem))
  have hy_le : y ≤ M := (ordSpace_subset_Icc henum A (connectedComponentIn_subset _ _ hy)).2
  refine le_antisymm hy_le ?_
  by_contra hlt
  obtain ⟨w, hw_oo, hw_not⟩ := exists_gapBlocks_compl_right
    (ordGapPair_lt henum A (Sum.inl true)) (sub_pos.mpr (not_le.mp hlt))
  have hw_in_gap : w ∈ Ioo (ordRight enum A (topIic α)) M :=
    ⟨(le_max_left _ _).trans_lt hw_oo.1, hw_oo.2⟩
  have hw_not_S : w ∉ ordSpace enum A := fun hwS ↦
    hw_not ((ordSpace_inter_gap_Ioo henum A (Sum.inl true)) ▸ ⟨hwS, hw_in_gap⟩)
  have hy_lt_w : y < w := by
    have h1 := (le_max_right _ _).trans_lt hw_oo.1
    dsimp only [ordGapPair, M] at h1 ⊢
    linarith
  exact hw_not_S (connectedComponentIn_subset _ _
    (isPreconnected_connectedComponentIn.ordConnected.out hy (mem_connectedComponentIn hmem)
      ⟨hy_lt_w.le, hw_oo.2.le⟩))

private lemma ordSpace_gapBlock_isolated {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) (i : Bool ⊕ ↥(Set.Iio α)) (z : ℤ) :
    (gapBlockBounds (ordGapPair enum A i).1 (ordGapPair enum A i).2 z).1 <
      (gapBlockBounds (ordGapPair enum A i).1 (ordGapPair enum A i).2 z).2 ∧
    gapBlockAt (ordGapPair enum A i).1 (ordGapPair enum A i).2 z ⊆ ordSpace enum A ∧
    ∃ p q : ℝ, ordSpace enum A ∩ Ioo p q =
      gapBlockAt (ordGapPair enum A i).1 (ordGapPair enum A i).2 z := by
  let u := (ordGapPair enum A i).1
  let v := (ordGapPair enum A i).2
  have huv : u < v := ordGapPair_lt henum A i
  obtain ⟨p, q, hup, _, _, hqv, hisol⟩ := exists_isolating_Ioo_gapBlockAt huv z
  refine ⟨(gapBlockBounds_lt huv z).2.1,
    fun x hx ↦ Or.inr (mem_iUnion.mpr ⟨i, mem_gapBlocks_iff.mpr ⟨z, hx⟩⟩), p, q, ?_⟩
  have hsub_oo : Ioo p q ⊆ Ioo u v := fun x hx ↦ ⟨hup.trans hx.1, hx.2.trans hqv⟩
  have heq_inter : ordSpace enum A ∩ Ioo p q =
      (ordSpace enum A ∩ Ioo u v) ∩ Ioo p q := by
    ext x
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hsub_oo h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq_inter, ordSpace_inter_gap_Ioo henum A i, hisol]

private lemma ordSpace_clopen_unique_free {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α))
    (W : Set ↥(ordSpace enum A)) (hWne : W.Nonempty) (hW : IsClopen W) :
    ∃ x : ↥(ordSpace enum A), connectedComponent x ⊆ W ∧
      (connectedComponent x).Nontrivial ∧
      ∃! e : ↥(ordSpace enum A), IsFreeEndpoint (connectedComponent x) e := by
  have hYc := isCompact_ordSpace henum A
  have applyBlock : ∀ (i : Bool ⊕ ↥(Set.Iio α)) (z : ℤ),
      (W ∩ Subtype.val ⁻¹'
        gapBlockAt (ordGapPair enum A i).1 (ordGapPair enum A i).2 z).Nonempty →
      ∃ x : ↥(ordSpace enum A), connectedComponent x ⊆ W ∧
        (connectedComponent x).Nontrivial ∧
        ∃! e : ↥(ordSpace enum A), IsFreeEndpoint (connectedComponent x) e := by
    intro i z hne
    obtain ⟨hcd, hsub, p, q, hisol⟩ := ordSpace_gapBlock_isolated henum A i z
    exact (isolated_affineRightHalf_transfer hYc hcd hsub hisol).1 W hW hne
  obtain ⟨y, hyW⟩ := hWne
  obtain ⟨U, hUo, hUW⟩ := isOpen_induced_iff.mp hW.isOpen
  have hyU : y.1 ∈ U := by rw [← hUW] at hyW; exact hyW
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp hUo y.1 hyU
  have hball_W : ∀ x (hx : x ∈ ordSpace enum A), x ∈ Ioo (y.1 - ε) (y.1 + ε) →
      (⟨x, hx⟩ : ↥(ordSpace enum A)) ∈ W := fun x hx hx_oo ↦ by
    rw [← hUW]
    exact hball (by rw [Real.ball_eq_Ioo]; exact hx_oo)
  rcases y.2 with ((hy_neg | hy_top) | hy_core) | hy_gaps
  · obtain ⟨z, hz⟩ := exists_gapBlockAt_subset_Ioo_left
      (ordGapPair_lt henum A (Sum.inl false)) hε0
    obtain ⟨_, hsub, _⟩ := ordSpace_gapBlock_isolated henum A (Sum.inl false) z
    let b := (gapBlockBounds (-1) 0 z).1
    have hb_blk : b ∈ gapBlockAt (-1) 0 z := left_mem_affineRightHalf _ _
    have hb_oo : b ∈ Ioo (y.1 - ε) (y.1 + ε) := by
      have h1 := hz hb_blk
      dsimp only [ordGapPair] at h1
      rw [hy_neg]
      exact ⟨by linarith [h1.1], h1.2⟩
    exact applyBlock (Sum.inl false) z ⟨⟨b, hsub hb_blk⟩, hball_W b (hsub hb_blk) hb_oo, hb_blk⟩
  · obtain ⟨z, hz⟩ := exists_gapBlockAt_subset_Ioo_right
      (ordGapPair_lt henum A (Sum.inl true)) hε0
    obtain ⟨_, hsub, _⟩ := ordSpace_gapBlock_isolated henum A (Sum.inl true) z
    let u := (ordGapPair enum A (Sum.inl true)).1
    let v := (ordGapPair enum A (Sum.inl true)).2
    let b := (gapBlockBounds u v z).1
    have hb_blk : b ∈ gapBlockAt u v z := left_mem_affineRightHalf _ _
    have hb_oo : b ∈ Ioo (y.1 - ε) (y.1 + ε) := by
      have h1 := hz hb_blk
      dsimp only [v, ordGapPair] at h1
      rw [hy_top]
      exact ⟨h1.1, by linarith [h1.2]⟩
    exact applyBlock (Sum.inl true) z ⟨⟨b, hsub hb_blk⟩, hball_W b (hsub hb_blk) hb_oo, hb_blk⟩
  · obtain ⟨γ, hyγ⟩ := mem_iUnion.mp hy_core
    have hR_mem : ordRight enum A γ ∈ ordSpace enum A :=
      Or.inl (Or.inr (mem_iUnion.mpr ⟨γ, ordLeft_le_ordRight enum A γ, le_rfl⟩))
    have hR_comp : (⟨ordRight enum A γ, hR_mem⟩ : ↥(ordSpace enum A)) ∈ connectedComponent y := by
      have hcomp_eq := connectedComponentIn_ordSpace_eq_Icc henum A γ hyγ
      have hR_in : ordRight enum A γ ∈ connectedComponentIn (ordSpace enum A) y.1 :=
        hcomp_eq.symm ▸ ⟨ordLeft_le_ordRight enum A γ, le_rfl⟩
      rw [connectedComponentIn_eq_image y.2] at hR_in
      obtain ⟨w, hw, hw_eq⟩ := hR_in
      have hw' : w = ⟨ordRight enum A γ, hR_mem⟩ := Subtype.ext hw_eq
      exact hw' ▸ hw
    have hR_W : (⟨ordRight enum A γ, hR_mem⟩ : ↥(ordSpace enum A)) ∈ W :=
      hW.connectedComponent_subset hyW hR_comp
    have hR_U : ordRight enum A γ ∈ U := by rw [← hUW] at hR_W; exact hR_W
    obtain ⟨η, hη0, hball_R⟩ := Metric.isOpen_iff.mp hUo (ordRight enum A γ) hR_U
    obtain ⟨i, z, hz⟩ := exists_gapBlock_right_of_ordRight henum A γ hη0
    obtain ⟨_, hsub, _⟩ := ordSpace_gapBlock_isolated henum A i z
    let b := (gapBlockBounds (ordGapPair enum A i).1 (ordGapPair enum A i).2 z).1
    have hb_blk : b ∈ gapBlockAt (ordGapPair enum A i).1 (ordGapPair enum A i).2 z :=
      left_mem_affineRightHalf _ _
    have hb_W : (⟨b, hsub hb_blk⟩ : ↥(ordSpace enum A)) ∈ W := by
      rw [← hUW]
      exact hball_R (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [(hz hb_blk).1], (hz hb_blk).2⟩)
    exact applyBlock i z ⟨⟨b, hsub hb_blk⟩, hb_W, hb_blk⟩
  · obtain ⟨i, hyi⟩ := mem_iUnion.mp hy_gaps
    obtain ⟨z, hyz⟩ := mem_gapBlocks_iff.mp hyi
    exact applyBlock i z ⟨y, hyW, hyz⟩

private lemma ordLeft_mem_ordSpace {α : Ordinal.{u}} (enum : ↥(Set.Iic α) → ℕ)
    (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) :
    ordLeft enum A γ ∈ ordSpace enum A :=
  Or.inl (Or.inr (mem_iUnion.mpr ⟨γ, le_rfl, ordLeft_le_ordRight enum A γ⟩))

private lemma toSet_ofPoint_ordLeft {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) (γ : ↥(Set.Iic α)) :
    (ComponentSpace.ofPoint
        (⟨ordLeft enum A γ, ordLeft_mem_ordSpace enum A γ⟩ : ↥(ordSpace enum A))).toSet =
      Subtype.val ⁻¹' Icc (ordLeft enum A γ) (ordRight enum A γ) := by
  rw [ComponentSpace.toSet_ofPoint]
  ext z
  simp only [mem_preimage]
  have hcomp := connectedComponentIn_ordSpace_eq_Icc henum A γ
    ⟨le_rfl, ordLeft_le_ordRight enum A γ⟩
  rw [← hcomp, connectedComponentIn_eq_image (ordLeft_mem_ordSpace enum A γ)]
  exact ⟨fun hz ↦ mem_image_of_mem _ hz, fun ⟨w, hw, hwz⟩ ↦ Subtype.ext hwz ▸ hw⟩

private lemma ofPoint_ordLeft_mem_noFreeEndpointComponents_iff {α : Ordinal.{u}}
    {enum : ↥(Set.Iic α) → ℕ} (henum : Injective enum) (A : Set ↥(Set.Iio α))
    (γ : ↥(Set.Iic α)) :
    ComponentSpace.ofPoint
        (⟨ordLeft enum A γ, ordLeft_mem_ordSpace enum A γ⟩ : ↥(ordSpace enum A)) ∈
      noFreeEndpointComponents ↥(ordSpace enum A) ↔ γ ∈ liftSet A := by
  have hYc := isCompact_ordSpace henum A
  have hto := toSet_ofPoint_ordLeft henum A γ
  constructor
  · intro hmem
    obtain ⟨hnt, _⟩ := mem_noFreeEndpointComponents_iff.mp hmem
    rw [hto] at hnt
    by_contra hnot
    have heq : ordLeft enum A γ = ordRight enum A γ :=
      le_antisymm (ordLeft_le_ordRight enum A γ)
        (not_lt.mp (mt (ordLeft_lt_ordRight_iff enum A γ).mp hnot))
    obtain ⟨u, hu, v, hv, huv⟩ := hnt
    rw [mem_preimage, heq, Icc_self, mem_singleton_iff] at hu hv
    exact huv (Subtype.ext (hu.trans hv.symm))
  · intro hA'
    have hlt : ordLeft enum A γ < ordRight enum A γ :=
      (ordLeft_lt_ordRight_iff enum A γ).mpr hA'
    let I : Set ℝ := Icc (ordLeft enum A γ) (ordRight enum A γ)
    have hR_mem : ordRight enum A γ ∈ ordSpace enum A :=
      Or.inl (Or.inr (mem_iUnion.mpr ⟨γ, hlt.le, le_rfl⟩))
    have hnt_sub : (Subtype.val ⁻¹' I : Set ↥(ordSpace enum A)).Nontrivial :=
      ⟨⟨ordLeft enum A γ, ordLeft_mem_ordSpace enum A γ⟩, ⟨le_rfl, hlt.le⟩,
        ⟨ordRight enum A γ, hR_mem⟩, ⟨hlt.le, le_rfl⟩,
        fun h ↦ hlt.ne (congrArg Subtype.val h)⟩
    have hI_mem : I ∈ intervalsOf (ordSpace enum A) :=
      mem_intervalsOf_iff.mpr ⟨⟨ordLeft enum A γ, ordLeft_mem_ordSpace enum A γ,
        (connectedComponentIn_ordSpace_eq_Icc henum A γ ⟨le_rfl, hlt.le⟩).symm⟩,
        ⟨ordLeft enum A γ, ⟨le_rfl, hlt.le⟩, ordRight enum A γ, ⟨hlt.le, le_rfl⟩, hlt.ne⟩⟩
    refine mem_noFreeEndpointComponents_iff.mpr ⟨hto ▸ hnt_sub, ?_⟩
    rintro ⟨e, he⟩
    rw [hto] at he
    have he_real : IsRealFreeEndpoint (ordSpace enum A) I e.1 := ⟨e.2, he⟩
    rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hYc hI_mem e.1).mp he_real with
      ⟨heq, c, hc, hc_compl⟩ | ⟨heq, d, hd, hd_compl⟩
    · rw [csInf_Icc hlt.le] at heq
      rw [heq] at hc hc_compl
      obtain ⟨y, hy_oo, hyS⟩ := exists_mem_left_of_ordLeft henum A γ (sub_pos.mpr hc)
      exact hc_compl ⟨by linarith [hy_oo.1], hy_oo.2⟩ hyS
    · rw [csSup_Icc hlt.le] at heq
      rw [heq] at hd hd_compl
      obtain ⟨i, z, hz⟩ := exists_gapBlock_right_of_ordRight henum A γ (sub_pos.mpr hd)
      obtain ⟨_, hsub, _⟩ := ordSpace_gapBlock_isolated henum A i z
      let b := (gapBlockBounds (ordGapPair enum A i).1 (ordGapPair enum A i).2 z).1
      have hb_blk : b ∈ gapBlockAt (ordGapPair enum A i).1 (ordGapPair enum A i).2 z :=
        left_mem_affineRightHalf _ _
      exact hd_compl ⟨(hz hb_blk).1, by linarith [(hz hb_blk).2]⟩ (hsub hb_blk)

private noncomputable def ordRealizationMap {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) (a : ↥A) :
    ↥(noFreeEndpointComponents ↥(ordSpace enum A)) :=
  ⟨ComponentSpace.ofPoint
      ⟨ordLeft enum A (toIic a.1), ordLeft_mem_ordSpace enum A (toIic a.1)⟩,
    (ofPoint_ordLeft_mem_noFreeEndpointComponents_iff henum A (toIic a.1)).mpr
      ⟨mem_Iio.mp a.1.2, a.2⟩⟩

private lemma bijective_ordRealizationMap {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) :
    Bijective (ordRealizationMap henum A) := by
  have hYc := isCompact_ordSpace henum A
  refine ⟨fun a₁ a₂ heq ↦ ?_, fun D ↦ ?_⟩
  · have hset : (ordRealizationMap henum A a₁).1.toSet =
        (ordRealizationMap henum A a₂).1.toSet := congrArg (fun z ↦ z.1.toSet) heq
    dsimp only [ordRealizationMap] at hset
    rw [toSet_ofPoint_ordLeft henum A, toSet_ofPoint_ordLeft henum A] at hset
    by_contra hne
    have hne_ord : a₁.1.1 ≠ a₂.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
    rcases lt_or_gt_of_ne hne_ord with hlt | hgt
    · have hlt' : toIic a₁.1 < toIic a₂.1 := Subtype.mk_lt_mk.mpr hlt
      have h1 : (⟨ordLeft enum A (toIic a₁.1), ordLeft_mem_ordSpace enum A (toIic a₁.1)⟩ :
          ↥(ordSpace enum A)) ∈ Subtype.val ⁻¹'
            Icc (ordLeft enum A (toIic a₂.1)) (ordRight enum A (toIic a₂.1)) :=
        hset ▸ ⟨le_rfl, ordLeft_le_ordRight enum A (toIic a₁.1)⟩
      exact not_lt_of_ge h1.1
        ((ordLeft_le_ordRight enum A (toIic a₁.1)).trans_lt (ordRight_lt_ordLeft henum A hlt'))
    · have hgt' : toIic a₂.1 < toIic a₁.1 := Subtype.mk_lt_mk.mpr hgt
      have h2 : (⟨ordLeft enum A (toIic a₂.1), ordLeft_mem_ordSpace enum A (toIic a₂.1)⟩ :
          ↥(ordSpace enum A)) ∈ Subtype.val ⁻¹'
            Icc (ordLeft enum A (toIic a₁.1)) (ordRight enum A (toIic a₁.1)) :=
        hset.symm ▸ ⟨le_rfl, ordLeft_le_ordRight enum A (toIic a₂.1)⟩
      exact not_lt_of_ge h2.1
        ((ordLeft_le_ordRight enum A (toIic a₂.1)).trans_lt (ordRight_lt_ordLeft henum A hgt'))
  · obtain ⟨y, hy_eq⟩ := ComponentSpace.surjective_ofPoint D.1
    rcases y.2 with ((hy_neg | hy_top) | hy_core) | hy_gaps
    · have hsing : connectedComponent y = {y} := by
        ext z
        have hcomp := connectedComponentIn_ordSpace_neg_one henum A
        rw [← hy_neg, connectedComponentIn_eq_image y.2] at hcomp
        exact ⟨fun hz ↦ Subtype.ext (mem_singleton_iff.mp (hcomp ▸ mem_image_of_mem _ hz)),
          fun hz ↦ (mem_singleton_iff.mp hz).symm ▸ mem_connectedComponent⟩
      have hnt := (mem_noFreeEndpointComponents_iff.mp D.2).1
      rw [← hy_eq, ComponentSpace.toSet_ofPoint, hsing] at hnt
      exact absurd hnt Set.subsingleton_singleton.not_nontrivial
    · have hsing : connectedComponent y = {y} := by
        ext z
        have hcomp := connectedComponentIn_ordSpace_top_add_one henum A
        rw [← hy_top, connectedComponentIn_eq_image y.2] at hcomp
        exact ⟨fun hz ↦ Subtype.ext (mem_singleton_iff.mp (hcomp ▸ mem_image_of_mem _ hz)),
          fun hz ↦ (mem_singleton_iff.mp hz).symm ▸ mem_connectedComponent⟩
      have hnt := (mem_noFreeEndpointComponents_iff.mp D.2).1
      rw [← hy_eq, ComponentSpace.toSet_ofPoint, hsing] at hnt
      exact absurd hnt Set.subsingleton_singleton.not_nontrivial
    · obtain ⟨γ, hyγ⟩ := mem_iUnion.mp hy_core
      have hpt_eq : ComponentSpace.ofPoint y =
          ComponentSpace.ofPoint ⟨ordLeft enum A γ, ordLeft_mem_ordSpace enum A γ⟩ := by
        refine ComponentSpace.ext ?_
        rw [ComponentSpace.toSet_ofPoint, toSet_ofPoint_ordLeft henum A γ]
        ext z
        simp only [mem_preimage]
        rw [← connectedComponentIn_ordSpace_eq_Icc henum A γ hyγ,
          connectedComponentIn_eq_image y.2]
        exact ⟨fun hz ↦ mem_image_of_mem _ hz, fun ⟨w, hw, hwz⟩ ↦ Subtype.ext hwz ▸ hw⟩
      have hγ_mem : γ ∈ liftSet A :=
        (ofPoint_ordLeft_mem_noFreeEndpointComponents_iff henum A γ).mp
          (hpt_eq ▸ hy_eq ▸ D.2)
      obtain ⟨hlt, haA⟩ := hγ_mem
      let b₀ : ↥(Set.Iio α) := ⟨γ.1, mem_Iio.mpr hlt⟩
      have hto : toIic b₀ = γ := Subtype.ext rfl
      refine ⟨⟨b₀, haA⟩, Subtype.ext ?_⟩
      dsimp only [ordRealizationMap]
      exact (congrArg (fun δ ↦ ComponentSpace.ofPoint
        (⟨ordLeft enum A δ, ordLeft_mem_ordSpace enum A δ⟩ : ↥(ordSpace enum A))) hto).trans
        (hpt_eq.symm.trans hy_eq)
    · obtain ⟨i, hyi⟩ := mem_iUnion.mp hy_gaps
      obtain ⟨z, hyz⟩ := mem_gapBlocks_iff.mp hyi
      obtain ⟨hcd, hsub, p, q, hisol⟩ := ordSpace_gapBlock_isolated henum A i z
      exact absurd (hy_eq ▸ D.2)
        ((isolated_affineRightHalf_transfer hYc hcd hsub hisol).2 y hyz)

private lemma continuous_ordRealizationMap {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) :
    Continuous (ordRealizationMap henum A) := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_generateFrom_iff]
  rintro _ ⟨V, hV, rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro a ha₀
  have ha := ha₀
  simp only [mem_preimage, ComponentSpace.mem_basicOpen_iff] at ha
  rw [toSet_ofPoint_ordLeft henum A (toIic a.1)] at ha
  let ξ : Ordinal.{u} := a.1.1
  let emb : ↥A → Ordinal.{u} := fun c ↦ c.1.1
  have hemb_cont : Continuous emb := continuous_subtype_val.comp continuous_subtype_val
  by_cases hlim : IsSuccLimit ξ
  · have hL_V : (⟨ordLeft enum A (toIic a.1), ordLeft_mem_ordSpace enum A (toIic a.1)⟩ :
        ↥(ordSpace enum A)) ∈ V :=
      ha ⟨le_rfl, ordLeft_le_ordRight enum A (toIic a.1)⟩
    obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp hV.isOpen _ hL_V
    obtain ⟨η, hη_lt, hη_gt⟩ :=
      exists_ordLeft_gt_of_isSuccLimit (γ := toIic a.1) henum A hlim hδ0
    let U : Set Ordinal.{u} := Set.Ioo η.1 (Order.succ ξ)
    have haU : emb a ∈ U := ⟨hη_lt, Order.lt_succ ξ⟩
    refine Filter.mem_of_superset ((isOpen_Ioo.preimage hemb_cont).mem_nhds haU) fun c hcU ↦ ?_
    simp only [mem_preimage, ComponentSpace.mem_basicOpen_iff]
    rw [toSet_ofPoint_ordLeft henum A (toIic c.1)]
    have hc_le : c.1.1 ≤ ξ := Order.lt_succ_iff.mp hcU.2
    rcases eq_or_lt_of_le hc_le with heq | hlt
    · have hc_eq : c = a := Subtype.ext (Subtype.ext heq)
      exact hc_eq ▸ ha
    · intro z hz
      refine hball ?_
      change |z.1 - ordLeft enum A (toIic a.1)| < δ
      have h1 : ordLeft enum A η ≤ ordLeft enum A (toIic c.1) :=
        ordLeft_mono henum A (Subtype.mk_le_mk.mpr hcU.1.le)
      have h2 : ordRight enum A (toIic c.1) < ordLeft enum A (toIic a.1) :=
        ordRight_lt_ordLeft henum A (Subtype.mk_lt_mk.mpr hlt)
      rw [abs_lt]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · have hopen_sing : IsOpen ({ξ} : Set Ordinal.{u}) :=
      SuccOrder.isOpen_singleton_iff.mpr hlim
    refine Filter.mem_of_superset ((hopen_sing.preimage hemb_cont).mem_nhds rfl) fun c hc ↦ ?_
    have hc_eq : c = a := Subtype.ext (Subtype.ext hc)
    exact hc_eq ▸ ha₀

private lemma isOpenMap_ordRealizationMap {α : Ordinal.{u}} {enum : ↥(Set.Iic α) → ℕ}
    (henum : Injective enum) (A : Set ↥(Set.Iio α)) :
    IsOpenMap (ordRealizationMap henum A) := by
  let ψ := ordRealizationMap henum A
  have hbij := bijective_ordRealizationMap henum A
  intro O hO
  obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨U₀, hU₀, rfl⟩ := isOpen_induced_iff.mp hO₁
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, haO, rfl⟩
  let ξ : Ordinal.{u} := a.1.1
  have hξU₀ : ξ ∈ U₀ := haO
  obtain ⟨q, hq_oo, hq_not⟩ :=
    exists_compl_right_of_ordRight henum A (toIic a.1) (ordGapLen_pos enum (toIic a.1))
  have hq_lt_succ : q < ordLeft enum A (succIic a.1) := by
    rw [ordLeft_succIic henum A a.1]
    exact hq_oo.2
  have hcut_left : ∃ p : ℝ, p ∉ ordSpace enum A ∧ p < ordLeft enum A (toIic a.1) ∧
      ∀ c : ↥A, p < ordRight enum A (toIic c.1) → q > ordLeft enum A (toIic c.1) →
        c.1.1 ∈ U₀ := by
    rcases Order.isMin_or_mem_range_succ_or_isSuccLimit ξ with hmin | ⟨β₀, hsucc⟩ | hlim
    · have hξ0 : ξ = 0 := isMin_iff_eq_bot.mp hmin
      have ha_zero : toIic a.1 = zeroIic α := Subtype.ext hξ0
      obtain ⟨p, hp_oo, hp_not⟩ :=
        exists_compl_left_of_ordLeft henum A (zeroIic α) zero_lt_one
      refine ⟨p, hp_not, ha_zero ▸ hp_oo.2, fun c _ hcq ↦ ?_⟩
      have hc_le : c.1.1 ≤ ξ := by
        by_contra hgt
        have hle : succIic a.1 ≤ toIic c.1 :=
          Subtype.mk_le_mk.mpr (Order.succ_le_of_lt (not_le.mp hgt))
        exact not_lt_of_ge (ordLeft_mono henum A hle) (hcq.trans hq_lt_succ)
      have hc0 : c.1.1 = ξ := le_antisymm hc_le (hξ0 ▸ zero_le)
      exact hc0 ▸ hξU₀
    · have hβ₀_lt : β₀ < α := (hsucc ▸ Order.lt_succ β₀).trans (mem_Iio.mp a.1.2)
      let β' : ↥(Set.Iio α) := ⟨β₀, mem_Iio.mpr hβ₀_lt⟩
      have hsucc_eq : succIic β' = toIic a.1 := Subtype.ext hsucc
      obtain ⟨p, hp_oo, hp_not⟩ :=
        exists_compl_right_of_ordRight henum A (toIic β') (ordGapLen_pos enum (toIic β'))
      have hp_lt_a : p < ordLeft enum A (toIic a.1) := by
        rw [← hsucc_eq, ordLeft_succIic henum A β']
        exact hp_oo.2
      refine ⟨p, hp_not, hp_lt_a, fun c hcp hcq ↦ ?_⟩
      have hc_gt : β₀ < c.1.1 := by
        by_contra hle
        exact not_lt_of_ge (ordRight_mono henum A (Subtype.mk_le_mk.mpr (not_lt.mp hle)))
          (hp_oo.1.trans hcp)
      have hc_le : c.1.1 ≤ ξ := by
        by_contra hgt
        have hle : succIic a.1 ≤ toIic c.1 :=
          Subtype.mk_le_mk.mpr (Order.succ_le_of_lt (not_le.mp hgt))
        exact not_lt_of_ge (ordLeft_mono henum A hle) (hcq.trans hq_lt_succ)
      have hc_eq : c.1.1 = ξ := le_antisymm hc_le (hsucc ▸ Order.succ_le_of_lt hc_gt)
      exact hc_eq ▸ hξU₀
    · obtain ⟨β₀, hβ₀_lt, hIoo_sub⟩ := SuccOrder.isOpen_iff.mp hU₀ ξ hξU₀ hlim
      let β' : ↥(Set.Iio α) := ⟨β₀, mem_Iio.mpr (hβ₀_lt.trans (mem_Iio.mp a.1.2))⟩
      obtain ⟨p, hp_oo, hp_not⟩ :=
        exists_compl_right_of_ordRight henum A (toIic β') (ordGapLen_pos enum (toIic β'))
      have hp_lt_succ : p < ordLeft enum A (succIic β') := by
        rw [ordLeft_succIic henum A β']
        exact hp_oo.2
      have hp_lt_a : p < ordLeft enum A (toIic a.1) :=
        hp_lt_succ.trans_le
          (ordLeft_mono henum A (Subtype.mk_le_mk.mpr (hlim.succ_lt hβ₀_lt).le))
      refine ⟨p, hp_not, hp_lt_a, fun c hcp hcq ↦ ?_⟩
      have hc_gt : β₀ < c.1.1 := by
        by_contra hle
        exact not_lt_of_ge (ordRight_mono henum A (Subtype.mk_le_mk.mpr (not_lt.mp hle)))
          (hp_oo.1.trans hcp)
      have hc_le : c.1.1 ≤ ξ := by
        by_contra hgt
        have hle : succIic a.1 ≤ toIic c.1 :=
          Subtype.mk_le_mk.mpr (Order.succ_le_of_lt (not_le.mp hgt))
        exact not_lt_of_ge (ordLeft_mono henum A hle) (hcq.trans hq_lt_succ)
      rcases eq_or_lt_of_le hc_le with heq | hlt
      · exact heq ▸ hξU₀
      · exact hIoo_sub ⟨hc_gt, hlt⟩
  obtain ⟨p, hp_not, hp_lt, hcut⟩ := hcut_left
  let V : Set ↥(ordSpace enum A) := Subtype.val ⁻¹' Ioo p q
  have hV_eq_Icc : V = Subtype.val ⁻¹' Icc p q := by
    ext z
    simp only [V, mem_preimage, mem_Ioo, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩, fun ⟨h1, h2⟩ ↦
      ⟨lt_of_le_of_ne h1 fun heq ↦ hp_not (heq ▸ z.2),
       lt_of_le_of_ne h2 fun heq ↦ hq_not (heq ▸ z.2)⟩⟩
  have hV_clopen : IsClopen V :=
    ⟨hV_eq_Icc ▸ isClosed_Icc.preimage continuous_subtype_val,
      isOpen_Ioo.preimage continuous_subtype_val⟩
  let W_Z : Set ↥(noFreeEndpointComponents ↥(ordSpace enum A)) :=
    Subtype.val ⁻¹' ComponentSpace.basicOpen V
  have hW_open : IsOpen W_Z :=
    (ComponentSpace.isOpen_basicOpen hV_clopen).preimage continuous_subtype_val
  have ha_W : ψ a ∈ W_Z := by
    dsimp only [W_Z, ψ, ordRealizationMap]
    simp only [mem_preimage, ComponentSpace.mem_basicOpen_iff]
    rw [toSet_ofPoint_ordLeft henum A (toIic a.1)]
    intro z hz
    exact ⟨hp_lt.trans_le hz.1, hz.2.trans_lt hq_oo.1⟩
  refine Filter.mem_of_superset (hW_open.mem_nhds ha_W) fun z hzW ↦ ?_
  obtain ⟨c, rfl⟩ := hbij.2 z
  dsimp only [W_Z, ordRealizationMap] at hzW
  simp only [mem_preimage, ComponentSpace.mem_basicOpen_iff] at hzW
  rw [toSet_ofPoint_ordLeft henum A (toIic c.1)] at hzW
  have hLc_mem : (⟨ordLeft enum A (toIic c.1), ordLeft_mem_ordSpace enum A (toIic c.1)⟩ :
      ↥(ordSpace enum A)) ∈ V :=
    hzW ⟨le_rfl, ordLeft_le_ordRight enum A (toIic c.1)⟩
  have hRc_mem : (⟨ordRight enum A (toIic c.1), Or.inl (Or.inr
      (mem_iUnion.mpr ⟨toIic c.1, ordLeft_le_ordRight enum A (toIic c.1), le_rfl⟩))⟩ :
      ↥(ordSpace enum A)) ∈ V :=
    hzW ⟨ordLeft_le_ordRight enum A (toIic c.1), le_rfl⟩
  exact ⟨c, hcut c hRc_mem.1 hLc_mem.2, rfl⟩

/-- For every countable ordinal $\alpha$ and every subset $A \subseteq [0, \alpha)$, there exists
an `L`-Cantorval $X \subseteq \mathbb{R}$ whose subspace of nontrivial connected components
without free endpoints is homeomorphic to $A$. -/
theorem exists_isLCantorval_homeomorph_noFreeEndpointComponents_of_ordinal_subset
    {α : Ordinal.{u}} (hα : α.card ≤ Cardinal.aleph0) (A : Set ↥(Set.Iio α)) :
    ∃ X : Set ℝ, IsLCantorval X ∧ Nonempty (↥A ≃ₜ ↥(noFreeEndpointComponents ↥X)) := by
  have hcard_Iio : Cardinal.mk ↥(Set.Iio α) ≤ Cardinal.aleph0 := by
    rw [Ordinal.cardinalMk_Iio, ← Cardinal.lift_aleph0.{u + 1, u}]
    exact Cardinal.lift_le.mpr hα
  have hcnt_Iio : (Set.Iio α).Countable :=
    Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp hcard_Iio)
  have hcnt_Iic : (Set.Iic α).Countable :=
    (hcnt_Iio.insert α).mono fun x hx ↦ (lt_or_eq_of_le (mem_Iic.mp hx)).symm
  have _ : Countable ↥(Set.Iic α) := hcnt_Iic.to_subtype
  obtain ⟨enum, henum⟩ := Countable.exists_injective_nat ↥(Set.Iic α)
  let Y := ordSpace enum A
  have hYc : IsCompact Y := isCompact_ordSpace henum A
  have _ : CompactSpace ↥Y := isCompact_iff_compactSpace.mp hYc
  have _ : Nonempty ↥Y := ⟨⟨0, by
    simpa [ordLeft_zeroIic] using ordLeft_mem_ordSpace enum A (zeroIic α)⟩⟩
  obtain ⟨X, hXL, ⟨eYX⟩⟩ := exists_homeomorph_isLCantorval_of_hasArcOpenComponents
    (hasArcOpenComponents_of_isCompact_real hYc) (ordSpace_clopen_unique_free henum A)
  let e_equiv := Equiv.ofBijective (ordRealizationMap henum A)
    (bijective_ordRealizationMap henum A)
  let ψ_homeo : ↥A ≃ₜ ↥(noFreeEndpointComponents ↥Y) :=
    { toFun := e_equiv
      invFun := e_equiv.symm
      left_inv := e_equiv.left_inv
      right_inv := e_equiv.right_inv
      continuous_toFun := continuous_ordRealizationMap henum A
      continuous_invFun := continuous_def.mpr fun U hU ↦ by
        have heq : e_equiv.symm ⁻¹' U = ordRealizationMap henum A '' U := by
          ext z
          constructor
          · intro hz
            exact ⟨e_equiv.symm z, hz, e_equiv.apply_symm_apply z⟩
          · rintro ⟨c, hcU, rfl⟩
            change e_equiv.symm (e_equiv c) ∈ U
            rwa [e_equiv.symm_apply_apply]
        rw [heq]
        exact isOpenMap_ordRealizationMap henum A U hU }
  exact ⟨X, hXL, ⟨ψ_homeo.trans (noFreeEndpointComponentsHomeomorph eYX)⟩⟩

/-- Subset-of-`Ordinal` formulation of the countable ordinal realization lemma: for every
countable ordinal $\alpha$ and every $A \subseteq \mathrm{Iio}\, \alpha$, there exists an
`L`-Cantorval $X \subseteq \mathbb{R}$ with $\mathcal{Z}_X \simeq_t A$. -/
theorem exists_isLCantorval_homeomorph_noFreeEndpointComponents_of_subset_Iio
    {α : Ordinal.{u}} (hα : α.card ≤ Cardinal.aleph0) {A : Set Ordinal.{u}}
    (hA : A ⊆ Set.Iio α) :
    ∃ X : Set ℝ, IsLCantorval X ∧ Nonempty (↥A ≃ₜ ↥(noFreeEndpointComponents ↥X)) := by
  let A₀ : Set ↥(Set.Iio α) := Subtype.val ⁻¹' A
  obtain ⟨X, hXL, ⟨e₀⟩⟩ :=
    exists_isLCantorval_homeomorph_noFreeEndpointComponents_of_ordinal_subset hα A₀
  let φ : ↥A ≃ₜ ↥A₀ :=
    { toFun := fun x ↦ ⟨⟨x.1, hA x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  exact ⟨X, hXL, ⟨φ.trans e₀⟩⟩

end RealizationConstruction

end Papers.arxiv_2312_13047

end
