module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.BoundedInterleaving.PersistentBetti
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2310_00350.Basic

import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# 0-Dimensional Persistent Betti Numbers and $k$-Cluster Active Components

This module formalizes 0-dimensional persistent Betti numbers `persistentBettiZero` for general
graph filtrations, constructs the degree-0 `ZMod 2`-homology persistence module functor
`filtrationH0Functor`, establishes exact agreement with `CategoryTheory.persistentBetti`, and
proves the active-component characterization, cardinality bounds, graph-isomorphism invariance,
disjoint-union additivity, and submodularity of `kClusterPersistentBetti`.

## Main declarations

- `Papers.arxiv_2310_00350.persistentBettiZero`,
  `Papers.arxiv_2310_00350.filtrationH0Functor`,
  `Papers.arxiv_2310_00350.persistentBetti_filtrationH0Functor_eq_persistentBettiZero`:
  0-dimensional persistent Betti numbers and homological equivalence.
- `Papers.arxiv_2310_00350.kClusterPersistentBetti`,
  `Papers.arxiv_2310_00350.kClusterActiveComponents`,
  `Papers.arxiv_2310_00350.kClusterPersistentBetti_eq_ncard_activeComponents`,
  `Papers.arxiv_2310_00350.kClusterPersistentBetti_eq_card_active_components`:
  active-component characterization of $\beta_0^{r, s}(G^{(k)})$.
- `Papers.arxiv_2310_00350.kClusterPersistentBetti_le_card_div`,
  `Papers.arxiv_2310_00350.kClusterPersistentBetti_congr_equiv`,
  `Papers.arxiv_2310_00350.kClusterPersistentBetti_sum`,
  `Papers.arxiv_2310_00350.kClusterPersistentBetti_submodular`:
  cardinality bound, isomorphism invariance, disjoint-union additivity, and submodularity.

## Source correspondence

- `main.tex` Section 2 (`sec:prelim`, lines 84–93): `persistentBettiZero`, `filtrationH0Functor`,
  `persistentBetti_filtrationH0Functor_eq_persistentBettiZero`.
- `main.tex` Section 3 (`sec:filt`, lines 118–143): `kClusterPersistentBetti`,
  `kClusterPersistentBetti_eq_card_active_components`, `kClusterPersistentBetti_le_card_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open SimpleGraph NNReal CategoryTheory

universe u v

/-! ### 1. 0-Dimensional Persistent Betti Numbers and Homological Bridge -/

section PersistentBettiZero

variable {V : Type u}

private lemma filtrationSublevelMonoHom_refl (G : SimpleGraph V)
    (τ : V ⊕ Sym2 V → WithTop ℝ≥0) (r : ℝ≥0) :
    filtrationSublevelMonoHom G τ (le_refl r) = Hom.id := by
  ext v
  exact filtrationSublevelMonoHom_apply G τ (le_refl r) v

private lemma filtrationSublevelMonoHom_trans (G : SimpleGraph V)
    (τ : V ⊕ Sym2 V → WithTop ℝ≥0) {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    filtrationSublevelMonoHom G τ (hrs.trans hst) =
      (filtrationSublevelMonoHom G τ hst).comp (filtrationSublevelMonoHom G τ hrs) := by
  ext v
  change (filtrationSublevelMonoHom G τ (hrs.trans hst) v).1 =
    (filtrationSublevelMonoHom G τ hst (filtrationSublevelMonoHom G τ hrs v)).1
  simp only [filtrationSublevelMonoHom_apply]

/-- The 0-dimensional persistent Betti number $\beta_0^{r, s}(\mathcal{G})$ of a graph filtration
`(G, τ)` for `r ≤ s`, defined as the number of connected components of `filtrationSublevel G τ s`
in the image of `filtrationSublevel G τ r`. -/
noncomputable def persistentBettiZero (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0)
    (r s : ℝ≥0) (hrs : r ≤ s) : ℕ :=
  (Set.range (ConnectedComponent.map (filtrationSublevelMonoHom G τ hrs))).ncard

/-- Definitional equality for `persistentBettiZero`. -/
theorem persistentBettiZero_def (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0)
    (r s : ℝ≥0) (hrs : r ≤ s) :
    persistentBettiZero G τ r s hrs =
      (Set.range (ConnectedComponent.map (filtrationSublevelMonoHom G τ hrs))).ncard := by
  rfl

/-- Birth-parameter monotonicity of `persistentBettiZero`: increasing `r` increases
$\beta_0^{r, s}$. -/
theorem persistentBettiZero_mono_left [Finite V] (G : SimpleGraph V)
    (τ : V ⊕ Sym2 V → WithTop ℝ≥0) {r₁ r₂ s : ℝ≥0} (h12 : r₁ ≤ r₂) (h2s : r₂ ≤ s) :
    persistentBettiZero G τ r₁ s (h12.trans h2s) ≤ persistentBettiZero G τ r₂ s h2s := by
  rw [persistentBettiZero_def, persistentBettiZero_def]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨C, rfl⟩
  rw [filtrationSublevelMonoHom_trans G τ h12 h2s, ← ConnectedComponent.map_comp]
  exact ⟨C.map (filtrationSublevelMonoHom G τ h12), rfl⟩

/-- Death-parameter antitonicity of `persistentBettiZero`: increasing `s` decreases
$\beta_0^{r, s}$. -/
theorem persistentBettiZero_mono_right [Finite V] (G : SimpleGraph V)
    (τ : V ⊕ Sym2 V → WithTop ℝ≥0) {r s₁ s₂ : ℝ≥0} (hrs : r ≤ s₁) (h12 : s₁ ≤ s₂) :
    persistentBettiZero G τ r s₂ (hrs.trans h12) ≤ persistentBettiZero G τ r s₁ hrs := by
  rw [persistentBettiZero_def, persistentBettiZero_def]
  have himg :
      Set.range (ConnectedComponent.map (filtrationSublevelMonoHom G τ (hrs.trans h12))) =
        ConnectedComponent.map (filtrationSublevelMonoHom G τ h12) ''
          Set.range (ConnectedComponent.map (filtrationSublevelMonoHom G τ hrs)) := by
    ext C
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    constructor <;> rintro ⟨D, rfl⟩ <;> refine ⟨D, ?_⟩
    · rw [filtrationSublevelMonoHom_trans G τ hrs h12, ← ConnectedComponent.map_comp]
    · rw [filtrationSublevelMonoHom_trans G τ hrs h12, ConnectedComponent.map_comp]
  rw [himg]
  exact Set.ncard_image_le (Set.toFinite _)

/-- Diagonal value of `persistentBettiZero` in terms of `Nat.card`. -/
theorem persistentBettiZero_self_eq_natCard (G : SimpleGraph V)
    (τ : V ⊕ Sym2 V → WithTop ℝ≥0) (r : ℝ≥0) :
    persistentBettiZero G τ r r le_rfl =
      Nat.card (filtrationSublevel G τ r).ConnectedComponent := by
  rw [persistentBettiZero_def, filtrationSublevelMonoHom_refl]
  have hrange : Set.range (ConnectedComponent.map (Hom.id : filtrationSublevel G τ r →g _)) =
      Set.univ := by
    ext C
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨C, ConnectedComponent.map_id C⟩⟩
  rw [hrange, Set.ncard_univ]

/-- Diagonal value of `persistentBettiZero` equals the number of connected components at `r`. -/
theorem persistentBettiZero_self (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0) (r : ℝ≥0)
    [Fintype (filtrationSublevel G τ r).ConnectedComponent] :
    persistentBettiZero G τ r r le_rfl =
      Fintype.card (filtrationSublevel G τ r).ConnectedComponent := by
  rw [persistentBettiZero_def, filtrationSublevelMonoHom_refl]
  have hrange : Set.range (ConnectedComponent.map (Hom.id : filtrationSublevel G τ r →g _)) =
      Set.univ := by
    ext C
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨C, ConnectedComponent.map_id C⟩⟩
  rw [hrange, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- The 0-th homology persistence module functor `ℝ≥0 ⥤ ModuleCat.{u} (ZMod 2)` associated to a
graph filtration `(G, τ)`, sending `t` to the free `ZMod 2`-module on the connected components of
`filtrationSublevel G τ t`. -/
noncomputable def filtrationH0Functor (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0) :
    ℝ≥0 ⥤ ModuleCat.{u} (ZMod 2) where
  obj t := ModuleCat.of (ZMod 2) ((filtrationSublevel G τ t).ConnectedComponent →₀ ZMod 2)
  map {r s} f := ModuleCat.ofHom
    (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
      (ConnectedComponent.map (filtrationSublevelMonoHom G τ (leOfHom f))))
  map_id t := by
    apply ModuleCat.hom_ext
    change Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        (ConnectedComponent.map (filtrationSublevelMonoHom G τ (le_refl t))) = LinearMap.id
    have hfun : ConnectedComponent.map (filtrationSublevelMonoHom G τ (le_refl t)) = id := by
      funext C
      rw [filtrationSublevelMonoHom_refl]
      exact ConnectedComponent.map_id C
    rw [hfun, Finsupp.lmapDomain_id]
  map_comp {r s t} f g := by
    apply ModuleCat.hom_ext
    change Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        (ConnectedComponent.map (filtrationSublevelMonoHom G τ (leOfHom (f ≫ g)))) =
      (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        (ConnectedComponent.map (filtrationSublevelMonoHom G τ (leOfHom g)))).comp
      (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        (ConnectedComponent.map (filtrationSublevelMonoHom G τ (leOfHom f))))
    rw [← Finsupp.lmapDomain_comp]
    congr 1
    funext C
    rw [filtrationSublevelMonoHom_trans G τ (leOfHom f) (leOfHom g)]
    exact (ConnectedComponent.map_comp C _ _).symm

/-- Canonical homological bridge: `CategoryTheory.persistentBetti` of `filtrationH0Functor G τ`
equals `persistentBettiZero G τ`. -/
theorem persistentBetti_filtrationH0Functor_eq_persistentBettiZero [Finite V]
    (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0) {r s : ℝ≥0} (hrs : r ≤ s) :
    CategoryTheory.persistentBetti (filtrationH0Functor G τ) hrs =
      persistentBettiZero G τ r s hrs := by
  let φ := ConnectedComponent.map (filtrationSublevelMonoHom G τ hrs)
  rw [CategoryTheory.persistentBetti_def, CategoryTheory.persistentSubmodule_def,
    persistentBettiZero_def]
  change Module.finrank (ZMod 2) (LinearMap.range (Finsupp.lmapDomain (ZMod 2) (ZMod 2) φ)) =
    (Set.range φ).ncard
  have hrange : LinearMap.range (Finsupp.lmapDomain (ZMod 2) (ZMod 2) φ) =
      Finsupp.supported (ZMod 2) (ZMod 2) (Set.range φ) := by
    rw [LinearMap.range_eq_map, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported,
      Set.image_univ]
  rw [hrange, (Finsupp.supportedEquivFinsupp (Set.range φ)).finrank_eq]
  have : Fintype (Set.range φ) := (Set.toFinite (Set.range φ)).fintype
  rw [Module.finrank_eq_card_basis (Finsupp.basisSingleOne (R := ZMod 2)),
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end PersistentBettiZero

/-! ### 2. Exact $k$-Cluster Persistent Betti Characterization -/

section KClusterPersistentBetti

variable {V : Type u} [Fintype V]

/-- The 0-dimensional persistent Betti number $\beta_0^{r, s}(G^{(k)})$ of the $k$-cluster
filtration of `(G, W)`. -/
noncomputable def kClusterPersistentBetti (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    (r s : ℝ≥0) (hrs : r ≤ s) : ℕ :=
  persistentBettiZero G (kClusterFiltration G W k) r s hrs

/-- Definitional equality for `kClusterPersistentBetti`. -/
theorem kClusterPersistentBetti_def (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    (r s : ℝ≥0) (hrs : r ≤ s) :
    kClusterPersistentBetti G W k r s hrs =
      persistentBettiZero G (kClusterFiltration G W k) r s hrs := by
  rfl

/-- Birth-parameter monotonicity of `kClusterPersistentBetti`. -/
theorem kClusterPersistentBetti_mono_left (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    {r₁ r₂ s : ℝ≥0} (h12 : r₁ ≤ r₂) (h2s : r₂ ≤ s) :
    kClusterPersistentBetti G W k r₁ s (h12.trans h2s) ≤
      kClusterPersistentBetti G W k r₂ s h2s :=
  persistentBettiZero_mono_left G (kClusterFiltration G W k) h12 h2s

/-- Death-parameter antitonicity of `kClusterPersistentBetti`. -/
theorem kClusterPersistentBetti_mono_right (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    {r s₁ s₂ : ℝ≥0} (hrs : r ≤ s₁) (h12 : s₁ ≤ s₂) :
    kClusterPersistentBetti G W k r s₂ (hrs.trans h12) ≤
      kClusterPersistentBetti G W k r s₁ hrs :=
  persistentBettiZero_mono_right G (kClusterFiltration G W k) hrs h12

/-- The set of connected components of `standardSublevel G W s` that contain at least one vertex
whose `standardSublevel G W r`-cluster has cardinality at least `k`. -/
def kClusterActiveComponents (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    (r s : ℝ≥0) : Set (standardSublevel G W s).ConnectedComponent :=
  {C | ∃ v : V, (standardSublevel G W s).connectedComponentMk v = C ∧ k ≤ clusterSize G W r v}

/-- Definitional equality for `kClusterActiveComponents`. -/
theorem kClusterActiveComponents_def (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (r s : ℝ≥0) :
    kClusterActiveComponents G W k r s =
      {C | ∃ v : V, (standardSublevel G W s).connectedComponentMk v = C ∧
        k ≤ clusterSize G W r v} := by
  rfl

/-- Membership characterization for `kClusterActiveComponents`. -/
@[simp]
theorem mem_kClusterActiveComponents_iff {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {k : ℕ}
    {r s : ℝ≥0} {C : (standardSublevel G W s).ConnectedComponent} :
    C ∈ kClusterActiveComponents G W k r s ↔
      ∃ v : V, (standardSublevel G W s).connectedComponentMk v = C ∧ k ≤ clusterSize G W r v := by
  rfl

omit [Fintype V] in
/-- Congruence of active-component cardinalities when two graphs coincide and predicates agree. -/
theorem ncard_activeComponents_congr_graph {H₁ H₂ : SimpleGraph V} (hH : H₁ = H₂)
    {p₁ p₂ : V → Prop} (hp : ∀ v, p₁ v ↔ p₂ v) :
    ({C : H₁.ConnectedComponent | ∃ v : V, H₁.connectedComponentMk v = C ∧ p₁ v}).ncard =
      ({C : H₂.ConnectedComponent | ∃ v : V, H₂.connectedComponentMk v = C ∧ p₂ v}).ncard := by
  subst hH
  congr 1
  ext C
  simp [hp]

/-- Inclusion homomorphism from the $k$-cluster sublevel graph at `s` into `standardSublevel`. -/
private noncomputable def kClusterToStandardHom (G : SimpleGraph V) (W : Sym2 V → ℝ≥0)
    (k : ℕ) (s : ℝ≥0) :
    filtrationSublevel G (kClusterFiltration G W k) s →g standardSublevel G W s where
  toFun := Subtype.val
  map_rel' {u v} huv := by
    rw [filtrationSublevel_adj, kClusterFiltration_inr, kClusterEdgeTime_mk_le_coe_iff] at huv
    exact (standardSublevel_adj G W s u.1 v.1).mpr ⟨huv.1, huv.2.2.2⟩

/-- Lifting a walk in `standardSublevel G W s` starting at an active vertex into the $k$-cluster
sublevel graph at `s`. -/
private lemma lift_walk_kCluster (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (s : ℝ≥0)
    {a b : V} (p : (standardSublevel G W s).Walk a b)
    (ha : kClusterFiltration G W k (.inl a) ≤ s) :
    ∃ hb : kClusterFiltration G W k (.inl b) ≤ s,
      (filtrationSublevel G (kClusterFiltration G W k) s).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact ⟨ha, Reachable.refl _⟩
  | cons hadj p' ih =>
    rename_i x y z
    have hx_sz : k ≤ clusterSize G W s x :=
      (kClusterVertexTime_le_coe_iff G W k x s).mp (by simpa [kClusterFiltration_inl] using ha)
    have hy_sz : k ≤ clusterSize G W s y := by
      rwa [← clusterSize_eq_of_reachable hadj.reachable]
    have hy : kClusterFiltration G W k (.inl y) ≤ s := by
      rw [kClusterFiltration_inl]
      exact (kClusterVertexTime_le_coe_iff G W k y s).mpr hy_sz
    have hxy_adj : (filtrationSublevel G (kClusterFiltration G W k) s).Adj ⟨x, ha⟩ ⟨y, hy⟩ := by
      rw [filtrationSublevel_adj, kClusterFiltration_inr, kClusterEdgeTime_mk_le_coe_iff]
      exact ⟨((standardSublevel_adj G W s x y).mp hadj).1, hx_sz, hy_sz,
        ((standardSublevel_adj G W s x y).mp hadj).2⟩
    obtain ⟨hz, hreach⟩ := ih hy
    exact ⟨hz, hxy_adj.reachable.trans hreach⟩

/-- `ConnectedComponent.map (kClusterToStandardHom G W k s)` is injective. -/
private lemma kClusterToStandardHom_map_injective (G : SimpleGraph V) (W : Sym2 V → ℝ≥0)
    (k : ℕ) (s : ℝ≥0) :
    Function.Injective (ConnectedComponent.map (kClusterToStandardHom G W k s)) := by
  intro C₁ C₂ hEq
  refine ConnectedComponent.ind₂ (fun u v h ↦ ?_) C₁ C₂ hEq
  simp only [ConnectedComponent.map_mk, ConnectedComponent.eq] at h ⊢
  obtain ⟨p⟩ := h
  obtain ⟨_, hreach⟩ := lift_walk_kCluster G W k s p u.2
  exact hreach

/-- **Active-component characterization (set form)**: $\beta_0^{r, s}(G^{(k)})$ equals the number of
connected components of $\mathcal{G}^*_s$ containing a vertex with $N_r(v) \ge k$. -/
theorem kClusterPersistentBetti_eq_ncard_activeComponents (G : SimpleGraph V) (W : Sym2 V → ℝ≥0)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    kClusterPersistentBetti G W k r s hrs = (kClusterActiveComponents G W k r s).ncard := by
  rw [kClusterPersistentBetti_def, persistentBettiZero_def]
  rw [← Set.ncard_image_of_injective _ (kClusterToStandardHom_map_injective G W k s)]
  congr 1
  ext C
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, mem_kClusterActiveComponents_iff]
  constructor
  · rintro ⟨D, rfl⟩
    refine D.ind fun v ↦ ⟨v.1, ?_, ?_⟩
    · rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk]
      change (standardSublevel G W s).connectedComponentMk v.1 =
        (standardSublevel G W s).connectedComponentMk
          (filtrationSublevelMonoHom G (kClusterFiltration G W k) hrs v).1
      rw [filtrationSublevelMonoHom_apply]
    · exact (kClusterVertexTime_le_coe_iff G W k v.1 r).mp
        (by simpa [kClusterFiltration_inl] using v.2)
  · rintro ⟨v, rfl, hk⟩
    have hv : kClusterFiltration G W k (.inl v) ≤ r := by
      rw [kClusterFiltration_inl]
      exact (kClusterVertexTime_le_coe_iff G W k v r).mpr hk
    refine ⟨(filtrationSublevel G (kClusterFiltration G W k) r).connectedComponentMk ⟨v, hv⟩, ?_⟩
    rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk]
    change (standardSublevel G W s).connectedComponentMk
        (filtrationSublevelMonoHom G (kClusterFiltration G W k) hrs ⟨v, hv⟩).1 =
      (standardSublevel G W s).connectedComponentMk v
    rw [filtrationSublevelMonoHom_apply]

/-- **Active-component characterization (Finset form)**: $\beta_0^{r, s}(G^{(k)})$ equals the
cardinality of the filtered `Finset` of active $\mathcal{G}^*_s$-components. -/
theorem kClusterPersistentBetti_eq_card_active_components (G : SimpleGraph V) (W : Sym2 V → ℝ≥0)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s)
    [Fintype (standardSublevel G W s).ConnectedComponent]
    [DecidablePred fun C : (standardSublevel G W s).ConnectedComponent ↦
      ∃ v : V, (standardSublevel G W s).connectedComponentMk v = C ∧ k ≤ clusterSize G W r v] :
    kClusterPersistentBetti G W k r s hrs =
      (Finset.univ.filter fun C : (standardSublevel G W s).ConnectedComponent ↦
        ∃ v : V, (standardSublevel G W s).connectedComponentMk v = C ∧
          k ≤ clusterSize G W r v).card := by
  rw [kClusterPersistentBetti_eq_ncard_activeComponents]
  have hset : kClusterActiveComponents G W k r s =
      ((Finset.univ.filter fun C : (standardSublevel G W s).ConnectedComponent ↦
        ∃ v : V, (standardSublevel G W s).connectedComponentMk v = C ∧
          k ≤ clusterSize G W r v : Finset _) : Set _) := by
    ext C
    simp [mem_kClusterActiveComponents_iff]
  rw [hset, Set.ncard_coe_finset]

/-- Cardinality bound: $k \cdot \beta_0^{r, s}(G^{(k)}) \le |V|$, since distinct active
`s`-components are pairwise disjoint and each has size at least `k`. -/
theorem kClusterPersistentBetti_le_card_div (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    {r s : ℝ≥0} (hrs : r ≤ s) :
    k * kClusterPersistentBetti G W k r s hrs ≤ Fintype.card V := by
  classical
  rw [kClusterPersistentBetti_eq_ncard_activeComponents]
  let A : Finset (standardSublevel G W s).ConnectedComponent :=
    (kClusterActiveComponents G W k r s).toFinset
  have hcard : (kClusterActiveComponents G W k r s).ncard = A.card :=
    Set.ncard_eq_toFinset_card' _
  rw [hcard]
  have hk_le : ∀ C ∈ A, k ≤ C.supp.toFinset.card := by
    intro C hC
    obtain ⟨v, rfl, hkv⟩ := (mem_kClusterActiveComponents_iff.mp (Set.mem_toFinset.mp hC))
    have hsz : clusterSize G W r v ≤ ((standardSublevel G W s).connectedComponentMk v).supp.ncard :=
      by
        rw [← clusterSize_eq_ncard_supp]
        exact clusterSize_mono_time G W hrs v
    rw [← Set.ncard_eq_toFinset_card']
    exact hkv.trans hsz
  have hdisj : Set.PairwiseDisjoint (A : Set (standardSublevel G W s).ConnectedComponent)
      fun C ↦ C.supp.toFinset := by
    intro C₁ _ C₂ _ hne
    exact Set.disjoint_toFinset.mpr
      ((standardSublevel G W s).pairwise_disjoint_supp_connectedComponent hne)
  calc
    k * A.card = ∑ _C ∈ A, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ C ∈ A, C.supp.toFinset.card := Finset.sum_le_sum hk_le
    _ = (A.biUnion fun C ↦ C.supp.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

/-- Trivial upper bound: $\beta_0^{r, s}(G^{(k)}) \le |V|$ for all `k : ℕ`. -/
theorem kClusterPersistentBetti_le_card (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    {r s : ℝ≥0} (hrs : r ≤ s) :
    kClusterPersistentBetti G W k r s hrs ≤ Fintype.card V := by
  classical
  rw [kClusterPersistentBetti_eq_ncard_activeComponents]
  calc
    (kClusterActiveComponents G W k r s).ncard ≤
        (Set.univ : Set (standardSublevel G W s).ConnectedComponent).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Nat.card (standardSublevel G W s).ConnectedComponent := Set.ncard_univ _
    _ ≤ Nat.card V := Nat.card_le_card_of_surjective _ Quot.mk_surjective
    _ = Fintype.card V := Nat.card_eq_fintype_card

/-- Congruence of `kClusterActiveComponents` cardinality under weighted graph isomorphism. -/
theorem ncard_activeComponents_congr_equiv {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {W₁ : Sym2 V₁ → ℝ≥0} {G₂ : SimpleGraph V₂} {W₂ : Sym2 V₂ → ℝ≥0}
    (e : V₁ ≃ V₂) (hG : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (hW : ∀ u v, G₁.Adj u v → W₁ s(u, v) = W₂ s(e u, e v)) (k : ℕ) (r s : ℝ≥0) :
    (kClusterActiveComponents G₁ W₁ k r s).ncard =
      (kClusterActiveComponents G₂ W₂ k r s).ncard := by
  let iso : ∀ t : ℝ≥0, standardSublevel G₁ W₁ t ≃g standardSublevel G₂ W₂ t := fun t ↦
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp only [standardSublevel_adj]
        constructor
        · rintro ⟨hadj2, hw2⟩
          have hadj1 : G₁.Adj u v := (hG u v).mpr hadj2
          exact ⟨hadj1, (hW u v hadj1).symm ▸ hw2⟩
        · rintro ⟨hadj1, hw1⟩
          exact ⟨(hG u v).mp hadj1, hW u v hadj1 ▸ hw1⟩ }
  have hsz : ∀ x : V₁, clusterSize G₁ W₁ r x = clusterSize G₂ W₂ r (e x) := by
    intro x
    rw [clusterSize_eq_ncard_supp, clusterSize_eq_ncard_supp,
      ConnectedComponent.ncard_supp, ConnectedComponent.ncard_supp]
    exact Nat.card_congr (ConnectedComponent.isoEquivSupp (iso r) _)
  let φ := (iso s).connectedComponentEquiv
  have himg : φ '' kClusterActiveComponents G₁ W₁ k r s = kClusterActiveComponents G₂ W₂ k r s := by
    ext C
    simp only [Set.mem_image, mem_kClusterActiveComponents_iff]
    constructor
    · rintro ⟨D, ⟨x, rfl, hkx⟩, rfl⟩
      exact ⟨e x, rfl, hsz x ▸ hkx⟩
    · rintro ⟨y, rfl, hky⟩
      refine ⟨(standardSublevel G₁ W₁ s).connectedComponentMk (e.symm y),
        ⟨e.symm y, rfl, ?_⟩, ?_⟩
      · simpa [hsz (e.symm y)] using hky
      · change (standardSublevel G₂ W₂ s).connectedComponentMk (e (e.symm y)) = _
        simp
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

/-- **Graph-isomorphism invariance**: weighted graph isomorphisms preserve
`kClusterPersistentBetti`. -/
theorem kClusterPersistentBetti_congr_equiv {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {W₁ : Sym2 V₁ → ℝ≥0} {G₂ : SimpleGraph V₂} {W₂ : Sym2 V₂ → ℝ≥0}
    (e : V₁ ≃ V₂) (hG : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (hW : ∀ u v, G₁.Adj u v → W₁ s(u, v) = W₂ s(e u, e v))
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    kClusterPersistentBetti G₁ W₁ k r s hrs = kClusterPersistentBetti G₂ W₂ k r s hrs := by
  rw [kClusterPersistentBetti_eq_ncard_activeComponents,
    kClusterPersistentBetti_eq_ncard_activeComponents]
  exact ncard_activeComponents_congr_equiv e hG hW k r s

private lemma reachable_sum_inl_iff {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (u v : V₁) : (H₁.sum H₂).Reachable (.inl u) (.inl v) ↔ H₁.Reachable u v := by
  constructor
  · rintro ⟨p⟩
    have aux : ∀ {x y : V₁ ⊕ V₂} (q : (H₁.sum H₂).Walk x y) {a b : V₁},
        x = .inl a → y = .inl b → H₁.Reachable a b := by
      intro x y q
      induction q with
      | nil =>
        intro a b ha hb
        subst ha
        exact (Sum.inl.inj hb) ▸ Reachable.refl a
      | cons hadj q' ih =>
        rename_i x₁ x₂ x₃
        intro a b hx₁ hx₃
        subst hx₁
        cases x₂ with
        | inl c => exact ((sum_adj_inl.mp hadj).reachable).trans (ih rfl hx₃)
        | inr c => exact (not_adj_sum_inl_inr a c hadj).elim
    exact aux p rfl rfl
  · intro h
    exact h.map Embedding.sumInl.toHom

private lemma reachable_sum_inr_iff {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (u v : V₂) : (H₁.sum H₂).Reachable (.inr u) (.inr v) ↔ H₂.Reachable u v := by
  constructor
  · rintro ⟨p⟩
    have aux : ∀ {x y : V₁ ⊕ V₂} (q : (H₁.sum H₂).Walk x y) {a b : V₂},
        x = .inr a → y = .inr b → H₂.Reachable a b := by
      intro x y q
      induction q with
      | nil =>
        intro a b ha hb
        subst ha
        exact (Sum.inr.inj hb) ▸ Reachable.refl a
      | cons hadj q' ih =>
        rename_i x₁ x₂ x₃
        intro a b hx₁ hx₃
        subst hx₁
        cases x₂ with
        | inl c => exact (not_adj_sum_inl_inr c a hadj.symm).elim
        | inr c => exact ((sum_adj_inr.mp hadj).reachable).trans (ih rfl hx₃)
    exact aux p rfl rfl
  · intro h
    exact h.map Embedding.sumInr.toHom

/-- **Disjoint-union additivity**: $\beta_0^{r, s}$ is additive on disjoint unions of weighted
graphs. -/
theorem kClusterPersistentBetti_sum {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (W₁ : Sym2 V₁ → ℝ≥0) (G₂ : SimpleGraph V₂) (W₂ : Sym2 V₂ → ℝ≥0)
    (W : Sym2 (V₁ ⊕ V₂) → ℝ≥0)
    (hW₁ : ∀ u v, G₁.Adj u v → W s(.inl u, .inl v) = W₁ s(u, v))
    (hW₂ : ∀ u v, G₂.Adj u v → W s(.inr u, .inr v) = W₂ s(u, v))
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    kClusterPersistentBetti (G₁.sum G₂) W k r s hrs =
      kClusterPersistentBetti G₁ W₁ k r s hrs + kClusterPersistentBetti G₂ W₂ k r s hrs := by
  have hsub : ∀ t : ℝ≥0, standardSublevel (G₁.sum G₂) W t =
      (standardSublevel G₁ W₁ t).sum (standardSublevel G₂ W₂ t) := by
    intro t
    ext x y
    rcases x with u | u <;> rcases y with v | v <;> simp only [standardSublevel_adj, sum_adj]
    · constructor
      · rintro ⟨h, hw⟩; exact ⟨h, hW₁ u v h ▸ hw⟩
      · rintro ⟨h, hw⟩; exact ⟨h, (hW₁ u v h).symm ▸ hw⟩
    · simp
    · simp
    · constructor
      · rintro ⟨h, hw⟩; exact ⟨h, hW₂ u v h ▸ hw⟩
      · rintro ⟨h, hw⟩; exact ⟨h, (hW₂ u v h).symm ▸ hw⟩
  have hsz₁ : ∀ u : V₁, clusterSize (G₁.sum G₂) W r (.inl u) = clusterSize G₁ W₁ r u := by
    intro u
    rw [clusterSize_eq_ncard_supp, clusterSize_eq_ncard_supp, hsub r]
    have himg :
        (((standardSublevel G₁ W₁ r).sum (standardSublevel G₂ W₂ r)).connectedComponentMk
          (.inl u)).supp =
        Sum.inl '' ((standardSublevel G₁ W₁ r).connectedComponentMk u).supp := by
      ext x
      rcases x with v | v
      · simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_sum_inl_iff]
      · simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image,
          reduceCtorEq, and_false, exists_false, iff_false]
        exact fun h ↦ not_reachable_sum_inl_inr u v h.symm
    rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective]
  have hsz₂ : ∀ u : V₂, clusterSize (G₁.sum G₂) W r (.inr u) = clusterSize G₂ W₂ r u := by
    intro u
    rw [clusterSize_eq_ncard_supp, clusterSize_eq_ncard_supp, hsub r]
    have himg :
        (((standardSublevel G₁ W₁ r).sum (standardSublevel G₂ W₂ r)).connectedComponentMk
          (.inr u)).supp =
        Sum.inr '' ((standardSublevel G₂ W₂ r).connectedComponentMk u).supp := by
      ext x
      rcases x with v | v
      · simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image,
          reduceCtorEq, and_false, exists_false, iff_false]
        exact fun h ↦ not_reachable_sum_inl_inr v u h
      · simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_sum_inr_iff]
    rw [himg, Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [kClusterPersistentBetti_eq_ncard_activeComponents,
    kClusterPersistentBetti_eq_ncard_activeComponents,
    kClusterPersistentBetti_eq_ncard_activeComponents]
  let hom₁ : standardSublevel G₁ W₁ s →g standardSublevel (G₁.sum G₂) W s :=
    { toFun := Sum.inl
      map_rel' := fun h ↦ by rw [hsub s]; exact sum_adj_inl.mpr h }
  let hom₂ : standardSublevel G₂ W₂ s →g standardSublevel (G₁.sum G₂) W s :=
    { toFun := Sum.inr
      map_rel' := fun h ↦ by rw [hsub s]; exact sum_adj_inr.mpr h }
  let f₁ := ConnectedComponent.map hom₁
  let f₂ := ConnectedComponent.map hom₂
  have hf₁ : Function.Injective f₁ := by
    refine ConnectedComponent.ind₂ fun u v h ↦ ?_
    simp only [f₁, ConnectedComponent.map_mk, ConnectedComponent.eq, hsub s] at h ⊢
    exact (reachable_sum_inl_iff u v).mp h
  have hf₂ : Function.Injective f₂ := by
    refine ConnectedComponent.ind₂ fun u v h ↦ ?_
    simp only [f₂, ConnectedComponent.map_mk, ConnectedComponent.eq, hsub s] at h ⊢
    exact (reachable_sum_inr_iff u v).mp h
  have hdisj : Disjoint (f₁ '' kClusterActiveComponents G₁ W₁ k r s)
      (f₂ '' kClusterActiveComponents G₂ W₂ k r s) := by
    rw [Set.disjoint_left]
    rintro _ ⟨C₁, _, rfl⟩ ⟨C₂, _, hEq⟩
    refine C₁.ind (fun u h ↦ C₂.ind (fun v h' ↦ ?_) h) hEq
    simp only [f₁, f₂, ConnectedComponent.map_mk, ConnectedComponent.eq, hsub s] at h'
    exact not_reachable_sum_inl_inr u v h'.symm
  have hunion : kClusterActiveComponents (G₁.sum G₂) W k r s =
      (f₁ '' kClusterActiveComponents G₁ W₁ k r s) ∪
        (f₂ '' kClusterActiveComponents G₂ W₂ k r s) := by
    ext C
    simp only [mem_kClusterActiveComponents_iff, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨x, rfl, hkx⟩
      rcases x with u | u
      · exact Or.inl ⟨(standardSublevel G₁ W₁ s).connectedComponentMk u,
          ⟨u, rfl, hsz₁ u ▸ hkx⟩, rfl⟩
      · exact Or.inr ⟨(standardSublevel G₂ W₂ s).connectedComponentMk u,
          ⟨u, rfl, hsz₂ u ▸ hkx⟩, rfl⟩
    · rintro (⟨D, ⟨u, rfl, hku⟩, rfl⟩ | ⟨D, ⟨u, rfl, hku⟩, rfl⟩)
      · exact ⟨.inl u, rfl, (hsz₁ u).symm ▸ hku⟩
      · exact ⟨.inr u, rfl, (hsz₂ u).symm ▸ hku⟩
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ hf₁, Set.ncard_image_of_injective _ hf₂]

/-- Monotonicity of `kClusterActiveComponents` in the birth parameter `r`. -/
theorem activeComponents_mono_left (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    {r₁ r₂ : ℝ≥0} (hr : r₁ ≤ r₂) (s : ℝ≥0) :
    kClusterActiveComponents G W k r₁ s ⊆ kClusterActiveComponents G W k r₂ s := by
  rintro C ⟨v, hv, hk⟩
  exact ⟨v, hv, hk.trans (clusterSize_mono_time G W hr v)⟩

/-- Pushforward of `kClusterActiveComponents` along increasing death parameter `s`. -/
theorem image_activeComponents_ofLE (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    (r : ℝ≥0) {s₁ s₂ : ℝ≥0} (hs : s₁ ≤ s₂) :
    ConnectedComponent.map (Hom.ofLE (standardSublevel_mono G W hs)) ''
      kClusterActiveComponents G W k r s₁ = kClusterActiveComponents G W k r s₂ := by
  ext C
  simp only [Set.mem_image, mem_kClusterActiveComponents_iff]
  constructor
  · rintro ⟨D, ⟨v, rfl, hk⟩, rfl⟩
    exact ⟨v, rfl, hk⟩
  · rintro ⟨v, rfl, hk⟩
    exact ⟨(standardSublevel G W s₁).connectedComponentMk v, ⟨v, rfl, hk⟩, rfl⟩

/-- Birth-parameter monotonicity of active-component cardinalities. -/
theorem ncard_activeComponents_mono_left (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    {r₁ r₂ : ℝ≥0} (hr : r₁ ≤ r₂) (s : ℝ≥0) :
    (kClusterActiveComponents G W k r₁ s).ncard ≤ (kClusterActiveComponents G W k r₂ s).ncard :=
  Set.ncard_le_ncard (activeComponents_mono_left G W k hr s) (Set.toFinite _)

/-- Death-parameter antitonicity of active-component cardinalities. -/
theorem ncard_activeComponents_mono_right (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    (r : ℝ≥0) {s₁ s₂ : ℝ≥0} (hs : s₁ ≤ s₂) :
    (kClusterActiveComponents G W k r s₂).ncard ≤ (kClusterActiveComponents G W k r s₁).ncard := by
  rw [← image_activeComponents_ofLE G W k r hs]
  exact Set.ncard_image_le (Set.toFinite _)

/-- Submodularity of active-component cardinalities (for all `r₁ ≤ r₂` and `s₁ ≤ s₂`). -/
theorem ncard_activeComponents_submodular (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    {r₁ r₂ s₁ s₂ : ℝ≥0} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    (kClusterActiveComponents G W k r₂ s₂).ncard - (kClusterActiveComponents G W k r₁ s₂).ncard ≤
      (kClusterActiveComponents G W k r₂ s₁).ncard -
        (kClusterActiveComponents G W k r₁ s₁).ncard := by
  let φ := ConnectedComponent.map (Hom.ofLE (standardSublevel_mono G W hs))
  rw [← Set.ncard_sdiff (activeComponents_mono_left G W k hr s₂) (Set.toFinite _),
    ← Set.ncard_sdiff (activeComponents_mono_left G W k hr s₁) (Set.toFinite _)]
  have hsub : kClusterActiveComponents G W k r₂ s₂ \ kClusterActiveComponents G W k r₁ s₂ ⊆
      φ '' (kClusterActiveComponents G W k r₂ s₁ \ kClusterActiveComponents G W k r₁ s₁) := by
    intro C ⟨hC₂, hC₁⟩
    rw [← image_activeComponents_ofLE G W k r₂ hs] at hC₂
    obtain ⟨D, hD₂, rfl⟩ := hC₂
    refine ⟨D, ⟨hD₂, fun hD₁ ↦ hC₁ ?_⟩, rfl⟩
    rw [← image_activeComponents_ofLE G W k r₁ hs]
    exact ⟨D, hD₁, rfl⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

/-- **Submodularity of `kClusterPersistentBetti`**: for $r_1 \le r_2 \le s_1 \le s_2$,
$\beta_0^{r_2, s_2} - \beta_0^{r_1, s_2} \le \beta_0^{r_2, s_1} - \beta_0^{r_1, s_1}$. -/
theorem kClusterPersistentBetti_submodular (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ)
    {r₁ r₂ s₁ s₂ : ℝ≥0} (hr : r₁ ≤ r₂) (hmid : r₂ ≤ s₁) (hs : s₁ ≤ s₂) :
    kClusterPersistentBetti G W k r₂ s₂ (hmid.trans hs) -
        kClusterPersistentBetti G W k r₁ s₂ ((hr.trans hmid).trans hs) ≤
      kClusterPersistentBetti G W k r₂ s₁ hmid -
        kClusterPersistentBetti G W k r₁ s₁ (hr.trans hmid) := by
  simp only [kClusterPersistentBetti_eq_ncard_activeComponents]
  exact ncard_activeComponents_submodular G W k hr hs

end KClusterPersistentBetti

end Papers.arxiv_2310_00350
