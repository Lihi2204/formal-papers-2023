module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, Victor Ayala, "Controllability of discrete-time linear systems on solvable Lie
   groups", arXiv:2302.00145, https://arxiv.org/abs/2302.00145. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00145.Defs
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
public import TauCeti.Geometry.Lie.Exponential.Generation
public import TauCeti.Geometry.Lie.Exponential.ProductChart
public import TauCeti.Geometry.Lie.Subgroup.LieGroup

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Sphere.Connected

/-!
# Dynamical Lie Subgroups, Naturality, and Trotter Coset Inclusion

This module formalizes Section 2.1 of Cavalheiro, Santana, Cossich, and Ayala, *Controllability of
discrete-time linear systems on solvable Lie groups* (`arXiv:2302.00145v6`):

* The differential automorphism `lieAut I φ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤` and the connected dynamical Lie
  subgroups `unstableSubgroup` (`G⁺`), `stableSubgroup` (`G⁻`), `centerSubgroup` (`G⁰`),
  `centerUnstableSubgroup` (`G⁺⁰`), and `centerStableSubgroup` (`G⁻⁰`);
* Reversal symmetries (`(φ⁻¹)⁺ = φ⁻`, etc.) and `φ`-invariance of each dynamical subgroup;
* Normality of `G⁺` in `G⁺⁰` and `G⁻` in `G⁻⁰` (`Remark`, item 1, `main.tex:192`), and the
  product decompositions `G⁺⁰ = G⁺ * G⁰` and `G⁻⁰ = G⁻ * G⁰` (`Remark`, item 2, `main.tex:193`);
* Trotter's coset inclusion `exp(X + 𝔫) ⊆ exp(X) * N` (`Lemma lema212`, `main.tex:265-269`);
* Naturality of dynamical subgroups under surjective Lie group homomorphisms
  (`Lemma invdyngroup`, `main.tex:203-217`);
* A concrete counterexample (`torus_catMap_counterexample`) via Arnold's cat map on
  `Circle × Circle` refuting Proposition `compactsubgroup` (`main.tex:241-255`) and its
  `Corollary` (`main.tex:259-261`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter Module.End TensorProduct ContinuousMonoidHom
open scoped ContDiff Manifold Pointwise Topology

/-! ### 1. Connectedness, σ-Compactness, and Dynamical Lie Subgroups -/

section TopologicalHelpers

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private def mulIter {G : Type*} [MulOneClass G] (S : Set G) : ℕ → Set G
  | 0 => {1}
  | n + 1 => (fun p : G × G ↦ p.1 * p.2) '' (mulIter S n ×ˢ S)

private lemma mulIter_one {G : Type*} [MulOneClass G] {S : Set G} (h1 : (1 : G) ∈ S) :
    ∀ n : ℕ, (1 : G) ∈ mulIter S n
  | 0 => rfl
  | n + 1 => ⟨(1, 1), ⟨mulIter_one h1 n, h1⟩, mul_one 1⟩

private lemma mulIter_mul {G : Type*} [Monoid G] {S : Set G}
    {m : ℕ} {x : G} (hx : x ∈ mulIter S m) :
    ∀ {n : ℕ} {y : G}, y ∈ mulIter S n → x * y ∈ mulIter S (m + n)
  | 0, y, hy => by
    have hy1 : y = 1 := hy
    rw [hy1, mul_one]; exact hx
  | _ + 1, _, ⟨⟨y₁, s⟩, ⟨hy₁, hs⟩, rfl⟩ =>
    ⟨(x * y₁, s), ⟨mulIter_mul hx hy₁, hs⟩, mul_assoc x y₁ s⟩

private lemma mulIter_inv {G : Type*} [Group G] {S : Set G} (hinv : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∀ {n : ℕ} {x : G}, x ∈ mulIter S n → x⁻¹ ∈ mulIter S n
  | 0, x, hx => by
    have hx1 : x = 1 := hx
    rw [hx1, inv_one]; rfl
  | n + 1, _, ⟨⟨x₁, s⟩, ⟨hx₁, hs⟩, rfl⟩ => by
    have hs1 : s⁻¹ ∈ mulIter S 1 := ⟨(1, s⁻¹), ⟨rfl, hinv s hs⟩, one_mul s⁻¹⟩
    have hprod := mulIter_mul hs1 (mulIter_inv hinv hx₁)
    rwa [← mul_inv_rev, Nat.add_comm] at hprod

private lemma isCompact_mulIter {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    {S : Set G} (hS : IsCompact S) : ∀ n : ℕ, IsCompact (mulIter S n)
  | 0 => isCompact_singleton
  | n + 1 => ((isCompact_mulIter hS n).prod hS).image continuous_mul

private lemma isConnected_mulIter {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    {S : Set G} (hS : IsConnected S) : ∀ n : ℕ, IsConnected (mulIter S n)
  | 0 => isConnected_singleton
  | n + 1 => ((isConnected_mulIter hS n).prod hS).image _ continuous_mul.continuousOn

/-- Every connected locally compact topological group is `σ`-compact. -/
theorem sigmaCompactSpace_of_connected_locallyCompact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [ConnectedSpace G] :
    SigmaCompactSpace G := by
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let V : Set G := K₀ ∪ K₀⁻¹
  have hV_comp : IsCompact V := hK₀_comp.union hK₀_comp.inv
  have hV_nhds : V ∈ 𝓝 (1 : G) := Filter.mem_of_superset hK₀_nhds Set.subset_union_left
  have hV_inv : ∀ v ∈ V, v⁻¹ ∈ V := by
    intro v hv; rcases hv with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl (by simpa using h)
  let U_sub : Subgroup G :=
    { carrier := ⋃ n : ℕ, mulIter V n
      one_mem' := Set.mem_iUnion.mpr ⟨0, rfl⟩
      mul_mem' := by
        intro x y hx hy
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨m + n, mulIter_mul hm hn⟩
      inv_mem' := by
        intro x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨n, mulIter_inv hV_inv hn⟩ }
  have htop : U_sub = ⊤ :=
    (Subgroup.closure_eq U_sub).symm.trans
      (Subgroup.closure_eq_top_of_mem_nhds_one (Filter.mem_of_superset hV_nhds fun v hv ↦
        Set.mem_iUnion.mpr ⟨1, (1, v), ⟨rfl, hv⟩, one_mul v⟩))
  refine SigmaCompactSpace.of_countable (Set.range (mulIter V)) (Set.countable_range _)
    (Set.forall_mem_range.mpr (isCompact_mulIter hV_comp)) ?_
  rw [Set.sUnion_range]
  ext g
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hg : g ∈ U_sub := by rw [htop]; trivial
  exact Set.mem_iUnion.mp hg

/-- The subgroup generated by `lieExp '' W` for a linear subspace `W ≤ 𝔤` is connected. -/
theorem isConnected_closure_image_lieExp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] (W : Submodule ℝ (LeftInvariantDerivation I G)) :
    IsConnected
      (Subgroup.closure (lieExp (I := I) '' (W : Set (LeftInvariantDerivation I G))) :
        Set G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let S : Set G := lieExp (I := I) '' (W : Set (LeftInvariantDerivation I G))
  have himg_conn : IsConnected S :=
    (W.convex.isConnected ⟨0, W.zero_mem⟩).image _
      (contMDiff_lieExp (I := I) (G := G)).continuous.continuousOn
  have h1_S : (1 : G) ∈ S := ⟨0, W.zero_mem, lieExp_zero⟩
  have hS_symm : ∀ x ∈ S, x⁻¹ ∈ S := by
    rintro _ ⟨X, hX, rfl⟩; exact ⟨-X, W.neg_mem hX, lieExp_neg X⟩
  have hN_eq : (Subgroup.closure S : Set G) = ⋃ n : ℕ, mulIter S n := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · induction hx using Subgroup.closure_induction with
      | mem s hs => exact Set.mem_iUnion.mpr ⟨1, (1, s), ⟨rfl, hs⟩, one_mul s⟩
      | one => exact Set.mem_iUnion.mpr ⟨0, rfl⟩
      | mul _ _ _ _ ihx ihy =>
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ihx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ihy
        exact Set.mem_iUnion.mpr ⟨m + n, mulIter_mul hm hn⟩
      | inv _ _ ihx =>
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ihx
        exact Set.mem_iUnion.mpr ⟨n, mulIter_inv hS_symm hn⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      clear hx
      induction n generalizing x with
      | zero => rw [show x = 1 from hn]; exact (Subgroup.closure S).one_mem
      | succ n ihn =>
        obtain ⟨⟨x₁, s⟩, ⟨hx₁, hs⟩, rfl⟩ := hn
        exact (Subgroup.closure S).mul_mem (ihn _ hx₁) (Subgroup.subset_closure hs)
  change IsConnected (Subgroup.closure S : Set G)
  rw [hN_eq]
  refine ⟨⟨1, Set.mem_iUnion.mpr ⟨0, rfl⟩⟩, ?_⟩
  exact isPreconnected_iUnion
    ⟨1, Set.mem_iInter.mpr (mulIter_one h1_S)⟩
    fun n ↦ (isConnected_mulIter himg_conn n).isPreconnected

end TopologicalHelpers

section DynamicalSubgroups

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private lemma finiteDimensional_leftInvariantDerivation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  Module.Finite.equiv
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := I) (G := G)).toLinearEquiv.symm

/-- View a continuous multiplicative equivalence as a continuous monoid homomorphism. -/
def continuousMulEquivToHom {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (φ : G ≃ₜ* H) : G →ₜ* H where
  toMonoidHom := φ.toMonoidHom
  continuous_toFun := φ.continuous

@[simp]
theorem continuousMulEquivToHom_apply {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (φ : G ≃ₜ* H) (g : G) :
    continuousMulEquivToHom φ g = φ g := by
  simp only [continuousMulEquivToHom]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G]

/-- The Lie algebra automorphism `d(φ)_1 : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤` induced by a continuous group automorphism
`φ : G ≃ₜ* G`. -/
noncomputable def lieAut (φ : G ≃ₜ* G) :
    LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I G where
  toFun := (continuousMulEquivToHom φ).lieMap (I := I) (I' := I)
  invFun := (continuousMulEquivToHom φ.symm).lieMap (I := I) (I' := I)
  left_inv X := by
    have hcomp := ContinuousMonoidHom.lieMap_comp (I := I) (I' := I) (I'' := I)
      (continuousMulEquivToHom φ) (continuousMulEquivToHom φ.symm)
    have hid : (continuousMulEquivToHom φ.symm).comp (continuousMulEquivToHom φ) =
        ContinuousMonoidHom.id G := by
      ext g; exact φ.symm_apply_apply g
    rw [← LieHom.comp_apply, ← hcomp, hid, ContinuousMonoidHom.lieMap_id]
    rfl
  right_inv X := by
    have hcomp := ContinuousMonoidHom.lieMap_comp (I := I) (I' := I) (I'' := I)
      (continuousMulEquivToHom φ.symm) (continuousMulEquivToHom φ)
    have hid : (continuousMulEquivToHom φ).comp (continuousMulEquivToHom φ.symm) =
        ContinuousMonoidHom.id G := by
      ext g; exact φ.apply_symm_apply g
    rw [← LieHom.comp_apply, ← hcomp, hid, ContinuousMonoidHom.lieMap_id]
    rfl
  map_add' := map_add _
  map_smul' := map_smul _
  map_lie' {x y} := LieHom.map_lie _ x y

omit [T2Space G] in
@[simp]
theorem lieAut_apply (φ : G ≃ₜ* G) (X : LeftInvariantDerivation I G) :
    lieAut I φ X = (continuousMulEquivToHom φ).lieMap (I := I) (I' := I) X := by
  simp only [lieAut]
  rfl

omit [T2Space G] in
@[simp]
theorem lieAut_symm (φ : G ≃ₜ* G) :
    (lieAut I φ).symm = lieAut I φ.symm := by
  ext X : 1
  simp only [lieAut]
  rfl

theorem map_lieExp_lieAut (φ : G ≃ₜ* G) (X : LeftInvariantDerivation I G) :
    φ (lieExp (I := I) X) = lieExp (I := I) (lieAut I φ X) := by
  rw [lieAut_apply]
  exact (continuousMulEquivToHom φ).map_lieExp (I := I) (I' := I) X

/-- The differential `d(f₀)_1 : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤` of a linear control system's drift automorphism. -/
noncomputable def LinearControlSystem.lieAut [I.Boundaryless] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) :
    LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I G :=
  _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀

/-- The **unstable subgroup** `G⁺` (`main.tex:183`). -/
noncomputable def unstableSubgroup (φ : G ≃ₜ* G) : Subgroup G :=
  Subgroup.closure
    (lieExp (I := I) ''
      ((lieAut I φ).unstableSubalgebra : Set (LeftInvariantDerivation I G)))

/-- The **stable subgroup** `G⁻` (`main.tex:183`). -/
noncomputable def stableSubgroup (φ : G ≃ₜ* G) : Subgroup G :=
  Subgroup.closure
    (lieExp (I := I) ''
      ((lieAut I φ).stableSubalgebra : Set (LeftInvariantDerivation I G)))

/-- The **center subgroup** `G⁰` (`main.tex:183`). -/
noncomputable def centerSubgroup (φ : G ≃ₜ* G) : Subgroup G :=
  Subgroup.closure
    (lieExp (I := I) ''
      ((lieAut I φ).centerSubalgebra : Set (LeftInvariantDerivation I G)))

/-- The **center-unstable subgroup** `G⁺⁰ = G⁺ ⊔ G⁰` (`main.tex:183, 193`). -/
noncomputable def centerUnstableSubgroup (φ : G ≃ₜ* G) : Subgroup G :=
  unstableSubgroup I φ ⊔ centerSubgroup I φ

/-- The **center-stable subgroup** `G⁻⁰ = G⁻ ⊔ G⁰` (`main.tex:183, 193`). -/
noncomputable def centerStableSubgroup (φ : G ≃ₜ* G) : Subgroup G :=
  stableSubgroup I φ ⊔ centerSubgroup I φ

theorem unstableSubgroup_def (φ : G ≃ₜ* G) :
    unstableSubgroup I φ =
      Subgroup.closure
        (lieExp (I := I) ''
          ((lieAut I φ).unstableSubalgebra : Set (LeftInvariantDerivation I G))) := by
  simp only [unstableSubgroup]

theorem stableSubgroup_def (φ : G ≃ₜ* G) :
    stableSubgroup I φ =
      Subgroup.closure
        (lieExp (I := I) ''
          ((lieAut I φ).stableSubalgebra : Set (LeftInvariantDerivation I G))) := by
  simp only [stableSubgroup]

theorem centerSubgroup_def (φ : G ≃ₜ* G) :
    centerSubgroup I φ =
      Subgroup.closure
        (lieExp (I := I) ''
          ((lieAut I φ).centerSubalgebra : Set (LeftInvariantDerivation I G))) := by
  simp only [centerSubgroup]

theorem centerUnstableSubgroup_def (φ : G ≃ₜ* G) :
    centerUnstableSubgroup I φ = unstableSubgroup I φ ⊔ centerSubgroup I φ := by
  simp only [centerUnstableSubgroup]

theorem centerStableSubgroup_def (φ : G ≃ₜ* G) :
    centerStableSubgroup I φ = stableSubgroup I φ ⊔ centerSubgroup I φ := by
  simp only [centerStableSubgroup]

@[simp]
theorem unstableSubgroup_symm (φ : G ≃ₜ* G) :
    unstableSubgroup I φ.symm = stableSubgroup I φ := by
  rw [unstableSubgroup, stableSubgroup, ← lieAut_symm, LieEquiv.unstableSubalgebra_symm]

@[simp]
theorem stableSubgroup_symm (φ : G ≃ₜ* G) :
    stableSubgroup I φ.symm = unstableSubgroup I φ := by
  rw [stableSubgroup, unstableSubgroup, ← lieAut_symm, LieEquiv.stableSubalgebra_symm]

@[simp]
theorem centerSubgroup_symm (φ : G ≃ₜ* G) :
    centerSubgroup I φ.symm = centerSubgroup I φ := by
  rw [centerSubgroup, centerSubgroup, ← lieAut_symm, LieEquiv.centerSubalgebra_symm]

@[simp]
theorem centerUnstableSubgroup_symm (φ : G ≃ₜ* G) :
    centerUnstableSubgroup I φ.symm = centerStableSubgroup I φ := by
  simp only [centerUnstableSubgroup, centerStableSubgroup, unstableSubgroup_symm,
    centerSubgroup_symm]

@[simp]
theorem centerStableSubgroup_symm (φ : G ≃ₜ* G) :
    centerStableSubgroup I φ.symm = centerUnstableSubgroup I φ := by
  simp only [centerUnstableSubgroup, centerStableSubgroup, stableSubgroup_symm,
    centerSubgroup_symm]

private theorem map_closure_lieExp_self (φ : G ≃ₜ* G)
    (S : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    (hS : S.map (lieAut I φ).toLieHom = S) :
    (Subgroup.closure (lieExp (I := I) '' (S : Set (LeftInvariantDerivation I G)))).map
        φ.toMonoidHom =
      Subgroup.closure (lieExp (I := I) '' (S : Set (LeftInvariantDerivation I G))) := by
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨lieAut I φ X, ?_, (map_lieExp_lieAut I φ X).symm⟩
    have hmem : lieAut I φ X ∈ S.map (lieAut I φ).toLieHom := by
      rw [LieSubalgebra.mem_map]
      exact ⟨X, hX, rfl⟩
    rwa [hS] at hmem
  · rintro ⟨X, hX, rfl⟩
    have hmem : X ∈ S.map (lieAut I φ).toLieHom := by rwa [hS]
    rw [LieSubalgebra.mem_map] at hmem
    obtain ⟨Y, hY, rfl⟩ := hmem
    exact ⟨lieExp Y, ⟨Y, hY, rfl⟩, map_lieExp_lieAut I φ Y⟩

theorem map_unstableSubgroup_self (φ : G ≃ₜ* G) :
    (unstableSubgroup I φ).map φ.toMonoidHom = unstableSubgroup I φ := by
  have := finiteDimensional_leftInvariantDerivation I (G := G)
  exact map_closure_lieExp_self I φ _
    ((lieAut I φ).map_unstableSubalgebra_eq (lieAut I φ) (lieAut I φ).toLieHom
      (lieAut I φ).surjective fun _ ↦ rfl)

theorem map_stableSubgroup_self (φ : G ≃ₜ* G) :
    (stableSubgroup I φ).map φ.toMonoidHom = stableSubgroup I φ := by
  have := finiteDimensional_leftInvariantDerivation I (G := G)
  exact map_closure_lieExp_self I φ _
    ((lieAut I φ).map_stableSubalgebra_eq (lieAut I φ) (lieAut I φ).toLieHom
      (lieAut I φ).surjective fun _ ↦ rfl)

theorem map_centerSubgroup_self (φ : G ≃ₜ* G) :
    (centerSubgroup I φ).map φ.toMonoidHom = centerSubgroup I φ := by
  have := finiteDimensional_leftInvariantDerivation I (G := G)
  exact map_closure_lieExp_self I φ _
    ((lieAut I φ).map_centerSubalgebra_eq (lieAut I φ) (lieAut I φ).toLieHom
      (lieAut I φ).surjective fun _ ↦ rfl)

theorem map_centerUnstableSubgroup_self (φ : G ≃ₜ* G) :
    (centerUnstableSubgroup I φ).map φ.toMonoidHom = centerUnstableSubgroup I φ := by
  simp only [centerUnstableSubgroup, Subgroup.map_sup, map_unstableSubgroup_self,
    map_centerSubgroup_self]

theorem map_centerStableSubgroup_self (φ : G ≃ₜ* G) :
    (centerStableSubgroup I φ).map φ.toMonoidHom = centerStableSubgroup I φ := by
  simp only [centerStableSubgroup, Subgroup.map_sup, map_stableSubgroup_self,
    map_centerSubgroup_self]

section AdjointInvariance

open NormedSpace

/-- Conjugation by `lieExp Y` preserves `W` whenever `ad Y` preserves `W`. -/
private theorem conj_lieExp_mem_of_ad_mem {W : Submodule ℝ (LeftInvariantDerivation I G)}
    {Y X : LeftInvariantDerivation I G} (hY : ∀ Z ∈ W, ⁅Y, Z⁆ ∈ W) (hX : X ∈ W) :
    TauCeti.Lie.Ad (I := I) (lieExp (I := I) Y) X ∈ W := by
  have := finiteDimensional_leftInvariantDerivation I (G := G)
  have : CompleteSpace (LeftInvariantDerivation I G) := FiniteDimensional.completeSpace ℝ _
  let adLin : LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I G :=
    LieAlgebra.ad ℝ (LeftInvariantDerivation I G) Y
  let adY : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
    adLin.toContinuousLinearMap
  have hpow : ∀ k : ℕ, ((adY ^ k) X) ∈ W := by
    intro k
    induction k with
    | zero => simpa using hX
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hY _ ih
  rw [LeftInvariantDerivation.Ad_lieExp_apply (I := I) Y X]
  change NormedSpace.exp adY X ∈ W
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hs : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • adY ^ n) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) adY).of_norm
  have hrange : Tendsto (Finset.range : ℕ → Finset ℕ) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun s ↦
      ⟨s.sup id + 1, fun n hn k hk ↦
        Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hk)
          (Nat.lt_of_succ_le hn))⟩
  have hlimOp : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ • adY ^ k)
      atTop (𝓝 (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • adY ^ n)) :=
    hs.hasSum.comp hrange
  have hlim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ • adY ^ k) X)
      atTop (𝓝 ((∑' n : ℕ, (n.factorial : ℝ)⁻¹ • adY ^ n) X)) :=
    ((ContinuousLinearMap.apply ℝ (LeftInvariantDerivation I G) X).continuous.tendsto _).comp hlimOp
  have hclosed : IsClosed (W : Set (LeftInvariantDerivation I G)) :=
    Submodule.isClosed_of_finiteDimensional W
  refine hclosed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  rw [sum_apply]
  refine Submodule.sum_mem W fun k _ ↦ ?_
  rw [smul_apply]
  exact W.smul_mem _ (hpow k)

end AdjointInvariance

private theorem conj_centerSubgroup_unstableSubgroup (φ : G ≃ₜ* G) :
    ∀ c ∈ centerSubgroup I φ, ∀ a ∈ unstableSubgroup I φ,
      c * a * c⁻¹ ∈ unstableSubgroup I φ ∧ c⁻¹ * a * c ∈ unstableSubgroup I φ := by
  have hgen : ∀ (Y : LeftInvariantDerivation I G), Y ∈ (lieAut I φ).centerSubalgebra →
      ∀ a ∈ unstableSubgroup I φ,
        lieExp (I := I) Y * a * (lieExp (I := I) Y)⁻¹ ∈ unstableSubgroup I φ := by
    intro Y hY a ha
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨X, hX, rfl⟩ := hx
      rw [TauCeti.Lie.conj_lieExp (I := I)]
      refine Subgroup.subset_closure ⟨TauCeti.Lie.Ad (I := I) (lieExp (I := I) Y) X, ?_, rfl⟩
      refine conj_lieExp_mem_of_ad_mem I (fun Z hZ ↦
        (lieAut I φ).lie_mem_unstable_of_mem_centerUnstable ?_ hZ) hX
      rw [LieEquiv.centerUnstableSubalgebra_def]
      rw [LieEquiv.centerSubalgebra_def] at hY
      have hle :
          (⨆ α : {α : ℂ // ‖α‖ = 1},
            Module.End.maxGenEigenspace (lieAut I φ).complexifiedMap.toLieHom.toLinearMap α.1) ≤
          ⨆ α : {α : ℂ // 1 ≤ ‖α‖},
            Module.End.maxGenEigenspace (lieAut I φ).complexifiedMap.toLieHom.toLinearMap α.1 :=
        iSup_le fun α ↦ le_iSup_of_le ⟨α.1, le_of_eq α.2.symm⟩ le_rfl
      exact hle hY
    | one => simp
    | mul x y _ _ ihx ihy =>
      have hmul : lieExp (I := I) Y * (x * y) * (lieExp (I := I) Y)⁻¹ =
          (lieExp (I := I) Y * x * (lieExp (I := I) Y)⁻¹) *
            (lieExp (I := I) Y * y * (lieExp (I := I) Y)⁻¹) := by group
      rw [hmul]; exact (unstableSubgroup I φ).mul_mem ihx ihy
    | inv x _ ihx =>
      have hinv : lieExp (I := I) Y * x⁻¹ * (lieExp (I := I) Y)⁻¹ =
          (lieExp (I := I) Y * x * (lieExp (I := I) Y)⁻¹)⁻¹ := by group
      rw [hinv]; exact (unstableSubgroup I φ).inv_mem ihx
  intro c hc
  induction hc using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨Y, hY, rfl⟩ := hg
    intro a ha
    refine ⟨hgen Y hY a ha, ?_⟩
    have hneg := hgen (-Y) ((lieAut I φ).centerSubalgebra.neg_mem hY) a ha
    rwa [lieExp_neg, inv_inv] at hneg
  | one => intro a ha; simpa using ha
  | mul c₁ c₂ _ _ ih1 ih2 =>
    intro a ha
    refine ⟨?_, ?_⟩
    · have hmul : (c₁ * c₂) * a * (c₁ * c₂)⁻¹ = c₁ * (c₂ * a * c₂⁻¹) * c₁⁻¹ := by group
      rw [hmul]; exact (ih1 _ (ih2 a ha).1).1
    · have hmul : (c₁ * c₂)⁻¹ * a * (c₁ * c₂) = c₂⁻¹ * (c₁⁻¹ * a * c₁) * c₂ := by group
      rw [hmul]; exact (ih2 _ (ih1 a ha).2).2
  | inv c _ ih =>
    intro a ha
    refine ⟨?_, ?_⟩
    · have hinv : c⁻¹ * a * (c⁻¹)⁻¹ = c⁻¹ * a * c := by group
      rw [hinv]; exact (ih a ha).2
    · have hinv : (c⁻¹)⁻¹ * a * c⁻¹ = c * a * c⁻¹ := by group
      rw [hinv]; exact (ih a ha).1

/-- `Remark`, items 1–2 (`main.tex:192-193`): `G⁺⁰ = G⁺ G⁰`. -/
theorem centerUnstableSubgroup_eq_mul (φ : G ≃ₜ* G) :
    (centerUnstableSubgroup I φ : Set G) =
      (unstableSubgroup I φ : Set G) * (centerSubgroup I φ : Set G) := by
  have hnorm := conj_centerSubgroup_unstableSubgroup I φ
  ext g
  simp only [SetLike.mem_coe, Set.mem_mul]
  refine ⟨fun hg ↦ ?_, ?_⟩
  · let P : Subgroup G :=
      { carrier := {x : G | ∃ a ∈ unstableSubgroup I φ, ∃ c ∈ centerSubgroup I φ, x = a * c}
        one_mem' := ⟨1, (unstableSubgroup I φ).one_mem, 1, (centerSubgroup I φ).one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, c₁, hc₁, rfl⟩ ⟨a₂, ha₂, c₂, hc₂, rfl⟩
          refine ⟨a₁ * (c₁ * a₂ * c₁⁻¹),
            (unstableSubgroup I φ).mul_mem ha₁ (hnorm c₁ hc₁ a₂ ha₂).1,
            c₁ * c₂, (centerSubgroup I φ).mul_mem hc₁ hc₂, by group⟩
        inv_mem' := by
          rintro _ ⟨a, ha, c, hc, rfl⟩
          refine ⟨c⁻¹ * a⁻¹ * c,
            (hnorm c hc a⁻¹ ((unstableSubgroup I φ).inv_mem ha)).2,
            c⁻¹, (centerSubgroup I φ).inv_mem hc, by group⟩ }
    have hle : centerUnstableSubgroup I φ ≤ P := by
      rw [centerUnstableSubgroup_def]
      refine sup_le (fun a ha ↦ ⟨a, ha, 1, (centerSubgroup I φ).one_mem, by simp⟩)
        (fun c hc ↦ ⟨1, (unstableSubgroup I φ).one_mem, c, hc, by simp⟩)
    obtain ⟨a, ha, c, hc, rfl⟩ := hle hg
    exact ⟨a, ha, c, hc, rfl⟩
  · rintro ⟨a, ha, c, hc, rfl⟩
    rw [centerUnstableSubgroup_def]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hc)

/-- `Remark`, items 1–2 (`main.tex:192-193`): `G⁻⁰ = G⁻ G⁰`. -/
theorem centerStableSubgroup_eq_mul (φ : G ≃ₜ* G) :
    (centerStableSubgroup I φ : Set G) =
      (stableSubgroup I φ : Set G) * (centerSubgroup I φ : Set G) := by
  have h := centerUnstableSubgroup_eq_mul I φ.symm
  simpa only [centerUnstableSubgroup_symm, unstableSubgroup_symm, centerSubgroup_symm] using h

/-- `Remark`, item 1 (`main.tex:192`): `G⁺` is a normal subgroup of `G⁺⁰`. -/
theorem normal_unstableSubgroup_of_centerUnstableSubgroup (φ : G ≃ₜ* G) :
    ((unstableSubgroup I φ).subgroupOf (centerUnstableSubgroup I φ)).Normal := by
  constructor
  intro u hu g
  have hg_mul : (g : G) ∈ (unstableSubgroup I φ : Set G) * (centerSubgroup I φ : Set G) := by
    rw [← centerUnstableSubgroup_eq_mul I φ]
    exact g.2
  obtain ⟨a, ha, c, hc, hfac⟩ := hg_mul
  rw [Subgroup.mem_subgroupOf] at hu ⊢
  change (g : G) * (u : G) * (g : G)⁻¹ ∈ unstableSubgroup I φ
  rw [← hfac]
  have hid : (a * c) * (u : G) * (a * c)⁻¹ = a * (c * (u : G) * c⁻¹) * a⁻¹ := by group
  rw [hid]
  exact (unstableSubgroup I φ).mul_mem ((unstableSubgroup I φ).mul_mem ha
    ((conj_centerSubgroup_unstableSubgroup I φ c hc u hu).1)) ((unstableSubgroup I φ).inv_mem ha)

/-- `Remark`, item 1 (`main.tex:192`): `G⁻` is a normal subgroup of `G⁻⁰`. -/
theorem normal_stableSubgroup_of_centerStableSubgroup (φ : G ≃ₜ* G) :
    ((stableSubgroup I φ).subgroupOf (centerStableSubgroup I φ)).Normal := by
  have h := normal_unstableSubgroup_of_centerUnstableSubgroup I φ.symm
  constructor
  intro u hu g
  rw [Subgroup.mem_subgroupOf] at hu ⊢
  change (g : G) * (u : G) * (g : G)⁻¹ ∈ stableSubgroup I φ
  have hg' : (g : G) ∈ centerUnstableSubgroup I φ.symm := by
    rw [centerUnstableSubgroup_symm]; exact g.2
  have hu' : (u : G) ∈ unstableSubgroup I φ.symm := by
    rw [unstableSubgroup_symm]; exact hu
  have hu'' : (u : G) ∈ centerUnstableSubgroup I φ.symm := by
    rw [centerUnstableSubgroup_symm]; exact u.2
  have hres := h.conj_mem ⟨u, hu''⟩ hu' ⟨g, hg'⟩
  rw [Subgroup.mem_subgroupOf, unstableSubgroup_symm] at hres
  exact hres

/-- `Remark`, item 2 (`main.tex:193`): `G⁺⁰ = G⁰ G⁺`. -/
theorem centerUnstableSubgroup_eq_mul_comm (φ : G ≃ₜ* G) :
    (centerUnstableSubgroup I φ : Set G) =
      (centerSubgroup I φ : Set G) * (unstableSubgroup I φ : Set G) := by
  ext g
  simp only [SetLike.mem_coe, Set.mem_mul]
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have hginv : g⁻¹ ∈ (unstableSubgroup I φ : Set G) * (centerSubgroup I φ : Set G) := by
      rw [← centerUnstableSubgroup_eq_mul I φ]
      exact (centerUnstableSubgroup I φ).inv_mem hg
    obtain ⟨a, ha, c, hc, hfac⟩ := hginv
    refine ⟨c⁻¹, (centerSubgroup I φ).inv_mem hc, a⁻¹, (unstableSubgroup I φ).inv_mem ha, ?_⟩
    rw [← inv_inv g, ← hfac, mul_inv_rev]
  · rintro ⟨c, hc, a, ha, rfl⟩
    rw [centerUnstableSubgroup_def]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hc) (Subgroup.mem_sup_left ha)

/-- `Remark`, item 2 (`main.tex:193`): `G⁻⁰ = G⁰ G⁻`. -/
theorem centerStableSubgroup_eq_mul_comm (φ : G ≃ₜ* G) :
    (centerStableSubgroup I φ : Set G) =
      (centerSubgroup I φ : Set G) * (stableSubgroup I φ : Set G) := by
  have h := centerUnstableSubgroup_eq_mul_comm I φ.symm
  simpa only [centerUnstableSubgroup_symm, unstableSubgroup_symm, centerSubgroup_symm] using h

/-- `Lemma lema212` (`main.tex:265-269`): for any closed normal subgroup `N` of `G` and
`Y ∈ lieSubalgebraOfSubgroup N`, `lieExp (X + Y) ∈ lieExp X * N`. -/
theorem lieExp_add_mem_leftCoset (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    (X : LeftInvariantDerivation I G) {Y : LeftInvariantDerivation I G}
    (hY : Y ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) N) :
    lieExp (I := I) (X + Y) ∈ (lieExp (I := I) X) • (N : Set G) := by
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hπ_cont : Continuous π := continuous_quot_mk
  have hT2_quot : T2Space (G ⧸ N) := by
    have htop : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    have : ContinuousMul G := htop.toContinuousMul
    rw [t2_iff_isClosed_diagonal]
    have hpre : ((fun p : G × G ↦ (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) ⁻¹'
        Set.diagonal (G ⧸ N)) = {p : G × G | p.1⁻¹ * p.2 ∈ N} := by
      ext ⟨a, b⟩
      simp [QuotientGroup.eq]
    have hquot : Topology.IsQuotientMap
        (fun p : G × G ↦ (QuotientGroup.mk p.1, QuotientGroup.mk p.2) :
          G × G → (G ⧸ N) × (G ⧸ N)) :=
      (QuotientGroup.isOpenMap_coe.prodMap QuotientGroup.isOpenMap_coe).isQuotientMap
        (continuous_quot_mk.prodMap continuous_quot_mk)
        (QuotientGroup.mk_surjective.prodMap QuotientGroup.mk_surjective)
    rw [← hquot.isClosed_preimage, hpre]
    exact hN.preimage (continuous_fst.inv.mul continuous_snd)
  have htrotter := tendsto_lieExp_smul_mul_lieExp_smul_pow (I := I) (G := G) X Y 1
  simp only [one_smul, one_div] at htrotter
  have hlim1 : Tendsto
      (fun n : ℕ ↦ π ((lieExp (I := I) ((n : ℝ)⁻¹ • X) * lieExp (I := I) ((n : ℝ)⁻¹ • Y)) ^ n))
      atTop (nhds (π (lieExp (I := I) (X + Y)))) :=
    (hπ_cont.tendsto _).comp htrotter
  have hlim2 : Tendsto
      (fun n : ℕ ↦ π ((lieExp (I := I) ((n : ℝ)⁻¹ • X) * lieExp (I := I) ((n : ℝ)⁻¹ • Y)) ^ n))
      atTop (nhds (π (lieExp (I := I) X))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hYn : π (lieExp (I := I) ((n : ℝ)⁻¹ • Y)) = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact TauCeti.Lie.lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hN hY (n : ℝ)⁻¹
    rw [map_pow, map_mul, hYn, mul_one, ← map_pow, lieExp_inv_natCast_smul_pow (I := I) X hn]
  have heq : π (lieExp (I := I) (X + Y)) = π (lieExp (I := I) X) :=
    tendsto_nhds_unique hlim1 hlim2
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at heq
  exact ⟨(lieExp (I := I) X)⁻¹ * lieExp (I := I) (X + Y),
    by simpa [mul_inv_rev] using N.inv_mem heq, by simp⟩

/-! ### 2. Naturality of Dynamical Subgroups (`Lemma invdyngroup`, `main.tex:203-217`) -/

section Naturality

variable [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
  {K : Type*} [TopologicalSpace K] [ChartedSpace H' K] [Group K]
  [LieGroup I' ∞ K] [T2Space K]

omit [T2Space G] [I.Boundaryless] in
private theorem isRegularPoint_mulLeft (a x : G) :
    TauCeti.IsRegularPoint I I (fun z : G ↦ a * z) x := by
  have hcomp_id : (fun z : G ↦ a⁻¹ * z) ∘ (fun z : G ↦ a * z) = _root_.id := by
    funext z; simp
  have h1 : MDifferentiableAt I I (fun z : G ↦ a⁻¹ * z) (a * x) :=
    ((contMDiff_const.mul contMDiff_id : ContMDiff I I ∞ (fun z : G ↦ a⁻¹ * z)).mdifferentiable
      (by simp)).mdifferentiableAt
  have h2 : MDifferentiableAt I I (fun z : G ↦ a * z) x :=
    ((contMDiff_const.mul contMDiff_id : ContMDiff I I ∞ (fun z : G ↦ a * z)).mdifferentiable
      (by simp)).mdifferentiableAt
  have hinj : Function.Injective (mfderiv I I (fun z : G ↦ a * z) x) := by
    intro v₁ v₂ hv
    have hchain₁ := mfderiv_comp_apply_of_eq x h1 h2 rfl v₁
    have hchain₂ := mfderiv_comp_apply_of_eq x h1 h2 rfl v₂
    rw [← Function.comp_apply (f := fun z ↦ a⁻¹ * z) (g := fun z ↦ a * z), hcomp_id, mfderiv_id,
      ContinuousLinearMap.id_apply] at hchain₁ hchain₂
    rw [hchain₁, hchain₂, hv]
  rw [TauCeti.isRegularPoint_iff]
  let fLin : TangentSpace I x →ₗ[ℝ] TangentSpace I (a * x) :=
    (mfderiv I I (fun z : G ↦ a * z) x).toLinearMap
  have hrange : LinearMap.range fLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [LinearMap.finrank_range_of_inj hinj]
      simp [TangentSpace]
      rfl)
  exact LinearMap.range_eq_top.mp hrange

omit [I'.Boundaryless] in
/-- Every surjective continuous homomorphism `π : G →ₜ* K` between Lie groups induces a
surjective Lie algebra homomorphism `d(π)_1 : 𝔤 →ₗ⁅ℝ⁆ 𝔨`
(`Lemma invdyngroup`, `main.tex:203-217`). -/
theorem surjective_lieMap_of_surjective [ConnectedSpace G]
    (π : G →ₜ* K) (hπ : Function.Surjective π) :
    Function.Surjective (π.lieMap (I := I) (I' := I')) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have : SigmaCompactSpace G := sigmaCompactSpace_of_connected_locallyCompact
  have : SecondCountableTopology H := I.toHomeomorph.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  let φ : ContMDiffMonoidMorphism I I' ∞ G K := π.toContMDiffMonoidMorphism I I'
  have hcont : ContMDiff I I' ∞ φ := by
    have hc : Continuous (φ : G → K) := by
      simpa [φ, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism] using π.continuous
    exact TauCeti.Lie.contMDiff_of_continuous_monoidHom φ hc
  have hdense : Dense {y : K | TauCeti.IsRegularValue I I' φ y} :=
    hcont.dense_isRegularValue (by simp)
  obtain ⟨y, hy⟩ := hdense.nonempty
  obtain ⟨g, hgx⟩ := hπ y
  have hgx' : φ g = y := by
    simpa [φ, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism] using hgx
  have hreg_g : TauCeti.IsRegularPoint I I' φ g := hy.isRegularPoint hgx'
  have hreg_1 : TauCeti.IsRegularPoint I I' φ 1 := by
    have hreg_g1 : TauCeti.IsRegularPoint I I' φ (g * 1) := by
      simpa only [mul_one] using hreg_g
    have h1 : TauCeti.IsRegularPoint I I' (φ ∘ fun z : G ↦ g * z) 1 :=
      hreg_g1.comp (isRegularPoint_mulLeft I g (1 : G))
    have hreg_left : TauCeti.IsRegularPoint I' I' (fun w : K ↦ (φ g)⁻¹ * w)
        ((φ ∘ fun z : G ↦ g * z) 1) := by
      simpa only [Function.comp_apply, mul_one] using isRegularPoint_mulLeft I' (φ g)⁻¹ (φ g)
    have h2 : TauCeti.IsRegularPoint I I'
        ((fun w : K ↦ (φ g)⁻¹ * w) ∘ (φ ∘ fun z : G ↦ g * z)) 1 :=
      hreg_left.comp h1
    have heq : ((fun w : K ↦ (φ g)⁻¹ * w) ∘ (φ ∘ fun z : G ↦ g * z)) = φ := by
      funext z; simp [map_mul]
    rwa [heq] at h2
  rw [TauCeti.isRegularPoint_iff] at hreg_1
  intro Y
  let eG := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
  let eK := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I') (G := K)
  obtain ⟨v, hv⟩ := hreg_1 (eK Y)
  let vE : E := v
  refine ⟨eG.symm vE, eK.injective ?_⟩
  rw [ContinuousMonoidHom.lieMap_def]
  have hcomm :
      eK ((_root_.lieMap (π.toContMDiffMonoidMorphism I I')) (eG.symm vE)) =
        (mfderiv I I' φ 1) (eG (eG.symm vE)) :=
    _root_.leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap φ (eG.symm vE)
  exact hcomm.trans (by rw [eG.apply_symm_apply]; exact hv)

omit [I.Boundaryless] [I'.Boundaryless] in
private theorem map_closure_lieExp_of_map_subalgebra
    (π : G →ₜ* K)
    (S₁ : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    (S₂ : LieSubalgebra ℝ (LeftInvariantDerivation I' K))
    (hS : S₁.map (π.lieMap (I := I) (I' := I')) = S₂) :
    (Subgroup.closure (lieExp (I := I) '' (S₁ : Set (LeftInvariantDerivation I G)))).map
        π.toMonoidHom =
      Subgroup.closure (lieExp (I := I') '' (S₂ : Set (LeftInvariantDerivation I' K))) := by
  rw [MonoidHom.map_closure]
  congr 1
  ext k
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    have hπexp : π (lieExp (I := I) X) = lieExp (I := I') (π.lieMap (I := I) (I' := I') X) :=
      π.map_lieExp (I := I) (I' := I') X
    refine ⟨π.lieMap (I := I) (I' := I') X, ?_, hπexp.symm⟩
    rw [← hS, LieSubalgebra.mem_map]
    exact ⟨X, hX, rfl⟩
  · rintro ⟨Y, hY, rfl⟩
    rw [← hS, LieSubalgebra.mem_map] at hY
    obtain ⟨X, hX, rfl⟩ := hY
    have hπexp : π (lieExp (I := I) X) = lieExp (I := I') (π.lieMap (I := I) (I' := I') X) :=
      π.map_lieExp (I := I) (I' := I') X
    exact ⟨lieExp X, ⟨X, hX, rfl⟩, hπexp⟩

omit [T2Space G] [I.Boundaryless] [I'.Boundaryless] [T2Space K] in
private theorem lieMap_intertwine (φ₁ : G ≃ₜ* G) (φ₂ : K ≃ₜ* K) (π : G →ₜ* K)
    (hcomm : ∀ g : G, π (φ₁ g) = φ₂ (π g)) (X : LeftInvariantDerivation I G) :
    π.lieMap (I := I) (I' := I') (lieAut I φ₁ X) =
      lieAut I' φ₂ (π.lieMap (I := I) (I' := I') X) := by
  have h1 := ContinuousMonoidHom.lieMap_comp (I := I) (I' := I) (I'' := I')
    (continuousMulEquivToHom φ₁) π
  have h2 := ContinuousMonoidHom.lieMap_comp (I := I) (I' := I') (I'' := I')
    π (continuousMulEquivToHom φ₂)
  have heq : π.comp (continuousMulEquivToHom φ₁) = (continuousMulEquivToHom φ₂).comp π := by
    ext g; exact hcomm g
  have h1' := congrArg (fun f ↦ f X) h1
  have h2' := congrArg (fun f ↦ f X) h2
  rw [heq] at h1'
  exact h1'.symm.trans h2'

omit [I'.Boundaryless] in
/-- `Lemma invdyngroup` (`main.tex:203-217`), unstable subgroup: `π(G⁺) = K⁺`. -/
theorem map_unstableSubgroup_eq [ConnectedSpace G]
    (φ₁ : G ≃ₜ* G) (φ₂ : K ≃ₜ* K) (π : G →ₜ* K)
    (hπ : Function.Surjective π) (hcomm : ∀ g : G, π (φ₁ g) = φ₂ (π g)) :
    (unstableSubgroup I φ₁).map π.toMonoidHom = unstableSubgroup I' φ₂ := by
  have := finiteDimensional_leftInvariantDerivation I (G := G)
  have := finiteDimensional_leftInvariantDerivation I' (G := K)
  exact map_closure_lieExp_of_map_subalgebra I I' π _ _
    ((lieAut I φ₁).map_unstableSubalgebra_eq (lieAut I' φ₂)
      (π.lieMap (I := I) (I' := I')) (surjective_lieMap_of_surjective I I' π hπ)
      (lieMap_intertwine I I' φ₁ φ₂ π hcomm))

omit [I'.Boundaryless] in
/-- `Lemma invdyngroup` (`main.tex:203-217`), stable subgroup: `π(G⁻) = K⁻`. -/
theorem map_stableSubgroup_eq [ConnectedSpace G]
    (φ₁ : G ≃ₜ* G) (φ₂ : K ≃ₜ* K) (π : G →ₜ* K)
    (hπ : Function.Surjective π) (hcomm : ∀ g : G, π (φ₁ g) = φ₂ (π g)) :
    (stableSubgroup I φ₁).map π.toMonoidHom = stableSubgroup I' φ₂ := by
  have := finiteDimensional_leftInvariantDerivation I (G := G)
  have := finiteDimensional_leftInvariantDerivation I' (G := K)
  exact map_closure_lieExp_of_map_subalgebra I I' π _ _
    ((lieAut I φ₁).map_stableSubalgebra_eq (lieAut I' φ₂)
      (π.lieMap (I := I) (I' := I')) (surjective_lieMap_of_surjective I I' π hπ)
      (lieMap_intertwine I I' φ₁ φ₂ π hcomm))

omit [I'.Boundaryless] in
/-- `Lemma invdyngroup` (`main.tex:203-217`), center subgroup: `π(G⁰) = K⁰`. -/
theorem map_centerSubgroup_eq [ConnectedSpace G]
    (φ₁ : G ≃ₜ* G) (φ₂ : K ≃ₜ* K) (π : G →ₜ* K)
    (hπ : Function.Surjective π) (hcomm : ∀ g : G, π (φ₁ g) = φ₂ (π g)) :
    (centerSubgroup I φ₁).map π.toMonoidHom = centerSubgroup I' φ₂ := by
  have := finiteDimensional_leftInvariantDerivation I (G := G)
  have := finiteDimensional_leftInvariantDerivation I' (G := K)
  exact map_closure_lieExp_of_map_subalgebra I I' π _ _
    ((lieAut I φ₁).map_centerSubalgebra_eq (lieAut I' φ₂)
      (π.lieMap (I := I) (I' := I')) (surjective_lieMap_of_surjective I I' π hπ)
      (lieMap_intertwine I I' φ₁ φ₂ π hcomm))

omit [I'.Boundaryless] in
/-- `Lemma invdyngroup` (`main.tex:203-217`), center-unstable subgroup: `π(G⁺⁰) = K⁺⁰`. -/
theorem map_centerUnstableSubgroup_eq [ConnectedSpace G]
    (φ₁ : G ≃ₜ* G) (φ₂ : K ≃ₜ* K) (π : G →ₜ* K)
    (hπ : Function.Surjective π) (hcomm : ∀ g : G, π (φ₁ g) = φ₂ (π g)) :
    (centerUnstableSubgroup I φ₁).map π.toMonoidHom = centerUnstableSubgroup I' φ₂ := by
  simp only [centerUnstableSubgroup, Subgroup.map_sup,
    map_unstableSubgroup_eq I I' φ₁ φ₂ π hπ hcomm,
    map_centerSubgroup_eq I I' φ₁ φ₂ π hπ hcomm]

omit [I'.Boundaryless] in
/-- `Lemma invdyngroup` (`main.tex:203-217`), center-stable subgroup: `π(G⁻⁰) = K⁻⁰`. -/
theorem map_centerStableSubgroup_eq [ConnectedSpace G]
    (φ₁ : G ≃ₜ* G) (φ₂ : K ≃ₜ* K) (π : G →ₜ* K)
    (hπ : Function.Surjective π) (hcomm : ∀ g : G, π (φ₁ g) = φ₂ (π g)) :
    (centerStableSubgroup I φ₁).map π.toMonoidHom = centerStableSubgroup I' φ₂ := by
  simp only [centerStableSubgroup, Subgroup.map_sup,
    map_stableSubgroup_eq I I' φ₁ φ₂ π hπ hcomm,
    map_centerSubgroup_eq I I' φ₁ φ₂ π hπ hcomm]

end Naturality

end DynamicalSubgroups

/-! ### 3. Counterexample to Proposition `compactsubgroup` (`main.tex:241-261`) -/

section TorusCounterexample

open scoped ContDiff Manifold

/-- Arnold's cat map `(z₁, z₂) ↦ (z₁ ^ 2 * z₂, z₁ * z₂)` on the compact connected abelian Lie
group `Circle × Circle` (counterexample for Proposition `compactsubgroup` and its
Corollary, `main.tex:241-261`): its differential has unstable eigenvalue `(3 + √5) / 2 > 1`, so
`𝔤⁺ ≠ 0` and `𝔤⁺` is not contained in `𝔤⁰`. -/
noncomputable def torusCatMap : Circle × Circle ≃ₜ* Circle × Circle where
  toFun p := (p.1 ^ 2 * p.2, p.1 * p.2)
  invFun q := (q.1 * q.2⁻¹, q.1⁻¹ * q.2 ^ 2)
  left_inv p := by
    apply Prod.ext
    · dsimp only
      calc p.1 ^ 2 * p.2 * (p.1 * p.2)⁻¹
          = (p.1 * p.1⁻¹) * (p.2 * p.2⁻¹) * p.1 := by rw [sq, mul_inv_rev]; ac_rfl
        _ = p.1 := by simp
    · dsimp only
      calc (p.1 ^ 2 * p.2)⁻¹ * (p.1 * p.2) ^ 2
          = (p.1⁻¹ * p.1) * (p.1⁻¹ * p.1) * (p.2⁻¹ * p.2) * p.2 := by
              rw [sq, sq, mul_inv_rev, mul_inv_rev]; ac_rfl
        _ = p.2 := by simp
  right_inv q := by
    apply Prod.ext
    · dsimp only
      calc (q.1 * q.2⁻¹) ^ 2 * (q.1⁻¹ * q.2 ^ 2)
          = (q.1 * q.1⁻¹) * (q.2⁻¹ * q.2) * (q.2⁻¹ * q.2) * q.1 := by rw [sq, sq]; ac_rfl
        _ = q.1 := by simp
    · dsimp only
      calc q.1 * q.2⁻¹ * (q.1⁻¹ * q.2 ^ 2)
          = (q.1 * q.1⁻¹) * (q.2⁻¹ * q.2) * q.2 := by rw [sq]; ac_rfl
        _ = q.2 := by simp
  map_mul' p q := by
    apply Prod.ext
    · dsimp only [Prod.fst_mul, Prod.snd_mul]
      rw [mul_pow]; ac_rfl
    · dsimp only [Prod.fst_mul, Prod.snd_mul]
      ac_rfl
  continuous_toFun :=
    ((continuous_fst.pow 2).mul continuous_snd).prodMk (continuous_fst.mul continuous_snd)
  continuous_invFun :=
    (continuous_fst.mul continuous_snd.inv).prodMk
      (continuous_fst.inv.mul (continuous_snd.pow 2))

private noncomputable abbrev torusI₂ := (𝓡 1).prod (𝓡 1)

private noncomputable abbrev torusξ :
    LeftInvariantDerivation torusI₂ (Circle × Circle) ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation torusI₂ (Circle × Circle) :=
  lieAut torusI₂ torusCatMap

private noncomputable abbrev torusE₁ : LeftInvariantDerivation torusI₂ (Circle × Circle) :=
  TauCeti.Lie.prodLieEquiv.symm (circleExpGenerator, 0)

private noncomputable abbrev torusE₂ : LeftInvariantDerivation torusI₂ (Circle × Circle) :=
  TauCeti.Lie.prodLieEquiv.symm (0, circleExpGenerator)

private theorem torusCatMap_basis_action :
    torusξ torusE₁ = (2 : ℝ) • torusE₁ + torusE₂ ∧ torusξ torusE₂ = torusE₁ + torusE₂ := by
  have he₁_exp : ∀ t : ℝ, lieExp (I := torusI₂) (t • torusE₁) = (Circle.exp t, 1) := fun t ↦ by
    apply Prod.ext
    · have h1 := _root_.map_lieExp
        (ContMDiffMonoidMorphism.fst (I := 𝓡 1) (I' := 𝓡 1) (G := Circle) (G' := Circle))
        (t • torusE₁)
      simp only [ContMDiffMonoidMorphism.coe_fst, map_smul, torusE₁,
        TauCeti.Lie.lieMap_fst_prodLieEquiv_symm, lieExp_circleExpGenerator] at h1
      exact h1
    · have h2 := _root_.map_lieExp
        (ContMDiffMonoidMorphism.snd (I := 𝓡 1) (I' := 𝓡 1) (G := Circle) (G' := Circle))
        (t • torusE₁)
      simp only [ContMDiffMonoidMorphism.coe_snd, map_smul, torusE₁,
        TauCeti.Lie.lieMap_snd_prodLieEquiv_symm, smul_zero, lieExp_zero] at h2
      exact h2
  have he₂_exp : ∀ t : ℝ, lieExp (I := torusI₂) (t • torusE₂) = (1, Circle.exp t) := fun t ↦ by
    apply Prod.ext
    · have h1 := _root_.map_lieExp
        (ContMDiffMonoidMorphism.fst (I := 𝓡 1) (I' := 𝓡 1) (G := Circle) (G' := Circle))
        (t • torusE₂)
      simp only [ContMDiffMonoidMorphism.coe_fst, map_smul, torusE₂,
        TauCeti.Lie.lieMap_fst_prodLieEquiv_symm, smul_zero, lieExp_zero] at h1
      exact h1
    · have h2 := _root_.map_lieExp
        (ContMDiffMonoidMorphism.snd (I := 𝓡 1) (I' := 𝓡 1) (G := Circle) (G' := Circle))
        (t • torusE₂)
      simp only [ContMDiffMonoidMorphism.coe_snd, map_smul, torusE₂,
        TauCeti.Lie.lieMap_snd_prodLieEquiv_symm, lieExp_circleExpGenerator] at h2
      exact h2
  refine ⟨?_, ?_⟩
  · apply oneParameterSubgroupEquiv.injective; ext x : 1
    simp only [oneParameterSubgroupEquiv_apply]
    rw [← ofAdd_toAdd x, oneParameterSubgroup_apply, oneParameterSubgroup_apply]
    have hcomm : ∀ t : ℝ,
        Commute (lieExp (I := torusI₂) (t • (Multiplicative.toAdd x • (2 : ℝ) • torusE₁)))
          (lieExp (I := torusI₂) (t • (Multiplicative.toAdd x • torusE₂))) := fun _ ↦
      Commute.all _ _
    have hlhs : lieExp (I := torusI₂) (Multiplicative.toAdd x • torusξ torusE₁) =
        torusCatMap (lieExp (I := torusI₂) (Multiplicative.toAdd x • torusE₁)) := by
      rw [← map_smul, ← map_lieExp_lieAut torusI₂ torusCatMap]
    rw [hlhs, he₁_exp, smul_add, lieExp_add_of_commute (I := torusI₂) hcomm,
      ← mul_smul, he₁_exp, he₂_exp]
    apply Prod.ext <;> simp [torusCatMap, sq, Circle.exp_add, mul_two]
  · apply oneParameterSubgroupEquiv.injective; ext x : 1
    simp only [oneParameterSubgroupEquiv_apply]
    rw [← ofAdd_toAdd x, oneParameterSubgroup_apply, oneParameterSubgroup_apply]
    have hcomm : ∀ t : ℝ,
        Commute (lieExp (I := torusI₂) (t • (Multiplicative.toAdd x • torusE₁)))
          (lieExp (I := torusI₂) (t • (Multiplicative.toAdd x • torusE₂))) := fun _ ↦
      Commute.all _ _
    have hlhs : lieExp (I := torusI₂) (Multiplicative.toAdd x • torusξ torusE₂) =
        torusCatMap (lieExp (I := torusI₂) (Multiplicative.toAdd x • torusE₂)) := by
      rw [← map_smul, ← map_lieExp_lieAut torusI₂ torusCatMap]
    rw [hlhs, he₂_exp, smul_add, lieExp_add_of_commute (I := torusI₂) hcomm, he₁_exp, he₂_exp]
    apply Prod.ext <;> simp [torusCatMap]

private noncomputable abbrev torusLam : ℝ := (3 + Real.sqrt 5) / 2

private noncomputable abbrev torusX : LeftInvariantDerivation torusI₂ (Circle × Circle) :=
  ((1 + Real.sqrt 5) / 2) • torusE₁ + torusE₂

private theorem torusCatMap_eigenvector :
    1 < torusLam ∧ torusX ≠ 0 ∧ torusξ torusX = torusLam • torusX := by
  have ⟨hξ_e₁, hξ_e₂⟩ := torusCatMap_basis_action
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlam_alg : torusLam * ((1 + Real.sqrt 5) / 2) = 2 * ((1 + Real.sqrt 5) / 2) + 1 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp only [torusLam]; nlinarith
  refine ⟨by dsimp only [torusLam]; linarith, ?_, ?_⟩
  · intro h0
    have hsnd := congrArg (fun D ↦ (TauCeti.Lie.prodLieEquiv D).2) h0
    simp [torusX, torusE₁, torusE₂, TauCeti.Lie.lieMap_snd_prodLieEquiv_symm,
      circleExpGenerator_ne_zero] at hsnd
  · dsimp only [torusX]; rw [map_add, map_smul, hξ_e₁, hξ_e₂]
    conv_rhs =>
      rw [smul_add, smul_smul, hlam_alg, show torusLam = (1 + Real.sqrt 5) / 2 + 1 by
        dsimp only [torusLam]; ring]
    module

private theorem circleProd_connectedSpace : ConnectedSpace (Circle × Circle) := by
  have hdimC : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by rw [Complex.finrank_real_complex]⟩
  have hconn_circle : ConnectedSpace Circle :=
    isConnected_iff_connectedSpace.mp
      (TauCeti.isConnected_sphere_of_one_le (E := ℂ) (n := 1) le_rfl)
  exact inferInstance

theorem torus_catMap_counterexample :
    CompactSpace (Circle × Circle) ∧ ConnectedSpace (Circle × Circle) ∧
      IsMulCommutative (Circle × Circle) ∧
      (lieAut ((𝓡 1).prod (𝓡 1)) torusCatMap).unstableSubalgebra ≠ ⊥ ∧
      ¬ ((lieAut ((𝓡 1).prod (𝓡 1)) torusCatMap).unstableSubalgebra ≤
        (lieAut ((𝓡 1).prod (𝓡 1)) torusCatMap).centerSubalgebra) := by
  have ⟨hlam_gt, hX_ne, hξ_X⟩ := torusCatMap_eigenvector
  have hnorm_lam : ‖(torusLam : ℂ)‖ = torusLam := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hX_unst : torusX ∈ torusξ.unstableSubalgebra := by
    rw [LieEquiv.unstableSubalgebra_def]
    refine Submodule.mem_iSup_of_mem ⟨(torusLam : ℂ), by rw [hnorm_lam]; exact hlam_gt⟩ ?_
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    have htmul : (1 : ℂ) ⊗ₜ[ℝ] (torusLam • torusX) =
        (torusLam : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] torusX) := by
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul]
      rfl
    simp only [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom, LieEquiv.complexifiedMap_tmul,
      hξ_X, htmul, sub_self]
  have hconn : ConnectedSpace (Circle × Circle) := circleProd_connectedSpace
  refine ⟨inferInstance, hconn, inferInstance, ?_, ?_⟩
  · intro hbot
    rw [hbot, LieSubalgebra.mem_bot] at hX_unst
    exact hX_ne hX_unst
  · intro hle
    have hX_cent : torusX ∈ torusξ.centerSubalgebra := hle hX_unst
    have hdisj : Disjoint torusξ.unstableSubalgebra.toSubmodule
        torusξ.centerSubalgebra.toSubmodule := by
      rw [Submodule.disjoint_def]
      intro y hyu hyc
      rw [LieSubalgebra.mem_toSubmodule, LieEquiv.unstableSubalgebra_def] at hyu
      rw [LieSubalgebra.mem_toSubmodule, LieEquiv.centerSubalgebra_def] at hyc
      let f : Module.End ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation torusI₂ (Circle × Circle)) :=
        ((LieEquiv.complexifiedMap torusξ :
          ℂ ⊗[ℝ] LeftInvariantDerivation torusI₂ (Circle × Circle) →ₗ⁅ℂ⁆
          ℂ ⊗[ℝ] LeftInvariantDerivation torusI₂ (Circle × Circle)) :
          Module.End ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation torusI₂ (Circle × Circle)))
      have hindep := Module.End.independent_maxGenEigenspace f
      have hd : Disjoint (⨆ (α : {α : ℂ // 1 < ‖α‖}), maxGenEigenspace f α.1)
          (⨆ (α : {α : ℂ // ‖α‖ = 1}), maxGenEigenspace f α.1) := by
        rw [show (⨆ (α : {α : ℂ // 1 < ‖α‖}), maxGenEigenspace f α.1) =
            ⨆ α ∈ {α : ℂ | 1 < ‖α‖}, maxGenEigenspace f α by simp [iSup_subtype],
          show (⨆ (α : {α : ℂ // ‖α‖ = 1}), maxGenEigenspace f α.1) =
            ⨆ α ∈ {α : ℂ | ‖α‖ = 1}, maxGenEigenspace f α by simp [iSup_subtype]]
        refine hindep.disjoint_biSup_biSup ?_
        rw [Set.disjoint_left]
        intro α h1 h2
        rw [Set.mem_ofPred_eq] at h1 h2
        linarith
      have hmem : (1 : ℂ) ⊗ₜ[ℝ] y ∈ (⨆ (α : {α : ℂ // 1 < ‖α‖}), maxGenEigenspace f α.1) ⊓
          (⨆ (α : {α : ℂ // ‖α‖ = 1}), maxGenEigenspace f α.1) := ⟨hyu, hyc⟩
      rw [hd.eq_bot, Submodule.mem_bot] at hmem
      have hr :=
        congrArg (TauCeti.realPart (LeftInvariantDerivation torusI₂ (Circle × Circle))) hmem
      simpa only [TauCeti.realPart_one_tmul, map_zero] using hr
    have h0 : torusX ∈ torusξ.unstableSubalgebra.toSubmodule ⊓
        torusξ.centerSubalgebra.toSubmodule := ⟨hX_unst, hX_cent⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at h0
    exact hX_ne h0

private theorem torusCatMap_centerSubalgebra_eq_bot :
    (lieAut ((𝓡 1).prod (𝓡 1)) torusCatMap).centerSubalgebra = ⊥ := by
  have ⟨hξ_e₁, hξ_e₂⟩ := torusCatMap_basis_action
  have hchar : ∀ Z : LeftInvariantDerivation torusI₂ (Circle × Circle),
      torusξ (torusξ Z) - (3 : ℝ) • torusξ Z + Z = 0 := by
    have h1 : torusξ (torusξ torusE₁) - (3 : ℝ) • torusξ torusE₁ + torusE₁ = 0 := by
      rw [hξ_e₁, map_add, map_smul, hξ_e₁, hξ_e₂]; module
    have h2 : torusξ (torusξ torusE₂) - (3 : ℝ) • torusξ torusE₂ + torusE₂ = 0 := by
      rw [hξ_e₂, map_add, hξ_e₁, hξ_e₂]; module
    have hspan : ∀ Z : LeftInvariantDerivation torusI₂ (Circle × Circle),
        ∃ a b : ℝ, Z = a • torusE₁ + b • torusE₂ := by
      intro Z
      let p := TauCeti.Lie.prodLieEquiv Z
      have hdim1 : Module.finrank ℝ (LeftInvariantDerivation (𝓡 1) Circle) = 1 := by
        rw [(leftInvariantDerivationLinearIsometryEquivModelVectorSpace
          (I := 𝓡 1) (G := Circle)).toLinearEquiv.finrank_eq]
        exact finrank_euclideanSpace_fin
      obtain ⟨a, ha⟩ :=
        (finrank_eq_one_iff_of_ne_zero' circleExpGenerator circleExpGenerator_ne_zero).mp
          hdim1 p.1
      obtain ⟨b, hb⟩ :=
        (finrank_eq_one_iff_of_ne_zero' circleExpGenerator circleExpGenerator_ne_zero).mp
          hdim1 p.2
      refine ⟨a, b, TauCeti.Lie.prodLieEquiv.injective (Prod.ext ?_ ?_)⟩
      · simp [p, torusE₁, torusE₂, ha]
      · simp [p, torusE₁, torusE₂, hb]
    intro Z; obtain ⟨a, b, rfl⟩ := hspan Z
    have hlin : torusξ (torusξ (a • torusE₁ + b • torusE₂)) -
        (3 : ℝ) • torusξ (a • torusE₁ + b • torusE₂) + (a • torusE₁ + b • torusE₂) =
        a • (torusξ (torusξ torusE₁) - (3 : ℝ) • torusξ torusE₁ + torusE₁) +
          b • (torusξ (torusξ torusE₂) - (3 : ℝ) • torusξ torusE₂ + torusE₂) := by
      simp only [map_add, map_smul]; module
    rw [hlin, h1, h2, smul_zero, smul_zero, add_zero]
  let f : Module.End ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation torusI₂ (Circle × Circle)) :=
    ((LieEquiv.complexifiedMap torusξ :
      ℂ ⊗[ℝ] LeftInvariantDerivation torusI₂ (Circle × Circle) →ₗ⁅ℂ⁆
      ℂ ⊗[ℝ] LeftInvariantDerivation torusI₂ (Circle × Circle)) :
      Module.End ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation torusI₂ (Circle × Circle)))
  have hf_poly : ∀ v : ℂ ⊗[ℝ] LeftInvariantDerivation torusI₂ (Circle × Circle),
      f (f v) - (3 : ℂ) • f v + v = 0 := by
    intro v; induction v using TensorProduct.inductionOn with
    | tmul c Z =>
      have h1 : f (f (c ⊗ₜ[ℝ] Z)) - (3 : ℂ) • f (c ⊗ₜ[ℝ] Z) + c ⊗ₜ[ℝ] Z =
          c ⊗ₜ[ℝ] (torusξ (torusξ Z) - (3 : ℝ) • torusξ Z + Z) := by
        simp only [f, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
          LieEquiv.complexifiedMap_tmul]
        have h3 : (3 : ℂ) • (c ⊗ₜ[ℝ] torusξ Z) = c ⊗ₜ[ℝ] ((3 : ℝ) • torusξ Z) := by
          simp only [show (3 : ℂ) = 1 + 1 + 1 by norm_num, show (3 : ℝ) = 1 + 1 + 1 by norm_num,
            add_smul, one_smul, TensorProduct.tmul_add]
        rw [h3, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_add]
      rw [h1, hchar Z, TensorProduct.tmul_zero]
    | add x y ihx ihy =>
      rw [map_add, map_add, smul_add]
      calc (f (f x) + f (f y)) - ((3 : ℂ) • f x + (3 : ℂ) • f y) + (x + y)
          = (f (f x) - (3 : ℂ) • f x + x) + (f (f y) - (3 : ℂ) • f y + y) := by abel
        _ = 0 + 0 := by rw [ihx, ihy]
        _ = 0 := add_zero 0
  rw [eq_bot_iff]; intro Z hZ
  rw [LieEquiv.centerSubalgebra_def] at hZ
  let Vℂ := ℂ ⊗[ℝ] LeftInvariantDerivation torusI₂ (Circle × Circle)
  let fV : Module.End ℂ Vℂ := f
  have hsup : (⨆ α : {α : ℂ // ‖α‖ = 1}, maxGenEigenspace fV α.1) = ⊥ := by
    rw [iSup_eq_bot]; rintro ⟨α, hα⟩; rw [eq_bot_iff]; intro v hv
    rw [Module.End.mem_maxGenEigenspace] at hv; obtain ⟨k, hk⟩ := hv
    have hinj : Function.Injective (fV - algebraMap ℂ (Module.End ℂ Vℂ) α) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro w hw
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply,
        sub_eq_zero] at hw
      have hw0 := hf_poly w
      rw [show f = fV from rfl, hw, map_smul, hw, smul_smul, ← pow_two] at hw0
      have hcomb : (α ^ 2 - 3 * α + 1) • w = 0 := by
        calc (α ^ 2 - 3 * α + 1) • w
            = α ^ 2 • w - (3 : ℂ) • (α • w) + w := by module
          _ = 0 := hw0
      have hroot : α ^ 2 - 3 * α + 1 ≠ 0 := by
        intro h0
        have h3a : (3 : ℂ) * α = α ^ 2 + 1 := by linear_combination -h0
        have hnorm := congrArg (‖·‖) h3a
        rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, hα, mul_one] at hnorm
        have hle := norm_add_le (α ^ 2) 1
        rw [norm_pow, hα, one_pow, norm_one] at hle
        linarith
      exact (smul_eq_zero.mp hcomb).resolve_left hroot
    have hpow_inj : ∀ m : ℕ, Function.Injective ((fV - algebraMap ℂ (Module.End ℂ Vℂ) α) ^ m) := by
      intro m
      induction m with
      | zero => exact Function.injective_id
      | succ m ih =>
        rw [pow_succ, mul_eq_comp, LinearMap.coe_comp]
        exact ih.comp hinj
    have h0 := hpow_inj k (hk.trans (map_zero _).symm)
    rwa [Submodule.mem_bot]
  change (1 : ℂ) ⊗ₜ[ℝ] Z ∈ ⨆ α : {α : ℂ // ‖α‖ = 1}, maxGenEigenspace fV α.1 at hZ
  rw [hsup, Submodule.mem_bot] at hZ
  simpa only [TauCeti.realPart_one_tmul, map_zero, LieSubalgebra.mem_bot] using
    congrArg (TauCeti.realPart (LeftInvariantDerivation torusI₂ (Circle × Circle))) hZ

/-- Case-2 refutation of `Proposition compactsubgroup` (`main.tex:241-243`): not every compact
connected `φ`-invariant Lie subgroup `K ≤ G` is contained in `G⁰`. Counterexample:
`K = G = Circle × Circle` with Arnold's cat map `torusCatMap`, where `G⁰ = ⊥`. -/
theorem proposition_compactsubgroup_false :
    ¬ ∀ (G : Type) [TopologicalSpace G]
      (E H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
      (φ : G ≃ₜ* G) (K : Subgroup G),
      IsCompact (K : Set G) → IsConnected (K : Set G) →
      K.map φ.toMonoidHom = K → K ≤ centerSubgroup I φ := by
  intro hall
  have hconn : ConnectedSpace (Circle × Circle) := circleProd_connectedSpace
  have htop_inv : (⊤ : Subgroup (Circle × Circle)).map torusCatMap.toMonoidHom = ⊤ :=
    Subgroup.map_top_of_surjective _ torusCatMap.surjective
  have hle := hall (Circle × Circle) _ _ torusI₂ torusCatMap ⊤
    isCompact_univ isConnected_univ htop_inv
  have hcent_bot : centerSubgroup torusI₂ torusCatMap = ⊥ := by
    rw [centerSubgroup_def, torusCatMap_centerSubalgebra_eq_bot]
    ext g; simp [Subgroup.mem_closure_singleton, eq_comm]
  rw [hcent_bot] at hle
  have hmem : ((-1 : Circle), (1 : Circle)) ∈ (⊥ : Subgroup (Circle × Circle)) := hle trivial
  rw [Subgroup.mem_bot] at hmem
  have h1 := congrArg (fun p : Circle × Circle ↦ (p.1 : ℂ)) hmem
  norm_num at h1

/-- Case-2 refutation of `Corollary` (`main.tex:259-261`): an automorphism of a compact Lie group
can have an eigenvalue whose modulus is not `1` (witnessed by `torusCatMap` on `Circle × Circle`
with eigenvalue `(3 + √5) / 2 > 1`). -/
theorem corollary_compact_aut_eigenvalues_false :
    ¬ ∀ (G : Type) [TopologicalSpace G]
      (E H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
      [CompactSpace G] (φ : G ≃ₜ* G) (α : ℂ),
      (∃ v : ℂ ⊗[ℝ] LeftInvariantDerivation I G, v ≠ 0 ∧
        (lieAut I φ).complexifiedMap v = α • v) → ‖α‖ = 1 := by
  intro hall
  have hconn : ConnectedSpace (Circle × Circle) := circleProd_connectedSpace
  have ⟨hlam_gt, hX_ne, hξ_X⟩ := torusCatMap_eigenvector
  have hv_ne : (1 : ℂ) ⊗ₜ[ℝ] torusX ≠ 0 := fun h0 ↦ hX_ne (by
    simpa only [TauCeti.realPart_one_tmul, map_zero] using
      congrArg (TauCeti.realPart (LeftInvariantDerivation torusI₂ (Circle × Circle))) h0)
  have hv_eig : torusξ.complexifiedMap ((1 : ℂ) ⊗ₜ[ℝ] torusX) =
      (torusLam : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] torusX) := by
    rw [LieEquiv.complexifiedMap_tmul, hξ_X, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Complex.real_smul]
    rfl
  have hnorm1 := hall (Circle × Circle) _ _ torusI₂ torusCatMap (torusLam : ℂ)
    ⟨(1 : ℂ) ⊗ₜ[ℝ] torusX, hv_ne, hv_eig⟩
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < torusLam)]
    at hnorm1
  linarith

end TorusCounterexample

end Papers.arxiv_2302_00145
