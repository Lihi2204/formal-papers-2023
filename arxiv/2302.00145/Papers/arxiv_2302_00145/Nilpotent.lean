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

public import Papers.arxiv_2302_00145.NilpotentQuotient

import Mathlib.Algebra.Lie.Nilpotent
import TauCeti.Geometry.Lie.Subgroup.Center

/-!
# Controllability of Discrete-Time Linear Systems on Nilpotent Lie Groups

This module formalizes Section 4 (`Proposition propreachablefrome` and `Theorem controlnilpotent`,
`main.tex:1060-1081`) of Cavalheiro, Santana, Cossich, and Ayala, *Controllability of discrete-time
linear systems on solvable Lie groups* (`arXiv:2302.00145v6`):

* `LinearControlSystem.quotientLinear`: induced `LinearControlSystem` on a Lie quotient `G ⧸ N`;
* `LinearControlSystem.reachable_one_eq_univ_iff_centerUnstableSubgroup_eq_top`: on a connected,
  simply connected nilpotent real Lie group with open `ℛ(1)`, `ℛ(1) = G ↔ G⁺⁰ = G`
  (`Proposition propreachablefrome`, proved by dimension induction via `G ⧸ Z(G)` and
  `Lemma relativelycompact` without invoking the false `Proposition compactsubgroup`);
* `LinearControlSystem.isControllable_iff_isOpen_centerSubgroup_eq_top_of_nilpotent`: on a
  connected, simply connected nilpotent real Lie group, controllability holds if and only if
  `ℛ(1)` and `𝒞(1)` are open and `G⁰ = G` (`Theorem controlnilpotent`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter
open scoped ContDiff Manifold Pointwise Topology

universe u

section QuotientLinearSystem

/-- The induced `LinearControlSystem` on a Lie quotient `G ⧸ N` by a normal `f₀`-invariant
subgroup `N` (`main.tex:1007-1013, 1066-1067`). -/
noncomputable def LinearControlSystem.quotientLinear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
    (N : Subgroup G) [N.Normal] (hN : ∀ n ∈ N, sys.f₀ n ∈ N ∧ sys.f₀.symm n ∈ N)
    [ChartedSpace H' (G ⧸ N)] [LieGroup I' ∞ (G ⧸ N)] [T2Space (G ⧸ N)]
    [ConnectedSpace (G ⧸ N)] : LinearControlSystem I' (G ⧸ N) U where
  isCompact_U := sys.isCompact_U
  nhds_zero_U := sys.nhds_zero_U
  f₀ := sys.quotientAut N hN
  f q u := (QuotientGroup.mk (sys.f 1 u) : G ⧸ N) * sys.quotientAut N hN q
  f_zero q := by
    rw [sys.f_one_zero]; change (1 : G ⧸ N) * _ = _; rw [one_mul]
  transl u _ q := by
    rw [map_one, mul_one]
  continuousOn_f_one := by
    have : IsTopologicalGroup (G ⧸ N) := topologicalGroup_of_lieGroup I' ∞
    have heq : (fun u : V ↦
        (QuotientGroup.mk (sys.f 1 u) : G ⧸ N) * sys.quotientAut N hN 1) =
        QuotientGroup.mk ∘ fun u : V ↦ sys.f 1 u := funext fun u ↦ by
      rw [map_one, mul_one]; rfl
    rw [heq]; exact continuous_quot_mk.comp_continuousOn sys.continuousOn_f_one

@[simp]
theorem LinearControlSystem.quotientLinear_f₀
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
    (N : Subgroup G) [N.Normal] (hN : ∀ n ∈ N, sys.f₀ n ∈ N ∧ sys.f₀.symm n ∈ N)
    [ChartedSpace H' (G ⧸ N)] [LieGroup I' ∞ (G ⧸ N)] [T2Space (G ⧸ N)]
    [ConnectedSpace (G ⧸ N)] :
    (sys.quotientLinear I' N hN).f₀ = sys.quotientAut N hN := by
  simp [quotientLinear]

private theorem quotientLinear_traj_mk
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
    (N : Subgroup G) [N.Normal] (hN : ∀ n ∈ N, sys.f₀ n ∈ N ∧ sys.f₀.symm n ∈ N)
    [ChartedSpace H' (G ⧸ N)] [LieGroup I' ∞ (G ⧸ N)] [T2Space (G ⧸ N)]
    [ConnectedSpace (G ⧸ N)] (k : ℕ) (g : G) (u : ControlSeq U) :
    (sys.quotientLinear I' N hN).traj k (QuotientGroup.mk g) u =
      QuotientGroup.mk (sys.traj k g u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LinearControlSystem.traj_succ, ih, LinearControlSystem.traj_succ]
    change (QuotientGroup.mk (sys.f 1 (u k).1) : G ⧸ N) *
      sys.quotientAut N hN (QuotientGroup.mk (sys.traj k g u)) = _
    rw [sys.quotientAut_mk, ← QuotientGroup.mk_mul, ← sys.transl _ (u k).2]

/-- The reachable set from the identity of the induced quotient linear system `quotientLinear`
equals the projection `QuotientGroup.mk '' sys.reachable 1` (`main.tex:1012-1013, 1066-1067`). -/
theorem LinearControlSystem.quotientLinear_reachable_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
    (N : Subgroup G) [N.Normal] (hN : ∀ n ∈ N, sys.f₀ n ∈ N ∧ sys.f₀.symm n ∈ N)
    [ChartedSpace H' (G ⧸ N)] [LieGroup I' ∞ (G ⧸ N)] [T2Space (G ⧸ N)]
    [ConnectedSpace (G ⧸ N)] :
    (sys.quotientLinear I' N hN).reachable 1 =
      (QuotientGroup.mk : G → G ⧸ N) '' sys.reachable 1 := by
  ext q
  simp only [Set.mem_image, (sys.quotientLinear I' N hN).reachable_def, sys.reachable_def,
    DiscreteControlSystem.mem_reachable_iff, DiscreteControlSystem.mem_reachableAt_iff,
    ← (sys.quotientLinear I' N hN).traj_def, ← sys.traj_def]
  constructor
  · rintro ⟨k, hk, u, rfl⟩
    refine ⟨sys.traj k 1 u, ⟨k, hk, u, rfl⟩, ?_⟩
    exact (quotientLinear_traj_mk sys I' N hN k 1 u).symm
  · rintro ⟨_, ⟨k, hk, u, rfl⟩, rfl⟩
    exact ⟨k, hk, u, quotientLinear_traj_mk sys I' N hN k 1 u⟩

end QuotientLinearSystem

section NilpotentControllability

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private theorem lieRing_isNilpotent_quotient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    [LieRing.IsNilpotent (LeftInvariantDerivation I G)]
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (K : Subgroup G) [K.Normal] [ChartedSpace Q (G ⧸ K)]
    [LieGroup 𝓘(ℝ, Q) ∞ (G ⧸ K)] [T2Space (G ⧸ K)] :
    LieRing.IsNilpotent (LeftInvariantDerivation 𝓘(ℝ, Q) (G ⧸ K)) := by
  let π : G →ₜ* G ⧸ K := ⟨QuotientGroup.mk' K, continuous_quot_mk⟩
  have hsurj : Function.Surjective (π.lieMap (I := I) (I' := 𝓘(ℝ, Q))) :=
    surjective_lieMap_of_surjective I 𝓘(ℝ, Q) π QuotientGroup.mk_surjective
  exact hsurj.lieModuleIsNilpotent
    (g := (π.lieMap (I := I) (I' := 𝓘(ℝ, Q))).toLinearMap)
    (fun x y ↦ (LieHom.map_lie _ x y).symm) hsurj

private theorem centerUnstable_top_implies_subalgebra
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [SimplyConnectedSpace G]
    [LieRing.IsNilpotent (LeftInvariantDerivation I G)]
    (φ : G ≃ₜ* G) (hcu : centerUnstableSubgroup I φ = ⊤) :
    (lieAut I φ).centerUnstableSubalgebra = ⊤ ∧ (lieAut I φ).stableSubalgebra = ⊥ := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let ξ := lieAut I φ
  have hle : centerUnstableSubgroup I φ ≤
      Subgroup.closure (lieExp (I := I) ''
        (ξ.centerUnstableSubalgebra : Set (LeftInvariantDerivation I G))) := by
    rw [centerUnstableSubgroup_def, unstableSubgroup_def, centerSubgroup_def]
    refine sup_le (Subgroup.closure_mono (Set.image_mono fun X hX ↦ ?_))
        (Subgroup.closure_mono (Set.image_mono fun X hX ↦ ?_))
    · rw [SetLike.mem_coe, ← LieSubalgebra.mem_toSubmodule, (ξ.centerUnstableSubalgebra_eq_sup).1]
      exact Submodule.mem_sup_left hX
    · rw [SetLike.mem_coe, ← LieSubalgebra.mem_toSubmodule, (ξ.centerUnstableSubalgebra_eq_sup).1]
      exact Submodule.mem_sup_right hX
  have hcu_alg : ξ.centerUnstableSubalgebra = ⊤ := by
    rw [eq_top_iff]; intro X _
    have hmem : lieExp (I := I) X ∈ (Subgroup.closure (lieExp (I := I) ''
        (ξ.centerUnstableSubalgebra : Set (LeftInvariantDerivation I G))) : Set G) :=
      hle (hcu ▸ trivial)
    rw [subgroup_closure_lieExp_eq_image I ξ.centerUnstableSubalgebra] at hmem
    obtain ⟨Y, hY, hYX⟩ := hmem
    rwa [← (lieExp_bijective_of_nilpotent I (G := G)).injective hYX]
  have hstab_alg : ξ.stableSubalgebra = ⊥ := by
    rw [eq_bot_iff]; intro X hX
    have hdisj := (ξ.isCompl_centerUnstable_stable).disjoint
    rw [hcu_alg, LieSubalgebra.top_toSubmodule] at hdisj
    exact (Submodule.mem_bot ℝ).mp (Submodule.disjoint_def.mp hdisj X trivial hX)
  exact ⟨hcu_alg, hstab_alg⟩

private theorem centerUnstable_top_implies_stable_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [SimplyConnectedSpace G]
    [LieRing.IsNilpotent (LeftInvariantDerivation I G)]
    (φ : G ≃ₜ* G) (hcu : centerUnstableSubgroup I φ = ⊤) :
    stableSubgroup I φ = ⊥ := by
  have hstab := (centerUnstable_top_implies_subalgebra I φ hcu).2
  rw [stableSubgroup_def, hstab]
  ext g; simp [Subgroup.mem_closure_singleton, eq_comm]

private theorem normal_unstableSubgroup_of_stable_le_center
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    [LieAlgebra.IsSolvable (LeftInvariantDerivation I G)]
    (φ : G ≃ₜ* G) (hstab : stableSubgroup I φ ≤ Subgroup.center G) :
    (unstableSubgroup I φ).Normal := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let ξ := lieAut I φ
  have hgen : ∀ Y ∈ ξ.centerSubalgebra, ∀ a ∈ unstableSubgroup I φ,
      lieExp (I := I) Y * a * (lieExp (I := I) Y)⁻¹ ∈ unstableSubgroup I φ := by
    intro Y hY a ha
    have hY_cu : Y ∈ ξ.centerUnstableSubalgebra := by
      rw [← LieSubalgebra.mem_toSubmodule, (ξ.centerUnstableSubalgebra_eq_sup).1]
      exact Submodule.mem_sup_right hY
    rw [unstableSubgroup_def] at ha
    induction ha using Subgroup.closure_induction with
    | mem _ hx =>
      obtain ⟨X, hX, rfl⟩ := hx
      rw [TauCeti.Lie.conj_lieExp (I := I), unstableSubgroup_def]
      refine Subgroup.subset_closure ⟨TauCeti.Lie.Ad (I := I) (lieExp (I := I) Y) X, ?_, rfl⟩
      exact Ad_lieExp_mem_of_forall_lie_mem I
        (fun Z hZ ↦ ξ.lie_mem_unstable_of_mem_centerUnstable hY_cu hZ) hX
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
  have hnorm_cent : ∀ c ∈ centerSubgroup I φ, ∀ a ∈ unstableSubgroup I φ,
      c * a * c⁻¹ ∈ unstableSubgroup I φ ∧ c⁻¹ * a * c ∈ unstableSubgroup I φ := by
    intro c hc
    rw [centerSubgroup_def] at hc
    induction hc using Subgroup.closure_induction with
    | mem _ hx =>
      obtain ⟨Y, hY, rfl⟩ := hx; intro a ha
      refine ⟨hgen Y hY a ha, ?_⟩
      have hneg := hgen (-Y) (ξ.centerSubalgebra.neg_mem hY) a ha
      rwa [lieExp_neg, inv_inv] at hneg
    | one => intro a ha; simpa using ha
    | mul c₁ c₂ _ _ ih1 ih2 =>
      intro a ha
      exact ⟨by convert (ih1 _ (ih2 a ha).1).1 using 1; group,
        by convert (ih2 _ (ih1 a ha).2).2 using 1; group⟩
    | inv c _ ih =>
      intro a ha
      exact ⟨by convert (ih a ha).2 using 1; group,
        by convert (ih a ha).1 using 1; group⟩
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨u, hu, b, hb, rfl⟩ :=
    Set.mem_mul.mp (decomposable_centerUnstable_mul_stable I φ ▸ Set.mem_univ g)
  rw [centerUnstableSubgroup_eq_mul] at hu
  obtain ⟨a, ha, c, hc, rfl⟩ := hu
  have hcomm := Subgroup.mem_center_iff.mp (hstab hb) n
  have hid : (a * c * b) * n * (a * c * b)⁻¹ = a * (c * n * c⁻¹) * a⁻¹ := by
    calc (a * c * b) * n * (a * c * b)⁻¹ = a * c * (b * n) * (b⁻¹ * c⁻¹ * a⁻¹) := by group
      _ = a * c * (n * b) * (b⁻¹ * c⁻¹ * a⁻¹) := by rw [hcomm]
      _ = a * (c * n * c⁻¹) * a⁻¹ := by group
  rw [hid]
  exact (unstableSubgroup I φ).mul_mem ((unstableSubgroup I φ).mul_mem ha (hnorm_cent c hc n hn).1)
    ((unstableSubgroup I φ).inv_mem ha)

private theorem propreachablefrome_sameUniv :
    ∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
      [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] [SimplyConnectedSpace G]
      [LieRing.IsNilpotent (LeftInvariantDerivation I G)]
      {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V},
      Module.finrank ℝ E ≤ d →
      ∀ (sys : LinearControlSystem I G U),
      sys.reachable 1 = Set.univ → centerUnstableSubgroup I sys.f₀ = ⊤ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro E _ _ _ H _ I _ G _ _ _ _ _ _ _ _ V _ _ U hdim sys hR_univ
    have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
    have : SigmaCompactSpace G := sigmaCompactSpace_of_connected_locallyCompact
    have : SecondCountableTopology H := I.toHomeomorph.secondCountableTopology
    have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
    have : LieAlgebra.IsSolvable (LeftInvariantDerivation I G) :=
      LieAlgebra.isSolvable_of_isNilpotent _
    have hstab_Z : stableSubgroup I sys.f₀ ≤ Subgroup.center G := by
      by_cases hZ_top : Subgroup.center G = ⊤
      · rw [hZ_top]; exact le_top
      · have : Nontrivial G := by
          by_contra hns; rw [not_nontrivial_iff_subsingleton] at hns
          exact hZ_top (eq_top_iff.mpr fun g _ ↦ Subgroup.mem_center_iff.mpr fun h ↦
            Subsingleton.elim (h * g) (g * h))
        let Z := Subgroup.center G
        have hZ_ne : Z ≠ ⊥ := nontrivial_center_of_nontrivial I
        have hZ_closed : IsClosed (Z : Set G) := by
          rw [show (Z : Set G) = _ from center_eq_lieExp_center I (G := G)]
          exact (lieExp_isClosedMap_of_nilpotent I (G := G)) _
            (Submodule.isClosed_of_finiteDimensional _)
        have hZ_conn : IsConnected (Z : Set G) := by
          have := simplyConnectedSpace_center_of_nilpotent I (G := G)
          exact isConnected_iff_connectedSpace.mpr inferInstance
        have hZ_inv : ∀ z ∈ Z, sys.f₀ z ∈ Z ∧ sys.f₀.symm z ∈ Z := fun z hz ↦ by
          have h1 := Subgroup.mem_center_iff.mp hz
          refine ⟨Subgroup.mem_center_iff.mpr fun g ↦ ?_, Subgroup.mem_center_iff.mpr fun g ↦ ?_⟩
          · obtain ⟨a, rfl⟩ := sys.f₀.surjective g
            rw [← map_mul, h1 a, map_mul]
          · obtain ⟨a, rfl⟩ := sys.f₀.symm.surjective g
            rw [← map_mul, h1 a, map_mul]
        obtain ⟨Q, hQ1, hQ2, hQ3, csQ, hLieQ, hT2Q, hfin⟩ :=
          exists_quotient_lieGroup_data I Z hZ_closed
        let _ := hQ1; let _ := hQ2; let _ := hQ3; let _ := csQ; let _ := hLieQ; let _ := hT2Q
        have hpos_Z :
            1 ≤ Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) Z) := by
          have hex_ne : ∃ z ∈ Z, z ≠ (1 : G) := by
            by_contra hall; push Not at hall
            exact hZ_ne (eq_bot_iff.mpr fun z hz ↦ Subgroup.mem_bot.mpr (hall z hz))
          obtain ⟨z, hz, hzne⟩ := hex_ne
          have hz' : z ∈ (Z : Set G) := hz
          rw [center_eq_lieExp_center I (G := G)] at hz'
          obtain ⟨X, hX, rfl⟩ := hz'
          have hX_ne : X ≠ 0 := fun h0 ↦ hzne (by rw [h0, lieExp_zero])
          have hX_Z : X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) Z := by
            rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hZ_closed]; intro t
            change lieExp (I := I) (t • X) ∈ (Z : Set G)
            rw [center_eq_lieExp_center I (G := G)]
            exact ⟨t • X, Submodule.smul_mem _ t hX, rfl⟩
          have hnt : Nontrivial (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) Z) :=
            ⟨⟨⟨X, hX_Z⟩, 0, fun h0 ↦ hX_ne (congrArg Subtype.val h0)⟩⟩
          exact Module.finrank_pos
        have hlt_d : Module.finrank ℝ Q < d := by omega
        have _ : ConnectedSpace (G ⧸ Z) := QuotientGroup.mk_surjective.connectedSpace
          continuous_quot_mk
        have _ : SimplyConnectedSpace (G ⧸ Z) :=
          simplyConnectedSpace_quotient_of_isConnected I Z hZ_closed hZ_conn
        have _ : LieRing.IsNilpotent (LeftInvariantDerivation 𝓘(ℝ, Q) (G ⧸ Z)) :=
          lieRing_isNilpotent_quotient I Z
        let sysQ := sys.quotientLinear 𝓘(ℝ, Q) Z hZ_inv
        have hQ_univ : sysQ.reachable 1 = Set.univ := by
          rw [sys.quotientLinear_reachable_one 𝓘(ℝ, Q) Z hZ_inv, hR_univ]
          exact Set.image_univ.trans QuotientGroup.mk_surjective.range_eq
        have hQ_cu := ih (Module.finrank ℝ Q) hlt_d 𝓘(ℝ, Q) le_rfl sysQ hQ_univ
        have hQ_stab : stableSubgroup 𝓘(ℝ, Q) sysQ.f₀ = ⊥ :=
          centerUnstable_top_implies_stable_bot 𝓘(ℝ, Q) sysQ.f₀ hQ_cu
        let π : G →ₜ* G ⧸ Z := ⟨QuotientGroup.mk' Z, continuous_quot_mk⟩
        have hmap := map_stableSubgroup_eq I 𝓘(ℝ, Q) sys.f₀ sysQ.f₀ π
          QuotientGroup.mk_surjective fun g ↦ by
            change QuotientGroup.mk (sys.f₀ g) = sysQ.f₀ (QuotientGroup.mk g)
            rw [LinearControlSystem.quotientLinear_f₀, sys.quotientAut_mk]
        rw [hQ_stab] at hmap
        intro x hx
        have hx_im : π x ∈ (stableSubgroup I sys.f₀).map π.toMonoidHom :=
          Subgroup.mem_map_of_mem _ hx
        rw [hmap, Subgroup.mem_bot] at hx_im
        exact (QuotientGroup.eq_one_iff x).mp hx_im
    have hGp_norm : (unstableSubgroup I sys.f₀).Normal :=
      normal_unstableSubgroup_of_stable_le_center I sys.f₀ hstab_Z
    have hGp_closed : IsClosed (unstableSubgroup I sys.f₀ : Set G) := by
      rw [unstableSubgroup_def]; exact isClosed_subgroup_closure_lieExp I _
    have hGp_conn : IsConnected (unstableSubgroup I sys.f₀ : Set G) := by
      rw [unstableSubgroup_def]; exact isConnected_closure_image_lieExp I _
    have hGp_inv : ∀ n ∈ unstableSubgroup I sys.f₀,
        sys.f₀ n ∈ unstableSubgroup I sys.f₀ ∧ sys.f₀.symm n ∈ unstableSubgroup I sys.f₀ := by
      intro n hn
      have h1 : sys.f₀ n ∈ (unstableSubgroup I sys.f₀).map sys.f₀.toMonoidHom :=
        Subgroup.mem_map_of_mem _ hn
      rw [map_unstableSubgroup_self] at h1
      have hn' := hn
      rw [← map_unstableSubgroup_self] at hn'
      obtain ⟨m, hm, hmn⟩ := hn'
      refine ⟨h1, ?_⟩
      rw [← hmn]; exact (sys.f₀.symm_apply_apply m).symm ▸ hm
    obtain ⟨Q', hQ1, hQ2, hQ3, csQ, hLieQ, hT2Q, _⟩ :=
      exists_quotient_lieGroup_data I (unstableSubgroup I sys.f₀) hGp_closed
    let _ := hQ1; let _ := hQ2; let _ := hQ3; let _ := csQ; let _ := hLieQ; let _ := hT2Q
    have _ : ConnectedSpace (G ⧸ unstableSubgroup I sys.f₀) :=
      QuotientGroup.mk_surjective.connectedSpace continuous_quot_mk
    have _ : SimplyConnectedSpace (G ⧸ unstableSubgroup I sys.f₀) :=
      simplyConnectedSpace_quotient_of_isConnected I _ hGp_closed hGp_conn
    have _ : LieRing.IsNilpotent
        (LeftInvariantDerivation 𝓘(ℝ, Q') (G ⧸ unstableSubgroup I sys.f₀)) :=
      lieRing_isNilpotent_quotient I (unstableSubgroup I sys.f₀)
    let sys' := sys.quotientLinear 𝓘(ℝ, Q') (unstableSubgroup I sys.f₀) hGp_inv
    let π' : G →ₜ* G ⧸ unstableSubgroup I sys.f₀ :=
      ⟨QuotientGroup.mk' (unstableSubgroup I sys.f₀), continuous_quot_mk⟩
    have hcomm' : ∀ g : G, π' (sys.f₀ g) = sys'.f₀ (π' g) := fun g ↦ by
      change QuotientGroup.mk (sys.f₀ g) = sys'.f₀ (QuotientGroup.mk g)
      rw [LinearControlSystem.quotientLinear_f₀, sys.quotientAut_mk]
    have hunst' : unstableSubgroup 𝓘(ℝ, Q') sys'.f₀ = ⊥ := by
      rw [← map_unstableSubgroup_eq I 𝓘(ℝ, Q') sys.f₀ sys'.f₀ π'
        QuotientGroup.mk_surjective hcomm', eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      rw [Subgroup.mem_bot]
      exact (QuotientGroup.eq_one_iff x).mpr hx
    have hstab_Z' :
        stableSubgroup 𝓘(ℝ, Q') sys'.f₀ ≤ Subgroup.center (G ⧸ unstableSubgroup I sys.f₀) := by
      rw [← map_stableSubgroup_eq I 𝓘(ℝ, Q') sys.f₀ sys'.f₀ π'
        QuotientGroup.mk_surjective hcomm']
      rintro _ ⟨x, hx, rfl⟩
      refine Subgroup.mem_center_iff.mpr fun q ↦ QuotientGroup.induction_on q fun g ↦ ?_
      change π' g * π' x = π' x * π' g
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hstab_Z hx) g]
    have hcomp' := sys'.isCompact_closure_reachable_one_inter_stableSubgroup_of_nilpotent
      hunst' hstab_Z'
    have hreach' : sys'.reachable 1 = Set.univ := by
      rw [sys.quotientLinear_reachable_one 𝓘(ℝ, Q') _ hGp_inv, hR_univ]
      exact Set.image_univ.trans QuotientGroup.mk_surjective.range_eq
    have hGm_closed' : IsClosed (stableSubgroup 𝓘(ℝ, Q') sys'.f₀ :
        Set (G ⧸ unstableSubgroup I sys.f₀)) := by
      rw [stableSubgroup_def]; exact isClosed_subgroup_closure_lieExp 𝓘(ℝ, Q') _
    rw [hreach', Set.univ_inter, hGm_closed'.closure_eq] at hcomp'
    have hGm_bot' : stableSubgroup 𝓘(ℝ, Q') sys'.f₀ = ⊥ :=
      (isCompact_subgroup_iff_eq_bot_of_nilpotent 𝓘(ℝ, Q') _).mp hcomp'
    have hGm_le_Gp : stableSubgroup I sys.f₀ ≤ unstableSubgroup I sys.f₀ := by
      intro x hx
      have him : π' x ∈ (stableSubgroup I sys.f₀).map π'.toMonoidHom :=
        Subgroup.mem_map_of_mem _ hx
      rw [map_stableSubgroup_eq I 𝓘(ℝ, Q') sys.f₀ sys'.f₀ π'
        QuotientGroup.mk_surjective hcomm', hGm_bot', Subgroup.mem_bot] at him
      exact (QuotientGroup.eq_one_iff x).mp him
    have hGm_bot : stableSubgroup I sys.f₀ = ⊥ := by
      rw [eq_bot_iff]; intro g hg
      have hg1 : g ∈ (stableSubgroup I sys.f₀ : Set G) := hg
      have hg2 : g ∈ (unstableSubgroup I sys.f₀ : Set G) := hGm_le_Gp hg
      rw [stableSubgroup_def, subgroup_closure_lieExp_eq_image] at hg1
      rw [unstableSubgroup_def, subgroup_closure_lieExp_eq_image] at hg2
      obtain ⟨X, hX, rfl⟩ := hg1
      obtain ⟨Y, hY, hYX⟩ := hg2
      have hXY : X = Y := (lieExp_bijective_of_nilpotent I (G := G)).injective hYX.symm
      have hY_cu : Y ∈ (lieAut I sys.f₀).centerUnstableSubalgebra.toSubmodule := by
        rw [(lieAut I sys.f₀).centerUnstableSubalgebra_eq_sup.1]
        exact Submodule.mem_sup_left hY
      have hzero : X = 0 := Submodule.disjoint_def.mp
        (lieAut I sys.f₀).isCompl_centerUnstable_stable.disjoint X (hXY ▸ hY_cu) hX
      rw [hzero, lieExp_zero]; exact Subgroup.one_mem _
    rw [eq_top_iff]; intro g _
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Set.mem_mul.mp (decomposable_centerUnstable_mul_stable I sys.f₀ ▸ Set.mem_univ g)
    rw [hGm_bot, Subgroup.coe_bot, Set.mem_singleton_iff] at hb
    rwa [hb, mul_one]

/-- `Proposition propreachablefrome` (`main.tex:1060-1068`): on a connected, simply connected
nilpotent real Lie group `G`, assuming `ℛ(1)` is open, `ℛ(1) = G` if and only if `G = G⁺⁰`. -/
theorem LinearControlSystem.reachable_one_eq_univ_iff_centerUnstableSubgroup_eq_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] [SimplyConnectedSpace G]
    [LieRing.IsNilpotent (LeftInvariantDerivation I G)]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) (hR : IsOpen (sys.reachable 1)) :
    sys.reachable 1 = Set.univ ↔ centerUnstableSubgroup I sys.f₀ = ⊤ := by
  have : LieAlgebra.IsSolvable (LeftInvariantDerivation I G) :=
    LieAlgebra.isSolvable_of_isNilpotent _
  refine ⟨fun hR_univ ↦ ?_, fun hcu ↦ Set.eq_univ_of_forall fun g ↦
    sys.centerUnstableSubgroup_subset_reachable_one hR (hcu ▸ trivial)⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have : SigmaCompactSpace G := sigmaCompactSpace_of_connected_locallyCompact
  have : SecondCountableTopology H := I.toHomeomorph.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  obtain ⟨Q, hQ1, hQ2, hQ3, csQ, hLieQ, hT2Q, _⟩ :=
    exists_quotient_lieGroup_data I (⊥ : Subgroup G) isClosed_singleton
  let _ := hQ1; let _ := hQ2; let _ := hQ3; let _ := csQ; let _ := hLieQ; let _ := hT2Q
  have _ : ConnectedSpace (G ⧸ (⊥ : Subgroup G)) :=
    QuotientGroup.mk_surjective.connectedSpace continuous_quot_mk
  have _ : SimplyConnectedSpace (G ⧸ (⊥ : Subgroup G)) :=
    simplyConnectedSpace_quotient_of_isConnected I ⊥ isClosed_singleton isConnected_singleton
  have _ : LieRing.IsNilpotent
      (LeftInvariantDerivation 𝓘(ℝ, Q) (G ⧸ (⊥ : Subgroup G))) :=
    lieRing_isNilpotent_quotient I ⊥
  have hbot_inv : ∀ n ∈ (⊥ : Subgroup G),
      sys.f₀ n ∈ (⊥ : Subgroup G) ∧ sys.f₀.symm n ∈ (⊥ : Subgroup G) := by
    intro n hn; rw [Subgroup.mem_bot] at hn; subst hn; simp
  let sysQ := sys.quotientLinear 𝓘(ℝ, Q) ⊥ hbot_inv
  have hQ_univ : sysQ.reachable 1 = Set.univ := by
    rw [sys.quotientLinear_reachable_one 𝓘(ℝ, Q) ⊥ hbot_inv, hR_univ]
    exact Set.image_univ.trans QuotientGroup.mk_surjective.range_eq
  have hQ_cu := propreachablefrome_sameUniv (Module.finrank ℝ Q) 𝓘(ℝ, Q) le_rfl sysQ hQ_univ
  let π : G →ₜ* G ⧸ (⊥ : Subgroup G) := ⟨QuotientGroup.mk' ⊥, continuous_quot_mk⟩
  have hπ_inj : Function.Injective π := fun a b hab ↦
    eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp (QuotientGroup.eq.mp hab))
  have hmap := map_centerUnstableSubgroup_eq I 𝓘(ℝ, Q) sys.f₀ sysQ.f₀ π
    QuotientGroup.mk_surjective fun g ↦ by
      change QuotientGroup.mk (sys.f₀ g) = sysQ.f₀ (QuotientGroup.mk g)
      rw [LinearControlSystem.quotientLinear_f₀, sys.quotientAut_mk]
  rw [hQ_cu] at hmap
  rw [eq_top_iff]; intro g _
  have hg : π g ∈ (centerUnstableSubgroup I sys.f₀).map π.toMonoidHom := by rw [hmap]; trivial
  obtain ⟨x, hx, hxg⟩ := hg
  rwa [← hπ_inj hxg]

/-- `Theorem controlnilpotent` (`main.tex:1075-1081`): a discrete-time linear control system on
a connected, simply connected nilpotent real Lie group `G` is controllable if and only if
`ℛ(1)` and `𝒞(1)` are open and `G⁰ = G`. -/
theorem LinearControlSystem.isControllable_iff_isOpen_centerSubgroup_eq_top_of_nilpotent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] [SimplyConnectedSpace G]
    [LieRing.IsNilpotent (LeftInvariantDerivation I G)]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) :
    sys.IsControllable ↔
      IsOpen (sys.reachable 1) ∧ IsOpen (sys.controllable 1) ∧ centerSubgroup I sys.f₀ = ⊤ := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  have : LieAlgebra.IsSolvable (LeftInvariantDerivation I G) :=
    LieAlgebra.isSolvable_of_isNilpotent _
  refine ⟨fun hctrl ↦ ?_, fun ⟨hR, hC, hG0⟩ ↦
    sys.isControllable_of_isOpen_of_centerSubgroup_eq_top hR hC hG0⟩
  rw [sys.isControllable_def, DiscreteControlSystem.isControllable_def] at hctrl
  have hR_univ : sys.reachable 1 = Set.univ := by rw [sys.reachable_def]; exact hctrl 1
  have hC_univ : sys.controllable 1 = Set.univ := by
    ext g; simp only [Set.mem_univ, iff_true]
    have hg : (1 : G) ∈ sys.toDiscreteControlSystem.reachable g := by rw [hctrl g]; trivial
    rw [DiscreteControlSystem.mem_reachable_iff] at hg
    obtain ⟨k, hk, hgk⟩ := hg
    rw [DiscreteControlSystem.mem_reachableAt_iff] at hgk
    rw [sys.controllable_def, DiscreteControlSystem.mem_controllable_iff]
    exact ⟨k, hk, (DiscreteControlSystem.mem_controllableAt_iff _).mpr hgk⟩
  have hR_open : IsOpen (sys.reachable 1) := by rw [hR_univ]; exact isOpen_univ
  have hC_open : IsOpen (sys.controllable 1) := by rw [hC_univ]; exact isOpen_univ
  have hcu_top : centerUnstableSubgroup I sys.f₀ = ⊤ :=
    (sys.reachable_one_eq_univ_iff_centerUnstableSubgroup_eq_top hR_open).mp hR_univ
  have hR_rev_univ : sys.reverse.reachable 1 = Set.univ := by
    rw [sys.reverse_reachable_one]; exact hC_univ
  have hR_rev_open : IsOpen (sys.reverse.reachable 1) := by rw [hR_rev_univ]; exact isOpen_univ
  have hcs_top : centerUnstableSubgroup I sys.reverse.f₀ = ⊤ :=
    (sys.reverse.reachable_one_eq_univ_iff_centerUnstableSubgroup_eq_top hR_rev_open).mp hR_rev_univ
  have hstab_alg : (_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).stableSubalgebra = ⊥ :=
    (centerUnstable_top_implies_subalgebra I sys.f₀ hcu_top).2
  have hunst_alg : (_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).unstableSubalgebra = ⊥ := by
    have h := (centerUnstable_top_implies_subalgebra I sys.reverse.f₀ hcs_top).2
    simpa [sys.reverse_f₀, ← lieAut_symm, LieEquiv.stableSubalgebra_symm] using h
  have hcent_alg : (_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).centerSubalgebra = ⊤ := by
    have hall := (_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).iSup_unstable_center_stable
    rw [hunst_alg, hstab_alg] at hall
    simp only [LieSubalgebra.bot_toSubmodule, bot_sup_eq, sup_bot_eq] at hall
    ext X; simp only [LieSubalgebra.mem_top, iff_true]
    rw [← LieSubalgebra.mem_toSubmodule, hall]; trivial
  exact ⟨hR_open, hC_open,
    centerSubgroup_eq_top_of_centerSubalgebra_eq_top I sys.f₀ hcent_alg⟩

end NilpotentControllability

end Papers.arxiv_2302_00145
