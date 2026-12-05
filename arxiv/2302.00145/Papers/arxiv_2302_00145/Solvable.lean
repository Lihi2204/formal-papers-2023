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

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Papers.arxiv_2302_00145.Decomposable
public import Papers.arxiv_2302_00145.CenterReachability

import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Controllability on Connected Solvable Lie Groups

This module formalizes Section 3.1 (`Proposition propnilpotent`, `Theorem teoG^+0`, and
`Theorem theoremcontrol`, `main.tex:556-568, 740-759`) of Cavalheiro, Santana, Cossich, and
Ayala, *Controllability of discrete-time linear systems on solvable Lie groups*
(`arXiv:2302.00145v6`):

* Extension of reachability from an ideal `𝔫 ≤ 𝔥` when `df₀ = exp(D₁) ∘ ... ∘ exp(D_k)` with
  `D_j(𝔥) ⊆ 𝔫` (`Proposition propnilpotent`, `main.tex:556-568`,
  `LinearControlSystem.subgroup_subset_reachable_one_of_exp_derivations`, with joint non-vacuity
  witness `LinearControlSystem.example_subgroup_subset_reachable_one_of_exp_derivations`);
* Unstable subgroup reachability `G⁺ ⊆ ℛ(1)` when `ℛ(1)` is open (`main.tex:744-749`,
  `LinearControlSystem.unstableSubgroup_subset_reachable_one`);
* Center-unstable reachability `G⁺⁰ ⊆ ℛ(1)` (`Theorem teoG^+0`, `main.tex:740-750`,
  `LinearControlSystem.centerUnstableSubgroup_subset_reachable_one`) and dual center-stable
  controllability `G⁻⁰ ⊆ 𝒞(1)`
  (`LinearControlSystem.centerStableSubgroup_subset_controllable_one`);
* Global controllability on a connected solvable Lie group when `ℛ(1)` and `𝒞(1)` are open and
  `G⁰ = G` (`LinearControlSystem.isControllable_of_isOpen_of_centerSubgroup_eq_top`), together
  with the `v6` eigenvalue formulation `Theorem theoremcontrol` (`main.tex:754-759`,
  `LinearControlSystem.centerSubalgebra_eq_top_of_eigenvalues_norm_one` and
  `LinearControlSystem.isControllable_of_isOpen_of_eigenvalues_norm_one`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter
open scoped ContDiff Manifold Pointwise TensorProduct Topology

universe u

section SolvableControllability

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private theorem DiscreteControlSystem.traj_eq_of_eq_lt
    {M : Type*} [TopologicalSpace M] {V' : Type*} {U' : Set V'}
    (sys : DiscreteControlSystem M U') (k : ℕ) (x : M) {u v : ControlSeq U'}
    (h : ∀ j < k, u j = v j) : sys.traj k x u = sys.traj k x v := by
  induction k with
  | zero => simp only [DiscreteControlSystem.traj_zero]
  | succ m ihm =>
    rw [DiscreteControlSystem.traj_succ, DiscreteControlSystem.traj_succ,
      ihm (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

/-! ### 1. Reachability Extension via Exponentials of Derivations (`Proposition propnilpotent`) -/

private theorem exp_smul_derivation_sub_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G]
    (𝔥 𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) (h𝔫_le : 𝔫 ≤ 𝔥)
    (D : LieDerivation ℝ (LeftInvariantDerivation I G) (LeftInvariantDerivation I G))
    (hD : ∀ X ∈ 𝔥, D X ∈ 𝔫)
    (t : ℝ) {X : LeftInvariantDerivation I G} (hX : X ∈ 𝔥) :
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
    NormedSpace.exp (t • D.toLinearMap.toContinuousLinearMap) X - X ∈ 𝔫 := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  have : CompleteSpace (LeftInvariantDerivation I G) := FiniteDimensional.completeSpace ℝ _
  let 𝔤 := LeftInvariantDerivation I G
  let D_clm : 𝔤 →L[ℝ] 𝔤 := D.toLinearMap.toContinuousLinearMap
  have hpow : ∀ n : ℕ, 1 ≤ n → ((D_clm ^ n) X) ∈ 𝔫 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases n with _ | n
      · rw [pow_one]
        change D X ∈ 𝔫
        exact hD X hX
      · rw [pow_succ', mul_apply_eq_comp]
        change D ((D_clm ^ (n + 1)) X) ∈ 𝔫
        exact hD _ (h𝔫_le (ih (Nat.succ_pos n)))
  have hpow_smul : ∀ n : ℕ, 1 ≤ n → (((t • D_clm) ^ n) X) ∈ 𝔫 := fun n hn ↦ by
    rw [smul_pow, smul_apply]
    exact 𝔫.smul_mem _ (hpow n hn)
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hs : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (t • D_clm) ^ n) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (t • D_clm)).of_norm
  have hrange : Tendsto (fun n : ℕ ↦ Finset.range (n + 1)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun s ↦
      ⟨s.sup id, fun n hn k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hk).trans hn))⟩
  have hlim : Tendsto
      (fun n : ℕ ↦ (∑ m ∈ Finset.range (n + 1), (m.factorial : ℝ)⁻¹ • (t • D_clm) ^ m) X - X)
      atTop (𝓝 ((∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (t • D_clm) ^ n) X - X)) :=
    (((ContinuousLinearMap.apply ℝ 𝔤 X).continuous.tendsto _).comp
      (hs.hasSum.comp hrange)).sub_const X
  refine (Submodule.isClosed_of_finiteDimensional 𝔫.toSubmodule).mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ ?_)
  rw [sum_apply, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
    one_apply_eq_self, add_sub_cancel_right]
  refine Submodule.sum_mem 𝔫.toSubmodule fun m _ ↦ ?_
  rw [smul_apply]
  exact 𝔫.smul_mem _ (hpow_smul (m + 1) (Nat.succ_pos m))

private theorem list_prod_sub_mem
    {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    (𝔥 𝔫 : Submodule ℝ 𝔤) (h𝔫_le : 𝔫 ≤ 𝔥)
    (L : List (𝔤 →L[ℝ] 𝔤))
    (hL : ∀ T ∈ L, ∀ X ∈ 𝔥, T X - X ∈ 𝔫) :
    ∀ X ∈ 𝔥, L.prod X - X ∈ 𝔫 := by
  induction L with
  | nil => intro X _; simp [sub_self]
  | cons T L ih =>
    intro X hX
    have hT : ∀ Y ∈ 𝔥, T Y - Y ∈ 𝔫 := hL T List.mem_cons_self
    have hL' : ∀ S ∈ L, ∀ Y ∈ 𝔥, S Y - Y ∈ 𝔫 := fun S hS ↦ hL S (List.mem_cons_of_mem T hS)
    have h1 : L.prod X - X ∈ 𝔫 := ih hL' X hX
    have hLX : L.prod X ∈ 𝔥 := by
      have heq : L.prod X = X + (L.prod X - X) := (add_sub_cancel X _).symm
      rw [heq]; exact 𝔥.add_mem hX (h𝔫_le h1)
    have h2 : T (L.prod X) - L.prod X ∈ 𝔫 := hT (L.prod X) hLX
    have hid : (T :: L).prod X - X = (T (L.prod X) - L.prod X) + (L.prod X - X) := by
      rw [List.prod_cons]; change T (L.prod X) - X = _; abel
    rw [hid]
    exact 𝔫.add_mem h2 h1

private theorem list_prod_exp_mul_reverse
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    (L : List 𝔸) :
    (L.map fun x ↦ NormedSpace.exp x).prod *
        (L.reverse.map fun x ↦ NormedSpace.exp (-x)).prod = 1 ∧
      (L.reverse.map fun x ↦ NormedSpace.exp (-x)).prod *
        (L.map fun x ↦ NormedSpace.exp x).prod = 1 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one]
    have hx1 : NormedSpace.exp x * NormedSpace.exp (-x) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl x)),
        add_neg_cancel, NormedSpace.exp_zero]
    have hx2 : NormedSpace.exp (-x) * NormedSpace.exp x = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl x)),
        neg_add_cancel, NormedSpace.exp_zero]
    refine ⟨?_, ?_⟩
    · calc NormedSpace.exp x * (L.map NormedSpace.exp).prod *
            ((L.reverse.map fun y ↦ NormedSpace.exp (-y)).prod * NormedSpace.exp (-x))
          = NormedSpace.exp x * ((L.map NormedSpace.exp).prod *
              (L.reverse.map fun y ↦ NormedSpace.exp (-y)).prod) * NormedSpace.exp (-x) := by
            simp only [mul_assoc]
        _ = NormedSpace.exp x * 1 * NormedSpace.exp (-x) := by rw [ih.1]
        _ = NormedSpace.exp x * NormedSpace.exp (-x) := by rw [mul_one]
        _ = 1 := hx1
    · calc (L.reverse.map fun y ↦ NormedSpace.exp (-y)).prod * NormedSpace.exp (-x) *
            (NormedSpace.exp x * (L.map NormedSpace.exp).prod)
          = (L.reverse.map fun y ↦ NormedSpace.exp (-y)).prod *
              (NormedSpace.exp (-x) * NormedSpace.exp x) * (L.map NormedSpace.exp).prod := by
            simp only [mul_assoc]
        _ = (L.reverse.map fun y ↦ NormedSpace.exp (-y)).prod * 1 *
              (L.map NormedSpace.exp).prod := by rw [hx2]
        _ = (L.reverse.map fun y ↦ NormedSpace.exp (-y)).prod *
              (L.map NormedSpace.exp).prod := by rw [mul_one]
        _ = 1 := ih.2

private theorem conj_closure_lieExp_mem_of_ideal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
    [LieGroup I ∞ G] [T2Space G]
    (𝔥 𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    (h𝔫_ideal : ∀ X ∈ 𝔥, ∀ Y ∈ 𝔫, ⁅X, Y⁆ ∈ 𝔫) :
    ∀ x ∈ (Subgroup.closure
        (lieExp (I := I) '' (𝔥 : Set (LeftInvariantDerivation I G)))).topologicalClosure,
      ∀ z ∈ (Subgroup.closure
        (lieExp (I := I) '' (𝔫 : Set (LeftInvariantDerivation I G)))).topologicalClosure,
        x * z * x⁻¹ ∈ (Subgroup.closure
          (lieExp (I := I) '' (𝔫 : Set (LeftInvariantDerivation I G)))).topologicalClosure := by
  let 𝔤 := LeftInvariantDerivation I G
  let N_h : Subgroup G := Subgroup.closure (lieExp (I := I) '' (𝔥 : Set 𝔤))
  let N_n : Subgroup G := Subgroup.closure (lieExp (I := I) '' (𝔫 : Set 𝔤))
  have hconj_exp : ∀ (W : 𝔤), W ∈ 𝔥 → ∀ z : G, z ∈ N_n →
      lieExp (I := I) W * z * (lieExp (I := I) W)⁻¹ ∈ N_n := by
    intro W hW z hz
    induction hz using Subgroup.closure_induction with
    | mem _ hy =>
      obtain ⟨Y, hY, rfl⟩ := hy
      rw [TauCeti.Lie.conj_lieExp (I := I)]
      refine Subgroup.subset_closure
        ⟨TauCeti.Lie.Ad (I := I) (lieExp (I := I) W) Y, ?_, rfl⟩
      exact Ad_lieExp_mem_of_forall_lie_mem I (W := 𝔫.toSubmodule)
        (fun Z hZ ↦ h𝔫_ideal W hW Z hZ) hY
    | one => simp
    | mul a b _ _ iha ihb =>
      have hid : lieExp (I := I) W * (a * b) * (lieExp (I := I) W)⁻¹ =
          (lieExp (I := I) W * a * (lieExp (I := I) W)⁻¹) *
            (lieExp (I := I) W * b * (lieExp (I := I) W)⁻¹) := by group
      rw [hid]; exact N_n.mul_mem iha ihb
    | inv a _ iha =>
      have hid : lieExp (I := I) W * a⁻¹ * (lieExp (I := I) W)⁻¹ =
          (lieExp (I := I) W * a * (lieExp (I := I) W)⁻¹)⁻¹ := by group
      rw [hid]; exact N_n.inv_mem iha
  have hboth : ∀ x ∈ N_h, ∀ z ∈ N_n, x * z * x⁻¹ ∈ N_n ∧ x⁻¹ * z * x ∈ N_n := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem _ hW =>
      obtain ⟨W, hW, rfl⟩ := hW
      intro z hz
      refine ⟨hconj_exp W hW z hz, ?_⟩
      have hneg := hconj_exp (-W) (𝔥.neg_mem hW) z hz
      rwa [lieExp_neg, inv_inv] at hneg
    | one => intro z hz; simpa using hz
    | mul a b _ _ iha ihb =>
      intro z hz; refine ⟨?_, ?_⟩
      · have hid : (a * b) * z * (a * b)⁻¹ = a * (b * z * b⁻¹) * a⁻¹ := by group
        rw [hid]; exact (iha _ (ihb z hz).1).1
      · have hid : (a * b)⁻¹ * z * (a * b) = b⁻¹ * (a⁻¹ * z * a) * b := by group
        rw [hid]; exact (ihb _ (iha z hz).2).2
    | inv a _ iha =>
      intro z hz; refine ⟨?_, ?_⟩
      · have hid : a⁻¹ * z * (a⁻¹)⁻¹ = a⁻¹ * z * a := by group
        rw [hid]; exact (iha z hz).2
      · have hid : (a⁻¹)⁻¹ * z * a⁻¹ = a * z * a⁻¹ := by group
        rw [hid]; exact (iha z hz).1
  intro x hx z hz
  have hcl1 : ∀ y ∈ N_h, (N_n.topologicalClosure : Set G) ⊆
      {w : G | y * w * y⁻¹ ∈ N_n.topologicalClosure} := fun y hy ↦
    closure_minimal (fun w hw ↦ subset_closure (hboth y hy w hw).1)
      (isClosed_closure.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  have hcl2 : (N_h.topologicalClosure : Set G) ⊆
      {y : G | y * z * y⁻¹ ∈ N_n.topologicalClosure} :=
    closure_minimal (fun y hy ↦ hcl1 y hy hz)
      (isClosed_closure.preimage ((continuous_id.mul continuous_const).mul continuous_inv))
  exact hcl2 hx

private theorem lieExp_add_mem_leftCoset_of_ideal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
    [LieGroup I ∞ G] [T2Space G]
    (𝔥 𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    (h𝔫_le : 𝔫 ≤ 𝔥) (h𝔫_ideal : ∀ X ∈ 𝔥, ∀ Y ∈ 𝔫, ⁅X, Y⁆ ∈ 𝔫)
    {X Z : LeftInvariantDerivation I G} (hX : X ∈ 𝔥) (hZ : Z ∈ 𝔫) :
    ∃ k ∈ (Subgroup.closure
        (lieExp (I := I) '' (𝔫 : Set (LeftInvariantDerivation I G)))).topologicalClosure,
      lieExp (I := I) (X + Z) = lieExp (I := I) X * k := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let 𝔤 := LeftInvariantDerivation I G
  let H₀ : Subgroup G := (Subgroup.closure (lieExp (I := I) '' (𝔥 : Set 𝔤))).topologicalClosure
  let K : Subgroup G := (Subgroup.closure (lieExp (I := I) '' (𝔫 : Set 𝔤))).topologicalClosure
  have hH₀_closed : IsClosed (H₀ : Set G) := isClosed_closure
  let dH₀ := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH₀_closed
  let 𝔥₀ := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) H₀).toSubmodule
  let _ : ChartedSpace 𝔥₀ H₀ := dH₀.chartedSpace
  let _ : LieGroup 𝓘(ℝ, 𝔥₀) ∞ H₀ := dH₀.lieGroup
  have hH₀_t2 : T2Space H₀ := inferInstance
  let ι : H₀ →ₜ* G := ⟨H₀.subtype, continuous_subtype_val⟩
  have hlift_H₀ : ∀ W ∈ 𝔥, ∃ W_H : LeftInvariantDerivation 𝓘(ℝ, 𝔥₀) H₀,
      ι.lieMap (I := 𝓘(ℝ, 𝔥₀)) (I' := I) W_H = W := by
    intro W hW
    let γ : ℝ → H₀ := fun t ↦
      ⟨lieExp (I := I) (t • W),
        subset_closure (Subgroup.subset_closure ⟨t • W, 𝔥.smul_mem t hW, rfl⟩)⟩
    have hγ_cont : Continuous γ :=
      ((contMDiff_lieExp (I := I) (G := G)).continuous.comp
        (continuous_id.smul continuous_const)).subtype_mk _
    let φ₁ : Multiplicative ℝ →ₜ* H₀ :=
      { toFun := fun x ↦ γ (Multiplicative.toAdd x)
        map_one' := Subtype.ext (by simp [γ])
        map_mul' := fun x y ↦ Subtype.ext (by
          change lieExp (I := I) ((Multiplicative.toAdd x + Multiplicative.toAdd y) • W) =
            lieExp (I := I) (Multiplicative.toAdd x • W) *
              lieExp (I := I) (Multiplicative.toAdd y • W)
          rw [add_smul, TauCeti.Lie.lieExp_add_of_lie_eq_zero (by simp [smul_lie, lie_smul])])
        continuous_toFun := hγ_cont.comp continuous_toAdd }
    let W_H := (oneParameterSubgroupEquiv (I := 𝓘(ℝ, 𝔥₀))).symm φ₁
    refine ⟨W_H, ?_⟩
    apply (oneParameterSubgroupEquiv (I := I)).injective
    ext x : 1
    simp only [oneParameterSubgroupEquiv_apply]
    have h1 := DFunLike.congr_fun
      ((oneParameterSubgroupEquiv (I := 𝓘(ℝ, 𝔥₀))).apply_symm_apply φ₁) x
    have h1' : ((oneParameterSubgroup (I := 𝓘(ℝ, 𝔥₀)) W_H x : H₀) : G) =
        lieExp (I := I) (Multiplicative.toAdd x • W) := by
      dsimp only [W_H]
      rw [oneParameterSubgroupEquiv_apply] at h1
      exact congrArg Subtype.val h1
    rw [← ofAdd_toAdd x, oneParameterSubgroup_apply, oneParameterSubgroup_apply,
      ← map_smul, ← ι.map_lieExp (I := 𝓘(ℝ, 𝔥₀)) (I' := I)]
    rw [← ofAdd_toAdd x, oneParameterSubgroup_apply] at h1'
    exact h1'
  let K_H : Subgroup H₀ := K.subgroupOf H₀
  have hK_H_closed : IsClosed (K_H : Set H₀) := isClosed_closure.preimage continuous_subtype_val
  have hK_H_norm : K_H.Normal := ⟨fun k hk g ↦
    conj_closure_lieExp_mem_of_ideal I 𝔥 𝔫 h𝔫_ideal g.1 g.2 k.1 hk⟩
  obtain ⟨X_H, hX_H⟩ := hlift_H₀ X hX
  obtain ⟨Z_H, hZ_H⟩ := hlift_H₀ Z (h𝔫_le hZ)
  have hZ_H_mem : Z_H ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, 𝔥₀)) K_H := by
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hK_H_closed]; intro t
    change ι (lieExp (I := 𝓘(ℝ, 𝔥₀)) (G := H₀) (t • Z_H)) ∈ K
    rw [ι.map_lieExp (I := 𝓘(ℝ, 𝔥₀)) (I' := I), map_smul, hZ_H]
    exact subset_closure (Subgroup.subset_closure ⟨t • Z, 𝔫.smul_mem t hZ, rfl⟩)
  obtain ⟨k_H, hk_H, hcoset⟩ :=
    lieExp_add_mem_leftCoset 𝓘(ℝ, 𝔥₀) K_H hK_H_closed X_H hZ_H_mem
  have hval := congrArg (Subtype.val : H₀ → G) hcoset
  have hX1 : ((lieExp (I := 𝓘(ℝ, 𝔥₀)) (G := H₀) X_H : H₀) : G) = lieExp (I := I) X := by
    change ι (lieExp (I := 𝓘(ℝ, 𝔥₀)) (G := H₀) X_H) = _
    rw [ι.map_lieExp (I := 𝓘(ℝ, 𝔥₀)) (I' := I), hX_H]
  have hXZ1 : ((lieExp (I := 𝓘(ℝ, 𝔥₀)) (G := H₀) (X_H + Z_H) : H₀) : G) =
      lieExp (I := I) (X + Z) := by
    change ι (lieExp (I := 𝓘(ℝ, 𝔥₀)) (G := H₀) (X_H + Z_H)) = _
    rw [ι.map_lieExp (I := 𝓘(ℝ, 𝔥₀)) (I' := I), map_add, hX_H, hZ_H]
  dsimp only at hval
  rw [smul_eq_mul, Subgroup.coe_mul, hX1, hXZ1] at hval
  exact ⟨(k_H : G), hk_H, hval.symm⟩

/-- `Proposition propnilpotent` (`main.tex:556-568`, `arXiv:2302.00145v6`): let `𝔥 ≤ 𝔤` be a Lie
subalgebra and `𝔫` an ideal of `𝔥` such that `df₀ = exp(D₁) ∘ ... ∘ exp(D_k)` with `D_j(𝔥) ⊆ 𝔫`.
If `ℛ(1)` is open and `⟨exp(𝔫)⟩ ⊆ ℛ(1)`, then `⟨exp(𝔥)⟩ ⊆ ℛ(1)`. -/
theorem LinearControlSystem.subgroup_subset_reachable_one_of_exp_derivations
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) (hR : IsOpen (sys.reachable 1))
    (𝔥 𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    (h𝔫_le : 𝔫 ≤ 𝔥) (h𝔫_ideal : ∀ X ∈ 𝔥, ∀ Y ∈ 𝔫, ⁅X, Y⁆ ∈ 𝔫)
    (Ds : List (LieDerivation ℝ (LeftInvariantDerivation I G) (LeftInvariantDerivation I G)))
    (hDs_map : ∀ D ∈ Ds, ∀ X ∈ 𝔥, D X ∈ 𝔫)
    (hdf₀ : let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
      (_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀ :
        LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I G).toContinuousLinearMap =
      (Ds.map fun D ↦ NormedSpace.exp D.toLinearMap.toContinuousLinearMap).prod)
    (hN : (Subgroup.closure
      (lieExp (I := I) '' (𝔫 : Set (LeftInvariantDerivation I G))) : Set G) ⊆
      sys.reachable 1) :
    (Subgroup.closure
      (lieExp (I := I) '' (𝔥 : Set (LeftInvariantDerivation I G))) : Set G) ⊆
      sys.reachable 1 := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  have : CompleteSpace (LeftInvariantDerivation I G) := FiniteDimensional.completeSpace ℝ _
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let 𝔤 := LeftInvariantDerivation I G
  let ξ := _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀
  let ξ_clm : 𝔤 →L[ℝ] 𝔤 := (ξ : 𝔤 →ₗ[ℝ] 𝔤).toContinuousLinearMap
  let D_clms : List (𝔤 →L[ℝ] 𝔤) := Ds.map fun D ↦ D.toLinearMap.toContinuousLinearMap
  have hξ_prod : ξ_clm = (D_clms.map NormedSpace.exp).prod := by
    have hmap : (D_clms.map NormedSpace.exp).prod =
        (Ds.map fun D ↦ NormedSpace.exp D.toLinearMap.toContinuousLinearMap).prod := by
      dsimp only [D_clms]
      rw [List.map_map]; rfl
    exact hdf₀.trans hmap.symm
  let _ : NormedAlgebra ℚ (𝔤 →L[ℝ] 𝔤) := NormedAlgebra.restrictScalars ℚ ℝ (𝔤 →L[ℝ] 𝔤)
  have h_inv_prod := list_prod_exp_mul_reverse D_clms
  let ξ_symm_clm : 𝔤 →L[ℝ] 𝔤 := (D_clms.reverse.map fun T ↦ NormedSpace.exp (-T)).prod
  have hξ_symm_eq : ∀ X : 𝔤, ξ.symm X = ξ_symm_clm X := fun X ↦ by
    apply ξ.injective
    have hmul : ξ_clm * ξ_symm_clm = 1 := by rw [hξ_prod]; exact h_inv_prod.1
    have h2 : ξ (ξ_symm_clm X) = X := by
      change (ξ_clm * ξ_symm_clm) X = X
      rw [hmul, one_apply_eq_self]
    exact (ξ.apply_symm_apply X).trans h2.symm
  have hfwd_sub : ∀ X ∈ 𝔥, ξ X - X ∈ 𝔫 := by
    change ∀ X ∈ 𝔥, ξ_clm X - X ∈ 𝔫
    rw [hξ_prod]
    refine list_prod_sub_mem 𝔥.toSubmodule 𝔫.toSubmodule h𝔫_le (D_clms.map NormedSpace.exp) ?_
    intro T hT X hX
    rw [List.mem_map] at hT
    obtain ⟨S, hS, rfl⟩ := hT
    rw [List.mem_map] at hS
    obtain ⟨D, hD, rfl⟩ := hS
    exact (LieSubalgebra.mem_toSubmodule _).mpr (by
      simpa only [one_smul] using exp_smul_derivation_sub_mem I 𝔥 𝔫 h𝔫_le D (hDs_map D hD) 1 hX)
  have hbwd_sub : ∀ X ∈ 𝔥, ξ.symm X - X ∈ 𝔫 := by
    intro X hX
    rw [hξ_symm_eq X]
    refine list_prod_sub_mem 𝔥.toSubmodule 𝔫.toSubmodule h𝔫_le
      (D_clms.reverse.map fun T ↦ NormedSpace.exp (-T)) ?_ X hX
    intro T hT Y hY
    rw [List.mem_map] at hT
    obtain ⟨S, hS, rfl⟩ := hT
    rw [List.mem_reverse, List.mem_map] at hS
    obtain ⟨D, hD, rfl⟩ := hS
    exact (LieSubalgebra.mem_toSubmodule _).mpr (by
      simpa only [neg_one_smul] using
        exp_smul_derivation_sub_mem I 𝔥 𝔫 h𝔫_le D (hDs_map D hD) (-1) hY)
  have h𝔥_inv : ∀ X ∈ 𝔥, ξ X ∈ 𝔥 ∧ ξ.symm X ∈ 𝔥 := fun X hX ↦ by
    refine ⟨?_, ?_⟩
    · rw [show ξ X = X + (ξ X - X) by abel]; exact 𝔥.add_mem hX (h𝔫_le (hfwd_sub X hX))
    · rw [show ξ.symm X = X + (ξ.symm X - X) by abel]; exact 𝔥.add_mem hX (h𝔫_le (hbwd_sub X hX))
  have h𝔫_inv : ∀ X ∈ 𝔫, ξ X ∈ 𝔫 ∧ ξ.symm X ∈ 𝔫 := fun X hX ↦ by
    refine ⟨?_, ?_⟩
    · rw [show ξ X = X + (ξ X - X) by abel]; exact 𝔫.add_mem hX (hfwd_sub X (h𝔫_le hX))
    · rw [show ξ.symm X = X + (ξ.symm X - X) by abel]; exact 𝔫.add_mem hX (hbwd_sub X (h𝔫_le hX))
  have hpow_sub_fwd : ∀ (r : ℕ) {X : 𝔤}, X ∈ 𝔥 →
      (((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X - X ∈ 𝔫 := by
    intro r
    induction r with
    | zero => intro X _; simp
    | succ r ihr =>
      intro X hX
      rw [pow_succ', mul_apply_eq_comp]
      have hXr : (((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X ∈ 𝔥 := by
        have heq : (((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X =
            X + ((((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X - X) := by abel
        rw [heq]; exact 𝔥.add_mem hX (h𝔫_le (ihr hX))
      have hdiff : ξ ((((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X) - X =
          (ξ ((((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X) -
            (((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X) +
          ((((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X - X) := by abel
      change ξ ((((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X) - X ∈ 𝔫
      rw [hdiff]
      exact 𝔫.add_mem (hfwd_sub _ hXr) (ihr hX)
  have hpow_sub_bwd : ∀ (r : ℕ) {X : 𝔤}, X ∈ 𝔥 →
      (((ξ.symm : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X - X ∈ 𝔫 := by
    intro r
    induction r with
    | zero => intro X _; simp
    | succ r ihr =>
      intro X hX
      rw [pow_succ', mul_apply_eq_comp]
      have hXr : (((ξ.symm : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X ∈ 𝔥 := by
        have heq : (((ξ.symm : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X =
            X + ((((ξ.symm : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X - X) := by abel
        rw [heq]; exact 𝔥.add_mem hX (h𝔫_le (ihr hX))
      have hdiff : ξ.symm ((((ξ.symm : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X) - X =
          (ξ.symm ((((ξ.symm : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X) -
            (((ξ.symm : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X) +
          ((((ξ.symm : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X - X) := by abel
      change ξ.symm ((((ξ.symm : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X) - X ∈ 𝔫
      rw [hdiff]
      exact 𝔫.add_mem (hbwd_sub _ hXr) (ihr hX)
  have hautNat_exp : ∀ (r : ℕ) (X : 𝔤),
      sys.autNatPow r (lieExp (I := I) X) =
        lieExp (I := I) ((((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X) := by
    intro r X
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [sys.autNatPow_succ, ihr, map_lieExp_lieAut I sys.f₀, pow_succ', mul_apply_eq_comp]
      rfl
  let N_sub : Subgroup G := Subgroup.closure (lieExp (I := I) '' (𝔫 : Set 𝔤))
  let K : Subgroup G := N_sub.topologicalClosure
  have hN_map : N_sub.map sys.f₀.toMonoidHom = N_sub := by
    rw [MonoidHom.map_closure]; congr 1; ext g
    simp only [Set.mem_image, SetLike.mem_coe]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      exact ⟨ξ X, (h𝔫_inv X hX).1, (map_lieExp_lieAut I sys.f₀ X).symm⟩
    · rintro ⟨X, hX, rfl⟩
      refine ⟨lieExp (I := I) (ξ.symm X), ⟨ξ.symm X, (h𝔫_inv X hX).2, rfl⟩, ?_⟩
      change sys.f₀ (lieExp (I := I) (ξ.symm X)) = lieExp (I := I) X
      rw [map_lieExp_lieAut I sys.f₀, ξ.apply_symm_apply]
  have hN_inv : ∀ g ∈ N_sub, ∀ l : ℤ, sys.autPow l g ∈ N_sub :=
    fun g hg l ↦ autPow_mem_of_map_eq sys hN_map hg l
  have hK_sub : (K : Set G) ⊆ sys.reachable 1 := by
    intro k hk
    let V₀ : Set G := {y : G | k * y⁻¹ ∈ sys.reachable 1}
    have hV₀_open : IsOpen V₀ := hR.preimage (continuous_const.mul continuous_inv)
    have hk_V₀ : k ∈ V₀ := by
      change k * k⁻¹ ∈ sys.reachable 1; rw [mul_inv_cancel]; exact sys.one_mem_reachable
    obtain ⟨n, hn_V₀, hn_N⟩ := mem_closure_iff.mp hk V₀ hV₀_open hk_V₀
    have hmul := sys.mul_mem_reachable_one_of_forall_autPow
      (fun m ↦ hN (hN_inv n hn_N m)) ⟨k * n⁻¹, hn_V₀, rfl⟩
    simpa [mul_assoc, inv_mul_cancel, mul_one] using hmul
  have hK_inv : ∀ k ∈ K, ∀ m : ℤ, sys.autPow m k ∈ K := by
    intro k hk m
    have hcont : Continuous (sys.autPow m : G → G) := by
      rcases m with (r | r)
      · rw [Int.ofNat_eq_natCast, sys.autPow_natCast]; exact (sys.autNatPow r).continuous
      · rw [sys.autPow_negSucc]; exact (sys.autNatPow (r + 1)).symm.continuous
    have himg : (sys.autPow m : G → G) '' (N_sub : Set G) ⊆ (N_sub : Set G) := by
      rintro _ ⟨y, hy, rfl⟩; exact hN_inv y hy m
    exact closure_mono himg (image_closure_subset_closure_image hcont ⟨k, hk, rfl⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((contMDiff_lieExp (I := I) (G := G)).continuous.continuousAt
      (x := (0 : 𝔤)) (by rw [lieExp_zero]; exact hR.mem_nhds sys.one_mem_reachable))
  have hU₀_reach : ∀ {X : 𝔤}, X ∈ 𝔥 → ‖X‖ < δ →
      ∀ l : ℤ, sys.autPow l (lieExp (I := I) X) ∈ sys.reachable 1 := by
    intro X hX hXδ l
    have hX_reach : lieExp (I := I) X ∈ sys.reachable 1 := by
      apply hball; rwa [Metric.mem_ball, dist_zero_right]
    have hexp_coset : ∃ Z ∈ 𝔫, ∃ k ∈ K,
        sys.autPow l (lieExp (I := I) X) = lieExp (I := I) X * k := by
      rcases l with (r | r)
      · refine ⟨(((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ r) X - X, hpow_sub_fwd r hX, ?_⟩
        obtain ⟨k, hk, hcos⟩ := lieExp_add_mem_leftCoset_of_ideal I 𝔥 𝔫 h𝔫_le h𝔫_ideal hX
          (hpow_sub_fwd r hX)
        refine ⟨k, hk, ?_⟩
        rw [Int.ofNat_eq_natCast, sys.autPow_natCast, hautNat_exp, ← hcos]
        congr 1; abel
      · refine ⟨(((ξ.symm : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Module.End ℝ 𝔤) ^ (r + 1)) X - X,
          hpow_sub_bwd (r + 1) hX, ?_⟩
        obtain ⟨k, hk, hcos⟩ := lieExp_add_mem_leftCoset_of_ideal I 𝔥 𝔫 h𝔫_le h𝔫_ideal hX
          (hpow_sub_bwd (r + 1) hX)
        refine ⟨k, hk, ?_⟩
        rw [sys.autPow_negSucc, autNatPow_symm_lieExp I sys (r + 1), ← hcos]
        congr 1; abel
    obtain ⟨_, _, k, hk, hpow_eq⟩ := hexp_coset
    rw [hpow_eq]
    exact sys.mul_mem_reachable_one_of_forall_autPow (fun m ↦ hK_sub (hK_inv k hk m))
      ⟨lieExp (I := I) X, hX_reach, rfl⟩
  have hnsmul_reach : ∀ {X : 𝔤}, X ∈ 𝔥 → ‖X‖ < δ → ∀ m : ℕ,
      lieExp (I := I) ((m : ℝ) • X) ∈ sys.reachable 1 := by
    intro X hX hXδ m
    have hX_all := hU₀_reach hX hXδ
    induction m with
    | zero => simpa using sys.one_mem_reachable
    | succ m ihm =>
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul,
        TauCeti.Lie.lieExp_add_of_lie_eq_zero (by simp [smul_lie, lie_self])]
      exact sys.mul_mem_reachable_one_of_forall_autPow hX_all
        ⟨lieExp (I := I) ((m : ℝ) • X), ihm, rfl⟩
  refine sys.subgroup_subset_reachable_one_of_closure_lieExp _ 𝔥 rfl h𝔥_inv ?_
  intro Y hY
  let m : ℕ := Nat.floor (‖Y‖ / δ) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_lt : ‖Y‖ / δ < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one (‖Y‖ / δ)
  let X : 𝔤 := (m : ℝ)⁻¹ • Y
  have hX_mem : X ∈ 𝔥 := 𝔥.smul_mem _ hY
  have hX_norm : ‖X‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos), inv_mul_lt_iff₀ hm_pos]
    exact (div_lt_iff₀ hδ).mp hm_lt
  have hreach := hnsmul_reach hX_mem hX_norm m
  have hmX : (m : ℝ) • X = Y := by
    dsimp only [X]; rw [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
  rwa [hmX] at hreach

section SolvableWitness

local instance instConnectedSpaceMultR2 : ConnectedSpace (Multiplicative (ℝ × ℝ)) :=
  Multiplicative.ofAdd.surjective.connectedSpace continuous_ofAdd

/-- Joint non-vacuity witness for
`LinearControlSystem.subgroup_subset_reachable_one_of_exp_derivations`: on
`G = Multiplicative (ℝ × ℝ)` with `U = [-1, 1] × [-1, 1]`, shear drift `f₀(x, y) = (x, y + x)`,
and `f((x, y), (u₁, u₂)) = (x + u₁, y + x + u₂)`, the hypotheses of `Proposition propnilpotent`
hold jointly with `𝔥 = ⊤`, the proper nonzero ideal `𝔫 = {0} × ℝ`, and the single nonzero
nilpotent derivation `D(x, y) = (0, x)` satisfying `df₀ = exp D`, yielding `⟨exp(𝔥)⟩ ⊆ ℛ(1)`. -/
theorem LinearControlSystem.example_subgroup_subset_reachable_one_of_exp_derivations :
    ∃ (U : Set (ℝ × ℝ))
      (sys : LinearControlSystem 𝓘(ℝ, ℝ × ℝ) (Multiplicative (ℝ × ℝ)) U)
      (𝔥 𝔫 : LieSubalgebra ℝ
        (LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) (Multiplicative (ℝ × ℝ))))
      (Ds : List (LieDerivation ℝ
        (LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) (Multiplicative (ℝ × ℝ)))
        (LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) (Multiplicative (ℝ × ℝ))))),
      IsOpen (sys.reachable 1) ∧
      𝔫 ≤ 𝔥 ∧ 𝔫 ≠ ⊥ ∧ 𝔫 ≠ 𝔥 ∧
      (∀ X ∈ 𝔥, ∀ Y ∈ 𝔫, ⁅X, Y⁆ ∈ 𝔫) ∧
      Ds ≠ [] ∧ (∀ D ∈ Ds, D ≠ 0) ∧
      (∀ D ∈ Ds, ∀ X ∈ 𝔥, D X ∈ 𝔫) ∧
      (let _ : FiniteDimensional ℝ
          (LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) (Multiplicative (ℝ × ℝ))) :=
        finDim_lieAlg 𝓘(ℝ, ℝ × ℝ)
      (_root_.Papers.arxiv_2302_00145.lieAut 𝓘(ℝ, ℝ × ℝ) sys.f₀ :
        LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) (Multiplicative (ℝ × ℝ)) →ₗ[ℝ]
        LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) (Multiplicative (ℝ × ℝ))).toContinuousLinearMap =
      (Ds.map fun D ↦ NormedSpace.exp D.toLinearMap.toContinuousLinearMap).prod) ∧
      ((Subgroup.closure (lieExp (I := 𝓘(ℝ, ℝ × ℝ)) ''
        (𝔫 : Set (LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) (Multiplicative (ℝ × ℝ))))) :
        Set (Multiplicative (ℝ × ℝ))) ⊆ sys.reachable 1) ∧
      ((Subgroup.closure (lieExp (I := 𝓘(ℝ, ℝ × ℝ)) ''
        (𝔥 : Set (LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) (Multiplicative (ℝ × ℝ))))) :
        Set (Multiplicative (ℝ × ℝ))) ⊆ sys.reachable 1) := by
  let I₂ := 𝓘(ℝ, ℝ × ℝ)
  let G₂ := Multiplicative (ℝ × ℝ)
  let 𝔤₂ := LeftInvariantDerivation I₂ G₂
  have : FiniteDimensional ℝ 𝔤₂ := finDim_lieAlg I₂
  have : CompleteSpace 𝔤₂ := FiniteDimensional.completeSpace ℝ _
  let U : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hU_comp : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have hU_nhds : U ∈ 𝓝 (0 : ℝ × ℝ) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
  let f₀ : G₂ ≃ₜ* G₂ :=
    { toFun := fun p ↦ Multiplicative.ofAdd (p.toAdd.1, p.toAdd.2 + p.toAdd.1)
      invFun := fun q ↦ Multiplicative.ofAdd (q.toAdd.1, q.toAdd.2 - q.toAdd.1)
      left_inv := fun p ↦ by apply Multiplicative.toAdd.injective; simp
      right_inv := fun q ↦ by apply Multiplicative.toAdd.injective; simp
      map_mul' := fun p q ↦ by
        apply Multiplicative.toAdd.injective
        dsimp only [G₂]
        simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add]
        exact Prod.ext rfl (by rw [Prod.snd_add]; ring)
      continuous_toFun :=
        continuous_ofAdd.comp ((continuous_fst.comp continuous_toAdd).prodMk
          ((continuous_snd.comp continuous_toAdd).add (continuous_fst.comp continuous_toAdd)))
      continuous_invFun :=
        continuous_ofAdd.comp ((continuous_fst.comp continuous_toAdd).prodMk
          ((continuous_snd.comp continuous_toAdd).sub (continuous_fst.comp continuous_toAdd))) }
  let sys : LinearControlSystem I₂ G₂ U :=
    { isCompact_U := hU_comp
      nhds_zero_U := hU_nhds
      f₀ := f₀
      f := fun p u ↦ Multiplicative.ofAdd u * f₀ p
      f_zero := fun p ↦ by simp
      transl := fun u _ p ↦ by rw [map_one, mul_one]
      continuousOn_f_one := (continuous_ofAdd.mul continuous_const).continuousOn }
  have h1_int : (1 : G₂) ∈ interior (sys.reachable 1) := by
    have hsub : Multiplicative.ofAdd '' U ⊆ sys.reachable 1 := by
      rintro _ ⟨u, hu, rfl⟩
      rw [sys.reachable_def, DiscreteControlSystem.mem_reachable_iff]
      refine ⟨1, le_rfl, ?_⟩
      rw [DiscreteControlSystem.mem_reachableAt_iff]
      refine ⟨fun _ ↦ ⟨u, hu⟩, ?_⟩
      rw [DiscreteControlSystem.traj_succ, DiscreteControlSystem.traj_zero]
      simp [sys]
    let eAdd : (ℝ × ℝ) ≃ₜ G₂ :=
      { toEquiv := Multiplicative.ofAdd
        continuous_toFun := continuous_ofAdd
        continuous_invFun := continuous_toAdd }
    have hnhds : Multiplicative.ofAdd '' U ∈ 𝓝 (1 : G₂) := by
      have himg := eAdd.isOpenMap.image_mem_nhds hU_nhds
      change Multiplicative.ofAdd '' U ∈ 𝓝 (Multiplicative.ofAdd 0) at himg
      rwa [ofAdd_zero] at himg
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhds hsub)
  have hR : IsOpen (sys.reachable 1) := sys.one_mem_interior_reachable_iff_isOpen.mp h1_int
  let e₂ := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I₂) (G := G₂)
  let ξ := _root_.Papers.arxiv_2302_00145.lieAut I₂ sys.f₀
  have hξ_coord : ∀ X : 𝔤₂, e₂ (ξ X) = ((e₂ X).1, (e₂ X).2 + (e₂ X).1) := by
    intro X
    let φ := (continuousMulEquivToHom f₀).toContMDiffMonoidMorphism I₂ I₂
    have h1 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap
      (I := I₂) (I' := I₂) φ X
    have hφ_coe : (φ : G₂ → G₂) = f₀ := funext fun p ↦ by
      rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism, continuousMulEquivToHom_apply]
    have h1' : e₂ (ξ X) = mfderiv I₂ I₂ (φ : G₂ → G₂) (1 : G₂) (e₂ X) := by
      dsimp only [e₂, ξ]
      rw [lieAut_apply, ContinuousMonoidHom.lieMap_def, h1]
    have hmd : MDifferentiableAt I₂ I₂ (φ : G₂ → G₂) (1 : G₂) :=
      φ.contMDiff_toFun.mdifferentiableAt (by simp)
    let T₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hg : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1, w.2 + w.1)) T₀ (0, 0) :=
      T₀.hasFDerivAt
    have hchart : (extChartAt I₂ (1 : G₂)) ∘ (φ : G₂ → G₂) ∘ (extChartAt I₂ (1 : G₂)).symm =
        fun w : ℝ × ℝ ↦ (w.1, w.2 + w.1) := by
      funext w; dsimp only [Function.comp_apply, I₂]; rw [hφ_coe]; rfl
    have hpt0 : (extChartAt I₂ (1 : G₂)) (1 : G₂) = (0, 0) := rfl
    have hL := (hmd.mfderiv_eq_fderiv_extChartAt_conj
      (y := (1 : G₂)) (by rw [hφ_coe, map_one])).trans
      (by rw [hchart, hpt0]; exact hg.fderiv)
    have hL' : (mfderiv I₂ I₂ (φ : G₂ → G₂) (1 : G₂)) (e₂ X) =
        ((e₂ X).1, (e₂ X).2 + (e₂ X).1) := by
      have h0 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L (e₂ X)) hL
      refine h0.trans ?_
      simp only [T₀, ContinuousLinearMap.prod_apply, add_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    exact h1'.trans hL'
  have habel : IsLieAbelian 𝔤₂ := TauCeti.Lie.isLieAbelian_of_isMulCommutative
  let 𝔥 : LieSubalgebra ℝ 𝔤₂ := ⊤
  let 𝔫 : LieSubalgebra ℝ 𝔤₂ :=
    { toSubmodule :=
        { carrier := {X : 𝔤₂ | (e₂ X).1 = 0}
          add_mem' := fun hx hy ↦ by
            change (e₂ _).1 = 0
            change (e₂ _).1 = 0 at hx hy
            rw [map_add, Prod.fst_add, hx, hy, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c _ hx ↦ by
            change (e₂ _).1 = 0
            change (e₂ _).1 = 0 at hx
            rw [map_smul, Prod.smul_fst, smul_eq_mul, hx, mul_zero] }
      lie_mem' := fun {x y} _ _ ↦ by
        rw [trivial_lie_zero 𝔤₂ 𝔤₂ x y]; simp }
  have h𝔫_le : 𝔫 ≤ 𝔥 := le_top
  have h𝔫_ne_bot : 𝔫 ≠ ⊥ := by
    intro hbot
    have hmem : e₂.symm (0, 1) ∈ 𝔫 := by
      change (e₂ (e₂.symm (0, 1))).1 = 0; simp
    rw [hbot, LieSubalgebra.mem_bot] at hmem
    have h1 := congrArg (fun X ↦ (e₂ X).2) hmem
    simp at h1
  have h𝔫_ne_𝔥 : 𝔫 ≠ 𝔥 := by
    intro heq
    have hmem : e₂.symm (1, 0) ∈ 𝔫 := by rw [heq]; trivial
    have h1 : (e₂ (e₂.symm (1, 0))).1 = 0 := hmem
    simp at h1
  have h𝔫_ideal : ∀ X ∈ 𝔥, ∀ Y ∈ 𝔫, ⁅X, Y⁆ ∈ 𝔫 := fun X _ Y _ ↦ by
    rw [trivial_lie_zero 𝔤₂ 𝔤₂ X Y]; exact 𝔫.zero_mem
  let D_lin : 𝔤₂ →ₗ[ℝ] 𝔤₂ :=
    { toFun := fun X ↦ e₂.symm (0, (e₂ X).1)
      map_add' := fun X Y ↦ by apply e₂.injective; simp
      map_smul' := fun r X ↦ by apply e₂.injective; simp }
  let D : LieDerivation ℝ 𝔤₂ 𝔤₂ :=
    { toLinearMap := D_lin
      leibniz' := fun x y ↦ by simp [trivial_lie_zero 𝔤₂ 𝔤₂] }
  have hD_ne : D ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 (e₂.symm (1, 0))
    have h2 := congrArg (fun X ↦ (e₂ X).2) h1
    simp [D, D_lin] at h2
  have hDs_map : ∀ D' ∈ ([D] : List (LieDerivation ℝ 𝔤₂ 𝔤₂)), ∀ X ∈ 𝔥, D' X ∈ 𝔫 := by
    intro D' hD' X _
    rw [List.mem_singleton] at hD'
    subst hD'
    simp [𝔫, D, D_lin]
  have hdf₀ :
      (ξ : 𝔤₂ →ₗ[ℝ] 𝔤₂).toContinuousLinearMap =
        (([D] : List (LieDerivation ℝ 𝔤₂ 𝔤₂)).map fun D' ↦
          NormedSpace.exp D'.toLinearMap.toContinuousLinearMap).prod := by
    let D_clm : 𝔤₂ →L[ℝ] 𝔤₂ := D.toLinearMap.toContinuousLinearMap
    have hD2 : D_clm ^ 2 = 0 := by
      refine ContinuousLinearMap.ext fun X ↦ e₂.injective ?_
      rw [zero_apply, map_zero, pow_two, mul_apply_eq_comp]
      change e₂ (D (D X)) = 0
      simp [D, D_lin]
    have hDpow : ∀ n : ℕ, 2 ≤ n → D_clm ^ n = 0 := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [pow_add, hD2, mul_zero]
    have hexp_eq : NormedSpace.exp D_clm = 1 + D_clm := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      dsimp only
      rw [tsum_eq_sum (s := Finset.range 2)]
      · simp [Finset.sum_range_succ, pow_zero, pow_one]
      · intro n hn
        rw [Finset.mem_range, not_lt] at hn
        rw [hDpow n hn, smul_zero]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change (ξ : 𝔤₂ →ₗ[ℝ] 𝔤₂).toContinuousLinearMap = NormedSpace.exp D_clm
    rw [hexp_eq]
    refine ContinuousLinearMap.ext fun X ↦ e₂.injective ?_
    change e₂ (ξ X) = e₂ (X + D X)
    rw [hξ_coord, map_add]
    have hD_val : e₂ (D X) = (0, (e₂ X).1) := e₂.apply_symm_apply (0, (e₂ X).1)
    rw [hD_val]
    exact Prod.ext (add_zero _).symm rfl
  have hN : (Subgroup.closure (lieExp (I := I₂) '' (𝔫 : Set 𝔤₂)) : Set G₂) ⊆
      sys.reachable 1 := by
    have h𝔫_fix : ∀ X ∈ 𝔫, ξ X = X := fun X hX ↦ e₂.injective (by
      have hX1 : (e₂ X).1 = 0 := hX
      rw [hξ_coord, hX1, add_zero]
      exact Prod.ext hX1.symm rfl)
    have h𝔫_inv : ∀ X ∈ 𝔫, ξ X ∈ 𝔫 ∧ ξ.symm X ∈ 𝔫 := fun X hX ↦ by
      have hfwd : ξ X = X := h𝔫_fix X hX
      have hbwd : ξ.symm X = X := by
        apply ξ.injective
        change ξ (ξ.symm X) = ξ X
        rw [ξ.apply_symm_apply X, hfwd]
      exact ⟨hfwd.symm ▸ hX, hbwd.symm ▸ hX⟩
    refine sys.subgroup_subset_reachable_one_of_closure_lieExp _ 𝔫 rfl h𝔫_inv ?_
    intro X hX
    have ht0 : Tendsto (fun t : ℝ ↦ lieExp (I := I₂) (t • X)) (𝓝 0) (𝓝 (1 : G₂)) := by
      rw [← lieExp_zero (I := I₂) (G := G₂)]
      refine ((contMDiff_lieExp (I := I₂) (G := G₂)).continuous.tendsto (0 : 𝔤₂)).comp ?_
      have hsm : Continuous (fun t : ℝ ↦ t • X) := continuous_id.smul continuous_const
      have h0 : (0 : 𝔤₂) = (fun t : ℝ ↦ t • X) 0 := (zero_smul ℝ X).symm
      rw [h0]
      exact hsm.tendsto (0 : ℝ)
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (ht0 (hR.mem_nhds sys.one_mem_reachable))
    let m : ℕ := Nat.floor (1 / δ₁) + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let v : 𝔤₂ := (m : ℝ)⁻¹ • X
    have hv_mem : v ∈ 𝔫 := 𝔫.smul_mem _ hX
    have hv_reach : lieExp (I := I₂) v ∈ sys.reachable 1 := by
      apply hball₁
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
      have hlt : 1 / δ₁ < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one (1 / δ₁)
      rw [one_div] at hlt; exact (inv_lt_comm₀ hm_pos hδ₁).mpr hlt
    have hv_all : ∀ k : ℤ, sys.autPow k (lieExp (I := I₂) v) ∈ sys.reachable 1 := by
      have hfix_pow : ∀ (r : ℕ), sys.autNatPow r (lieExp (I := I₂) v) = lieExp (I := I₂) v := by
        intro r; induction r with
        | zero => simp
        | succ r ih =>
          rw [sys.autNatPow_succ, ih, map_lieExp_lieAut I₂ sys.f₀]
          change lieExp (I := I₂) (ξ v) = lieExp (I := I₂) v
          rw [h𝔫_fix v hv_mem]
      intro k; rcases k with (r | r)
      · rw [Int.ofNat_eq_natCast, sys.autPow_natCast, hfix_pow]; exact hv_reach
      · rw [sys.autPow_negSucc]
        have hsym : (sys.autNatPow (r + 1)).symm (lieExp (I := I₂) v) = lieExp (I := I₂) v := by
          apply (sys.autNatPow (r + 1)).injective
          rw [(sys.autNatPow (r + 1)).apply_symm_apply, hfix_pow]
        rw [hsym]; exact hv_reach
    have hpow_reach : ∀ r : ℕ, lieExp (I := I₂) ((r : ℝ) • v) ∈ sys.reachable 1 := by
      intro r; induction r with
      | zero => simpa using sys.one_mem_reachable
      | succ r ih =>
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul,
          TauCeti.Lie.lieExp_add_of_lie_eq_zero (trivial_lie_zero 𝔤₂ 𝔤₂ _ _)]
        exact sys.mul_mem_reachable_one_of_forall_autPow hv_all
          ⟨lieExp (I := I₂) ((r : ℝ) • v), ih, rfl⟩
    have hm_eq : (m : ℝ) • v = X := by
      dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
    simpa [hm_eq] using hpow_reach m
  refine ⟨U, sys, 𝔥, 𝔫, [D], hR, h𝔫_le, h𝔫_ne_bot, h𝔫_ne_𝔥, h𝔫_ideal,
    List.cons_ne_nil D [], ?_, hDs_map, hdf₀, hN, ?_⟩
  · intro D' hD'; rw [List.mem_singleton] at hD'; exact hD' ▸ hD_ne
  · exact sys.subgroup_subset_reachable_one_of_exp_derivations hR 𝔥 𝔫 h𝔫_le h𝔫_ideal [D]
      hDs_map hdf₀ hN

end SolvableWitness

/-! ### 2. Dynamical Subgroups and Controllability (`Theorem theoremcontrol`) -/

/-- Unstable subgroup reachability (`main.tex:744-749`, `arXiv:2302.00145v6`): if `ℛ(1)` is open,
then `G⁺ ⊆ ℛ(1)`. -/
theorem LinearControlSystem.unstableSubgroup_subset_reachable_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) (hR : IsOpen (sys.reachable 1)) :
    (unstableSubgroup I sys.f₀ : Set G) ⊆ sys.reachable 1 := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let ξ := _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀
  have hmap : ξ.unstableSubalgebra.map ξ.toLieHom = ξ.unstableSubalgebra :=
    ξ.map_unstableSubalgebra_eq ξ ξ.toLieHom ξ.surjective (fun _ ↦ rfl)
  rw [unstableSubgroup_def]
  refine sys.subgroup_subset_reachable_one_of_closure_lieExp _ _ rfl
    (fun X hX ↦ ⟨?_, ?_⟩) ?_
  · rw [← hmap, LieSubalgebra.mem_map]; exact ⟨X, hX, rfl⟩
  · have hX' := hX
    rw [← hmap, LieSubalgebra.mem_map] at hX'
    obtain ⟨Y, hY, hYX⟩ := hX'
    change ξ.symm X ∈ ξ.unstableSubalgebra
    rw [← hYX]
    change ξ.symm (ξ Y) ∈ ξ.unstableSubalgebra
    rw [ξ.symm_apply_apply]
    exact hY
  · intro X hX
    have ht : Tendsto (fun k : ℕ ↦
        lieExp (I := I) ((((ξ.symm : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
          LeftInvariantDerivation I G) : Module.End ℝ (LeftInvariantDerivation I G)) ^ k) X))
        atTop (𝓝 (1 : G)) := by
      rw [← lieExp_zero (I := I) (G := G)]
      exact ((contMDiff_lieExp (I := I) (G := G)).continuous.tendsto 0).comp
        (LieEquiv.tendsto_symm_pow_zero_of_mem_unstable ξ hX)
    obtain ⟨k, hk⟩ := (ht.eventually (hR.mem_nhds sys.one_mem_reachable)).exists
    rw [← autNatPow_symm_lieExp I sys k X, sys.reachable_def] at hk
    rw [sys.reachable_def]
    change _ ∈ sys.toDiscreteControlSystem.reachable 1 at hk
    rw [DiscreteControlSystem.mem_reachable_iff] at hk ⊢
    obtain ⟨m, hm1, hkm⟩ := hk
    rw [← sys.reachableAt_def] at hkm
    refine ⟨k + m, by omega, ?_⟩
    rw [← sys.reachableAt_def, sys.reachableAt_one_add]
    exact ⟨1, sys.one_mem_reachableAt k, lieExp (I := I) X,
      ⟨(sys.autNatPow k).symm (lieExp (I := I) X), hkm,
        (sys.autNatPow k).apply_symm_apply _⟩, one_mul _⟩

/-- `Theorem teoG^+0` (`main.tex:740-750`, `arXiv:2302.00145v6`): on a connected solvable Lie
group `G`, if `ℛ(1)` is open, then `G⁺⁰ ⊆ ℛ(1)`. -/
theorem LinearControlSystem.centerUnstableSubgroup_subset_reachable_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    [LieAlgebra.IsSolvable (LeftInvariantDerivation I G)]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) (hR : IsOpen (sys.reachable 1)) :
    (centerUnstableSubgroup I sys.f₀ : Set G) ⊆ sys.reachable 1 := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let ξ := _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀
  have hG_plus : (unstableSubgroup I sys.f₀ : Set G) ⊆ sys.reachable 1 :=
    sys.unstableSubgroup_subset_reachable_one hR
  have hG_zero : (centerSubgroup I sys.f₀ : Set G) ⊆ sys.reachable 1 := by
    have hmap : ξ.centerSubalgebra.map ξ.toLieHom = ξ.centerSubalgebra :=
      ξ.map_centerSubalgebra_eq ξ ξ.toLieHom ξ.surjective (fun _ ↦ rfl)
    have : LieAlgebra.IsSolvable ξ.centerSubalgebra :=
      Function.Injective.lieAlgebra_isSolvable (f := ξ.centerSubalgebra.incl)
        Subtype.coe_injective
    rw [centerSubgroup_def]
    refine sys.center_subgroup_subset_reachable_one I hR ξ.centerSubalgebra le_rfl
      (fun X hX ↦ ⟨?_, ?_⟩)
    · rw [← hmap, LieSubalgebra.mem_map]; exact ⟨X, hX, rfl⟩
    · have hX' := hX
      rw [← hmap, LieSubalgebra.mem_map] at hX'
      obtain ⟨Y, hY, hYX⟩ := hX'
      change ξ.symm X ∈ ξ.centerSubalgebra
      rw [← hYX]
      change ξ.symm (ξ Y) ∈ ξ.centerSubalgebra
      rw [ξ.symm_apply_apply]
      exact hY
  have hG_zero_all : ∀ g ∈ centerSubgroup I sys.f₀, ∀ k : ℤ,
      sys.autPow k g ∈ sys.reachable 1 := fun g hg k ↦
    hG_zero (autPow_mem_of_map_eq sys (map_centerSubgroup_self I sys.f₀) hg k)
  rw [centerUnstableSubgroup_eq_mul]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact sys.mul_mem_reachable_one_of_forall_autPow (hG_zero_all b hb) ⟨a, hG_plus ha, rfl⟩

/-- Dual of `Theorem teoG^+0` (`main.tex:740-759`, `arXiv:2302.00145v6`): on a connected solvable
Lie group `G`, if `𝒞(1)` is open, then `G⁻⁰ ⊆ 𝒞(1)`. -/
theorem LinearControlSystem.centerStableSubgroup_subset_controllable_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    [LieAlgebra.IsSolvable (LeftInvariantDerivation I G)]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) (hC : IsOpen (sys.controllable 1)) :
    (centerStableSubgroup I sys.f₀ : Set G) ⊆ sys.controllable 1 := by
  have hR_rev : IsOpen (sys.reverse.reachable 1) := by rw [sys.reverse_reachable_one]; exact hC
  have hsub := sys.reverse.centerUnstableSubgroup_subset_reachable_one hR_rev
  rw [sys.reverse_reachable_one] at hsub
  have hsym : centerUnstableSubgroup I sys.reverse.f₀ = centerStableSubgroup I sys.f₀ := by
    have hf₀ : sys.reverse.f₀ = sys.f₀.symm := sys.reverse_f₀
    rw [hf₀, centerUnstableSubgroup_symm]
  rwa [hsym] at hsub

/-- Controllability via `G⁰ = G` (`Theorem theoremcontrol`, `main.tex:754-759`,
`arXiv:2302.00145v6`): a discrete-time linear control system on a connected solvable Lie group `G`
is controllable whenever `ℛ(1)` and `𝒞(1)` are open and `G⁰ = G`. -/
theorem LinearControlSystem.isControllable_of_isOpen_of_centerSubgroup_eq_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    [LieAlgebra.IsSolvable (LeftInvariantDerivation I G)]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    (hR : IsOpen (sys.reachable 1)) (hC : IsOpen (sys.controllable 1))
    (hG0 : centerSubgroup I sys.f₀ = ⊤) :
    sys.IsControllable := by
  have hcu_top : centerUnstableSubgroup I sys.f₀ = ⊤ := by
    rw [centerUnstableSubgroup_def, hG0, sup_eq_right.mpr le_top]
  have hcs_top : centerStableSubgroup I sys.f₀ = ⊤ := by
    rw [centerStableSubgroup_def, hG0, sup_eq_right.mpr le_top]
  have hR_univ : sys.reachable 1 = Set.univ := by
    apply Set.eq_univ_of_forall; intro g
    apply sys.centerUnstableSubgroup_subset_reachable_one hR
    rw [hcu_top]; trivial
  have hC_univ : sys.controllable 1 = Set.univ := by
    apply Set.eq_univ_of_forall; intro g
    apply sys.centerStableSubgroup_subset_controllable_one hC
    rw [hcs_top]; trivial
  rw [sys.isControllable_def, DiscreteControlSystem.isControllable_def]
  intro g
  ext h
  simp only [Set.mem_univ, iff_true]
  have hg : g ∈ sys.controllable 1 := by rw [hC_univ]; trivial
  have hh : h ∈ sys.reachable 1 := by rw [hR_univ]; trivial
  rw [sys.controllable_def, DiscreteControlSystem.mem_controllable_iff] at hg
  obtain ⟨k₁, hk₁, hgk₁⟩ := hg
  rw [DiscreteControlSystem.mem_controllableAt_iff] at hgk₁
  obtain ⟨u₁, hu₁⟩ := hgk₁
  rw [sys.reachable_def, DiscreteControlSystem.mem_reachable_iff] at hh
  obtain ⟨k₂, hk₂, hhk₂⟩ := hh
  rw [DiscreteControlSystem.mem_reachableAt_iff] at hhk₂
  obtain ⟨u₂, hu₂⟩ := hhk₂
  change h ∈ sys.toDiscreteControlSystem.reachable g
  rw [DiscreteControlSystem.mem_reachable_iff]
  refine ⟨k₂ + k₁, by omega, ?_⟩
  rw [DiscreteControlSystem.mem_reachableAt_iff]
  let w : ControlSeq U := fun j ↦ if j < k₁ then u₁ j else u₂ (j - k₁)
  refine ⟨w, ?_⟩
  have hw1 : sys.toDiscreteControlSystem.traj k₁ g w = sys.toDiscreteControlSystem.traj k₁ g u₁ :=
    sys.toDiscreteControlSystem.traj_eq_of_eq_lt k₁ g (fun j hj ↦ by simp [w, hj])
  have hw2 : shift k₁ w = u₂ := by
    funext j; simp only [shift_apply, w]
    rw [ite_eq_right_iff.mpr (fun (h : j + k₁ < k₁) ↦ by omega)]
    congr 1; omega
  rw [DiscreteControlSystem.traj_add, hw1, hu₁, hw2, hu₂]

/-- If every complex eigenvalue of `df₀` has modulus `1`, then `𝔤⁰ = 𝔤`
(`Theorem theoremcontrol`, `main.tex:754-759`, `arXiv:2302.00145v6`). -/
theorem LinearControlSystem.centerSubalgebra_eq_top_of_eigenvalues_norm_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    (hEig : ∀ α : ℂ,
      Module.End.HasEigenvalue
        (((_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).complexifiedMap :
          ℂ ⊗[ℝ] LeftInvariantDerivation I G →ₗ⁅ℂ⁆
            ℂ ⊗[ℝ] LeftInvariantDerivation I G).toLinearMap) α → ‖α‖ = 1) :
    (_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).centerSubalgebra = ⊤ := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let 𝔤 := LeftInvariantDerivation I G
  let ξ := _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀
  let f : Module.End ℂ (ℂ ⊗[ℝ] 𝔤) :=
    (ξ.complexifiedMap : ℂ ⊗[ℝ] 𝔤 →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] 𝔤).toLinearMap
  have hmax_bot : ∀ α : ℂ, ‖α‖ ≠ 1 → Module.End.maxGenEigenspace f α = ⊥ := by
    intro α hα
    rw [← Module.End.iSup_genEigenspace_eq, iSup_eq_bot]
    intro k
    by_contra hne
    have hgen : f.HasGenEigenvalue α k := Module.End.hasGenEigenvalue_iff.mpr hne
    exact hα (hEig α (Module.End.hasEigenvalue_of_hasGenEigenvalue hgen))
  have hunst_bot : ξ.unstableSubalgebra = ⊥ := by
    rw [eq_bot_iff]; intro X hX
    rw [LieEquiv.unstableSubalgebra_def] at hX
    have hsup : (⨆ α : {α : ℂ // 1 < ‖α‖}, Module.End.maxGenEigenspace f α.1) = ⊥ :=
      iSup_eq_bot.mpr fun ⟨α, hα⟩ ↦ hmax_bot α (ne_of_gt hα)
    change (1 : ℂ) ⊗ₜ[ℝ] X ∈ ⨆ α : {α : ℂ // 1 < ‖α‖}, Module.End.maxGenEigenspace f α.1 at hX
    rw [hsup, Submodule.mem_bot] at hX
    simpa only [TauCeti.realPart_one_tmul, map_zero, LieSubalgebra.mem_bot] using
      congrArg (TauCeti.realPart 𝔤) hX
  have hstab_bot : ξ.stableSubalgebra = ⊥ := by
    rw [eq_bot_iff]; intro X hX
    rw [LieEquiv.stableSubalgebra_def] at hX
    have hsup : (⨆ α : {α : ℂ // ‖α‖ < 1}, Module.End.maxGenEigenspace f α.1) = ⊥ :=
      iSup_eq_bot.mpr fun ⟨α, hα⟩ ↦ hmax_bot α (ne_of_lt hα)
    change (1 : ℂ) ⊗ₜ[ℝ] X ∈ ⨆ α : {α : ℂ // ‖α‖ < 1}, Module.End.maxGenEigenspace f α.1 at hX
    rw [hsup, Submodule.mem_bot] at hX
    simpa only [TauCeti.realPart_one_tmul, map_zero, LieSubalgebra.mem_bot] using
      congrArg (TauCeti.realPart 𝔤) hX
  have hall := ξ.iSup_unstable_center_stable
  rw [hunst_bot, hstab_bot] at hall
  simp only [LieSubalgebra.bot_toSubmodule, bot_sup_eq, sup_bot_eq] at hall
  ext X; simp only [LieSubalgebra.mem_top, iff_true]
  rw [← LieSubalgebra.mem_toSubmodule, hall]; trivial

/-- `Theorem theoremcontrol` (`main.tex:754-759`, `arXiv:2302.00145v6`): a discrete-time linear
control system on a connected solvable Lie group `G` is controllable whenever `ℛ(1)` and `𝒞(1)`
are open and every eigenvalue `α` of `df₀` satisfies `‖α‖ = 1`. -/
theorem LinearControlSystem.isControllable_of_isOpen_of_eigenvalues_norm_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    [LieAlgebra.IsSolvable (LeftInvariantDerivation I G)]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    (hR : IsOpen (sys.reachable 1)) (hC : IsOpen (sys.controllable 1))
    (hEig : ∀ α : ℂ,
      Module.End.HasEigenvalue
        (((_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).complexifiedMap :
          ℂ ⊗[ℝ] LeftInvariantDerivation I G →ₗ⁅ℂ⁆
            ℂ ⊗[ℝ] LeftInvariantDerivation I G).toLinearMap) α → ‖α‖ = 1) :
    sys.IsControllable :=
  sys.isControllable_of_isOpen_of_centerSubgroup_eq_top hR hC
    (centerSubgroup_eq_top_of_centerSubalgebra_eq_top I sys.f₀
      (sys.centerSubalgebra_eq_top_of_eigenvalues_norm_one hEig))

end SolvableControllability

end Papers.arxiv_2302_00145
