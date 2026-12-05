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

public import Papers.arxiv_2302_00145.CenterReachabilityBase

import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Subgroup.Embedded

/-!
# Reachability of Connected Nilpotent and Solvable Subgroups in `G⁰`

This module formalizes `Lemma G+0inreach` (`main.tex:600-709`) and `Proposition solvableteorema`
(`main.tex:732-736`) of Cavalheiro, Santana, Cossich, and Ayala, *Controllability of discrete-time
linear systems on solvable Lie groups* (`arXiv:2302.00145v6`):

* Center-subgroup reachability `N ⊆ ℛ(1)` for every connected `f₀`-invariant nilpotent Lie
  subgroup `N ⊆ G⁰` when `ℛ(1)` is open (`Lemma G+0inreach`, `main.tex:600-709`,
  `LinearControlSystem.center_nilpotent_subgroup_subset_reachable_one`);
* Center-subgroup reachability `H ⊆ ℛ(1)` for every connected `f₀`-invariant solvable Lie
  subgroup `H ⊆ G⁰` when `ℛ(1)` is open (`Proposition solvableteorema`, `main.tex:732-736`,
  `LinearControlSystem.center_subgroup_subset_reachable_one`, proved in full generality without
  requiring `df₀ = exp(D₁) ∘ ... ∘ exp(D_k)`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter
open scoped ContDiff Manifold Pointwise Topology

universe u

section CenterReachability

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private theorem autNatPow_lieExp_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (ιL : L →ₗ[ℝ] LeftInvariantDerivation I G) (ξ_L : L ≃ₗ⁅ℝ⁆ L)
    (hξ : ∀ Y : L, ιL (ξ_L Y) = _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀ (ιL Y))
    (s : ℕ) (Y : L) :
    sys.autNatPow s (lieExp (I := I) (ιL Y)) =
      lieExp (I := I) (ιL ((((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ s) Y)) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  induction s with
  | zero => simp
  | succ s ihs =>
    rw [sys.autNatPow_succ, ihs, map_lieExp_lieAut I sys.f₀, pow_succ', mul_apply_eq_comp]
    rw [← hξ]; rfl

private theorem autNatPow_symm_lieExp_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (ιL : L →ₗ[ℝ] LeftInvariantDerivation I G) (ξ_L : L ≃ₗ⁅ℝ⁆ L)
    (hξ : ∀ Y : L, ιL (ξ_L Y) = _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀ (ιL Y))
    (s : ℕ) (Y : L) :
    (sys.autNatPow s).symm (lieExp (I := I) (ιL Y)) =
      lieExp (I := I) (ιL ((((ξ_L.symm : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ s) Y)) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let ξ := _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀
  have hξ_symm : ∀ Z : L, ιL (ξ_L.symm Z) = ξ.symm (ιL Z) := fun Z ↦ by
    apply ξ.injective
    change ξ (ιL (ξ_L.symm Z)) = ξ (ξ.symm (ιL Z))
    rw [ξ.apply_symm_apply, ← hξ, ξ_L.apply_symm_apply]
  rw [autNatPow_symm_lieExp I sys s]; congr 1
  induction s generalizing Y with
  | zero => rfl
  | succ s ihs =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
    change ξ.symm _ = ιL (ξ_L.symm _); rw [hξ_symm, ihs]

private theorem combine_reach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (ιL : L →ₗ[ℝ] LeftInvariantDerivation I G)
    (K : Subgroup G) (hK_sub : (K : Set G) ⊆ sys.reachable 1)
    (hK_inv : ∀ k ∈ K, ∀ m : ℤ, sys.autPow m k ∈ K)
    (hprod : ∀ a b : L, ∃ k ∈ K,
      lieExp (I := I) (ιL a) * lieExp (I := I) (ιL b) = lieExp (I := I) (ιL (a + b)) * k)
    {a b : L} (ha : lieExp (I := I) (ιL a) ∈ sys.reachable 1)
    (hb : ∀ m : ℤ, sys.autPow m (lieExp (I := I) (ιL b)) ∈ sys.reachable 1) :
    lieExp (I := I) (ιL (a + b)) ∈ sys.reachable 1 := by
  obtain ⟨k, hk, hp⟩ := hprod a b
  have hab := sys.mul_mem_reachable_one_of_forall_autPow hb ⟨lieExp (I := I) (ιL a), ha, rfl⟩
  exact reach_of_eq_mul_of_mem sys K hK_sub hK_inv hab hk hp

private theorem sum_autPow_reach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (ιL : L →ₗ[ℝ] LeftInvariantDerivation I G) (ξ_L : L ≃ₗ⁅ℝ⁆ L)
    (hξ : ∀ Y : L, ιL (ξ_L Y) = _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀ (ιL Y))
    (K : Subgroup G) (hK_sub : (K : Set G) ⊆ sys.reachable 1)
    (hK_inv : ∀ k ∈ K, ∀ m : ℤ, sys.autPow m k ∈ K)
    (hK_conj : ∀ (Y : L) (k : G), k ∈ K →
      (lieExp (I := I) (ιL Y))⁻¹ * k * lieExp (I := I) (ιL Y) ∈ K)
    (hprod : ∀ a b : L, ∃ k ∈ K,
      lieExp (I := I) (ιL a) * lieExp (I := I) (ιL b) = lieExp (I := I) (ιL (a + b)) * k)
    (v : L) (hv : lieExp (I := I) (ιL v) ∈ sys.reachable 1) :
    ∃ τ : ℕ, 1 ≤ τ ∧ ∀ (m : ℕ) (n : ℕ → ℕ),
      (∀ r : ℕ, n r + τ ≤ n (r + 1)) →
      lieExp (I := I) (ιL (∑ r ∈ Finset.range m,
        (((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ (n r)) v)) ∈ sys.reachable 1 := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  have hpow_exp_fwd := autNatPow_lieExp_eq sys ιL ξ_L hξ
  have hv' := hv
  rw [sys.reachable_def, DiscreteControlSystem.mem_reachable_iff] at hv'
  obtain ⟨τ, hτ1, hvτ⟩ := hv'
  rw [← sys.reachableAt_def] at hvτ
  refine ⟨τ, hτ1, fun m n hgap ↦ ?_⟩
  let g : G := lieExp (I := I) (ιL v)
  let P : ℕ → G := Nat.rec 1 (fun r acc ↦ acc * sys.autNatPow (n r) g)
  have hP_reach : ∀ r : ℕ, P r ∈ sys.reachable 1 := by
    intro r; rcases r with _ | d
    · exact sys.one_mem_reachable
    · suffices h_at : ∀ d : ℕ, P (d + 1) ∈ sys.reachableAt (n d + τ) 1 by
        rw [sys.reachable_def, DiscreteControlSystem.mem_reachable_iff]
        refine ⟨n d + τ, by omega, ?_⟩
        rw [← sys.reachableAt_def]; exact h_at d
      intro d; induction d with
      | zero =>
        have hP1 : P (0 + 1) = sys.autNatPow (n 0) g := one_mul _
        rw [hP1, sys.reachableAt_one_add]
        exact ⟨1, sys.one_mem_reachableAt (n 0), sys.autNatPow (n 0) g, ⟨g, hvτ, rfl⟩, one_mul _⟩
      | succ d ihd =>
        have hP_succ : P (d + 2) = P (d + 1) * sys.autNatPow (n (d + 1)) g := rfl
        have hmono : P (d + 1) ∈ sys.reachableAt (n (d + 1)) 1 :=
          sys.reachableAt_one_mono (by omega : 1 ≤ n d + τ) (hgap d) ihd
        rw [hP_succ, sys.reachableAt_one_add]
        exact ⟨P (d + 1), hmono, sys.autNatPow (n (d + 1)) g, ⟨g, hvτ, rfl⟩, rfl⟩
  have hP_rel : ∀ r : ℕ, ∃ k ∈ K,
      P r = lieExp (I := I) (ιL (∑ q ∈ Finset.range r,
        (((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ (n q)) v)) * k := by
    intro r; induction r with
    | zero => exact ⟨1, K.one_mem, by simp [P]⟩
    | succ r ihr =>
      obtain ⟨k₁, hk₁, hPr⟩ := ihr
      have hP_s : P (r + 1) = P r * sys.autNatPow (n r) g := rfl
      let S_r : L := ∑ q ∈ Finset.range r,
        (((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ (n q)) v
      let T_r : L := (((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ (n r)) v
      have hTr_exp : sys.autNatPow (n r) g = lieExp (I := I) (ιL T_r) := hpow_exp_fwd (n r) v
      obtain ⟨k₂, hk₂, hprod2⟩ := hprod S_r T_r
      have hk₁' : (lieExp (I := I) (ιL T_r))⁻¹ * k₁ * lieExp (I := I) (ιL T_r) ∈ K :=
        hK_conj T_r k₁ hk₁
      refine ⟨k₂ * ((lieExp (I := I) (ιL T_r))⁻¹ * k₁ * lieExp (I := I) (ιL T_r)),
        K.mul_mem hk₂ hk₁', ?_⟩
      rw [hP_s, hPr, hTr_exp, Finset.sum_range_succ]
      rw [show (lieExp (I := I) (ιL S_r) * k₁) * lieExp (I := I) (ιL T_r) =
          (lieExp (I := I) (ιL S_r) * lieExp (I := I) (ιL T_r)) *
            ((lieExp (I := I) (ιL T_r))⁻¹ * k₁ * lieExp (I := I) (ιL T_r)) by group,
        hprod2]
      dsimp only [S_r, T_r]; group
  obtain ⟨k, hk, hPm⟩ := hP_rel m
  exact reach_of_eq_mul_of_mem sys K hK_sub hK_inv (hP_reach m) hk hPm

private theorem unitCircleLayer_reach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) (hR : IsOpen (sys.reachable 1))
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (ιL : L →ₗ[ℝ] LeftInvariantDerivation I G) (ξ_L : L ≃ₗ⁅ℝ⁆ L)
    (hξ : ∀ Y : L, ιL (ξ_L Y) = _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀ (ιL Y))
    (K : Subgroup G) (hK_sub : (K : Set G) ⊆ sys.reachable 1)
    (hK_inv : ∀ k ∈ K, ∀ m : ℤ, sys.autPow m k ∈ K)
    (hK_conj : ∀ (Y : L) (k : G), k ∈ K →
      (lieExp (I := I) (ιL Y))⁻¹ * k * lieExp (I := I) (ιL Y) ∈ K)
    (hprod : ∀ a b : L, ∃ k ∈ K,
      lieExp (I := I) (ιL a) * lieExp (I := I) (ιL b) = lieExp (I := I) (ιL (a + b)) * k) :
    ∀ (α : ℂ) (_ : ‖α‖ = 1) (j : ℕ) (Y : L),
      Y ∈ LieEquiv.unitCircleLayer ξ_L α j → lieExp (I := I) (ιL Y) ∈ sys.reachable 1 := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let ξ := _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀
  have hpow_exp_fwd := autNatPow_lieExp_eq sys ιL ξ_L hξ
  have hpow_exp_bwd := autNatPow_symm_lieExp_eq sys ιL ξ_L hξ
  have hcombine : ∀ {a b : L}, lieExp (I := I) (ιL a) ∈ sys.reachable 1 →
      (∀ m : ℤ, sys.autPow m (lieExp (I := I) (ιL b)) ∈ sys.reachable 1) →
      lieExp (I := I) (ιL (a + b)) ∈ sys.reachable 1 :=
    fun {_ _} ↦ combine_reach sys ιL K hK_sub hK_inv hprod
  intro α hα j
  induction j with
  | zero =>
    intro Y hY; rw [LieEquiv.unitCircleLayer_zero, Submodule.mem_bot] at hY
    subst hY; simpa using sys.one_mem_reachable
  | succ j ihj =>
    have hlayer_j_all : ∀ Z ∈ LieEquiv.unitCircleLayer ξ_L α j,
        ∀ m : ℤ, sys.autPow m (lieExp (I := I) (ιL Z)) ∈ sys.reachable 1 := by
      intro Z hZ m; rcases m with (r | r)
      · rw [Int.ofNat_eq_natCast, sys.autPow_natCast, hpow_exp_fwd]
        apply ihj; induction r with
        | zero => simpa using hZ
        | succ r ihr =>
          rw [pow_succ', mul_apply_eq_comp]
          exact (LieEquiv.map_mem_unitCircleLayer_iff ξ_L α j _).mpr ihr
      · rw [sys.autPow_negSucc, hpow_exp_bwd]
        apply ihj; induction (r + 1) with
        | zero => simpa using hZ
        | succ s ihs =>
          rw [pow_succ', mul_apply_eq_comp, ← LieEquiv.map_mem_unitCircleLayer_iff ξ_L α j]
          simpa using ihs
    intro Y hY
    have hcont_smul : Continuous (fun t : ℝ ↦ t • ιL Y) := continuous_id.smul continuous_const
    have ht0 : Tendsto (fun t : ℝ ↦ lieExp (I := I) (t • ιL Y)) (𝓝 0) (𝓝 1) := by
      rw [← lieExp_zero (I := I) (G := G)]
      refine ((contMDiff_lieExp (I := I) (G := G)).continuous.tendsto 0).comp ?_
      simpa using hcont_smul.tendsto 0
    obtain ⟨δ₁, hδ₁, hball_v⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (ht0 (hR.mem_nhds sys.one_mem_reachable))
    let m : ℕ := Nat.floor (1 / δ₁) + 1
    have hm1 : 1 ≤ m := Nat.le_add_left 1 _
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let v : L := ((m : ℝ)⁻¹) • Y
    have hv_reach : lieExp (I := I) (ιL v) ∈ sys.reachable 1 := by
      rw [show ιL v = (m : ℝ)⁻¹ • ιL Y by simp [v]]
      apply hball_v
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
      have hlt : 1 / δ₁ < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one (1 / δ₁)
      rw [one_div] at hlt; rw [inv_lt_comm₀ hm_pos hδ₁]; exact hlt
    obtain ⟨τ, hτ1, hsum_reach⟩ :=
      sum_autPow_reach sys ιL ξ_L hξ K hK_sub hK_inv hK_conj hprod v hv_reach
    have hsum_v : (∑ _ ∈ Finset.range m, v) = Y := by
      rw [Finset.sum_const, Finset.card_range]
      simp [v, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hm_pos.ne']
    by_cases hα_im : α.im = 0
    · let n : ℕ → ℕ := fun r ↦ 2 * τ * r
      have hgap : ∀ r : ℕ, n r + τ ≤ n (r + 1) := fun r ↦ by dsimp only [n]; nlinarith
      let S_m : L := ∑ r ∈ Finset.range m,
        (((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ (n r)) v
      have hSm_reach : lieExp (I := I) (ιL S_m) ∈ sys.reachable 1 := hsum_reach m n hgap
      have hα_re_sq : α.re ^ 2 = 1 := by
        have hnsq := congrArg (· ^ 2) hα
        rw [Complex.sq_norm, Complex.normSq_apply, hα_im, one_pow] at hnsq; linarith
      have hv_mem : v ∈ LieEquiv.unitCircleLayer ξ_L α (j + 1) := Submodule.smul_mem _ _ hY
      let u_term : ℕ → L := fun r ↦
        (((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ (n r)) v - v
      have hu_mem : ∀ r : ℕ, u_term r ∈ LieEquiv.unitCircleLayer ξ_L α j := fun r ↦ by
        have h1 := LieEquiv.pow_sub_real_smul_mem_unitCircleLayer ξ_L hα_im hv_mem (n r)
        have hpow1 : α.re ^ (n r) = 1 := by
          have : n r = 2 * (τ * r) := by dsimp only [n]; ring
          rw [this, pow_mul, hα_re_sq, one_pow]
        simpa [u_term, hpow1] using h1
      let u' : L := ∑ r ∈ Finset.range m, u_term r
      have hu'_mem : u' ∈ LieEquiv.unitCircleLayer ξ_L α j :=
        Submodule.sum_mem _ fun r _ ↦ hu_mem r
      have hSm_eq : S_m = Y + u' := by
        calc S_m = (∑ _ ∈ Finset.range m, v) + u' := by
              dsimp only [S_m, u', u_term]; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ ?_; abel
          _ = Y + u' := by rw [hsum_v]
      have hY_eq : Y = S_m + (-u') := by rw [hSm_eq]; abel
      rw [hY_eq]
      exact hcombine hSm_reach (hlayer_j_all (-u') (Submodule.neg_mem _ hu'_mem))
    · let ξop := ‖(ξ : LeftInvariantDerivation I G →ₗ[ℝ]
        LeftInvariantDerivation I G).toContinuousLinearMap‖
      let C : ℝ := (1 + |α.re| / |α.im|) + (1 / |α.im|) * ξop
      have hC0 : 0 ≤ C := by positivity
      have hC_le : ∀ (c : ℂ) (x : L),
          ‖ιL (LieEquiv.unitCircleComplexAction ξ_L α c x)‖ ≤ C * ‖c‖ * ‖ιL x‖ :=
        unitCircleComplexAction_norm_le sys.f₀ ιL ξ_L hξ ξop
          (fun w ↦ (ξ : LeftInvariantDerivation I G →ₗ[ℝ]
            LeftInvariantDerivation I G).toContinuousLinearMap.le_opNorm w) α
      obtain ⟨δ, hδ, hball_g⟩ := Metric.nhds_basis_ball.mem_iff.mp
        ((contMDiff_lieExp (I := I) (G := G)).continuous.continuousAt
          (x := (0 : LeftInvariantDerivation I G))
          (by rw [lieExp_zero]; exact hR.mem_nhds sys.one_mem_reachable))
      let ε : ℝ := δ / ((m : ℝ) * (C * ‖ιL v‖ + 1) * (C + 1) + 1)
      have hε : 0 < ε := by positivity
      have hex_n : ∀ N₀ : ℕ, ∃ n : ℕ, N₀ + τ ≤ n ∧ ‖α ^ n - 1‖ < ε := fun N₀ ↦ by
        obtain ⟨n, hn1, hn2⟩ := exists_tendsto_circle_pow_one hα hε (N₀ + τ)
        exact ⟨n, by omega, hn2⟩
      let n : ℕ → ℕ := Nat.rec (hex_n 0).choose (fun _ prev ↦ (hex_n prev).choose)
      have hgap : ∀ r : ℕ, n r + τ ≤ n (r + 1) := fun r ↦ (hex_n (n r)).choose_spec.1
      have hn_close : ∀ r : ℕ, ‖α ^ (n r) - 1‖ < ε := fun r ↦ by
        cases r with
        | zero => exact (hex_n 0).choose_spec.2
        | succ r => exact (hex_n (n r)).choose_spec.2
      let S_m : L := ∑ r ∈ Finset.range m,
        (((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ (n r)) v
      have hSm_reach : lieExp (I := I) (ιL S_m) ∈ sys.reachable 1 := hsum_reach m n hgap
      have hv_mem : v ∈ LieEquiv.unitCircleLayer ξ_L α (j + 1) := Submodule.smul_mem _ _ hY
      let u_term : ℕ → L := fun r ↦
        (((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ (n r)) v -
          LieEquiv.unitCircleComplexAction ξ_L α (α ^ (n r)) v
      have hu_mem : ∀ r : ℕ, u_term r ∈ LieEquiv.unitCircleLayer ξ_L α j := fun r ↦
        LieEquiv.pow_sub_unitCircleComplexAction_mem ξ_L hα hα_im hv_mem (n r)
      let u' : L := ∑ r ∈ Finset.range m, u_term r
      have hu'_mem : u' ∈ LieEquiv.unitCircleLayer ξ_L α j :=
        Submodule.sum_mem _ fun r _ ↦ hu_mem r
      let W : L := ∑ r ∈ Finset.range m,
        LieEquiv.unitCircleComplexAction ξ_L α (α ^ (n r) - 1) v
      have hSm_eq : S_m = Y + W + u' := by
        have hsum_act : (∑ r ∈ Finset.range m,
            LieEquiv.unitCircleComplexAction ξ_L α (α ^ (n r)) v) = Y + W := by
          rw [← hsum_v, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hsub_act := LieEquiv.unitCircleComplexAction_add ξ_L α 1 (α ^ (n r) - 1) v
          rw [LieEquiv.unitCircleComplexAction_one, add_sub_cancel] at hsub_act
          exact hsub_act
        calc S_m = (∑ r ∈ Finset.range m,
                LieEquiv.unitCircleComplexAction ξ_L α (α ^ (n r)) v) + u' := by
              dsimp only [S_m, u', u_term]; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ ?_; abel
          _ = Y + W + u' := by rw [hsum_act]
      have hW_norm : ‖ιL (-W)‖ * (C + 1) < δ := by
        rw [map_neg, norm_neg]
        have hW_coe : ιL W =
            ∑ r ∈ Finset.range m, ιL (LieEquiv.unitCircleComplexAction ξ_L α (α ^ (n r) - 1) v) :=
          map_sum ιL _ _
        rw [hW_coe]
        have hterm_le : ∀ r ∈ Finset.range m,
            ‖ιL (LieEquiv.unitCircleComplexAction ξ_L α (α ^ (n r) - 1) v)‖ ≤
              C * ε * ‖ιL v‖ := fun r _ ↦
          (hC_le _ _).trans (by gcongr; exact (hn_close r).le)
        have hW_le : ‖∑ r ∈ Finset.range m,
              ιL (LieEquiv.unitCircleComplexAction ξ_L α (α ^ (n r) - 1) v)‖ ≤
            (m : ℝ) * (C * ε * ‖ιL v‖) := by
          calc ‖∑ r ∈ Finset.range m,
                  ιL (LieEquiv.unitCircleComplexAction ξ_L α (α ^ (n r) - 1) v)‖
              ≤ ∑ r ∈ Finset.range m,
                  ‖ιL (LieEquiv.unitCircleComplexAction ξ_L α (α ^ (n r) - 1) v)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _ ∈ Finset.range m, (C * ε * ‖ιL v‖) := Finset.sum_le_sum hterm_le
            _ = (m : ℝ) * (C * ε * ‖ιL v‖) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hprod_lt : (m : ℝ) * (C * ε * ‖ιL v‖) * (C + 1) < δ := by
          rw [show (m : ℝ) * (C * ε * ‖ιL v‖) * (C + 1) =
              ε * ((m : ℝ) * (C * ‖ιL v‖) * (C + 1)) by ring]
          have hlt2 : (m : ℝ) * (C * ‖ιL v‖) * (C + 1) <
              (m : ℝ) * (C * ‖ιL v‖ + 1) * (C + 1) + 1 := by
            have : 0 < (m : ℝ) * 1 * (C + 1) + 1 := by positivity
            nlinarith
          calc ε * ((m : ℝ) * (C * ‖ιL v‖) * (C + 1))
              < ε * ((m : ℝ) * (C * ‖ιL v‖ + 1) * (C + 1) + 1) :=
                mul_lt_mul_of_pos_left hlt2 hε
            _ = δ := by dsimp only [ε]; field_simp
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hW_le (by positivity)) hprod_lt
      have hW_mem : -W ∈ LieEquiv.unitCircleLayer ξ_L α (j + 1) := by
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r _ ↦ ?_)
        let c_r := α ^ (n r) - 1
        have hact : LieEquiv.unitCircleComplexAction ξ_L α c_r v =
            (c_r.re - c_r.im * α.re / α.im) • v + (c_r.im / α.im) • ξ_L v := by
          simp [LieEquiv.unitCircleComplexAction_def]
        rw [hact]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv_mem)
          (Submodule.smul_mem _ _
            ((LieEquiv.map_mem_unitCircleLayer_iff ξ_L α (j + 1) v).mpr hv_mem))
      have hact_reach : ∀ (c : ℂ), ‖c‖ = 1 →
          lieExp (I := I) (ιL (LieEquiv.unitCircleComplexAction ξ_L α c (-W))) ∈
            sys.reachable 1 := fun c hc ↦ by
        apply hball_g; rw [Metric.mem_ball, dist_zero_right]
        have h1 := hC_le c (-W); rw [hc, mul_one] at h1
        have h2 : C * ‖ιL (-W)‖ ≤ ‖ιL (-W)‖ * (C + 1) := by
          nlinarith [norm_nonneg (ιL (-W))]
        exact lt_of_le_of_lt (h1.trans h2) hW_norm
      have hnegW_all : ∀ s : ℤ,
          sys.autPow s (lieExp (I := I) (ιL (-W))) ∈ sys.reachable 1 := by
        intro s; rcases s with (k | r)
        · rw [Int.ofNat_eq_natCast, sys.autPow_natCast, hpow_exp_fwd]
          let A_k := LieEquiv.unitCircleComplexAction ξ_L α (α ^ k) (-W)
          let B_k := (((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) (-W) - A_k
          have hBk_mem : B_k ∈ LieEquiv.unitCircleLayer ξ_L α j :=
            LieEquiv.pow_sub_unitCircleComplexAction_mem ξ_L hα hα_im hW_mem k
          have heq : (((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) (-W) = A_k + B_k := by
            dsimp only [B_k]; abel
          rw [heq]
          exact hcombine (hact_reach (α ^ k) (by simp [hα])) (hlayer_j_all B_k hBk_mem)
        · rw [sys.autPow_negSucc, hpow_exp_bwd]
          let k := r + 1
          let Z : L := (((ξ_L.symm : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) (-W)
          have hZ_mem : Z ∈ LieEquiv.unitCircleLayer ξ_L α (j + 1) := by
            dsimp only [Z]; induction k with
            | zero => simpa using hW_mem
            | succ s ihs =>
              rw [pow_succ', mul_apply_eq_comp,
                ← LieEquiv.map_mem_unitCircleLayer_iff ξ_L α (j + 1)]
              simpa using ihs
          have hξZ : (((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ k) Z = -W := by
            dsimp only [Z]; induction k with
            | zero => simp
            | succ s ihs =>
              rw [pow_succ, mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
              change (((ξ_L : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ s)
                (ξ_L (ξ_L.symm ((((ξ_L.symm : L →ₗ⁅ℝ⁆ L) : Module.End ℝ L) ^ s) (-W)))) = -W
              rw [ξ_L.apply_symm_apply, ihs]
          let A_k := LieEquiv.unitCircleComplexAction ξ_L α (α ^ k) Z
          let B_k := -W - A_k
          have hBk_mem : B_k ∈ LieEquiv.unitCircleLayer ξ_L α j := by
            have h1 := LieEquiv.pow_sub_unitCircleComplexAction_mem ξ_L hα hα_im hZ_mem k
            rwa [hξZ] at h1
          let A'_k := LieEquiv.unitCircleComplexAction ξ_L α (α⁻¹ ^ k) (-W)
          let C_k := Z - A'_k
          have hCk_mem : C_k ∈ LieEquiv.unitCircleLayer ξ_L α j := by
            have hmul_sub := LieEquiv.unitCircleComplexAction_mul_sub_mem ξ_L hα hα_im hZ_mem
              (α⁻¹ ^ k) (α ^ k)
            have hinv_mul : α⁻¹ ^ k * α ^ k = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by simp [hα])), one_pow]
            rw [hinv_mul, LieEquiv.unitCircleComplexAction_one] at hmul_sub
            have hmul_sub' : Z - LieEquiv.unitCircleComplexAction ξ_L α (α⁻¹ ^ k) A_k ∈
                LieEquiv.unitCircleLayer ξ_L α j := by
              simpa [neg_sub] using Submodule.neg_mem _ hmul_sub
            have hlin : LieEquiv.unitCircleComplexAction ξ_L α (α⁻¹ ^ k) (-W) -
                LieEquiv.unitCircleComplexAction ξ_L α (α⁻¹ ^ k) A_k =
                LieEquiv.unitCircleComplexAction ξ_L α (α⁻¹ ^ k) B_k := by
              simp only [LieEquiv.unitCircleComplexAction_def, LinearMap.add_apply,
                LinearMap.smul_apply, LinearMap.id_apply, B_k, map_sub]
            have hBk_act : LieEquiv.unitCircleComplexAction ξ_L α (α⁻¹ ^ k) B_k ∈
                LieEquiv.unitCircleLayer ξ_L α j := by
              simp only [LieEquiv.unitCircleComplexAction_def, LinearMap.add_apply,
                LinearMap.smul_apply, LinearMap.id_apply]
              exact Submodule.add_mem _ (Submodule.smul_mem _ _ hBk_mem)
                (Submodule.smul_mem _ _
                  ((LieEquiv.map_mem_unitCircleLayer_iff ξ_L α j B_k).mpr hBk_mem))
            have hdiff_eq : C_k =
                (Z - LieEquiv.unitCircleComplexAction ξ_L α (α⁻¹ ^ k) A_k) -
                (LieEquiv.unitCircleComplexAction ξ_L α (α⁻¹ ^ k) (-W) -
                  LieEquiv.unitCircleComplexAction ξ_L α (α⁻¹ ^ k) A_k) := by
              dsimp only [C_k, A'_k]; abel
            rw [hdiff_eq, hlin]; exact Submodule.sub_mem _ hmul_sub' hBk_act
          have heqZ : Z = A'_k + C_k := by dsimp only [C_k]; abel
          change lieExp (I := I) (ιL Z) ∈ sys.reachable 1
          rw [heqZ]
          exact hcombine (hact_reach (α⁻¹ ^ k) (by simp [hα])) (hlayer_j_all C_k hCk_mem)
      have hYW_reach : lieExp (I := I) (ιL (Y + W)) ∈ sys.reachable 1 := by
        have heq : Y + W = S_m + (-u') := by rw [hSm_eq]; abel
        rw [heq]; exact hcombine hSm_reach (hlayer_j_all (-u') (Submodule.neg_mem _ hu'_mem))
      have hY_eq : Y = (Y + W) + (-W) := by abel
      rw [hY_eq]; exact hcombine hYW_reach hnegW_all

private theorem centerSubalgebra_image_reach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) (hR : IsOpen (sys.reachable 1))
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (ιL : L →ₗ[ℝ] LeftInvariantDerivation I G) (ξ_L : L ≃ₗ⁅ℝ⁆ L)
    (hξ : ∀ Y : L, ιL (ξ_L Y) = _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀ (ιL Y))
    (K : Subgroup G) (hK_sub : (K : Set G) ⊆ sys.reachable 1)
    (hK_inv : ∀ k ∈ K, ∀ m : ℤ, sys.autPow m k ∈ K)
    (hK_conj : ∀ (Y : L) (k : G), k ∈ K →
      (lieExp (I := I) (ιL Y))⁻¹ * k * lieExp (I := I) (ιL Y) ∈ K)
    (hprod : ∀ a b : L, ∃ k ∈ K,
      lieExp (I := I) (ιL a) * lieExp (I := I) (ιL b) = lieExp (I := I) (ιL (a + b)) * k) :
    ∀ Y ∈ ξ_L.centerSubalgebra, lieExp (I := I) (ιL Y) ∈ sys.reachable 1 := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  have hpow_exp_fwd := autNatPow_lieExp_eq sys ιL ξ_L hξ
  have hpow_exp_bwd := autNatPow_symm_lieExp_eq sys ιL ξ_L hξ
  have hcombine : ∀ {a b : L}, lieExp (I := I) (ιL a) ∈ sys.reachable 1 →
      (∀ m : ℤ, sys.autPow m (lieExp (I := I) (ιL b)) ∈ sys.reachable 1) →
      lieExp (I := I) (ιL (a + b)) ∈ sys.reachable 1 :=
    fun {_ _} ↦ combine_reach sys ιL K hK_sub hK_inv hprod
  have hlayer : ∀ (α : ℂ) (_ : ‖α‖ = 1) (j : ℕ) (Y : L),
      Y ∈ LieEquiv.unitCircleLayer ξ_L α j → lieExp (I := I) (ιL Y) ∈ sys.reachable 1 :=
    unitCircleLayer_reach sys hR ιL ξ_L hξ K hK_sub hK_inv hK_conj hprod
  intro Y hY
  have hall : ∀ m : ℤ, sys.autPow m (lieExp (I := I) (ιL Y)) ∈ sys.reachable 1 := by
    have hY_sup := LieEquiv.center_le_iSup_unitCircleLayer ξ_L hY
    clear hY
    induction hY_sup using Submodule.iSup_induction' with
    | zero =>
      intro m; simp only [map_zero, lieExp_zero]
      rcases m with (r | r) <;>
        simp [sys.autPow_natCast, sys.autPow_negSucc, sys.one_mem_reachable]
    | add a b _ _ ha hb =>
      intro m; rcases m with (r | r)
      · rw [Int.ofNat_eq_natCast, sys.autPow_natCast, hpow_exp_fwd, map_add]
        refine hcombine ?_ ?_
        · have h := ha (r : ℤ); rwa [sys.autPow_natCast, hpow_exp_fwd] at h
        · intro s
          have h := hb (s + (r : ℤ))
          rw [sys.autPow_add, sys.autPow_natCast, hpow_exp_fwd] at h; exact h
      · rw [sys.autPow_negSucc, hpow_exp_bwd, map_add]
        refine hcombine ?_ ?_
        · have h := ha (Int.negSucc r); rwa [sys.autPow_negSucc, hpow_exp_bwd] at h
        · intro s
          have h := hb (s + Int.negSucc r)
          rw [sys.autPow_add, sys.autPow_negSucc, hpow_exp_bwd] at h; exact h
    | mem p Z hZ =>
      intro m; rcases m with (r | r)
      · rw [Int.ofNat_eq_natCast, sys.autPow_natCast, hpow_exp_fwd]
        apply hlayer p.1.1 p.1.2 p.2; induction r with
        | zero => simpa using hZ
        | succ r ihr =>
          rw [pow_succ', mul_apply_eq_comp]
          exact (LieEquiv.map_mem_unitCircleLayer_iff ξ_L p.1.1 p.2 _).mpr ihr
      · rw [sys.autPow_negSucc, hpow_exp_bwd]
        apply hlayer p.1.1 p.1.2 p.2; induction (r + 1) with
        | zero => simpa using hZ
        | succ s ihs =>
          rw [pow_succ', mul_apply_eq_comp, ← LieEquiv.map_mem_unitCircleLayer_iff ξ_L p.1.1 p.2]
          simpa using ihs
  simpa using hall 0

private theorem derivedSeries_prod_lieExp_coset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
    [LieGroup I ∞ G] [T2Space G]
    (𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) (i : ℕ)
    (a b : LieAlgebra.derivedSeries ℝ 𝔫 i) :
    ∃ k ∈ (Subgroup.closure (lieExp (I := I) ''
        (derivedAmb I 𝔫 (i + 1) : Set (LeftInvariantDerivation I G)))).topologicalClosure,
      lieExp (I := I) ((a : 𝔫) : LeftInvariantDerivation I G) *
        lieExp (I := I) ((b : 𝔫) : LeftInvariantDerivation I G) =
        lieExp (I := I)
          ((((a + b : LieAlgebra.derivedSeries ℝ 𝔫 i) : 𝔫) :
            LeftInvariantDerivation I G)) * k := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let 𝔤 := LeftInvariantDerivation I G
  let H₀ : Subgroup G := (Subgroup.closure (lieExp (I := I) '' (𝔫 : Set 𝔤))).topologicalClosure
  have hH₀_closed : IsClosed (H₀ : Set G) := isClosed_closure
  let dH₀ := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH₀_closed
  let 𝔥₀ := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) H₀).toSubmodule
  let _ : ChartedSpace 𝔥₀ H₀ := dH₀.chartedSpace
  let _ : LieGroup 𝓘(ℝ, 𝔥₀) ∞ H₀ := dH₀.lieGroup
  have hH₀_t2 : T2Space H₀ := inferInstance
  let ι : H₀ →ₜ* G := ⟨H₀.subtype, continuous_subtype_val⟩
  have hlift_H₀ : ∀ X ∈ 𝔫, ∃ X_H : LeftInvariantDerivation 𝓘(ℝ, 𝔥₀) H₀,
      ι.lieMap (I := 𝓘(ℝ, 𝔥₀)) (I' := I) X_H = X := by
    intro X hX
    let γ : ℝ → H₀ := fun t ↦
      ⟨lieExp (I := I) (t • X),
        subset_closure (Subgroup.subset_closure ⟨t • X, 𝔫.smul_mem t hX, rfl⟩)⟩
    have hγ_cont : Continuous γ :=
      ((contMDiff_lieExp (I := I) (G := G)).continuous.comp
        (continuous_id.smul continuous_const)).subtype_mk _
    let φ₁ : Multiplicative ℝ →ₜ* H₀ :=
      { toFun := fun x ↦ γ (Multiplicative.toAdd x)
        map_one' := Subtype.ext (by simp [γ])
        map_mul' := fun x y ↦ Subtype.ext (by
          change lieExp (I := I) ((Multiplicative.toAdd x + Multiplicative.toAdd y) • X) =
            lieExp (I := I) (Multiplicative.toAdd x • X) *
              lieExp (I := I) (Multiplicative.toAdd y • X)
          rw [add_smul, TauCeti.Lie.lieExp_add_of_lie_eq_zero (by simp [smul_lie, lie_smul])])
        continuous_toFun := hγ_cont.comp continuous_toAdd }
    let X_H := (oneParameterSubgroupEquiv (I := 𝓘(ℝ, 𝔥₀))).symm φ₁
    refine ⟨X_H, ?_⟩
    apply (oneParameterSubgroupEquiv (I := I)).injective
    ext x : 1
    simp only [oneParameterSubgroupEquiv_apply]
    have h1 := DFunLike.congr_fun
      ((oneParameterSubgroupEquiv (I := 𝓘(ℝ, 𝔥₀))).apply_symm_apply φ₁) x
    have h1' : ((oneParameterSubgroup (I := 𝓘(ℝ, 𝔥₀)) X_H x : H₀) : G) =
        lieExp (I := I) (Multiplicative.toAdd x • X) := by
      dsimp only [X_H]
      rw [oneParameterSubgroupEquiv_apply] at h1
      exact congrArg Subtype.val h1
    rw [← ofAdd_toAdd x, oneParameterSubgroup_apply, oneParameterSubgroup_apply,
      ← map_smul, ← ι.map_lieExp (I := 𝓘(ℝ, 𝔥₀)) (I' := I)]
    rw [← ofAdd_toAdd x, oneParameterSubgroup_apply] at h1'
    exact h1'
  let K_next : Subgroup G :=
    (Subgroup.closure (lieExp (I := I) '' (derivedAmb I 𝔫 (i + 1) : Set 𝔤))).topologicalClosure
  let K_H : Subgroup H₀ := K_next.subgroupOf H₀
  have hK_H_closed : IsClosed (K_H : Set H₀) := isClosed_closure.preimage continuous_subtype_val
  have hK_H_norm : K_H.Normal := ⟨fun k hk g ↦
    conj_lieExp_derivedSeries_mem I 𝔫 i g.1 g.2 k.1 hk⟩
  obtain ⟨a_H, ha_H⟩ := hlift_H₀ ((a : 𝔫) : 𝔤) a.1.2
  obtain ⟨b_H, hb_H⟩ := hlift_H₀ ((b : 𝔫) : 𝔤) b.1.2
  have hbr_mem : ⁅a_H, b_H⁆ ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, 𝔥₀)) K_H := by
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hK_H_closed]; intro t
    change ι (lieExp (I := 𝓘(ℝ, 𝔥₀)) (G := H₀) (t • ⁅a_H, b_H⁆)) ∈ K_next
    rw [ι.map_lieExp (I := 𝓘(ℝ, 𝔥₀)) (I' := I), map_smul, LieHom.map_lie, ha_H, hb_H]
    have hbr_in : t • ⁅((a : 𝔫) : 𝔤), ((b : 𝔫) : 𝔤)⁆ ∈ derivedAmb I 𝔫 (i + 1) := by
      rw [mem_derivedAmb I]
      refine ⟨t • ⁅(a : 𝔫), (b : 𝔫)⁆, ?_, by simp⟩
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      exact Submodule.smul_mem _ t (LieSubmodule.lie_mem_lie a.2 b.2)
    exact subset_closure (Subgroup.subset_closure ⟨_, hbr_in, rfl⟩)
  obtain ⟨k_H, hk_H, hprod_H⟩ :=
    lieExp_add_mem_leftCoset_of_lie_mem 𝓘(ℝ, 𝔥₀) K_H hK_H_closed hbr_mem
  have hval_prod := congrArg (Subtype.val : H₀ → G) hprod_H
  have h_a1 : ((lieExp (I := 𝓘(ℝ, 𝔥₀)) (G := H₀) a_H : H₀) : G) =
      lieExp (I := I) ((a : 𝔫) : 𝔤) := by
    change ι (lieExp (I := 𝓘(ℝ, 𝔥₀)) (G := H₀) a_H) = _
    rw [ι.map_lieExp (I := 𝓘(ℝ, 𝔥₀)) (I' := I), ha_H]
  have h_b1 : ((lieExp (I := 𝓘(ℝ, 𝔥₀)) (G := H₀) b_H : H₀) : G) =
      lieExp (I := I) ((b : 𝔫) : 𝔤) := by
    change ι (lieExp (I := 𝓘(ℝ, 𝔥₀)) (G := H₀) b_H) = _
    rw [ι.map_lieExp (I := 𝓘(ℝ, 𝔥₀)) (I' := I), hb_H]
  have h_ab1 : ((lieExp (I := 𝓘(ℝ, 𝔥₀)) (G := H₀) (a_H + b_H) : H₀) : G) =
      lieExp (I := I) ((((a + b : LieAlgebra.derivedSeries ℝ 𝔫 i) : 𝔫) : 𝔤)) := by
    change ι (lieExp (I := 𝓘(ℝ, 𝔥₀)) (G := H₀) (a_H + b_H)) = _
    rw [ι.map_lieExp (I := 𝓘(ℝ, 𝔥₀)) (I' := I), map_add, ha_H, hb_H]; rfl
  simp only [Subgroup.coe_mul, h_a1, h_b1, h_ab1] at hval_prod
  exact ⟨(k_H : G), hk_H, hval_prod⟩

/-- `Proposition solvableteorema` (`main.tex:732-736`, generalizing `Lemma G+0inreach` at
`main.tex:600-709`, `arXiv:2302.00145v6`): if `ℛ(1)` is open, then every connected `f₀`-invariant
solvable Lie subgroup `H ⊆ G⁰` (represented by its `df₀`-invariant solvable Lie subalgebra
`𝔫 ≤ (lieAut I sys.f₀).centerSubalgebra`) is contained in `ℛ(1)`, without requiring
`df₀ = exp(D₁) ∘ ... ∘ exp(D_k)`. -/
theorem LinearControlSystem.center_subgroup_subset_reachable_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) (hR : IsOpen (sys.reachable 1))
    (𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) [LieAlgebra.IsSolvable 𝔫]
    (h𝔫_center : 𝔫 ≤ (_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).centerSubalgebra)
    (h𝔫_inv : ∀ X ∈ 𝔫, _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀ X ∈ 𝔫 ∧
      (_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).symm X ∈ 𝔫) :
    (Subgroup.closure
      (lieExp (I := I) '' (𝔫 : Set (LeftInvariantDerivation I G))) : Set G) ⊆
      sys.reachable 1 := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let 𝔤 := LeftInvariantDerivation I G
  let ξ := _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀
  let N_sub : ℕ → Subgroup G :=
    fun i ↦ Subgroup.closure (lieExp (I := I) '' (derivedAmb I 𝔫 i : Set 𝔤))
  let K_sub : ℕ → Subgroup G := fun i ↦ (N_sub i).topologicalClosure
  have : FiniteDimensional ℝ 𝔫 := inferInstance
  let ξ_𝔫 : 𝔫 ≃ₗ⁅ℝ⁆ 𝔫 :=
    { toFun := fun X ↦ ⟨ξ X.1, (h𝔫_inv X.1 X.2).1⟩
      invFun := fun X ↦ ⟨ξ.symm X.1, (h𝔫_inv X.1 X.2).2⟩
      left_inv := fun X ↦ Subtype.ext (ξ.symm_apply_apply X.1)
      right_inv := fun X ↦ Subtype.ext (ξ.apply_symm_apply X.1)
      map_add' := fun a b ↦ Subtype.ext (map_add ξ a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (map_smul ξ r a.1)
      map_lie' := fun {a b} ↦ Subtype.ext (LieEquiv.map_lie ξ a.1 b.1) }
  have h𝔫_amb_inv :
      ∀ (i : ℕ) (X : 𝔤), X ∈ derivedAmb I 𝔫 i →
        ξ X ∈ derivedAmb I 𝔫 i ∧ ξ.symm X ∈ derivedAmb I 𝔫 i := by
    have hfwd : ∀ (m : ℕ) (X : 𝔤), X ∈ derivedAmb I 𝔫 m → ξ X ∈ derivedAmb I 𝔫 m := by
      intro m X hX
      rw [mem_derivedAmb I] at hX ⊢
      obtain ⟨Y, hY, rfl⟩ := hX
      exact ⟨ξ_𝔫 Y, lieEquiv_mem_derivedSeries ξ_𝔫 m hY, rfl⟩
    intro i X hX
    exact ⟨hfwd i X hX, lieEquiv_symm_mem_of_mapsTo ξ (derivedAmb I 𝔫 i).toSubmodule (hfwd i) hX⟩
  have hstep : ∀ i : ℕ, (N_sub (i + 1) : Set G) ⊆ sys.reachable 1 →
      (N_sub i : Set G) ⊆ sys.reachable 1 := by
    intro i hN_next
    have hN_next_map : (N_sub (i + 1)).map sys.f₀.toMonoidHom = N_sub (i + 1) := by
      rw [MonoidHom.map_closure]; congr 1; ext g
      simp only [Set.mem_image, SetLike.mem_coe]; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
        exact ⟨ξ X, (h𝔫_amb_inv (i + 1) X hX).1, (map_lieExp_lieAut I sys.f₀ X).symm⟩
      · rintro ⟨X, hX, rfl⟩
        refine ⟨lieExp (I := I) (ξ.symm X),
          ⟨ξ.symm X, (h𝔫_amb_inv (i + 1) X hX).2, rfl⟩, ?_⟩
        change sys.f₀ (lieExp (I := I) (ξ.symm X)) = lieExp (I := I) X
        rw [map_lieExp_lieAut I sys.f₀, ξ.apply_symm_apply]
    have hN_next_inv : ∀ g ∈ N_sub (i + 1), ∀ k : ℤ, sys.autPow k g ∈ N_sub (i + 1) :=
      fun g hg k ↦ autPow_mem_of_map_eq sys hN_next_map hg k
    have hK_next_sub : (K_sub (i + 1) : Set G) ⊆ sys.reachable 1 := by
      intro k hk
      let V₀ : Set G := {y : G | k * y⁻¹ ∈ sys.reachable 1}
      have hV₀_open : IsOpen V₀ := hR.preimage (continuous_const.mul continuous_inv)
      have hk_V₀ : k ∈ V₀ := by
        change k * k⁻¹ ∈ sys.reachable 1; rw [mul_inv_cancel]; exact sys.one_mem_reachable
      obtain ⟨n, hn_V₀, hn_N⟩ := mem_closure_iff.mp hk V₀ hV₀_open hk_V₀
      have hmul := sys.mul_mem_reachable_one_of_forall_autPow
        (fun m ↦ hN_next (hN_next_inv n hn_N m)) ⟨k * n⁻¹, hn_V₀, rfl⟩
      simpa [mul_assoc, inv_mul_cancel, mul_one] using hmul
    have hK_next_inv : ∀ k ∈ K_sub (i + 1), ∀ m : ℤ, sys.autPow m k ∈ K_sub (i + 1) := by
      intro k hk m
      have hcont : Continuous (sys.autPow m : G → G) := by
        rcases m with (r | r)
        · rw [Int.ofNat_eq_natCast, sys.autPow_natCast]; exact (sys.autNatPow r).continuous
        · rw [sys.autPow_negSucc]; exact (sys.autNatPow (r + 1)).symm.continuous
      have himg : (sys.autPow m : G → G) '' (N_sub (i + 1) : Set G) ⊆
          (N_sub (i + 1) : Set G) := by
        rintro _ ⟨y, hy, rfl⟩; exact hN_next_inv y hy m
      exact closure_mono himg (image_closure_subset_closure_image hcont ⟨k, hk, rfl⟩)
    let 𝔫_i : LieIdeal ℝ 𝔫 := LieAlgebra.derivedSeries ℝ 𝔫 i
    have : FiniteDimensional ℝ 𝔫_i := inferInstance
    let ι_i : 𝔫_i →ₗ[ℝ] 𝔤 := 𝔫.incl.toLinearMap.comp 𝔫_i.toLieSubalgebra.incl.toLinearMap
    have h𝔫_i_inv : ∀ Y : 𝔫_i,
        ξ (ι_i Y) ∈ derivedAmb I 𝔫 i ∧ ξ.symm (ι_i Y) ∈ derivedAmb I 𝔫 i :=
      fun Y ↦ h𝔫_amb_inv i (ι_i Y) ((mem_derivedAmb I 𝔫).mpr ⟨Y, Y.2, rfl⟩)
    let ξ_i : 𝔫_i ≃ₗ⁅ℝ⁆ 𝔫_i :=
      { toFun := fun Y ↦
          let h := (h𝔫_i_inv Y).1
          ⟨⟨ξ (Y : 𝔫), (h𝔫_inv Y.1.1 Y.1.2).1⟩, by
            obtain ⟨Z, hZ, hZeq⟩ := (mem_derivedAmb I 𝔫).mp h
            have : (⟨ξ (Y : 𝔫), (h𝔫_inv Y.1.1 Y.1.2).1⟩ : 𝔫) = Z := Subtype.ext hZeq.symm
            rwa [this]⟩
        invFun := fun Y ↦
          let h := (h𝔫_i_inv Y).2
          ⟨⟨ξ.symm (Y : 𝔫), (h𝔫_inv Y.1.1 Y.1.2).2⟩, by
            obtain ⟨Z, hZ, hZeq⟩ := (mem_derivedAmb I 𝔫).mp h
            have : (⟨ξ.symm (Y : 𝔫), (h𝔫_inv Y.1.1 Y.1.2).2⟩ : 𝔫) = Z := Subtype.ext hZeq.symm
            rwa [this]⟩
        left_inv := fun Y ↦ Subtype.ext (Subtype.ext (ξ.symm_apply_apply Y.1.1))
        right_inv := fun Y ↦ Subtype.ext (Subtype.ext (ξ.apply_symm_apply Y.1.1))
        map_add' := fun a b ↦ Subtype.ext (Subtype.ext (map_add ξ a.1.1 b.1.1))
        map_smul' := fun r a ↦ Subtype.ext (Subtype.ext (map_smul ξ r a.1.1))
        map_lie' := fun {a b} ↦ Subtype.ext (Subtype.ext (LieEquiv.map_lie ξ a.1.1 b.1.1)) }
    have hK_conj : ∀ (Y : 𝔫_i) (k : G), k ∈ K_sub (i + 1) →
        (lieExp (I := I) (ι_i Y))⁻¹ * k * lieExp (I := I) (ι_i Y) ∈ K_sub (i + 1) := by
      intro Y k hk
      have hneg := conj_lieExp_derivedSeries_mem I 𝔫 i (lieExp (I := I) (-ι_i Y))
        (subset_closure (Subgroup.subset_closure ⟨-ι_i Y, 𝔫.neg_mem Y.1.2, rfl⟩)) k hk
      rwa [lieExp_neg, inv_inv] at hneg
    have hreach_cent := centerSubalgebra_image_reach sys hR ι_i ξ_i (fun _ ↦ rfl)
      (K_sub (i + 1)) hK_next_sub hK_next_inv hK_conj (derivedSeries_prod_lieExp_coset I 𝔫 i)
    refine sys.subgroup_subset_reachable_one_of_closure_lieExp (N_sub i) (derivedAmb I 𝔫 i) rfl
      (h𝔫_amb_inv i) ?_
    intro X hX
    rw [mem_derivedAmb I] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    have hY_cent : (⟨Y, hY⟩ : 𝔫_i) ∈ ξ_i.centerSubalgebra := by
      have hm1 : 𝔫.incl Y ∈ 𝔫 ⊓ ξ.centerSubalgebra := ⟨Y.2, h𝔫_center Y.2⟩
      rw [← LieEquiv.map_incl_centerSubalgebra_eq ξ 𝔫 ξ_𝔫 (fun _ ↦ rfl)] at hm1
      obtain ⟨Z₁, hZ₁, hZ₁Y⟩ := hm1
      have hY_n : Y ∈ ξ_𝔫.centerSubalgebra := by
        have : Z₁ = Y := Subtype.ext hZ₁Y
        rwa [← this]
      have hm2 : 𝔫_i.toLieSubalgebra.incl ⟨Y, hY⟩ ∈
          𝔫_i.toLieSubalgebra ⊓ ξ_𝔫.centerSubalgebra := ⟨hY, hY_n⟩
      rw [← LieEquiv.map_incl_centerSubalgebra_eq ξ_𝔫 𝔫_i.toLieSubalgebra ξ_i
        (fun _ ↦ rfl)] at hm2
      obtain ⟨Z₂, hZ₂, hZ₂Y⟩ := hm2
      have hZ₂_eq : (⟨Z₂.1, Z₂.2⟩ : 𝔫_i) = ⟨Y, hY⟩ := Subtype.ext hZ₂Y
      rw [← hZ₂_eq]
      exact hZ₂
    exact hreach_cent ⟨Y, hY⟩ hY_cent
  obtain ⟨l, hl⟩ := LieAlgebra.IsSolvable.solvable (R := ℝ) (L := 𝔫)
  have hdown : ∀ r : ℕ, r ≤ l → (N_sub (l - r) : Set G) ⊆ sys.reachable 1 := by
    intro r; induction r with
    | zero =>
      intro _; rw [Nat.sub_zero]
      have hbot : derivedAmb I 𝔫 l = ⊥ := by
        ext X; rw [mem_derivedAmb I, hl]; simp [eq_comm]
      have hNbot : N_sub l = ⊥ := by
        dsimp only [N_sub]; rw [hbot]; ext g; simp [Subgroup.mem_closure_singleton, eq_comm]
      rw [hNbot]; intro g hg; rw [SetLike.mem_coe, Subgroup.mem_bot] at hg; subst hg
      exact sys.one_mem_reachable
    | succ r ihr =>
      intro hr
      have hle : l - r = (l - (r + 1)) + 1 := by omega
      apply hstep (l - (r + 1)); rw [← hle]; exact ihr (by omega)
  have h0 := hdown l le_rfl
  rw [Nat.sub_self] at h0
  have hN0_eq : N_sub 0 = Subgroup.closure (lieExp (I := I) '' (𝔫 : Set 𝔤)) := by
    dsimp only [N_sub]; rw [derivedAmb_zero I]
  rwa [← hN0_eq]

/-- `Lemma G+0inreach` (`main.tex:600-709`, `arXiv:2302.00145v6`): if `ℛ(1)` is open, then every
connected `f₀`-invariant nilpotent Lie subgroup `N ⊆ G⁰` (represented by its `df₀`-invariant
nilpotent Lie subalgebra `𝔫 ≤ (lieAut I sys.f₀).centerSubalgebra`) is contained in `ℛ(1)`. -/
theorem LinearControlSystem.center_nilpotent_subgroup_subset_reachable_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) (hR : IsOpen (sys.reachable 1))
    (𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) [LieRing.IsNilpotent 𝔫]
    (h𝔫_center : 𝔫 ≤ (_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).centerSubalgebra)
    (h𝔫_inv : ∀ X ∈ 𝔫, _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀ X ∈ 𝔫 ∧
      (_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).symm X ∈ 𝔫) :
    (Subgroup.closure
      (lieExp (I := I) '' (𝔫 : Set (LeftInvariantDerivation I G))) : Set G) ⊆
      sys.reachable 1 :=
  sys.center_subgroup_subset_reachable_one I hR 𝔫 h𝔫_center h𝔫_inv

end CenterReachability

end Papers.arxiv_2302_00145
