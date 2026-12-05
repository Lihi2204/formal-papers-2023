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

public import Papers.arxiv_2302_00145.SolvableQuotient

import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula

/-!
# Base Helpers for Center-Subgroup Reachability

This module supplies standalone analytic and Lie-subgroup helpers used in the proof of
`Lemma G+0inreach` (`CenterReachability.lean`) for Cavalheiro, Santana, Cossich, and Ayala,
*Controllability of discrete-time linear systems on solvable Lie groups* (`arXiv:2302.00145v6`):

* Kronecker/Dirichlet unit-circle recurrence `exists_tendsto_circle_pow_one`;
* Right-coset reachability cancellation `reach_of_eq_mul_of_mem` and complex-action norm bound
  `unitCircleComplexAction_norm_le`;
* Ambient derived-series subalgebra `derivedAmb` and conjugation invariance of derived-series
  closures `conj_lieExp_derivedSeries_mem`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter
open scoped ContDiff Manifold Pointwise Topology

universe u

section CenterReachabilityBase

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- Kronecker/Dirichlet unit-circle recurrence (`[Lemma 13]{CCS}`): for any `α : ℂ` with
`‖α‖ = 1`, `ε > 0`, and `N₀ : ℕ`, there exists `n > N₀` with `‖α ^ n - 1‖ < ε`. -/
theorem exists_tendsto_circle_pow_one
    {α : ℂ} (hα : ‖α‖ = 1) {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ < n ∧ ‖α ^ n - 1‖ < ε := by
  let β : ℂ := α ^ (N₀ + 1)
  have hβ : ‖β‖ = 1 := by simp [β, hα]
  have hcov : Metric.closedBall (0 : ℂ) 1 ⊆
      ⋃ x ∈ Metric.closedBall (0 : ℂ) 1, Metric.ball x (ε / 2) := fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨F, _, hF_fin, hF_cov⟩ := (isCompact_closedBall (0 : ℂ) 1).elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball) hcov
  classical
  let t : Finset ℂ := hF_fin.toFinset
  have ht_cov : Metric.closedBall (0 : ℂ) 1 ⊆ ⋃ x ∈ t, Metric.ball x (ε / 2) := by
    simpa [t] using hF_cov
  let pick : ℕ → ℂ := fun k ↦
    have hk : β ^ k ∈ ⋃ x ∈ t, Metric.ball x (ε / 2) :=
      ht_cov (by simp [Metric.mem_closedBall, hβ])
    Classical.choose (Set.mem_iUnion₂.mp hk)
  have hpick_mem : ∀ k : ℕ, pick k ∈ t ∧ β ^ k ∈ Metric.ball (pick k) (ε / 2) := by
    intro k
    have hk : β ^ k ∈ ⋃ x ∈ t, Metric.ball x (ε / 2) :=
      ht_cov (by simp [Metric.mem_closedBall, hβ])
    obtain ⟨h1, h2⟩ := Classical.choose_spec (Set.mem_iUnion₂.mp hk)
    exact ⟨h1, h2⟩
  have hcard : t.card < (Finset.range (t.card + 1)).card := by simp
  obtain ⟨a, _, b, _, hab_ne, hab_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard fun k _ ↦ (hpick_mem k).1
  have hdist_ab : dist (β ^ a) (β ^ b) < ε := by
    have ha := Metric.mem_ball.mp (hpick_mem a).2
    have hb := Metric.mem_ball.mp (hpick_mem b).2
    rw [hab_eq] at ha
    calc dist (β ^ a) (β ^ b) ≤ dist (β ^ a) (pick b) + dist (pick b) (β ^ b) :=
          dist_triangle _ _ _
      _ = dist (β ^ a) (pick b) + dist (β ^ b) (pick b) := by rw [dist_comm (pick b)]
      _ < ε / 2 + ε / 2 := add_lt_add ha hb
      _ = ε := add_halves ε
  have hdiff : ∀ {p q : ℕ}, p < q → dist (β ^ q) (β ^ p) < ε → ‖β ^ (q - p) - 1‖ < ε := by
    intro p q hpq hdist_pq
    have heq : β ^ q - β ^ p = β ^ p * (β ^ (q - p) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hpq.le]
    have hnorm_eq : ‖β ^ q - β ^ p‖ = ‖β ^ (q - p) - 1‖ := by
      rw [heq, norm_mul, norm_pow, hβ, one_pow, one_mul]
    rw [← hnorm_eq, ← dist_eq_norm]; exact hdist_pq
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · refine ⟨(N₀ + 1) * (b - a), by nlinarith [Nat.sub_pos_of_lt hlt], ?_⟩
    rw [pow_mul]; rw [dist_comm] at hdist_ab; exact hdiff hlt hdist_ab
  · exact absurd rfl hab_ne
  · refine ⟨(N₀ + 1) * (a - b), by nlinarith [Nat.sub_pos_of_lt hgt], ?_⟩
    rw [pow_mul]; exact hdiff hgt hdist_ab

/-- If `g' ∈ ℛ(1)` and `g' = g * k` with `k` in an `f₀`-invariant subgroup `K ⊆ ℛ(1)`, then
`g ∈ ℛ(1)`. -/
theorem reach_of_eq_mul_of_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) (K : Subgroup G)
    (hK_sub : (K : Set G) ⊆ sys.reachable 1)
    (hK_inv : ∀ k ∈ K, ∀ m : ℤ, sys.autPow m k ∈ K)
    {g g' k : G} (hg' : g' ∈ sys.reachable 1) (hk : k ∈ K) (heq : g' = g * k) :
    g ∈ sys.reachable 1 := by
  have hk_inv_all : ∀ m : ℤ, sys.autPow m k⁻¹ ∈ sys.reachable 1 := fun m ↦ by
    apply hK_sub
    have h1 := hK_inv k hk m
    rw [map_inv]
    exact K.inv_mem h1
  have hfin := sys.mul_mem_reachable_one_of_forall_autPow hk_inv_all ⟨g', hg', rfl⟩
  dsimp only at hfin
  have hmul : g' * k⁻¹ = g := by rw [heq]; group
  rwa [hmul] at hfin

/-- Operator-norm bound for the complexified unit-circle action on a Lie subalgebra mapped linearly
into `LeftInvariantDerivation I G`. -/
theorem unitCircleComplexAction_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] (φ : G ≃ₜ* G)
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (ιL : L →ₗ[ℝ] LeftInvariantDerivation I G) (ξ_L : L ≃ₗ⁅ℝ⁆ L)
    (hξ : ∀ Y : L, ιL (ξ_L Y) = _root_.Papers.arxiv_2302_00145.lieAut I φ (ιL Y))
    (C_op : ℝ) (hC_op : ∀ v : LeftInvariantDerivation I G,
      ‖_root_.Papers.arxiv_2302_00145.lieAut I φ v‖ ≤ C_op * ‖v‖)
    (α : ℂ) (c : ℂ) (x : L) :
    ‖ιL (LieEquiv.unitCircleComplexAction ξ_L α c x)‖ ≤
      ((1 + |α.re| / |α.im|) + (1 / |α.im|) * C_op) * ‖c‖ * ‖ιL x‖ := by
  have hact : ιL (LieEquiv.unitCircleComplexAction ξ_L α c x) =
      (c.re - c.im * α.re / α.im) • ιL x +
        (c.im / α.im) • _root_.Papers.arxiv_2302_00145.lieAut I φ (ιL x) := by
    simp only [LieEquiv.unitCircleComplexAction_def, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, LinearEquiv.coe_coe,
      LieEquiv.coe_toLinearEquiv, hξ]
  rw [hact]
  have hre : |c.re| ≤ ‖c‖ := Complex.abs_re_le_norm c
  have him : |c.im| ≤ ‖c‖ := Complex.abs_im_le_norm c
  have h1 : |c.re - c.im * α.re / α.im| ≤ (1 + |α.re| / |α.im|) * ‖c‖ := by
    calc |c.re - c.im * α.re / α.im|
        ≤ |c.re| + |c.im * α.re / α.im| := abs_sub _ _
      _ = |c.re| + |c.im| * (|α.re| / |α.im|) := by rw [abs_div, abs_mul, mul_div_assoc]
      _ ≤ ‖c‖ + ‖c‖ * (|α.re| / |α.im|) := by gcongr
      _ = (1 + |α.re| / |α.im|) * ‖c‖ := by ring
  have h2 : |c.im / α.im| ≤ (1 / |α.im|) * ‖c‖ := by
    rw [abs_div, div_eq_mul_inv, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_left him (inv_nonneg.mpr (abs_nonneg _))
  calc ‖(c.re - c.im * α.re / α.im) • ιL x +
          (c.im / α.im) • _root_.Papers.arxiv_2302_00145.lieAut I φ (ιL x)‖
      ≤ ‖(c.re - c.im * α.re / α.im) • ιL x‖ +
          ‖(c.im / α.im) • _root_.Papers.arxiv_2302_00145.lieAut I φ (ιL x)‖ :=
        norm_add_le _ _
    _ = |c.re - c.im * α.re / α.im| * ‖ιL x‖ +
          |c.im / α.im| * ‖_root_.Papers.arxiv_2302_00145.lieAut I φ (ιL x)‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ((1 + |α.re| / |α.im|) * ‖c‖) * ‖ιL x‖ +
          ((1 / |α.im|) * ‖c‖) * (C_op * ‖ιL x‖) := by
        gcongr; exact hC_op (ιL x)
    _ = ((1 + |α.re| / |α.im|) + (1 / |α.im|) * C_op) * ‖c‖ * ‖ιL x‖ := by ring

/-- The `i`-th term of the derived series of a Lie subalgebra `𝔫 ≤ 𝔤`, viewed as a Lie
subalgebra of `𝔤`. -/
noncomputable def derivedAmb
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G]
    (𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) (i : ℕ) :
    LieSubalgebra ℝ (LeftInvariantDerivation I G) :=
  (LieAlgebra.derivedSeries ℝ 𝔫 i).toLieSubalgebra.map 𝔫.incl

/-- Membership characterization for `derivedAmb I 𝔫 i`. -/
@[simp]
theorem mem_derivedAmb
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G]
    (𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) {i : ℕ}
    {X : LeftInvariantDerivation I G} :
    X ∈ derivedAmb I 𝔫 i ↔ ∃ Y ∈ LieAlgebra.derivedSeries ℝ 𝔫 i, (Y : _) = X := by
  simp only [derivedAmb, LieSubalgebra.mem_map]; rfl

/-- The zeroth ambient derived term `derivedAmb I 𝔫 0` equals `𝔫`. -/
@[simp]
theorem derivedAmb_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G]
    (𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    derivedAmb I 𝔫 0 = 𝔫 := by
  ext X; rw [mem_derivedAmb]
  refine ⟨fun ⟨Y, _, hY⟩ ↦ hY ▸ Y.2, fun hX ↦ ⟨⟨X, hX⟩, ?_, rfl⟩⟩
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubalgebra.mem_top _

/-- Conjugation by elements of `closure ⟨exp '' 𝔫⟩` preserves `closure ⟨exp '' 𝔫^{(i+1)}⟩`. -/
theorem conj_lieExp_derivedSeries_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
    [LieGroup I ∞ G] [T2Space G]
    (𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) (i : ℕ) :
    ∀ x ∈ (Subgroup.closure
        (lieExp (I := I) '' (𝔫 : Set (LeftInvariantDerivation I G)))).topologicalClosure,
      ∀ z ∈ (Subgroup.closure (lieExp (I := I) ''
          (derivedAmb I 𝔫 (i + 1) : Set (LeftInvariantDerivation I G)))).topologicalClosure,
        x * z * x⁻¹ ∈ (Subgroup.closure (lieExp (I := I) ''
          (derivedAmb I 𝔫 (i + 1) : Set (LeftInvariantDerivation I G)))).topologicalClosure := by
  let 𝔤 := LeftInvariantDerivation I G
  let N0 : Subgroup G := Subgroup.closure (lieExp (I := I) '' (𝔫 : Set 𝔤))
  let N1 : Subgroup G := Subgroup.closure (lieExp (I := I) '' (derivedAmb I 𝔫 (i + 1) : Set 𝔤))
  have hconj_exp : ∀ (W : 𝔫) (z : G), z ∈ N1 →
      lieExp (I := I) (W : 𝔤) * z * (lieExp (I := I) (W : 𝔤))⁻¹ ∈ N1 := by
    intro W z hz
    induction hz using Subgroup.closure_induction with
    | mem _ hy =>
      obtain ⟨Y, hY, rfl⟩ := hy
      rw [SetLike.mem_coe, mem_derivedAmb I] at hY
      obtain ⟨Y', hY', rfl⟩ := hY
      rw [TauCeti.Lie.conj_lieExp (I := I)]
      refine Subgroup.subset_closure
        ⟨TauCeti.Lie.Ad (I := I) (lieExp (I := I) (W : 𝔤)) (Y' : 𝔤), ?_, rfl⟩
      refine Ad_lieExp_mem_of_forall_lie_mem I (W := (derivedAmb I 𝔫 (i + 1)).toSubmodule) ?_
        ((mem_derivedAmb I 𝔫).mpr ⟨Y', hY', rfl⟩)
      intro X hX
      rw [LieSubalgebra.mem_toSubmodule, mem_derivedAmb I] at hX ⊢
      obtain ⟨Z', hZ', rfl⟩ := hX
      exact ⟨⁅W, Z'⁆, (LieAlgebra.derivedSeries ℝ 𝔫 (i + 1)).lie_mem hZ', rfl⟩
    | one => simp
    | mul a b _ _ iha ihb =>
      have hid : lieExp (I := I) (W : 𝔤) * (a * b) * (lieExp (I := I) (W : 𝔤))⁻¹ =
          (lieExp (I := I) (W : 𝔤) * a * (lieExp (I := I) (W : 𝔤))⁻¹) *
            (lieExp (I := I) (W : 𝔤) * b * (lieExp (I := I) (W : 𝔤))⁻¹) := by group
      rw [hid]; exact N1.mul_mem iha ihb
    | inv a _ iha =>
      have hid : lieExp (I := I) (W : 𝔤) * a⁻¹ * (lieExp (I := I) (W : 𝔤))⁻¹ =
          (lieExp (I := I) (W : 𝔤) * a * (lieExp (I := I) (W : 𝔤))⁻¹)⁻¹ := by group
      rw [hid]; exact N1.inv_mem iha
  have hboth : ∀ x ∈ N0, ∀ z ∈ N1, x * z * x⁻¹ ∈ N1 ∧ x⁻¹ * z * x ∈ N1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem _ hW =>
      obtain ⟨_, hW, rfl⟩ := hW
      intro z hz
      refine ⟨hconj_exp ⟨_, hW⟩ z hz, ?_⟩
      have hneg := hconj_exp (-⟨_, hW⟩) z hz
      rwa [Submodule.coe_neg, lieExp_neg, inv_inv] at hneg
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
  have hcl1 : ∀ y ∈ N0, (N1.topologicalClosure : Set G) ⊆
      {w : G | y * w * y⁻¹ ∈ N1.topologicalClosure} := fun y hy ↦
    closure_minimal (fun w hw ↦ subset_closure (hboth y hy w hw).1)
      (isClosed_closure.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  have hcl2 : (N0.topologicalClosure : Set G) ⊆
      {y : G | y * z * y⁻¹ ∈ N1.topologicalClosure} :=
    closure_minimal (fun y hy ↦ hcl1 y hy hz)
      (isClosed_closure.preimage ((continuous_id.mul continuous_const).mul continuous_inv))
  exact hcl2 hx

end CenterReachabilityBase

end Papers.arxiv_2302_00145
