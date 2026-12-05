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

public import Papers.arxiv_2302_00145.Reachability

import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Quotient Lie Group Structure, Exponential Cosets, and Shared Helpers

This module provides the shared Lie-group, topological, and quotient-Lie-group infrastructure
used in the solvable-group decomposition and reachability proofs of Cavalheiro, Santana, Cossich,
and Ayala, *Controllability of discrete-time linear systems on solvable Lie groups*
(`arXiv:2302.00145v6`):

* Finite-dimensionality of `LeftInvariantDerivation I G` (`finDim_lieAlg`);
* Drift-power invariance and backward exponential equivariance (`autPow_mem_of_map_eq`,
  `autNatPow_symm_lieExp`);
* Quotient Lie group structure `G ⧸ K` and dimension formula for closed normal subgroups
  (`t2Space_quotient_of_isClosed`, `exists_quotient_lieGroup_data`), plus the commutator-in-ideal
  exponential product formula (`lieExp_add_mem_leftCoset_of_lie_mem`);
* Global center characterization `centerSubgroup_eq_top_of_centerSubalgebra_eq_top` for connected
  Lie groups, and shared Lie-algebra invariance helpers.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter
open scoped ContDiff Manifold Pointwise Topology

universe u

section Helpers

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The Lie algebra `LeftInvariantDerivation I G` of a finite-dimensional real Lie group is
finite-dimensional over `ℝ`. -/
theorem finDim_lieAlg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  Module.Finite.equiv
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := I) (G := G)).toLinearEquiv.symm

/-- Any subgroup preserved by `sys.f₀` is preserved by `sys.autPow k` for all `k : ℤ`. -/
theorem autPow_mem_of_map_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) {K : Subgroup G}
    (hmap : K.map sys.f₀.toMonoidHom = K) {g : G} (hg : g ∈ K) (k : ℤ) :
    sys.autPow k g ∈ K := by
  have hfwd : ∀ x ∈ K, sys.f₀ x ∈ K := fun x hx ↦ by
    rw [← hmap]; exact Subgroup.mem_map_of_mem _ hx
  have hbwd : ∀ x ∈ K, sys.f₀.symm x ∈ K := fun x hx ↦ by
    have hx' : x ∈ K.map sys.f₀.toMonoidHom := by rwa [hmap]
    obtain ⟨y, hy, rfl⟩ := hx'
    change sys.f₀.symm (sys.f₀ y) ∈ K
    rwa [sys.f₀.symm_apply_apply]
  rcases k with (m | m)
  · induction m with
    | zero => simpa using hg
    | succ m ihm =>
      rw [Int.ofNat_eq_natCast, sys.autPow_natCast, sys.autNatPow_succ]
      exact hfwd _ (by simpa using ihm)
  · induction m generalizing g with
    | zero => rw [sys.autPow_negSucc, sys.autNatPow_one]; exact hbwd g hg
    | succ m ihm =>
      have hsym2 : (sys.autNatPow (m + 2)).symm g =
          (sys.autNatPow (m + 1)).symm (sys.f₀.symm g) := by
        apply (sys.autNatPow (m + 2)).injective
        rw [(sys.autNatPow (m + 2)).apply_symm_apply, sys.autNatPow_succ (m + 1),
          (sys.autNatPow (m + 1)).apply_symm_apply, sys.f₀.apply_symm_apply]
      rw [sys.autPow_negSucc, hsym2]
      simpa [sys.autPow_negSucc] using ihm (hbwd g hg)

/-- Action of `(sys.autNatPow r).symm` on `lieExp X`. -/
theorem autNatPow_symm_lieExp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U) (r : ℕ) (X : LeftInvariantDerivation I G) :
    (sys.autNatPow r).symm (lieExp (I := I) X) =
      lieExp (I := I) (((((lieAut I sys.f₀).symm : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
        LeftInvariantDerivation I G) : Module.End ℝ (LeftInvariantDerivation I G)) ^ r) X) := by
  induction r generalizing X with
  | zero =>
    rw [pow_zero]
    apply (sys.autNatPow 0).injective
    rw [(sys.autNatPow 0).apply_symm_apply, sys.autNatPow_zero]
    rfl
  | succ r ihr =>
    have hsym2 : (sys.autNatPow (r + 1)).symm (lieExp (I := I) X) =
        (sys.autNatPow r).symm (sys.f₀.symm (lieExp (I := I) X)) := by
      apply (sys.autNatPow (r + 1)).injective
      rw [(sys.autNatPow (r + 1)).apply_symm_apply, sys.autNatPow_succ,
        (sys.autNatPow r).apply_symm_apply, sys.f₀.apply_symm_apply]
    rw [hsym2, map_lieExp_lieAut I sys.f₀.symm, ← lieAut_symm, ihr, pow_succ, mul_apply_eq_comp]
    rfl

/-- The quotient `G ⧸ K` of a Lie group by a closed subgroup `K` is Hausdorff. -/
theorem t2Space_quotient_of_isClosed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    T2Space (G ⧸ K) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [t2_iff_isClosed_diagonal]
  have hpre : ((fun p : G × G ↦ (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) ⁻¹'
      Set.diagonal (G ⧸ K)) = {p : G × G | p.1⁻¹ * p.2 ∈ K} := by
    ext ⟨a, b⟩; simp [QuotientGroup.eq]
  have hquot : Topology.IsQuotientMap
      (fun p : G × G ↦ (QuotientGroup.mk p.1, QuotientGroup.mk p.2) :
        G × G → (G ⧸ K) × (G ⧸ K)) :=
    (QuotientGroup.isOpenMap_coe.prodMap QuotientGroup.isOpenMap_coe).isQuotientMap
      (continuous_quot_mk.prodMap continuous_quot_mk)
      (QuotientGroup.mk_surjective.prodMap QuotientGroup.mk_surjective)
  rw [← hquot.isClosed_preimage, hpre]
  exact hK.preimage (continuous_fst.inv.mul continuous_snd)

/-- Package a smooth Lie group structure on `G ⧸ K` for a closed normal subgroup `K` of a
finite-dimensional real Lie group `G`, together with `dim (G ⧸ K) + dim Lie(K) = dim G`. -/
theorem exists_quotient_lieGroup_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] (K : Subgroup G) [K.Normal] (hK : IsClosed (K : Set G)) :
    ∃ (Q : Type u) (_ : NormedAddCommGroup Q) (_ : NormedSpace ℝ Q)
      (_ : FiniteDimensional ℝ Q) (_ : ChartedSpace Q (G ⧸ K))
      (_ : LieGroup 𝓘(ℝ, Q) ∞ (G ⧸ K)) (_ : T2Space (G ⧸ K)),
      Module.finrank ℝ Q + Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K) =
        Module.finrank ℝ E := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space (G ⧸ K) := t2Space_quotient_of_isClosed I K hK
  let p : Submodule ℝ (LeftInvariantDerivation I G) :=
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  obtain ⟨q, ε, hpq, hε, hsep, hf⟩ :=
    TauCeti.Lie.exists_complement_data_of_isClosed_subgroup (I := I) hK
  change IsLocalDiffeomorphAt 𝓘(ℝ, p × q) I ∞
    (Submodule.lieExpMulLieExp (I := I) (G := G) p q) 0 at hf
  let e := hf.localInverse.toPartialEquiv
  have he_src : (1 : G) ∈ e.source := by
    have h := hf.localInverse_mem_source; rwa [Submodule.lieExpMulLieExp_zero] at h
  have he_one : e 1 = 0 := by
    have h := hf.localInverse_left_inv (x' := (0 : p × q)) hf.localInverse_mem_target
    rwa [Submodule.lieExpMulLieExp_zero] at h
  have he_tgt : (0 : p × q) ∈ e.target := by rw [← he_one]; exact e.map_source he_src
  have he_symm_apply : ∀ z ∈ e.target,
      e.symm z = lieExp (I := I) (z.1 : LeftInvariantDerivation I G) *
        lieExp (I := I) (z.2 : LeftInvariantDerivation I G) := by
    intro z hz
    have h := hf.localInverse_right_inv (e.map_target hz)
    rw [e.right_inv hz, Submodule.lieExpMulLieExp_apply] at h; exact h.symm
  have he_smoothOn : ContMDiffOn I 𝓘(ℝ, p × q) ∞ e e.source := hf.localInverse.contMDiffOn_toFun
  have he_smooth : ContMDiffAt I 𝓘(ℝ, p × q) ∞ e 1 :=
    he_smoothOn.contMDiffAt (hf.localInverse.open_source.mem_nhds he_src)
  obtain ⟨η, hη, hη_tgt⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (hf.localInverse.open_target.mem_nhds he_tgt)
  have hexp_cont : Continuous (fun v : q ↦ lieExp (I := I) (v : LeftInvariantDerivation I G)) :=
    (contMDiff_lieExp (I := I) (G := G)).continuous.comp continuous_subtype_val
  let mulDiff : q × q → G := fun w ↦
    lieExp (I := I) (w.2 : LeftInvariantDerivation I G) *
      (lieExp (I := I) (w.1 : LeftInvariantDerivation I G))⁻¹
  have hmulDiff_cont : Continuous mulDiff :=
    (hexp_cont.comp continuous_snd).mul (hexp_cont.comp continuous_fst).inv
  have hmulDiff_zero : mulDiff (0, 0) = 1 := by simp [mulDiff]
  have hball_nhds :
      (Metric.ball (0 : p) η ×ˢ Metric.ball (0 : q) (min ε η)) ∈ 𝓝 ((0 : p × q)) :=
    prod_mem_nhds (Metric.ball_mem_nhds 0 hη) (Metric.ball_mem_nhds 0 (lt_min hε hη))
  have hpre1 :
      e ⁻¹' (Metric.ball (0 : p) η ×ˢ Metric.ball (0 : q) (min ε η)) ∈ 𝓝 (1 : G) := by
    refine he_smooth.continuousAt.preimage_mem_nhds ?_; rw [he_one]; exact hball_nhds
  have hpre2 : mulDiff ⁻¹'
      (e.source ∩ e ⁻¹' (Metric.ball (0 : p) η ×ˢ Metric.ball (0 : q) (min ε η))) ∈
      𝓝 ((0 : q), (0 : q)) := by
    refine hmulDiff_cont.continuousAt.preimage_mem_nhds ?_
    rw [hmulDiff_zero]; exact Filter.inter_mem (hf.localInverse.open_source.mem_nhds he_src) hpre1
  obtain ⟨δ₁, hδ₁, hsub1⟩ := Metric.nhds_basis_ball.mem_iff.mp hpre2
  let δ : ℝ := min η δ₁
  have hδ : 0 < δ := lt_min hη hδ₁
  let B_opens : TopologicalSpace.Opens q := ⟨Metric.ball (0 : q) δ, Metric.isOpen_ball⟩
  let B : Set q := (B_opens : Set q)
  have hB_open : IsOpen B := B_opens.isOpen
  have h0B : (0 : q) ∈ B := Metric.mem_ball_self hδ
  have hball_sub_tgt : ∀ (u : p) (v : q), u ∈ Metric.ball (0 : p) η → v ∈ B →
      (u, v) ∈ e.target := by
    intro u v hu hv; refine hη_tgt ?_
    rw [Metric.mem_ball, Prod.dist_eq]; simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right]
    dsimp only [B, B_opens, TopologicalSpace.Opens.coe_mk] at hv
    rw [Metric.mem_ball, dist_zero_right] at hu hv
    exact max_lt hu (hv.trans_le (min_le_left _ _))
  have hB_diff : ∀ v₁ ∈ B, ∀ v₂ ∈ B,
      mulDiff (v₁, v₂) ∈ e.source ∧
        e (mulDiff (v₁, v₂)) ∈ Metric.ball (0 : p) η ×ˢ Metric.ball (0 : q) (min ε η) := by
    intro v₁ hv₁ v₂ hv₂
    have hmem : (v₁, v₂) ∈ Metric.ball ((0 : q), (0 : q)) δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]; dsimp only; rw [dist_zero_right, dist_zero_right]
      dsimp only [B, B_opens, TopologicalSpace.Opens.coe_mk] at hv₁ hv₂
      rw [Metric.mem_ball, dist_zero_right] at hv₁ hv₂
      exact max_lt (hv₁.trans_le (min_le_right _ _)) (hv₂.trans_le (min_le_right _ _))
    exact hsub1 hmem
  let σ : B_opens → G ⧸ K := fun v ↦
    QuotientGroup.mk (lieExp (I := I) ((v : q) : LeftInvariantDerivation I G))
  have hσ_cont : Continuous σ :=
    QuotientGroup.continuous_mk.comp (hexp_cont.comp continuous_subtype_val)
  have hσ_inj : Function.Injective σ := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    have hquot : (lieExp (I := I) (v₁ : LeftInvariantDerivation I G))⁻¹ *
        lieExp (I := I) (v₂ : LeftInvariantDerivation I G) ∈ K := QuotientGroup.eq.mp heq
    have hk' : mulDiff (v₁, v₂) ∈ K := by
      have hid : mulDiff (v₁, v₂) = lieExp (I := I) (v₁ : LeftInvariantDerivation I G) *
          ((lieExp (I := I) (v₁ : LeftInvariantDerivation I G))⁻¹ *
            lieExp (I := I) (v₂ : LeftInvariantDerivation I G)) *
          (lieExp (I := I) (v₁ : LeftInvariantDerivation I G))⁻¹ := by dsimp only [mulDiff]; group
      rw [hid]; exact ‹K.Normal›.conj_mem _ hquot _
    obtain ⟨hsrc_d, hball_d⟩ := hB_diff v₁ hv₁ v₂ hv₂
    let z := e (mulDiff (v₁, v₂))
    have hz_prod : lieExp (I := I) (z.1 : LeftInvariantDerivation I G) *
        lieExp (I := I) (z.2 : LeftInvariantDerivation I G) = mulDiff (v₁, v₂) := by
      rw [← he_symm_apply z (e.map_source hsrc_d), e.left_inv hsrc_d]
    have hz1K : lieExp (I := I) (z.1 : LeftInvariantDerivation I G) ∈ K :=
      TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hK z.1.2
    have hz2K : lieExp (I := I) (z.2 : LeftInvariantDerivation I G) ∈ K := by
      have hid : lieExp (I := I) (z.2 : LeftInvariantDerivation I G) =
          (lieExp (I := I) (z.1 : LeftInvariantDerivation I G))⁻¹ * mulDiff (v₁, v₂) := by
        rw [← hz_prod]; group
      rw [hid]; exact K.mul_mem (K.inv_mem hz1K) hk'
    have hz2_norm : ‖(z.2 : LeftInvariantDerivation I G)‖ < ε := by
      have hb := lt_of_lt_of_le (Metric.mem_ball.mp hball_d.2) (min_le_left _ _)
      simpa only [dist_zero_right, Submodule.norm_coe] using hb
    have hz2_zero : z.2 = 0 := Subtype.ext ((hsep _ z.2.2 hz2_norm).mp hz2K)
    have hprod2 : e.symm (z.1, v₁) = e.symm (0, v₂) := by
      rw [he_symm_apply (z.1, v₁) (hball_sub_tgt z.1 v₁ hball_d.1 hv₁),
        he_symm_apply (0, v₂) (hball_sub_tgt 0 v₂ (Metric.mem_ball_self hη) hv₂)]
      have hz1_eq : lieExp (I := I) (z.1 : LeftInvariantDerivation I G) = mulDiff (v₁, v₂) := by
        have h := hz_prod; rw [hz2_zero, Submodule.coe_zero, lieExp_zero, mul_one] at h; exact h
      rw [hz1_eq]; dsimp only [mulDiff]; simp [inv_mul_cancel_right]
    have hpair : (z.1, v₁) = (0, v₂) := by
      have h1 := congrArg e hprod2
      rw [e.right_inv (hball_sub_tgt z.1 v₁ hball_d.1 hv₁),
        e.right_inv (hball_sub_tgt 0 v₂ (Metric.mem_ball_self hη) hv₂)] at h1
      exact h1
    exact Subtype.ext (Prod.mk.inj hpair).2
  have hσ_openMap : IsOpenMap σ := by
    intro U hU
    rw [isOpen_iff_mem_nhds] at hU ⊢
    rintro _ ⟨⟨v₀, hv₀⟩, hv₀U, rfl⟩
    have hnhds_sub : U ∈ 𝓝 (⟨v₀, hv₀⟩ : B_opens) := hU ⟨v₀, hv₀⟩ hv₀U
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hnhds_sub
    obtain ⟨V₀, hV₀_nhds, hV₀_sub⟩ := hnhds_sub
    obtain ⟨V, hV_sub, hV_open, hv₀V⟩ := mem_nhds_iff.mp hV₀_nhds
    let W_V : Set G := {x ∈ e.source | (e x).2 ∈ V ∩ B}
    have hW_open : IsOpen W_V := by
      have h1 := hf.localInverse.open_source.inter
        (he_smoothOn.continuousOn.isOpen_inter_preimage hf.localInverse.open_source
          ((hV_open.inter hB_open).preimage continuous_snd))
      have heq : e.source ∩ (e.source ∩ e ⁻¹' (Prod.snd ⁻¹' (V ∩ B))) = W_V := by
        ext x; simp only [W_V, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
      rwa [heq] at h1
    have h0v₀_tgt : ((0 : p), v₀) ∈ e.target :=
      hball_sub_tgt 0 v₀ (Metric.mem_ball_self hη) hv₀
    have hexp_mem : lieExp (I := I) (v₀ : LeftInvariantDerivation I G) ∈ W_V := by
      have heq : lieExp (I := I) (v₀ : LeftInvariantDerivation I G) = e.symm (0, v₀) := by
        rw [he_symm_apply (0, v₀) h0v₀_tgt]; simp
      rw [heq]; refine ⟨e.map_target h0v₀_tgt, ?_⟩
      rw [e.right_inv h0v₀_tgt]; exact ⟨hv₀V, hv₀⟩
    refine Filter.mem_of_superset
      (QuotientGroup.isOpenMap_coe.image_mem_nhds (hW_open.mem_nhds hexp_mem)) ?_
    rintro _ ⟨x, ⟨hx_src, hx2⟩, rfl⟩
    have hx_prod : x = lieExp (I := I) ((e x).1 : LeftInvariantDerivation I G) *
        lieExp (I := I) ((e x).2 : LeftInvariantDerivation I G) := by
      rw [← he_symm_apply (e x) (e.map_source hx_src), e.left_inv hx_src]
    have hx1K : lieExp (I := I) ((e x).1 : LeftInvariantDerivation I G) ∈ K :=
      TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hK (e x).1.2
    have hmk : (QuotientGroup.mk x : G ⧸ K) = σ ⟨(e x).2, hx2.2⟩ := by
      dsimp only [σ]; conv_lhs => rw [hx_prod]
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hx1K, one_mul]
    rw [hmk]; exact ⟨⟨(e x).2, hx2.2⟩, hV₀_sub (hV_sub hx2.1), rfl⟩
  have hσ_emb : Topology.IsOpenEmbedding σ :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hσ_cont hσ_inj hσ_openMap
  let φ : G ⧸ K → B_opens → G ⧸ K := fun q₀ v ↦ q₀ * σ v
  have hφ_emb : ∀ q₀ : G ⧸ K, Topology.IsOpenEmbedding (φ q₀) := fun q₀ ↦
    (Homeomorph.mulLeft q₀).isOpenEmbedding.comp hσ_emb
  have hcover : ∀ y : G ⧸ K, ∃ q₀ : G ⧸ K, ∃ v : B_opens, φ q₀ v = y := fun y ↦
    ⟨y, ⟨0, h0B⟩, by simp [φ, σ]⟩
  have hval_mdiff :
      ∀ u : B_opens, ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ (Subtype.val : B_opens → q) u :=
    fun u ↦ (TauCeti.ContMDiffAt.subtypeVal_comp_iff B_opens id u).mpr contMDiffAt_id
  have hdeck : ∀ (q₁ q₂ : G ⧸ K) (u₁ u₂ : B_opens), φ q₁ u₁ = φ q₂ u₂ →
      ∃ T : B_opens → B_opens,
        ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ T u₁ ∧ φ q₂ ∘ T =ᶠ[𝓝 u₁] φ q₁ := by
    classical
    intro q₁ q₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    have hq_rel : q₂⁻¹ * q₁ = σ ⟨v₂, hv₂⟩ * (σ ⟨v₁, hv₁⟩)⁻¹ := by
      apply mul_right_cancel (b := σ ⟨v₁, hv₁⟩)
      calc q₂⁻¹ * q₁ * σ ⟨v₁, hv₁⟩ = q₂⁻¹ * φ q₁ ⟨v₁, hv₁⟩ := by dsimp only [φ]; group
        _ = q₂⁻¹ * φ q₂ ⟨v₂, hv₂⟩ := by rw [heq]
        _ = σ ⟨v₂, hv₂⟩ * (σ ⟨v₁, hv₁⟩)⁻¹ * σ ⟨v₁, hv₁⟩ := by dsimp only [φ]; group
    let g₀ : G := lieExp (I := I) (v₂ : LeftInvariantDerivation I G) *
      (lieExp (I := I) (v₁ : LeftInvariantDerivation I G))⁻¹
    have hq_g₀ : q₂⁻¹ * q₁ = QuotientGroup.mk g₀ := by
      rw [hq_rel]; dsimp only [σ, g₀]; rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    let T_raw : q → q := fun v ↦ (e (g₀ * lieExp (I := I) (v : LeftInvariantDerivation I G))).2
    have h0v₂_tgt : ((0 : p), v₂) ∈ e.target :=
      hball_sub_tgt 0 v₂ (Metric.mem_ball_self hη) hv₂
    have hg₀_v₁ : g₀ * lieExp (I := I) (v₁ : LeftInvariantDerivation I G) = e.symm (0, v₂) := by
      dsimp only [g₀]; rw [inv_mul_cancel_right, he_symm_apply (0, v₂) h0v₂_tgt]; simp
    have hT_raw_v₁ : T_raw v₁ = v₂ := by dsimp only [T_raw]; rw [hg₀_v₁, e.right_inv h0v₂_tgt]
    have hT_raw_smooth : ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ T_raw v₁ := by
      have harg : ContMDiff 𝓘(ℝ, q) I ∞
          (fun v : q ↦ g₀ * lieExp (I := I) (v : LeftInvariantDerivation I G)) :=
        contMDiff_const.mul
          ((contMDiff_lieExp (I := I) (G := G)).comp q.subtypeL.contDiff.contMDiff)
      have he_at : ContMDiffAt I 𝓘(ℝ, p × q) ∞ e
          (g₀ * lieExp (I := I) (v₁ : LeftInvariantDerivation I G)) :=
        he_smoothOn.contMDiffAt
          (hf.localInverse.open_source.mem_nhds (hg₀_v₁ ▸ e.map_target h0v₂_tgt))
      exact contDiff_snd.contMDiff.contMDiffAt.comp v₁ (he_at.comp v₁ harg.contMDiffAt)
    let T : B_opens → B_opens := fun u ↦
      if hu : T_raw u.1 ∈ B then ⟨T_raw u.1, hu⟩ else ⟨v₂, hv₂⟩
    have h_ev_src : ∀ᶠ u : B_opens in 𝓝 ⟨v₁, hv₁⟩,
        g₀ * lieExp (I := I) (u.1 : LeftInvariantDerivation I G) ∈ e.source := by
      have hcont : Continuous (fun u : B_opens ↦
          g₀ * lieExp (I := I) (u.1 : LeftInvariantDerivation I G)) :=
        continuous_const.mul (hexp_cont.comp continuous_subtype_val)
      refine hcont.continuousAt.preimage_mem_nhds ?_
      have h0 : g₀ * lieExp (I := I) ((⟨v₁, hv₁⟩ : B_opens).1 : LeftInvariantDerivation I G) =
          e.symm (0, v₂) := hg₀_v₁
      rw [h0]; exact hf.localInverse.open_source.mem_nhds (e.map_target h0v₂_tgt)
    have h_ev_B : ∀ᶠ u : B_opens in 𝓝 ⟨v₁, hv₁⟩, T_raw u.1 ∈ B := by
      have hcont : ContinuousAt (fun u : B_opens ↦ T_raw u.1) ⟨v₁, hv₁⟩ :=
        (hT_raw_smooth.continuousAt (x := (⟨v₁, hv₁⟩ : B_opens).1)).comp
          continuous_subtype_val.continuousAt
      refine hcont.preimage_mem_nhds ?_
      have h0 : T_raw (⟨v₁, hv₁⟩ : B_opens).1 = v₂ := hT_raw_v₁
      rw [h0]; exact hB_open.mem_nhds hv₂
    have hT_smooth : ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ T ⟨v₁, hv₁⟩ := by
      rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff B_opens T ⟨v₁, hv₁⟩]
      refine (hT_raw_smooth.comp (⟨v₁, hv₁⟩ : B_opens)
        (hval_mdiff ⟨v₁, hv₁⟩)).congr_of_eventuallyEq ?_
      filter_upwards [h_ev_B] with u hu
      change (T u).1 = T_raw u.1; simp only [T, hu, ↓reduceDIte]
    refine ⟨T, hT_smooth, ?_⟩
    filter_upwards [h_ev_src, h_ev_B] with u hu_src hu_B
    have hTu : T u = ⟨T_raw u.1, hu_B⟩ := by simp only [T, hu_B, ↓reduceDIte]
    have hprod : g₀ * lieExp (I := I) (u.1 : LeftInvariantDerivation I G) =
        lieExp (I := I) ((e (g₀ * lieExp (I := I) (u.1 : LeftInvariantDerivation I G))).1 :
          LeftInvariantDerivation I G) *
        lieExp (I := I) (T_raw u.1 : LeftInvariantDerivation I G) := by
      rw [← he_symm_apply _ (e.map_source hu_src), e.left_inv hu_src]
    have h1K : lieExp (I := I)
        ((e (g₀ * lieExp (I := I) (u.1 : LeftInvariantDerivation I G))).1 :
          LeftInvariantDerivation I G) ∈ K :=
      TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hK
        (e (g₀ * lieExp (I := I) (u.1 : LeftInvariantDerivation I G))).1.2
    change q₂ * σ (T u) = q₁ * σ u
    rw [hTu]; dsimp only [σ]
    rw [← one_mul (QuotientGroup.mk
        (lieExp (I := I) (T_raw u.1 : LeftInvariantDerivation I G))),
      ← (QuotientGroup.eq_one_iff _).mpr h1K, ← QuotientGroup.mk_mul, ← hprod,
      QuotientGroup.mk_mul, ← hq_g₀, ← mul_assoc, mul_inv_cancel_left]
  let csQ : ChartedSpace q (G ⧸ K) := TauCeti.chartedSpaceOfIsOpenEmbedding hφ_emb hcover
  have hmanQ : IsManifold 𝓘(ℝ, q) ∞ (G ⧸ K) :=
    TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding hφ_emb hcover hdeck
  have hφ_loc : ∀ q₀ : G ⧸ K, IsLocalDiffeomorph 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ (φ q₀) := fun q₀ ↦
    TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding hφ_emb hcover hdeck q₀
  let u₀ : B_opens := ⟨0, h0B⟩
  have hφ0 : ∀ q₀ : G ⧸ K, φ q₀ u₀ = q₀ := fun q₀ ↦ by simp [φ, u₀, σ]
  have hmul : ContMDiff (𝓘(ℝ, q).prod 𝓘(ℝ, q)) 𝓘(ℝ, q) ∞
      (fun w : (G ⧸ K) × (G ⧸ K) ↦ w.1 * w.2) := by
    classical
    rintro ⟨q₁, q₂⟩
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    let h1 := hφ_loc (QuotientGroup.mk g₁) u₀
    let h2 := hφ_loc (QuotientGroup.mk g₂) u₀
    let conjG : q × q → G := fun w ↦
      (g₂⁻¹ * lieExp (I := I) (w.1 : LeftInvariantDerivation I G) * g₂) *
        lieExp (I := I) (w.2 : LeftInvariantDerivation I G)
    have hconjG_zero : conjG (0, 0) = 1 := by simp [conjG]
    have hconjG_smooth : ContMDiff (𝓘(ℝ, q).prod 𝓘(ℝ, q)) I ∞ conjG := by
      have hp1 : ContMDiff (𝓘(ℝ, q).prod 𝓘(ℝ, q)) 𝓘(ℝ, LeftInvariantDerivation I G) ∞
          (fun w : q × q ↦ (w.1 : LeftInvariantDerivation I G)) :=
        q.subtypeL.contDiff.contMDiff.comp contMDiff_fst
      have hp2 : ContMDiff (𝓘(ℝ, q).prod 𝓘(ℝ, q)) 𝓘(ℝ, LeftInvariantDerivation I G) ∞
          (fun w : q × q ↦ (w.2 : LeftInvariantDerivation I G)) :=
        q.subtypeL.contDiff.contMDiff.comp contMDiff_snd
      exact ((contMDiff_const.mul ((contMDiff_lieExp (I := I) (G := G)).comp hp1)).mul
        contMDiff_const).mul ((contMDiff_lieExp (I := I) (G := G)).comp hp2)
    let M_raw : q × q → q := fun w ↦ (e (conjG w)).2
    have hM_smooth : ContMDiffAt (𝓘(ℝ, q).prod 𝓘(ℝ, q)) 𝓘(ℝ, q) ∞ M_raw (0, 0) := by
      have he0 : ContMDiffAt I 𝓘(ℝ, p × q) ∞ e (conjG (0, 0)) := by
        rw [hconjG_zero]; exact he_smooth
      exact contDiff_snd.contMDiff.contMDiffAt.comp (0, 0)
        (he0.comp (0, 0) hconjG_smooth.contMDiffAt)
    let M_map : B_opens × B_opens → B_opens := fun w ↦
      if hw : M_raw (w.1.1, w.2.1) ∈ B then ⟨M_raw (w.1.1, w.2.1), hw⟩ else u₀
    have hval_prod : ContinuousAt (fun w : B_opens × B_opens ↦ (w.1.1, w.2.1)) (u₀, u₀) :=
      (continuous_subtype_val.prodMap continuous_subtype_val).continuousAt
    have h_ev_src : ∀ᶠ w : B_opens × B_opens in 𝓝 (u₀, u₀),
        conjG (w.1.1, w.2.1) ∈ e.source := by
      have hcont : ContinuousAt (fun w : B_opens × B_opens ↦ conjG (w.1.1, w.2.1)) (u₀, u₀) :=
        hconjG_smooth.continuous.continuousAt.comp hval_prod
      refine hcont.preimage_mem_nhds ?_
      have h0 : conjG ((u₀, u₀).1.1, (u₀, u₀).2.1) = 1 := hconjG_zero
      rw [h0]; exact hf.localInverse.open_source.mem_nhds he_src
    have h_ev_B : ∀ᶠ w : B_opens × B_opens in 𝓝 (u₀, u₀), M_raw (w.1.1, w.2.1) ∈ B := by
      have hcont : ContinuousAt (fun w : B_opens × B_opens ↦ M_raw (w.1.1, w.2.1)) (u₀, u₀) :=
        hM_smooth.continuousAt.comp_of_eq hval_prod rfl
      refine hcont.preimage_mem_nhds ?_
      have h0 : M_raw ((u₀, u₀).1.1, (u₀, u₀).2.1) = 0 := by
        dsimp only [M_raw]; rw [hconjG_zero, he_one]; rfl
      rw [h0]; exact hB_open.mem_nhds h0B
    have hM_map_smooth : ContMDiffAt (𝓘(ℝ, q).prod 𝓘(ℝ, q)) 𝓘(ℝ, q) ∞ M_map (u₀, u₀) := by
      rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff B_opens M_map (u₀, u₀)]
      have hsub : ContMDiffAt (𝓘(ℝ, q).prod 𝓘(ℝ, q)) 𝓘(ℝ, q) ∞
          (fun w : B_opens × B_opens ↦ M_raw (w.1.1, w.2.1)) (u₀, u₀) :=
        hM_smooth.comp_of_eq ((hval_mdiff u₀).prodMap (hval_mdiff u₀)) rfl
      refine hsub.congr_of_eventuallyEq ?_
      filter_upwards [h_ev_B] with w hw
      change (M_map w).1 = M_raw (w.1.1, w.2.1); simp only [M_map, hw, ↓reduceDIte]
    have hcomp_smooth : ContMDiffAt (𝓘(ℝ, q).prod 𝓘(ℝ, q)) 𝓘(ℝ, q) ∞
        ((fun z : (G ⧸ K) × (G ⧸ K) ↦ z.1 * z.2) ∘
          Prod.map (φ (QuotientGroup.mk g₁)) (φ (QuotientGroup.mk g₂))) (u₀, u₀) := by
      refine ((hφ_loc (QuotientGroup.mk (g₁ * g₂)) (M_map (u₀, u₀))).contMDiffAt.comp
        (u₀, u₀) hM_map_smooth).congr_of_eventuallyEq ?_
      filter_upwards [h_ev_src, h_ev_B] with w hw_src hw_B
      simp only [Function.comp_apply, M_map, hw_B, ↓reduceDIte]; dsimp only [φ, σ, Prod.map]
      have hprod : conjG (w.1.1, w.2.1) =
          lieExp (I := I) ((e (conjG (w.1.1, w.2.1))).1 : LeftInvariantDerivation I G) *
          lieExp (I := I) (M_raw (w.1.1, w.2.1) : LeftInvariantDerivation I G) := by
        rw [← he_symm_apply _ (e.map_source hw_src), e.left_inv hw_src]
      have h1K : lieExp (I := I)
          ((e (conjG (w.1.1, w.2.1))).1 : LeftInvariantDerivation I G) ∈ K :=
        TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hK (e (conjG (w.1.1, w.2.1))).1.2
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        ← one_mul (QuotientGroup.mk (lieExp (I := I) (M_raw (w.1.1, w.2.1) :
          LeftInvariantDerivation I G))),
        ← (QuotientGroup.eq_one_iff _).mpr h1K, ← QuotientGroup.mk_mul, ← hprod,
        ← QuotientGroup.mk_mul]
      congr 1; dsimp only [conjG]; group
    have hcomp_inv : ContMDiffAt (𝓘(ℝ, q).prod 𝓘(ℝ, q)) 𝓘(ℝ, q) ∞
        (((fun z : (G ⧸ K) × (G ⧸ K) ↦ z.1 * z.2) ∘
            Prod.map (φ (QuotientGroup.mk g₁)) (φ (QuotientGroup.mk g₂))) ∘
          Prod.map h1.localInverse h2.localInverse)
        (φ (QuotientGroup.mk g₁) u₀, φ (QuotientGroup.mk g₂) u₀) :=
      hcomp_smooth.comp_of_eq
        (h1.contMDiffAt_localInverse.prodMap h2.contMDiffAt_localInverse)
        (Prod.ext (h1.localInverse_left_inv h1.localInverse_mem_target)
          (h2.localInverse_left_inv h2.localInverse_mem_target))
    have hmul_at : ContMDiffAt (𝓘(ℝ, q).prod 𝓘(ℝ, q)) 𝓘(ℝ, q) ∞
        (fun z : (G ⧸ K) × (G ⧸ K) ↦ z.1 * z.2)
        (φ (QuotientGroup.mk g₁) u₀, φ (QuotientGroup.mk g₂) u₀) := by
      refine hcomp_inv.congr_of_eventuallyEq ?_
      filter_upwards [h1.localInverse_eventuallyEq_right.comp_tendsto
          (continuous_fst.tendsto (φ (QuotientGroup.mk g₁) u₀, φ (QuotientGroup.mk g₂) u₀)),
        h2.localInverse_eventuallyEq_right.comp_tendsto
          (continuous_snd.tendsto (φ (QuotientGroup.mk g₁) u₀, φ (QuotientGroup.mk g₂) u₀))]
        with z hz1 hz2
      dsimp only [Function.comp_apply, Prod.map, id_eq] at hz1 hz2 ⊢; rw [hz1, hz2]
    rwa [hφ0, hφ0] at hmul_at
  have hinv : ContMDiff 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ (fun x : G ⧸ K ↦ x⁻¹) := by
    classical
    intro q₁
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    let h1 := hφ_loc (QuotientGroup.mk g₁) u₀
    let invG : q → G := fun w ↦
      g₁ * (lieExp (I := I) (w : LeftInvariantDerivation I G))⁻¹ * g₁⁻¹
    have hinvG_zero : invG 0 = 1 := by simp [invG]
    have hinvG_smooth : ContMDiff 𝓘(ℝ, q) I ∞ invG :=
      (contMDiff_const.mul ((contMDiff_inv I ∞).comp
        ((contMDiff_lieExp (I := I) (G := G)).comp q.subtypeL.contDiff.contMDiff))).mul
        contMDiff_const
    let I_raw : q → q := fun w ↦ (e (invG w)).2
    have hI_smooth : ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ I_raw 0 := by
      have he0 : ContMDiffAt I 𝓘(ℝ, p × q) ∞ e (invG 0) := by rw [hinvG_zero]; exact he_smooth
      exact contDiff_snd.contMDiff.contMDiffAt.comp 0 (he0.comp 0 hinvG_smooth.contMDiffAt)
    let I_map : B_opens → B_opens := fun w ↦
      if hw : I_raw w.1 ∈ B then ⟨I_raw w.1, hw⟩ else u₀
    have h_ev_src : ∀ᶠ w : B_opens in 𝓝 u₀, invG w.1 ∈ e.source := by
      have hcont : ContinuousAt (fun w : B_opens ↦ invG w.1) u₀ :=
        (hinvG_smooth.continuous.continuousAt (x := u₀.1)).comp continuous_subtype_val.continuousAt
      refine hcont.preimage_mem_nhds ?_
      have h0 : invG u₀.1 = 1 := hinvG_zero
      rw [h0]; exact hf.localInverse.open_source.mem_nhds he_src
    have h_ev_B : ∀ᶠ w : B_opens in 𝓝 u₀, I_raw w.1 ∈ B := by
      have hcont : ContinuousAt (fun w : B_opens ↦ I_raw w.1) u₀ :=
        (hI_smooth.continuousAt (x := u₀.1)).comp continuous_subtype_val.continuousAt
      refine hcont.preimage_mem_nhds ?_
      have h0 : I_raw u₀.1 = 0 := by dsimp only [I_raw]; rw [hinvG_zero, he_one]; rfl
      rw [h0]; exact hB_open.mem_nhds h0B
    have hI_map_smooth : ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ I_map u₀ := by
      rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff B_opens I_map u₀]
      refine (hI_smooth.comp u₀ (hval_mdiff u₀)).congr_of_eventuallyEq ?_
      filter_upwards [h_ev_B] with w hw
      change (I_map w).1 = I_raw w.1; simp only [I_map, hw, ↓reduceDIte]
    have hcomp_smooth : ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞
        ((fun z : G ⧸ K ↦ z⁻¹) ∘ φ (QuotientGroup.mk g₁)) u₀ := by
      refine ((hφ_loc (QuotientGroup.mk g₁⁻¹) (I_map u₀)).contMDiffAt.comp u₀
        hI_map_smooth).congr_of_eventuallyEq ?_
      filter_upwards [h_ev_src, h_ev_B] with w hw_src hw_B
      simp only [Function.comp_apply, I_map, hw_B, ↓reduceDIte]; dsimp only [φ, σ]
      have hprod : invG w.1 =
          lieExp (I := I) ((e (invG w.1)).1 : LeftInvariantDerivation I G) *
          lieExp (I := I) (I_raw w.1 : LeftInvariantDerivation I G) := by
        rw [← he_symm_apply _ (e.map_source hw_src), e.left_inv hw_src]
      have h1K : lieExp (I := I) ((e (invG w.1)).1 : LeftInvariantDerivation I G) ∈ K :=
        TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hK (e (invG w.1)).1.2
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv,
        ← one_mul (QuotientGroup.mk (lieExp (I := I) (I_raw w.1 :
          LeftInvariantDerivation I G))),
        ← (QuotientGroup.eq_one_iff _).mpr h1K, ← QuotientGroup.mk_mul, ← hprod,
        ← QuotientGroup.mk_mul]
      congr 1; dsimp only [invG]; group
    have hinv_at : ContMDiffAt 𝓘(ℝ, q) 𝓘(ℝ, q) ∞ (fun z : G ⧸ K ↦ z⁻¹)
        (φ (QuotientGroup.mk g₁) u₀) := by
      refine (hcomp_smooth.comp_of_eq h1.contMDiffAt_localInverse
        (h1.localInverse_left_inv h1.localInverse_mem_target)).congr_of_eventuallyEq ?_
      filter_upwards [h1.localInverse_eventuallyEq_right] with z hz
      dsimp only [Function.comp_apply, id_eq] at hz ⊢; rw [hz]
    rwa [hφ0] at hinv_at
  let hLieQ : LieGroup 𝓘(ℝ, q) ∞ (G ⧸ K) :=
    { hmanQ with contMDiff_mul := hmul, contMDiff_inv := hinv }
  have hfin : Module.finrank ℝ q +
      Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K) = Module.finrank ℝ E := by
    have hdimE : Module.finrank ℝ (LeftInvariantDerivation I G) = Module.finrank ℝ E :=
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := I) (G := G)).toLinearEquiv.finrank_eq
    have hp_eq : Module.finrank ℝ p =
        Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K) := rfl
    rw [← hp_eq, add_comm, Submodule.finrank_add_eq_of_isCompl hpq, hdimE]
  exact ⟨q, inferInstance, inferInstance, inferInstance, csQ, hLieQ, inferInstance, hfin⟩

/-- Commutator-in-ideal product lemma (`Lemma lema212`, `main.tex:265-269, 637-640`): if
`K ≤ G` is a closed normal subgroup and `⁅X, Y⁆ ∈ Lie(K)`, then
`exp X * exp Y = exp (X + Y) * k` for some `k ∈ K`. -/
theorem lieExp_add_mem_leftCoset_of_lie_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] (K : Subgroup G) [K.Normal] (hK : IsClosed (K : Set G))
    {X Y : LeftInvariantDerivation I G}
    (hXY : ⁅X, Y⁆ ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K) :
    ∃ k ∈ K, lieExp (I := I) X * lieExp (I := I) Y = lieExp (I := I) (X + Y) * k := by
  obtain ⟨Q, hQ1, hQ2, hQ3, csQ, hLieQ, hT2Q, _⟩ := exists_quotient_lieGroup_data I K hK
  let _ := hQ1; let _ := hQ2; let _ := hQ3; let _ := csQ; let _ := hLieQ; let _ := hT2Q
  let π : G →ₜ* G ⧸ K :=
    { toMonoidHom := QuotientGroup.mk' K
      continuous_toFun := continuous_quot_mk }
  have hker : π.lieMap (I := I) (I' := 𝓘(ℝ, Q)) ⁅X, Y⁆ = 0 := by
    apply oneParameterSubgroupEquiv.injective; ext x : 1
    simp only [oneParameterSubgroupEquiv_apply]
    rw [← ofAdd_toAdd x, oneParameterSubgroup_apply, oneParameterSubgroup_apply, smul_zero,
      lieExp_zero]
    rw [← map_smul, ← π.map_lieExp (I := I) (I' := 𝓘(ℝ, Q))]
    have hmemK : lieExp (I := I) (Multiplicative.toAdd x • ⁅X, Y⁆) ∈ K :=
      (TauCeti.Lie.mem_lieSubalgebraOfSubgroup hK).mp hXY _
    change QuotientGroup.mk (lieExp (I := I) (Multiplicative.toAdd x • ⁅X, Y⁆)) = (1 : G ⧸ K)
    exact (QuotientGroup.eq_one_iff _).mpr hmemK
  have hcommQ : ⁅π.lieMap (I := I) (I' := 𝓘(ℝ, Q)) X,
      π.lieMap (I := I) (I' := 𝓘(ℝ, Q)) Y⁆ = 0 := by
    rw [← LieHom.map_lie]; exact hker
  have hq_eq : (QuotientGroup.mk (lieExp (I := I) (X + Y)) : G ⧸ K) =
      QuotientGroup.mk (lieExp (I := I) X * lieExp (I := I) Y) := by
    change π (lieExp (I := I) (X + Y)) = π (lieExp (I := I) X) * π (lieExp (I := I) Y)
    rw [π.map_lieExp (I := I) (I' := 𝓘(ℝ, Q)), π.map_lieExp (I := I) (I' := 𝓘(ℝ, Q)),
      π.map_lieExp (I := I) (I' := 𝓘(ℝ, Q)), map_add,
      TauCeti.Lie.lieExp_add_of_lie_eq_zero hcommQ]
  refine ⟨(lieExp (I := I) (X + Y))⁻¹ * (lieExp (I := I) X * lieExp (I := I) Y),
    QuotientGroup.eq.mp hq_eq, by group⟩

/-- On a connected finite-dimensional real Lie group, if the center Lie subalgebra equals `⊤`,
then the center subgroup equals `⊤`. -/
theorem centerSubgroup_eq_top_of_centerSubalgebra_eq_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] (φ : G ≃ₜ* G)
    (h : (lieAut I φ).centerSubalgebra = ⊤) :
    centerSubgroup I φ = ⊤ := by
  rw [centerSubgroup_def, h]
  have hset :
      (lieExp (I := I) '' ((⊤ : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
        Set (LeftInvariantDerivation I G))) =
      Set.range (lieExp (I := I) (G := G)) := by
    ext g; simp
  rw [hset]
  exact TauCeti.closure_range_lieExp_eq_top (I := I) (G := G)

/-- A Lie algebra automorphism preserves every term of the derived series. -/
theorem lieEquiv_mem_derivedSeries
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (ξ : L ≃ₗ⁅ℝ⁆ L) (m : ℕ) {X : L} (hX : X ∈ LieAlgebra.derivedSeries ℝ L m) :
    ξ X ∈ LieAlgebra.derivedSeries ℝ L m := by
  induction m generalizing X with
  | zero =>
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubalgebra.mem_top _
  | succ m ihm =>
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ] at hX ⊢
    induction hX using LieSubmodule.lieSpan_induction with
    | mem _ h =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩ := h
      have heq : ξ ⁅a, b⁆ = ⁅(⟨ξ a, ihm ha⟩ : LieAlgebra.derivedSeries ℝ L m),
          (⟨ξ b, ihm hb⟩ : LieAlgebra.derivedSeries ℝ L m)⁆ := LieEquiv.map_lie ξ a b
      rw [heq]; exact LieSubmodule.lie_mem_lie (ihm ha) (ihm hb)
    | zero => simp
    | add _ _ _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | smul c _ _ iha => rw [map_smul]; exact Submodule.smul_mem _ c iha
    | lie x _ _ ihy =>
      rw [LieEquiv.map_lie]
      exact LieSubmodule.lie_mem _ ihy

/-- A `LieEquiv` on a finite-dimensional real Lie algebra that maps a submodule into itself
has its inverse map that submodule into itself. -/
theorem lieEquiv_symm_mem_of_mapsTo
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (ξ : L ≃ₗ⁅ℝ⁆ L) (S : Submodule ℝ L) (hS : ∀ X ∈ S, ξ X ∈ S)
    {X : L} (hX : X ∈ S) : ξ.symm X ∈ S := by
  let res := ξ.toLinearEquiv.restrict hS
  have hinj : Function.Injective res := fun a b h ↦
    Subtype.ext (ξ.injective (congrArg Subtype.val h))
  obtain ⟨⟨Y, hY⟩, hYX⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
    hinj ⟨X, hX⟩
  have h1 : ξ Y = X := congrArg Subtype.val hYX
  rw [← h1, ξ.symm_apply_apply]
  exact hY

/-- Conjugation by `lieExp Z` preserves a subspace `W ≤ 𝔤` whenever `⁅Z, ·⁆` preserves `W`. -/
theorem Ad_lieExp_mem_of_forall_lie_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G]
    {W : Submodule ℝ (LeftInvariantDerivation I G)} {Z Y : LeftInvariantDerivation I G}
    (hZ : ∀ X ∈ W, ⁅Z, X⁆ ∈ W) (hY : Y ∈ W) :
    TauCeti.Lie.Ad (I := I) (lieExp (I := I) Z) Y ∈ W := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  have : CompleteSpace (LeftInvariantDerivation I G) := FiniteDimensional.completeSpace ℝ _
  let adLin : LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I G :=
    LieAlgebra.ad ℝ (LeftInvariantDerivation I G) Z
  let adZ : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
    adLin.toContinuousLinearMap
  have hpow : ∀ n : ℕ, ((adZ ^ n) Y) ∈ W := by
    intro n; induction n with
    | zero => simpa using hY
    | succ n ihn =>
      rw [pow_succ', mul_apply_eq_comp]
      change ⁅Z, (adZ ^ n) Y⁆ ∈ W
      exact hZ _ ihn
  rw [LeftInvariantDerivation.Ad_lieExp_apply (I := I) Z Y]
  change NormedSpace.exp adZ Y ∈ W
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hs : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • adZ ^ n) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) adZ).of_norm
  have hrange : Tendsto (Finset.range : ℕ → Finset ℕ) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun s ↦
      ⟨s.sup id + 1, fun n hn k hk ↦
        Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hk)
          (Nat.lt_of_succ_le hn))⟩
  have hlim : Tendsto
      (fun n : ℕ ↦ (∑ m ∈ Finset.range n, (m.factorial : ℝ)⁻¹ • adZ ^ m) Y)
      atTop (𝓝 ((∑' n : ℕ, (n.factorial : ℝ)⁻¹ • adZ ^ n) Y)) :=
    ((ContinuousLinearMap.apply ℝ (LeftInvariantDerivation I G) Y).continuous.tendsto _).comp
      (hs.hasSum.comp hrange)
  refine (Submodule.isClosed_of_finiteDimensional W).mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ ?_)
  rw [sum_apply]
  refine Submodule.sum_mem W fun m _ ↦ ?_
  rw [smul_apply]; exact W.smul_mem _ (hpow m)

end Helpers

end Papers.arxiv_2302_00145
