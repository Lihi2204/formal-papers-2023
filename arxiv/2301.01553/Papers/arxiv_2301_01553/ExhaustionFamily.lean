module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Ichiki, "Non-density of C0-Stable
   Mappings on Non-compact Manifolds", arXiv:2301.01553, https://arxiv.org/abs/2301.01553, DOI:
   https://doi.org/10.1093/imrn/rnad288. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.Data.Rat.Denumerable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import PaperLib.Geometry.Manifold.WhitneyTopology.Stability
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic
import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Exhaustion Family, Disjoint Charts, and Base Map (Step 1)

This module formalizes Step 1 of the proof of Theorem 2.2 in Shunsuke
Ichiki, *"Non-density of $C^0$-stable mappings on non-compact manifolds"* (`arXiv:2301.01553v1`),
constructing the target coordinate diffeomorphism $(V, \psi)$, exhausting shells, pairwise
disjoint coordinate charts $(U_\alpha, \varphi_\alpha)$, nested shrinking balls $U_\alpha'$,
compactly supported cutoff functions $\rho_\alpha$, rational enumeration $\gamma$, and the base
smooth map $f : N \to P$ (Eq. (3.1)).

## Main declarations

- `Papers.«arxiv-2301.01553».exists_target_diffeomorph_euclidean`: existence of a coordinate
  neighborhood $(V, \psi)$ of $P$ diffeomorphic to $\mathbb{R}^p$.
- `Papers.«arxiv-2301.01553».ExhaustionBumpFamily`: bundled Step 1 exhaustion, chart, cutoff,
  and base-map family.
- `Papers.«arxiv-2301.01553».exists_exhaustionBumpFamily`: existence of `ExhaustionBumpFamily`
  for any non-compact manifold $N$ and nonempty manifold $P$ of dimension $p \ge 1$.

## Source correspondence

- `main.tex`:
  - Section 3, STEP 1 (Eq. (3.1)): `Papers.«arxiv-2301.01553».ExhaustionBumpFamily`,
    `Papers.«arxiv-2301.01553».exists_exhaustionBumpFamily`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2301_01553

/-! ### Target coordinate diffeomorphism and second-order chain rule -/

section TargetChart

/-- Any nonempty finite-dimensional boundaryless smooth manifold `P` of dimension `p`
admits an open neighborhood `V` $C^\infty$-diffeomorphic to `EuclideanSpace ℝ (Fin p)`. -/
theorem exists_target_diffeomorph_euclidean
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
    {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold IN ∞ P]
    [Nonempty P] :
    ∃ V : TopologicalSpace.Opens P,
      Nonempty (V ≃ₘ^∞⟮IN, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))⟯
        EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) := by
  let p : ℕ := Module.finrank ℝ F
  let y₀ : P := Classical.arbitrary P
  let eF : F ≃L[ℝ] EuclideanSpace ℝ (Fin p) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [p])
  let z₀ : F := extChartAt IN y₀ y₀
  have hz₀_tgt : z₀ ∈ (extChartAt IN y₀).target := mem_extChartAt_target y₀
  have hcont_map : Continuous (fun w : EuclideanSpace ℝ (Fin p) ↦ z₀ + eF.symm w) :=
    continuous_const.add eF.symm.continuous
  have h0_mem : z₀ + eF.symm (0 : EuclideanSpace ℝ (Fin p)) ∈ (extChartAt IN y₀).target := by
    simpa using hz₀_tgt
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    ((hcont_map.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target y₀).mem_nhds h0_mem)))
  let WF : Set F := (fun z : F ↦ eF (z - z₀)) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin p)) δ
  have hWF_open : IsOpen WF :=
    Metric.isOpen_ball.preimage (eF.continuous.comp (continuous_id.sub continuous_const))
  have hWF_sub : WF ⊆ (extChartAt IN y₀).target := by
    intro z hz
    have hball : eF (z - z₀) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) δ := hz
    have hmem := hδ_ball hball
    change z₀ + eF.symm (eF (z - z₀)) ∈ (extChartAt IN y₀).target at hmem
    simpa [z₀] using hmem
  let Vset : Set P := (extChartAt IN y₀).source ∩ (extChartAt IN y₀) ⁻¹' WF
  have hV_open : IsOpen Vset :=
    (continuousOn_extChartAt y₀).isOpen_inter_preimage (isOpen_extChartAt_source y₀) hWF_open
  let V : TopologicalSpace.Opens P := ⟨Vset, hV_open⟩
  have hV_sub_src : (V : Set P) ⊆ (extChartAt IN y₀).source := inter_subset_left
  have hV_maps_unit : ∀ y : V,
      δ⁻¹ • eF (extChartAt IN y₀ y.1 - z₀) ∈ TauCeti.unitBallOpens (EuclideanSpace ℝ (Fin p)) := by
    intro y
    rw [TauCeti.mem_unitBallOpens, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
    have hy_wf : eF (extChartAt IN y₀ y.1 - z₀) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) δ :=
      y.2.2
    rw [Metric.mem_ball, dist_zero_right] at hy_wf
    exact (inv_mul_lt_iff₀ hδ_pos).mpr (by simpa [mul_comm] using hy_wf)
  let B := TauCeti.unitBallDiffeomorph (EuclideanSpace ℝ (Fin p))
  have hB_wf : ∀ x : EuclideanSpace ℝ (Fin p),
      z₀ + eF.symm (δ • ((B.symm x : _) : EuclideanSpace ℝ (Fin p))) ∈ WF := by
    intro x
    have hx_ball : ‖((B.symm x : _) : EuclideanSpace ℝ (Fin p))‖ < 1 :=
      TauCeti.mem_unitBallOpens.mp (B.symm x).2
    change eF ((z₀ + eF.symm (δ • ((B.symm x : _) : EuclideanSpace ℝ (Fin p)))) - z₀) ∈
      Metric.ball 0 δ
    rw [add_sub_cancel_left, eF.apply_symm_apply, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hδ_pos.le]
    simpa using mul_lt_mul_of_pos_left hx_ball hδ_pos
  have hB_maps_V : ∀ x : EuclideanSpace ℝ (Fin p),
      (extChartAt IN y₀).symm (z₀ + eF.symm (δ • ((B.symm x : _) : EuclideanSpace ℝ (Fin p)))) ∈
        V := by
    intro x
    have htgt := hWF_sub (hB_wf x)
    refine ⟨(extChartAt IN y₀).map_target htgt, ?_⟩
    change extChartAt IN y₀ ((extChartAt IN y₀).symm _) ∈ WF
    rw [(extChartAt IN y₀).right_inv htgt]
    exact hB_wf x
  let ψ : V ≃ₘ^∞⟮IN, 𝓘(ℝ, EuclideanSpace ℝ (Fin p))⟯ EuclideanSpace ℝ (Fin p) :=
    { toFun := fun y ↦ B ⟨δ⁻¹ • eF (extChartAt IN y₀ y.1 - z₀), hV_maps_unit y⟩
      invFun := fun x ↦ ⟨(extChartAt IN y₀).symm
        (z₀ + eF.symm (δ • ((B.symm x : _) : EuclideanSpace ℝ (Fin p)))), hB_maps_V x⟩
      left_inv := fun y ↦ by
        dsimp only
        ext
        simp only [B.symm_apply_apply, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul,
          eF.symm_apply_apply, add_sub_cancel]
        exact (extChartAt IN y₀).left_inv y.2.1
      right_inv := fun x ↦ by
        dsimp only
        have htgt : z₀ + eF.symm (δ • ((B.symm x : _) : EuclideanSpace ℝ (Fin p))) ∈
            (extChartAt IN y₀).target :=
          hWF_sub (hB_wf x)
        have hsub : Subtype.mk
            (δ⁻¹ • eF (extChartAt IN y₀ ((extChartAt IN y₀).symm
              (z₀ + eF.symm (δ • ((B.symm x : _) : EuclideanSpace ℝ (Fin p))))) - z₀))
            (hV_maps_unit ⟨_, hB_maps_V x⟩) = B.symm x := by
          ext
          simp only [(extChartAt IN y₀).right_inv htgt, add_sub_cancel_left,
            eF.apply_symm_apply, smul_smul, inv_mul_cancel₀ hδ_pos.ne', one_smul]
        rw [hsub, B.apply_symm_apply]
      contMDiff_toFun := by
        refine B.contMDiff.comp ((ContMDiff.subtypeVal_comp_iff _ _).mp ?_)
        have hchart : ContMDiff IN 𝓘(ℝ, F) ∞ (fun y : V ↦ extChartAt IN y₀ y.1) :=
          (contMDiffOn_extChartAt (I := IN) (x := y₀)).comp_contMDiff contMDiff_subtype_val
            fun y ↦ (extChartAt_source IN y₀) ▸ y.2.1
        have hlin : ContDiff ℝ ∞ (fun z : F ↦ δ⁻¹ • eF (z - z₀)) :=
          (contDiff_const_smul δ⁻¹).comp (eF.contDiff.comp (contDiff_id.sub contDiff_const))
        exact hlin.contMDiff.comp hchart
      contMDiff_invFun := by
        refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
        have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, F) ∞
            (fun x : EuclideanSpace ℝ (Fin p) ↦
              z₀ + eF.symm (δ • ((B.symm x : _) : EuclideanSpace ℝ (Fin p)))) := by
          have hBval : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p))
              𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
              (fun x : EuclideanSpace ℝ (Fin p) ↦ ((B.symm x : _) : EuclideanSpace ℝ (Fin p))) :=
            contMDiff_subtype_val.comp B.symm.contMDiff
          have hlin : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin p) ↦ z₀ + eF.symm (δ • w)) :=
            contDiff_const.add (eF.symm.contDiff.comp (contDiff_const_smul δ))
          exact hlin.contMDiff.comp hBval
        exact (contMDiffOn_extChartAt_symm (I := IN) (x := y₀)).comp_contMDiff h1
          fun x ↦ hWF_sub (hB_wf x) }
  exact ⟨V, ⟨ψ⟩⟩


end TargetChart

/-! ### Step 1: Exhausting shells, disjoint coordinate charts, cutoffs, and $f$ -/

section Step1

private lemma exists_shell_radii_and_points
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {IN : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [NoncompactSpace N]
    (Φ : C^∞⟮IN, N; 𝓘(ℝ), ℝ⟯) (hΦ_prop : IsProperMap Φ) (hΦ_pos : ∀ q : N, 0 < Φ q) :
    ∃ (R : ℕ → ℝ) (q : ℕ → N),
      (∀ α, 0 < R α) ∧ StrictMono R ∧ Tendsto R atTop atTop ∧
        ∀ α, Φ (q α) ∈ Ioo (R α) (R (α + 1)) := by
  have hunbdd : ∀ M : ℝ, ∃ x : N, M < Φ x := by
    intro M
    by_contra! hle
    have hsub : (Set.univ : Set N) ⊆ Φ ⁻¹' Set.Icc 0 (max M 0) := fun x _ ↦
      ⟨(hΦ_pos x).le, (hle x).trans (le_max_left M 0)⟩
    have hcomp_pre : IsCompact (Φ ⁻¹' Set.Icc 0 (max M 0)) :=
      hΦ_prop.isCompact_preimage isCompact_Icc
    have hcomp_univ : IsCompact (Set.univ : Set N) :=
      hcomp_pre.of_isClosed_subset isClosed_univ hsub
    exact not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp hcomp_univ)
  have hstep : ∀ Rprev : ℝ, ∃ x : N, ∃ Rnext : ℝ,
      Rprev + 1 ≤ Rnext ∧ Φ x ∈ Ioo Rprev Rnext := by
    intro Rprev
    obtain ⟨x, hx⟩ := hunbdd Rprev
    exact ⟨x, max (Rprev + 1) (Φ x + 1), le_max_left _ _,
      ⟨hx, lt_of_lt_of_le (lt_add_one (Φ x)) (le_max_right _ _)⟩⟩
  let nextPair : (ℝ × N) → ℝ × N := fun p ↦
    let w := Classical.choose (hstep p.1)
    let Rnext := Classical.choose (Classical.choose_spec (hstep p.1))
    (Rnext, w)
  obtain ⟨x₀, _, _, _⟩ := hstep (1 : ℝ)
  let seq : ℕ → ℝ × N := Nat.rec (1, x₀) fun _ p ↦ nextPair p
  have hseq_R : ∀ α, (seq α).1 + 1 ≤ (seq (α + 1)).1 := fun α ↦
    (Classical.choose_spec (Classical.choose_spec (hstep (seq α).1))).1
  have hseq_pos : ∀ α, (0 : ℝ) < (seq α).1 := by
    intro α
    induction α with
    | zero => norm_num [seq]
    | succ α ih => linarith [hseq_R α]
  let R : ℕ → ℝ := fun α ↦ (seq α).1
  let q : ℕ → N := fun α ↦ (nextPair (seq α)).2
  have hR_mono : StrictMono R := strictMono_nat_of_lt_succ fun α ↦ by
    change (seq α).1 < (seq (α + 1)).1
    linarith [hseq_R α]
  have hR_ge : ∀ n : ℕ, 1 + (n : ℝ) ≤ R n := by
    intro n
    induction n with
    | zero => simp [R, seq]
    | succ n ih =>
      have h1 : (seq n).1 + 1 ≤ (seq (n + 1)).1 := hseq_R n
      push_cast
      change 1 + (n : ℝ) ≤ (seq n).1 at ih
      change (1 : ℝ) + ((n : ℝ) + 1) ≤ (seq (n + 1)).1
      linarith
  have hR_tendsto : Tendsto R atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨k, hk⟩ := exists_nat_ge B
      refine ⟨k, fun α hα ↦ ?_⟩
      have hkα : (k : ℝ) ≤ (α : ℝ) := Nat.cast_le.mpr hα
      linarith [hR_ge α]
  refine ⟨R, q, hseq_pos, hR_mono, hR_tendsto, fun α ↦ ?_⟩
  exact (Classical.choose_spec (Classical.choose_spec (hstep (seq α).1))).2

/-- Local precompact coordinate chart `(U, φ)` inside an open set `W ∋ q₀`, together with a
strictly smaller open ball `U' ⊆ closure U' ⊆ U` of coordinate radius `r ∈ (0, 1)`. -/
private lemma exists_local_chart_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (IN : ModelWithCorners ℝ E H) [IN.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold IN ∞ N] [T2Space N]
    {W : Set N} (hW_open : IsOpen W) {q₀ : N} (hq₀ : q₀ ∈ W) {r : ℝ} (hr0 : 0 < r) :
    ∃ (U : TopologicalSpace.Opens N) (U' : Set N)
      (φ : U ≃ₘ^∞⟮IN, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      q₀ ∈ U ∧ (U : Set N) ⊆ W ∧ IsCompact (closure (U : Set N)) ∧
        IsOpen U' ∧ q₀ ∈ U' ∧ closure U' ⊆ (U : Set N) ∧
        φ '' ((↑) ⁻¹' U') = Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r ∧
        ∀ hq₀U : q₀ ∈ U, φ ⟨q₀, hq₀U⟩ = 0 := by
  let n : ℕ := Module.finrank ℝ E
  let eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let z₀ : E := extChartAt IN q₀ q₀
  have hcont_map : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ z₀ + eE.symm w) :=
    continuous_const.add eE.symm.continuous
  have h0_mem_tgt : z₀ + eE.symm (0 : EuclideanSpace ℝ (Fin n)) ∈ (extChartAt IN q₀).target := by
    simp [z₀]
  have hmem_src : (extChartAt IN q₀).symm (z₀ + eE.symm (0 : EuclideanSpace ℝ (Fin n))) ∈
      (extChartAt IN q₀).source ∩ W := by
    refine ⟨(extChartAt IN q₀).map_target h0_mem_tgt, ?_⟩
    simpa [z₀, (extChartAt IN q₀).left_inv (mem_extChartAt_source q₀)] using hq₀
  have hpre_src :
      ((extChartAt IN q₀).symm ∘ fun w : EuclideanSpace ℝ (Fin n) ↦ z₀ + eE.symm w) ⁻¹'
        ((extChartAt IN q₀).source ∩ W) ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := by
    have hc1 : ContinuousAt (extChartAt IN q₀).symm (z₀ + eE.symm 0) :=
      (continuousOn_extChartAt_symm q₀).continuousAt
        ((isOpen_extChartAt_target q₀).mem_nhds h0_mem_tgt)
    have hc2 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) ↦ z₀ + eE.symm w) 0 :=
      hcont_map.continuousAt
    exact (hc1.comp_of_eq hcont_map.continuousAt (by simp [z₀])).preimage_mem_nhds
      (((isOpen_extChartAt_source q₀).inter hW_open).mem_nhds hmem_src)
  have hpre_tgt :
      (fun w : EuclideanSpace ℝ (Fin n) ↦ z₀ + eE.symm w) ⁻¹' (extChartAt IN q₀).target ∈
        𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
    hcont_map.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target q₀).mem_nhds h0_mem_tgt)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre_tgt hpre_src)
  have hδ_tgt : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2),
      z₀ + eE.symm w ∈ (extChartAt IN q₀).target := fun w hw ↦
    (hδ_ball (Metric.ball_subset_ball (half_le_self hδ_pos.le) hw)).1
  have hδ_closed_tgt : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2),
      z₀ + eE.symm w ∈ (extChartAt IN q₀).target := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hw_lt : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact (hδ_ball hw_lt).1
  have hδ_closed_mem : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 2),
      (extChartAt IN q₀).symm (z₀ + eE.symm w) ∈ (extChartAt IN q₀).source ∩ W := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hw_lt : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact (hδ_ball hw_lt).2
  let ρ : ℝ := δ / 2
  have hρ_pos : 0 < ρ := half_pos hδ_pos
  let WE : Set E := (fun z : E ↦ eE (z - z₀)) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ
  have hWE_open : IsOpen WE :=
    Metric.isOpen_ball.preimage (eE.continuous.comp (continuous_id.sub continuous_const))
  have hWE_sub : WE ⊆ (extChartAt IN q₀).target := fun z hz ↦ by
    have hball : eE (z - z₀) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ := hz
    have hmem := hδ_tgt _ hball
    simpa [z₀] using hmem
  let Uset : Set N := (extChartAt IN q₀).source ∩ (extChartAt IN q₀) ⁻¹' WE
  have hU_open : IsOpen Uset :=
    (continuousOn_extChartAt q₀).isOpen_inter_preimage (isOpen_extChartAt_source q₀) hWE_open
  let U : TopologicalSpace.Opens N := ⟨Uset, hU_open⟩
  have hq₀U : q₀ ∈ U := by
    refine ⟨mem_extChartAt_source q₀, ?_⟩
    change eE (extChartAt IN q₀ q₀ - z₀) ∈ Metric.ball 0 ρ
    simpa [z₀] using hρ_pos
  have hU_sub_W : (U : Set N) ⊆ W := fun q hq ↦ by
    have hw_ball : eE (extChartAt IN q₀ q - z₀) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ :=
      hq.2
    have hmem := hδ_closed_mem _ (Metric.ball_subset_closedBall hw_ball)
    have heq : (extChartAt IN q₀).symm (z₀ + eE.symm (eE (extChartAt IN q₀ q - z₀))) = q := by
      simp only [eE.symm_apply_apply, add_sub_cancel, (extChartAt IN q₀).left_inv hq.1]
    exact (heq ▸ hmem).2
  let K_U : Set N :=
    ((extChartAt IN q₀).symm ∘ fun w : EuclideanSpace ℝ (Fin n) ↦ z₀ + eE.symm w) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ
  have hK_U_comp : IsCompact K_U := by
    refine isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ |>.image_of_continuousOn ?_
    refine ContinuousOn.comp (continuousOn_extChartAt_symm q₀) hcont_map.continuousOn ?_
    intro w hw
    exact hδ_closed_tgt w hw
  have hU_sub_KU : (U : Set N) ⊆ K_U := fun q hq ↦ by
    refine ⟨eE (extChartAt IN q₀ q - z₀), Metric.ball_subset_closedBall hq.2, ?_⟩
    change (extChartAt IN q₀).symm (z₀ + eE.symm (eE (extChartAt IN q₀ q - z₀))) = q
    rw [eE.symm_apply_apply, add_sub_cancel, (extChartAt IN q₀).left_inv hq.1]
  have hclosure_U_comp : IsCompact (closure (U : Set N)) :=
    hK_U_comp.of_isClosed_subset isClosed_closure
      (hK_U_comp.isClosed.closure_subset_iff.mpr hU_sub_KU)
  have hU_maps_unit : ∀ q : U,
      ρ⁻¹ • eE (extChartAt IN q₀ q.1 - z₀) ∈ TauCeti.unitBallOpens (EuclideanSpace ℝ (Fin n)) := by
    intro q
    rw [TauCeti.mem_unitBallOpens, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
    have hball : eE (extChartAt IN q₀ q.1 - z₀) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ :=
      q.2.2
    rw [Metric.mem_ball, dist_zero_right] at hball
    exact (inv_mul_lt_iff₀ hρ_pos).mpr (by simpa [mul_comm] using hball)
  let B := TauCeti.unitBallDiffeomorph (EuclideanSpace ℝ (Fin n))
  have hB_we : ∀ x : EuclideanSpace ℝ (Fin n),
      z₀ + eE.symm (ρ • ((B.symm x : _) : EuclideanSpace ℝ (Fin n))) ∈ WE := by
    intro x
    have hx_ball : ‖((B.symm x : _) : EuclideanSpace ℝ (Fin n))‖ < 1 :=
      TauCeti.mem_unitBallOpens.mp (B.symm x).2
    change eE ((z₀ + eE.symm (ρ • ((B.symm x : _) : EuclideanSpace ℝ (Fin n)))) - z₀) ∈
      Metric.ball 0 ρ
    rw [add_sub_cancel_left, eE.apply_symm_apply, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hρ_pos.le]
    simpa using mul_lt_mul_of_pos_left hx_ball hρ_pos
  have hB_maps_U : ∀ x : EuclideanSpace ℝ (Fin n),
      (extChartAt IN q₀).symm (z₀ + eE.symm (ρ • ((B.symm x : _) : EuclideanSpace ℝ (Fin n)))) ∈
        U := by
    intro x
    have htgt := hWE_sub (hB_we x)
    refine ⟨(extChartAt IN q₀).map_target htgt, ?_⟩
    change extChartAt IN q₀ ((extChartAt IN q₀).symm _) ∈ WE
    rw [(extChartAt IN q₀).right_inv htgt]
    exact hB_we x
  let φ : U ≃ₘ^∞⟮IN, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun q ↦ B ⟨ρ⁻¹ • eE (extChartAt IN q₀ q.1 - z₀), hU_maps_unit q⟩
      invFun := fun x ↦ ⟨(extChartAt IN q₀).symm
        (z₀ + eE.symm (ρ • ((B.symm x : _) : EuclideanSpace ℝ (Fin n)))), hB_maps_U x⟩
      left_inv := fun q ↦ by
        dsimp only
        ext
        simp only [B.symm_apply_apply, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul,
          eE.symm_apply_apply, add_sub_cancel]
        exact (extChartAt IN q₀).left_inv q.2.1
      right_inv := fun x ↦ by
        dsimp only
        have htgt := hWE_sub (hB_we x)
        have hsub : Subtype.mk
            (ρ⁻¹ • eE (extChartAt IN q₀ ((extChartAt IN q₀).symm
              (z₀ + eE.symm (ρ • ((B.symm x : _) : EuclideanSpace ℝ (Fin n))))) - z₀))
            (hU_maps_unit ⟨_, hB_maps_U x⟩) = B.symm x := by
          ext
          simp only [(extChartAt IN q₀).right_inv htgt, add_sub_cancel_left,
            eE.apply_symm_apply, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
        rw [hsub, B.apply_symm_apply]
      contMDiff_toFun := by
        refine B.contMDiff.comp ((ContMDiff.subtypeVal_comp_iff _ _).mp ?_)
        have hchart : ContMDiff IN 𝓘(ℝ, E) ∞ (fun q : U ↦ extChartAt IN q₀ q.1) :=
          (contMDiffOn_extChartAt (I := IN) (x := q₀)).comp_contMDiff contMDiff_subtype_val
            fun q ↦ (extChartAt_source IN q₀).symm ▸ q.2.1
        have hlin : ContDiff ℝ ∞ (fun z : E ↦ ρ⁻¹ • eE (z - z₀)) :=
          (contDiff_const_smul ρ⁻¹).comp (eE.contDiff.comp (contDiff_id.sub contDiff_const))
        exact hlin.contMDiff.comp hchart
      contMDiff_invFun := by
        refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
        have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞
            (fun x : EuclideanSpace ℝ (Fin n) ↦
              z₀ + eE.symm (ρ • ((B.symm x : _) : EuclideanSpace ℝ (Fin n)))) := by
          have hBval : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
              𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
              (fun x : EuclideanSpace ℝ (Fin n) ↦ ((B.symm x : _) : EuclideanSpace ℝ (Fin n))) :=
            contMDiff_subtype_val.comp B.symm.contMDiff
          have hlin : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) ↦ z₀ + eE.symm (ρ • w)) :=
            contDiff_const.add (eE.symm.contDiff.comp (contDiff_const_smul ρ))
          exact hlin.contMDiff.comp hBval
        exact (contMDiffOn_extChartAt_symm (I := IN) (x := q₀)).comp_contMDiff h1
          fun x ↦ hWE_sub (hB_we x) }
  have hφ_q₀ : ∀ hq₀_mem : q₀ ∈ U, φ ⟨q₀, hq₀_mem⟩ = 0 := fun hq₀_mem ↦ by
    have hzero : Subtype.mk (ρ⁻¹ • eE (extChartAt IN q₀ q₀ - z₀)) (hU_maps_unit ⟨q₀, hq₀_mem⟩) =
        ⟨0, TauCeti.zero_mem_unitBallOpens _⟩ := by
      ext; simp [z₀]
    change B ⟨ρ⁻¹ • eE (extChartAt IN q₀ q₀ - z₀), hU_maps_unit ⟨q₀, hq₀_mem⟩⟩ = 0
    rw [hzero, TauCeti.unitBallDiffeomorph_zero]
  let U'_sub : Set U := φ ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
  have hU'_sub_open : IsOpen U'_sub := Metric.isOpen_ball.preimage φ.continuous
  let U' : Set N := ((↑) : U → N) '' U'_sub
  have hU'_open : IsOpen U' := U.isOpen.isOpenMap_subtype_val U'_sub hU'_sub_open
  have hq₀_U' : q₀ ∈ U' := by
    refine ⟨⟨q₀, hq₀U⟩, ?_, rfl⟩
    simp only [U'_sub, Set.mem_preimage, hφ_q₀ hq₀U, Metric.mem_ball, dist_self, hr0]
  have hpre_U' : ((↑) : U → N) ⁻¹' U' = U'_sub :=
    Subtype.val_injective.preimage_image U'_sub
  have hφ_img : φ '' ((↑) ⁻¹' U') = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
    rw [hpre_U']
    exact φ.toEquiv.image_preimage _
  let K_sub : Set U := φ ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
  have hK_sub_eq : K_sub = φ.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    ext q
    simp only [K_sub, Set.mem_preimage, Set.mem_image]
    constructor
    · intro hq
      exact ⟨φ q, hq, φ.symm_apply_apply q⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  have hK_sub_comp : IsCompact K_sub := by
    rw [hK_sub_eq]
    exact (isCompact_closedBall _ r).image φ.symm.continuous
  refine ⟨U, U', φ, hq₀U, hU_sub_W, hclosure_U_comp, hU'_open, hq₀_U', ?_, hφ_img, hφ_q₀⟩
  · have hK_comp : IsCompact (((↑) : U → N) '' K_sub) := hK_sub_comp.image continuous_subtype_val
    refine (hK_comp.isClosed.closure_subset_iff.mpr ?_).trans ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, Metric.ball_subset_closedBall hq, rfl⟩
    · rintro _ ⟨q, _, rfl⟩
      exact q.2

/-- A bundled Step 1 construction for non-compact smooth Hausdorff manifolds `N` and target
manifold `P` (with `p := Module.finrank ℝ F ≥ 1`), carrying a smooth proper exhaustion `Φ > 0`,
exhausting radii `R α`, sample points `q α`, pairwise disjoint precompact charts `(U α, φ α)`,
shrinking coordinate balls `U' α` of radius `r α → 0`, compactly supported cutoffs `ρ α`, rational
target enumeration `γ`, target diffeomorphism `(V, ψ)`, and smooth map `f : N → P`. -/
structure ExhaustionBumpFamily
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (IN : ModelWithCorners ℝ E H) [IN.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (IP : ModelWithCorners ℝ F G) [IP.Boundaryless]
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [IsManifold IN ∞ N]
    (P : Type*) [TopologicalSpace P] [ChartedSpace G P] [IsManifold IP ∞ P] where
  /-- Smooth proper exhaustion function `Φ : N → ℝ` bounded strictly below by `0`. -/
  Φ : C^∞⟮IN, N; 𝓘(ℝ), ℝ⟯
  /-- Properness of the smooth exhaustion function `Φ`. -/
  hΦ_prop : IsProperMap Φ
  /-- Strict positivity of `Φ` everywhere on `N`. -/
  hΦ_pos : ∀ q : N, 0 < Φ q
  /-- Strictly increasing exhausting radii `R α → ∞`. -/
  R : ℕ → ℝ
  /-- Strict positivity of each exhausting radius `R α`. -/
  hR_pos : ∀ α, 0 < R α
  /-- Strict monotonicity of the radius sequence `R`. -/
  hR_mono : StrictMono R
  /-- Divergence of the radius sequence `R α → +∞`. -/
  hR_tendsto : Tendsto R atTop atTop
  /-- Sequence of source points `q α` lying in the open shells `Φ ⁻¹' Ioo (R α) (R (α + 1))`. -/
  q : ℕ → N
  /-- Shell containment `R α < Φ (q α) < R (α + 1)` for every `α`. -/
  hq_shell : ∀ α, Φ (q α) ∈ Ioo (R α) (R (α + 1))
  /-- Precompact coordinate neighborhoods `U α` inside the shells `Φ ⁻¹' Ioo (R α) (R (α + 1))`. -/
  U : ℕ → TopologicalSpace.Opens N
  /-- Membership of the center point `q α` in `U α`. -/
  hq_mem_U : ∀ α, q α ∈ U α
  /-- Containment of `U α` inside the open exhaustion shell `Φ ⁻¹' Ioo (R α) (R (α + 1))`. -/
  hU_sub_shell : ∀ α, (U α : Set N) ⊆ Φ ⁻¹' Ioo (R α) (R (α + 1))
  /-- Compactness of the closure `closure (U α)`. -/
  hU_compact_closure : ∀ α, IsCompact (closure (U α : Set N))
  /-- Coordinate diffeomorphisms `φ α : U α ≃ₘ^∞ ℝ^n` sending `q α ↦ 0`. -/
  φ : ∀ α, (U α) ≃ₘ^∞⟮IN, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  /-- Centering condition `φ α (q α) = 0` for every `α`. -/
  hφ_q : ∀ α, φ α ⟨q α, hq_mem_U α⟩ = 0
  /-- Shrinking coordinate ball radii `r α → 0` with `0 < r α < 1`. -/
  r : ℕ → ℝ
  /-- Strict positivity of each shrinking coordinate radius `r α`. -/
  hr_pos : ∀ α, 0 < r α
  /-- Upper bound `r α < 1` on each shrinking coordinate radius. -/
  hr_lt_one : ∀ α, r α < 1
  /-- Convergence `r α → 0` as `α → ∞`. -/
  hr_tendsto : Tendsto r atTop (𝓝 0)
  /-- Nested open neighborhoods `U' α` with `φ α (U' α) = B^n(0, r α)` and `closure (U' α) ⊆ U α`.
  -/
  U' : ℕ → Set N
  /-- Openness of the nested ball neighborhood `U' α`. -/
  hU'_open : ∀ α, IsOpen (U' α)
  /-- Membership of the center point `q α` in `U' α`. -/
  hq_mem_U' : ∀ α, q α ∈ U' α
  /-- Relative compactness inclusion `closure (U' α) ⊆ U α`. -/
  hU'_closure_sub : ∀ α, closure (U' α) ⊆ U α
  /-- Coordinate image `φ α '' U' α = Metric.ball 0 (r α)`. -/
  hU'_ball : ∀ α, φ α '' ((↑) ⁻¹' U' α) =
    Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r α)
  /-- Smooth cutoff functions `ρ α : N → [0, 1]` equal to `1` near `closure (U' α)` and compactly
  supported inside `U α`. -/
  ρ : ℕ → N → ℝ
  /-- Smoothness of each cutoff function `ρ α`. -/
  hρ_smooth : ∀ α, ContMDiff IN 𝓘(ℝ) ∞ (ρ α)
  /-- Plateau condition `ρ α = 1` on a neighborhood of `closure (U' α)`. -/
  hρ_one : ∀ α, ∀ᶠ y in 𝓝ˢ (closure (U' α)), ρ α y = 1
  /-- Support containment `tsupport (ρ α) ⊆ U α`. -/
  hρ_tsupport : ∀ α, tsupport (ρ α) ⊆ U α
  /-- Range bound `0 ≤ ρ α y ≤ 1` for all `α` and `y`. -/
  hρ_range : ∀ α y, ρ α y ∈ Icc 0 1
  /-- Enumeration `γ : ℕ ≃ (Fin p → ℚ)`. -/
  γ : ℕ ≃ (Fin (Module.finrank ℝ F) → ℚ)
  /-- Target coordinate open neighborhood $V \subseteq P$. -/
  V : TopologicalSpace.Opens P
  /-- Target coordinate diffeomorphism $\psi : V \xrightarrow{\sim} \mathbb{R}^p$. -/
  ψ : V ≃ₘ^∞⟮IP, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))⟯
    EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  /-- Smooth map `f : C^∞(N, P)` constructed in Step 1 (Eq. (3.1)). -/
  f : C^∞⟮IN, N; IP, P⟯
  /-- Formula for `f` inside each coordinate neighborhood `U α` (Eq. (3.1)). -/
  hf_on_U : ∀ (α : ℕ) (y : U α),
    f y.1 = ψ.symm (ρ α y.1 • WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ F) ↦
      if (i : ℕ) = Module.finrank ℝ F - 1 then
        (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E), (φ α y j) ^ 2 + (γ α i : ℝ)
      else (γ α i : ℝ)))
  /-- Constant value `f y = ψ.symm 0` outside the union `⋃ α, U α`. -/
  hf_off_U : ∀ y : N, y ∉ ⋃ α, (U α : Set N) → f y = ψ.symm 0

namespace ExhaustionBumpFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IN : ModelWithCorners ℝ E H} [IN.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IP : ModelWithCorners ℝ F G} [IP.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold IN ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold IP ∞ P]

/-- The local Euclidean model map `η_α : ℝ^n → ℝ^p` from Step 1 of `main.tex`. -/
@[expose]
noncomputable def eta (D : ExhaustionBumpFamily IN IP N P) (α : ℕ)
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
  WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ F) ↦
    if (i : ℕ) = Module.finrank ℝ F - 1 then
      (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E), (x j) ^ 2 + (D.γ α i : ℝ)
    else (D.γ α i : ℝ))

/-- Defining formula for `ExhaustionBumpFamily.eta`. -/
theorem eta_def (D : ExhaustionBumpFamily IN IP N P) (α : ℕ)
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    D.eta α x = WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ F) ↦
      if (i : ℕ) = Module.finrank ℝ F - 1 then
        (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E), (x j) ^ 2 + (D.γ α i : ℝ)
      else (D.γ α i : ℝ)) := rfl

/-- Distinct coordinate neighborhoods `U α` and `U β` are pairwise disjoint. -/
lemma U_disjoint (D : ExhaustionBumpFamily IN IP N P) {α β : ℕ} (hne : α ≠ β) :
    Disjoint (D.U α : Set N) (D.U β : Set N) := by
  rw [Set.disjoint_left]
  intro y hyα hyβ
  have h1 := D.hU_sub_shell α hyα
  have h2 := D.hU_sub_shell β hyβ
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hR : D.R (α + 1) ≤ D.R β := D.hR_mono.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.2, h2.1]
  · have hR : D.R (β + 1) ≤ D.R α := D.hR_mono.monotone (Nat.succ_le_of_lt hlt)
    linarith [h1.1, h2.2]

/-- A point belonging to both `U α` and `U β` forces `α = β`. -/
lemma eq_of_mem_U_of_mem_U (D : ExhaustionBumpFamily IN IP N P) {α β : ℕ} {y : N}
    (hyα : y ∈ D.U α) (hyβ : y ∈ D.U β) : α = β := by
  by_contra hne
  exact Set.disjoint_left.mp (D.U_disjoint hne) hyα hyβ

/-- Inclusion of the inner neighborhood `U' α` in `U α`. -/
lemma U'_sub_U (D : ExhaustionBumpFamily IN IP N P) (α : ℕ) :
    D.U' α ⊆ (D.U α : Set N) :=
  subset_closure.trans (D.hU'_closure_sub α)

/-- Topological supports of distinct cutoff functions `ρ α` and `ρ β` are disjoint. -/
lemma tsupport_rho_disjoint (D : ExhaustionBumpFamily IN IP N P) {α β : ℕ} (hne : α ≠ β) :
    Disjoint (tsupport (D.ρ α)) (tsupport (D.ρ β)) :=
  (D.U_disjoint hne).mono (D.hρ_tsupport α) (D.hρ_tsupport β)

/-- Every cutoff function `ρ α` has compact support. -/
lemma hasCompactSupport_rho (D : ExhaustionBumpFamily IN IP N P) (α : ℕ) :
    HasCompactSupport (D.ρ α) :=
  (D.hU_compact_closure α).of_isClosed_subset (isClosed_tsupport _)
    ((D.hρ_tsupport α).trans subset_closure)

/-- The cutoff function `ρ α` equals `1` everywhere on `closure (U' α)`. -/
lemma rho_eq_one_on_closure_U' (D : ExhaustionBumpFamily IN IP N P) (α : ℕ) {y : N}
    (hy : y ∈ closure (D.U' α)) : D.ρ α y = 1 :=
  (D.hρ_one α).self_of_nhdsSet y hy

/-- The cutoff function `ρ α` vanishes outside `U α`. -/
lemma rho_eq_zero_of_notMem_U (D : ExhaustionBumpFamily IN IP N P) (α : ℕ) {y : N}
    (hy : y ∉ D.U α) : D.ρ α y = 0 :=
  image_eq_zero_of_notMem_tsupport fun hsup ↦ hy (D.hρ_tsupport α hsup)

/-- The base map `f` takes all its values inside the target coordinate neighborhood `V`. -/
lemma f_mem_V (D : ExhaustionBumpFamily IN IP N P) (y : N) : D.f y ∈ D.V := by
  by_cases hy : ∃ α, y ∈ D.U α
  · obtain ⟨α, hyα⟩ := hy
    rw [D.hf_on_U α ⟨y, hyα⟩]
    exact (D.ψ.symm _).2
  · have hy' : y ∉ ⋃ α, (D.U α : Set N) := by
      simpa [Set.mem_iUnion] using hy
    rw [D.hf_off_U y hy']
    exact (D.ψ.symm 0).2

/-- On `closure (U' α)`, the chart expression `ψ ∘ f` agrees with `eta α ∘ φ α`. -/
lemma f_on_U'_eq (D : ExhaustionBumpFamily IN IP N P) (α : ℕ) {y : D.U α}
    (hy : y.1 ∈ closure (D.U' α)) :
    D.ψ ⟨D.f y.1, D.f_mem_V y.1⟩ = D.eta α (D.φ α y) := by
  apply D.ψ.symm.injective
  have hval : D.f y.1 = (D.ψ.symm (D.eta α (D.φ α y)) : P) := by
    rw [D.hf_on_U α y, D.rho_eq_one_on_closure_U' α hy, one_smul]
    rfl
  ext1
  have hleft : (D.ψ.symm (D.ψ ⟨D.f y.1, D.f_mem_V y.1⟩) : P) = D.f y.1 :=
    congrArg Subtype.val (D.ψ.symm_apply_apply ⟨D.f y.1, D.f_mem_V y.1⟩)
  exact hleft.trans hval

/-- At the center point `q α`, `ψ (f (q α))` equals the rational tuple `γ α`. -/
lemma f_at_q_eq_gamma (D : ExhaustionBumpFamily IN IP N P) (α : ℕ) :
    D.ψ ⟨D.f (D.q α), D.f_mem_V (D.q α)⟩ =
      WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ F) ↦ (D.γ α i : ℝ)) := by
  have h := D.f_on_U'_eq α (y := ⟨D.q α, D.hq_mem_U α⟩) (subset_closure (D.hq_mem_U' α))
  rw [h, D.hφ_q α]
  ext i
  simp only [eta, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, zero_add]
  split_ifs <;> rfl

/-- The complement `⋂ α, (closure (U' α))ᶜ` of the locally finite family `{closure (U' α)}` is open
in `N`. -/
lemma isOpen_avoidClosureU' (D : ExhaustionBumpFamily IN IP N P) :
    IsOpen (⋂ α : ℕ, (closure (D.U' α))ᶜ) := by
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  obtain ⟨β, hβ⟩ := tendsto_atTop_atTop.mp D.hR_tendsto (D.Φ q + 1)
  let W : Set N :=
    (D.Φ ⁻¹' Set.Iio (D.R β)) ∩ ⋂ α ∈ Finset.range (β + 1), (closure (D.U' α))ᶜ
  have hW_open : IsOpen W :=
    (isOpen_Iio.preimage D.Φ.contMDiff.continuous).inter
      (isOpen_biInter_finset fun _ _ ↦ isClosed_closure.isOpen_compl)
  refine ⟨W, fun y hy s hs ↦ ?_, hW_open, ?_⟩
  · rcases hs with ⟨α, rfl⟩
    by_cases hα : α < β + 1
    · exact Set.mem_iInter₂.mp hy.2 α (Finset.mem_range.mpr hα)
    · have hβ_le : β < α := by omega
      have hy_lt : D.Φ y < D.R β := hy.1
      intro hy_cl
      have hy_U : y ∈ D.U α := D.hU'_closure_sub α hy_cl
      have hy_gt : D.R α < D.Φ y := (D.hU_sub_shell α hy_U).1
      have hR_le : D.R β ≤ D.R α := D.hR_mono.monotone hβ_le.le
      linarith
  · refine ⟨?_, Set.mem_iInter₂.mpr fun α _ ↦ Set.mem_iInter.mp hq α⟩
    change D.Φ q < D.R β
    linarith [hβ β le_rfl]

/-- Existence of the enumeration `γ : ℕ ≃ (Fin p → ℚ)` implies `1 ≤ dim P`. -/
lemma one_le_finrank_target (D : ExhaustionBumpFamily IN IP N P) :
    1 ≤ Module.finrank ℝ F := by
  by_contra! h0
  have hfin : Module.finrank ℝ F = 0 := by omega
  have hsub : Subsingleton (Fin (Module.finrank ℝ F) → ℚ) :=
    ⟨fun a b ↦ funext fun i ↦ Fin.elim0 (hfin ▸ i)⟩
  exact Nat.zero_ne_one (D.γ.injective (Subsingleton.elim (D.γ 0) (D.γ 1)))

end ExhaustionBumpFamily


/-- Existence of a complete Step 1 `ExhaustionBumpFamily` on any non-compact, finite-dimensional,
boundaryless, second-countable Hausdorff smooth manifold `N` into any nonempty finite-dimensional,
boundaryless smooth manifold `P` of dimension `p ≥ 1`. -/
theorem exists_exhaustionBumpFamily
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (IN : ModelWithCorners ℝ E H) [IN.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (IP : ModelWithCorners ℝ F G) [IP.Boundaryless]
    (hp : 1 ≤ Module.finrank ℝ F)
    (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [IsManifold IN ∞ N] [T2Space N]
    [SecondCountableTopology N] [NoncompactSpace N]
    (P : Type*) [TopologicalSpace P] [ChartedSpace G P] [IsManifold IP ∞ P]
    [Nonempty P] :
    Nonempty (ExhaustionBumpFamily IN IP N P) := by
  classical
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional IN
  obtain ⟨σ, hσ_prop, hσ_nonneg⟩ := TauCeti.exists_contMDiffMap_isProperMap_nonneg (M := N) IN
  let Φ : C^∞⟮IN, N; 𝓘(ℝ), ℝ⟯ :=
    Manifold.contMDiffMapMk IN 𝓘(ℝ) (fun q ↦ σ q + 1) (σ.contMDiff.add contMDiff_const)
  have hΦ_prop : IsProperMap Φ := by
    have heq : (Φ : N → ℝ) = (fun t : ℝ ↦ t + 1) ∘ σ := rfl
    rw [heq]
    exact (Homeomorph.addRight (1 : ℝ)).isProperMap.comp hσ_prop
  have hΦ_pos : ∀ q : N, 0 < Φ q := fun q ↦ by
    change 0 < σ q + 1
    linarith [hσ_nonneg q]
  obtain ⟨R, q, hR_pos, hR_mono, hR_tendsto, hq_shell⟩ :=
    exists_shell_radii_and_points Φ hΦ_prop hΦ_pos
  let r : ℕ → ℝ := fun α ↦ 1 / (α + 2 : ℝ)
  have hr_pos : ∀ α, 0 < r α := fun α ↦ by positivity
  have hr_lt_one : ∀ α, r α < 1 := fun α ↦ by
    dsimp [r]
    rw [div_lt_one (by positivity)]
    linarith
  have hr_tendsto : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hchart_ex : ∀ α : ℕ, ∃ (U : TopologicalSpace.Opens N) (U' : Set N)
      (φ : U ≃ₘ^∞⟮IN, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      q α ∈ U ∧ (U : Set N) ⊆ Φ ⁻¹' Ioo (R α) (R (α + 1)) ∧ IsCompact (closure (U : Set N)) ∧
        IsOpen U' ∧ q α ∈ U' ∧ closure U' ⊆ (U : Set N) ∧
        φ '' ((↑) ⁻¹' U') = Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r α) ∧
        ∀ hqU : q α ∈ U, φ ⟨q α, hqU⟩ = 0 := fun α ↦
    exists_local_chart_ball IN (isOpen_Ioo.preimage Φ.contMDiff.continuous) (hq_shell α)
      (hr_pos α)
  choose U U' φ hq_mem_U hU_sub_shell hU_comp hU'_open hq_mem_U' hU'_cl hU'_ball hφ_q
    using hchart_ex
  have hcut_ex : ∀ α : ℕ, ∃ ρ : N → ℝ, ContMDiff IN 𝓘(ℝ) ∞ ρ ∧
      (∀ᶠ y in 𝓝ˢ (closure (U' α)), ρ y = 1) ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ U α ∧ ∀ y, ρ y ∈ Icc 0 1 := fun α ↦
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset IN
      ((hU_comp α).of_isClosed_subset isClosed_closure ((hU'_cl α).trans subset_closure))
      (U α).isOpen (hU'_cl α)
  choose ρ hρ_smooth hρ_one hρ_comp hρ_tsup hρ_range using hcut_ex
  let i₀ : Fin (Module.finrank ℝ F) := ⟨0, hp⟩
  have hinf_pi : Infinite (Fin (Module.finrank ℝ F) → ℚ) :=
    Infinite.of_injective (fun a : ℚ ↦ fun _ ↦ a) fun a b hab ↦ congrFun hab i₀
  let : Denumerable (Fin (Module.finrank ℝ F) → ℚ) :=
    Denumerable.ofEncodableOfInfinite (Fin (Module.finrank ℝ F) → ℚ)
  let γ : ℕ ≃ (Fin (Module.finrank ℝ F) → ℚ) :=
    (Denumerable.eqv (Fin (Module.finrank ℝ F) → ℚ)).symm
  obtain ⟨V, ⟨ψ⟩⟩ := exists_target_diffeomorph_euclidean (IN := IP) (P := P)
  let eta : ℕ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) := fun α x ↦
    WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ F) ↦
      if (i : ℕ) = Module.finrank ℝ F - 1 then
        (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E), (x j) ^ 2 + (γ α i : ℝ)
      else (γ α i : ℝ))
  have hU_disj : ∀ {α β : ℕ}, α ≠ β → Disjoint (U α : Set N) (U β : Set N) := by
    intro α β hne
    rw [Set.disjoint_left]
    intro y hyα hyβ
    have h1 := hU_sub_shell α hyα
    have h2 := hU_sub_shell β hyβ
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hR : R (α + 1) ≤ R β := hR_mono.monotone (Nat.succ_le_of_lt hlt)
      linarith [h1.2, h2.1]
    · have hR : R (β + 1) ≤ R α := hR_mono.monotone (Nat.succ_le_of_lt hlt)
      linarith [h1.1, h2.2]
  let fFun : N → P := fun y ↦
    if hy : ∃ α, y ∈ U α then
      (ψ.symm (ρ hy.choose y • eta hy.choose (φ hy.choose ⟨y, hy.choose_spec⟩)) : P)
    else (ψ.symm 0 : P)
  have hfFun_on : ∀ (α : ℕ) (y : U α),
      fFun y.1 = (ψ.symm (ρ α y.1 • eta α (φ α y)) : P) := by
    intro α y
    have hex : ∃ β, y.1 ∈ U β := ⟨α, y.2⟩
    have hEq : hex.choose = α := by
      by_contra hne
      exact Set.disjoint_left.mp (hU_disj hne) hex.choose_spec y.2
    simp only [fFun, dite_eq_left hex]
    suffices ∀ (β : ℕ) (hβ : y.1 ∈ U β), β = α →
        (ψ.symm (ρ β y.1 • eta β (φ β ⟨y.1, hβ⟩)) : P) =
          (ψ.symm (ρ α y.1 • eta α (φ α y)) : P) from
      this hex.choose hex.choose_spec hEq
    intro β hβ hβα
    subst hβα
    rfl
  have hfFun_off : ∀ y : N, y ∉ ⋃ α, (U α : Set N) → fFun y = (ψ.symm 0 : P) := by
    intro y hy
    have hnot : ¬ ∃ α, y ∈ U α := by simpa [Set.mem_iUnion] using hy
    simp [fFun, dite_eq_right hnot]
  have heta_cd : ∀ α : ℕ, ContDiff ℝ ∞ (eta α) := fun α ↦ by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    have hcd : ContDiff ℝ ∞ (eta α) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ F) ↦ ℝ)).symm.contDiff
        |>.comp (contDiff_pi.mpr fun i ↦ ?_)
      dsimp [eta]
      split_ifs
      · have hproj : ∀ j : Fin (Module.finrank ℝ E),
            ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ w j) := fun j ↦
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ).contDiff
        have hsum : ContDiff ℝ ∞
            (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
              ∑ j : Fin (Module.finrank ℝ E), (w j) ^ 2) :=
          ContDiff.sum fun j _ ↦ (hproj j).pow 2
        exact (contDiff_const.mul hsum).add contDiff_const
      · exact contDiff_const
    exact hcd.contDiffAt
  have hf_mdiff : ContMDiff IN IP ∞ fFun := by
    intro y₀
    by_cases hy₀ : ∃ α, y₀ ∈ U α
    · obtain ⟨α, hy₀α⟩ := hy₀
      have hloc_open : IsOpen (U α : Set N) := (U α).isOpen
      let gU : U α → P := fun y ↦ (ψ.symm (ρ α y.1 • eta α (φ α y)) : P)
      have hgU : ContMDiffAt IN IP ∞ gU ⟨y₀, hy₀α⟩ := by
        have h1 : ContMDiff IN 𝓘(ℝ) ∞ (fun y : U α ↦ ρ α y.1) :=
          (hρ_smooth α).comp contMDiff_subtype_val
        have h2 : ContMDiff IN 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ∞
            (fun y : U α ↦ eta α (φ α y)) :=
          (heta_cd α).contMDiff.comp (φ α).contMDiff
        have hprod : ContMDiff IN 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ∞
            (fun y : U α ↦ ρ α y.1 • eta α (φ α y)) := h1.smul h2
        exact (contMDiff_subtype_val.comp (ψ.symm.contMDiff.comp hprod)) ⟨y₀, hy₀α⟩
      let pick : N → U α := fun y ↦ if hy : y ∈ U α then ⟨y, hy⟩ else ⟨y₀, hy₀α⟩
      have hpick_eq : pick y₀ = ⟨y₀, hy₀α⟩ := dite_eq_left hy₀α
      have hchart : ContMDiffAt IN IN ∞ (Subtype.val ∘ pick) y₀ :=
        contMDiffAt_id.congr_of_eventuallyEq
          (by
            filter_upwards [hloc_open.mem_nhds hy₀α] with y hy
            dsimp only [Function.comp_apply, pick, id_eq]
            split_ifs with h
            · rfl
            · exact absurd hy h)
      have hlift : ContMDiffAt IN IN ∞ pick y₀ :=
        (ContMDiffAt.subtypeVal_comp_iff (U α) pick y₀).mp hchart
      have heq_chart : fFun =ᶠ[𝓝 y₀] (gU ∘ pick) := by
        filter_upwards [hloc_open.mem_nhds hy₀α] with y hy
        rw [hfFun_on α ⟨y, hy⟩]
        dsimp only [Function.comp_apply, pick, gU]
        split_ifs with h
        · rfl
        · exact absurd hy h
      exact ((hpick_eq ▸ hgU).comp y₀ hlift).congr_of_eventuallyEq heq_chart
    · obtain ⟨β, hβ⟩ := tendsto_atTop_atTop.mp hR_tendsto (Φ y₀ + 1)
      let A : Set N :=
        (Φ ⁻¹' Set.Iio (R β)) ∩ ⋂ α ∈ Finset.range (β + 1), (tsupport (ρ α))ᶜ
      have hA_open : IsOpen A :=
        (isOpen_Iio.preimage Φ.contMDiff.continuous).inter
          (isOpen_biInter_finset fun _ _ ↦ (isClosed_tsupport _).isOpen_compl)
      have hy₀_A : y₀ ∈ A := by
        refine ⟨?_, Set.mem_iInter₂.mpr fun α _ hy_tsup ↦ hy₀ ⟨α, hρ_tsup α hy_tsup⟩⟩
        change Φ y₀ < R β
        linarith [hβ β le_rfl]
      have hf_const : ∀ y ∈ A, fFun y = (ψ.symm 0 : P) := by
        intro y hy
        by_cases hy_ex : ∃ α, y ∈ U α
        · obtain ⟨α, hyα⟩ := hy_ex
          have hρ0 : ρ α y = 0 := by
            by_cases hα : α < β + 1
            · exact image_eq_zero_of_notMem_tsupport
                (Set.mem_iInter₂.mp hy.2 α (Finset.mem_range.mpr hα))
            · have hβ_le : β < α := by omega
              have hy_lt : Φ y < R β := hy.1
              have hy_gt : R α < Φ y := (hU_sub_shell α hyα).1
              have hR_le : R β ≤ R α := hR_mono.monotone hβ_le.le
              linarith
          rw [hfFun_on α ⟨y, hyα⟩, hρ0, zero_smul]
        · exact hfFun_off y (by simpa [Set.mem_iUnion] using hy_ex)
      refine (contMDiffAt_const (c := (ψ.symm 0 : P))).congr_of_eventuallyEq ?_
      filter_upwards [hA_open.mem_nhds hy₀_A] with y hy
      exact hf_const y hy
  exact ⟨⟨Φ, hΦ_prop, hΦ_pos, R, hR_pos, hR_mono, hR_tendsto, q, hq_shell, U, hq_mem_U,
    hU_sub_shell, hU_comp, φ, fun α ↦ hφ_q α (hq_mem_U α), r, hr_pos, hr_lt_one, hr_tendsto,
    U', hU'_open, hq_mem_U', hU'_cl, hU'_ball, ρ, hρ_smooth, hρ_one, hρ_tsup, hρ_range, γ, V, ψ,
    ⟨fFun, hf_mdiff⟩, hfFun_on, hfFun_off⟩⟩

end Step1


end Papers.arxiv_2301_01553
