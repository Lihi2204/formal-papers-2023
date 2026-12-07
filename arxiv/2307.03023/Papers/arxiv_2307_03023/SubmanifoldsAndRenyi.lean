module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v3,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.MeasureTheory.Measure.OuterMeasure
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Order.Disjointed
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.MetricSpace.Basic

/-!
# Submanifold Charts, Rényi Entropy Dimension, and Box Covering Bounds

This module formalizes embedded Lipschitz and $C^2$ submanifolds of Euclidean space
$\mathbb{R}^N$, convex bi-Lipschitz chart extraction around points of a $C^2$ submanifold,
Rényi partition entropy $H_\delta(\mu)$, lower and upper Rényi (information) dimensions
$\underline{\dim}_R(\mu)$ and $\overline{\dim}_R(\mu)$, the box-covering number $N_\delta(K)$,
and the upper bound $H_\delta(\mu) \le \log N_\delta(K) \le d \log(1/\delta) + C$ for probability
measures compactly supported on a $d$-dimensional Lipschitz submanifold.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open Filter Function MeasureTheory Set

namespace Papers.arxiv_2307_03023

/-! ### Lipschitz and $C^2$ Embedded Submanifolds of Euclidean Space -/

section Submanifolds

/-- A subset `X` of `N`-dimensional Euclidean space is a `d`-dimensional Lipschitz submanifold
if every point `x ∈ X` admits an open neighborhood `W` and a bi-Lipschitz chart between `W ∩ X`
and an open set `Ω` in `d`-dimensional Euclidean space. -/
def IsLipschitzSubmanifold {N : ℕ} (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ ⦃x : EuclideanSpace ℝ (Fin N)⦄, x ∈ X →
    ∃ (W : Set (EuclideanSpace ℝ (Fin N))) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (toChart : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
      (invChart : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
      (L L_inv : ℝ≥0),
      IsOpen W ∧ IsOpen Ω ∧ x ∈ W ∧
      LipschitzOnWith L toChart (W ∩ X) ∧
      LipschitzOnWith L_inv invChart Ω ∧
      MapsTo toChart (W ∩ X) Ω ∧
      MapsTo invChart Ω (W ∩ X) ∧
      LeftInvOn invChart toChart (W ∩ X) ∧
      RightInvOn invChart toChart Ω

/-- A subset `X` of `N`-dimensional Euclidean space is a `d`-dimensional $C^2$ embedded
submanifold if `d ≤ N` and every `x ∈ X` admits a $C^2$ slice diffeomorphism `Φ : W → V`
straightening `W ∩ X` onto the coordinate slice `{y | ∀ k, d ≤ k.val → y k = 0}`. -/
def IsC2Submanifold {N : ℕ} (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  d ≤ N ∧ ∀ ⦃x : EuclideanSpace ℝ (Fin N)⦄, x ∈ X →
    ∃ (W V : Set (EuclideanSpace ℝ (Fin N)))
      (Φ Φ_inv : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsOpen W ∧ IsOpen V ∧ x ∈ W ∧
      ContDiffOn ℝ 2 Φ W ∧
      ContDiffOn ℝ 2 Φ_inv V ∧
      MapsTo Φ W V ∧
      MapsTo Φ_inv V W ∧
      LeftInvOn Φ_inv Φ W ∧
      RightInvOn Φ_inv Φ V ∧
      Φ '' (W ∩ X) = V ∩ {y : EuclideanSpace ℝ (Fin N) | ∀ k : Fin N, d ≤ k.val → y k = 0}

/-- The whole ambient space `EuclideanSpace ℝ (Fin N)` is an `N`-dimensional $C^2$ submanifold. -/
theorem isC2Submanifold_univ (N : ℕ) :
    IsC2Submanifold N (univ : Set (EuclideanSpace ℝ (Fin N))) := by
  refine ⟨le_rfl, fun x _ ↦ ⟨univ, univ, id, id, isOpen_univ, isOpen_univ, mem_univ x,
    contDiffOn_id, contDiffOn_id, mapsTo_id univ, mapsTo_id univ,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩⟩
  ext y
  simp only [inter_self, mem_univ, mem_inter_iff, mem_ofPred_eq, true_and]
  constructor
  · intro _ k hk
    omega
  · intro _
    exact ⟨y, mem_univ y, rfl⟩

private noncomputable def coordProj {N d : ℕ} (hd : d ≤ N) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin d ↦ y ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

private noncomputable def coordEmbed {N d : ℕ} (_hd : d ≤ N) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2
        (fun k : Fin N ↦ if hk : k.val < d then u ⟨k.val, hk⟩ else 0)
      map_add' := fun _ _ ↦ by
        ext k; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext k; dsimp; split_ifs <;> simp }

private lemma coordProj_coordEmbed {N d : ℕ} (hd : d ≤ N) (u : EuclideanSpace ℝ (Fin d)) :
    coordProj hd (coordEmbed hd u) = u := by
  ext i
  simp [coordProj, coordEmbed]

private lemma coordEmbed_coordProj {N d : ℕ} (hd : d ≤ N) {y : EuclideanSpace ℝ (Fin N)}
    (hy : ∀ k : Fin N, d ≤ k.val → y k = 0) :
    coordEmbed hd (coordProj hd y) = y := by
  ext k
  simp only [coordProj, coordEmbed, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp]
  split_ifs with hk
  · rfl
  · exact (hy k (Nat.not_lt.mp hk)).symm

private lemma coordEmbed_mem_slice {N d : ℕ} (hd : d ≤ N) (u : EuclideanSpace ℝ (Fin d))
    (k : Fin N) (hk : d ≤ k.val) :
    coordEmbed hd u k = 0 := by
  simp [coordEmbed, Nat.not_lt.mpr hk]

private lemma norm_coordProj_le {N d : ℕ} (hd : d ≤ N) (y : EuclideanSpace ℝ (Fin N)) :
    ‖coordProj hd y‖ ≤ ‖y‖ := by
  have hsq : ‖coordProj hd y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hinj : Function.Injective (Fin.castLE hd) := Fin.castLE_injective hd
    calc
      ∑ i : Fin d, ‖(coordProj hd y).ofLp i‖ ^ 2
        = ∑ i : Fin d, ‖y.ofLp (Fin.castLE hd i)‖ ^ 2 := rfl
      _ = ∑ k ∈ Finset.univ.map ⟨Fin.castLE hd, hinj⟩, ‖y.ofLp k‖ ^ 2 := by
          rw [Finset.sum_map]
          rfl
      _ ≤ ∑ k : Fin N, ‖y.ofLp k‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg (coordProj hd y), norm_nonneg y]

private lemma lipschitzWith_coordProj {N d : ℕ} (hd : d ≤ N) :
    LipschitzWith 1 (coordProj hd) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [← map_sub, NNReal.coe_one, one_mul]
  exact norm_coordProj_le hd (x - y)

/-- Around every point `x ∈ X` of a `C^2` submanifold `X` of dimension `d`, there exist an open
neighborhood `W₀` of `x`, a radius `R > 0`, and $C^2$ chart maps `ψ`, `ψ_inv` identifying
`W₀ ∩ X` bi-Lipschitzly with the convex open ball `Metric.ball 0 R` in `ℝ^d` and mapping
`Metric.closedBall 0 R` into `X`. -/
theorem IsC2Submanifold.exists_convex_bilipschitz_chart {N d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsC2Submanifold d X)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ X) :
    ∃ (W₀ : Set (EuclideanSpace ℝ (Fin N))) (R : ℝ)
      (ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
      (ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
      (Lψ Lψ_inv : ℝ≥0),
      IsOpen W₀ ∧ x ∈ W₀ ∧ 0 < R ∧
      ContDiffOn ℝ 2 ψ W₀ ∧
      ContDiffOn ℝ 2 ψ_inv (Metric.ball 0 (2 * R)) ∧
      MapsTo ψ (W₀ ∩ X) (Metric.ball 0 R) ∧
      MapsTo ψ_inv (Metric.ball 0 R) (W₀ ∩ X) ∧
      MapsTo ψ_inv (Metric.closedBall 0 R) X ∧
      LeftInvOn ψ_inv ψ (W₀ ∩ X) ∧
      RightInvOn ψ_inv ψ (Metric.ball 0 R) ∧
      LipschitzOnWith Lψ ψ (W₀ ∩ X) ∧
      LipschitzOnWith Lψ_inv ψ_inv (Metric.closedBall 0 R) := by
  obtain ⟨hd, hcharts⟩ := hX
  obtain ⟨W, V, Φ, Φ_inv, hW, hV, hxW, hΦ, hΦ_inv, _, _, hL, hR_inv, hslice⟩ := hcharts hx
  set y₀ : EuclideanSpace ℝ (Fin N) := Φ x
  set u₀ : EuclideanSpace ℝ (Fin d) := coordProj hd y₀
  have hy₀_mem : y₀ ∈ V ∩ {y : EuclideanSpace ℝ (Fin N) | ∀ k : Fin N, d ≤ k.val → y k = 0} := by
    rw [← hslice]
    exact ⟨x, ⟨hxW, hx⟩, rfl⟩
  have hy₀V : y₀ ∈ V := hy₀_mem.1
  have hu₀_embed : coordEmbed hd u₀ = y₀ := coordEmbed_coordProj hd hy₀_mem.2
  let ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d) := fun z ↦ coordProj hd (Φ z) - u₀
  let ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) :=
    fun u ↦ Φ_inv (coordEmbed hd (u + u₀))
  have hψ_x : ψ x = 0 := by simp [ψ, u₀, y₀]
  have hψ_inv_zero : ψ_inv 0 = x := by
    simp only [ψ_inv, zero_add, hu₀_embed, y₀]
    exact hL hxW
  obtain ⟨r₁, hr₁, hr₁W⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hxW)
  let shiftEmb : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) :=
    fun u ↦ coordEmbed hd (u + u₀)
  have hshift_cont : Continuous shiftEmb :=
    (coordEmbed hd).continuous.comp (continuous_id.add continuous_const)
  have hV_pre : {u : EuclideanSpace ℝ (Fin d) | shiftEmb u ∈ V} ∈ 𝓝 (0 : _) := by
    refine hshift_cont.continuousAt.preimage_mem_nhds ?_
    simpa [shiftEmb, hu₀_embed] using hV.mem_nhds hy₀V
  obtain ⟨R₁, hR₁, hR₁V⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV_pre
  have hψ_inv_contAt : ContinuousAt ψ_inv 0 := by
    have hc : ContinuousAt Φ_inv (shiftEmb 0) := by
      simp only [shiftEmb, zero_add, hu₀_embed]
      exact hΦ_inv.continuousOn.continuousAt (hV.mem_nhds hy₀V)
    exact ContinuousAt.comp (f := shiftEmb) (g := Φ_inv) hc hshift_cont.continuousAt
  have hball_pre : ψ_inv ⁻¹' Metric.ball x r₁ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
    hψ_inv_contAt.preimage_mem_nhds (by rw [hψ_inv_zero]; exact Metric.ball_mem_nhds x hr₁)
  obtain ⟨R₂, hR₂, hR₂ball⟩ := Metric.nhds_basis_ball.mem_iff.mp hball_pre
  set R : ℝ := min (R₁ / 2) R₂
  have hR : 0 < R := lt_min (half_pos hR₁) hR₂
  have h2R_R₁ : 2 * R ≤ R₁ := by linarith [min_le_left (R₁ / 2) R₂]
  have hR_R₂ : R ≤ R₂ := min_le_right (R₁ / 2) R₂
  have hψ_contW : ContinuousOn ψ W :=
    ((coordProj hd).continuous.comp_continuousOn hΦ.continuousOn).sub continuousOn_const
  set W₀ : Set (EuclideanSpace ℝ (Fin N)) := W ∩ Metric.ball x r₁ ∩ ψ ⁻¹' Metric.ball 0 R
  have hW₀_open : IsOpen W₀ :=
    (hψ_contW.mono inter_subset_left).isOpen_inter_preimage
      (hW.inter Metric.isOpen_ball) Metric.isOpen_ball
  have hxW₀ : x ∈ W₀ :=
    ⟨⟨hxW, Metric.mem_ball_self hr₁⟩, by simp [hψ_x, hR]⟩
  have hψ_c2 : ContDiffOn ℝ 2 ψ W₀ := by
    have hΦ_W₀ : ContDiffOn ℝ 2 Φ W₀ := hΦ.mono (inter_subset_left.trans inter_subset_left)
    exact ((coordProj hd).contDiff.comp_contDiffOn hΦ_W₀).sub contDiffOn_const
  have h2R_V : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * R),
      coordEmbed hd (u + u₀) ∈ V := fun u hu ↦
    hR₁V (Metric.closedBall_subset_closedBall h2R_R₁ (Metric.ball_subset_closedBall hu))
  have hψ_inv_c2 : ContDiffOn ℝ 2 ψ_inv (Metric.ball 0 (2 * R)) :=
    hΦ_inv.comp ((coordEmbed hd).contDiff.comp (contDiff_id.add contDiff_const)).contDiffOn h2R_V
  have hmaps_closed : MapsTo ψ_inv (Metric.closedBall 0 R) (W ∩ X) := by
    intro u hu
    have hu_R₁ : u ∈ Metric.closedBall 0 R₁ :=
      Metric.closedBall_subset_closedBall (by linarith) hu
    have hyV : coordEmbed hd (u + u₀) ∈ V := hR₁V hu_R₁
    have hyslice : coordEmbed hd (u + u₀) ∈
        V ∩ {y : EuclideanSpace ℝ (Fin N) | ∀ k : Fin N, d ≤ k.val → y k = 0} :=
      ⟨hyV, fun k hk ↦ coordEmbed_mem_slice hd (u + u₀) k hk⟩
    rw [← hslice] at hyslice
    rcases hyslice with ⟨z, hzWX, hzΦ⟩
    have hinv_eq : ψ_inv u = z := by
      simp only [ψ_inv, ← hzΦ]
      exact hL hzWX.1
    rwa [hinv_eq]
  have hright_closed : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ψ (ψ_inv u) = u := by
    intro u hu
    have hu_R₁ : u ∈ Metric.closedBall 0 R₁ :=
      Metric.closedBall_subset_closedBall (by linarith) hu
    have hyV : coordEmbed hd (u + u₀) ∈ V := hR₁V hu_R₁
    have hΦ_inv_eq : Φ (ψ_inv u) = coordEmbed hd (u + u₀) := hR_inv hyV
    simp only [ψ, hΦ_inv_eq, coordProj_coordEmbed, add_sub_cancel_right]
  have hmaps_to : MapsTo ψ (W₀ ∩ X) (Metric.ball 0 R) := fun z hz ↦ hz.1.2
  have hmaps_from : MapsTo ψ_inv (Metric.ball 0 R) (W₀ ∩ X) := by
    intro u hu
    have hu_closed : u ∈ Metric.closedBall 0 R := Metric.ball_subset_closedBall hu
    have hWX := hmaps_closed hu_closed
    refine ⟨⟨⟨hWX.1, hR₂ball (Metric.ball_subset_ball hR_R₂ hu)⟩, ?_⟩, hWX.2⟩
    simp only [mem_preimage, hright_closed u hu_closed]
    exact hu
  have hleft_inv : LeftInvOn ψ_inv ψ (W₀ ∩ X) := by
    intro z hz
    have hzWX : z ∈ W ∩ X := ⟨hz.1.1.1, hz.2⟩
    have hΦz : Φ z ∈ V ∩ {y : EuclideanSpace ℝ (Fin N) | ∀ k : Fin N, d ≤ k.val → y k = 0} := by
      rw [← hslice]
      exact ⟨z, hzWX, rfl⟩
    have hemb : coordEmbed hd (ψ z + u₀) = Φ z := by
      simp only [ψ, sub_add_cancel]
      exact coordEmbed_coordProj hd hΦz.2
    simp only [ψ_inv, hemb]
    exact hL hzWX.1
  have hright_inv : RightInvOn ψ_inv ψ (Metric.ball 0 R) :=
    fun u hu ↦ hright_closed u (Metric.ball_subset_closedBall hu)
  have hfΦ_cont : ContinuousOn (fderiv ℝ Φ) (Metric.closedBall x r₁) := by
    have h1 :=
      (hΦ.fderivWithin hW.uniqueDiffOn (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
    refine (h1.mono hr₁W).congr fun z hz ↦ ?_
    exact (fderivWithin_of_isOpen hW (hr₁W hz)).symm
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall x r₁).exists_bound_of_continuousOn hfΦ_cont
  let Lψ : ℝ≥0 := ⟨max C₁ 0, le_max_right C₁ 0⟩
  have hΦ_lip : LipschitzOnWith Lψ Φ (Metric.closedBall x r₁) := by
    refine (convex_closedBall x r₁).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) ?_ ?_
    · intro z hz
      exact (hΦ.differentiableOn (𝕜 := ℝ) (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
        (hW.mem_nhds (hr₁W hz))
    · intro z hz
      change ‖fderiv ℝ Φ z‖ ≤ max C₁ 0
      exact (hC₁ z hz).trans (le_max_left C₁ 0)
  have hψ_lip : LipschitzOnWith Lψ ψ (W₀ ∩ X) := by
    have hsub : W₀ ∩ X ⊆ Metric.closedBall x r₁ :=
      fun z hz ↦ Metric.ball_subset_closedBall hz.1.1.2
    have hψ_cb : LipschitzOnWith Lψ ψ (Metric.closedBall x r₁) := by
      rw [lipschitzOnWith_iff_dist_le_mul] at hΦ_lip ⊢
      intro a ha b hb
      calc
        dist (ψ a) (ψ b) = dist (coordProj hd (Φ a)) (coordProj hd (Φ b)) := dist_sub_right _ _ _
        _ ≤ 1 * dist (Φ a) (Φ b) := by
            simpa using (lipschitzWith_coordProj hd).dist_le_mul (Φ a) (Φ b)
        _ ≤ Lψ * dist a b := by simpa using hΦ_lip a ha b hb
    exact hψ_cb.mono hsub
  have hcb_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ Metric.ball 0 (2 * R) :=
    Metric.closedBall_subset_ball (by linarith)
  have hfψ_inv_cont : ContinuousOn (fderiv ℝ ψ_inv) (Metric.closedBall 0 R) := by
    have h1 := (hψ_inv_c2.fderivWithin Metric.isOpen_ball.uniqueDiffOn
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
    refine (h1.mono hcb_ball).congr fun u hu ↦ ?_
    exact (fderivWithin_of_isOpen Metric.isOpen_ball (hcb_ball hu)).symm
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hfψ_inv_cont
  let Lψ_inv : ℝ≥0 := ⟨max C₂ 0, le_max_right C₂ 0⟩
  have hψ_inv_lip : LipschitzOnWith Lψ_inv ψ_inv (Metric.closedBall 0 R) := by
    refine (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) ?_ ?_
    · intro u hu
      have hdiff := hψ_inv_c2.differentiableOn (𝕜 := ℝ) (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
      exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb_ball hu))
    · intro u hu
      change ‖fderiv ℝ ψ_inv u‖ ≤ max C₂ 0
      exact (hC₂ u hu).trans (le_max_left C₂ 0)
  exact ⟨W₀, R, ψ, ψ_inv, Lψ, Lψ_inv, hW₀_open, hxW₀, hR, hψ_c2, hψ_inv_c2,
    hmaps_to, hmaps_from, fun u hu ↦ (hmaps_closed hu).2, hleft_inv, hright_inv,
    hψ_lip, hψ_inv_lip⟩

/-- Every $C^2$ embedded submanifold of dimension `d` is a Lipschitz submanifold of
dimension `d`. -/
theorem IsC2Submanifold.isLipschitzSubmanifold {N d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsC2Submanifold d X) :
    IsLipschitzSubmanifold d X := by
  intro x hx
  obtain ⟨W₀, R, ψ, ψ_inv, Lψ, Lψ_inv, hW₀, hxW₀, _, _, _,
    hmaps_to, hmaps_from, _, hleft_inv, hright_inv, hψ_lip, hψ_inv_lip⟩ :=
    hX.exists_convex_bilipschitz_chart hx
  exact ⟨W₀, Metric.ball 0 R, ψ, ψ_inv, Lψ, Lψ_inv, hW₀, Metric.isOpen_ball, hxW₀,
    hψ_lip, hψ_inv_lip.mono Metric.ball_subset_closedBall,
    hmaps_to, hmaps_from, hleft_inv, hright_inv⟩

open scoped Manifold ContDiff

/-- Canonical `ChartedSpace` structure on a $C^2$ embedded submanifold `X` of `ℝ^N` modelled on
`ℝ^d`, built from the convex bi-Lipschitz charts of `exists_convex_bilipschitz_chart`. -/
@[instance_reducible]
noncomputable def IsC2Submanifold.chartedSpace {N d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsC2Submanifold d X) :
    ChartedSpace (EuclideanSpace ℝ (Fin d)) X :=
  let h_exists : ∀ x : X, ∃ p : Set (EuclideanSpace ℝ (Fin N)) × ℝ ×
      (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)),
      IsOpen p.1 ∧ x.1 ∈ p.1 ∧ 0 < p.2.1 ∧
      ContDiffOn ℝ 2 p.2.2.1 p.1 ∧
      ContDiffOn ℝ 2 p.2.2.2 (Metric.ball 0 (2 * p.2.1)) ∧
      MapsTo p.2.2.1 (p.1 ∩ X) (Metric.ball 0 p.2.1) ∧
      MapsTo p.2.2.2 (Metric.ball 0 p.2.1) (p.1 ∩ X) ∧
      LeftInvOn p.2.2.2 p.2.2.1 (p.1 ∩ X) ∧
      RightInvOn p.2.2.2 p.2.2.1 (Metric.ball 0 p.2.1) := fun x ↦ by
    obtain ⟨W₀, R, ψ, ψ_inv, _, _, hW₀, hxW₀, hR, hψ_c2, hψ_inv_c2,
      hmaps_to, hmaps_from, _, hleft_inv, hright_inv, _, _⟩ :=
      hX.exists_convex_bilipschitz_chart x.2
    exact ⟨(W₀, R, ψ, ψ_inv), hW₀, hxW₀, hR, hψ_c2, hψ_inv_c2,
      hmaps_to, hmaps_from, hleft_inv, hright_inv⟩
  let chartAtFn : X → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d)) := fun x ↦
    let := Classical.propDecidable
    let p := Classical.choose (h_exists x)
    let props := Classical.choose_spec (h_exists x)
    let W₀ := p.1
    let R := p.2.1
    let ψ := p.2.2.1
    let ψ_inv := p.2.2.2
    have hW₀ : IsOpen W₀ := props.1
    have hR : 0 < R := props.2.2.1
    have hψ_c2 : ContDiffOn ℝ 2 ψ W₀ := props.2.2.2.1
    have hψ_inv_c2 : ContDiffOn ℝ 2 ψ_inv (Metric.ball 0 (2 * R)) := props.2.2.2.2.1
    have hmaps_to : MapsTo ψ (W₀ ∩ X) (Metric.ball 0 R) := props.2.2.2.2.2.1
    have hmaps_from : MapsTo ψ_inv (Metric.ball 0 R) (W₀ ∩ X) := props.2.2.2.2.2.2.1
    have hleft_inv : LeftInvOn ψ_inv ψ (W₀ ∩ X) := props.2.2.2.2.2.2.2.1
    have hright_inv : RightInvOn ψ_inv ψ (Metric.ball 0 R) := props.2.2.2.2.2.2.2.2
    { toFun := fun z ↦ ψ z.1
      invFun := fun u ↦
        if hu : u ∈ Metric.ball 0 R then ⟨ψ_inv u, (hmaps_from hu).2⟩ else x
      source := Subtype.val ⁻¹' W₀
      target := Metric.ball 0 R
      map_source' := fun z hz ↦ hmaps_to ⟨hz, z.2⟩
      map_target' := fun u hu ↦ by
        rw [mem_preimage]
        split_ifs
        exact (hmaps_from hu).1
      left_inv' := fun z hz ↦ by
        have hz_ball : ψ z.1 ∈ Metric.ball 0 R := hmaps_to ⟨hz, z.2⟩
        split_ifs
        exact Subtype.ext (hleft_inv ⟨hz, z.2⟩)
      right_inv' := fun u hu ↦ by
        split_ifs
        exact hright_inv hu
      open_source := hW₀.preimage continuous_subtype_val
      open_target := Metric.isOpen_ball
      continuousOn_toFun :=
        hψ_c2.continuousOn.comp continuous_subtype_val.continuousOn
          (mapsTo_preimage Subtype.val W₀)
      continuousOn_invFun := by
        rw [(Topology.IsInducing.subtypeVal (t := X)).continuousOn_iff]
        have hball_sub :
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆ Metric.ball 0 (2 * R) :=
          Metric.ball_subset_ball (by linarith)
        refine (hψ_inv_c2.mono hball_sub).continuousOn.congr fun u hu ↦ ?_
        change (if hu' : u ∈ Metric.ball 0 R then ⟨ψ_inv u, (hmaps_from hu').2⟩ else x).1 =
          ψ_inv u
        split_ifs
        rfl }
  { atlas := Set.range chartAtFn
    chartAt := chartAtFn
    mem_chart_source := fun x ↦ (Classical.choose_spec (h_exists x)).2.1
    chart_mem_atlas := fun x ↦ ⟨x, rfl⟩ }

/-- Every $C^2$ embedded submanifold of dimension `d` in `ℝ^N` is a $C^2$ manifold modelled on
`ℝ^d` with respect to `IsC2Submanifold.chartedSpace`. -/
theorem IsC2Submanifold.isManifold {N d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsC2Submanifold d X) :
    @IsManifold ℝ _ (EuclideanSpace ℝ (Fin d)) _ _ _ _
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) (2 : ℕ∞ω) X _ hX.chartedSpace := by
  classical
  let inst := hX.chartedSpace
  refine @IsManifold.mk' _ _ _ _ _ _ _ _ _ _ _ hX.chartedSpace
    (hasGroupoid_of_pregroupoid
      (contDiffPregroupoid 2 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))) ?_)
  intro e e' he he'
  rcases he with ⟨x₀, hx₀⟩
  rcases he' with ⟨x₁, hx₁⟩
  change chartAt (EuclideanSpace ℝ (Fin d)) x₀ = e at hx₀
  change chartAt (EuclideanSpace ℝ (Fin d)) x₁ = e' at hx₁
  rw [← hx₀, ← hx₁]
  have hchart : ∀ x : X,
      ∃ (W₀ : Set (EuclideanSpace ℝ (Fin N))) (R : ℝ)
        (ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
        (ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)),
        0 < R ∧
        ContDiffOn ℝ 2 ψ W₀ ∧
        ContDiffOn ℝ 2 ψ_inv (Metric.ball 0 (2 * R)) ∧
        (chartAt (EuclideanSpace ℝ (Fin d)) x).source = Subtype.val ⁻¹' W₀ ∧
        (chartAt (EuclideanSpace ℝ (Fin d)) x).target = Metric.ball 0 R ∧
        (∀ z : X, (chartAt (EuclideanSpace ℝ (Fin d)) x) z = ψ z.1) ∧
        (∀ u ∈ Metric.ball 0 R,
          ((chartAt (EuclideanSpace ℝ (Fin d)) x).symm u).1 = ψ_inv u) := by
    intro x
    have h_exists : ∃ p : Set (EuclideanSpace ℝ (Fin N)) × ℝ ×
        (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)),
        IsOpen p.1 ∧ x.1 ∈ p.1 ∧ 0 < p.2.1 ∧
        ContDiffOn ℝ 2 p.2.2.1 p.1 ∧
        ContDiffOn ℝ 2 p.2.2.2 (Metric.ball 0 (2 * p.2.1)) ∧
        MapsTo p.2.2.1 (p.1 ∩ X) (Metric.ball 0 p.2.1) ∧
        MapsTo p.2.2.2 (Metric.ball 0 p.2.1) (p.1 ∩ X) ∧
        LeftInvOn p.2.2.2 p.2.2.1 (p.1 ∩ X) ∧
        RightInvOn p.2.2.2 p.2.2.1 (Metric.ball 0 p.2.1) := by
      obtain ⟨W₀, R, ψ, ψ_inv, _, _, hW₀, hxW₀, hR, hψ_c2, hψ_inv_c2,
        hmaps_to, hmaps_from, _, hleft_inv, hright_inv, _, _⟩ :=
        hX.exists_convex_bilipschitz_chart x.2
      exact ⟨(W₀, R, ψ, ψ_inv), hW₀, hxW₀, hR, hψ_c2, hψ_inv_c2,
        hmaps_to, hmaps_from, hleft_inv, hright_inv⟩
    let p := Classical.choose h_exists
    let props := Classical.choose_spec h_exists
    refine ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, props.2.2.1, props.2.2.2.1, props.2.2.2.2.1,
      rfl, rfl, fun _ ↦ rfl, fun u hu ↦ ?_⟩
    dsimp only [chartAt, ChartedSpace.chartAt, inst, IsC2Submanifold.chartedSpace,
      OpenPartialHomeomorph.symm, OpenPartialHomeomorph.toFun', PartialHomeomorph.symm,
      PartialHomeomorph.toFun', PartialEquiv.symm]
    split_ifs with hu'
    · rfl
    · exact absurd hu hu'
  obtain ⟨W₀, R₀, ψ₀, ψ_inv₀, hR₀, _, hψ_inv₀_c2, _, htgt₀, _, hsymm₀⟩ := hchart x₀
  obtain ⟨W₁, _, ψ₁, _, _, hψ₁_c2, _, hsrc₁, _, hto₁, _⟩ := hchart x₁
  set e₀ := chartAt (EuclideanSpace ℝ (Fin d)) x₀
  set e₁ := chartAt (EuclideanSpace ℝ (Fin d)) x₁
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, preimage_id, inter_univ, Function.comp_id, Function.id_comp]
  have hs_ball : (e₀.symm ≫ₕ e₁).source ⊆ Metric.ball 0 (2 * R₀) := by
    intro u hu
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, htgt₀] at hu
    exact Metric.ball_subset_ball (by linarith) hu.1
  have hs_maps : MapsTo ψ_inv₀ (e₀.symm ≫ₕ e₁).source W₁ := by
    intro u hu
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      htgt₀, hsrc₁] at hu
    simpa only [mem_preimage, hsymm₀ u hu.1] using hu.2
  have hcomp : ContDiffOn ℝ 2 (ψ₁ ∘ ψ_inv₀) (e₀.symm ≫ₕ e₁).source :=
    hψ₁_c2.comp (hψ_inv₀_c2.mono hs_ball) hs_maps
  refine hcomp.congr fun u hu ↦ ?_
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, htgt₀] at hu
  change e₁ (e₀.symm u) = ψ₁ (ψ_inv₀ u)
  rw [hto₁, hsymm₀ u hu.1]

end Submanifolds

/-! ### Rényi Partition Entropy and Lower/Upper Rényi Dimensions -/

section RenyiEntropy

/-- A countable measurable partition `A : ℕ → Set α` of `X` into bounded pieces of diameter at most
`δ`. -/
def IsCountableDiameterPartition {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (δ : ℝ) (X : Set α) (A : ℕ → Set α) : Prop :=
  (∀ n, MeasurableSet (A n)) ∧
  (∀ n, A n ⊆ X) ∧
  Pairwise (Disjoint on A) ∧
  (⋃ n, A n) = X ∧
  (∀ n, (A n).Nonempty → Metric.diam (A n) ≤ δ) ∧
  (∀ n, Bornology.IsBounded (A n))

/-- The Rényi partition entropy $H_\delta(\mu)$ at scale $\delta$: the infimum of Shannon
partition entropies $\sum_{n \in \mathbb{N}} (-\mu(A_n)\log\mu(A_n))$ over all countable
measurable partitions $(A_n)_{n \in \mathbb{N}}$ of the ambient space with
$\mathrm{diam}(A_n) \le \delta$. -/
noncomputable def renyiPartitionEntropy {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (δ : ℝ) (μ : Measure α) : ℝ :=
  sInf {v : ℝ | ∃ A : ℕ → Set α, IsCountableDiameterPartition δ univ A ∧
    Summable (fun n ↦ Real.negMulLog (μ.real (A n))) ∧
    v = ∑' n, Real.negMulLog (μ.real (A n))}

/-- The lower Rényi (information) dimension $\underline{\dim}_R(\mu)$. -/
noncomputable def lowerRenyiDim {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ : Measure α) : ℝ :=
  liminf (fun δ ↦ renyiPartitionEntropy δ μ / Real.log (1 / δ)) (nhdsWithin 0 (Ioi 0))

/-- The upper Rényi (information) dimension $\overline{\dim}_R(\mu)$. -/
noncomputable def upperRenyiDim {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ : Measure α) : ℝ :=
  limsup (fun δ ↦ renyiPartitionEntropy δ μ / Real.log (1 / δ)) (nhdsWithin 0 (Ioi 0))

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) :
    μ.real s ≤ 1 := by
  have h1 : μ.real univ = 1 := by simp [Measure.real]
  exact (measureReal_mono (subset_univ s)).trans_eq h1

/-- Rényi partition entropy $H_\delta(\mu)$ is nonnegative for every probability measure $\mu$. -/
theorem renyiPartitionEntropy_nonneg {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (δ : ℝ) (μ : Measure α) [IsProbabilityMeasure μ] :
    0 ≤ renyiPartitionEntropy δ μ := by
  unfold renyiPartitionEntropy
  set S : Set ℝ := {v : ℝ | ∃ A : ℕ → Set α, IsCountableDiameterPartition δ univ A ∧
    Summable (fun n ↦ Real.negMulLog (μ.real (A n))) ∧
    v = ∑' n, Real.negMulLog (μ.real (A n))}
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · refine le_csInf hS ?_
    rintro v ⟨A, _, _, rfl⟩
    exact tsum_nonneg fun n ↦
      Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one_of_prob μ (A n))

end RenyiEntropy

/-! ### Box-Covering Number and Jensen Entropy Bound -/

section BoxCovering

/-- The box-covering number $N_\delta(K)$: the minimal cardinality $M \in \mathbb{N}$ of a cover
$K \subseteq \bigcup_{i=0}^{M-1} B_i$ by bounded sets of diameter at most $\delta$. -/
noncomputable def boxCoveringNumber {α : Type*} [PseudoMetricSpace α]
    (δ : ℝ) (K : Set α) : ℕ :=
  sInf {M : ℕ | ∃ B : Fin M → Set α,
    K ⊆ ⋃ i, B i ∧ ∀ i, Bornology.IsBounded (B i) ∧ Metric.diam (B i) ≤ δ}

private lemma boxCoveringNumber_nonempty_of_isCompact {α : Type*} [PseudoMetricSpace α]
    {δ : ℝ} (hδ : 0 < δ) {K : Set α} (hK : IsCompact K) :
    {M : ℕ | ∃ B : Fin M → Set α,
      K ⊆ ⋃ i, B i ∧ ∀ i, Bornology.IsBounded (B i) ∧ Metric.diam (B i) ≤ δ}.Nonempty := by
  obtain ⟨t, ht_fin, ht⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (δ / 2) (half_pos hδ)
  let s : Finset α := ht_fin.toFinset
  refine ⟨s.card, fun i ↦ Metric.ball (s.equivFin.symm i : α) (δ / 2), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
    have hys : y ∈ s := ht_fin.mem_toFinset.mpr hyt
    refine mem_iUnion.mpr ⟨s.equivFin ⟨y, hys⟩, ?_⟩
    simpa using hxy
  · intro i
    refine ⟨Metric.isBounded_ball, ?_⟩
    calc
      Metric.diam (Metric.ball (s.equivFin.symm i : α) (δ / 2)) ≤ 2 * (δ / 2) :=
        Metric.diam_ball (half_pos hδ).le
      _ = δ := mul_div_cancel₀ δ two_ne_zero

private lemma boxCoveringNumber_pos_of_probMeasure {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] {δ : ℝ} (hδ : 0 < δ) {K : Set α} (hK : IsCompact K)
    {μ : Measure α} [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0) :
    0 < boxCoveringNumber δ K := by
  by_contra hzero
  have hM0 : boxCoveringNumber δ K = 0 := Nat.eq_zero_of_not_pos hzero
  have hmem := Nat.sInf_mem (boxCoveringNumber_nonempty_of_isCompact hδ hK)
  change boxCoveringNumber δ K ∈ _ at hmem
  rw [hM0] at hmem
  rcases hmem with ⟨B, hKB, _⟩
  have hK_empty : K = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨i, _⟩ := mem_iUnion.mp (hKB hx)
    exact Fin.elim0 i
  simp [hK_empty] at hμK

/-- For any probability measure $\mu$ supported on a compact set $K$ ($\mu(K^c) = 0$) and any
$\delta > 0$, the Rényi partition entropy satisfies $H_\delta(\mu) \le \log N_\delta(K)$. -/
theorem renyiPartitionEntropy_le_log_boxCoveringNumber {α : Type*} [PseudoMetricSpace α]
    [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {δ : ℝ} (hδ : 0 < δ) {K : Set α} (hK : IsCompact K)
    {μ : Measure α} [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0) :
    renyiPartitionEntropy δ μ ≤ Real.log (boxCoveringNumber δ K) := by
  classical
  have hne : Nonempty α := by
    by_contra hempty
    have hu : (univ : Set α) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hempty)
    have h1 : μ univ = 1 := measure_univ
    simp [hu] at h1
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq α
  have huniv_balls : (⋃ k : ℕ, Metric.ball (u k) (δ / 2)) = univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_ball, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hu x (δ / 2) (half_pos hδ)
    exact ⟨k, hk⟩
  set M : ℕ := boxCoveringNumber δ K
  have hM_pos : 0 < M := boxCoveringNumber_pos_of_probMeasure hδ hK hμK
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  obtain ⟨B, hKB, hBprops⟩ := Nat.sInf_mem (boxCoveringNumber_nonempty_of_isCompact hδ hK)
  have hclK_cov : closure K ⊆ ⋃ i : Fin M, closure (B i) := by
    refine (isClosed_iUnion_of_finite fun i ↦ isClosed_closure).closure_subset_iff.mpr ?_
    exact hKB.trans (iUnion_mono fun i ↦ subset_closure)
  let E : ℕ → Set α := fun n ↦
    if hn : n < M then closure (B ⟨n, hn⟩) ∩ closure K
    else Metric.ball (u (n - M)) (δ / 2) \ closure K
  let A : ℕ → Set α := disjointed E
  have hE_meas : ∀ n, MeasurableSet (E n) := by
    intro n
    dsimp [E]
    split_ifs
    · exact isClosed_closure.measurableSet.inter isClosed_closure.measurableSet
    · exact Metric.isOpen_ball.measurableSet.diff isClosed_closure.measurableSet
  have hA_meas : ∀ n, MeasurableSet (A n) := MeasurableSet.disjointed hE_meas
  have hA_union : (⋃ n, A n) = univ := by
    rw [iUnion_disjointed]
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hxK : x ∈ closure K
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hclK_cov hxK)
      refine ⟨i.val, ?_⟩
      simp only [E, i.isLt, ↓reduceDIte, mem_inter_iff]
      exact ⟨hi, hxK⟩
    · have hx_ball : x ∈ ⋃ k : ℕ, Metric.ball (u k) (δ / 2) := by rw [huniv_balls]; trivial
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx_ball
      refine ⟨M + k, ?_⟩
      simp [E, Nat.not_lt.mpr (Nat.le_add_right M k), hk, hxK]
  have hA_diam : ∀ n, (A n).Nonempty → Metric.diam (A n) ≤ δ := by
    intro n _
    by_cases hn : n < M
    · have hsub : A n ⊆ closure (B ⟨n, hn⟩) :=
        (disjointed_subset E n).trans (by simp [E, hn])
      calc
        Metric.diam (A n) ≤ Metric.diam (closure (B ⟨n, hn⟩)) :=
          Metric.diam_mono hsub (hBprops ⟨n, hn⟩).1.closure
        _ = Metric.diam (B ⟨n, hn⟩) := Metric.diam_closure (B ⟨n, hn⟩)
        _ ≤ δ := (hBprops ⟨n, hn⟩).2
    · have hsub : A n ⊆ Metric.ball (u (n - M)) (δ / 2) :=
        (disjointed_subset E n).trans (by simp [E, hn])
      calc
        Metric.diam (A n) ≤ Metric.diam (Metric.ball (u (n - M)) (δ / 2)) :=
          Metric.diam_mono hsub Metric.isBounded_ball
        _ ≤ 2 * (δ / 2) := Metric.diam_ball (half_pos hδ).le
        _ = δ := mul_div_cancel₀ δ two_ne_zero
  have hA_bdd : ∀ n, Bornology.IsBounded (A n) := fun n ↦ by
    by_cases hn : n < M
    · exact (hBprops ⟨n, hn⟩).1.closure.subset
        ((disjointed_subset E n).trans (by simp [E, hn]))
    · refine (Metric.isBounded_ball (x := u (n - M)) (r := δ / 2)).subset
        ((disjointed_subset E n).trans ?_)
      dsimp only [E]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hn]; exact sdiff_subset
  have hpart : IsCountableDiameterPartition δ univ A :=
    ⟨hA_meas, fun _ ↦ subset_univ _, disjoint_disjointed E, hA_union, hA_diam, hA_bdd⟩
  have hA_zero : ∀ n, M ≤ n → μ.real (A n) = 0 := by
    intro n hn
    have hsub : A n ⊆ Kᶜ := by
      intro x hx
      have hxE := disjointed_subset E n hx
      simp only [E, Nat.not_lt.mpr hn, ↓reduceDIte, Set.mem_sdiff] at hxE
      exact fun hxK ↦ hxE.2 (subset_closure hxK)
    have hμ0 : μ (A n) = 0 := measure_mono_null hsub hμK
    simp [Measure.real, hμ0]
  have hterm_zero : ∀ n ∉ Finset.range M, Real.negMulLog (μ.real (A n)) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    simp [hA_zero n hn]
  have hsumm : Summable (fun n ↦ Real.negMulLog (μ.real (A n))) :=
    summable_of_ne_finset_zero hterm_zero
  have htsum_eq : ∑' n, Real.negMulLog (μ.real (A n)) =
      ∑ n ∈ Finset.range M, Real.negMulLog (μ.real (A n)) :=
    tsum_eq_sum hterm_zero
  have hsum_prob : ∑ n ∈ Finset.range M, μ.real (A n) = 1 := by
    have h1 : (⋃ n ∈ Finset.range M, A n) = univ \ ⋃ n : ℕ, A (M + n) := by
      ext x
      simp only [Finset.mem_range, mem_iUnion, Set.mem_sdiff, mem_univ, true_and, not_exists]
      constructor
      · rintro ⟨n, hnM, hx⟩ k
        exact Set.disjoint_left.mp (disjoint_disjointed E (by omega : n ≠ M + k)) hx
      · intro hx
        have hxU : x ∈ ⋃ n, A n := by rw [hA_union]; trivial
        obtain ⟨n, hxn⟩ := mem_iUnion.mp hxU
        refine ⟨n, ?_, hxn⟩
        by_contra hnM
        rw [not_lt] at hnM
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnM
        exact hx k hxn
    have h2 : μ (⋃ n : ℕ, A (M + n)) = 0 := by
      refine measure_iUnion_null fun k ↦ measure_mono_null (fun x hx ↦ ?_) hμK
      have hxE := disjointed_subset E (M + k) hx
      simp only [E, Nat.not_lt.mpr (Nat.le_add_right M k), ↓reduceDIte, Set.mem_sdiff] at hxE
      exact fun hxK ↦ hxE.2 (subset_closure hxK)
    have h3 : μ (⋃ n ∈ Finset.range M, A n) = 1 := by
      rw [h1, measure_sdiff_null h2, measure_univ]
    rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ disjoint_disjointed E hij)
      (fun i _ ↦ hA_meas i)]
    change μ.real (⋃ n ∈ Finset.range M, A n) = 1
    rw [Measure.real, h3, ENNReal.toReal_one]
  have hw_sum : ∑ _ ∈ Finset.range M, (1 : ℝ) / M = 1 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hM_real_pos.ne'
  have hjensen := ConcaveOn.le_map_sum Real.concaveOn_negMulLog
    (t := Finset.range M) (w := fun _ ↦ (1 : ℝ) / M) (p := fun n ↦ μ.real (A n))
    (fun _ _ ↦ by positivity) hw_sum (fun n _ ↦ measureReal_nonneg)
  have hsum_le : ∑ n ∈ Finset.range M, Real.negMulLog (μ.real (A n)) ≤ Real.log M := by
    have hmul : (1 : ℝ) / M * ∑ n ∈ Finset.range M, Real.negMulLog (μ.real (A n)) ≤
        Real.negMulLog ((1 : ℝ) / M) := by
      simpa only [smul_eq_mul, ← Finset.mul_sum, hsum_prob, mul_one] using hjensen
    have hneg : Real.negMulLog ((1 : ℝ) / M) = (1 : ℝ) / M * Real.log M := by
      simp only [Real.negMulLog, one_div, Real.log_inv]
      ring
    rw [hneg] at hmul
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hbdd : BddBelow {v : ℝ | ∃ A' : ℕ → Set α, IsCountableDiameterPartition δ univ A' ∧
      Summable (fun n ↦ Real.negMulLog (μ.real (A' n))) ∧
      v = ∑' n, Real.negMulLog (μ.real (A' n))} := by
    refine ⟨0, ?_⟩
    rintro v ⟨A', _, _, rfl⟩
    exact tsum_nonneg fun n ↦
      Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one_of_prob μ (A' n))
  exact (csInf_le hbdd ⟨A, hpart, hsumm, rfl⟩).trans (htsum_eq.le.trans hsum_le)

end BoxCovering

/-! ### Box-Covering and Rényi Dimension Bounds on Lipschitz Submanifolds -/

section SubmanifoldBounds

private lemma exists_cover_closedBall_euclidean (d : ℕ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∃ (M : ℕ) (B : Fin M → Set (EuclideanSpace ℝ (Fin d))),
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ ⋃ i, B i ∧
      (∀ i, Bornology.IsBounded (B i) ∧ ∀ u ∈ B i, ∀ v ∈ B i, dist u v ≤ r) ∧
      (M : ℝ) ≤ (4 * R * Real.sqrt d / r + 1) ^ d := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, fun _ ↦ univ, fun x _ ↦ mem_iUnion.mpr ⟨0, mem_univ x⟩, ?_, by simp⟩
    intro _
    refine ⟨(Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 0))) (r := R)).subset
      fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · have hx : x = 0 := by ext i; exact Fin.elim0 i
      simp [hx, hR.le]
    · have hxy : x = y := by ext i; exact Fin.elim0 i
      simp [hxy, hr.le]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hsqrtd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
    set s : ℝ := r / (2 * Real.sqrt d)
    have hs : 0 < s := by positivity
    set K_grid : ℕ := Nat.floor (2 * R / s) + 1
    let I : Fin K_grid → Set ℝ := fun m ↦
      Icc (-R + (m.val : ℝ) * s) (-R + ((m.val : ℝ) + 1) * s)
    let Q : (Fin d → Fin K_grid) → Set (EuclideanSpace ℝ (Fin d)) := fun g ↦
      {u | ∀ k : Fin d, u k ∈ I (g k)}
    let e : Fin (K_grid ^ d) ≃ (Fin d → Fin K_grid) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    have hQ_dist : ∀ g u, u ∈ Q g → ∀ v, v ∈ Q g → dist u v ≤ r := by
      intro g u hu v hv
      have hcoord_diff : ∀ k : Fin d, |u k - v k| ≤ s := by
        intro k
        have huk := hu k
        have hvk := hv k
        rw [abs_le]
        constructor <;> linarith [huk.1, huk.2, hvk.1, hvk.2]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      have hnorm_sq : dist u v ^ 2 ≤ r ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
        calc
          ∑ k : Fin d, ‖(u - v).ofLp k‖ ^ 2
            ≤ ∑ _k : Fin d, s ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [Real.norm_eq_abs]
              exact sq_le_sq.mpr (by simpa [abs_of_pos hs] using hcoord_diff k)
          _ = (d : ℝ) * s ^ 2 := by simp
          _ = (r / 2) ^ 2 := by
              dsimp [s]
              rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
              field_simp
          _ ≤ r ^ 2 := by nlinarith
      nlinarith [dist_nonneg (x := u) (y := v)]
    refine ⟨K_grid ^ d, fun i ↦ Q (e i), ?_, ?_, ?_⟩
    · intro u hu
      have hcoord : ∀ k : Fin d, ∃ m : Fin K_grid, u k ∈ I m := by
        intro k
        have huk : |u k| ≤ R := by
          have hk_le : ‖u.ofLp k‖ ≤ ‖u‖ := PiLp.norm_apply_le u k
          rw [Real.norm_eq_abs] at hk_le
          exact hk_le.trans (by simpa using hu)
        rw [abs_le] at huk
        have hnonneg : (0 : ℝ) ≤ (u k + R) / s := div_nonneg (by linarith) hs.le
        have hle_top : (u k + R) / s ≤ 2 * R / s :=
          div_le_div_of_nonneg_right (by linarith) hs.le
        have hm_lt : Nat.floor ((u k + R) / s) < K_grid :=
          Nat.lt_succ_of_le (Nat.floor_mono hle_top)
        refine ⟨⟨Nat.floor ((u k + R) / s), hm_lt⟩, ?_, ?_⟩
        · have h1 : (Nat.floor ((u k + R) / s) : ℝ) * s ≤ u k + R :=
            (le_div_iff₀ hs).mp (Nat.floor_le hnonneg)
          linarith
        · have h2 : u k + R < ((Nat.floor ((u k + R) / s) : ℝ) + 1) * s :=
            (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((u k + R) / s))
          linarith
      choose g hg using hcoord
      refine mem_iUnion.mpr ⟨e.symm g, ?_⟩
      simpa [Q] using hg
    · intro i
      dsimp only
      refine ⟨?_, hQ_dist (e i)⟩
      rcases (Q (e i)).eq_empty_or_nonempty with hemp | ⟨u₀, hu₀⟩
      · rw [hemp]
        exact Bornology.isBounded_empty
      · refine (Metric.isBounded_closedBall (x := u₀) (r := r)).subset fun u hu ↦ ?_
        rw [Metric.mem_closedBall]
        exact hQ_dist (e i) u hu u₀ hu₀
    · rw [Nat.cast_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
      have h2R_nonneg : 0 ≤ 2 * R / s := div_nonneg (by positivity) hs.le
      have hfl : (K_grid : ℝ) ≤ 2 * R / s + 1 := by
        have := Nat.floor_le h2R_nonneg
        push_cast [K_grid]
        linarith
      have hdiv : 2 * R / s = 4 * R * Real.sqrt d / r := by
        dsimp [s]
        field_simp
        norm_num
      linarith

/-- If $X \subseteq \mathbb{R}^N$ is a $d$-dimensional Lipschitz submanifold and $K \subseteq X$
is compact, there exists $C_0 > 0$ such that $N_\delta(K) \le C_0 \delta^{-d}$ for all
$\delta \in (0, 1]$. -/
theorem boxCoveringNumber_le_of_compact_subset_lipschitzSubmanifold {N d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsLipschitzSubmanifold d X)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKX : K ⊆ X) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) 1,
      (boxCoveringNumber δ K : ℝ) ≤ C₀ * δ ^ (-(d : ℝ)) := by
  classical
  have hchart_data : ∀ x ∈ K, ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (R L : ℝ)
      (ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
      (ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)),
      IsOpen U ∧ x ∈ U ∧ 0 < R ∧ 1 ≤ L ∧
      (∀ y ∈ U ∩ K, ψ y ∈ Metric.closedBall 0 R ∧ ψ_inv (ψ y) = y) ∧
      (∀ u v, u ∈ ψ '' (U ∩ K) → v ∈ ψ '' (U ∩ K) → dist (ψ_inv u) (ψ_inv v) ≤ L * dist u v) := by
    intro x hxK
    obtain ⟨W, Ω, ψ, ψ_inv, Lψ, Lψ_inv, hW, _, hxW, hψ_lip, hψ_inv_lip,
      hmaps_to, _, hleft_inv, _⟩ := hX (hKX hxK)
    obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hxW)
    have hK_loc : IsCompact (K ∩ Metric.closedBall x r) := hK.inter_right Metric.isClosed_closedBall
    have hK_loc_sub : K ∩ Metric.closedBall x r ⊆ W ∩ X :=
      fun y hy ↦ ⟨hrW hy.2, hKX hy.1⟩
    have hψ_im_cpt : IsCompact (ψ '' (K ∩ Metric.closedBall x r)) :=
      hK_loc.image_of_continuousOn (hψ_lip.continuousOn.mono hK_loc_sub)
    obtain ⟨R₀, hR₀⟩ := hψ_im_cpt.isBounded.subset_closedBall 0
    refine ⟨Metric.ball x r, max R₀ 1, max (Lψ_inv : ℝ) 1, ψ, ψ_inv,
      Metric.isOpen_ball, Metric.mem_ball_self hr, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      le_max_right _ _, ?_, ?_⟩
    · intro y hy
      have hy_loc : y ∈ K ∩ Metric.closedBall x r :=
        ⟨hy.2, Metric.ball_subset_closedBall hy.1⟩
      refine ⟨Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ ⟨y, hy_loc, rfl⟩), ?_⟩
      exact hleft_inv (hK_loc_sub hy_loc)
    · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      have hy₁_sub : y₁ ∈ W ∩ X := ⟨hrW (Metric.ball_subset_closedBall hy₁.1), hKX hy₁.2⟩
      have hy₂_sub : y₂ ∈ W ∩ X := ⟨hrW (Metric.ball_subset_closedBall hy₂.1), hKX hy₂.2⟩
      rw [lipschitzOnWith_iff_dist_le_mul] at hψ_inv_lip
      calc
        dist (ψ_inv (ψ y₁)) (ψ_inv (ψ y₂))
          ≤ (Lψ_inv : ℝ) * dist (ψ y₁) (ψ y₂) :=
            hψ_inv_lip (ψ y₁) (hmaps_to hy₁_sub) (ψ y₂) (hmaps_to hy₂_sub)
        _ ≤ max (Lψ_inv : ℝ) 1 * dist (ψ y₁) (ψ y₂) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  choose U R L ψ ψ_inv hU_open hxU hR hL hchart_map hchart_lip using hchart_data
  let U₀ : EuclideanSpace ℝ (Fin N) → Set (EuclideanSpace ℝ (Fin N)) :=
    fun x ↦ if hx : x ∈ K then U x hx else ∅
  have hK_cov : K ⊆ ⋃ x ∈ K, U₀ x := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    simp [U₀, hx, hxU x hx]
  obtain ⟨t, htK, hKt⟩ := hK.elim_finite_subcover_image
    (fun x hx ↦ by simp only [U₀, hx, ↓reduceDIte]; exact hU_open x hx) hK_cov
  let t_fin : Finset (EuclideanSpace ℝ (Fin N)) := hKt.1.toFinset
  have ht_finK : ∀ x ∈ t_fin, x ∈ K := fun x hx ↦ htK (hKt.1.mem_toFinset.mp hx)
  let C_chart : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    if hx : x ∈ K then (4 * R x hx * L x hx * Real.sqrt d + 1) ^ d else 0
  refine ⟨max 1 (∑ x ∈ t_fin, C_chart x), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro δ ⟨hδ_pos, hδ_le⟩
  have hper_chart : ∀ x (hx : x ∈ K),
      ∃ (M : ℕ) (B : Fin M → Set (EuclideanSpace ℝ (Fin N))),
        U x hx ∩ K ⊆ ⋃ i, B i ∧
        (∀ i, Bornology.IsBounded (B i) ∧ Metric.diam (B i) ≤ δ) ∧
        (M : ℝ) ≤ C_chart x * δ ^ (-(d : ℝ)) := by
    intro x hx
    have hR_pos : 0 < R x hx := hR x hx
    have hL_pos : 0 < L x hx := lt_of_lt_of_le zero_lt_one (hL x hx)
    obtain ⟨M, Q, hQ_cov, hQ_props, hM_bound⟩ :=
      exists_cover_closedBall_euclidean d hR_pos (div_pos hδ_pos hL_pos)
    refine ⟨M, fun i ↦ ψ_inv x hx '' (Q i ∩ (ψ x hx '' (U x hx ∩ K))), ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hQ_cov (hchart_map x hx y hy).1)
      refine mem_iUnion.mpr ⟨i, ⟨ψ x hx y, ⟨hi, ⟨y, hy, rfl⟩⟩, (hchart_map x hx y hy).2⟩⟩
    · intro i
      dsimp only
      have hdist : ∀ a ∈ ψ_inv x hx '' (Q i ∩ (ψ x hx '' (U x hx ∩ K))),
          ∀ b ∈ ψ_inv x hx '' (Q i ∩ (ψ x hx '' (U x hx ∩ K))), dist a b ≤ δ := by
        rintro _ ⟨u, ⟨huQ, hu_im⟩, rfl⟩ _ ⟨v, ⟨hvQ, hv_im⟩, rfl⟩
        calc
          dist (ψ_inv x hx u) (ψ_inv x hx v)
            ≤ L x hx * dist u v := hchart_lip x hx u v hu_im hv_im
          _ ≤ L x hx * (δ / L x hx) :=
              mul_le_mul_of_nonneg_left ((hQ_props i).2 u huQ v hvQ) hL_pos.le
          _ = δ := mul_div_cancel₀ δ hL_pos.ne'
      refine ⟨?_, Metric.diam_le_of_forall_dist_le hδ_pos.le hdist⟩
      rcases (ψ_inv x hx '' (Q i ∩ (ψ x hx '' (U x hx ∩ K)))).eq_empty_or_nonempty with
        hemp | ⟨a₀, ha₀⟩
      · rw [hemp]
        exact Bornology.isBounded_empty
      · refine (Metric.isBounded_closedBall (x := a₀) (r := δ)).subset fun a ha ↦ ?_
        rw [Metric.mem_closedBall]
        exact hdist a ha a₀ ha₀
    · have hbase : 4 * R x hx * Real.sqrt d / (δ / L x hx) + 1 ≤
          (4 * R x hx * L x hx * Real.sqrt d + 1) * δ⁻¹ := by
        have h1 : 4 * R x hx * Real.sqrt d / (δ / L x hx) =
            (4 * R x hx * L x hx * Real.sqrt d) * δ⁻¹ := by
          field_simp
        have h2 : (1 : ℝ) ≤ δ⁻¹ := (one_le_inv₀ hδ_pos).mpr hδ_le
        linarith
      calc
        (M : ℝ) ≤ (4 * R x hx * Real.sqrt d / (δ / L x hx) + 1) ^ d := hM_bound
        _ ≤ ((4 * R x hx * L x hx * Real.sqrt d + 1) * δ⁻¹) ^ d :=
            pow_le_pow_left₀ (by positivity) hbase d
        _ = C_chart x * δ ^ (-(d : ℝ)) := by
            simp only [C_chart, hx, ↓reduceDIte, mul_pow, Real.rpow_neg hδ_pos.le,
              Real.rpow_natCast, inv_pow]
  choose M_x B_x hB_cov hB_props hM_le using hper_chart
  let M_x' : EuclideanSpace ℝ (Fin N) → ℕ := fun x ↦ if hx : x ∈ K then M_x x hx else 0
  let B_x' : EuclideanSpace ℝ (Fin N) → ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun x j ↦
    if hx : x ∈ K then if hj : j < M_x x hx then B_x x hx ⟨j, hj⟩ else ∅ else ∅
  let M_tot : ℕ := ∑ x ∈ t_fin, M_x' x
  let σ : Fin M_tot ≃ Σ x : t_fin, Fin (M_x' x.1) :=
    (Fintype.equivFinOfCardEq (by
      simp only [M_tot, Fintype.card_fin, Fintype.card_sigma]
      exact Finset.sum_coe_sort t_fin M_x')).symm
  have hcov_tot : boxCoveringNumber δ K ≤ M_tot := by
    refine Nat.sInf_le ⟨fun i ↦ B_x' (σ i).1.1 (σ i).2.val, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hxt, hyU₀⟩ := mem_iUnion₂.mp (hKt.2 hy)
      have hxK : x ∈ K := htK hxt
      have hxt_fin : x ∈ t_fin := hKt.1.mem_toFinset.mpr hxt
      have hyU : y ∈ U x hxK := by simpa [U₀, hxK] using hyU₀
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hB_cov x hxK ⟨hyU, hy⟩)
      have hMx_eq : M_x' x = M_x x hxK := by simp only [M_x', hxK, ↓reduceDIte]
      let j' : Fin (M_x' x) := Fin.cast hMx_eq.symm j
      have hB_eq :
          B_x' (σ (σ.symm ⟨⟨x, hxt_fin⟩, j'⟩)).1.1 (σ (σ.symm ⟨⟨x, hxt_fin⟩, j'⟩)).2.val =
          B_x x hxK j := by
        rw [σ.apply_symm_apply]
        simp only [B_x', hxK, ↓reduceDIte, j', Fin.val_cast, j.isLt]
      refine mem_iUnion.mpr ⟨σ.symm ⟨⟨x, hxt_fin⟩, j'⟩, ?_⟩
      rw [hB_eq]
      exact hj
    · intro i
      dsimp only [B_x']
      split_ifs with hx hj
      · exact hB_props (σ i).1.1 hx ⟨(σ i).2.val, hj⟩
      · exact ⟨Bornology.isBounded_empty, by simp [hδ_pos.le]⟩
      · exact ⟨Bornology.isBounded_empty, by simp [hδ_pos.le]⟩
  calc
    (boxCoveringNumber δ K : ℝ) ≤ (M_tot : ℝ) := Nat.cast_le.mpr hcov_tot
    _ = ∑ x ∈ t_fin, (M_x' x : ℝ) := by simp [M_tot]
    _ ≤ ∑ x ∈ t_fin, C_chart x * δ ^ (-(d : ℝ)) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hxK : x ∈ K := ht_finK x hx
        simpa [M_x', hxK] using hM_le x hxK
    _ = (∑ x ∈ t_fin, C_chart x) * δ ^ (-(d : ℝ)) := by rw [← Finset.sum_mul]
    _ ≤ max 1 (∑ x ∈ t_fin, C_chart x) * δ ^ (-(d : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ_pos.le _)

/-- If $\mu$ is a probability measure supported on a compact subset $K$ of a $d$-dimensional
Lipschitz submanifold $X$, there exists $C \in \mathbb{R}$ such that
$H_\delta(\mu) \le d \log(1/\delta) + C$ for all $\delta \in (0, 1]$. -/
theorem renyiPartitionEntropy_le_of_lipschitzSubmanifold {N d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin N))]
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsLipschitzSubmanifold d X)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKX : K ⊆ X)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0) :
    ∃ C : ℝ, ∀ δ ∈ Ioc (0 : ℝ) 1,
      renyiPartitionEntropy δ μ ≤ (d : ℝ) * Real.log (1 / δ) + C := by
  obtain ⟨C₀, hC₀, hbox⟩ := boxCoveringNumber_le_of_compact_subset_lipschitzSubmanifold hX hK hKX
  refine ⟨Real.log C₀, fun δ hδ ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hM_pos : (0 : ℝ) < boxCoveringNumber δ K :=
    Nat.cast_pos.mpr (boxCoveringNumber_pos_of_probMeasure hδ_pos hK hμK)
  have hlog_le : Real.log (boxCoveringNumber δ K) ≤ (d : ℝ) * Real.log (1 / δ) + Real.log C₀ := by
    calc
      Real.log (boxCoveringNumber δ K) ≤ Real.log (C₀ * δ ^ (-(d : ℝ))) :=
        Real.log_le_log hM_pos (hbox δ hδ)
      _ = Real.log C₀ + Real.log (δ ^ (-(d : ℝ))) :=
        Real.log_mul hC₀.ne' (Real.rpow_pos_of_pos hδ_pos _).ne'
      _ = Real.log C₀ + (-(d : ℝ)) * Real.log δ := by rw [Real.log_rpow hδ_pos]
      _ = (d : ℝ) * Real.log (1 / δ) + Real.log C₀ := by
          rw [one_div, Real.log_inv]
          ring
  exact (renyiPartitionEntropy_le_log_boxCoveringNumber hδ_pos hK hμK).trans hlog_le

/-- If $\mu$ is a probability measure compactly supported on a $d$-dimensional Lipschitz
submanifold $X$, its upper Rényi dimension satisfies $\overline{\dim}_R(\mu) \le d$. -/
theorem upperRenyiDim_le_of_lipschitzSubmanifold {N d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin N))]
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsLipschitzSubmanifold d X)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKX : K ⊆ X)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0) :
    upperRenyiDim μ ≤ d := by
  obtain ⟨C, hC⟩ := renyiPartitionEntropy_le_of_lipschitzSubmanifold hX hK hKX hμK
  unfold upperRenyiDim
  have h_ioo : Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Ioi 0) :=
    inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds zero_lt_one)
  have h_ev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0),
      renyiPartitionEntropy δ μ / Real.log (1 / δ) ≤ (d : ℝ) + C / Real.log (1 / δ) := by
    filter_upwards [h_ioo] with δ hδ
    have h1δ : 1 < 1 / δ := by
      rw [one_div]
      exact (one_lt_inv₀ hδ.1).mpr hδ.2
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos h1δ
    have h1 := hC δ ⟨hδ.1, hδ.2.le⟩
    rw [div_le_iff₀ hlog_pos]
    calc
      renyiPartitionEntropy δ μ ≤ (d : ℝ) * Real.log (1 / δ) + C := h1
      _ = ((d : ℝ) + C / Real.log (1 / δ)) * Real.log (1 / δ) := by
          rw [add_mul, div_mul_cancel₀ _ hlog_pos.ne']
  have h_tendsto : Tendsto (fun δ : ℝ ↦ (d : ℝ) + C / Real.log (1 / δ))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (d : ℝ)) := by
    have hlog_top : Tendsto (fun δ : ℝ ↦ Real.log (1 / δ)) (nhdsWithin 0 (Ioi 0)) atTop := by
      simpa only [one_div, Function.comp_def] using
        Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_top)
  have h_cobdd : IsCoboundedUnder (· ≤ ·) (nhdsWithin (0 : ℝ) (Ioi 0))
      (fun δ ↦ renyiPartitionEntropy δ μ / Real.log (1 / δ)) := by
    refine ⟨0, fun a ha ↦ ?_⟩
    obtain ⟨δ, hδ, hδa⟩ := (Filter.Eventually.and h_ioo ha).exists
    have h1δ : 1 < 1 / δ := by
      rw [one_div]
      exact (one_lt_inv₀ hδ.1).mpr hδ.2
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos h1δ
    exact (div_nonneg (renyiPartitionEntropy_nonneg δ μ) hlog_pos.le).trans hδa
  calc
    limsup (fun δ ↦ renyiPartitionEntropy δ μ / Real.log (1 / δ)) (nhdsWithin 0 (Ioi 0))
      ≤ limsup (fun δ : ℝ ↦ (d : ℝ) + C / Real.log (1 / δ)) (nhdsWithin 0 (Ioi 0)) :=
        limsup_le_limsup h_ev h_cobdd h_tendsto.isBoundedUnder_le
    _ = d := h_tendsto.limsup_eq

end SubmanifoldBounds

end Papers.arxiv_2307_03023
