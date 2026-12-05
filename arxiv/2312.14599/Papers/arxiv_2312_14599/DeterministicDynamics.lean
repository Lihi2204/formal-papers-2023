module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Cyranka, Piotr B. Mucha, "A
   Polarization Opinion Model Inspired by Bounded Confidence Communications", arXiv:2312.14599
   (v1), https://arxiv.org/abs/2312.14599. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14599.ConvexHullAndGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Compactness.Compact

/-!
# Deterministic Polarization Dynamics and Lyapunov Convergence

Formalization of the sound general-dimension Lyapunov monotonicity and directional-increment
convergence part of Theorem 1 (Section 3), together with the fixed-point algebraic characterization
`detStep_eq_self_iff_val`, for the deterministic bounded-confidence-inspired polarization opinion
model of Jacek Cyranka and Piotr B. Mucha (*A Polarization Opinion Model Inspired by Bounded
Confidence Communications*, `arXiv:2312.14599v1`). Counterexamples and joint non-vacuity witnesses
live in `Papers.arxiv_2312_14599.DeterministicCounterexamples` and
`Papers.arxiv_2312_14599.DeterministicLimitCounterexamples`, and the unconditional 1D quadratic
convergence and clustering theorem lives in `Papers.arxiv_2312_14599.DeterministicOneD`.

## Main declarations

* `Papers.arxiv_2312_14599.polarization_subgradient_bound`: global first-order convexity
  subgradient lower bound for the group polarization functional `L(\bar{z})`.
* `Papers.arxiv_2312_14599.polarization_detStep_ge` and
  `Papers.arxiv_2312_14599.polarization_detStep_mono`: one-step Lyapunov monotonicity
  `L(\bar{z}(t + \Delta t)) \ge L(\bar{z}(t))` for convex even potentials `g`.
* `Papers.arxiv_2312_14599.polarization_detTrajectory_monotone`,
  `Papers.arxiv_2312_14599.polarization_detTrajectory_bddAbove`, and
  `Papers.arxiv_2312_14599.tendsto_polarization_detTrajectory`: convergence of `L(\bar{z}(t))`
  and vanishing directional increments `\theta[k, t] \cdot (z_{l(k)}(t) - z_k(t)) \to 0`.
* `Papers.arxiv_2312_14599.detStep_eq_self_iff_val`: exact fixed-point characterization
  `detStep g \Delta t V = V \leftrightarrow \forall k, V (friendVCH g V k) = V k`.

## Source correspondence

* Section 3 (Eq. (15) and Theorem 1) of `arXiv:2312.14599v1`. General-`(D, g)` trajectory
  convergence and clustering in Theorem 1 depend strictly on the refuted local-maximum and
  limit-stationarity claims documented in `Papers/arxiv_2312_14599/README.md` (Formalization Notes,
  item 1), `Papers.arxiv_2312_14599.DeterministicCounterexamples`, and
  `Papers.arxiv_2312_14599.DeterministicLimitCounterexamples`.
-/

public section

namespace Papers.arxiv_2312_14599

noncomputable section

open Filter Topology
open scoped BigOperators RealInnerProductSpace

/-- First-order convexity inequality for a differentiable convex function `g : ℝ^D → ℝ`:
`\langle \nabla g(x), y - x \rangle \le g(y) - g(x)`. -/
private theorem convexOn_subgradient_bound {D : ℕ} {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (hg : Differentiable ℝ g)
    (x y : EuclideanSpace ℝ (Fin D)) :
    inner ℝ (gradient g x) (y - x) ≤ g y - g x := by
  have hg0 : HasFDerivAt g (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))
      (gradient g x)) (x + (0 : ℝ) • (y - x)) := by
    simpa using (hg x).hasGradientAt.hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (x + t • (y - x)))
      (inner ℝ (gradient g x) (y - x)) 0 := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hg0.comp_hasDerivAt 0 hpath
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (x + t • (y - x)) - g x))
      (𝓝[>] (0 : ℝ)) (nhds (inner ℝ (gradient g x) (y - x))) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)
    simpa [smul_eq_mul] using h0
  refine le_of_tendsto hsl ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
  have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  rw [smul_eq_mul, smul_eq_mul] at hle
  rw [hcomb, inv_mul_le_iff₀ ht.1]
  linarith

/-- Global first-order convexity lower bound for the group polarization functional `L(\bar{z})`:
`L(\bar{z}') - L(\bar{z}) \ge \frac{2}{N} \sum_{k=1}^N \theta[k] \cdot (z'_k - z_k)`. -/
theorem polarization_subgradient_bound {N D : ℕ} [NeZero N]
    {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (heven : ∀ w, g (-w) = g w) (hg : Differentiable ℝ g)
    (z z' : Config N D) :
    (2 / (N : ℝ)) * ∑ k : Fin N, inner ℝ (thetaVec g z k) (z' k - z k) ≤
      polarization g z' - polarization g z := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hterm : ∀ k m : Fin N,
      inner ℝ (gradient g (z k - z m)) ((z' k - z k) - (z' m - z m)) ≤
        g (z' k - z' m) - g (z k - z m) := by
    intro k m
    have hdiff : (z' k - z' m) - (z k - z m) = (z' k - z k) - (z' m - z m) := by abel
    rw [← hdiff]
    exact convexOn_subgradient_bound hconv hg (z k - z m) (z' k - z' m)
  have hsum_le :
      (1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N,
        inner ℝ (gradient g (z k - z m)) ((z' k - z k) - (z' m - z m)) ≤
      polarization g z' - polarization g z := by
    rw [polarization_apply, polarization_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun m _ ↦ hterm k m
  have hsplit : ∑ k : Fin N, ∑ m : Fin N,
      inner ℝ (gradient g (z k - z m)) ((z' k - z k) - (z' m - z m)) =
      (∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z k - z m)) (z' k - z k)) -
      (∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z k - z m)) (z' m - z m)) := by
    simp only [inner_sub_right, Finset.sum_sub_distrib]
  have hswap :
      (∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z k - z m)) (z' m - z m)) =
      -(∑ k : Fin N, ∑ m : Fin N, inner ℝ (gradient g (z k - z m)) (z' k - z k)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : z k - z m = -(z m - z k) := (neg_sub (z m) (z k)).symm
    rw [hneg, gradient_neg_of_even hg heven, inner_neg_left]
  have hdouble :
      (1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N,
        inner ℝ (gradient g (z k - z m)) ((z' k - z k) - (z' m - z m)) =
      (2 / (N : ℝ)) * ∑ k : Fin N, inner ℝ (thetaVec g z k) (z' k - z k) := by
    rw [hsplit, hswap]
    have hinner : ∀ k : Fin N, inner ℝ (thetaVec g z k) (z' k - z k) =
        (1 / (N : ℝ)) * ∑ m : Fin N, inner ℝ (gradient g (z k - z m)) (z' k - z k) := by
      intro k
      rw [thetaVec_def, inner_smul_left, sum_inner, RCLike.conj_to_real]
    have hsum_eq : ∑ k : Fin N, inner ℝ (thetaVec g z k) (z' k - z k) =
        (1 / (N : ℝ)) * ∑ k : Fin N, ∑ m : Fin N,
          inner ℝ (gradient g (z k - z m)) (z' k - z k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hinner k
    rw [hsum_eq]
    ring_nf
  linarith

/-- One-step polarization increment lower bound for the deterministic dynamics:
`L(\bar{z}(t + \Delta t)) - L(\bar{z}(t)) \ge \frac{2 \Delta t}{N} \sum_{k=1}^N \theta[k, t]
\cdot (z_{l(k)}(t) - z_k(t))`. -/
theorem polarization_detStep_ge {N D : ℕ} [NeZero N]
    {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (heven : ∀ w, g (-w) = g w) (hg : Differentiable ℝ g)
    {Δt : ℝ} (z : Config N D) :
    (2 * Δt / (N : ℝ)) *
        ∑ k : Fin N, inner ℝ (thetaVec g z k) (z (friendVCH g z k) - z k) ≤
      polarization g (detStep g Δt z) - polarization g z := by
  have hbound := polarization_subgradient_bound hconv heven hg z (detStep g Δt z)
  have hstep : ∀ k : Fin N, inner ℝ (thetaVec g z k) (detStep g Δt z k - z k) =
      Δt * inner ℝ (thetaVec g z k) (z (friendVCH g z k) - z k) := by
    intro k
    have hdiff : detStep g Δt z k - z k = Δt • (z (friendVCH g z k) - z k) := by
      rw [detStep_apply]
      module
    rw [hdiff, inner_smul_right]
  simp_rw [hstep, ← Finset.mul_sum] at hbound
  convert hbound using 1
  ring

/-- Lyapunov monotonicity of `L` along a single deterministic step (`\Delta t \ge 0`):
`L(\bar{z}) \le L(\mathrm{detStep}(g, \Delta t, \bar{z}))`. -/
theorem polarization_detStep_mono {N D : ℕ} [NeZero N]
    {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (heven : ∀ w, g (-w) = g w) (hg : Differentiable ℝ g)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (z : Config N D) :
    polarization g z ≤ polarization g (detStep g Δt z) := by
  have hge := polarization_detStep_ge hconv heven hg (Δt := Δt) z
  have hsum_nonneg :
      0 ≤ ∑ k : Fin N, inner ℝ (thetaVec g z k) (z (friendVCH g z k) - z k) :=
    Finset.sum_nonneg fun k _ ↦ inner_thetaVec_friendVCH_nonneg g z k
  have hprod_nonneg :
      0 ≤ (2 * Δt / (N : ℝ)) *
        ∑ k : Fin N, inner ℝ (thetaVec g z k) (z (friendVCH g z k) - z k) :=
    mul_nonneg (by positivity) hsum_nonneg
  linarith

/-- Monotonicity of `n \mapsto L(\bar{z}(n \Delta t))` along deterministic trajectories. -/
theorem polarization_detTrajectory_monotone {N D : ℕ} [NeZero N]
    {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (heven : ∀ w, g (-w) = g w) (hg : Differentiable ℝ g)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (z₀ : Config N D) :
    Monotone (fun n ↦ polarization g (detTrajectory g Δt z₀ n)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [detTrajectory_succ]
  exact polarization_detStep_mono hconv heven hg hΔt _

/-- Uniform upper bound of `n \mapsto L(\bar{z}(n \Delta t))` for `0 \le \Delta t \le 1` by
compactness of `CH(\bar{z}_0)` and continuity of `g`. -/
theorem polarization_detTrajectory_bddAbove {N D : ℕ} [NeZero N]
    {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg : Differentiable ℝ g)
    {Δt : ℝ} (h0 : 0 ≤ Δt) (h1 : Δt ≤ 1) (z₀ : Config N D) :
    BddAbove (Set.range (fun n ↦ polarization g (detTrajectory g Δt z₀ n))) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let K := configConvexHull z₀
  have hK_comp : IsCompact K := by
    dsimp [K]
    rw [configConvexHull_def]
    exact (Set.finite_range z₀).isCompact_convexHull ℝ
  have hK_ne : K.Nonempty := by
    dsimp [K]
    rw [configConvexHull_def]
    exact (Set.range_nonempty z₀).convexHull
  have hprod_comp : IsCompact (K ×ˢ K) := hK_comp.prod hK_comp
  have hprod_ne : (K ×ˢ K).Nonempty := hK_ne.prod hK_ne
  have hg_cont : Continuous (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      g (p.1 - p.2)) :=
    hg.continuous.comp (continuous_fst.sub continuous_snd)
  obtain ⟨⟨x₀, y₀⟩, _, hmax⟩ := hprod_comp.exists_isMaxOn hprod_ne hg_cont.continuousOn
  refine ⟨g (x₀ - y₀), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsub := configConvexHull_detTrajectory_antitone g h0 h1 z₀ (Nat.zero_le n)
  rw [detTrajectory_zero] at hsub
  have hmem : ∀ k : Fin N, detTrajectory g Δt z₀ n k ∈ K := by
    intro k
    apply hsub
    rw [configConvexHull_def]
    exact subset_convexHull ℝ (Set.range (detTrajectory g Δt z₀ n)) ⟨k, rfl⟩
  dsimp only
  rw [polarization_apply]
  have hsum_le : ∑ k : Fin N, ∑ m : Fin N,
      g (detTrajectory g Δt z₀ n k - detTrajectory g Δt z₀ n m) ≤
      (N : ℝ) ^ 2 * g (x₀ - y₀) := by
    calc
      ∑ k : Fin N, ∑ m : Fin N,
          g (detTrajectory g Δt z₀ n k - detTrajectory g Δt z₀ n m)
        ≤ ∑ _k : Fin N, ∑ _m : Fin N, g (x₀ - y₀) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
          exact hmax (Set.mk_mem_prod (hmem k) (hmem m))
      _ = (N : ℝ) ^ 2 * g (x₀ - y₀) := by
          simp [sq, mul_assoc]
  calc
    (1 / (N : ℝ) ^ 2) * ∑ k : Fin N, ∑ m : Fin N,
        g (detTrajectory g Δt z₀ n k - detTrajectory g Δt z₀ n m)
      ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * g (x₀ - y₀)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = g (x₀ - y₀) := by field_simp

/-- Theorem 1 (Part 1): For a differentiable convex even potential `g` and `0 < \Delta t < 1`,
the polarization `L(\bar{z}(n \Delta t))` converges as `n \to \infty` and each directional
increment `\theta[k, n \Delta t] \cdot (z_{l(k)}(n \Delta t) - z_k(n \Delta t))` tends to `0`. -/
theorem tendsto_polarization_detTrajectory {N D : ℕ} [NeZero N]
    {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (heven : ∀ w, g (-w) = g w) (hg : Differentiable ℝ g)
    {Δt : ℝ} (h0 : 0 < Δt) (h1 : Δt < 1) (z₀ : Config N D) :
    (∃ L_lim, Tendsto (fun n ↦ polarization g (detTrajectory g Δt z₀ n)) atTop (nhds L_lim)) ∧
      ∀ k : Fin N, Tendsto (fun n ↦
        inner ℝ (thetaVec g (detTrajectory g Δt z₀ n) k)
          (detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) k) -
            detTrajectory g Δt z₀ n k)) atTop (nhds 0) := by
  have hmono := polarization_detTrajectory_monotone hconv heven hg h0.le z₀
  have hbdd := polarization_detTrajectory_bddAbove hg h0.le h1.le z₀
  have hlim : Tendsto (fun n ↦ polarization g (detTrajectory g Δt z₀ n)) atTop
      (nhds (⨆ n, polarization g (detTrajectory g Δt z₀ n))) :=
    tendsto_atTop_ciSup hmono hbdd
  refine ⟨⟨_, hlim⟩, fun k ↦ ?_⟩
  let u : ℕ → ℝ := fun n ↦ polarization g (detTrajectory g Δt z₀ n)
  let a : ℕ → Fin N → ℝ := fun n j ↦
    inner ℝ (thetaVec g (detTrajectory g Δt z₀ n) j)
      (detTrajectory g Δt z₀ n (friendVCH g (detTrajectory g Δt z₀ n) j) -
        detTrajectory g Δt z₀ n j)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc_pos : 0 < 2 * Δt / (N : ℝ) := by positivity
  have hlim_u : Tendsto u atTop (nhds (⨆ m, u m)) := hlim
  have hdiff_tendsto : Tendsto (fun n ↦ u (n + 1) - u n) atTop (nhds 0) := by
    have hshift : Tendsto (fun n ↦ u (n + 1)) atTop (nhds (⨆ m, u m)) :=
      hlim_u.comp (tendsto_add_atTop_nat 1)
    have hsub := hshift.sub hlim_u
    rw [sub_self] at hsub
    exact hsub
  have hprod_tendsto : Tendsto (fun n ↦ (2 * Δt / (N : ℝ)) * a n k) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_tendsto
      (fun n ↦ mul_nonneg hc_pos.le (inner_thetaVec_friendVCH_nonneg g _ k)) (fun n ↦ ?_)
    have hsingle : a n k ≤ ∑ j : Fin N, a n j :=
      Finset.single_le_sum (fun j _ ↦ inner_thetaVec_friendVCH_nonneg g _ j) (Finset.mem_univ k)
    have hstep := polarization_detStep_ge hconv heven hg (Δt := Δt) (detTrajectory g Δt z₀ n)
    rw [← detTrajectory_succ] at hstep
    exact le_trans (mul_le_mul_of_nonneg_left hsingle hc_pos.le) hstep
  have hmul := (tendsto_const_nhds (x := (2 * Δt / (N : ℝ))⁻¹)).mul hprod_tendsto
  convert hmul using 1
  · ext n
    dsimp [a]
    field_simp
  · simp

/-- For `Δt ≠ 0`, `V` is a fixed point of `detStep g Δt` iff every agent's leader `friendVCH g V k`
has the same position `V (friendVCH g V k) = V k`. -/
theorem detStep_eq_self_iff_val {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (V : Config N D) :
    detStep g Δt V = V ↔ ∀ k : Fin N, V (friendVCH g V k) = V k := by
  constructor
  · intro h k
    have hk := congr_fun h k
    rw [detStep_apply] at hk
    have hsub : Δt • (V (friendVCH g V k) - V k) = 0 := by
      have : (1 - Δt) • V k + Δt • V (friendVCH g V k) - V k =
          Δt • (V (friendVCH g V k) - V k) := by module
      rw [← this, hk, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact False.elim (hΔt h0)
    · exact sub_eq_zero.mp h0
  · intro h
    funext k
    rw [detStep_apply, h k]
    module

end

end Papers.arxiv_2312_14599
