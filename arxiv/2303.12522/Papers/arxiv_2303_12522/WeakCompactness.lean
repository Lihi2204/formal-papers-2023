module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.BanachAubinLions
public import PaperLib.Analysis.Variational.WeakStarCompactness
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2303_12522.UniformBounds

import PaperLib.Analysis.PDE.NeumannEvolution.Spectral
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.InnerProductSpace.GelfandTriple
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak-$^*$ and Aubin--Lions Compactness Extraction (`arXiv:2303.12522`)

This module builds the Hilbert-space isometric embedding of `Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2`
into `WithLp 2 (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 × Lp ℝ 2 (volume.restrict (Ioo a b)))`, proves
norm closure of continuous linear images of Hilbert closed balls together with continuous boundary
lifting from `a.e.` trajectories, and extracts a common nested subsequence along any uniformly
bounded sequence of half-Galerkin approximations (`IsApproxSolution1D`).

## Main declarations

* `Papers.«arxiv-2303.12522».H2Hilb`, `Papers.«arxiv-2303.12522».toH2Hilb`,
  `Papers.«arxiv-2303.12522».h2Range`, `Papers.«arxiv-2303.12522».h2Equiv`: isometric Hilbert
  realization of `W^{2,2}(a, b)`.
* `Papers.«arxiv-2303.12522».isClosed_clm_image_closedBall` and
  `Papers.«arxiv-2303.12522».exists_mem_closedBall_clm_eq_of_continuousOn_ae`: closedness of
  images of closed balls under continuous linear maps from Hilbert spaces and continuous-in-time
  lifting.
* `Papers.«arxiv-2303.12522».exists_weak_compactness_subseq_of_approx`: combined weak-$^*$,
  weak-$L^2$, and Aubin--Lions strong-$L^2$ subsequence extraction parameterized by an arbitrary
  Galerkin order sequence `ord : ℕ → ℕ`.

## Source correspondence

* `main.tex`:
  * Section 4.2, proof of Theorem 4.4 (`\label{weakex}`, `\label{strcon}`).

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

private lemma isFiniteMeasure_Ioo_wc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma norm_clm_one_wc (A : ℝ →L[ℝ] ℝ) : ‖A‖ = |A 1| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_)
    (by simpa only [Real.norm_eq_abs, norm_one, mul_one] using A.le_opNorm (1 : ℝ))
  have hx : A x = x • A 1 := by simpa only [smul_eq_mul, mul_one] using map_smul A x (1 : ℝ)
  rw [hx, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]

/-! ### Section 1: Hilbert Isometric Realization of `W^{2,2}(a, b)` -/

/-- Ambient Hilbert space `W^{1,2}(a, b) ×_2 L^2(a, b)` carrying `W^{2,2}(a, b)`
isometrically. -/
abbrev H2Hilb (a b : ℝ) : Type :=
  WithLp 2 (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 × Lp ℝ 2 (volume.restrict (Ioo a b)))

/-- Continuous linear evaluation `A ↦ A 1` identifying `TauCeti.IteratedGradient ℝ 1` with `ℝ`. -/
@[expose] def evalOneCLM : IteratedGradient ℝ 1 →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)

theorem evalOneCLM_apply (A : IteratedGradient ℝ 1) : evalOneCLM A = A 1 := rfl

lemma norm_evalOneCLM_compLp {a b : ℝ}
    (f : Lp (IteratedGradient ℝ 1) 2 (volume.restrict (Ioo a b))) :
    ‖evalOneCLM.compLp f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ((evalOneCLM.coeFn_compLp f).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, Real.norm_eq_abs]
  change |f x 1| ^ 2 = ‖f x‖ ^ 2
  rw [norm_clm_one_wc (f x)]

private lemma evalOneCLM_compLp_add {a b : ℝ}
    (f g : Lp (IteratedGradient ℝ 1) 2 (volume.restrict (Ioo a b))) :
    evalOneCLM.compLp (f + g) = evalOneCLM.compLp f + evalOneCLM.compLp g := by
  apply Lp.ext
  filter_upwards [evalOneCLM.coeFn_compLp' (f + g),
    Lp.coeFn_add (evalOneCLM.compLp f) (evalOneCLM.compLp g),
    evalOneCLM.coeFn_compLp' f, evalOneCLM.coeFn_compLp' g, Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]

private lemma evalOneCLM_compLp_smul {a b : ℝ} (r : ℝ)
    (f : Lp (IteratedGradient ℝ 1) 2 (volume.restrict (Ioo a b))) :
    evalOneCLM.compLp (r • f) = r • evalOneCLM.compLp f := by
  apply Lp.ext
  filter_upwards [evalOneCLM.coeFn_compLp' (r • f),
    Lp.coeFn_smul r (evalOneCLM.compLp f),
    evalOneCLM.coeFn_compLp' f, Lp.coeFn_smul r f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, map_smul]

/-- Isometric linear embedding of `W^{2,2}(a, b)` into the Hilbert space `H2Hilb a b`. -/
@[expose] def toH2Hilb (a b : ℝ) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 →ₗᵢ[ℝ] H2Hilb a b where
  toFun u := WithLp.toLp 2 (Wkp.firstOrder 1 u, evalOneCLM.compLp (Wkp.iteratedGradient 1 u))
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Prod.mk_add_mk]
    refine Prod.ext ?_ ?_
    · rw [← Wkp.firstOrderL_apply, map_add, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply]
    · have h1 : Wkp.iteratedGradient 1 (u + v) =
          Wkp.iteratedGradient 1 u + Wkp.iteratedGradient 1 v := by
        rw [← Wkp.iteratedGradientL_apply, map_add, Wkp.iteratedGradientL_apply,
          Wkp.iteratedGradientL_apply]
      dsimp only
      rw [h1, evalOneCLM_compLp_add]
  map_smul' r u := by
    apply WithLp.ofLp_injective 2
    rw [RingHom.id_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Prod.smul_mk]
    refine Prod.ext ?_ ?_
    · rw [← Wkp.firstOrderL_apply, map_smul, Wkp.firstOrderL_apply]
    · have h1 : Wkp.iteratedGradient 1 (r • u) = r • Wkp.iteratedGradient 1 u := by
        rw [← Wkp.iteratedGradientL_apply, map_smul, Wkp.iteratedGradientL_apply]
      dsimp only
      rw [h1, evalOneCLM_compLp_smul]
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖WithLp.toLp 2 (Wkp.firstOrder 1 u, evalOneCLM.compLp (Wkp.iteratedGradient 1 u))‖ ^ 2
      = ‖u‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖Wkp.firstOrder 1 u‖ ^ 2 + ‖evalOneCLM.compLp (Wkp.iteratedGradient 1 u)‖ ^ 2 = ‖u‖ ^ 2
    have hnorm1 : ‖Wkp.firstOrder 1 u‖ ^ 2 = ‖Wkp.lowerOrder 1 u‖ ^ 2 := by
      have hv : W1p.value (Wkp.firstOrder 1 u) = Wkp.lowerOrder 0 (Wkp.lowerOrder 1 u) := by
        rw [Wkp.value_firstOrder, Wkp.lowerOrder_zero (Wkp.lowerOrder 1 u),
          Wkp.value_lowerOrder_one u]
      have hg : W1p.gradient (Wkp.firstOrder 1 u) =
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
        rw [Wkp.firstOrder_one, Wkp.iteratedGradient_zero]
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
        Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 u),
        hv, hg]
    rw [hnorm1, norm_evalOneCLM_compLp,
      ← Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u]

lemma toH2Hilb_apply (a b : ℝ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    toH2Hilb a b u =
      WithLp.toLp 2 (Wkp.firstOrder 1 u, evalOneCLM.compLp (Wkp.iteratedGradient 1 u)) :=
  rfl

/-- Closed Hilbert subspace of `H2Hilb a b` formed by the isometric image of `W^{2,2}(a, b)`. -/
@[expose] def h2Range (a b : ℝ) : Submodule ℝ (H2Hilb a b) :=
  LinearMap.range (toH2Hilb a b).toLinearMap

lemma isClosed_h2Range (a b : ℝ) : IsClosed (h2Range a b : Set (H2Hilb a b)) := by
  refine isSeqClosed_iff_isClosed.mp fun y y₀ hy hy_lim ↦ ?_
  choose x hx using hy
  have hyx : ∀ n, toH2Hilb a b (x n) = y n := hx
  have hcauchy_y : CauchySeq y := hy_lim.cauchySeq
  have hcauchy_x : CauchySeq x := by
    rw [Metric.cauchySeq_iff] at hcauchy_y ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_y ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← (toH2Hilb a b).norm_map (x m - x n), map_sub, hyx m, hyx n, ← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy_x
  have hlim : Tendsto y atTop (𝓝 (toH2Hilb a b x₀)) :=
    ((toH2Hilb a b).continuous.continuousAt.tendsto.comp hx₀).congr fun n ↦ hx n
  rw [tendsto_nhds_unique hy_lim hlim]
  exact ⟨x₀, rfl⟩

/-- Linear isometric equivalence between `W^{2,2}(a, b)` and the Hilbert space `h2Range a b`. -/
@[expose] def h2Equiv (a b : ℝ) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 ≃ₗᵢ[ℝ] h2Range a b where
  __ := LinearEquiv.ofInjective (toH2Hilb a b).toLinearMap (toH2Hilb a b).injective
  norm_map' u := (toH2Hilb a b).norm_map u

lemma coe_h2Equiv_apply (a b : ℝ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ((h2Equiv a b u : h2Range a b) : H2Hilb a b) = toH2Hilb a b u :=
  rfl

lemma toH2Hilb_h2Equiv_symm (a b : ℝ) (z : h2Range a b) :
    toH2Hilb a b ((h2Equiv a b).symm z) = (z : H2Hilb a b) :=
  congrArg Subtype.val ((h2Equiv a b).apply_symm_apply z)

lemma inner_h2Range_eq_orthogonalProjectionOnto (a b : ℝ)
    [(h2Range a b).HasOrthogonalProjection] (z : h2Range a b) (w : H2Hilb a b) :
    ⟪(z : H2Hilb a b), w⟫_ℝ = ⟪z, (h2Range a b).orthogonalProjectionOnto w⟫_ℝ := by
  have horth : ⟪(z : H2Hilb a b), w - (h2Range a b).starProjection w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero w (z : H2Hilb a b) z.2
  have hsub := sub_add_cancel w ((h2Range a b).starProjection w)
  calc ⟪(z : H2Hilb a b), w⟫_ℝ
      = ⟪(z : H2Hilb a b), (w - (h2Range a b).starProjection w) +
          (h2Range a b).starProjection w⟫_ℝ := by rw [hsub]
    _ = ⟪(z : H2Hilb a b), w - (h2Range a b).starProjection w⟫_ℝ +
          ⟪(z : H2Hilb a b), (h2Range a b).starProjection w⟫_ℝ := inner_add_right _ _ _
    _ = ⟪z, (h2Range a b).orthogonalProjectionOnto w⟫_ℝ := by
          rw [horth, zero_add]; rfl

/-! ### Section 2: Norm Closure of Ball Images and Continuous Lifting -/

/-- The image `ι '' closedBall 0 C` of any closed ball in a real Hilbert space under a
continuous linear map `ι : V →L[ℝ] H` into a real inner product space is norm-closed in `H`. -/
theorem isClosed_clm_image_closedBall {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (C : ℝ) :
    IsClosed (ι '' Metric.closedBall (0 : V) C) := by
  refine isSeqClosed_iff_isClosed.mp fun y y₀ hy hy_lim ↦ ?_
  choose x hx_mem hx_eq using hy
  have hx_bdd : ∀ n, ‖x n‖ ≤ C := fun n ↦ mem_closedBall_zero_iff.mp (hx_mem n)
  obtain ⟨x₀, hx₀_bdd, φ, hφ, hweak⟩ := exists_subseq_tendsto_toWeakSpace_of_bounded hx_bdd
  have heq : ι x₀ = y₀ := by
    have heval : ∀ f : StrongDual ℝ H, f (ι x₀) = f y₀ := fun f ↦ by
      have h1 : Tendsto (fun k ↦ (f.comp ι) (x (φ k))) atTop (𝓝 ((f.comp ι) x₀)) :=
        tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak (f.comp ι)
      have h2 : Tendsto (fun k ↦ f (y (φ k))) atTop (𝓝 (f y₀)) :=
        (f.continuous.continuousAt.tendsto.comp hy_lim).comp hφ.tendsto_atTop
      have h1' : Tendsto (fun k ↦ f (y (φ k))) atTop (𝓝 (f (ι x₀))) :=
        h1.congr fun k ↦ by simp only [ContinuousLinearMap.comp_apply, hx_eq]
      exact tendsto_nhds_unique h1' h2
    have hself := heval (innerSL ℝ (ι x₀ - y₀))
    rw [innerSL_apply_apply, innerSL_apply_apply, ← sub_eq_zero, ← inner_sub_right,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself
    exact hself
  exact ⟨x₀, mem_closedBall_zero_iff.mpr hx₀_bdd, heq⟩

/-- If `w : ℝ → H` is continuous on `[0, T]` (`0 < T`) and belongs to a closed set `S`
almost everywhere on `(0, T)`, then `w t ∈ S` for every `t ∈ [0, T]`. -/
theorem continuousOn_mem_closed_of_ae_mem {H : Type*} [TopologicalSpace H]
    {T : ℝ} (hT : 0 < T) {S : Set H} (hS : IsClosed S) {w : ℝ → H}
    (hw : ContinuousOn w (Icc 0 T))
    (hae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), w t ∈ S) :
    ∀ t ∈ Icc 0 T, w t ∈ S := by
  intro t ht
  have hex_seq : ∀ m : ℕ, ∃ s ∈ Ioo 0 T, |s - t| < (1 : ℝ) / ((m : ℝ) + 1) ∧ w s ∈ S := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let a' : ℝ := max 0 (t - ε)
    let b' : ℝ := min T (t + ε)
    have ha'_lt : a' < b' := by
      dsimp only [a', b']
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨hT, by linarith [ht.1]⟩, ⟨by linarith [ht.2], by linarith⟩⟩
    have hsub : Ioo a' b' ⊆ Ioo 0 T := fun s hs ↦
      ⟨lt_of_le_of_lt (le_max_left 0 (t - ε)) hs.1,
        lt_of_lt_of_le hs.2 (min_le_left T (t + ε))⟩
    have hae' : volume {s | s ∈ Ioo 0 T ∧ w s ∉ S} = 0 := by
      have hae0 := (ae_restrict_iff' measurableSet_Ioo).mp hae
      rw [ae_iff] at hae0
      simpa only [not_imp] using hae0
    have hnull : volume (Ioo a' b' ∩ {s ∈ Ioo 0 T | w s ∉ S}) = 0 :=
      measure_mono_null Set.inter_subset_right hae'
    have hpos : 0 < volume (Ioo a' b') := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha'_lt)
    have hne : (Ioo a' b' ∩ {s ∈ Ioo 0 T | w s ∈ S}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hinc : Ioo a' b' ⊆ Ioo a' b' ∩ {s ∈ Ioo 0 T | w s ∉ S} := fun s hs ↦ by
        refine ⟨hs, hsub hs, fun hmem ↦ ?_⟩
        exact Set.eq_empty_iff_forall_notMem.mp hempty s ⟨hs, hsub hs, hmem⟩
      exact hpos.ne' (le_antisymm ((measure_mono hinc).trans hnull.le) bot_le)
    rcases hne with ⟨s, hsab, hs0T, hsS⟩
    refine ⟨s, hs0T, abs_sub_lt_iff.mpr ⟨?_, ?_⟩, hsS⟩
    · have h1 := lt_of_lt_of_le hsab.2 (min_le_right T (t + ε))
      linarith
    · have h2 := lt_of_le_of_lt (le_max_right 0 (t - ε)) hsab.1
      linarith
  choose s hs0T hsdist hsS using hex_seq
  have hs_lim : Tendsto s atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq]
    have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
      gcongr
    exact (hsdist m).trans_le hle |>.trans hM
  have hs_within : Tendsto s atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
      (Eventually.of_forall fun m ↦ Ioo_subset_Icc_self (hs0T m))
  exact hS.mem_of_tendsto ((hw t ht).tendsto.comp hs_within) (Eventually.of_forall hsS)

/-- If `w : ℝ → H` is continuous on `[0, T]` (`0 < T`) and agrees a.e. on `(0, T)` with `ι ∘ u`
for a bounded trajectory `‖u t‖ ≤ C` in a real Hilbert space `V`, then every `w t` (`t ∈ [0, T]`)
lifts to `v : V` with `‖v‖ ≤ C` and `ι v = w t`. -/
theorem exists_mem_closedBall_clm_eq_of_continuousOn_ae {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T C : ℝ} (hT : 0 < T) (ι : V →L[ℝ] H) {w : ℝ → H} (hw : ContinuousOn w (Icc 0 T))
    {u : ℝ → V} (hu_bdd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u t‖ ≤ C)
    (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w) :
    ∀ t ∈ Icc 0 T, ∃ v : V, ‖v‖ ≤ C ∧ ι v = w t := by
  have hae_mem : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      w t ∈ ι '' Metric.closedBall (0 : V) C := by
    filter_upwards [hu_bdd, hae] with t htb hte
    exact ⟨u t, mem_closedBall_zero_iff.mpr htb, hte⟩
  have hmem := continuousOn_mem_closed_of_ae_mem hT (isClosed_clm_image_closedBall ι C) hw hae_mem
  intro t ht
  obtain ⟨v, hv_mem, hv_eq⟩ := hmem t ht
  exact ⟨v, mem_closedBall_zero_iff.mp hv_mem, hv_eq⟩

/-! ### Section 3: Nested Weak-$^*$, Weak-$L^2$, and Aubin--Lions Subsequence Extraction -/

private lemma continuous_intervalSineGalerkinWkpTwo {a b : ℝ} (hab : a < b) {n : ℕ}
    {c : ℝ → Fin n → ℝ} (hc : Continuous c) :
    Continuous (fun t ↦ intervalSineGalerkinWkpTwo hab (c t)) := by
  simp_rw [intervalSineGalerkinWkpTwo_def]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    ((continuous_apply k).comp hc).smul continuous_const

private lemma continuous_intervalSineGalerkinW1p0 {a b : ℝ} (hab : a < b) {n : ℕ}
    {c : ℝ → Fin n → ℝ} (hc : Continuous c) :
    Continuous (fun t ↦ intervalSineGalerkinW1p0 hab (c t)) := by
  simp_rw [intervalSineGalerkinW1p0_def]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    ((continuous_apply k).comp hc).smul continuous_const

private lemma continuous_galerkin_vel {n : ℕ} {c : ℝ → Fin n → ℝ} (hc : ContDiff ℝ 2 c) :
    Continuous (fun t (k : Fin n) ↦ deriv (fun s ↦ c s k) t) :=
  continuous_pi fun k ↦ (coeff_contDiff_deriv hc k).continuous

private lemma continuous_galerkin_acc {n : ℕ} {c : ℝ → Fin n → ℝ} (hc : ContDiff ℝ 2 c) :
    Continuous (fun t (k : Fin n) ↦ iteratedDeriv 2 (fun s ↦ c s k) t) :=
  continuous_pi fun k ↦ (contDiff_pi.mp hc k).continuous_iteratedDeriv 2 (by norm_num)

private lemma memLp_two_Ioo_of_ae_norm_le {E : Type*} [NormedAddCommGroup E]
    {T C : ℝ} {f : ℝ → E}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ C) :
    MemLp f 2 (volume.restrict (Ioo 0 T)) :=
  have := isFiniteMeasure_Ioo_wc 0 T
  MemLp.of_bound hf_meas C hf_bdd

private lemma norm_toLp_le_mul_sqrt {E : Type*} [NormedAddCommGroup E]
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) {f : ℝ → E}
    (hf_mem : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ C) :
    ‖hf_mem.toLp f‖ ≤ Real.sqrt T * C := by
  have := isFiniteMeasure_Ioo_wc 0 T
  have hsq : ‖hf_mem.toLp f‖ ^ 2 ≤ (Real.sqrt T * C) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt hT.le]
    have hi_le : ∫ t in Ioo 0 T, ‖(hf_mem.toLp f : ℝ → E) t‖ ^ 2 ≤ ∫ _t in Ioo 0 T, C ^ 2 := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        (integrableOn_const (by simp)) ?_
      filter_upwards [hf_mem.coeFn_toLp, hf_bdd] with t ht hb
      rw [ht]
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    rwa [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT.le] at hi_le
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hC)

private lemma norm_toLp_le_of_integral_sq {E : Type*} [NormedAddCommGroup E]
    {T C : ℝ} (hC : 0 ≤ C) {f : ℝ → E}
    (hf_mem : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hint : ∫ s in Ioo 0 T, ‖f s‖ ^ 2 ≤ C ^ 2) :
    ‖hf_mem.toLp f‖ ≤ C := by
  have hsq : ‖hf_mem.toLp f‖ ^ 2 ≤ C ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hint
    filter_upwards [hf_mem.coeFn_toLp] with s hs
    rw [hs]
  exact le_of_sq_le_sq hsq hC

private lemma eq_compLp_of_weak_of_compLp {α X₀ X₁ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X₀] [InnerProductSpace ℝ X₀]
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁]
    {ι : X₀ →L[ℝ] X₁} {g : ℕ → Lp X₀ 2 μ} {g₀ : Lp X₀ 2 μ} {z : Lp X₁ 2 μ}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp X₀ 2 μ) (g k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp X₀ 2 μ) g₀)))
    (hstrong : Tendsto (fun k ↦ ι.compLp (g k)) atTop (𝓝 z)) :
    z = ι.compLp g₀ := by
  let Cι : Lp X₀ 2 μ →L[ℝ] Lp X₁ 2 μ := ι.compLpL 2 μ
  have hw1 : Tendsto (fun k ↦ toWeakSpace ℝ (Lp X₁ 2 μ) (Cι (g k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp X₁ 2 μ) (Cι g₀))) := by
    rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    simpa only [ContinuousLinearMap.comp_apply] using
      tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak (f.comp Cι)
  have hw2 : Tendsto (fun k ↦ toWeakSpace ℝ (Lp X₁ 2 μ) (Cι (g k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp X₁ 2 μ) z)) :=
    (toWeakSpaceCLM ℝ (Lp X₁ 2 μ)).continuous.continuousAt.tendsto.comp hstrong
  exact (toWeakSpace ℝ (Lp X₁ 2 μ)).injective (tendsto_nhds_unique hw2 hw1)

private lemma integral_norm_sq_compLp_sub_wc {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (u v : Lp X 2 μ) {f g : α → X}
    (hf : (u : α → X) =ᵐ[μ] f) (hg : (v : α → X) =ᵐ[μ] g) :
    ‖L.compLp u - L.compLp v‖ ^ 2 = ∫ t, ‖L (f t) - L (g t)‖ ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  have h1 : (L.compLp u : α → Y) =ᵐ[μ] fun t ↦ L (f t) :=
    (L.coeFn_compLp' u).trans (hf.mono fun t ht ↦ by dsimp only; rw [ht])
  have h2 : (L.compLp v : α → Y) =ᵐ[μ] fun t ↦ L (g t) :=
    (L.coeFn_compLp' v).trans (hg.mono fun t ht ↦ by dsimp only; rw [ht])
  filter_upwards [Lp.coeFn_sub (L.compLp u) (L.compLp v), h1, h2] with t hsub ha hb
  rw [hsub, Pi.sub_apply, ha, hb]

private lemma extract_theta_compactness_subseq {a b T C : ℝ} (hab : a < b) (hT : 0 < T)
    (hC_nn : 0 ≤ C) {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (θ_seq : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θt_seq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hcont : ∀ m, ContinuousOn (θ_seq m) (Icc 0 T))
    (ht_mem : ∀ m, MemLp (θt_seq m) 2 (volume.restrict (Ioo 0 T)))
    (hftc : ∀ m, ∀ t ∈ Icc 0 T,
      W1p.value (θ_seq m t) = W1p.value θ₀ + ∫ s in (0 : ℝ)..t, θt_seq m s)
    (hθ_bd : ∀ m, ∀ t ∈ Icc 0 T, ‖θ_seq m t‖ ≤ C)
    (hθt_bd : ∀ m, ∫ s in Ioo 0 T, ‖θt_seq m s‖ ^ 2 ≤ C ^ 2) :
    ∃ (φ : ℕ → ℕ)
      (θ_raw : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
      StrictMono φ ∧
      (AEStronglyMeasurable θ_raw (volume.restrict (Ioo 0 T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖θ_raw t‖ ≤ C) ∧
      (MemLp θ_t 2 (volume.restrict (Ioo 0 T)) ∧
        ∫ s in Ioo 0 T, ‖θ_t s‖ ^ 2 ≤ C ^ 2) ∧
      (∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
        Integrable ψ (volume.restrict (Ioo 0 T)) →
        Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_seq (φ k) t, ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo 0 T, ⟪θ_raw t, ψ t⟫_ℝ))) ∧
      (∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
        MemLp ψ 2 (volume.restrict (Ioo 0 T)) →
        Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θt_seq (φ k) t, ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo 0 T, ⟪θ_t t, ψ t⟫_ℝ))) ∧
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ‖W1p.value (θ_seq (φ k) t) - W1p.value (θ_raw t)‖ ^ 2) atTop (𝓝 0) := by
  have := isFiniteMeasure_Ioo_wc a b
  have := isFiniteMeasure_Ioo_wc 0 T
  have := secondCountableTopologyEither_of_left ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
  have hth_meas : ∀ m, AEStronglyMeasurable (θ_seq m) (volume.restrict (Ioo 0 T)) := fun m ↦
    ((hcont m).aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self
  have hth_bdd : ∀ m, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖θ_seq m t‖ ≤ C := fun m ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hθ_bd m t (Ioo_subset_Icc_self ht)
  obtain ⟨θ_raw, hθ_raw_meas, hθ_raw_bdd, φ₁, hφ₁, ⟨hθ_mem, hθ_raw_mem, hθ_weak⟩, hθ_ws⟩ :=
    exists_subseq_weakStar_of_ae_norm_le hth_meas hth_bdd
  let ι₁ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.valueL
  have hι₁ : IsCompactOperator ι₁ :=
    TauCeti.W1p.isCompactOperator_valueL_interval (by simp) hab
  let ι₂ : Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ]
      StrongDual ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
    ι₁.gelfandDual
  have hι₂ : Function.Injective ι₂ :=
    ι₁.gelfandDual_injective (TauCeti.PDE.denseRange_valueL_two ⟨Ioo a b, isOpen_Ioo⟩)
  let u_aubin : ℕ → Lp (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) 2 (volume.restrict (Ioo 0 T)) :=
    fun k ↦ (hθ_mem (φ₁ k)).toLp (θ_seq (φ₁ k))
  let v_aubin : ℕ → Lp (StrongDual ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) 2
      (volume.restrict (Ioo 0 T)) :=
    fun k ↦ ι₂.compLp ((ht_mem (φ₁ k)).toLp (θt_seq (φ₁ k)))
  have hu_aubin_bdd : ∀ k, ‖u_aubin k‖ ≤ Real.sqrt T * C := fun k ↦
    norm_toLp_le_mul_sqrt hT hC_nn (hθ_mem (φ₁ k)) (hth_bdd (φ₁ k))
  have hv_aubin_bdd : ∀ k, ‖v_aubin k‖ ≤ ‖ι₂‖ * C := fun k ↦ by
    have hnorm1 : ‖v_aubin k‖ ≤ ‖ι₂‖ * ‖(ht_mem (φ₁ k)).toLp (θt_seq (φ₁ k))‖ :=
      ι₂.norm_compLp_le _
    have hnorm2 : ‖(ht_mem (φ₁ k)).toLp (θt_seq (φ₁ k))‖ ≤ C :=
      norm_toLp_le_of_integral_sq hC_nn (ht_mem (φ₁ k)) (hθt_bd (φ₁ k))
    exact hnorm1.trans (mul_le_mul_of_nonneg_left hnorm2 (norm_nonneg ι₂))
  have hanti : ∀ k, ∃ c₀ : StrongDual ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      (fun t ↦ ι₂ (ι₁ (u_aubin k t))) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ c₀ + ∫ s in (0 : ℝ)..t, v_aubin k s := fun k ↦ by
    refine ⟨ι₂ (W1p.value θ₀), ?_⟩
    have hcoe_u := (hθ_mem (φ₁ k)).coeFn_toLp
    have hcoe_v : (v_aubin k : ℝ → StrongDual ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
        =ᵐ[volume.restrict (Ioo 0 T)] fun s ↦ ι₂ (θt_seq (φ₁ k) s) :=
      (ι₂.coeFn_compLp' ((ht_mem (φ₁ k)).toLp (θt_seq (φ₁ k)))).trans
        (((ht_mem (φ₁ k)).coeFn_toLp).fun_comp ι₂)
    filter_upwards [hcoe_u, ae_restrict_mem measurableSet_Ioo] with t htu htI
    dsimp only [u_aubin] at htu ⊢
    rw [htu]
    have hftc_k := hftc (φ₁ k) t (Ioo_subset_Icc_self htI)
    have hval_eq : ι₁ (θ_seq (φ₁ k) t) = W1p.value (θ_seq (φ₁ k) t) := W1p.valueL_apply _
    rw [hval_eq, hftc_k, map_add]
    congr 1
    have hi_nt : IntervalIntegrable (θt_seq (φ₁ k)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le htI.1.le).mpr
        (((ht_mem (φ₁ k)).integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right htI.2.le) le_rfl))
    have hcomm := ι₂.intervalIntegral_comp_comm hi_nt
    have hint_ae : ∫ s in (0 : ℝ)..t, ι₂ (θt_seq (φ₁ k) s) = ∫ s in (0 : ℝ)..t, v_aubin k s := by
      rw [intervalIntegral.integral_of_le htI.1.le, intervalIntegral.integral_of_le htI.1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae
        ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htI.2.le) hcoe_v).mono
          fun s hs ↦ hs.symm)
    exact hcomm.symm.trans hint_ae
  obtain ⟨φ₂, θ_L2_lim, hφ₂, hθ_L2_lim⟩ :=
    exists_subseq_tendsto_compLp_of_ae_add_intervalIntegral (by simp) (by norm_num) hι₁ hι₂ hT
      hu_aubin_bdd hv_aubin_bdd hanti
  have hθ_L2_eq : θ_L2_lim = ι₁.compLp (hθ_raw_mem.toLp θ_raw) :=
    eq_compLp_of_weak_of_compLp (hθ_weak.comp hφ₂.tendsto_atTop) hθ_L2_lim
  let ψ₂ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ₂ : StrictMono ψ₂ := hφ₁.comp hφ₂
  let tht_lp : ℕ → Lp (Lp ℝ 2 (volume.restrict (Ioo a b))) 2 (volume.restrict (Ioo 0 T)) :=
    fun m ↦ (ht_mem (ψ₂ m)).toLp (θt_seq (ψ₂ m))
  have htht_bdd : ∀ m, ‖tht_lp m‖ ≤ C := fun m ↦
    norm_toLp_le_of_integral_sq hC_nn (ht_mem (ψ₂ m)) (hθt_bd (ψ₂ m))
  obtain ⟨θ_t_lp, hθ_t_lp_bdd, φ₃, hφ₃, hθ_t_weak⟩ :=
    exists_subseq_tendsto_toWeakSpace_of_bounded htht_bdd
  let θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := θ_t_lp
  have hθ_t_mem : MemLp θ_t 2 (volume.restrict (Ioo 0 T)) := Lp.memLp θ_t_lp
  have hθ_t_int : ∫ s in Ioo 0 T, ‖θ_t s‖ ^ 2 ≤ C ^ 2 := by
    rw [Lp.integral_norm_sq_eq_norm_sq θ_t_lp]
    exact pow_le_pow_left₀ (norm_nonneg _) hθ_t_lp_bdd 2
  refine ⟨ψ₂ ∘ φ₃, θ_raw, θ_t, hψ₂.comp hφ₃, ⟨hθ_raw_meas, hθ_raw_bdd⟩,
    ⟨hθ_t_mem, hθ_t_int⟩, ?_, ?_, ?_⟩
  · intro ψ hψ
    exact (hθ_ws ψ hψ).comp (hφ₂.comp hφ₃).tendsto_atTop
  · intro ψ hψ
    let g := hψ.toLp ψ
    have heval := tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hθ_t_weak (innerSL ℝ g)
    refine heval.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq (congrArg 𝓝 ?_)
    · rw [innerSL_apply_apply, real_inner_comm, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(ht_mem (ψ₂ (φ₃ k))).coeFn_toLp, hψ.coeFn_toLp] with t h1 h2
      dsimp only [tht_lp]
      rw [h1, h2]
      rfl
    · rw [innerSL_apply_apply, real_inner_comm, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ.coeFn_toLp] with t h2
      dsimp only [θ_t]
      rw [h2]
  · have hnorm_zero : Tendsto (fun k ↦ ‖ι₁.compLp (u_aubin (φ₂ (φ₃ k))) - θ_L2_lim‖ ^ 2)
        atTop (𝓝 0) := by
      have hsub := ((tendsto_iff_norm_sub_tendsto_zero.mp hθ_L2_lim).pow 2).comp hφ₃.tendsto_atTop
      simpa only [Function.comp_def, zero_pow two_ne_zero] using hsub
    refine hnorm_zero.congr fun k ↦ ?_
    rw [hθ_L2_eq]
    refine (integral_norm_sq_compLp_sub_wc ι₁ (u_aubin (φ₂ (φ₃ k)))
      (hθ_raw_mem.toLp θ_raw) (hθ_mem (ψ₂ (φ₃ k))).coeFn_toLp hθ_raw_mem.coeFn_toLp).trans ?_
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [ι₁]
    rw [W1p.valueL_apply, W1p.valueL_apply]
    rfl

private lemma extract_u2_weakStar {a b T C : ℝ}
    (u_seq : ℕ → ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hmeas : ∀ n, AEStronglyMeasurable (u_seq n) (volume.restrict (Ioo 0 T)))
    (hbdd : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_seq n t‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (u_raw : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2),
      StrictMono φ ∧
      AEStronglyMeasurable u_raw (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_raw t‖ ≤ C) ∧
      (∀ ψ : ℝ → H2Hilb a b, Integrable ψ (volume.restrict (Ioo 0 T)) →
        Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪toH2Hilb a b (u_seq (φ k) t), ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo 0 T, ⟪toH2Hilb a b (u_raw t), ψ t⟫_ℝ))) := by
  have := isFiniteMeasure_Ioo_wc 0 T
  have : CompleteSpace (h2Range a b) := (isClosed_h2Range a b).completeSpace_coe
  have : (h2Range a b).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (h2Range a b)
  have := secondCountableTopologyEither_of_left ℝ (h2Range a b)
  let z_seq : ℕ → ℝ → h2Range a b := fun n t ↦ h2Equiv a b (u_seq n t)
  have hz_meas : ∀ n, AEStronglyMeasurable (z_seq n) (volume.restrict (Ioo 0 T)) := fun n ↦
    (h2Equiv a b).continuous.comp_aestronglyMeasurable (hmeas n)
  have hz_bdd : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖z_seq n t‖ ≤ C := fun n ↦
    (hbdd n).mono fun t ht ↦ by
      simpa only [z_seq, (h2Equiv a b).norm_map] using ht
  obtain ⟨z_lim, hz_lim_meas, hz_lim_bdd, φ, hφ, -, hz_ws⟩ :=
    exists_subseq_weakStar_of_ae_norm_le hz_meas hz_bdd
  let u_raw : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := fun t ↦ (h2Equiv a b).symm (z_lim t)
  refine ⟨φ, u_raw, hφ, (h2Equiv a b).symm.continuous.comp_aestronglyMeasurable hz_lim_meas,
    hz_lim_bdd.mono fun t ht ↦ by
      simpa only [u_raw, (h2Equiv a b).symm.norm_map] using ht, fun ψ hψ ↦ ?_⟩
  let ψK : ℝ → h2Range a b := fun t ↦ (h2Range a b).orthogonalProjectionOnto (ψ t)
  have hψK_int : Integrable ψK (volume.restrict (Ioo 0 T)) :=
    (h2Range a b).orthogonalProjectionOnto.integrable_comp hψ
  refine (hz_ws ψK hψK_int).congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq (congrArg 𝓝 ?_)
  · refine integral_congr_ae (.of_forall fun t ↦ ?_)
    exact (inner_h2Range_eq_orthogonalProjectionOnto a b (z_seq (φ k) t) (ψ t)).symm
  · refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [u_raw, ψK]
    rw [toH2Hilb_h2Equiv_symm a b (z_lim t)]
    exact (inner_h2Range_eq_orthogonalProjectionOnto a b (z_lim t) (ψ t)).symm

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma extract_ut_weakStar {a b T C : ℝ}
    (ut_seq : ℕ → ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hmeas : ∀ n, AEStronglyMeasurable (ut_seq n) (volume.restrict (Ioo 0 T)))
    (hbdd : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖ut_seq n t‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (u_t_raw : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      StrictMono φ ∧
      AEStronglyMeasurable u_t_raw (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_t_raw t‖ ≤ C) ∧
      (∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
        Integrable ψ (volume.restrict (Ioo 0 T)) →
        Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪(ut_seq (φ k) t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo 0 T, ⟪(u_t_raw t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ))) := by
  have := isFiniteMeasure_Ioo_wc 0 T
  obtain ⟨u_t_raw, hu_t_meas, hu_t_bdd, φ, hφ, -, hut_ws⟩ :=
    exists_subseq_weakStar_of_ae_norm_le hmeas hbdd
  refine ⟨φ, u_t_raw, hφ, hu_t_meas, hu_t_bdd, fun ψ hψ ↦ ?_⟩
  let ι₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).subtypeL
  let ψ₀ : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun t ↦ ι₀.adjoint (ψ t)
  have hψ₀_int : Integrable ψ₀ (volume.restrict (Ioo 0 T)) := ι₀.adjoint.integrable_comp hψ
  refine (hut_ws ψ₀ hψ₀_int).congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq (congrArg 𝓝 ?_)
  · refine integral_congr_ae (.of_forall fun t ↦ ?_)
    exact ContinuousLinearMap.adjoint_inner_right ι₀ (ut_seq (φ k) t) (ψ t)
  · refine integral_congr_ae (.of_forall fun t ↦ ?_)
    exact ContinuousLinearMap.adjoint_inner_right ι₀ (u_t_raw t) (ψ t)

/-- Combined weak-$^*$, weak-$L^2$, and Aubin--Lions compactness extraction for any sequence
of half-Galerkin approximations `(c n, θ_n n, θ_nt n)` with Galerkin orders `ord n` satisfying
a common uniform bound `C ≥ 0`. -/
theorem exists_weak_compactness_subseq_of_approx {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (ord : ℕ → ℕ)
    (c : ∀ n, ℝ → Fin (ord n) → ℝ)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (happrox : ∀ n, IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ (c n) (θ_n n) (θ_nt n))
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hbd : ∀ n,
      (∀ t ∈ Icc 0 T,
        ‖intervalSineGalerkinW1p0 hab (c n t)‖ ≤ C ∧
        ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c n s k) t)‖ ≤ C ∧
        ‖intervalSineGalerkinWkpTwo hab (c n t)‖ ≤ C ∧
        ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun k ↦ iteratedDeriv 2 (fun s ↦ c n s k) t))‖ ≤ C ∧
        ‖θ_n n t‖ ≤ C) ∧
      ∫ s in Ioo 0 T, ‖θ_nt n s‖ ^ 2 ≤ C ^ 2) :
    ∃ (φ : ℕ → ℕ)
      (u_raw : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
      (u_t_raw : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
      (θ_raw : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
      StrictMono φ ∧
      (AEStronglyMeasurable u_raw (volume.restrict (Ioo 0 T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_raw t‖ ≤ C) ∧
      (AEStronglyMeasurable u_t_raw (volume.restrict (Ioo 0 T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_t_raw t‖ ≤ C) ∧
      (AEStronglyMeasurable u_tt (volume.restrict (Ioo 0 T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_tt t‖ ≤ C) ∧
      (AEStronglyMeasurable θ_raw (volume.restrict (Ioo 0 T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖θ_raw t‖ ≤ C) ∧
      (MemLp θ_t 2 (volume.restrict (Ioo 0 T)) ∧
        ∫ s in Ioo 0 T, ‖θ_t s‖ ^ 2 ≤ C ^ 2) ∧
      (∀ ψ : ℝ → H2Hilb a b, Integrable ψ (volume.restrict (Ioo 0 T)) →
        Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪toH2Hilb a b (intervalSineGalerkinWkpTwo hab (c (φ k) t)), ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo 0 T, ⟪toH2Hilb a b (u_raw t), ψ t⟫_ℝ))) ∧
      (∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
        Integrable ψ (volume.restrict (Ioo 0 T)) →
        Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪(intervalSineGalerkinW1p0 hab
              (fun j ↦ deriv (fun s ↦ c (φ k) s j) t) :
            W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo 0 T,
            ⟪(u_t_raw t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ))) ∧
      (∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
        Integrable ψ (volume.restrict (Ioo 0 T)) →
        Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪W1p0.valueL (intervalSineGalerkinW1p0 hab
            (fun j ↦ iteratedDeriv 2 (fun s ↦ c (φ k) s j) t)), ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo 0 T, ⟪u_tt t, ψ t⟫_ℝ))) ∧
      (∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
        Integrable ψ (volume.restrict (Ioo 0 T)) →
        Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_n (φ k) t, ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo 0 T, ⟪θ_raw t, ψ t⟫_ℝ))) ∧
      (∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
        MemLp ψ 2 (volume.restrict (Ioo 0 T)) →
        Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_nt (φ k) t, ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo 0 T, ⟪θ_t t, ψ t⟫_ℝ))) ∧
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ‖W1p.value (θ_n (φ k) t) - W1p.value (θ_raw t)‖ ^ 2) atTop (𝓝 0) := by
  have := isFiniteMeasure_Ioo_wc 0 T
  have := secondCountableTopologyEither_of_left ℝ (W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
  have := secondCountableTopologyEither_of_left ℝ (Lp ℝ 2 (volume.restrict (Ioo a b)))
  let u2_seq : ℕ → ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := fun n t ↦
    intervalSineGalerkinWkpTwo hab (c n t)
  have hu2_meas : ∀ n, AEStronglyMeasurable (u2_seq n) (volume.restrict (Ioo 0 T)) := fun n ↦
    (continuous_intervalSineGalerkinWkpTwo hab (happrox n).1.continuous).aestronglyMeasurable
  have hu2_bdd : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u2_seq n t‖ ≤ C := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hbd n).1 t (Ioo_subset_Icc_self ht) |>.2.2.1
  obtain ⟨φ₁, u_raw, hφ₁, hu_raw_meas, hu_raw_bdd, hz_ws⟩ :=
    extract_u2_weakStar u2_seq hu2_meas hu2_bdd
  let ut_seq : ℕ → ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun k t ↦
    intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun s ↦ c (φ₁ k) s j) t)
  have hut_meas : ∀ k, AEStronglyMeasurable (ut_seq k) (volume.restrict (Ioo 0 T)) := fun k ↦
    (continuous_intervalSineGalerkinW1p0 hab
      (continuous_galerkin_vel (happrox (φ₁ k)).1)).aestronglyMeasurable
  have hut_bdd : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖ut_seq k t‖ ≤ C := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hbd (φ₁ k)).1 t (Ioo_subset_Icc_self ht) |>.2.1
  obtain ⟨φ₂, u_t_raw, hφ₂, hu_t_meas, hu_t_bdd, hut_ws⟩ :=
    extract_ut_weakStar ut_seq hut_meas hut_bdd
  let ψ₂ : ℕ → ℕ := φ₁ ∘ φ₂
  let utt_seq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun k t ↦
    W1p0.valueL (intervalSineGalerkinW1p0 hab (fun j ↦ iteratedDeriv 2 (fun s ↦ c (ψ₂ k) s j) t))
  have hutt_meas : ∀ k, AEStronglyMeasurable (utt_seq k) (volume.restrict (Ioo 0 T)) := fun k ↦
    ((W1p0.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).continuous.comp
      (continuous_intervalSineGalerkinW1p0 hab
        (continuous_galerkin_acc (happrox (ψ₂ k)).1))).aestronglyMeasurable
  have hutt_bdd : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖utt_seq k t‖ ≤ C := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hbd (ψ₂ k)).1 t (Ioo_subset_Icc_self ht) |>.2.2.2.1
  obtain ⟨u_tt, hu_tt_meas, hu_tt_bdd, φ₃, hφ₃, -, hutt_ws⟩ :=
    exists_subseq_weakStar_of_ae_norm_le hutt_meas hutt_bdd
  let ψ₃ : ℕ → ℕ := ψ₂ ∘ φ₃
  obtain ⟨φ₄, θ_raw, θ_t, hφ₄, hθ_raw_pair, hθ_t_pair, hθ_ws, hθt_ws, hθ_L2⟩ :=
    extract_theta_compactness_subseq hab hT hC_nn (fun k t ↦ θ_n (ψ₃ k) t) (fun k t ↦ θ_nt (ψ₃ k) t)
      (fun k ↦ (happrox (ψ₃ k)).2.2.2.1) (fun k ↦ (happrox (ψ₃ k)).2.2.2.2.2.1)
      (fun k ↦ (happrox (ψ₃ k)).2.2.2.2.2.2.1) (fun k t ht ↦ (hbd (ψ₃ k)).1 t ht |>.2.2.2.2)
      (fun k ↦ (hbd (ψ₃ k)).2)
  refine ⟨ψ₃ ∘ φ₄, u_raw, u_t_raw, u_tt, θ_raw, θ_t, (hφ₁.comp hφ₂).comp (hφ₃.comp hφ₄),
    ⟨hu_raw_meas, hu_raw_bdd⟩, ⟨hu_t_meas, hu_t_bdd⟩, ⟨hu_tt_meas, hu_tt_bdd⟩,
    hθ_raw_pair, hθ_t_pair, ?_, ?_, ?_, hθ_ws, hθt_ws, hθ_L2⟩
  · intro ψ hψ
    exact (hz_ws ψ hψ).comp (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop
  · intro ψ hψ
    exact (hut_ws ψ hψ).comp (hφ₃.comp hφ₄).tendsto_atTop
  · intro ψ hψ
    exact (hutt_ws ψ hψ).comp hφ₄.tendsto_atTop

end Papers.arxiv_2303_12522
