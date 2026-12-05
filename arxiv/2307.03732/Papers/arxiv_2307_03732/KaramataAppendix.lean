module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import PaperLib.Analysis.Asymptotics.KaramataInverse

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Appendix A Karamata Theory, Edge-Step Classes, Vertex Sums, and Squeeze

Formalizes the regular-variation and generalized-inverse results of Appendix A, the edge-step
parameter classes, left-clamped measurable extensions, concrete parameter witnesses across
$\gamma \in [0, 1)$, the expected vertex sum $F$ and its inverse $F^{-1}$ definitions and regular
variation, and the deterministic $2^{k^2}$ log-ratio subsequence squeeze from Alves, Ribeiro, and
Sanchis, *Clustering and Cliques in P.A random graphs with edge insertion* (`arXiv:2307.03732v1`).

## Main declarations

- `Papers.«arxiv-2307.03732».tendsto_rpow_mul_atTop_and_neg_nhds_zero`,
  `Papers.«arxiv-2307.03732».exists_pos_slowlyVarying_mul_rpow`,
  `Papers.«arxiv-2307.03732».tendsto_integral_rpow_mul_div`,
  `Papers.«arxiv-2307.03732».isSlowlyVarying_integral_div_and_tendsto_div_atTop`,
  `Papers.«arxiv-2307.03732».tendsto_setIntegral_Ioi_rpow_mul_div`,
  `Papers.«arxiv-2307.03732».generalizedInvGt`,
  `Papers.«arxiv-2307.03732».monotoneOn_generalizedInvGt`,
  `Papers.«arxiv-2307.03732».tendsto_generalizedInvGt_atTop`,
  `Papers.«arxiv-2307.03732».isAsymptoticInverseAtTop_generalizedInvGt`,
  `Papers.«arxiv-2307.03732».isRegularlyVarying_generalizedInvGt`: Appendix A Karamata theory.
- `Papers.«arxiv-2307.03732».IsEdgeStepFun`, `Papers.«arxiv-2307.03732».IsDecreasingEdgeStep`,
  `Papers.«arxiv-2307.03732».clampedEdgeStep`, `Papers.«arxiv-2307.03732».IsRVEdgeStep`,
  `Papers.«arxiv-2307.03732».isEdgeStepFun_const`,
  `Papers.«arxiv-2307.03732».isRVEdgeStep_shifted_rpow`,
  `Papers.«arxiv-2307.03732».isRVEdgeStep_inv_log`,
  `Papers.«arxiv-2307.03732».isRVEdgeStep_min_one_sqrt_div`: edge-step parameter classes and
  concrete witnesses.
- `Papers.«arxiv-2307.03732».expectedVertexSum`, `Papers.«arxiv-2307.03732».expectedVertexInvNat`,
  `Papers.«arxiv-2307.03732».expectedVertexInv`,
  `Papers.«arxiv-2307.03732».IsRVEdgeStep.isEquivalent_expectedVertexSum`,
  `Papers.«arxiv-2307.03732».IsRVEdgeStep.isRegularlyVarying_expectedVertexSum`,
  `Papers.«arxiv-2307.03732».tendsto_log_div_log_of_subseq_two_pow_sq`: expected vertex sum $F$,
  asymptotic equivalence and regular variation, and the $2^{k^2}$ log-ratio subsequence squeeze.

## Source correspondence

Corresponds to `{appendix,main,triangles,proof_thm_2_3}.tex`
(`arXiv:2307.03732v1`):
- `\label{prop:svsmall}`, `\label{thm:repthm}`, `\label{prop:factorout}`, `\label{prop:sumsv}`,
  `\label{prop:sumfinite}`, `\label{thm:inverse}`: Karamata regular variation and generalized
  inverse theorems.
- `\label{def:rv}`: `IsEdgeStepFun`, `IsDecreasingEdgeStep`, `IsRVEdgeStep`, and witnesses.
- `\label{eq:Finvdef}`, `\label{eq:Finvdef2}`: `expectedVertexSum`, `expectedVertexInvNat`,
  `expectedVertexInv`, and regular variation of $F$.
- `\label{cor:cliquesRV}`, `\label{cor:clusteringRV}` (subsequence squeeze):
  `tendsto_log_div_log_of_subseq_two_pow_sq`.
-/

@[expose] public section

namespace Papers.arxiv_2307_03732

open Filter MeasureTheory Set
open scoped Topology Asymptotics

/-! ### 1. Appendix A: Karamata Regular Variation Results -/

/-- Polynomial dominance and decay for Borel measurable slowly varying $\ell$ and $a > 0$. -/
theorem tendsto_rpow_mul_atTop_and_neg_nhds_zero {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ) (hmeas : Measurable ℓ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ x ^ a * ℓ x) atTop atTop ∧ Tendsto (fun x ↦ x ^ (-a) * ℓ x) atTop (𝓝 0) :=
  ⟨hℓ.tendsto_rpow_mul_atTop hmeas ha, hℓ.tendsto_rpow_neg_mul_nhds_zero hmeas ha⟩

/-- Canonical multiplicative representation $f(x) = \ell(x) x^\beta$ on $(0, \infty)$ for a
strictly positive regularly varying function, preserving Borel measurability. -/
theorem exists_pos_slowlyVarying_mul_rpow {f : ℝ → ℝ} {β : ℝ}
    (hf : Asymptotics.IsRegularlyVarying f β) (hpos : ∀ x > 0, 0 < f x) :
    ∃ ℓ : ℝ → ℝ, Asymptotics.IsSlowlyVarying ℓ ∧ (Measurable f → Measurable ℓ) ∧
      (∀ x > 0, 0 < ℓ x) ∧ ∀ x > 0, f x = ℓ x * x ^ β := by
  let ℓ : ℝ → ℝ := fun x ↦ if 0 < x then f x * x ^ (-β) else 1
  refine ⟨ℓ,
    (Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hf).congr <|
      (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by simp only [ℓ, hx, ↓reduceIte, mul_comm],
    fun hm ↦ Measurable.ite measurableSet_Ioi (hm.mul (measurable_id.pow_const (-β)))
      measurable_const,
    fun x hx ↦ by
      simp only [ℓ, hx, ↓reduceIte]; exact mul_pos (hpos x hx) (Real.rpow_pos_of_pos hx _),
    fun x hx ↦ by simp only [ℓ, hx, ↓reduceIte, mul_assoc, ← Real.rpow_add hx, neg_add_cancel,
      Real.rpow_zero, mul_one]⟩

private lemma locallyIntegrableOn_rpow_mul_of_bddAbove {ℓ : ℝ → ℝ} {x₀ : ℝ} (hmeas : Measurable ℓ)
    (hx₀ : 0 < x₀) (hbdd : ∀ b ≥ x₀, BddAbove ((fun t ↦ |ℓ t|) '' Icc x₀ b)) (α : ℝ) :
    LocallyIntegrableOn (fun t ↦ t ^ α * ℓ t) (Ici x₀) volume := fun y hy ↦ by
  obtain ⟨M, hM⟩ := hbdd (y + 1) (by linarith [mem_Ici.mp hy])
  have hcont : ContinuousOn (fun t : ℝ ↦ max M 0 * t ^ α) (Icc x₀ (y + 1)) :=
    continuousOn_const.mul <|
      ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (hx₀.trans_le ht.1).ne'
  refine ⟨Icc x₀ (y + 1), mem_nhdsWithin.mpr ⟨Iio (y + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
    fun _ hz ↦ ⟨hz.2, hz.1.le⟩⟩,
    hcont.integrableOn_Icc.mono' ((measurable_id.pow_const α).mul hmeas).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht_pos : 0 < t := hx₀.trans_le ht.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos α), mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((hM (mem_image_of_mem _ ht)).trans (le_max_left M 0)) (Real.rpow_nonneg ht_pos.le α)

/-- Direct Karamata integration ratio limit for $\alpha > -1$. -/
theorem tendsto_integral_rpow_mul_div {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hmeas : Measurable ℓ) {x₀ α : ℝ} (hx₀ : 0 < x₀)
    (hbdd : ∀ b ≥ x₀, BddAbove ((fun t ↦ |ℓ t|) '' Icc x₀ b)) (hα : -1 < α) :
    Tendsto (fun x ↦ (∫ t in x₀..x, t ^ α * ℓ t) / (x ^ (1 + α) * ℓ x))
      atTop (𝓝 (1 / (1 + α))) := by
  have h1α : 0 < 1 + α := by linarith
  have heq := hℓ.isEquivalent_integral_rpow_mul hmeas hα hx₀
    (locallyIntegrableOn_rpow_mul_of_bddAbove hmeas hx₀ hbdd α)
  have hne : ∀ᶠ x in atTop, x ^ (α + 1) * ℓ x / (α + 1) ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).and hℓ.eventually_ne_zero |>.mono fun x ⟨hx, hℓx⟩ ↦
      div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hx (α + 1)).ne' hℓx) (by linarith)
  have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq).div_const (1 + α)
  rw [one_div] at hlim ⊢
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [add_comm α 1, div_div_eq_mul_div, div_div, mul_div_mul_right _ _ h1α.ne']

/-- Log-integral slow variation and divergence of $\widehat{\ell}(x) / \ell(x) \to +\infty$ for
Borel measurable slowly varying $\ell$ strictly positive and locally bounded on $[X, \infty)$. -/
theorem isSlowlyVarying_integral_div_and_tendsto_div_atTop {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ) (hmeas : Measurable ℓ) {X : ℝ} (hX : 0 < X)
    (hpos : ∀ t ≥ X, 0 < ℓ t) (hbdd : ∀ b ≥ X, BddAbove ((fun t ↦ |ℓ t|) '' Icc X b)) :
    Asymptotics.IsSlowlyVarying (fun x ↦ ∫ t in X..x, ℓ t / t) ∧
      Tendsto (fun x ↦ (∫ t in X..x, ℓ t / t) / ℓ x) atTop atTop := by
  have hloc : LocallyIntegrableOn (fun t ↦ ℓ t / t) (Ici X) volume :=
    (locallyIntegrableOn_rpow_mul_of_bddAbove hmeas hX hbdd (-1)).congr <|
      (ae_restrict_mem measurableSet_Ici).mono fun _ _ ↦ by rw [Real.rpow_neg_one, inv_mul_eq_div]
  have hint_Icc : ∀ {a b : ℝ}, X ≤ a → a ≤ b → IntervalIntegrable (fun t ↦ ℓ t / t) volume a b :=
    fun ha hab ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
      hloc.integrableOn_compact_subset (fun _ ht ↦ ha.trans ht.1) isCompact_Icc
  by_cases hint : IntegrableOn (fun t ↦ ℓ t / t) (Ioi X) volume
  · have htail_pos : ∀ x ≥ X, 0 < ∫ t in Ioi x, ℓ t / t := fun x hx ↦ by
      have hu : 0 < ∫ t in x..(x + 1), ℓ t / t :=
        intervalIntegral.intervalIntegral_pos_of_pos_on (hint_Icc hx (by linarith))
          (fun t ht ↦ div_pos (hpos t (hx.trans ht.1.le)) ((hX.trans_le hx).trans ht.1))
          (by linarith)
      rw [intervalIntegral.integral_of_le (by linarith)] at hu
      exact hu.trans_le <| setIntegral_mono_set (hint.mono_set (Ioi_subset_Ioi hx))
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
          (div_pos (hpos t (hx.trans ht.le)) ((hX.trans_le hx).trans ht)).le)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    let I : ℝ := ∫ t in Ioi X, ℓ t / t
    have hI_pos : 0 < I := htail_pos X le_rfl
    have hlim_I := intervalIntegral_tendsto_integral_Ioi X hint tendsto_id
    have hℓ_zero : Tendsto ℓ atTop (𝓝 0) := by
      refine squeeze_zero' ((eventually_ge_atTop X).mono fun x hx ↦ (hpos x hx).le) ?_
        (by simpa only [zero_mul] using
          (hℓ.tendsto_div_setIntegral_Ioi_div_and_isSlowlyVarying hmeas hX hint).1.mul_const I)
      filter_upwards [eventually_ge_atTop X] with x hx
      have hle : ∫ t in Ioi x, ℓ t / t ≤ I := setIntegral_mono_set hint
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
          (div_pos (hpos t ht.le) (hX.trans ht)).le) (Eventually.of_forall (Ioi_subset_Ioi hx))
      exact (div_mul_cancel₀ (ℓ x) (htail_pos x hx).ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hle (div_pos (hpos x hx) (htail_pos x hx)).le)
    exact ⟨Asymptotics.IsSlowlyVarying.of_tendsto_nhds hI_pos hlim_I,
      (hlim_I.pos_mul_atTop hI_pos (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hℓ_zero, (eventually_ge_atTop X).mono hpos⟩))).congr
        fun _ ↦ (div_eq_mul_inv _ _).symm⟩
  · have hmono : MonotoneOn (fun x ↦ ∫ t in X..x, ℓ t / t) (Ici X) := fun a ha b _ hab ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (hint_Icc le_rfl ha)
        (hint_Icc ha hab)
      have hnn : 0 ≤ ∫ t in a..b, ℓ t / t := intervalIntegral.integral_nonneg hab fun t ht ↦
        (div_pos (hpos t (ha.trans ht.1)) (hX.trans_le (ha.trans ht.1))).le
      linarith
    have hdiv : Tendsto (fun x ↦ ∫ t in X..x, ℓ t / t) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro M; by_contra h_bdd; push Not at h_bdd
      have hle_M : ∀ x ≥ X, (∫ t in X..x, ‖ℓ t / t‖) ≤ max M 0 := fun x hx ↦ by
        obtain ⟨y, hy⟩ := h_bdd (max x X)
        have hxy : x ≤ y := (le_max_left x X).trans hy.1
        have heq_n : (∫ t in X..x, ‖ℓ t / t‖) = ∫ t in X..x, ℓ t / t :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le hx] at ht
            exact Real.norm_of_nonneg (div_pos (hpos t ht.1) (hX.trans_le ht.1)).le
        exact heq_n.trans_le ((hmono hx (hx.trans hxy) hxy).trans (hy.2.le.trans (le_max_left M 0)))
      exact hint <| integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop)
        (b := fun n : ℕ ↦ X + n) (max M 0) X
        (fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le
          (by linarith [Nat.cast_nonneg (α := ℝ) n])).mp
          (hint_Icc le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) n])))
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
        (Eventually.of_forall fun n ↦ hle_M (X + n) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hrat_gt : Tendsto (fun x ↦ ℓ x / ∫ t in X..x, ℓ t / t) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hℓ.tendsto_div_integral_div hmeas hX hloc hdiv,
        (eventually_ge_atTop X).and (hdiv.eventually_gt_atTop 0) |>.mono fun x ⟨hx, hIx⟩ ↦
          div_pos (hpos x hx) hIx⟩
    exact ⟨hℓ.isSlowlyVarying_integral_div hmeas hX hloc hdiv,
      (tendsto_inv_nhdsGT_zero.comp hrat_gt).congr fun _ ↦ inv_div _ _⟩

/-- Tail Karamata integration ratio limit for $\alpha < -1$. -/
theorem tendsto_setIntegral_Ioi_rpow_mul_div {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ) (hmeas : Measurable ℓ) {α : ℝ} (hα : α < -1) :
    Tendsto (fun x ↦ (∫ t in Ioi x, t ^ α * ℓ t) / (x ^ (1 + α) * ℓ x))
      atTop (𝓝 (1 / (-1 - α))) := by
  have h1α : 0 < -1 - α := by linarith
  have heq := hℓ.isEquivalent_setIntegral_Ioi_rpow_mul hmeas hα
  have hne : ∀ᶠ x in atTop, x ^ (α + 1) * ℓ x / (-α - 1) ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).and hℓ.eventually_ne_zero |>.mono fun x ⟨hx, hℓx⟩ ↦
      div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hx (α + 1)).ne' hℓx) (by linarith)
  have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq).div_const (-1 - α)
  rw [one_div] at hlim ⊢
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [add_comm 1 α, show -α - 1 = -1 - α by ring, div_div_eq_mul_div, div_div,
    mul_div_mul_right _ _ h1α.ne']

/-- Right-continuous generalized inverse $f^\leftarrow(x) = \inf\{y \in [x_0, \infty) : f(y) > x\}$
above threshold $x_0$. -/
noncomputable def generalizedInvGt (x₀ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {y ∈ Ici x₀ | x < f y}

lemma generalizedInvGt_def (x₀ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    generalizedInvGt x₀ f x = sInf {y ∈ Ici x₀ | x < f y} := rfl

private lemma tendsto_atTop_of_isRegularlyVarying_pos {f : ℝ → ℝ} {β : ℝ}
    (hf : Asymptotics.IsRegularlyVarying f β) (hmeas : Measurable f) (hβ : 0 < β) :
    Tendsto f atTop atTop :=
  ((Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hf).tendsto_rpow_mul_atTop
    ((measurable_id.pow_const (-β)).mul hmeas) hβ).congr' <|
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hy ↦ by
      rw [← mul_assoc, ← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero, one_mul]

/-- On $[f(x_0), \infty)$, `generalizedInvGt x₀ f` is monotonically nondecreasing. -/
theorem monotoneOn_generalizedInvGt {f : ℝ → ℝ} {x₀ β : ℝ}
    (hf : Asymptotics.IsRegularlyVarying f β) (hmeas : Measurable f) (hβ : 0 < β) :
    MonotoneOn (generalizedInvGt x₀ f) (Ici (f x₀)) := fun _ _ _ _ hx₁₂ ↦ by
  obtain ⟨y, hy⟩ := ((eventually_ge_atTop x₀).and
    ((tendsto_atTop_of_isRegularlyVarying_pos hf hmeas hβ).eventually_gt_atTop _)).exists
  exact csInf_le_csInf ⟨x₀, fun _ hz ↦ hz.1⟩ ⟨y, hy.1, hy.2⟩ fun _ hz ↦ ⟨hz.1, hx₁₂.trans_lt hz.2⟩

/-- If $f$ is Borel measurable, locally bounded above on $[x_0, \infty)$, and regularly varying of
index $\beta > 0$, then `generalizedInvGt x₀ f x` tends to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_generalizedInvGt_atTop {f : ℝ → ℝ} {x₀ β : ℝ}
    (hf : Asymptotics.IsRegularlyVarying f β) (hmeas : Measurable f) (hβ : 0 < β)
    (hbdd : ∀ b ≥ x₀, BddAbove (f '' Icc x₀ b)) :
    Tendsto (generalizedInvGt x₀ f) atTop atTop := by
  have hf_top := tendsto_atTop_of_isRegularlyVarying_pos hf hmeas hβ
  rw [tendsto_atTop_atTop]; intro M
  obtain ⟨U, hU⟩ := hbdd (max x₀ M) (le_max_left x₀ M)
  refine ⟨U + 1, fun x hx ↦ le_csInf
    ((eventually_ge_atTop x₀).and (hf_top.eventually_gt_atTop x)).exists fun y hy ↦ ?_⟩
  by_contra hlt
  linarith [hy.2, hU (mem_image_of_mem f ⟨hy.1, (not_le.mp hlt).le.trans (le_max_right x₀ M)⟩)]

/-- If $x_0 > 0$ and $f$ is Borel measurable, locally bounded above on $[x_0, \infty)$, and
regularly varying of index $\beta > 0$, then `generalizedInvGt x₀ f` is an asymptotic inverse of
$f$ at $+\infty$. -/
theorem isAsymptoticInverseAtTop_generalizedInvGt {f : ℝ → ℝ} {x₀ β : ℝ}
    (hf : Asymptotics.IsRegularlyVarying f β) (hmeas : Measurable f) (hx₀ : 0 < x₀) (hβ : 0 < β)
    (hbdd : ∀ b ≥ x₀, BddAbove (f '' Icc x₀ b)) :
    Asymptotics.IsAsymptoticInverseAtTop f (generalizedInvGt x₀ f) := by
  have hf_top := tendsto_atTop_of_isRegularlyVarying_pos hf hmeas hβ
  have hne : ∀ x : ℝ, {y ∈ Ici x₀ | x < f y}.Nonempty := fun x ↦
    ((eventually_ge_atTop x₀).and (hf_top.eventually_gt_atTop x)).exists
  have hbdd_below : ∀ x : ℝ, BddBelow {y ∈ Ici x₀ | x < f y} := fun _ ↦ ⟨x₀, fun _ hy ↦ hy.1⟩
  have hg_top := tendsto_generalizedInvGt_atTop hf hmeas hβ hbdd
  refine ⟨hg_top, Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  have hinv_lim : Tendsto (fun x ↦ x / f (generalizedInvGt x₀ f x)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)) (ε / 2) (half_pos hε)
    let η : ℝ := min (1 / 2) (δ / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ_pos)
    have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hη_ltδ : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hlow_d : |(1 - η) ^ β - 1| < ε / 2 := by
      simpa [Real.dist_eq, abs_of_pos hη_pos] using
        hδ (by rw [Real.dist_eq]; simp [abs_of_pos hη_pos, hη_ltδ])
    have hhigh_d : |(1 + η) ^ β - 1| < ε / 2 := by
      simpa [Real.dist_eq, abs_of_pos hη_pos] using
        hδ (by rw [Real.dist_eq]; simp [abs_of_pos hη_pos, hη_ltδ])
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (hf.tendstoUniformlyOn_div hmeas zero_lt_one (b := 1 + η)) (ε / 2) (half_pos hε)
    obtain ⟨X, hX⟩ := eventually_atTop.mp <|
      (hg_top.eventually (eventually_ge_atTop (2 * x₀))).and <|
      (hg_top.eventually hf.eventually_pos).and <|
      (((hf.tendsto_div (sub_pos.mpr hη_lt1)).comp hg_top).eventually
        (Metric.ball_mem_nhds _ (half_pos hε))).and (hg_top.eventually hunif)
    refine ⟨X, fun x hx ↦ ?_⟩
    obtain ⟨hgx_ge, hfgx_pos, hlow_ev, hunif_ev⟩ := hX x hx
    set g := generalizedInvGt x₀ f x
    have hg_pos : 0 < g := (by linarith : 0 < 2 * x₀).trans_le hgx_ge
    have hleft_le : f ((1 - η) * g) ≤ x := by
      by_contra hlt
      have hx0_le : x₀ ≤ (1 - η) * g := by
        have : (1 / 2 : ℝ) ≤ 1 - η := by dsimp only [η]; linarith [min_le_left (1 / 2) (δ / 2)]
        nlinarith
      have hle : g ≤ (1 - η) * g := csInf_le (hbdd_below x) ⟨hx0_le, not_le.mp hlt⟩
      nlinarith
    obtain ⟨y₂, hy₂_mem, hy₂_lt⟩ :=
      (csInf_lt_iff (hbdd_below x) (hne x)).mp (by nlinarith : g < (1 + η) * g)
    have hg_le_y₂ : g ≤ y₂ := csInf_le (hbdd_below x) hy₂_mem
    have hc₂ : y₂ / g ∈ Icc (1 : ℝ) (1 + η) :=
      ⟨(one_le_div hg_pos).mpr hg_le_y₂, (div_le_iff₀ hg_pos).mpr hy₂_lt.le⟩
    have hu_step := hunif_ev (y₂ / g) hc₂
    rw [div_mul_cancel₀ y₂ hg_pos.ne', Real.dist_eq] at hu_step
    have hc₂_pow := Real.rpow_le_rpow (div_pos (hg_pos.trans_le hg_le_y₂) hg_pos).le hc₂.2 hβ.le
    have hr1 := div_le_div_of_nonneg_right hleft_le hfgx_pos.le
    have hr2 := div_le_div_of_nonneg_right hy₂_mem.2.le hfgx_pos.le
    dsimp only [Function.comp_apply] at hlow_ev; rw [Real.dist_eq] at hlow_ev ⊢
    rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hlow_ev).1, (abs_lt.mp hlow_ev).2,
      (abs_lt.mp hu_step).1, (abs_lt.mp hu_step).2,
      (abs_lt.mp hlow_d).1, (abs_lt.mp hlow_d).2, (abs_lt.mp hhigh_d).1, (abs_lt.mp hhigh_d).2]
  have hinv1 := hinv_lim.inv₀ one_ne_zero; rw [inv_one] at hinv1
  exact hinv1.congr fun _ ↦ by dsimp only [Pi.div_apply, id_eq]; rw [inv_div]

/-- Regular variation of index $1 / \beta$ for `generalizedInvGt x₀ f`. -/
theorem isRegularlyVarying_generalizedInvGt {f : ℝ → ℝ} {x₀ β : ℝ}
    (hf : Asymptotics.IsRegularlyVarying f β) (hmeas : Measurable f) (hx₀ : 0 < x₀) (hβ : 0 < β)
    (hbdd : ∀ b ≥ x₀, BddAbove (f '' Icc x₀ b)) :
    Asymptotics.IsRegularlyVarying (generalizedInvGt x₀ f) (1 / β) :=
  hf.isRegularlyVarying_of_comp_isEquivalent_id hmeas hβ
    (isAsymptoticInverseAtTop_generalizedInvGt hf hmeas hx₀ hβ hbdd)

/-! ### 2. Edge-Step Function Classes and Intended-Domain Witnesses -/

/-- Edge-step parameter function taking values in $[0, 1]$ on $(0, \infty)$. -/
def IsEdgeStepFun (f : ℝ → ℝ) : Prop := ∀ s > 0, f s ∈ Icc (0 : ℝ) 1

lemma isEdgeStepFun_def (f : ℝ → ℝ) : IsEdgeStepFun f = (∀ s > 0, f s ∈ Icc (0 : ℝ) 1) := rfl

@[simp, grind =] lemma isEdgeStepFun_iff {f : ℝ → ℝ} :
    IsEdgeStepFun f ↔ ∀ s > 0, f s ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Nonnegativity $0 \le f(s)$ for $s > 0$ when `IsEdgeStepFun f` holds. -/
theorem IsEdgeStepFun.nonneg {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {s : ℝ} (hs : 0 < s) :
    0 ≤ f s := (hf s hs).1

/-- Upper bound $f(s) \le 1$ for $s > 0$ when `IsEdgeStepFun f` holds. -/
theorem IsEdgeStepFun.le_one {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {s : ℝ} (hs : 0 < s) :
    f s ≤ 1 := (hf s hs).2

/-- Every constant $p \in [0, 1]$ defines an edge-step parameter function. -/
theorem isEdgeStepFun_const {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsEdgeStepFun (fun _ ↦ p) := fun _ _ ↦ hp

/-- Edge-step function that is antitone on $(0, \infty)$ and converges to $0$ at $+\infty$. -/
def IsDecreasingEdgeStep (f : ℝ → ℝ) : Prop :=
  IsEdgeStepFun f ∧ AntitoneOn f (Ioi 0) ∧ Tendsto f atTop (𝓝 0)

lemma isDecreasingEdgeStep_def (f : ℝ → ℝ) :
    IsDecreasingEdgeStep f = (IsEdgeStepFun f ∧ AntitoneOn f (Ioi 0) ∧ Tendsto f atTop (𝓝 0)) := rfl

@[simp, grind =] lemma isDecreasingEdgeStep_iff {f : ℝ → ℝ} :
    IsDecreasingEdgeStep f ↔ IsEdgeStepFun f ∧ AntitoneOn f (Ioi 0) ∧ Tendsto f atTop (𝓝 0) :=
  Iff.rfl

/-- Left-clamped extension equal to $f(s)$ on $(0, \infty)$ and $1$ on $(-\infty, 0]$. -/
noncomputable def clampedEdgeStep (f : ℝ → ℝ) (s : ℝ) : ℝ := if 0 < s then f s else 1

lemma clampedEdgeStep_def (f : ℝ → ℝ) (s : ℝ) : clampedEdgeStep f s = if 0 < s then f s else 1 :=
  rfl

@[simp, grind =] lemma clampedEdgeStep_of_pos (f : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    clampedEdgeStep f s = f s := ite_eq_left_iff.mpr fun h ↦ absurd hs h

@[simp, grind =] lemma clampedEdgeStep_of_nonpos (f : ℝ → ℝ) {s : ℝ} (hs : s ≤ 0) :
    clampedEdgeStep f s = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs)

lemma eventuallyEq_clampedEdgeStep (f : ℝ → ℝ) : clampedEdgeStep f =ᶠ[atTop] f :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ hs ↦ clampedEdgeStep_of_pos f hs

/-- Global antitonicity of `clampedEdgeStep f` on $\mathbb{R}$ when `IsDecreasingEdgeStep f`
holds. -/
theorem IsDecreasingEdgeStep.antitone_clampedEdgeStep {f : ℝ → ℝ} (hf : IsDecreasingEdgeStep f) :
    Antitone (clampedEdgeStep f) := fun a b hab ↦ by
  rcases lt_or_ge 0 a with ha | ha
  · have hb : 0 < b := ha.trans_le hab
    rw [clampedEdgeStep_of_pos f ha, clampedEdgeStep_of_pos f hb]; exact hf.2.1 ha hb hab
  · rw [clampedEdgeStep_of_nonpos f ha]
    rcases lt_or_ge 0 b with hb | hb
    · rw [clampedEdgeStep_of_pos f hb]; exact hf.1.le_one hb
    · rw [clampedEdgeStep_of_nonpos f hb]

/-- Borel measurability of `clampedEdgeStep f` deduced from global antitonicity without assuming
`Measurable f`. -/
theorem IsDecreasingEdgeStep.measurable_clampedEdgeStep {f : ℝ → ℝ} (hf : IsDecreasingEdgeStep f) :
    Measurable (clampedEdgeStep f) := hf.antitone_clampedEdgeStep.measurable

/-- Decreasing edge-step function strictly positive on $(0, \infty)$ and regularly varying of index
$-\gamma$ at $+\infty$. -/
def IsRVEdgeStep (f : ℝ → ℝ) (γ : ℝ) : Prop :=
  IsDecreasingEdgeStep f ∧ (∀ s > 0, 0 < f s) ∧ Asymptotics.IsRegularlyVarying f (-γ)

lemma isRVEdgeStep_def (f : ℝ → ℝ) (γ : ℝ) :
    IsRVEdgeStep f γ =
      (IsDecreasingEdgeStep f ∧ (∀ s > 0, 0 < f s) ∧ Asymptotics.IsRegularlyVarying f (-γ)) := rfl

@[simp, grind =] lemma isRVEdgeStep_iff {f : ℝ → ℝ} {γ : ℝ} :
    IsRVEdgeStep f γ ↔
      IsDecreasingEdgeStep f ∧ (∀ s > 0, 0 < f s) ∧ Asymptotics.IsRegularlyVarying f (-γ) :=
  Iff.rfl

/-- Every `IsRVEdgeStep f γ` has nonnegative decay parameter $\gamma \ge 0$. -/
theorem IsRVEdgeStep.index_nonneg {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ) : 0 ≤ γ := by
  have hle : (2 : ℝ) ^ (-γ) ≤ 1 := le_of_tendsto (hf.2.2.tendsto_div two_pos) <|
    (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
      (div_le_one (hf.2.1 x hx)).mpr (hf.1.2.1 (mem_Ioi.mpr hx) (mem_Ioi.mpr (by linarith))
        (by linarith))
  by_contra hlt; linarith [Real.one_lt_rpow one_lt_two (by linarith : 0 < -γ)]

/-- Regular variation of `clampedEdgeStep f` of index $-\gamma$ when `IsRVEdgeStep f γ` holds. -/
theorem IsRVEdgeStep.isRegularlyVarying_clampedEdgeStep {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) : Asymptotics.IsRegularlyVarying (clampedEdgeStep f) (-γ) :=
  hf.2.2.congr (eventuallyEq_clampedEdgeStep f).symm

/-- Power-law edge-step witness $s \mapsto (\max(s, 0) + c)^{-\gamma}$ for $\gamma > 0, c \ge 1$. -/
theorem isRVEdgeStep_shifted_rpow {γ c : ℝ} (hγ0 : 0 < γ) (hc : 1 ≤ c) :
    IsRVEdgeStep (fun s : ℝ ↦ (max s 0 + c) ^ (-γ)) γ := by
  have hpos : ∀ s > 0, 0 < (max s 0 + c) ^ (-γ) := fun s _ ↦
    Real.rpow_pos_of_pos (by linarith [le_max_right s 0]) (-γ)
  have hanti : AntitoneOn (fun s : ℝ ↦ (max s 0 + c) ^ (-γ)) (Ioi 0) := fun a ha b hb hab ↦ by
    dsimp only; rw [max_eq_left (mem_Ioi.mp ha).le, max_eq_left (mem_Ioi.mp hb).le]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ioi.mp ha]) (by linarith) (by linarith)
  have htend : Tendsto (fun s : ℝ ↦ (max s 0 + c) ^ (-γ)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hγ0).comp (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ by simp [max_eq_left hs])
  have heq : (fun s : ℝ ↦ (max s 0 + c) ^ (-γ)) ~[atTop] (fun s : ℝ ↦ s ^ (-γ)) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have h0 : Tendsto (fun s : ℝ ↦ 1 + c * s⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    refine (by simpa using h0.rpow_const (p := -γ) (Or.inl one_ne_zero) :
      Tendsto (fun s : ℝ ↦ (1 + c * s⁻¹) ^ (-γ)) atTop (𝓝 1)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
    dsimp only [Pi.div_apply]; rw [max_eq_left hs.le, ← Real.div_rpow (by linarith) hs.le,
      show (s + c) / s = 1 + c * s⁻¹ by field_simp [hs.ne']]
  exact ⟨⟨fun s hs ↦ ⟨(hpos s hs).le, by
    dsimp only; rw [max_eq_left hs.le]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)⟩, hanti, htend⟩,
    hpos, (Asymptotics.isRegularlyVarying_rpow (-γ)).of_isEquivalent heq⟩

/-- Slowly varying ($\gamma = 0$) witness $s \mapsto (\log(\max(s, 0) + \mathrm{e}))^{-1}$. -/
theorem isRVEdgeStep_inv_log :
    IsRVEdgeStep (fun s : ℝ ↦ (Real.log (max s 0 + Real.exp 1))⁻¹) 0 := by
  have hlog_gt1 : ∀ s > 0, 1 < Real.log (max s 0 + Real.exp 1) := fun s hs ↦ by
    rw [max_eq_left hs.le]; nth_rw 1 [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hpos : ∀ s > 0, 0 < (Real.log (max s 0 + Real.exp 1))⁻¹ := fun s hs ↦
    inv_pos.mpr (zero_lt_one.trans (hlog_gt1 s hs))
  have hanti : AntitoneOn (fun s : ℝ ↦ (Real.log (max s 0 + Real.exp 1))⁻¹) (Ioi 0) :=
    fun a ha b hb hab ↦ inv_anti₀ (zero_lt_one.trans (hlog_gt1 a ha)) <| by
      rw [max_eq_left (mem_Ioi.mp ha).le, max_eq_left (mem_Ioi.mp hb).le]
      exact Real.log_le_log (by linarith [mem_Ioi.mp ha, Real.exp_pos 1]) (by linarith)
  have htend : Tendsto (fun s : ℝ ↦ (Real.log (max s 0 + Real.exp 1))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := Real.exp 1))))).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ by simp [max_eq_left hs])
  have heq_log : (fun s : ℝ ↦ Real.log (max s 0 + Real.exp 1)) ~[atTop] Real.log := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have h0 : Tendsto (fun s : ℝ ↦ 1 + Real.exp 1 * s⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    have hin : Tendsto (fun s : ℝ ↦ Real.log (1 + Real.exp 1 * s⁻¹)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h0
      rwa [Function.comp_def, Real.log_one] at h
    have h1 : Tendsto (fun s : ℝ ↦ 1 + Real.log (1 + Real.exp 1 * s⁻¹) / Real.log s)
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hin.div_atTop Real.tendsto_log_atTop)
    refine h1.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
    have hs0 : 0 < s := zero_lt_one.trans hs
    dsimp only [Pi.div_apply]; rw [max_eq_left hs0.le,
      show s + Real.exp 1 = s * (1 + Real.exp 1 * s⁻¹) by field_simp [hs0.ne'],
      Real.log_mul hs0.ne' (by positivity), add_div, div_self (Real.log_pos hs).ne']
  refine ⟨⟨fun s hs ↦ ⟨(hpos s hs).le, inv_le_one_of_one_le₀ (hlog_gt1 s hs).le⟩, hanti, htend⟩,
    hpos, ?_⟩
  rw [neg_zero, Asymptotics.isRegularlyVarying_zero_iff]
  exact Asymptotics.isSlowlyVarying_inv_log.of_isEquivalent heq_log.inv

/-- Capped square-root witness $s \mapsto \min(1, \sqrt{M / s})$ ($M \ge 1$) of index $\gamma = 1/2$
with initial plateau $1$ on $(0, M]$. -/
theorem isRVEdgeStep_min_one_sqrt_div (M : ℕ) (hM : 1 ≤ M) :
    IsRVEdgeStep (fun s : ℝ ↦ if 0 < s then min 1 (Real.sqrt ((M : ℝ) / s)) else 1) (1 / 2) ∧
      ∀ s ∈ Ioc (0 : ℝ) (M : ℝ),
        (if 0 < s then min 1 (Real.sqrt ((M : ℝ) / s)) else 1) = 1 := by
  let g : ℝ → ℝ := fun s ↦ if 0 < s then min 1 (Real.sqrt ((M : ℝ) / s)) else 1
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hpos : ∀ s > 0, 0 < g s := fun s hs ↦ by
    simp only [g, hs, ↓reduceIte, lt_min_iff]
    exact ⟨zero_lt_one, Real.sqrt_pos.mpr (div_pos hM_pos hs)⟩
  have hanti : AntitoneOn g (Ioi 0) := fun a ha b hb hab ↦ by
    have ha0 : 0 < a := mem_Ioi.mp ha; have hb0 : 0 < b := mem_Ioi.mp hb
    simp only [g, ha0, hb0, ↓reduceIte]
    exact min_le_min_left 1 <| Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hM_pos.le ha0 hab)
  have hev_eq : g =ᶠ[atTop] (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.sqrt M) := by
    filter_upwards [eventually_ge_atTop (M : ℝ)] with s hs
    have hs_pos : 0 < s := hM_pos.trans_le hs
    have hsqrt_le : Real.sqrt ((M : ℝ) / s) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt ((div_le_one hs_pos).mpr hs)
    simp only [g, hs_pos, ↓reduceIte, min_eq_right hsqrt_le]
    rw [Real.sqrt_div hM_pos.le, Real.sqrt_eq_rpow s, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le,
      mul_comm]
  have htend : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.sqrt M) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).mul_const (Real.sqrt M)
    exact h0.congr' hev_eq.symm
  refine ⟨⟨⟨fun s hs ↦ ⟨(hpos s hs).le, by
    dsimp only [g]; simp only [hs, ↓reduceIte, min_le_iff, le_rfl, true_or]⟩,
    hanti, htend⟩, hpos, ((Asymptotics.isSlowlyVarying_const (Real.sqrt_pos.mpr hM_pos)).rpow_mul
      (-(1 / 2 : ℝ))).congr hev_eq.symm⟩, fun s hs ↦ ?_⟩
  simp only [hs.1, ↓reduceIte, min_eq_left_iff]
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hs.1).mpr hs.2)

/-! ### 3. Expected Vertex Sum $F$ and Regular Variation -/

/-- Expected vertex count function $F(r) = 1 + \sum_{s=2}^{\lfloor r \rfloor} f(s)$ for $r \ge 1$
(and $0$ for $r < 1$). -/
noncomputable def expectedVertexSum (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r < 1 then 0 else 1 + ∑ s ∈ Finset.Icc 2 ⌊r⌋₊, f (s : ℝ)

lemma expectedVertexSum_def (f : ℝ → ℝ) (r : ℝ) :
    expectedVertexSum f r = if r < 1 then 0 else 1 + ∑ s ∈ Finset.Icc 2 ⌊r⌋₊, f (s : ℝ) := rfl

@[simp, grind =] lemma expectedVertexSum_of_lt_one (f : ℝ → ℝ) {r : ℝ} (hr : r < 1) :
    expectedVertexSum f r = 0 := by simp [expectedVertexSum, hr]

@[simp, grind =] lemma expectedVertexSum_natCast (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    expectedVertexSum f (n : ℝ) = 1 + ∑ s ∈ Finset.Icc 2 n, f (s : ℝ) := by
  simp [expectedVertexSum, not_lt.mpr (by exact_mod_cast hn : (1 : ℝ) ≤ n)]

@[simp, grind =] lemma expectedVertexSum_one (f : ℝ → ℝ) : expectedVertexSum f 1 = 1 := by
  simpa using expectedVertexSum_natCast f le_rfl

lemma expectedVertexSum_eq_floor (f : ℝ → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    expectedVertexSum f r = expectedVertexSum f (⌊r⌋₊ : ℝ) := by
  rw [expectedVertexSum_natCast f (Nat.le_floor (by exact_mod_cast hr))]
  simp [expectedVertexSum, not_lt.mpr hr]

/-- Borel measurability of `expectedVertexSum f` for any real function $f$. -/
theorem measurable_expectedVertexSum (f : ℝ → ℝ) : Measurable (expectedVertexSum f) :=
  Measurable.ite measurableSet_Iio measurable_const <|
    (measurable_of_countable (fun n : ℕ ↦ 1 + ∑ s ∈ Finset.Icc 2 n, f (s : ℝ))).comp
      Nat.measurable_floor

/-- If $f$ is an edge-step function, then `expectedVertexSum f` is monotone on $\mathbb{R}$. -/
theorem IsEdgeStepFun.monotone_expectedVertexSum {f : ℝ → ℝ} (hf : IsEdgeStepFun f) :
    Monotone (expectedVertexSum f) := fun r₁ r₂ hr ↦ by
  by_cases hr₁ : r₁ < 1
  · rw [expectedVertexSum_of_lt_one f hr₁]
    by_cases hr₂ : r₂ < 1
    · rw [expectedVertexSum_of_lt_one f hr₂]
    · simp only [expectedVertexSum, hr₂, ↓reduceIte]
      linarith [Finset.sum_nonneg fun s (hs : s ∈ Finset.Icc 2 ⌊r₂⌋₊) ↦
        hf.nonneg (Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le (Finset.mem_Icc.mp hs).1))]
  · have hr₂ : ¬ r₂ < 1 := not_lt.mpr ((not_lt.mp hr₁).trans hr)
    simp only [expectedVertexSum, hr₁, hr₂, ↓reduceIte]
    exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono hr)) fun s hs _ ↦
        hf.nonneg (Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le (Finset.mem_Icc.mp hs).1))) 1

/-- Discrete generalized inverse $F^{-1}_{\mathbb{N}}(i) = \inf\{n \ge 1 : F(n) \ge i\}$. -/
noncomputable def expectedVertexInvNat (f : ℝ → ℝ) (i : ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ (i : ℝ) ≤ expectedVertexSum f (n : ℝ)}

lemma expectedVertexInvNat_def (f : ℝ → ℝ) (i : ℕ) :
    expectedVertexInvNat f i = sInf {n : ℕ | 1 ≤ n ∧ (i : ℝ) ≤ expectedVertexSum f (n : ℝ)} := rfl

/-- Real generalized inverse $F^{-1}(y) = \inf\{s \ge 1 : F(s) \ge y\}$. -/
noncomputable def expectedVertexInv (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {s : ℝ | 1 ≤ s ∧ y ≤ expectedVertexSum f s}

lemma expectedVertexInv_def (f : ℝ → ℝ) (y : ℝ) :
    expectedVertexInv f y = sInf {s : ℝ | 1 ≤ s ∧ y ≤ expectedVertexSum f s} := rfl

/-- The real generalized inverse `expectedVertexInv f y` equals the cast of the integer infimum
whenever $\{n \ge 1 : F(n) \ge y\}$ is nonempty. -/
theorem expectedVertexInv_eq_nat_sInf {f : ℝ → ℝ} (y : ℝ)
    (hne : {n : ℕ | 1 ≤ n ∧ y ≤ expectedVertexSum f (n : ℝ)}.Nonempty) :
    expectedVertexInv f y =
      ((sInf {n : ℕ | 1 ≤ n ∧ y ≤ expectedVertexSum f (n : ℝ)} : ℕ) : ℝ) := by
  set n₀ := sInf {n : ℕ | 1 ≤ n ∧ y ≤ expectedVertexSum f (n : ℝ)}
  have hn₀ := Nat.sInf_mem hne
  refine le_antisymm (csInf_le ⟨1, fun _ hs ↦ hs.1⟩ ⟨by exact_mod_cast hn₀.1, hn₀.2⟩) <|
    le_csInf ⟨(n₀ : ℝ), by exact_mod_cast hn₀.1, hn₀.2⟩ fun s hs ↦ ?_
  have hmem : ⌊s⌋₊ ∈ {n : ℕ | 1 ≤ n ∧ y ≤ expectedVertexSum f (n : ℝ)} :=
    ⟨Nat.le_floor (by exact_mod_cast hs.1), expectedVertexSum_eq_floor f hs.1 ▸ hs.2⟩
  exact (Nat.cast_le.mpr (Nat.sInf_le hmem)).trans (Nat.floor_le (zero_le_one.trans hs.1))

/-- Asymptotic equivalence $F(r) \sim \frac{1}{1 - \gamma} r f(r)$ for $\gamma < 1$. -/
theorem IsRVEdgeStep.isEquivalent_expectedVertexSum {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) :
    expectedVertexSum f ~[atTop] (fun r ↦ (1 / (1 - γ)) * r * f r) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hfc_meas := hf.1.measurable_clampedEdgeStep
  have hfc_rv := hf.isRegularlyVarying_clampedEdgeStep
  let L : ℝ → ℝ := fun x ↦ x ^ γ * clampedEdgeStep f x
  have hL : Asymptotics.IsSlowlyVarying L := by
    simpa only [L, neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hfc_rv
  have hL_meas : Measurable L := (measurable_id.pow_const γ).mul hfc_meas
  have hsum_nat : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, f (k : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * f (n : ℝ) / (1 - γ)) := by
    refine ((hL.isEquivalent_sum_Icc_rpow_mul hL_meas (by linarith : -1 < -γ)).congr_left ?_)
      |>.congr_right ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      dsimp only [L]; rw [clampedEdgeStep_of_pos f hk_pos, ← mul_assoc, ← Real.rpow_add hk_pos,
        neg_add_cancel, Real.rpow_zero, one_mul]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      dsimp only [L]; rw [clampedEdgeStep_of_pos f hn_pos, show -γ + 1 = 1 - γ by ring,
        ← mul_assoc, ← Real.rpow_add hn_pos, show 1 - γ + γ = 1 by ring, Real.rpow_one]
  have hrhs_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * f (n : ℝ) / (1 - γ)) atTop atTop :=
    (((hL.tendsto_rpow_mul_atTop hL_meas h1γ).comp tendsto_natCast_atTop_atTop).atTop_div_const
      h1γ).congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        dsimp only [Function.comp_apply, L]; rw [clampedEdgeStep_of_pos f hn_pos, ← mul_assoc,
          ← Real.rpow_add hn_pos, show 1 - γ + γ = 1 by ring, Real.rpow_one]
  have hF_nat : (fun n : ℕ ↦ expectedVertexSum f (n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * f (n : ℝ) / (1 - γ)) := by
    have h1 := ((Asymptotics.isEquivalent_iff_tendsto_one
      (hrhs_top.eventually_ne_atTop 0)).mp hsum_nat).add
      (tendsto_const_nhds (x := 1 - f 1) |>.div_atTop hrhs_top)
    rw [add_zero] at h1
    refine Asymptotics.isEquivalent_of_tendsto_one <|
      h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only [Pi.div_apply]; rw [← add_div, expectedVertexSum_natCast f hn]; congr 1
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]; push_cast; ring
  have hF_floor : expectedVertexSum f ~[atTop] (fun r : ℝ ↦ (⌊r⌋₊ : ℝ) * f (⌊r⌋₊ : ℝ) / (1 - γ)) :=
    (hF_nat.comp_tendsto tendsto_nat_floor_atTop).congr_left <|
      (eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦ (expectedVertexSum_eq_floor f hr).symm
  have hfloor_id : (fun r : ℝ ↦ (⌊r⌋₊ : ℝ)) ~[atTop] id := by
    have hlim : Tendsto (fun r : ℝ ↦ 1 - r⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    refine Asymptotics.isEquivalent_of_tendsto_one <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ (div_le_one hr).mpr (Nat.floor_le hr.le))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp only [Pi.div_apply, id_eq]; rw [show 1 - r⁻¹ = (r - 1) / r by field_simp [hr.ne']]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one r]) hr.le
  have hf_floor : (fun r : ℝ ↦ f (⌊r⌋₊ : ℝ)) ~[atTop] f := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hc_lim := (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ hr.ne')).mp hfloor_id
    have hpow_lim : Tendsto (fun r : ℝ ↦ ((⌊r⌋₊ : ℝ) / r) ^ (-γ)) atTop (𝓝 1) := by
      simpa using hc_lim.rpow_const (p := -γ) (Or.inl one_ne_zero)
    have hdiff :
        Tendsto (fun r : ℝ ↦ f (⌊r⌋₊ : ℝ) / f r - ((⌊r⌋₊ : ℝ) / r) ^ (-γ)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := eventually_atTop.mp ((eventually_ge_atTop (2 : ℝ)).and <|
        Metric.tendstoUniformlyOn_iff.mp
          (hfc_rv.tendstoUniformlyOn_div hfc_meas (by norm_num : (0 : ℝ) < 1 / 2) (b := 1)) ε hε)
      refine ⟨R, fun r hr ↦ ?_⟩
      obtain ⟨hr2, hu⟩ := hR r hr; have hr0 : 0 < r := by linarith
      have hfl_pos : (0 : ℝ) < ⌊r⌋₊ :=
        Nat.cast_pos.mpr (Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ r)))
      have hstep := hu ((⌊r⌋₊ : ℝ) / r)
        ⟨(div_le_div_iff₀ two_pos hr0).mpr (by linarith [Nat.lt_floor_add_one r]),
          (div_le_one hr0).mpr (Nat.floor_le hr0.le)⟩
      rw [div_mul_cancel₀ _ hr0.ne', clampedEdgeStep_of_pos f hfl_pos,
        clampedEdgeStep_of_pos f hr0, Real.dist_eq, abs_sub_comm] at hstep
      simpa [Real.dist_eq] using hstep
    have hsum := hdiff.add hpow_lim; rw [zero_add] at hsum
    exact hsum.congr fun _ ↦ by dsimp only [Pi.div_apply]; ring
  exact hF_floor.trans <|
    (((hfloor_id.mul hf_floor).div (Asymptotics.IsEquivalent.refl (u := fun _ ↦ 1 - γ)))
      |>.congr_right (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply, Pi.div_apply, id_eq]; ring))

/-- Regular variation of index $1 - \gamma$ for `expectedVertexSum f` when $\gamma < 1$. -/
theorem IsRVEdgeStep.isRegularlyVarying_expectedVertexSum {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) :
    Asymptotics.IsRegularlyVarying (expectedVertexSum f) (1 - γ) := by
  have h1 : Asymptotics.IsRegularlyVarying
      (fun r : ℝ ↦ (1 / (1 - γ)) * (r ^ (1 : ℝ) * f r)) (0 + (1 + -γ)) :=
    (Asymptotics.isSlowlyVarying_const (one_div_pos.mpr (by linarith))).isRegularlyVarying.mul <|
      (Asymptotics.isRegularlyVarying_rpow 1).mul hf.2.2
  exact ((by simpa [sub_eq_add_neg] using h1 :
    Asymptotics.IsRegularlyVarying (fun r : ℝ ↦ (1 / (1 - γ)) * (r ^ (1 : ℝ) * f r)) (1 - γ)).congr
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by dsimp only; rw [Real.rpow_one, mul_assoc]))
    |>.of_isEquivalent (hf.isEquivalent_expectedVertexSum hγ1)

/-- Deterministic $2^{k^2}$ subsequence squeeze: if $a : \mathbb{N} \to \mathbb{R}$ is eventually
at least $1$, monotone on $[t_0, \infty)$, and satisfies
$\lim_{k \to \infty} \frac{\log a(2^{k^2})}{k^2 \log 2} = L$, then
$\lim_{t \to \infty} \frac{\log a(t)}{\log t} = L$. -/
theorem tendsto_log_div_log_of_subseq_two_pow_sq {a : ℕ → ℝ} {t₀ : ℕ} {L : ℝ}
    (ha1 : ∀ᶠ t in atTop, 1 ≤ a t) (hmono : MonotoneOn a (Ici t₀))
    (hsub : Tendsto (fun k : ℕ ↦ Real.log (a (2 ^ (k ^ 2))) / ((k : ℝ) ^ 2 * Real.log 2))
      atTop (𝓝 L)) :
    Tendsto (fun t : ℕ ↦ Real.log (a t) / Real.log (t : ℝ)) atTop (𝓝 L) := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ha1
  let K₀ : ℕ := max 2 (max t₀ T₁); let κ : ℕ → ℕ := fun t ↦ Nat.sqrt (Nat.log 2 t)
  have hκ_top : Tendsto κ atTop atTop := tendsto_atTop_atTop.mpr fun M ↦
    ⟨2 ^ (M ^ 2), fun t ht ↦ by
      simpa [κ, sq] using Nat.sqrt_le_sqrt (Nat.le_log_of_pow_le one_lt_two ht)⟩
  have hrat_succ : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).pow 2
    refine h1.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    dsimp only; congr 1; push_cast; field_simp [hk_pos.ne']
  have hrat_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 1) := by
    simpa only [inv_one] using (hrat_succ.inv₀ one_ne_zero).congr fun _ ↦ by rw [← inv_pow, inv_div]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let low : ℕ → ℝ := fun k ↦ Real.log (a (2 ^ (k ^ 2))) / (((k + 1 : ℕ) : ℝ) ^ 2 * Real.log 2)
  let high : ℕ → ℝ := fun k ↦ Real.log (a (2 ^ ((k + 1) ^ 2))) / ((k : ℝ) ^ 2 * Real.log 2)
  have hlow_seq : Tendsto low atTop (𝓝 L) := by
    have h := hsub.mul hrat_inv; rw [mul_one] at h
    refine h.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [low]; rw [div_pow]; field_simp [hk0, hk1, hlog2_pos.ne']
  have hhigh_seq : Tendsto high atTop (𝓝 L) := by
    have h := (hsub.comp (tendsto_add_atTop_nat 1)).mul hrat_succ; rw [mul_one] at h
    refine h.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_apply, high]; rw [div_pow]; field_simp [hk0, hk1, hlog2_pos.ne']
  have hbracket : ∀ᶠ t in atTop, low (κ t) ≤ Real.log (a t) / Real.log (t : ℝ) ∧
      Real.log (a t) / Real.log (t : ℝ) ≤ high (κ t) := by
    filter_upwards [hκ_top.eventually_ge_atTop K₀, eventually_ge_atTop 2] with t hκt ht2
    set k := κ t
    have hk_pos : (0 : ℝ) < k :=
      Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le ((le_max_left 2 _).trans hκt))
    have hpow_le_t : 2 ^ (k ^ 2) ≤ t :=
      Nat.pow_le_of_le_log (by omega) (by simpa [k, κ, sq] using Nat.sqrt_le (Nat.log 2 t))
    have ht_lt_pow : t < 2 ^ ((k + 1) ^ 2) :=
      Nat.lt_pow_of_log_lt one_lt_two (by simpa [k, κ, sq] using Nat.lt_succ_sqrt (Nat.log 2 t))
    have hk_le_pow : k ≤ 2 ^ (k ^ 2) :=
      (Nat.le_self_pow (by norm_num : 2 ≠ 0) k).trans Nat.lt_two_pow_self.le
    have ht0_le : t₀ ≤ 2 ^ (k ^ 2) :=
      ((le_max_left t₀ T₁).trans (le_max_right 2 _)).trans (hκt.trans hk_le_pow)
    have ha_k_ge1 : 1 ≤ a (2 ^ (k ^ 2)) :=
      hT₁ _ ((((le_max_right t₀ T₁).trans (le_max_right 2 _)).trans hκt).trans hk_le_pow)
    have ha_le_at := hmono ht0_le (ht0_le.trans hpow_le_t) hpow_le_t
    have hat_le_a1 :=
      hmono (ht0_le.trans hpow_le_t) (ht0_le.trans (hpow_le_t.trans ht_lt_pow.le)) ht_lt_pow.le
    have hlog_ge : (k : ℝ) ^ 2 * Real.log 2 ≤ Real.log (t : ℝ) := by
      rw [show (k : ℝ) ^ 2 * Real.log 2 = Real.log ((2 ^ (k ^ 2) : ℕ) : ℝ) by
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hpow_le_t)
    have hlog_le : Real.log (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * Real.log 2 := by
      rw [show ((k + 1 : ℕ) : ℝ) ^ 2 * Real.log 2 = Real.log ((2 ^ ((k + 1) ^ 2) : ℕ) : ℝ) by
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < t)) (by exact_mod_cast ht_lt_pow.le)
    have hden_pos : 0 < (k : ℝ) ^ 2 * Real.log 2 := by positivity
    have hlog_t_pos : 0 < Real.log (t : ℝ) := hden_pos.trans_le hlog_ge
    exact ⟨(div_le_div_of_nonneg_left (Real.log_nonneg ha_k_ge1) hlog_t_pos hlog_le).trans
      (div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le ha_k_ge1) ha_le_at)
        hlog_t_pos.le),
      (div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le (ha_k_ge1.trans ha_le_at))
        hat_le_a1) hlog_t_pos.le).trans
        (div_le_div_of_nonneg_left (Real.log_nonneg ((ha_k_ge1.trans ha_le_at).trans hat_le_a1))
          hden_pos hlog_ge)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow_seq.comp hκ_top) (hhigh_seq.comp hκ_top)
    (hbracket.mono fun _ h ↦ h.1) (hbracket.mono fun _ h ↦ h.2)

end Papers.arxiv_2307_03732
