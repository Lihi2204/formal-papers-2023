module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cholaquidis, Leonardo Moreno, and Beatriz Pateiro-López, "On standardness: estimation of
the standardness constant and decidability aspects" (earlier version: "On standardness and the
non-estimability of certain functionals of a set"), arXiv:2306.16295,
https://arxiv.org/abs/2306.16295. Original paper copyright (c) 2023-2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_16295/README.md. -/

public import Papers.arxiv_2306_16295.Defs

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Support

/-!
# The Standardness Constant, Condition `(H1)`, and Geometric Formulas

Formalization of the positive results in Section 3 (`\label{sec-back}`, lines 279–345) and their
proofs in Appendix A (lines 602–657) of Cholaquidis, Moreno, and Pateiro-López, *On standardness:
estimation of the standardness constant and decidability aspects* (`arXiv:2306.16295v3`,
`arxiv_13_09_24.tex`), with the rolling-ball uniform constant
theorems in `Papers/arxiv_2306_16295/RollingBallStandardness.lean` and companion sharpness
counterexamples in `Papers/arxiv_2306_16295/StandardnessCounterexamples.lean`:

- Identification of the standardness constant $\Upsilon(S, \nu)$ with the small-radius infimum
  limit $\delta_{\mathrm{est}}$ under condition `(H1)`, together with standardness of
  $S = \mathrm{supp}(\nu)$ (`SatisfiesH1.isStandardWith_and_standardnessConstant_eq`).
- Joint continuity of $(x, r) \mapsto \nu(\overline{B}(x, r))$ on $S \times (0, \infty)$ when
  spheres centered in $S$ are $\nu$-null, and attainment of the minimum ball mass on compact sets
  (`continuousOn_measureReal_closedBall`, `exists_mem_argMin_closedBall_of_isCompact`).
- Unconditional standardness with respect to Lebesgue measure and continuous positive densities on
  compact sets with positive boundary ball-density limit, and exact formulas under convexity
  (`isStandardWith_volume_of_frontier_lim`,
  `isStandardWith_of_frontier_lim_and_density_lower_bound`,
  `satisfiesH1_and_standardnessConstant_of_convex_withDensity`,
  `satisfiesH1_and_standardnessConstant_uniform_of_convex`).

## Main declarations

- `Papers.arxiv_2306_16295.SatisfiesH1.isStandardWith_and_standardnessConstant_eq`,
  `Papers.arxiv_2306_16295.SatisfiesH1.isStandardWith`,
  `Papers.arxiv_2306_16295.SatisfiesH1.standardnessConstant_pos`,
  `Papers.arxiv_2306_16295.SatisfiesH1.tendsto_ballRatioInf_standardnessConstant`,
  `Papers.arxiv_2306_16295.SatisfiesH1.tendsto_discrepancyOmega_zero`.
- `Papers.arxiv_2306_16295.continuousOn_measureReal_closedBall_of_sphere_null`,
  `Papers.arxiv_2306_16295.continuousOn_measureReal_closedBall`,
  `Papers.arxiv_2306_16295.exists_mem_argMin_closedBall_of_isCompact`.
- `Papers.arxiv_2306_16295.isStandardWith_volume_of_frontier_lim`,
  `Papers.arxiv_2306_16295.isStandardWith_of_frontier_lim_and_density_lower_bound`,
  `Papers.arxiv_2306_16295.isStandardWith_uniform_of_frontier_lim`,
  `Papers.arxiv_2306_16295.exists_frontier_lim_of_isCompact_convex`,
  `Papers.arxiv_2306_16295.satisfiesH1_and_standardnessConstant_of_convex_withDensity`,
  `Papers.arxiv_2306_16295.satisfiesH1_and_standardnessConstant_uniform_of_convex`.

## Source correspondence

From `arxiv_13_09_24.tex`:
- Section 3, `\label{lemaleo}` (lines 306–311, proof lines 602–618):
  `Papers.arxiv_2306_16295.SatisfiesH1.isStandardWith_and_standardnessConstant_eq`,
  `Papers.arxiv_2306_16295.SatisfiesH1.isStandardWith`,
  `Papers.arxiv_2306_16295.SatisfiesH1.tendsto_ballRatioInf_standardnessConstant`.
- Section 3, `\label{lemauxst}` (lines 322–324):
  `Papers.arxiv_2306_16295.continuousOn_measureReal_closedBall`,
  `Papers.arxiv_2306_16295.exists_mem_argMin_closedBall_of_isCompact`.
- Section 3, `\label{lemgeo}` and `\label{coro1}` (lines 327–345, proof lines 621–657):
  `Papers.arxiv_2306_16295.isStandardWith_volume_of_frontier_lim`,
  `Papers.arxiv_2306_16295.isStandardWith_of_frontier_lim_and_density_lower_bound`,
  `Papers.arxiv_2306_16295.isStandardWith_uniform_of_frontier_lim`,
  `Papers.arxiv_2306_16295.satisfiesH1_and_standardnessConstant_of_convex_withDensity`,
  `Papers.arxiv_2306_16295.satisfiesH1_and_standardnessConstant_uniform_of_convex`.

## Formalization Notes

1. In `\label{lemgeo}` (line 334, proof line 651) and `\label{coro1}` (line 344) of
   `arXiv:2306.16295v3`, replacing a minimizing sequence $x_n \in S$ converging to
   $x^* \in \partial S$ by its limit inside $\overline{B}(x_n, r_n)$ requires geometric control
   near the boundary (such as convexity of $S$). Here the standardness conclusions are proved
   unconditionally for all compact $S$, and condition `(H1)` together with the exact formulas are
   proved for compact convex $S$; the non-convex compact counterexample is formalized in
   `Papers/arxiv_2306_16295/StandardnessCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16295

open EuclideanGeometry Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

/-! ### 1. Condition `(H1)` and Identification of the Standardness Constant -/

section ConditionH1

variable {d : ℕ}

private lemma measure_closedBall_inter_support (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ν (Metric.closedBall x r ∩ ν.support) = ν (Metric.closedBall x r) := by
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  have hsub : Metric.closedBall x r ⊆ (Metric.closedBall x r ∩ ν.support) ∪ ν.supportᶜ :=
    fun y hy ↦ by by_cases h : y ∈ ν.support <;> simp [h, hy]
  calc ν (Metric.closedBall x r)
      ≤ ν (Metric.closedBall x r ∩ ν.support) + ν ν.supportᶜ :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = ν (Metric.closedBall x r ∩ ν.support) := by rw [Measure.measure_compl_support, add_zero]

private lemma measureReal_closedBall_inter_support (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ν.real (Metric.closedBall x r ∩ ν.support) = ν.real (Metric.closedBall x r) := by
  rw [measureReal_def, measureReal_def, measure_closedBall_inter_support]

private lemma support_nonempty_of_isProbabilityMeasure (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] : ν.support.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcompl : ν ν.supportᶜ = 0 := Measure.measure_compl_support
  rw [hemp, Set.compl_empty, measure_univ] at hcompl
  exact one_ne_zero hcompl

private lemma bddBelow_ballRatio_image (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    BddBelow ((fun x ↦ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d)) '' S) :=
  ⟨0, Set.forall_mem_image.mpr fun _ _ ↦
    div_nonneg measureReal_nonneg (mul_pos (pow_pos hr d) (unitBallVol_pos d)).le⟩

/-- If $S = \mathrm{supp}(\nu)$ for a Borel probability measure $\nu$ on $\mathbb{R}^d$ ($d \ge 1$)
and $\lim_{r \to 0^+} \inf_{x \in S} \nu(\overline{B}(x, r)) / (r^d \omega_d) =
\delta_{\mathrm{est}} > 0$, then $S$ is standard with respect to $\nu$ and
$\Upsilon(S, \nu) = \delta_{\mathrm{est}}$. -/
theorem SatisfiesH1.isStandardWith_and_standardnessConstant_eq [NeZero d]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] {δ_est : ℝ}
    (hδ : 0 < δ_est) (hlim : Tendsto (ballRatioInf ν.support ν) (𝓝[>] 0) (𝓝 δ_est)) :
    IsStandardWith ν.support ν ∧ standardnessConstant ν.support ν = δ_est := by
  have hne : ν.support.Nonempty := support_nonempty_of_isProbabilityMeasure ν
  have hadm_of_lt : ∀ δ' : ℝ, 0 < δ' → δ' < δ_est →
      ∃ lam > 0, ∀ x ∈ ν.support, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
        ENNReal.ofReal δ' * volume (Metric.closedBall x ε) ≤
          ν (Metric.closedBall x ε ∩ ν.support) := by
    intro δ' hδ' hlt
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.mp ((tendsto_order.mp hlim).1 δ' hlt)
    refine ⟨η / 2, half_pos hη, fun x hx ε hε hε_le ↦ ?_⟩
    have hinf_gt : δ' < ballRatioInf ν.support ν ε :=
      hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]; linarith, hε⟩
    rw [ballRatioInf_def] at hinf_gt
    have hle_x : δ' ≤ ν.real (Metric.closedBall x ε) / (ε ^ d * unitBallVol d) :=
      hinf_gt.le.trans (csInf_le (bddBelow_ballRatio_image ν.support ν hε)
        (Set.mem_image_of_mem _ hx))
    have hvol_pos : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε d) (unitBallVol_pos d)
    rw [volume_closedBall_euclidean x hε.le, ← ENNReal.ofReal_mul hδ'.le,
      ← ofReal_measureReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_closedBall_inter_support ν x ε ▸ (le_div_iff₀ hvol_pos).mp hle_x)
  obtain ⟨lam_half, hlam_half, h_half⟩ := hadm_of_lt (δ_est / 2) (half_pos hδ) (half_lt_self hδ)
  refine ⟨isStandardWith_iff.mpr ⟨Measure.isClosed_support.measurableSet, lam_half, hlam_half,
    δ_est / 2, half_pos hδ, h_half⟩, ?_⟩
  rw [standardnessConstant_def]
  set P : Set ℝ := {δ : ℝ | 0 < δ ∧ ∃ lam > 0, ∀ x ∈ ν.support, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
    ENNReal.ofReal δ * volume (Metric.closedBall x ε) ≤ ν (Metric.closedBall x ε ∩ ν.support)}
  have hupper : ∀ δ ∈ P, δ ≤ δ_est := by
    rintro δ ⟨hδ_pos, lam, hlam, h⟩
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hlam] with r ⟨hr₀, hr₁⟩
    rw [ballRatioInf_def]
    refine le_csInf (hne.image _) (Set.forall_mem_image.mpr fun x hx ↦ ?_)
    have h1 := h x hx r hr₀ hr₁.le
    rw [volume_closedBall_euclidean x hr₀.le, ← ENNReal.ofReal_mul hδ_pos.le,
      measure_closedBall_inter_support] at h1
    have hvol_pos : 0 < r ^ d * unitBallVol d := mul_pos (pow_pos hr₀ d) (unitBallVol_pos d)
    have h2 := ENNReal.toReal_mono (measure_ne_top ν _) h1
    rw [ENNReal.toReal_ofReal (mul_nonneg hδ_pos.le hvol_pos.le), ← measureReal_def] at h2
    exact (le_div_iff₀ hvol_pos).mpr h2
  refine le_antisymm (csSup_le ⟨δ_est / 2, half_pos hδ, lam_half, hlam_half, h_half⟩ hupper) ?_
  by_contra! hlt
  have hsup_nn : 0 ≤ sSup P := Real.sSup_nonneg fun _ h ↦ h.1.le
  obtain ⟨lam', hlam', h'⟩ := hadm_of_lt ((sSup P + δ_est) / 2) (by linarith) (by linarith)
  linarith [le_csSup ⟨δ_est, hupper⟩ ⟨show 0 < (sSup P + δ_est) / 2 by linarith, lam', hlam', h'⟩]

/-- Under condition `(H1)`, the support $\mathrm{supp}(\nu)$ of a Borel probability measure $\nu$
on $\mathbb{R}^d$ ($d \ge 1$) is standard with respect to $\nu$. -/
theorem SatisfiesH1.isStandardWith [NeZero d] {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (h : SatisfiesH1 ν) : IsStandardWith ν.support ν := by
  obtain ⟨δ, hδ, hlim⟩ := satisfiesH1_iff.mp h
  exact (SatisfiesH1.isStandardWith_and_standardnessConstant_eq hδ hlim).1

/-- Under condition `(H1)`, the standardness constant $\Upsilon(\mathrm{supp}(\nu), \nu)$ is
strictly positive. -/
theorem SatisfiesH1.standardnessConstant_pos [NeZero d] {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (h : SatisfiesH1 ν) : 0 < standardnessConstant ν.support ν := by
  obtain ⟨δ, hδ, hlim⟩ := satisfiesH1_iff.mp h
  rwa [(SatisfiesH1.isStandardWith_and_standardnessConstant_eq hδ hlim).2]

/-- Under condition `(H1)`,
$\inf_{x \in \mathrm{supp}(\nu)} \nu(\overline{B}(x, r)) / (r^d \omega_d)$ converges to
$\Upsilon(\mathrm{supp}(\nu), \nu)$ as $r \to 0^+$. -/
theorem SatisfiesH1.tendsto_ballRatioInf_standardnessConstant [NeZero d]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (h : SatisfiesH1 ν) :
    Tendsto (ballRatioInf ν.support ν) (𝓝[>] 0) (𝓝 (standardnessConstant ν.support ν)) := by
  obtain ⟨δ, hδ, hlim⟩ := satisfiesH1_iff.mp h
  rwa [(SatisfiesH1.isStandardWith_and_standardnessConstant_eq hδ hlim).2]

/-- Under condition `(H1)`, the bias discrepancy $\Omega(r)$ on $S = \mathrm{supp}(\nu)$ converges
to $0$ as $r \to 0^+$. -/
theorem SatisfiesH1.tendsto_discrepancyOmega_zero [NeZero d]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (h : SatisfiesH1 ν) :
    Tendsto (discrepancyOmega ν.support ν) (𝓝[>] 0) (𝓝 0) := by
  have hlim := h.tendsto_ballRatioInf_standardnessConstant
  have heq : discrepancyOmega ν.support ν =ᶠ[𝓝[>] 0]
      fun r ↦ |ballRatioInf ν.support ν r - standardnessConstant ν.support ν| := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [discrepancyOmega_def, ballRatioInf_def]
    have hfun : (fun x ↦ ν.real (Metric.closedBall x r ∩ ν.support) /
        volume.real (Metric.closedBall x r)) =
        fun x ↦ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d) :=
      funext fun x ↦ by
        rw [measureReal_closedBall_inter_support, volume_real_closedBall_euclidean x hr.le]
    rw [hfun]
  refine Tendsto.congr' heq.symm ?_
  have hsub := hlim.sub_const (standardnessConstant ν.support ν)
  rw [sub_self] at hsub
  simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp hsub

end ConditionH1

/-! ### 2. Continuity of Closed-Ball Mass and Attainment on Compact Sets -/

section ContinuityOfBallMass

variable {d : ℕ}

private lemma continuousAt_measureReal_closedBall_of_sphere_null
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hsph : ν (Metric.sphere x r) = 0) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ν.real (Metric.closedBall p.1 p.2))
      (x, r) := by
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ Metric.closedBall x (r + 1 / ((k : ℝ) + 1))
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ Metric.ball x (r - 1 / ((k : ℝ) + 1))
  have hA_anti : Antitone A := fun m n hmn ↦
    Metric.closedBall_subset_closedBall (add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) r)
  have hB_mono : Monotone B := fun m n hmn ↦
    Metric.ball_subset_ball (sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) r)
  have hA_inter : (⋂ k : ℕ, A k) = Metric.closedBall x r := by
    ext y; simp only [A, Set.mem_iInter, Metric.mem_closedBall]
    refine ⟨fun hy ↦ ?_, fun hy k ↦ hy.trans (le_add_of_nonneg_right (by positivity))⟩
    have hlim_rhs : Tendsto (fun k : ℕ ↦ r + 1 / ((k : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_rhs hy
  have hB_union : (⋃ k : ℕ, B k) = Metric.ball x r := by
    ext y; simp only [B, Set.mem_iUnion, Metric.mem_ball]
    refine ⟨fun ⟨k, hk⟩ ↦ hk.trans_le (sub_le_self r (by positivity)), fun hy ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
    exact ⟨k, by linarith⟩
  have hball_eq_closed : ν (Metric.ball x r) = ν (Metric.closedBall x r) := by
    refine le_antisymm (measure_mono Metric.ball_subset_closedBall) ?_
    rw [← Metric.ball_union_sphere]
    exact (measure_union_le _ _).trans_eq (by rw [hsph, add_zero])
  have hA_lim : Tendsto (fun k ↦ ν.real (A k)) atTop (𝓝 (ν.real (Metric.closedBall x r))) := by
    have h := hA_inter ▸ tendsto_measure_iInter_atTop
      (fun k ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
      hA_anti ⟨0, measure_ne_top ν _⟩
    exact ((ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp h).congr fun _ ↦ rfl
  have hB_lim : Tendsto (fun k ↦ ν.real (B k)) atTop (𝓝 (ν.real (Metric.closedBall x r))) := by
    have h := hball_eq_closed ▸ hB_union ▸ tendsto_measure_iUnion_atTop (μ := ν) hB_mono
    exact ((ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp h).congr fun _ ↦ rfl
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hA_lim ε hε
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hB_lim ε hε
  have h₁ := Real.dist_eq _ _ ▸ hk₁ k₁ le_rfl
  have h₂ := Real.dist_eq _ _ ▸ hk₂ k₂ le_rfl
  set η₁ : ℝ := 1 / ((k₁ : ℝ) + 1)
  set η₂ : ℝ := 1 / ((k₂ : ℝ) + 1)
  set δ : ℝ := min (η₁ / 2) (η₂ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (x, r) hδ_pos] with q hq
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
  obtain ⟨hqx, hqr⟩ := hq
  rw [Real.dist_eq] at hqr ⊢
  have hsub_right : Metric.closedBall q.1 q.2 ⊆ A k₁ := fun y hy ↦ by
    rw [Metric.mem_closedBall] at hy ⊢
    linarith [dist_triangle y q.1 x, (abs_lt.mp hqr).2, min_le_left (η₁ / 2) (η₂ / 2)]
  have hsub_left : B k₂ ⊆ Metric.closedBall q.1 q.2 := fun y hy ↦ by
    rw [Metric.mem_ball] at hy; rw [Metric.mem_closedBall]
    linarith [dist_triangle y x q.1, dist_comm x q.1, (abs_lt.mp hqr).1,
      min_le_right (η₁ / 2) (η₂ / 2)]
  exact abs_lt.mpr
    ⟨by linarith [(abs_lt.mp h₂).1, measureReal_mono hsub_left (measure_ne_top ν _)],
     by linarith [(abs_lt.mp h₁).2, measureReal_mono hsub_right (measure_ne_top ν _)]⟩

/-- For any finite Borel measure $\nu$ on $\mathbb{R}^d$ and $S \subseteq \mathbb{R}^d$ such that
all spheres centered in $S$ have $\nu$-measure zero, $(x, r) \mapsto \nu(\overline{B}(x, r))$ is
continuous on $S \times (0, \infty)$. -/
theorem continuousOn_measureReal_closedBall_of_sphere_null
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] (hsph : ∀ x ∈ S, ∀ r > 0, ν (Metric.sphere x r) = 0) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ν.real (Metric.closedBall p.1 p.2))
      (S ×ˢ Set.Ioi 0) :=
  fun p ⟨hx, hr⟩ ↦
    (continuousAt_measureReal_closedBall_of_sphere_null (hsph p.1 hx p.2 hr)).continuousWithinAt

/-- For any finite Borel measure $\nu$ on $\mathbb{R}^d$ ($d \ge 1$) and $S \subseteq \mathbb{R}^d$
such that $\nu(\partial \overline{B}(x, r)) = 0$ for all $x \in S$ and $r > 0$, the closed-ball
mass $(x, r) \mapsto \nu(\overline{B}(x, r))$ is continuous on $S \times (0, \infty)$. -/
theorem continuousOn_measureReal_closedBall [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν]
    (hfront : ∀ x ∈ S, ∀ r > 0, ν (frontier (Metric.closedBall x r)) = 0) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ν.real (Metric.closedBall p.1 p.2))
      (S ×ˢ Set.Ioi 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by infer_instance
  exact continuousOn_measureReal_closedBall_of_sphere_null fun x hx r hr ↦
    frontier_closedBall x hr.ne' ▸ hfront x hx r hr

/-- On a nonempty compact set $S \subseteq \mathbb{R}^d$ ($d \ge 1$), if
$\nu(\partial \overline{B}(x, r)) = 0$ for all $x \in S$ at radius $r > 0$, then the infimum in
`ballRatioInf S ν r` is attained at some $x_r \in S$. -/
theorem exists_mem_argMin_closedBall_of_isCompact [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] (hS : IsCompact S) (hne : S.Nonempty) {r : ℝ} (hr : 0 < r)
    (hfront : ∀ x ∈ S, ν (frontier (Metric.closedBall x r)) = 0) :
    ∃ x_r ∈ S, (∀ x ∈ S, ν.real (Metric.closedBall x_r r) ≤ ν.real (Metric.closedBall x r)) ∧
      ballRatioInf S ν r = ν.real (Metric.closedBall x_r r) / (r ^ d * unitBallVol d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by infer_instance
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ν.real (Metric.closedBall x r))
      S := fun x hx ↦
    (ContinuousAt.comp (g := fun p ↦ ν.real (Metric.closedBall p.1 p.2))
      (f := fun y : EuclideanSpace ℝ (Fin d) ↦ (y, r))
      (continuousAt_measureReal_closedBall_of_sphere_null
        (frontier_closedBall x hr.ne' ▸ hfront x hx))
      (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  obtain ⟨x_r, hx_r, hmin⟩ := hS.exists_isMinOn hne hcont
  refine ⟨x_r, hx_r, fun x hx ↦ hmin hx, ?_⟩
  rw [ballRatioInf_def]
  have hvol_pos : 0 < r ^ d * unitBallVol d := mul_pos (pow_pos hr d) (unitBallVol_pos d)
  exact le_antisymm
    (csInf_le (bddBelow_ballRatio_image S ν hr) (Set.mem_image_of_mem _ hx_r))
    (le_csInf (hne.image _) (Set.forall_mem_image.mpr fun x hx ↦
      div_le_div_of_nonneg_right (hmin hx) hvol_pos.le))

end ContinuityOfBallMass

/-! ### 3. Boundary Limits, Continuous Densities, and Convexity -/

section BoundaryLimitsAndConvexity

variable {d : ℕ}

private lemma exists_segment_mem_frontier {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsClosed S) {x z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hz : z ∉ S) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, (1 - t) • x + t • z ∈ frontier S := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • z
  have hγ : Continuous γ := by fun_prop
  let T : Set ℝ := Set.Icc 0 1 ∩ γ ⁻¹' S
  have hT_closed : IsClosed T := isClosed_Icc.inter (hS.preimage hγ)
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hx⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup T
  have ht₀_mem : t₀ ∈ T := hT_closed.csSup_mem ⟨0, h0T⟩ hT_bdd
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ hz (by simpa [γ, h1] using ht₀_mem.2)
  refine ⟨t₀, ⟨ht₀_mem.1.1, ht₀_lt⟩, ?_⟩
  rw [frontier_eq_closure_inter_closure, hS.closure_eq]
  refine ⟨ht₀_mem.2, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  set δ : ℝ := min ((1 - t₀) / 2) (ε / (‖z - x‖ + 1))
  have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr ht₀_lt)) (div_pos hε (by positivity))
  have ht_Icc : t₀ + δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht₀_mem.1.1], by linarith [min_le_left ((1 - t₀) / 2) (ε / (‖z - x‖ + 1))]⟩
  have hnotT : t₀ + δ ∉ T := fun hm ↦ (lt_add_of_pos_right t₀ hδ_pos).not_ge (le_csSup hT_bdd hm)
  refine ⟨γ (t₀ + δ), fun hm ↦ hnotT ⟨ht_Icc, hm⟩, ?_⟩
  have hdiff : γ t₀ - γ (t₀ + δ) = -(δ • (z - x)) := by
    simp only [γ, sub_smul, one_smul, add_smul, smul_sub]; abel
  rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le]
  calc δ * ‖z - x‖ ≤ (ε / (‖z - x‖ + 1)) * ‖z - x‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith [norm_nonneg (z - x)]

private lemma exists_mem_frontier_norm_sub_le {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsClosed S) {x z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hz : z ∉ S) :
    ∃ y ∈ frontier S, ‖y - x‖ ≤ ‖z - x‖ := by
  obtain ⟨t, ⟨ht₀, ht₁⟩, hy⟩ := exists_segment_mem_frontier hS hx hz
  refine ⟨(1 - t) • x + t • z, hy, ?_⟩
  have hdiff : (1 - t) • x + t • z - x = t • (z - x) := by
    simp only [sub_smul, one_smul, smul_sub]; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg ht₀]
  exact mul_le_of_le_one_left (norm_nonneg _) ht₁.le

private lemma frontier_nonempty_of_isCompact_nonempty [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S) (hne : S.Nonempty) :
    (frontier S).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall x₀
  set M : ℝ := max R 0 + 1
  have hM_gt : R < M := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  have hM_pos : 0 < M := lt_of_le_of_lt (le_max_right R 0) (lt_add_one _)
  let z : EuclideanSpace ℝ (Fin d) := x₀ + M • EuclideanSpace.single 0 1
  have hz : z ∉ S := fun hzS ↦ by
    have hdist : dist z x₀ ≤ R := Metric.mem_closedBall.mp (hR hzS)
    rw [dist_eq_norm, show z - x₀ = M • EuclideanSpace.single 0 1 by simp [z],
      norm_smul, Real.norm_of_nonneg hM_pos.le, PiLp.norm_single, norm_one, mul_one] at hdist
    linarith
  obtain ⟨y, hy, -⟩ := exists_mem_frontier_norm_sub_le hS.isClosed hx₀ hz
  exact ⟨y, hy⟩

private lemma bddBelow_frontier_vol_ratio (S : Set (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) :
    BddBelow ((fun x ↦ volume.real (Metric.closedBall x r ∩ S) / (r ^ d * unitBallVol d)) ''
      frontier S) :=
  ⟨0, Set.forall_mem_image.mpr fun _ _ ↦
    div_nonneg measureReal_nonneg (mul_pos (pow_pos hr d) (unitBallVol_pos d)).le⟩

/-- If $S \subseteq \mathbb{R}^d$ ($d \ge 1$) is compact and
$\mathcal{L}_{\partial S} = \lim_{r \to 0^+} \inf_{x \in \partial S}
\mu(\overline{B}(x, r) \cap S) / (r^d \omega_d) > 0$,
then $S$ is standard with respect to $d$-dimensional Lebesgue measure (`volume`). -/
theorem isStandardWith_volume_of_frontier_lim [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    (hL : ∃ L > 0, Tendsto (fun r ↦ sInf ((fun x ↦ volume.real (Metric.closedBall x r ∩ S) /
      (r ^ d * unitBallVol d)) '' frontier S)) (𝓝[>] 0) (𝓝 L)) :
    IsStandardWith S volume := by
  obtain ⟨L, hL_pos, hlim⟩ := hL
  obtain ⟨η, hη, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((tendsto_order.mp hlim).1 (3 * L / 4) (by linarith))
  set δ : ℝ := min (1 / (2 : ℝ) ^ d) (3 * L / (2 : ℝ) ^ (d + 2))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine isStandardWith_iff.mpr ⟨hS.isClosed.measurableSet, η, hη, δ, hδ,
    fun x hx ε hε hε_le ↦ ?_⟩
  set r : ℝ := ε / 2 with hr_def
  have hr : 0 < r := half_pos hε
  have hε_eq : ε = 2 * r := by ring
  by_cases hsub : Metric.closedBall x r ⊆ S
  · refine le_trans ?_ (measure_mono
      (Set.subset_inter (Metric.closedBall_subset_closedBall (by linarith)) hsub))
    rw [volume_closedBall_euclidean x hε.le, volume_closedBall_euclidean x hr.le,
      ← ENNReal.ofReal_mul hδ.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvol : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε d) (unitBallVol_pos d)
    calc δ * (ε ^ d * unitBallVol d)
        ≤ (1 / (2 : ℝ) ^ d) * ((2 * r) ^ d * unitBallVol d) := by
          rw [← hε_eq]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hvol.le
      _ = r ^ d * unitBallVol d := by rw [mul_pow]; field_simp
  · obtain ⟨z, hzB, hzS⟩ := Set.not_subset.mp hsub
    obtain ⟨y, hy_fr, hyx⟩ := exists_mem_frontier_norm_sub_le hS.isClosed hx hzS
    have hyx_r : ‖y - x‖ ≤ r := hyx.trans (dist_eq_norm z x ▸ Metric.mem_closedBall.mp hzB)
    have hinc : Metric.closedBall y r ∩ S ⊆ Metric.closedBall x ε ∩ S := fun w ⟨hwB, hwS⟩ ↦
      ⟨Metric.mem_closedBall.mpr <| by
        rw [Metric.mem_closedBall, dist_eq_norm] at hwB; rw [dist_eq_norm]
        calc ‖w - x‖ ≤ ‖w - y‖ + ‖y - x‖ := dist_eq_norm w x ▸ dist_triangle w y x
          _ ≤ r + r := add_le_add hwB hyx_r
          _ = ε := by ring, hwS⟩
    have hr_in : r ∈ Metric.ball (0 : ℝ) η ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]; linarith, hr⟩
    have hle_y : 3 * L / 4 ≤ volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d) :=
      (hball hr_in).le.trans
        (csInf_le (bddBelow_frontier_vol_ratio S hr) (Set.mem_image_of_mem _ hy_fr))
    have hr_vol : 0 < r ^ d * unitBallVol d := mul_pos (pow_pos hr d) (unitBallVol_pos d)
    have hfin : volume (Metric.closedBall y r ∩ S) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt hS.measure_lt_top).ne
    refine le_trans ?_ (measure_mono hinc)
    rw [volume_closedBall_euclidean x hε.le, ← ENNReal.ofReal_mul hδ.le, ← ofReal_measureReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvol : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε d) (unitBallVol_pos d)
    calc δ * (ε ^ d * unitBallVol d)
        ≤ (3 * L / (2 : ℝ) ^ (d + 2)) * ((2 * r) ^ d * unitBallVol d) := by
          rw [← hε_eq]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hvol.le
      _ = (3 * L / 4) * (r ^ d * unitBallVol d) := by rw [pow_add, mul_pow]; field_simp; ring
      _ ≤ volume.real (Metric.closedBall y r ∩ S) := (le_div_iff₀ hr_vol).mp hle_y

/-- If $S \subseteq \mathbb{R}^d$ ($d \ge 1$) is compact with positive boundary ball-density limit
and $\nu$ dominates $c \cdot \mu|_S$ for some $c > 0$, then $S$ is standard with respect to
$\nu$. -/
theorem isStandardWith_of_frontier_lim_and_density_lower_bound [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    (hL : ∃ L > 0, Tendsto (fun r ↦ sInf ((fun x ↦ volume.real (Metric.closedBall x r ∩ S) /
      (r ^ d * unitBallVol d)) '' frontier S)) (𝓝[>] 0) (𝓝 L))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ} (hc : 0 < c)
    (hν : ENNReal.ofReal c • volume.restrict S ≤ ν) :
    IsStandardWith S ν := by
  obtain ⟨hm, lam, hlam, δ, hδ, hstd⟩ :=
    isStandardWith_iff.mp (isStandardWith_volume_of_frontier_lim hS hL)
  refine isStandardWith_iff.mpr ⟨hm, lam, hlam, c * δ, mul_pos hc hδ, fun x hx ε hε hε_le ↦ ?_⟩
  rw [ENNReal.ofReal_mul hc.le, mul_assoc]
  calc ENNReal.ofReal c * (ENNReal.ofReal δ * volume (Metric.closedBall x ε))
      ≤ ENNReal.ofReal c * volume (Metric.closedBall x ε ∩ S) := by
        gcongr; exact hstd x hx ε hε hε_le
    _ = (ENNReal.ofReal c • volume.restrict S) (Metric.closedBall x ε ∩ S) := by
        rw [smul_apply, smul_eq_mul,
          Measure.restrict_apply (Metric.isClosed_closedBall.measurableSet.inter hm),
          Set.inter_assoc, Set.inter_self]
    _ ≤ ν (Metric.closedBall x ε ∩ S) := hν _

private lemma volume_pos_and_uniform_support [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S) (hne : S.Nonempty)
    (hstd : IsStandardWith S volume) :
    let ν := (volume S)⁻¹ • volume.restrict S
    0 < volume S ∧ volume S < ⊤ ∧ (volume.restrict S).support = S ∧
      IsProbabilityMeasure ν ∧ ν.support = S := by
  intro ν
  obtain ⟨_, lam, hlam, δ, hδ, h⟩ := isStandardWith_iff.mp hstd
  have hball_pos : ∀ x ∈ S, ∀ r > 0, 0 < volume (Metric.ball x r ∩ S) := fun x hx r hr ↦ by
    set ε : ℝ := min (r / 2) lam
    have hε : 0 < ε := lt_min (half_pos hr) hlam
    have hpos : 0 < ENNReal.ofReal δ * volume (Metric.closedBall x ε) := by
      rw [volume_closedBall_euclidean x hε.le]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne'
        (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hε d) (unitBallVol_pos d))).ne'
    exact hpos.trans_le ((h x hx ε hε (min_le_right _ _)).trans
      (measure_mono (Set.inter_subset_inter_left S
        (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr))))))
  obtain ⟨x₀, hx₀⟩ := hne
  have hvol_pos : 0 < volume S :=
    (hball_pos x₀ hx₀ 1 zero_lt_one).trans_le (measure_mono Set.inter_subset_right)
  have hvol_lt : volume S < ⊤ := hS.measure_lt_top
  have hsupp_rest : (volume.restrict S).support = S := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · refine Measure.support_subset_of_isClosed hS.isClosed (ae_iff.mpr ?_)
      change volume.restrict S Sᶜ = 0
      rw [Measure.restrict_apply hS.isClosed.isOpen_compl.measurableSet, Set.compl_inter_self,
        measure_empty]
    · rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
      exact (hball_pos x hx r hr).trans_le
        ((Measure.restrict_apply Metric.isOpen_ball.measurableSet).symm.trans_le
          (measure_mono hsub))
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [smul_apply, Measure.restrict_apply .univ, Set.univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt.ne]⟩
  have hsupp : ν.support = S := by
    rw [Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.mpr hvol_lt.ne), hsupp_rest]
  exact ⟨hvol_pos, hvol_lt, hsupp_rest, hprob, hsupp⟩

private lemma nonempty_of_frontier_lim {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    (hL : ∃ L > 0, Tendsto (fun r ↦ sInf ((fun x ↦ volume.real (Metric.closedBall x r ∩ S) /
      (r ^ d * unitBallVol d)) '' frontier S)) (𝓝[>] 0) (𝓝 L)) :
    (frontier S).Nonempty ∧ S.Nonempty := by
  obtain ⟨L, hL_pos, hlim⟩ := hL
  have hfr : (frontier S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp only [hemp, Set.image_empty, Real.sInf_empty] at hlim
    linarith [tendsto_nhds_unique hlim tendsto_const_nhds]
  exact ⟨hfr, hfr.mono (frontier_subset_closure.trans hS.isClosed.closure_eq.subset)⟩

/-- Unconditional first claim of the uniform-distribution corollary: if $S \subseteq \mathbb{R}^d$
($d \ge 1$) is compact with positive boundary ball-density limit, then $0 < \mu(S) < \infty$ and
$\nu = \mu|_S / \mu(S)$ is a Borel probability measure with $\mathrm{supp}(\nu) = S$ for which $S$
is standard with respect to $\nu$. -/
theorem isStandardWith_uniform_of_frontier_lim [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    (hL : ∃ L > 0, Tendsto (fun r ↦ sInf ((fun x ↦ volume.real (Metric.closedBall x r ∩ S) /
      (r ^ d * unitBallVol d)) '' frontier S)) (𝓝[>] 0) (𝓝 L)) :
    let ν := (volume S)⁻¹ • volume.restrict S
    0 < volume S ∧ volume S < ⊤ ∧ IsProbabilityMeasure ν ∧ ν.support = S ∧ IsStandardWith S ν := by
  intro ν
  obtain ⟨hvol_pos, hvol_lt, _, hprob, hsupp⟩ :=
    volume_pos_and_uniform_support hS (nonempty_of_frontier_lim hS hL).2
      (isStandardWith_volume_of_frontier_lim hS hL)
  have hc_pos : 0 < (volume.real S)⁻¹ := inv_pos.mpr (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne)
  have hle : ENNReal.ofReal (volume.real S)⁻¹ • volume.restrict S ≤ ν := by
    rw [measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne),
      ENNReal.ofReal_toReal hvol_lt.ne]
  exact ⟨hvol_pos, hvol_lt, hprob, hsupp,
    isStandardWith_of_frontier_lim_and_density_lower_bound hS hL hc_pos hle⟩

private lemma weighted_frontier_antitone_and_tendsto [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hfr : (frontier S).Nonempty) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : ContinuousOn g S) (hg_nn : ∀ x ∈ S, 0 ≤ g x) :
    let B := fun r : ℝ ↦ sInf ((fun y ↦ g y * (volume.real (Metric.closedBall y r ∩ S) /
      (r ^ d * unitBallVol d))) '' frontier S)
    AntitoneOn B (Set.Ioi 0) ∧ BddAbove (B '' Set.Ioi 0) ∧
      Tendsto B (𝓝[>] 0) (𝓝 (sSup (B '' Set.Ioi 0))) := by
  intro B
  have hfr_sub : frontier S ⊆ S := frontier_subset_closure.trans hS.isClosed.closure_eq.subset
  have hbdd_below : ∀ {r : ℝ}, 0 < r →
      BddBelow ((fun y ↦ g y * (volume.real (Metric.closedBall y r ∩ S) /
        (r ^ d * unitBallVol d))) '' frontier S) := fun {r} hr ↦
    ⟨0, Set.forall_mem_image.mpr fun y hy ↦ mul_nonneg (hg_nn y (hfr_sub hy))
      (div_nonneg measureReal_nonneg (mul_pos (pow_pos hr d) (unitBallVol_pos d)).le)⟩
  have hanti : AntitoneOn B (Set.Ioi 0) := by
    intro r₁ (hr₁ : 0 < r₁) r₂ (hr₂ : 0 < r₂) hle
    refine le_csInf (hfr.image _) (Set.forall_mem_image.mpr fun y hy ↦ ?_)
    have hyS : y ∈ S := hfr_sub hy
    set c : ℝ := r₁ / r₂
    have hc_pos : 0 < c := div_pos hr₁ hr₂
    have hc_le : c ≤ 1 := (div_le_one hr₂).mpr hle
    have hhom_sub : AffineMap.homothety y c '' (Metric.closedBall y r₂ ∩ S) ⊆
        Metric.closedBall y r₁ ∩ S := by
      rintro _ ⟨z, ⟨hzB, hzS⟩, rfl⟩
      rw [AffineMap.homothety_apply]
      rw [Metric.mem_closedBall, dist_eq_norm] at hzB
      refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
      · rw [dist_eq_norm, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg hc_pos.le]
        exact (mul_le_mul_of_nonneg_left hzB hc_pos.le).trans_eq (div_mul_cancel₀ r₁ hr₂.ne')
      · have hcomb : c • (z -ᵥ y) +ᵥ y = (1 - c) • y + c • z := by
          rw [vsub_eq_sub, vadd_eq_add]; simp only [smul_sub, sub_smul, one_smul]; abel
        exact hcomb ▸ hconv hyS hzS (sub_nonneg.mpr hc_le) hc_pos.le (sub_add_cancel 1 c)
    have hmeas := measure_mono (μ := volume) hhom_sub
    rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hc_pos d)] at hmeas
    have hfin₁ : volume (Metric.closedBall y r₁ ∩ S) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt hS.measure_lt_top).ne
    have hreal := ENNReal.toReal_mono hfin₁ hmeas
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hc_pos d).le,
      ← measureReal_def, ← measureReal_def] at hreal
    have hrat_le : volume.real (Metric.closedBall y r₂ ∩ S) / (r₂ ^ d * unitBallVol d) ≤
        volume.real (Metric.closedBall y r₁ ∩ S) / (r₁ ^ d * unitBallVol d) := by
      have hv₁ : 0 < r₁ ^ d * unitBallVol d := mul_pos (pow_pos hr₁ d) (unitBallVol_pos d)
      have hv₂ : 0 < r₂ ^ d * unitBallVol d := mul_pos (pow_pos hr₂ d) (unitBallVol_pos d)
      rw [div_le_div_iff₀ hv₂ hv₁]
      have hpow : c ^ d * r₂ ^ d = r₁ ^ d := by rw [← mul_pow, div_mul_cancel₀ r₁ hr₂.ne']
      calc volume.real (Metric.closedBall y r₂ ∩ S) * (r₁ ^ d * unitBallVol d)
          = (c ^ d * volume.real (Metric.closedBall y r₂ ∩ S)) * (r₂ ^ d * unitBallVol d) := by
            rw [← hpow]; ring
        _ ≤ volume.real (Metric.closedBall y r₁ ∩ S) * (r₂ ^ d * unitBallVol d) :=
            mul_le_mul_of_nonneg_right hreal hv₂.le
    exact (csInf_le (hbdd_below hr₂) (Set.mem_image_of_mem _ hy)).trans
      (mul_le_mul_of_nonneg_left hrat_le (hg_nn y hyS))
  obtain ⟨M, hM⟩ := (hS.image_of_continuousOn hg_cont).bddAbove
  obtain ⟨y₀, hy₀⟩ := hfr
  have hbdd_above : BddAbove (B '' Set.Ioi 0) :=
    ⟨M, Set.forall_mem_image.mpr fun r (hr : 0 < r) ↦ by
      have hle1 : volume.real (Metric.closedBall y₀ r ∩ S) / (r ^ d * unitBallVol d) ≤ 1 := by
        rw [div_le_one (mul_pos (pow_pos hr d) (unitBallVol_pos d)),
          ← volume_real_closedBall_euclidean y₀ hr.le]
        exact measureReal_mono Set.inter_subset_left measure_closedBall_lt_top.ne
      calc B r ≤ g y₀ * (volume.real (Metric.closedBall y₀ r ∩ S) / (r ^ d * unitBallVol d)) :=
            csInf_le (hbdd_below hr) (Set.mem_image_of_mem _ hy₀)
        _ ≤ g y₀ * 1 := mul_le_mul_of_nonneg_left hle1 (hg_nn y₀ (hfr_sub hy₀))
        _ ≤ M := by rw [mul_one]; exact hM (Set.mem_image_of_mem g (hfr_sub hy₀))⟩
  refine ⟨hanti, hbdd_above, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨r₀, hr₀ : 0 < r₀, rfl⟩, hr₀_gt⟩ :=
    (lt_csSup_iff hbdd_above ⟨B 1, Set.mem_image_of_mem B zero_lt_one⟩).mp
      (sub_lt_self (sSup (B '' Set.Ioi 0)) hε)
  refine ⟨r₀, hr₀, fun r hr_pos hr_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [hanti hr_pos hr₀ hr_dist.le],
    by linarith [le_csSup hbdd_above (Set.mem_image_of_mem B hr_pos)]⟩

/-- Every compact convex set $S \subseteq \mathbb{R}^d$ ($d \ge 1$) with nonempty interior
automatically satisfies the positive boundary ball-density limit hypothesis
$0 < \mathcal{L}_{\partial S} < \infty$. -/
theorem exists_frontier_lim_of_isCompact_convex [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hint : (interior S).Nonempty) :
    ∃ L > 0, Tendsto (fun r ↦ sInf ((fun x ↦ volume.real (Metric.closedBall x r ∩ S) /
      (r ^ d * unitBallVol d)) '' frontier S)) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨p, hp⟩ := hint
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
  set ρ : ℝ := ρ₀ / 2
  have hρ : 0 < ρ := half_pos hρ₀
  have hpB : Metric.closedBall p ρ ⊆ S :=
    (Metric.closedBall_subset_ball (half_lt_self hρ₀)).trans (hball₀.trans interior_subset)
  have hfr : (frontier S).Nonempty :=
    frontier_nonempty_of_isCompact_nonempty hS ⟨p, interior_subset hp⟩
  obtain ⟨_, hbdd, hlim⟩ := weighted_frontier_antitone_and_tendsto hS hconv hfr
    (g := fun _ ↦ 1) continuousOn_const (fun _ _ ↦ zero_le_one)
  simp only [one_mul] at hbdd hlim
  refine ⟨_, ?_, hlim⟩
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall p
  set D : ℝ := max R 0 + 1
  set r₁ : ℝ := D + ρ
  have hr₁ : 0 < r₁ := add_pos (lt_of_le_of_lt (le_max_right R 0) (lt_add_one _)) hρ
  have hlow : (ρ / r₁) ^ d ≤ sInf ((fun y ↦ volume.real (Metric.closedBall y r₁ ∩ S) /
      (r₁ ^ d * unitBallVol d)) '' frontier S) := by
    refine le_csInf (hfr.image _) (Set.forall_mem_image.mpr fun y hy ↦ ?_)
    have hyS : y ∈ S := (frontier_subset_closure.trans hS.isClosed.closure_eq.subset) hy
    have hyp : ‖y - p‖ ≤ D :=
      (dist_eq_norm y p ▸ Metric.mem_closedBall.mp (hR hyS)).trans
        ((le_max_left R 0).trans (le_add_of_nonneg_right zero_le_one))
    have hinc : Metric.closedBall p ρ ⊆ Metric.closedBall y r₁ ∩ S := fun z hzB ↦
      ⟨Metric.mem_closedBall.mpr <| by
        rw [Metric.mem_closedBall, dist_eq_norm] at hzB; rw [dist_eq_norm]
        calc ‖z - y‖ ≤ ‖z - p‖ + ‖p - y‖ := dist_eq_norm z y ▸ dist_triangle z p y
          _ ≤ ρ + D := add_le_add hzB (norm_sub_rev y p ▸ hyp)
          _ = r₁ := add_comm ρ D, hpB hzB⟩
    have hvol : ρ ^ d * unitBallVol d ≤ volume.real (Metric.closedBall y r₁ ∩ S) :=
      volume_real_closedBall_euclidean p hρ.le ▸ measureReal_mono hinc
        (((measure_mono Set.inter_subset_right).trans_lt hS.measure_lt_top).ne)
    rw [div_pow, le_div_iff₀ (mul_pos (pow_pos hr₁ d) (unitBallVol_pos d))]
    calc ρ ^ d / r₁ ^ d * (r₁ ^ d * unitBallVol d)
        = ρ ^ d * unitBallVol d := by field_simp [hr₁.ne']
      _ ≤ volume.real (Metric.closedBall y r₁ ∩ S) := hvol
  exact (pow_pos (div_pos hρ hr₁) d).trans_le
    (hlow.trans (le_csSup hbdd (Set.mem_image_of_mem _ hr₁)))

private lemma ray_frontier_domination_of_convex {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsCompact S) (hconv : Convex ℝ S) {p : EuclideanSpace ℝ (Fin d)} {ρ D : ℝ}
    (hρ : 0 < ρ) (hpB : Metric.closedBall p ρ ⊆ S) (hD_bound : ∀ y ∈ S, ‖y - p‖ ≤ D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) {r : ℝ} (hr₀ : 0 < r) (hrρ : r < ρ)
    (hnot_sub : ¬ Metric.closedBall x r ⊆ S) :
    ∃ y ∈ frontier S, ‖x - y‖ ≤ (D / ρ) * r ∧
      volume (Metric.closedBall y r ∩ S) ≤ volume (Metric.closedBall x r ∩ S) := by
  have hxp_ne : x ≠ p := fun heq ↦
    hnot_sub (heq ▸ (Metric.closedBall_subset_closedBall hrρ.le).trans hpB)
  have hxp_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp_ne)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ p + s • (x - p)
  have hγ_cont : Continuous γ := by fun_prop
  let T : Set ℝ := Set.Ici 0 ∩ γ ⁻¹' S
  have hT_closed : IsClosed T := isClosed_Ici.inter (hS.isClosed.preimage hγ_cont)
  have h1T : (1 : ℝ) ∈ T := ⟨zero_le_one, by simpa [γ] using hx⟩
  have hT_bdd : BddAbove T := ⟨D / ‖x - p‖, fun s ⟨hs₀, hsS⟩ ↦ by
    rw [le_div_iff₀ hxp_pos]
    have h := hD_bound (γ s) hsS
    rwa [show γ s - p = s • (x - p) by simp [γ], norm_smul, Real.norm_of_nonneg hs₀] at h⟩
  set s₀ : ℝ := sSup T
  have hs₀_mem : s₀ ∈ T := hT_closed.csSup_mem ⟨1, h1T⟩ hT_bdd
  have hs₀_ge : 1 ≤ s₀ := le_csSup hT_bdd h1T
  have hs₀_pos : 0 < s₀ := zero_lt_one.trans_le hs₀_ge
  set y : EuclideanSpace ℝ (Fin d) := γ s₀
  have hyS : y ∈ S := hs₀_mem.2
  have hy_fr : y ∈ frontier S := by
    rw [frontier_eq_closure_inter_closure, hS.isClosed.closure_eq]
    refine ⟨hyS, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
    set δ : ℝ := ε / (‖x - p‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hnotT : s₀ + δ ∉ T := fun hm ↦ (lt_add_of_pos_right s₀ hδ).not_ge (le_csSup hT_bdd hm)
    refine ⟨γ (s₀ + δ), fun hm ↦ hnotT ⟨add_nonneg hs₀_mem.1 hδ.le, hm⟩, ?_⟩
    rw [dist_eq_norm, show y - γ (s₀ + δ) = -(δ • (x - p)) by dsimp [y, γ]; rw [add_smul]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    exact lt_add_of_pos_right _ zero_lt_one |> mul_lt_mul_of_pos_left <| hε
  set t : ℝ := s₀⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hs₀_pos
  have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ hs₀_ge
  have hx_comb : (1 - t) • p + t • y = x := by
    dsimp [y, γ]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hs₀_pos.ne', one_smul, sub_smul, one_smul]; abel
  have ht_gap : (1 - t) * ρ ≤ r := by
    by_contra! hgt
    have h1t_pos : 0 < 1 - t := pos_of_mul_pos_left (hr₀.trans hgt) hρ.le
    refine hnot_sub fun z hzB ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hzB
    set q : EuclideanSpace ℝ (Fin d) := p + (1 - t)⁻¹ • (z - x)
    have hqB : q ∈ Metric.closedBall p ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm, show q - p = (1 - t)⁻¹ • (z - x) by simp [q],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t_pos.le)]
      exact (mul_le_mul_of_nonneg_left (hzB.trans hgt.le) (inv_nonneg.mpr h1t_pos.le)).trans_eq
        (inv_mul_cancel_left₀ h1t_pos.ne' ρ)
    have hz_comb : (1 - t) • q + t • y = z := by
      dsimp [q]
      rw [smul_add, smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul,
        show (1 - t) • p + (z - x) + t • y = ((1 - t) • p + t • y) + (z - x) by abel, hx_comb,
        add_sub_cancel]
    exact hz_comb ▸ hconv (hpB hqB) hyS h1t_pos.le ht_pos.le (sub_add_cancel 1 t)
  have hxy_norm : ‖x - y‖ ≤ (D / ρ) * r := by
    have hxy_eq : x - y = (1 - t) • (p - y) := by
      rw [← hx_comb]; simp only [sub_smul, one_smul, smul_sub]; abel
    rw [hxy_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le), norm_sub_rev]
    calc (1 - t) * ‖y - p‖ ≤ (r / ρ) * D :=
          mul_le_mul ((le_div_iff₀ hρ).mpr ht_gap) (hD_bound y hyS)
            (norm_nonneg _) (div_pos hr₀ hρ).le
      _ = (D / ρ) * r := by ring
  have hpre_sub : (fun w ↦ w + (y - x)) ⁻¹' (Metric.closedBall y r ∩ S) ⊆
      Metric.closedBall x r ∩ S := by
    intro u ⟨huB, huS⟩
    set z := u + (y - x)
    have hzy : z - y = u - x := by dsimp [z]; abel
    have hz_eq : z = y + (u - x) := by dsimp [z]; abel
    have hzB : ‖z - y‖ ≤ r := dist_eq_norm z y ▸ Metric.mem_closedBall.mp huB
    refine ⟨Metric.mem_closedBall.mpr (dist_eq_norm u x ▸ hzy ▸ hzB), ?_⟩
    have hpw : p + (z - y) ∈ S := hpB <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hzB.trans hrρ.le
    have hcomb : (1 - t) • (p + (z - y)) + t • z = u := by
      rw [hzy, hz_eq, smul_add, smul_add, add_add_add_comm, hx_comb, ← add_smul,
        sub_add_cancel, one_smul, add_sub_cancel]
    exact hcomb ▸ hconv hpw huS (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
  exact ⟨y, hy_fr, hxy_norm,
    (measure_preimage_add_right volume (y - x) (Metric.closedBall y r ∩ S)).symm.trans_le
      (measure_mono hpre_sub)⟩

private lemma withDensity_closedBall_le {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsCompact S) {f : EuclideanSpace ℝ (Fin d) → ℝ} (x : EuclideanSpace ℝ (Fin d))
    (r : ℝ) {b : ℝ} (hb : 0 ≤ b) (hfb : ∀ t ∈ Metric.closedBall x r ∩ S, f t ≤ b) :
    ((volume.restrict S).withDensity fun t ↦ ENNReal.ofReal (f t)).real (Metric.closedBall x r) ≤
      b * volume.real (Metric.closedBall x r ∩ S) := by
  have hB : MeasurableSet (Metric.closedBall x r) := Metric.isClosed_closedBall.measurableSet
  have hfin : volume (Metric.closedBall x r ∩ S) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt hS.measure_lt_top).ne
  have hupp : ((volume.restrict S).withDensity fun t ↦ ENNReal.ofReal (f t))
      (Metric.closedBall x r) ≤ ENNReal.ofReal b * volume (Metric.closedBall x r ∩ S) := by
    rw [withDensity_apply _ hB, Measure.restrict_restrict hB, ← setLIntegral_const]
    exact setLIntegral_mono' (hB.inter hS.isClosed.measurableSet)
      fun t ht ↦ ENNReal.ofReal_le_ofReal (hfb t ht)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hupp
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb, ← measureReal_def, ← measureReal_def] at h

private lemma isFiniteMeasure_withDensity_of_isCompact {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsCompact S) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f S) :
    IsFiniteMeasure ((volume.restrict S).withDensity fun t ↦ ENNReal.ofReal (f t)) := by
  obtain ⟨M, hM⟩ := (hS.image_of_continuousOn hf_cont).bddAbove
  refine ⟨?_⟩
  rw [withDensity_apply _ .univ, Measure.restrict_univ]
  refine (setLIntegral_mono' hS.isClosed.measurableSet fun t ht ↦ ENNReal.ofReal_le_ofReal
    ((hM (Set.mem_image_of_mem f ht)).trans (le_max_left M 0))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.measure_lt_top

private lemma le_withDensity_closedBall {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsCompact S) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f S)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ t ∈ Metric.closedBall x r ∩ S, a ≤ f t) :
    a * volume.real (Metric.closedBall x r ∩ S) ≤
      ((volume.restrict S).withDensity fun t ↦ ENNReal.ofReal (f t)).real
        (Metric.closedBall x r) := by
  have hfin := isFiniteMeasure_withDensity_of_isCompact hS hf_cont
  have hB : MeasurableSet (Metric.closedBall x r) := Metric.isClosed_closedBall.measurableSet
  have hlow : ENNReal.ofReal a * volume (Metric.closedBall x r ∩ S) ≤
      ((volume.restrict S).withDensity fun t ↦ ENNReal.ofReal (f t)) (Metric.closedBall x r) := by
    rw [withDensity_apply _ hB, Measure.restrict_restrict hB, ← setLIntegral_const]
    exact setLIntegral_mono' (hB.inter hS.isClosed.measurableSet)
      fun t ht ↦ ENNReal.ofReal_le_ofReal (hfa t ht)
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hlow
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ← measureReal_def, ← measureReal_def] at h

private lemma tendsto_ballRatioInf_convex_withDensity [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hfr : (frontier S).Nonempty) {p : EuclideanSpace ℝ (Fin d)} {ρ D : ℝ} (hρ : 0 < ρ)
    (hpB : Metric.closedBall p ρ ⊆ S) (hD : 0 < D) (hD_bound : ∀ y ∈ S, ‖y - p‖ ≤ D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f S) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ x ∈ S, c ≤ f x) {L_f : ℝ}
    (hBf_lim : Tendsto (fun r ↦ sInf ((fun x ↦ f x * (volume.real (Metric.closedBall x r ∩ S) /
      (r ^ d * unitBallVol d))) '' frontier S)) (𝓝[>] 0) (𝓝 L_f)) :
    let ν := (volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (f x))
    Tendsto (ballRatioInf S ν) (𝓝[>] 0) (𝓝 (min L_f (sInf (f '' S)))) := by
  intro ν
  have hne : S.Nonempty := ⟨p, hpB (Metric.mem_closedBall_self hρ.le)⟩
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_of_isCompact hS hf_cont
  obtain ⟨x_min, hx_min, hf_min⟩ := hS.exists_isMinOn hne hf_cont
  set m_f : ℝ := sInf (f '' S)
  have hmf_eq : m_f = f x_min := le_antisymm
    (csInf_le ⟨c, Set.forall_mem_image.mpr fun x hx ↦ hfc x hx⟩ (Set.mem_image_of_mem f hx_min))
    (le_csInf (hne.image f) (Set.forall_mem_image.mpr fun x hx ↦ hf_min hx))
  have hmf_pos : 0 < m_f := hmf_eq ▸ hc.trans_le (hfc x_min hx_min)
  set B_f := fun r : ℝ ↦ sInf ((fun x ↦ f x * (volume.real (Metric.closedBall x r ∩ S) /
    (r ^ d * unitBallVol d))) '' frontier S)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set ε' : ℝ := min (ε / 2) (c / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos hc)
  obtain ⟨δ_u, hδ_u, hunif⟩ :=
    Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hf_cont) ε' hε'
  obtain ⟨η_B, hη_B, hB_close⟩ := Metric.tendsto_nhdsWithin_nhds.mp hBf_lim (ε / 2) (half_pos hε)
  refine ⟨min ρ (min η_B (δ_u / (1 + D / ρ))),
    lt_min hρ (lt_min hη_B (div_pos hδ_u (by positivity))), fun r hr₀ hr_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hr₀] at hr_dist
  have hr_ρ : r < ρ := hr_dist.trans_le (min_le_left _ _)
  have hr_η : r < η_B := hr_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_δu : (1 + D / ρ) * r < δ_u := by
    have hlt := hr_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hlt
  have hr_lt_δu : r < δ_u := by
    linarith [mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_pos hD hρ).le : 1 ≤ 1 + D / ρ)
      hr₀.le]
  have hBf_dist : |B_f r - L_f| < ε / 2 := by
    simpa [Real.dist_eq] using hB_close hr₀ (by rwa [Real.dist_eq, sub_zero, abs_of_pos hr₀])
  have hv_pos : 0 < r ^ d * unitBallVol d := mul_pos (pow_pos hr₀ d) (unitBallVol_pos d)
  have hrat_le_one : ∀ z : EuclideanSpace ℝ (Fin d),
      volume.real (Metric.closedBall z r ∩ S) / (r ^ d * unitBallVol d) ≤ 1 := fun z ↦ by
    rw [div_le_one hv_pos, ← volume_real_closedBall_euclidean z hr₀.le]
    exact measureReal_mono Set.inter_subset_left measure_closedBall_lt_top.ne
  have hupper_mf : ballRatioInf S ν r ≤ m_f + ε' := by
    rw [ballRatioInf_def]
    refine (csInf_le (bddBelow_ballRatio_image S ν hr₀) (Set.mem_image_of_mem _ hx_min)).trans ?_
    have hup := withDensity_closedBall_le (f := f) (b := f x_min + ε') hS x_min r
      (by linarith [hmf_pos, hmf_eq, hε']) fun t ⟨htB, htS⟩ ↦ by
        have hd := Real.dist_eq _ _ ▸
          hunif t htS x_min hx_min ((Metric.mem_closedBall.mp htB).trans_lt hr_lt_δu)
        linarith [(abs_lt.mp hd).2]
    calc ν.real (Metric.closedBall x_min r) / (r ^ d * unitBallVol d)
        ≤ (f x_min + ε') * (volume.real (Metric.closedBall x_min r ∩ S) /
            (r ^ d * unitBallVol d)) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hup hv_pos.le
      _ ≤ (f x_min + ε') * 1 := by
          gcongr; exacts [by linarith [hmf_pos, hmf_eq, hε'], hrat_le_one _]
      _ = m_f + ε' := by rw [mul_one, hmf_eq]
  have hupper_Lf : ballRatioInf S ν r ≤ B_f r + ε' := by
    have hsub_fr : ∀ y ∈ frontier S, ballRatioInf S ν r - ε' ≤
        f y * (volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d)) := fun y hy ↦ by
      have hyS : y ∈ S := (frontier_subset_closure.trans hS.isClosed.closure_eq.subset) hy
      have hle_y : ballRatioInf S ν r ≤ ν.real (Metric.closedBall y r) / (r ^ d * unitBallVol d) :=
        ballRatioInf_def S ν r ▸ csInf_le (bddBelow_ballRatio_image S ν hr₀)
          (Set.mem_image_of_mem _ hyS)
      have hup := withDensity_closedBall_le (f := f) (b := f y + ε') hS y r
        (by linarith [hfc y hyS, hc, hε']) fun t ⟨htB, htS⟩ ↦ by
          have hd := Real.dist_eq _ _ ▸
            hunif t htS y hyS ((Metric.mem_closedBall.mp htB).trans_lt hr_lt_δu)
          linarith [(abs_lt.mp hd).2]
      have h1 : ν.real (Metric.closedBall y r) / (r ^ d * unitBallVol d) ≤
          f y * (volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d)) + ε' := by
        calc ν.real (Metric.closedBall y r) / (r ^ d * unitBallVol d)
            ≤ (f y + ε') * (volume.real (Metric.closedBall y r ∩ S) /
                (r ^ d * unitBallVol d)) := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hup hv_pos.le
          _ = f y * (volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d)) +
                ε' * (volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d)) := by ring
          _ ≤ f y * (volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d)) +
                ε' * 1 := by gcongr; exact hrat_le_one y
          _ = f y * (volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d)) + ε' := by
              rw [mul_one]
      linarith
    linarith [le_csInf (hfr.image _) (Set.forall_mem_image.mpr hsub_fr)]
  have hlower : min L_f m_f - ε < ballRatioInf S ν r := by
    have hpt : ∀ x ∈ S, min (B_f r - ε') m_f ≤
        ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d) := fun x hx ↦ by
      by_cases hsub : Metric.closedBall x r ⊆ S
      · have hlo := le_withDensity_closedBall hS hf_cont x r hmf_pos.le
          fun t ⟨_, htS⟩ ↦ hmf_eq ▸ hf_min htS
        rw [Set.inter_eq_left.mpr hsub, volume_real_closedBall_euclidean x hr₀.le] at hlo
        exact (min_le_right _ _).trans ((le_div_iff₀ hv_pos).mpr hlo)
      · obtain ⟨y, hy_fr, hxy, hvol_le⟩ :=
          ray_frontier_domination_of_convex hS hconv hρ hpB hD_bound hx hr₀ hr_ρ hsub
        have hyS : y ∈ S := (frontier_subset_closure.trans hS.isClosed.closure_eq.subset) hy_fr
        have hfy_sub : 0 ≤ f y - ε' := by linarith [hfc y hyS, min_le_right (ε / 2) (c / 2)]
        have hlo := le_withDensity_closedBall hS hf_cont x r hfy_sub fun t ⟨htB, htS⟩ ↦ by
          have hty : dist t y < δ_u := by
            rw [dist_eq_norm]
            calc ‖t - y‖ ≤ ‖t - x‖ + ‖x - y‖ := dist_eq_norm t y ▸ dist_triangle t x y
              _ ≤ r + (D / ρ) * r :=
                  add_le_add (dist_eq_norm t x ▸ Metric.mem_closedBall.mp htB) hxy
              _ = (1 + D / ρ) * r := by ring
              _ < δ_u := hr_δu
          have hd := Real.dist_eq _ _ ▸ hunif t htS y hyS hty
          linarith [(abs_lt.mp hd).1]
        have hvol_real_le :
            volume.real (Metric.closedBall y r ∩ S) ≤ volume.real (Metric.closedBall x r ∩ S) :=
          ENNReal.toReal_mono
            (((measure_mono Set.inter_subset_right).trans_lt hS.measure_lt_top).ne) hvol_le
        have hB_le_y : B_f r ≤
            f y * (volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d)) :=
          csInf_le ⟨0, Set.forall_mem_image.mpr fun q hq ↦
            mul_nonneg (hc.le.trans (hfc q ((frontier_subset_closure.trans
              hS.isClosed.closure_eq.subset) hq)))
              (div_nonneg measureReal_nonneg hv_pos.le)⟩ (Set.mem_image_of_mem _ hy_fr)
        refine (min_le_left _ _).trans ?_
        calc B_f r - ε'
            ≤ f y * (volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d)) -
                ε' * (volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d)) :=
              sub_le_sub hB_le_y (by simpa using mul_le_mul_of_nonneg_left (hrat_le_one y) hε'.le)
          _ = (f y - ε') *
                (volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d)) := by ring
          _ ≤ (f y - ε') *
                (volume.real (Metric.closedBall x r ∩ S) / (r ^ d * unitBallVol d)) := by
              gcongr
          _ = ((f y - ε') * volume.real (Metric.closedBall x r ∩ S)) /
                (r ^ d * unitBallVol d) := (mul_div_assoc _ _ _).symm
          _ ≤ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d) :=
              div_le_div_of_nonneg_right hlo hv_pos.le
    rw [ballRatioInf_def]
    have hcs := le_csInf (hne.image _) (Set.forall_mem_image.mpr hpt)
    have hε'_lt : ε' ≤ ε / 2 := min_le_left _ _
    rcases le_total (B_f r - ε') m_f with hmin_eq | hmin_eq
    · rw [min_eq_left hmin_eq] at hcs; linarith [min_le_left L_f m_f, (abs_lt.mp hBf_dist).1]
    · rw [min_eq_right hmin_eq] at hcs; linarith [min_le_right L_f m_f, hε]
  have hupper : ballRatioInf S ν r < min L_f m_f + ε := by
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    rcases le_total L_f m_f with hmin_eq | hmin_eq
    · rw [min_eq_left hmin_eq]; linarith [hupper_Lf, (abs_lt.mp hBf_dist).2]
    · rw [min_eq_right hmin_eq]; linarith [hupper_mf, hε]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Repaired continuous-density formula under convexity: let $S \subseteq \mathbb{R}^d$ ($d \ge 1$)
be compact and convex with positive boundary ball-density limit $\mathcal{L}_{\partial S} > 0$, and
let $\nu$ be a Borel probability measure supported on $S$ with density $f$ continuous and bounded
below by $c > 0$ on $S$. Then $\mathrm{supp}(\nu) = S$, $S$ is standard with respect to $\nu$,
condition `(H1)` holds, the weighted boundary limit
$\mathcal{L}_{\partial S, f} = \lim_{r \to 0^+} \inf_{x \in \partial S}
f(x) \mu(\overline{B}(x, r) \cap S) / (r^d \omega_d)$
exists in $(0, \infty)$, and
$\Upsilon(S, \nu) = \min\{\mathcal{L}_{\partial S, f}, \inf_{x \in S} f(x)\}$. -/
theorem satisfiesH1_and_standardnessConstant_of_convex_withDensity [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hL : ∃ L > 0, Tendsto (fun r ↦ sInf ((fun x ↦ volume.real (Metric.closedBall x r ∩ S) /
      (r ^ d * unitBallVol d)) '' frontier S)) (𝓝[>] 0) (𝓝 L))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f S)
    (hf_pos : ∃ c > 0, ∀ x ∈ S, c ≤ f x)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ν.support = S ∧ IsStandardWith S ν ∧ SatisfiesH1 ν ∧
      ∃ L_f > 0,
        Tendsto (fun r ↦ sInf ((fun x ↦ f x * (volume.real (Metric.closedBall x r ∩ S) /
          (r ^ d * unitBallVol d))) '' frontier S)) (𝓝[>] 0) (𝓝 L_f) ∧
        standardnessConstant S ν = min L_f (sInf (f '' S)) := by
  obtain ⟨c, hc, hfc⟩ := hf_pos
  obtain ⟨hfr, hne⟩ := nonempty_of_frontier_lim hS hL
  obtain ⟨hvol_pos, _, hsupp_rest, _, _⟩ :=
    volume_pos_and_uniform_support hS hne (isStandardWith_volume_of_frontier_lim hS hL)
  have hint : (interior S).Nonempty := by
    by_contra hemp
    rw [hconv.interior_nonempty_iff_affineSpan_eq_top] at hemp
    exact hvol_pos.ne' (measure_mono_null (subset_affineSpan ℝ S)
      (Measure.addHaar_affineSubspace volume (affineSpan ℝ S) hemp))
  have hle_smul : ENNReal.ofReal c • volume.restrict S ≤ ν := fun A ↦ by
    rw [smul_apply, smul_eq_mul, hν]
    obtain ⟨B, hAB, hBm, hmeasB⟩ :=
      exists_measurable_superset ((volume.restrict S).withDensity fun x ↦ ENNReal.ofReal (f x)) A
    rw [← hmeasB, withDensity_apply _ hBm, Measure.restrict_restrict hBm]
    calc ENNReal.ofReal c * volume.restrict S A
        ≤ ENNReal.ofReal c * volume.restrict S B := by gcongr
      _ = ∫⁻ _ in B ∩ S, ENNReal.ofReal c ∂volume := by
          rw [setLIntegral_const, Measure.restrict_apply hBm]
      _ ≤ ∫⁻ t in B ∩ S, ENNReal.ofReal (f t) ∂volume :=
          setLIntegral_mono' (hBm.inter hS.isClosed.measurableSet)
            fun t ht ↦ ENNReal.ofReal_le_ofReal (hfc t ht.2)
  have hsupp : ν.support = S := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · refine Measure.support_subset_of_isClosed hS.isClosed (ae_iff.mpr ?_)
      change ν Sᶜ = 0
      rw [hν, withDensity_apply _ hS.isClosed.isOpen_compl.measurableSet,
        Measure.restrict_restrict hS.isClosed.isOpen_compl.measurableSet,
        Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
    · rw [Measure.mem_support_iff_forall]
      intro U hU
      have hpos_rest : 0 < volume.restrict S U := by
        rw [← hsupp_rest, Measure.mem_support_iff_forall] at hx; exact hx U hU
      exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hpos_rest.ne').trans_le (hle_smul U)
  obtain ⟨p, hp⟩ := hint
  obtain ⟨ρ₀, hρ₀, hp_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
  set ρ : ℝ := ρ₀ / 2
  have hρ : 0 < ρ := half_pos hρ₀
  have hpB : Metric.closedBall p ρ ⊆ S :=
    (Metric.closedBall_subset_ball (half_lt_self hρ₀)).trans (hp_sub.trans interior_subset)
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall p
  set D : ℝ := max R 0 + 1
  have hD : 0 < D := lt_of_le_of_lt (le_max_right R 0) (lt_add_one _)
  have hD_bound : ∀ y ∈ S, ‖y - p‖ ≤ D := fun y hy ↦
    (dist_eq_norm y p ▸ Metric.mem_closedBall.mp (hR hy)).trans
      ((le_max_left R 0).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨_, hBf_bdd, hBf_lim⟩ := weighted_frontier_antitone_and_tendsto hS hconv hfr
    hf_cont (fun x hx ↦ hc.le.trans (hfc x hx))
  set B_f := fun r : ℝ ↦ sInf ((fun x ↦ f x * (volume.real (Metric.closedBall x r ∩ S) /
    (r ^ d * unitBallVol d))) '' frontier S)
  set L_f : ℝ := sSup (B_f '' Set.Ioi 0)
  have hLf_pos : 0 < L_f := by
    obtain ⟨L, hL_pos, hlim_L⟩ := hL
    obtain ⟨η, hη, hball_L⟩ :=
      Metric.mem_nhdsWithin_iff.mp ((tendsto_order.mp hlim_L).1 (L / 2) (half_lt_self hL_pos))
    have hη2 : 0 < η / 2 := half_pos hη
    have hL_le : L / 2 ≤ sInf ((fun x ↦ volume.real (Metric.closedBall x (η / 2) ∩ S) /
        ((η / 2) ^ d * unitBallVol d)) '' frontier S) :=
      (hball_L ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη2]; linarith, hη2⟩).le
    have hBf_ge : c * (L / 2) ≤ B_f (η / 2) :=
      le_csInf (hfr.image _) (Set.forall_mem_image.mpr fun y hy ↦ by
        have hyS : y ∈ S := (frontier_subset_closure.trans hS.isClosed.closure_eq.subset) hy
        exact mul_le_mul (hfc y hyS)
          (hL_le.trans (csInf_le (bddBelow_frontier_vol_ratio S hη2) (Set.mem_image_of_mem _ hy)))
          (half_pos hL_pos).le (hc.le.trans (hfc y hyS)))
    exact (mul_pos hc (half_pos hL_pos)).trans_le
      (hBf_ge.trans (le_csSup hBf_bdd (Set.mem_image_of_mem B_f hη2)))
  have hmf_pos : 0 < sInf (f '' S) :=
    hc.trans_le (le_csInf (hne.image f) (Set.forall_mem_image.mpr hfc))
  have htarget_pos : 0 < min L_f (sInf (f '' S)) := lt_min hLf_pos hmf_pos
  have htendsto_supp : Tendsto (ballRatioInf ν.support ν) (𝓝[>] 0)
      (𝓝 (min L_f (sInf (f '' S)))) := by
    rw [hsupp, hν]
    exact tendsto_ballRatioInf_convex_withDensity hS hconv hfr hρ hpB hD hD_bound
      hf_cont hc hfc hBf_lim
  obtain ⟨hstd_supp, hconst_supp⟩ :=
    SatisfiesH1.isStandardWith_and_standardnessConstant_eq htarget_pos htendsto_supp
  rw [hsupp] at hstd_supp hconst_supp
  exact ⟨hsupp, hstd_supp, satisfiesH1_iff.mpr ⟨_, htarget_pos, htendsto_supp⟩,
    L_f, hLf_pos, hBf_lim, hconst_supp⟩

/-- Repaired uniform-distribution corollary under convexity: if $S \subseteq \mathbb{R}^d$
($d \ge 1$) is compact and convex and
$\mathcal{L}_{\partial S} = \lim_{r \to 0^+} \inf_{x \in \partial S}
\mu(\overline{B}(x, r) \cap S) / (r^d \omega_d) > 0$,
then $\nu = \mu|_S / \mu(S)$ satisfies condition `(H1)` and
$\Upsilon(S, \nu) = \mathcal{L}_{\partial S} / \mu(S)$. -/
theorem satisfiesH1_and_standardnessConstant_uniform_of_convex [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S) (hconv : Convex ℝ S)
    {L : ℝ} (hL_pos : 0 < L)
    (hlim : Tendsto (fun r ↦ sInf ((fun x ↦ volume.real (Metric.closedBall x r ∩ S) /
      (r ^ d * unitBallVol d)) '' frontier S)) (𝓝[>] 0) (𝓝 L)) :
    let ν := (volume S)⁻¹ • volume.restrict S
    0 < volume S ∧ volume S < ⊤ ∧ IsProbabilityMeasure ν ∧ ν.support = S ∧
      IsStandardWith S ν ∧ SatisfiesH1 ν ∧ standardnessConstant S ν = L / volume.real S := by
  intro ν
  obtain ⟨hvol_pos, hvol_lt, hprob, hsupp, hstd⟩ :=
    isStandardWith_uniform_of_frontier_lim hS ⟨L, hL_pos, hlim⟩
  have hc : 0 < (volume.real S)⁻¹ := inv_pos.mpr (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne)
  have hν_wd : ν = (volume.restrict S).withDensity
      (fun _ ↦ ENNReal.ofReal (volume.real S)⁻¹) := by
    ext A hA
    rw [withDensity_apply _ hA, setLIntegral_const, smul_apply, smul_eq_mul,
      measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne),
      ENNReal.ofReal_toReal hvol_lt.ne]
  obtain ⟨_, _, hH1, L_f, _, hLf_lim, hconst_eq⟩ :=
    satisfiesH1_and_standardnessConstant_of_convex_withDensity hS hconv ⟨L, hL_pos, hlim⟩
      continuousOn_const ⟨(volume.real S)⁻¹, hc, fun _ _ ↦ le_rfl⟩ (ν := ν) hν_wd
  obtain ⟨hfr, hne⟩ := nonempty_of_frontier_lim hS ⟨L, hL_pos, hlim⟩
  have hBf_eq : (fun r ↦ sInf ((fun x ↦ (volume.real S)⁻¹ *
        (volume.real (Metric.closedBall x r ∩ S) / (r ^ d * unitBallVol d))) '' frontier S))
      =ᶠ[𝓝[>] 0]
      fun r ↦ (volume.real S)⁻¹ * sInf ((fun x ↦
        volume.real (Metric.closedBall x r ∩ S) / (r ^ d * unitBallVol d)) '' frontier S) := by
    filter_upwards [self_mem_nhdsWithin] with r _
    set U : Set ℝ := (fun x ↦ volume.real (Metric.closedBall x r ∩ S) /
      (r ^ d * unitBallVol d)) '' frontier S
    have hcomp : ((fun x ↦ (volume.real S)⁻¹ *
        (volume.real (Metric.closedBall x r ∩ S) / (r ^ d * unitBallVol d))) '' frontier S) =
        (volume.real S)⁻¹ • U := by ext u; simp [U, Set.mem_smul_set]
    rw [hcomp, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]
  have hLf_eq : L_f = L / volume.real S := by
    rw [tendsto_nhds_unique (hLf_lim.congr' hBf_eq) (hlim.const_mul (volume.real S)⁻¹),
      inv_mul_eq_div]
  have hL_le_one : L ≤ 1 := by
    obtain ⟨y₀, hy₀⟩ := hfr
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine (csInf_le (bddBelow_frontier_vol_ratio S hr) (Set.mem_image_of_mem _ hy₀)).trans ?_
    rw [div_le_one (mul_pos (pow_pos hr d) (unitBallVol_pos d)),
      ← volume_real_closedBall_euclidean y₀ hr.le]
    exact measureReal_mono Set.inter_subset_left measure_closedBall_lt_top.ne
  have hinf_const : sInf ((fun _ : EuclideanSpace ℝ (Fin d) ↦ (volume.real S)⁻¹) '' S) =
      (volume.real S)⁻¹ := by
    have himg : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (volume.real S)⁻¹) '' S =
        {(volume.real S)⁻¹} := by ext u; simp [hne]
    rw [himg, csInf_singleton]
  have hmin_eq : min (L / volume.real S) (volume.real S)⁻¹ = L / volume.real S :=
    min_eq_left (div_eq_mul_inv L (volume.real S) ▸
      (mul_le_mul_of_nonneg_right hL_le_one hc.le).trans_eq (one_mul _))
  rw [hLf_eq, hinf_const, hmin_eq] at hconst_eq
  exact ⟨hvol_pos, hvol_lt, hprob, hsupp, hstd, hH1, hconst_eq⟩

end BoundaryLimitsAndConvexity

end Papers.arxiv_2306_16295
