module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carles Domingo-Enrich and
Aram-Alexandre Pooladian, "An Explicit Expansion of the Kullback-Leibler Divergence along its
Fisher-Rao Gradient Flow", arXiv:2302.12229 (v1), https://arxiv.org/abs/2302.12229v1.
Original paper copyright (c) 2023 Carles Domingo-Enrich and Aram-Alexandre Pooladian, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.CumulantSeries
public import Papers.arxiv_2302_12229.AnnealingFlow

/-!
# Cumulant Power-Series Expansion of KL and Rényi Divergences along Fisher–Rao Flows

This module formalizes the cumulant-generating function representations of KL and $q$-Rényi
divergences along the simulated annealing path, local holomorphy and cumulant power-series
expansion of $K_Y(z)$, the explicit infinite series expansions of $\mathrm{KL}(\rho_t \Vert \pi)$
and $\mathcal{R}_q(\rho_t \Vert \pi)$ along any Fisher–Rao gradient flow, the sharp
$O(e^{-3t})$ asymptotic convergence rates from Section 3 and Appendix A of Domingo-Enrich and
Pooladian (`arXiv:2302.12229v1`), and a concrete Gaussian non-vacuity witness.

## Main declarations

* `Papers.arxiv_2302_12229.mem_integrableExpSet_gibbsLogRatio_of_mem_Icc`,
  `Papers.arxiv_2302_12229.cgf_gibbsLogRatio_eq`,
  `Papers.arxiv_2302_12229.log_annealedPartition_eq_cgf`,
  `Papers.arxiv_2302_12229.hasDerivAt_cgf_gibbsLogRatio`,
  `Papers.arxiv_2302_12229.toReal_klDiv_annealedMeasure_eq`,
  `Papers.arxiv_2302_12229.toReal_renyiDiv_annealedMeasure_eq`: **Proposition 2**.
* `Papers.arxiv_2302_12229.SatisfiesAssumptionA1`,
  `Papers.arxiv_2302_12229.SatisfiesAssumptionA2`,
  `Papers.arxiv_2302_12229.SatisfiesAssumptionB`,
  `Papers.arxiv_2302_12229.HasSubcriticalPartitionTail`,
  `Papers.arxiv_2302_12229.exists_Ioo_subset_integrableExpSet_gibbsLogRatio`,
  `Papers.arxiv_2302_12229.exists_ball_hasSum_complexCGF_gibbsLogRatio`: **Proposition 3** and
  **Lemma 1**.
* `Papers.arxiv_2302_12229.hasSum_toReal_klDiv_fisherRaoKLFlow`,
  `Papers.arxiv_2302_12229.hasSum_toReal_klDiv_fisherRaoKLFlow_tail`,
  `Papers.arxiv_2302_12229.isBigO_toReal_klDiv_fisherRaoKLFlow_sub_quad`,
  `Papers.arxiv_2302_12229.exists_bound_toReal_klDiv_fisherRaoKLFlow_sub_quad`,
  `Papers.arxiv_2302_12229.hasSum_toReal_renyiDiv_fisherRaoKLFlow`,
  `Papers.arxiv_2302_12229.hasSum_toReal_renyiDiv_fisherRaoKLFlow_tail`,
  `Papers.arxiv_2302_12229.isBigO_toReal_renyiDiv_fisherRaoKLFlow_sub_quad`,
  `Papers.arxiv_2302_12229.exists_bound_toReal_renyiDiv_fisherRaoKLFlow_sub_quad`: **Theorem 1**
  and **Lemma 2**.
* `Papers.arxiv_2302_12229.exists_gaussian_assumptionA1_assumptionA2_subcriticalTail`:
  non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` verifying joint satisfiability of the standing
  assumptions and strict positivity of $\kappa_2 = \mathrm{Var}_\pi(Y)$.

## Source correspondence

* Section 3 (`main.tex:279-384`, Assumptions **(A1)**, **(A2)**, **(B)**, Theorem 1, Remark 1,
  Propositions 2–3) in `main.tex`.
* Appendix A (`main.tex:488-579`, Lemmas 1–2) in `main.tex`.

## Formalization notes

* In `main.tex:297-303, 349-353, 500`, when $\alpha > 0$ in **(A2)**, condition **(A1)**
  ($V_* \in L^1(\pi)$) alone does not guarantee that
  $\int_{\mathbb{R}^d} e^{-(1 - \epsilon_1) V_*(x)} \, dx < \infty$ for some $\epsilon_1 > 0$
  (`HasSubcriticalPartitionTail Vstar`); when $\alpha = 0$ (Assumption **(B)**), no tail condition
  beyond $e^{-V_*} \in L^1$ is needed. See `README.md` and
  `Papers/arxiv_2302_12229/Counterexample.lean`.
-/

public section

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2302_12229

/-! ### Moment and cumulant generating functions of `gibbsLogRatio` (Proposition 2) -/

section PropositionTwo

private lemma exp_mul_gibbsLogRatio_mul_gibbsDensity {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (s * gibbsLogRatio V₀ Vstar x) * gibbsDensity Vstar x =
      Real.exp (s * (Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀))) /
          gibbsPartition Vstar *
        Real.exp (-annealedPotential V₀ Vstar (1 - s) x) := by
  have hZ₁ : gibbsPartition Vstar ≠ 0 := gibbsPartition_ne_zero hVstar
  rw [gibbsLogRatio_eq hV₀ hVstar x, gibbsDensity_def, annealedPotential_def]
  have hexp :
      Real.exp (s * (Vstar x - V₀ x + Real.log (gibbsPartition Vstar) -
        Real.log (gibbsPartition V₀))) * Real.exp (-Vstar x) =
      Real.exp (s * (Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀))) *
        Real.exp (-((1 - s) * (Vstar x - V₀ x) + V₀ x)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.exp (s * (Vstar x - V₀ x + Real.log (gibbsPartition Vstar) -
          Real.log (gibbsPartition V₀))) * (Real.exp (-Vstar x) / gibbsPartition Vstar)
      = (Real.exp (s * (Vstar x - V₀ x + Real.log (gibbsPartition Vstar) -
          Real.log (gibbsPartition V₀))) * Real.exp (-Vstar x)) / gibbsPartition Vstar := by
        ring
    _ = (Real.exp (s * (Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀))) *
          Real.exp (-((1 - s) * (Vstar x - V₀ x) + V₀ x))) / gibbsPartition Vstar := by
        rw [hexp]
    _ = Real.exp (s * (Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀))) /
          gibbsPartition Vstar * Real.exp (-((1 - s) * (Vstar x - V₀ x) + V₀ x)) := by
        ring

/-- Membership of `s : ℝ` in `integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)` is
equivalent to Lebesgue integrability of `x ↦ exp (-annealedPotential V₀ Vstar (1 - s) x)`. -/
theorem mem_integrableExpSet_gibbsLogRatio_iff {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (s : ℝ) :
    s ∈ integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) ↔
      Integrable (fun x ↦ Real.exp (-annealedPotential V₀ Vstar (1 - s) x)) volume := by
  have hZ₁_pos : 0 < gibbsPartition Vstar := gibbsPartition_pos hVstar
  let c : ℝ :=
    Real.exp (s * (Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀)))
  have hc_ne : c ≠ 0 := (Real.exp_pos _).ne'
  rw [integrableExpSet, Set.mem_ofPred_eq, gibbsMeasure_def,
    integrable_tilted_iff hVstar]
  have heq : (fun x ↦ Real.exp (-Vstar x) • Real.exp (s * gibbsLogRatio V₀ Vstar x)) =
      fun x ↦ c * Real.exp (-annealedPotential V₀ Vstar (1 - s) x) := by
    ext x
    rw [smul_eq_mul, gibbsLogRatio_eq hV₀ hVstar x, annealedPotential_def]
    dsimp [c]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc_ne) _

/-- Every parameter `s ∈ [0, 1]` automatically belongs to the exponential-integrability domain
`integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)`. -/
theorem mem_integrableExpSet_gibbsLogRatio_of_mem_Icc {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    s ∈ integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) := by
  rw [mem_integrableExpSet_gibbsLogRatio_iff hV₀ hVstar s]
  exact integrable_exp_neg_annealedPotential hV₀ hVstar
    ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩

/-- Exact formula for the moment-generating function of `gibbsLogRatio V₀ Vstar` under
`gibbsMeasure Vstar`. -/
theorem mgf_gibbsLogRatio_eq {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (s : ℝ) :
    mgf (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) s =
      Real.exp (s * (Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀))) /
          gibbsPartition Vstar *
        annealedPartition V₀ Vstar (1 - s) := by
  rw [mgf, integral_gibbsMeasure]
  simp_rw [exp_mul_gibbsLogRatio_mul_gibbsDensity hV₀ hVstar s]
  rw [integral_const_mul, annealedPartition_def]
  rfl

/-- Exact formula for the cumulant-generating function $K_Y(s)$ of `gibbsLogRatio V₀ Vstar` under
`gibbsMeasure Vstar` whenever `s ∈ integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)`.
-/
theorem cgf_gibbsLogRatio_eq {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {s : ℝ} (hs : s ∈ integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)) :
    cgf (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) s =
      s * (Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀)) +
        Real.log (annealedPartition V₀ Vstar (1 - s)) - Real.log (gibbsPartition Vstar) := by
  have hint : Integrable (fun x ↦ Real.exp (-annealedPotential V₀ Vstar (1 - s) x)) volume :=
    (mem_integrableExpSet_gibbsLogRatio_iff hV₀ hVstar s).1 hs
  have hZ_ann_pos : 0 < annealedPartition V₀ Vstar (1 - s) := gibbsPartition_pos hint
  have hZ₁_pos : 0 < gibbsPartition Vstar := gibbsPartition_pos hVstar
  rw [cgf, mgf_gibbsLogRatio_eq hV₀ hVstar s,
    Real.log_mul (div_ne_zero (Real.exp_pos _).ne' hZ₁_pos.ne') hZ_ann_pos.ne',
    Real.log_div (Real.exp_pos _).ne' hZ₁_pos.ne', Real.log_exp]
  ring

/-- **Eq. (25)** (`main.tex:326`): relation between the annealed log-partition function
$\log Z_\tau$ and $K_Y(1 - \tau)$ for $\tau \in [0, 1]$, retaining the general normalization-ratio
offset $(1 - \tau)(\log Z_1 - \log Z_0)$. -/
theorem log_annealedPartition_eq_cgf {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    Real.log (annealedPartition V₀ Vstar τ) =
      cgf (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) (1 - τ) +
        Real.log (gibbsPartition Vstar) -
        (1 - τ) * (Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀)) := by
  have hs : 1 - τ ∈ Set.Icc 0 1 := ⟨sub_nonneg.2 hτ.2, sub_le_self 1 hτ.1⟩
  have hcgf := cgf_gibbsLogRatio_eq hV₀ hVstar
    (mem_integrableExpSet_gibbsLogRatio_of_mem_Icc hV₀ hVstar hs)
  rw [sub_sub_cancel] at hcgf
  linarith

/-- Derivative of $K_Y(s)$ at $s = 1 - \tau$ for $\tau \in (0, 1)$:
$K_Y'(1 - \tau) = \log Z_1 - \log Z_0 + \langle V_* - V_0 \rangle_{\mu_\tau}$. -/
theorem hasDerivAt_cgf_gibbsLogRatio {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    HasDerivAt (cgf (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar))
      ((Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀)) +
        ∫ x, (Vstar x - V₀ x) ∂annealedMeasure V₀ Vstar τ) (1 - τ) := by
  have hs : 1 - τ ∈ Set.Ioo 0 1 := ⟨sub_pos.2 hτ.2, sub_lt_self 1 hτ.1⟩
  let g : ℝ → ℝ := fun r ↦
    r * (Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀)) +
      Real.log (annealedPartition V₀ Vstar (1 - r)) - Real.log (gibbsPartition Vstar)
  have hev : cgf (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) =ᶠ[𝓝 (1 - τ)] g := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact cgf_gibbsLogRatio_eq hV₀ hVstar
      (mem_integrableExpSet_gibbsLogRatio_of_mem_Icc hV₀ hVstar ⟨hr.1.le, hr.2.le⟩)
  have hlin : HasDerivAt (fun r : ℝ ↦
      r * (Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀)))
      (Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀)) (1 - τ) := by
    simpa using (hasDerivAt_id (1 - τ)).mul_const
      (Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀))
  have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) (1 - τ) := by
    simpa using (hasDerivAt_id (1 - τ)).const_sub (1 : ℝ)
  have houter' : HasDerivAt (fun s ↦ Real.log (annealedPartition V₀ Vstar s))
      (-∫ x, (Vstar x - V₀ x) ∂annealedMeasure V₀ Vstar τ) (1 - (1 - τ)) := by
    rw [sub_sub_cancel]
    exact hasDerivAt_log_annealedPartition hV₀ hVstar hτ
  have hlog : HasDerivAt (fun r : ℝ ↦ Real.log (annealedPartition V₀ Vstar (1 - r)))
      (∫ x, (Vstar x - V₀ x) ∂annealedMeasure V₀ Vstar τ) (1 - τ) := by
    have hcomp := HasDerivAt.comp (1 - τ) houter' hsub
    convert hcomp using 1
    · rfl
    · ring
  have hg : HasDerivAt g
      ((Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀)) +
        ∫ x, (Vstar x - V₀ x) ∂annealedMeasure V₀ Vstar τ) (1 - τ) :=
    (hlin.add hlog).sub_const (Real.log (gibbsPartition Vstar))
  exact hg.congr_of_eventuallyEq hev

/-- **Proposition 2 (KL divergence, Eq. (23), `main.tex:320`)**: for every
$\tau \in (0, 1)$,
$\mathrm{KL}(\mu_\tau \Vert \pi) = (1 - \tau) K_Y'(1 - \tau) - K_Y(1 - \tau)$. -/
theorem toReal_klDiv_annealedMeasure_eq {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    (klDiv (annealedMeasure V₀ Vstar τ) (gibbsMeasure Vstar)).toReal =
      (1 - τ) * deriv (cgf (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)) (1 - τ) -
        cgf (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) (1 - τ) := by
  have hτ_mem : τ ∈ Set.Icc 0 1 := ⟨hτ.1.le, hτ.2.le⟩
  have hρ_pos : ∀ x, 0 < annealedDensity V₀ Vstar τ x := annealedDensity_pos hV₀ hVstar hτ_mem
  have hρ_int : Integrable (annealedDensity V₀ Vstar τ) volume := by
    rw [show annealedDensity V₀ Vstar τ =
        gibbsDensity (annealedPotential V₀ Vstar τ) from
      funext (annealedDensity_def V₀ Vstar τ)]
    exact integrable_gibbsDensity (integrable_exp_neg_annealedPotential hV₀ hVstar hτ_mem)
  have hρ_one : ∫ x, annealedDensity V₀ Vstar τ x ∂volume = 1 := by
    rw [show annealedDensity V₀ Vstar τ =
        gibbsDensity (annealedPotential V₀ Vstar τ) from
      funext (annealedDensity_def V₀ Vstar τ)]
    exact integral_gibbsDensity (integrable_exp_neg_annealedPotential hV₀ hVstar hτ_mem)
  have hlog_int : Integrable
      (fun y ↦ (Real.log (annealedDensity V₀ Vstar τ y) + Vstar y) *
        annealedDensity V₀ Vstar τ y) volume := by
    have hint := integrable_log_add_potential_annealedMeasure hV₀ hVstar hτ
    rw [annealedMeasure_def, gibbsMeasure_def,
      integrable_tilted_iff (integrable_exp_neg_annealedPotential hV₀ hVstar hτ_mem)] at hint
    have hsmul := hint.const_mul (annealedPartition V₀ Vstar τ)⁻¹
    refine hsmul.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, annealedDensity_def, gibbsDensity_def, ← annealedPartition_def]
    ring
  have hbd := log_div_gibbsDensity_sub_toReal_klDiv hVstar hρ_pos hρ_int hρ_one hlog_int 0
  have hlog0 : Real.log (annealedDensity V₀ Vstar τ 0 / gibbsDensity Vstar 0) =
      Real.log (annealedDensity V₀ Vstar τ 0) + Vstar 0 + Real.log (gibbsPartition Vstar) := by
    rw [Real.log_div (hρ_pos 0).ne' (gibbsDensity_pos hVstar 0).ne', log_gibbsDensity hVstar 0]
    ring
  have hint_log : ∫ y, (Real.log (annealedDensity V₀ Vstar τ y) + Vstar y) *
        annealedDensity V₀ Vstar τ y ∂volume =
      (1 - τ) * (∫ y, (Vstar y - V₀ y) ∂annealedMeasure V₀ Vstar τ) -
        Real.log (annealedPartition V₀ Vstar τ) := by
    have h1 : ∫ y, (Real.log (annealedDensity V₀ Vstar τ y) + Vstar y) *
          annealedDensity V₀ Vstar τ y ∂volume =
        ∫ y, (Real.log (annealedDensity V₀ Vstar τ y) + Vstar y)
          ∂annealedMeasure V₀ Vstar τ := by
      rw [annealedMeasure_def, integral_gibbsMeasure]
      simp_rw [← annealedDensity_def]
    have : IsProbabilityMeasure (annealedMeasure V₀ Vstar τ) :=
      isProbabilityMeasure_annealedMeasure hV₀ hVstar hτ_mem
    have hint_sub : Integrable (fun y ↦ Vstar y - V₀ y) (annealedMeasure V₀ Vstar τ) :=
      integrable_sub_potential_annealedMeasure hV₀ hVstar hτ
    have heq_y : (fun y ↦ Real.log (annealedDensity V₀ Vstar τ y) + Vstar y) =
        fun y ↦ (1 - τ) * (Vstar y - V₀ y) - Real.log (annealedPartition V₀ Vstar τ) := by
      ext y
      rw [log_annealedDensity hV₀ hVstar hτ_mem y]
      ring
    rw [h1, heq_y, integral_sub (hint_sub.const_mul (1 - τ)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hkl_eq : (klDiv (annealedMeasure V₀ Vstar τ) (gibbsMeasure Vstar)).toReal =
      (1 - τ) * (∫ x, (Vstar x - V₀ x) ∂annealedMeasure V₀ Vstar τ) -
        Real.log (annealedPartition V₀ Vstar τ) + Real.log (gibbsPartition Vstar) := by
    have hann_eq : annealedMeasure V₀ Vstar τ =
        volume.withDensity (fun x ↦ ENNReal.ofReal (annealedDensity V₀ Vstar τ x)) := by
      rw [annealedMeasure_def, gibbsMeasure_eq_withDensity]
      simp_rw [← annealedDensity_def]
    rw [hann_eq] at hint_log ⊢
    linarith [hbd, hlog0, hint_log]
  rw [hkl_eq, (hasDerivAt_cgf_gibbsLogRatio hV₀ hVstar hτ).deriv,
    log_annealedPartition_eq_cgf hV₀ hVstar hτ_mem]
  ring

/-- **Proposition 2 ($q$-Rényi divergence, Eq. (24), `main.tex:321`)**: for every $q > 1$ and
$\tau \in [0, 1]$ such that $q(1 - \tau) \in \mathrm{integrableExpSet}\;Y\;\pi$,
$\mathcal{R}_q(\mu_\tau \Vert \pi) = \frac{1}{q - 1} K_Y(q(1 - \tau))
- \frac{q}{q - 1} K_Y(1 - \tau)$. -/
theorem toReal_renyiDiv_annealedMeasure_eq {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {q τ : ℝ} (hq : 1 < q) (hτ : τ ∈ Set.Icc 0 1)
    (hq_mem : q * (1 - τ) ∈ integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)) :
    (renyiDiv (ENNReal.ofReal q) (annealedMeasure V₀ Vstar τ) (gibbsMeasure Vstar)).toReal =
      1 / (q - 1) * cgf (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) (q * (1 - τ)) -
        q / (q - 1) * cgf (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) (1 - τ) := by
  have : IsProbabilityMeasure (gibbsMeasure Vstar) := isProbabilityMeasure_gibbsMeasure hVstar
  have hZ₀_pos : 0 < gibbsPartition V₀ := gibbsPartition_pos hV₀
  have hZ₁_pos : 0 < gibbsPartition Vstar := gibbsPartition_pos hVstar
  have hZτ_pos : 0 < annealedPartition V₀ Vstar τ := annealedPartition_pos hV₀ hVstar hτ
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let C : ℝ :=
    (gibbsPartition Vstar / annealedPartition V₀ Vstar τ) ^ q *
      (gibbsPartition V₀ / gibbsPartition Vstar) ^ (q * (1 - τ))
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos (div_pos hZ₁_pos hZτ_pos) q)
    (Real.rpow_pos_of_pos (div_pos hZ₀_pos hZ₁_pos) (q * (1 - τ)))
  have hratio_rpow : ∀ x,
      (annealedDensity V₀ Vstar τ x / gibbsDensity Vstar x) ^ q =
        C * Real.exp (q * (1 - τ) * gibbsLogRatio V₀ Vstar x) := by
    intro x
    have hlog_ratio :
        Real.log (annealedDensity V₀ Vstar τ x / gibbsDensity Vstar x) =
          Real.log (gibbsPartition Vstar / annealedPartition V₀ Vstar τ) +
            (1 - τ) * (Real.log (gibbsPartition V₀ / gibbsPartition Vstar) +
              gibbsLogRatio V₀ Vstar x) := by
      rw [Real.log_div (annealedDensity_pos hV₀ hVstar hτ x).ne'
          (gibbsDensity_pos hVstar x).ne',
        log_annealedDensity hV₀ hVstar hτ x, log_gibbsDensity hVstar x,
        gibbsLogRatio_eq hV₀ hVstar x, Real.log_div hZ₁_pos.ne' hZτ_pos.ne',
        Real.log_div hZ₀_pos.ne' hZ₁_pos.ne']
      ring
    have hbase : annealedDensity V₀ Vstar τ x / gibbsDensity Vstar x =
        (gibbsPartition Vstar / annealedPartition V₀ Vstar τ) *
          ((gibbsPartition V₀ / gibbsPartition Vstar) *
            Real.exp (gibbsLogRatio V₀ Vstar x)) ^ (1 - τ) := by
      rw [← Real.log_injOn_pos
        (div_pos (annealedDensity_pos hV₀ hVstar hτ x) (gibbsDensity_pos hVstar x))
        (mul_pos (div_pos hZ₁_pos hZτ_pos)
          (Real.rpow_pos_of_pos (mul_pos (div_pos hZ₀_pos hZ₁_pos) (Real.exp_pos _)) (1 - τ)))]
      rw [hlog_ratio, Real.log_mul (div_pos hZ₁_pos hZτ_pos).ne'
          (Real.rpow_pos_of_pos (mul_pos (div_pos hZ₀_pos hZ₁_pos) (Real.exp_pos _)) (1 - τ)).ne',
        Real.log_rpow (mul_pos (div_pos hZ₀_pos hZ₁_pos) (Real.exp_pos _)),
        Real.log_mul (div_pos hZ₀_pos hZ₁_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hbase, Real.mul_rpow (div_pos hZ₁_pos hZτ_pos).le
        (Real.rpow_nonneg (mul_pos (div_pos hZ₀_pos hZ₁_pos) (Real.exp_pos _)).le (1 - τ)),
      Real.mul_rpow (div_pos hZ₀_pos hZ₁_pos).le (Real.exp_pos _).le,
      Real.mul_rpow (Real.rpow_nonneg (div_pos hZ₀_pos hZ₁_pos).le (1 - τ))
        (Real.rpow_nonneg (Real.exp_pos _).le (1 - τ)),
      ← Real.rpow_mul (div_pos hZ₀_pos hZ₁_pos).le,
      ← Real.rpow_mul (Real.exp_pos _).le, ← Real.exp_mul, ← mul_assoc]
    dsimp [C]
    ring_nf
  have hq_int : Integrable
      (fun x ↦ (annealedDensity V₀ Vstar τ x / gibbsDensity Vstar x) ^ q)
      (gibbsMeasure Vstar) := by
    simp_rw [hratio_rpow]
    exact hq_mem.const_mul C
  have hρ_int : Integrable (annealedDensity V₀ Vstar τ) volume := by
    rw [show annealedDensity V₀ Vstar τ =
        gibbsDensity (annealedPotential V₀ Vstar τ) from
      funext (annealedDensity_def V₀ Vstar τ)]
    exact integrable_gibbsDensity (integrable_exp_neg_annealedPotential hV₀ hVstar hτ)
  have hρ_one : ∫ x, annealedDensity V₀ Vstar τ x ∂volume = 1 := by
    rw [show annealedDensity V₀ Vstar τ =
        gibbsDensity (annealedPotential V₀ Vstar τ) from
      funext (annealedDensity_def V₀ Vstar τ)]
    exact integral_gibbsDensity (integrable_exp_neg_annealedPotential hV₀ hVstar hτ)
  have hren := toReal_renyiDiv_withDensity_gibbsMeasure hVstar hq
    (annealedDensity_pos hV₀ hVstar hτ) hρ_int hρ_one hq_int
  rw [annealedMeasure_def, gibbsMeasure_eq_withDensity]
  simp_rw [← annealedDensity_def]
  rw [hren]
  simp_rw [hratio_rpow]
  rw [integral_const_mul, ← mgf]
  have hmgf_pos : 0 < mgf (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) (q * (1 - τ)) :=
    mgf_pos hq_mem
  rw [Real.log_mul hC_pos.ne' hmgf_pos.ne', ← cgf]
  have hlogC : Real.log C =
      q * (Real.log (gibbsPartition Vstar) - Real.log (annealedPartition V₀ Vstar τ)) +
        q * (1 - τ) * (Real.log (gibbsPartition V₀) - Real.log (gibbsPartition Vstar)) := by
    dsimp [C]
    rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos hZ₁_pos hZτ_pos) q).ne'
        (Real.rpow_pos_of_pos (div_pos hZ₀_pos hZ₁_pos) (q * (1 - τ))).ne',
      Real.log_rpow (div_pos hZ₁_pos hZτ_pos),
      Real.log_rpow (div_pos hZ₀_pos hZ₁_pos),
      Real.log_div hZ₁_pos.ne' hZτ_pos.ne',
      Real.log_div hZ₀_pos.ne' hZ₁_pos.ne']
  rw [hlogC, log_annealedPartition_eq_cgf hV₀ hVstar hτ]
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 hq.ne'
  field_simp [hq1]
  ring

end PropositionTwo

/-! ### Standing assumptions, local holomorphy, and cumulant power series (Proposition 3) -/

section PropositionThree

/-- **Assumption (A1)**: the target potential $V_*$ belongs to $L^1(\pi)$. -/
@[expose]
def SatisfiesAssumptionA1 {d : ℕ} (Vstar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Integrable Vstar (gibbsMeasure Vstar)

@[simp]
theorem satisfiesAssumptionA1_iff {d : ℕ} (Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesAssumptionA1 Vstar ↔ Integrable Vstar (gibbsMeasure Vstar) :=
  Iff.rfl

/-- **Assumption (A2)**: there exists $\alpha \ge 0$ such that
$\inf_{x \in \mathbb{R}^d} \frac{\rho_0(x)}{\pi(x)^{1 + \alpha}} > 0$. -/
@[expose]
def SatisfiesAssumptionA2 {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) : Prop :=
  0 ≤ α ∧ 0 < ⨅ x, gibbsDensity V₀ x / gibbsDensity Vstar x ^ (1 + α)

@[simp]
theorem satisfiesAssumptionA2_iff {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) :
    SatisfiesAssumptionA2 V₀ Vstar α ↔
      0 ≤ α ∧ 0 < ⨅ x, gibbsDensity V₀ x / gibbsDensity Vstar x ^ (1 + α) :=
  Iff.rfl

/-- **Assumption (B)**: there exists $M > 0$ such that
$\rho_0(x) / \pi(x) \ge e^{-M}$ for all $x \in \mathbb{R}^d$ (the $\alpha = 0$ case of
**(A2)**). -/
@[expose]
def SatisfiesAssumptionB {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ M > 0, ∀ x, Real.exp (-M) ≤ gibbsDensity V₀ x / gibbsDensity Vstar x

@[simp]
theorem satisfiesAssumptionB_iff {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesAssumptionB V₀ Vstar ↔
      ∃ M > 0, ∀ x, Real.exp (-M) ≤ gibbsDensity V₀ x / gibbsDensity Vstar x :=
  Iff.rfl

/-- Equivalence between `SatisfiesAssumptionB` (with $M > 0$) and existence of an arbitrary
real constant $M \in \mathbb{R}$ with $\rho_0(x) / \pi(x) \ge e^{-M}$. -/
theorem satisfiesAssumptionB_iff_exists_real {d : ℕ}
    (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesAssumptionB V₀ Vstar ↔
      ∃ M : ℝ, ∀ x, Real.exp (-M) ≤ gibbsDensity V₀ x / gibbsDensity Vstar x := by
  constructor
  · rintro ⟨M, _, hM⟩
    exact ⟨M, hM⟩
  · rintro ⟨M, hM⟩
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ?_⟩
    exact (Real.exp_le_exp.2 (neg_le_neg (le_max_left M 1))).trans (hM x)

/-- Subcritical partition-function tail condition: there exists $\varepsilon_1 > 0$ such that
$\int_{\mathbb{R}^d} e^{-(1 - \varepsilon_1) V_*(x)} \, dx < \infty$. -/
@[expose]
def HasSubcriticalPartitionTail {d : ℕ} (Vstar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ ε₁ > 0, Integrable (fun x ↦ Real.exp (-(1 - ε₁) * Vstar x)) volume

@[simp]
theorem hasSubcriticalPartitionTail_iff {d : ℕ} (Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasSubcriticalPartitionTail Vstar ↔
      ∃ ε₁ > 0, Integrable (fun x ↦ Real.exp (-(1 - ε₁) * Vstar x)) volume :=
  Iff.rfl

/-- Assumption **(B)** implies Assumption **(A2)** with $\alpha = 0$. -/
theorem SatisfiesAssumptionB.satisfiesAssumptionA2_zero {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hB : SatisfiesAssumptionB V₀ Vstar) :
    SatisfiesAssumptionA2 V₀ Vstar 0 := by
  obtain ⟨M, _, hM⟩ := hB
  refine ⟨le_rfl, (lt_ciInf_gibbsDensity_div_rpow_iff hVstar (1 + 0)).2 ?_⟩
  refine ⟨Real.exp (-M), Real.exp_pos _, fun x ↦ ?_⟩
  rw [add_zero, Real.rpow_one]
  exact (le_div_iff₀ (gibbsDensity_pos hVstar x)).1 (hM x)

/-- Under Assumption **(B)** ($\alpha = 0$), `gibbsLogRatio V₀ Vstar` has finite MGF on every
symmetric interval $(-\varepsilon_0, \varepsilon_0)$ with $0 < \varepsilon_0 \le 1$, requiring no
extra integrability condition on $V_*$. -/
theorem Ioo_subset_integrableExpSet_gibbsLogRatio_of_assumptionB {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hB : SatisfiesAssumptionB V₀ Vstar)
    {ε₀ : ℝ} (hε₀_le : ε₀ ≤ 1) :
    Set.Ioo (-ε₀) ε₀ ⊆ integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) := by
  have hA2 := hB.satisfiesAssumptionA2_zero hVstar
  obtain ⟨c, hc, hle⟩ := (lt_ciInf_gibbsDensity_div_rpow_iff hVstar (1 + 0)).1 hA2.2
  rw [add_zero] at hle
  simp_rw [Real.rpow_one] at hle
  obtain ⟨ξ, hξ⟩ := (exists_pos_mul_gibbsDensity_rpow_le_iff_exists_le_sub hV₀ hVstar 1).1
    ⟨c, hc, by simpa using hle⟩
  intro s hs
  rcases le_or_gt 0 s with hs_nonneg | hs_neg
  · exact mem_integrableExpSet_gibbsLogRatio_of_mem_Icc hV₀ hVstar
      ⟨hs_nonneg, hs.2.le.trans hε₀_le⟩
  · rw [mem_integrableExpSet_gibbsLogRatio_iff hV₀ hVstar s]
    have hV₀_m := aemeasurable_of_integrable_exp_neg hV₀
    have hVstar_m := aemeasurable_of_integrable_exp_neg hVstar
    have hae : AEStronglyMeasurable
        (fun x ↦ Real.exp (-annealedPotential V₀ Vstar (1 - s) x)) volume := by
      have hpot : AEMeasurable (fun x ↦ -annealedPotential V₀ Vstar (1 - s) x) volume :=
        ((aemeasurable_const.mul (hVstar_m.sub hV₀_m)).add hV₀_m).neg
      exact hpot.exp.aestronglyMeasurable
    refine (hVstar.const_mul (Real.exp (s * ξ))).mono' hae (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hpot_eq : -annealedPotential V₀ Vstar (1 - s) x =
        s * (1 * Vstar x - V₀ x) - Vstar x := by
      rw [annealedPotential_def]
      ring
    rw [hpot_eq]
    have hmul : s * (1 * Vstar x - V₀ x) ≤ s * ξ :=
      mul_le_mul_of_nonpos_left (hξ x) hs_neg.le
    linarith

/-- **Proposition 3 (`main.tex:349-353`, repaired sharp version)**: under Assumption
**(A2)** with $\alpha \ge 0$ and either $\alpha = 0$ or `HasSubcriticalPartitionTail Vstar`, there
exists $\varepsilon_0 > 0$ such that
$(-\varepsilon_0, \varepsilon_0) \subseteq \mathrm{integrableExpSet}\;Y\;\pi$,
hence $0 \in \mathrm{interior}(\mathrm{integrableExpSet}\;Y\;\pi)$. -/
theorem exists_Ioo_subset_integrableExpSet_gibbsLogRatio {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {α : ℝ} (hA2 : SatisfiesAssumptionA2 V₀ Vstar α)
    (hTail : α = 0 ∨ HasSubcriticalPartitionTail Vstar) :
    ∃ ε₀ > 0,
      Set.Ioo (-ε₀) ε₀ ⊆ integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) ∧
      0 ∈ interior (integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)) := by
  obtain ⟨c, hc, hle⟩ := (lt_ciInf_gibbsDensity_div_rpow_iff hVstar (1 + α)).1 hA2.2
  obtain ⟨ξ, hξ⟩ :=
    (exists_pos_mul_gibbsDensity_rpow_le_iff_exists_le_sub hV₀ hVstar (1 + α)).1 ⟨c, hc, hle⟩
  rcases hA2.1.eq_or_lt with rfl | hα_pos
  · have hsub : Set.Ioo (-(1 : ℝ)) 1 ⊆
        integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) := by
      intro s hs
      rcases le_or_gt 0 s with hs_nonneg | hs_neg
      · exact mem_integrableExpSet_gibbsLogRatio_of_mem_Icc hV₀ hVstar ⟨hs_nonneg, hs.2.le⟩
      · rw [mem_integrableExpSet_gibbsLogRatio_iff hV₀ hVstar s]
        have hV₀_m := aemeasurable_of_integrable_exp_neg hV₀
        have hVstar_m := aemeasurable_of_integrable_exp_neg hVstar
        have hae : AEStronglyMeasurable
            (fun x ↦ Real.exp (-annealedPotential V₀ Vstar (1 - s) x)) volume := by
          have hpot : AEMeasurable (fun x ↦ -annealedPotential V₀ Vstar (1 - s) x) volume :=
            ((aemeasurable_const.mul (hVstar_m.sub hV₀_m)).add hV₀_m).neg
          exact hpot.exp.aestronglyMeasurable
        refine (hVstar.const_mul (Real.exp (s * ξ))).mono' hae
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hpot_eq : -annealedPotential V₀ Vstar (1 - s) x =
            s * ((1 + 0) * Vstar x - V₀ x) - Vstar x := by
          rw [annealedPotential_def]
          ring
        rw [hpot_eq]
        have hmul : s * ((1 + 0) * Vstar x - V₀ x) ≤ s * ξ :=
          mul_le_mul_of_nonpos_left (hξ x) hs_neg.le
        linarith
    exact ⟨1, zero_lt_one, hsub, zero_mem_interior_integrableExpSet_of_Ioo_subset zero_lt_one hsub⟩
  · have hTail' : HasSubcriticalPartitionTail Vstar := hTail.resolve_left hα_pos.ne'
    obtain ⟨ε₁, hε₁_pos, hε₁_int⟩ := hTail'
    let ε₀ : ℝ := min 1 (ε₁ / α)
    have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (div_pos hε₁_pos hα_pos)
    have hsub : Set.Ioo (-ε₀) ε₀ ⊆
        integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) := by
      intro s hs
      rcases le_or_gt 0 s with hs_nonneg | hs_neg
      · exact mem_integrableExpSet_gibbsLogRatio_of_mem_Icc hV₀ hVstar
          ⟨hs_nonneg, hs.2.le.trans (min_le_left _ _)⟩
      · rw [mem_integrableExpSet_gibbsLogRatio_iff hV₀ hVstar s]
        have hV₀_m := aemeasurable_of_integrable_exp_neg hV₀
        have hVstar_m := aemeasurable_of_integrable_exp_neg hVstar
        have hae : AEStronglyMeasurable
            (fun x ↦ Real.exp (-annealedPotential V₀ Vstar (1 - s) x)) volume := by
          have hpot : AEMeasurable (fun x ↦ -annealedPotential V₀ Vstar (1 - s) x) volume :=
            ((aemeasurable_const.mul (hVstar_m.sub hV₀_m)).add hV₀_m).neg
          exact hpot.exp.aestronglyMeasurable
        let ε : ℝ := -s
        have hε_pos : 0 < ε := neg_pos.2 hs_neg
        have hε_lt : ε < ε₁ / α := (neg_lt.1 hs.1).trans_le (min_le_right _ _)
        have hεα_lt : ε * α < ε₁ := (lt_div_iff₀ hα_pos).1 hε_lt
        let θ : ℝ := ε * α / ε₁
        have hθ_nonneg : 0 ≤ θ := div_nonneg (mul_nonneg hε_pos.le hα_pos.le) hε₁_pos.le
        have hθ_le_one : θ ≤ 1 := (div_le_one hε₁_pos).2 hεα_lt.le
        refine ((hε₁_int.add hVstar).const_mul (Real.exp (-ε * ξ))).mono' hae
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        have hpot_eq : -annealedPotential V₀ Vstar (1 - s) x =
            -ε * ((1 + α) * Vstar x - V₀ x) + (ε * α - 1) * Vstar x := by
          dsimp [ε]
          rw [annealedPotential_def]
          ring
        have hconv : Real.exp ((ε * α - 1) * Vstar x) ≤
            Real.exp (-(1 - ε₁) * Vstar x) + Real.exp (-Vstar x) := by
          have hcomb : (ε * α - 1) * Vstar x =
              θ * (-(1 - ε₁) * Vstar x) + (1 - θ) * (-Vstar x) := by
            dsimp [θ]
            field_simp [hε₁_pos.ne']
            ring
          rw [hcomb, ← smul_eq_mul, ← smul_eq_mul]
          refine (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _)
            hθ_nonneg (sub_nonneg.2 hθ_le_one) (add_sub_cancel θ 1)).trans ?_
          simp only [smul_eq_mul]
          have h1 : θ * Real.exp (-(1 - ε₁) * Vstar x) ≤
              1 * Real.exp (-(1 - ε₁) * Vstar x) :=
            mul_le_mul_of_nonneg_right hθ_le_one (Real.exp_pos _).le
          have h2 : (1 - θ) * Real.exp (-Vstar x) ≤ 1 * Real.exp (-Vstar x) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          linarith
        calc Real.exp (-annealedPotential V₀ Vstar (1 - s) x)
            = Real.exp (-ε * ((1 + α) * Vstar x - V₀ x)) *
                Real.exp ((ε * α - 1) * Vstar x) := by
              rw [hpot_eq, Real.exp_add]
          _ ≤ Real.exp (-ε * ξ) *
                (Real.exp (-(1 - ε₁) * Vstar x) + Real.exp (-Vstar x)) := by
              refine mul_le_mul ?_ hconv (Real.exp_pos _).le (Real.exp_pos _).le
              exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (hξ x) (by linarith))
    exact ⟨ε₀, hε₀_pos, hsub, zero_mem_interior_integrableExpSet_of_Ioo_subset hε₀_pos hsub⟩

/-- **Lemma 1** (`main.tex:548-554`): when $K_Y$ is finite on
$(-\varepsilon_0, \varepsilon_0)$, the complex cumulant-generating function
$K_Y(z) = \log \mathbb{E}_\pi[e^{z Y}]$ is holomorphic on an open disk
$B_\varepsilon(0) \subseteq \mathbb{C}$ ($\varepsilon > 0$) and admits the unconditionally
convergent power series $K_Y(z) = \sum_{n=1}^\infty \frac{\kappa_n}{n!} z^n$. -/
theorem exists_ball_hasSum_complexCGF_gibbsLogRatio {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hsub : Set.Ioo (-ε₀) ε₀ ⊆ integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)) :
    ∃ ε > 0,
      DifferentiableOn ℂ (complexCGF (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar))
        (Metric.ball (0 : ℂ) ε) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε,
        HasSum (fun n : ℕ ↦
            (cumulant (gibbsLogRatio V₀ Vstar) (n + 1) (gibbsMeasure Vstar) : ℂ) /
              ((n + 1).factorial : ℂ) * z ^ (n + 1))
          (complexCGF (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) z) := by
  have : IsProbabilityMeasure (gibbsMeasure Vstar) := isProbabilityMeasure_gibbsMeasure hVstar
  obtain ⟨ε, hε, _, hdiff, _, hsum⟩ :=
    exists_ball_differentiableOn_hasSum_complexCGF_of_Ioo_subset hε₀ hsub
  exact ⟨ε, hε, hdiff, hsum⟩

end PropositionThree

/-! ### Explicit cumulant series and $O(e^{-3t})$ asymptotic rates (Theorem 1 & Lemma 2) -/

section TheoremOne

/-- **Explicit infinite cumulant series for $\mathrm{KL}(\rho_t \Vert \pi)$ (`main.tex:368-370`)**:
whenever $0 \in \mathrm{interior}(\mathrm{integrableExpSet}\;Y\;\pi)$, there exists
$T \in \mathbb{R}$ such that for all $t \ge T$,
$\mathrm{KL}(\rho_t \Vert \pi) = \sum_{n=2}^\infty \frac{\kappa_n}{n (n - 2)!} e^{-n t}$. -/
theorem hasSum_toReal_klDiv_fisherRaoKLFlow {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (h0 : 0 ∈ interior (integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)))
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ) :
    ∃ T : ℝ, ∀ t ≥ T,
      HasSum (fun n : ℕ ↦
          cumulant (gibbsLogRatio V₀ Vstar) (n + 2) (gibbsMeasure Vstar) /
            (((n + 2) * n.factorial : ℕ) : ℝ) * Real.exp (-(n + 2 : ℕ) * t))
        (klDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))
          (gibbsMeasure Vstar)).toReal := by
  have : IsProbabilityMeasure (gibbsMeasure Vstar) := isProbabilityMeasure_gibbsMeasure hVstar
  obtain ⟨ε, hε, _, hsum⟩ := exists_Ioo_hasSum_bregman_cgf h0
  let T : ℝ := max 1 (-Real.log (ε / 2))
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  have ht_log : -Real.log (ε / 2) ≤ t := (le_max_right _ _).trans ht
  have hexp_lt : Real.exp (-t) < ε := by
    have h1 : Real.exp (-t) ≤ Real.exp (Real.log (ε / 2)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_log (half_pos hε)] at h1
    linarith
  have hτ_mem : 1 - Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht_pos)), sub_lt_self 1 (Real.exp_pos _)⟩
  have hs_mem : Real.exp (-t) ∈ Set.Ioo (-ε) ε :=
    ⟨lt_trans (neg_lt_zero.2 hε) (Real.exp_pos _), hexp_lt⟩
  rw [withDensity_fisherRaoKLFlow_eq_fisherRaoMeasure hV₀ hVstar hρ ht_pos.le,
    fisherRaoMeasure_def, toReal_klDiv_annealedMeasure_eq hV₀ hVstar hτ_mem, sub_sub_cancel]
  refine (hsum (Real.exp (-t)) hs_mem).congr_fun fun n ↦ ?_
  rw [← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- **Explicit quadratic-plus-cubic-tail cumulant series for $\mathrm{KL}(\rho_t \Vert \pi)$**:
for all sufficiently large $t$,
$\mathrm{KL}(\rho_t \Vert \pi) - \frac{\kappa_2}{2} e^{-2t} =
\sum_{n=3}^\infty \frac{\kappa_n}{n (n - 2)!} e^{-n t}$, where
$\kappa_2 = \mathrm{Var}_\pi(\log(\rho_0 / \pi))$. -/
theorem hasSum_toReal_klDiv_fisherRaoKLFlow_tail {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (h0 : 0 ∈ interior (integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)))
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ) :
    ∃ T : ℝ, ∀ t ≥ T,
      HasSum (fun n : ℕ ↦
          cumulant (gibbsLogRatio V₀ Vstar) (n + 3) (gibbsMeasure Vstar) /
            (((n + 3) * (n + 1).factorial : ℕ) : ℝ) * Real.exp (-(n + 3 : ℕ) * t))
        ((klDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))
            (gibbsMeasure Vstar)).toReal -
          variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) / 2 * Real.exp (-2 * t)) := by
  have : IsProbabilityMeasure (gibbsMeasure Vstar) := isProbabilityMeasure_gibbsMeasure hVstar
  obtain ⟨T, hT⟩ := hasSum_toReal_klDiv_fisherRaoKLFlow hV₀ hVstar h0 hρ
  refine ⟨T, fun t ht ↦ ?_⟩
  have h1 := (hasSum_nat_add_iff' 1).mpr (hT t ht)
  rw [Finset.sum_range_one] at h1
  simp only [zero_add, Nat.factorial_zero, mul_one, Nat.cast_ofNat] at h1
  rw [cumulant_two_eq_variance h0] at h1
  refine h1.congr_fun fun n ↦ ?_
  have hn : n + 1 + 2 = n + 3 := by omega
  rw [hn]

/-- **Theorem 1 & Lemma 2 (`main.tex:297-303, 556-560`, KL divergence)**:
along any Fisher–Rao gradient flow $\rho_t$ initialized at $\rho_0 \propto e^{-V_0}$,
$\mathrm{KL}(\rho_t \Vert \pi) - \frac{\kappa_2}{2} e^{-2t} = O(e^{-3t})$ as $t \to \infty$,
where $\kappa_2 = \mathrm{Var}_\pi(\log(\rho_0 / \pi))$. -/
theorem isBigO_toReal_klDiv_fisherRaoKLFlow_sub_quad {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (h0 : 0 ∈ interior (integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)))
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ) :
    (fun t : ℝ ↦
        (klDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))
            (gibbsMeasure Vstar)).toReal -
          variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) / 2 * Real.exp (-2 * t))
      =O[atTop] (fun t : ℝ ↦ Real.exp (-3 * t)) := by
  have : IsProbabilityMeasure (gibbsMeasure Vstar) := isProbabilityMeasure_gibbsMeasure hVstar
  have hbig := isBigO_bregman_cgf_sub_quad h0
  rw [cumulant_two_eq_variance h0] at hbig
  have htend : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hcomp := hbig.comp_tendsto htend
  refine hcomp.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_def]
    have hτ_mem : 1 - Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)), sub_lt_self 1 (Real.exp_pos _)⟩
    rw [withDensity_fisherRaoKLFlow_eq_fisherRaoMeasure hV₀ hVstar hρ ht.le,
      fisherRaoMeasure_def, toReal_klDiv_annealedMeasure_eq hV₀ hVstar hτ_mem, sub_sub_cancel]
    have hexp2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hexp2]
  · filter_upwards with t
    dsimp only [Function.comp_def]
    rw [← Real.exp_nat_mul]
    ring_nf

/-- Explicit constant-and-threshold form of
**Theorem 1 (`main.tex:297-303`, KL divergence)**:
there exist $C > 0$ and $T \in \mathbb{R}$ such that for all $t \ge T$,
$\left|\mathrm{KL}(\rho_t \Vert \pi) - \frac{\kappa_2}{2} e^{-2t}\right| \le C e^{-3t}$. -/
theorem exists_bound_toReal_klDiv_fisherRaoKLFlow_sub_quad {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (h0 : 0 ∈ interior (integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)))
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ) :
    ∃ C > 0, ∃ T : ℝ, ∀ t ≥ T,
      |(klDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))
          (gibbsMeasure Vstar)).toReal -
        variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) / 2 * Real.exp (-2 * t)| ≤
        C * Real.exp (-3 * t) := by
  obtain ⟨C, hbound⟩ := (isBigO_toReal_klDiv_fisherRaoKLFlow_sub_quad hV₀ hVstar h0 hρ).bound
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨T, hT⟩ := hbound
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), T, fun t ht ↦ ?_⟩
  have h1 := hT t ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- **Explicit infinite cumulant series for $\mathcal{R}_q(\rho_t \Vert \pi)$
(`main.tex:379-381`)**: for $q \in (1, \infty)$ and all sufficiently large $t$,
$\mathcal{R}_q(\rho_t \Vert \pi) = \sum_{n=2}^\infty \frac{q^n - q}{q - 1} \frac{\kappa_n}{n!}
e^{-n t}$. -/
theorem hasSum_toReal_renyiDiv_fisherRaoKLFlow {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (h0 : 0 ∈ interior (integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)))
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ)
    {q : ℝ} (hq : 1 < q) :
    ∃ T : ℝ, ∀ t ≥ T,
      HasSum (fun n : ℕ ↦
          (q ^ (n + 2) - q) / (q - 1) *
            (cumulant (gibbsLogRatio V₀ Vstar) (n + 2) (gibbsMeasure Vstar) /
              ((n + 2).factorial : ℝ)) * Real.exp (-(n + 2 : ℕ) * t))
        (renyiDiv (ENNReal.ofReal q)
          (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))
          (gibbsMeasure Vstar)).toReal := by
  have : IsProbabilityMeasure (gibbsMeasure Vstar) := isProbabilityMeasure_gibbsMeasure hVstar
  obtain ⟨δ, hδ, hsum⟩ := exists_Ioo_hasSum_renyi_cgf h0 hq.ne'
  let T : ℝ := max 1 (-Real.log (δ / 2))
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  have ht_log : -Real.log (δ / 2) ≤ t := (le_max_right _ _).trans ht
  have hexp_lt : Real.exp (-t) < δ := by
    have h1 : Real.exp (-t) ≤ Real.exp (Real.log (δ / 2)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_log (half_pos hδ)] at h1
    linarith
  have hτ_mem : 1 - Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht_pos)), sub_lt_self 1 (Real.exp_pos _)⟩
  have hs_mem : Real.exp (-t) ∈ Set.Ioo (-δ) δ :=
    ⟨lt_trans (neg_lt_zero.2 hδ) (Real.exp_pos _), hexp_lt⟩
  obtain ⟨_, hq_int, hseries⟩ := hsum (Real.exp (-t)) hs_mem
  have hq_mem : q * (1 - (1 - Real.exp (-t))) ∈
      integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) := by
    rw [sub_sub_cancel]
    exact interior_subset hq_int
  rw [withDensity_fisherRaoKLFlow_eq_fisherRaoMeasure hV₀ hVstar hρ ht_pos.le,
    fisherRaoMeasure_def,
    toReal_renyiDiv_annealedMeasure_eq hV₀ hVstar hq ⟨hτ_mem.1.le, hτ_mem.2.le⟩ hq_mem,
    sub_sub_cancel]
  refine hseries.congr_fun fun n ↦ ?_
  rw [← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- **Explicit quadratic-plus-cubic-tail cumulant series for $\mathcal{R}_q(\rho_t \Vert \pi)$**:
for $q \in (1, \infty)$ and all sufficiently large $t$,
$\mathcal{R}_q(\rho_t \Vert \pi) - \frac{q \kappa_2}{2} e^{-2t} =
\sum_{n=3}^\infty \frac{q^n - q}{q - 1} \frac{\kappa_n}{n!} e^{-n t}$, where
$\kappa_2 = \mathrm{Var}_\pi(\log(\rho_0 / \pi))$. -/
theorem hasSum_toReal_renyiDiv_fisherRaoKLFlow_tail {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (h0 : 0 ∈ interior (integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)))
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ)
    {q : ℝ} (hq : 1 < q) :
    ∃ T : ℝ, ∀ t ≥ T,
      HasSum (fun n : ℕ ↦
          (q ^ (n + 3) - q) / (q - 1) *
            (cumulant (gibbsLogRatio V₀ Vstar) (n + 3) (gibbsMeasure Vstar) /
              ((n + 3).factorial : ℝ)) * Real.exp (-(n + 3 : ℕ) * t))
        ((renyiDiv (ENNReal.ofReal q)
            (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))
            (gibbsMeasure Vstar)).toReal -
          q * variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) / 2 * Real.exp (-2 * t)) := by
  have : IsProbabilityMeasure (gibbsMeasure Vstar) := isProbabilityMeasure_gibbsMeasure hVstar
  obtain ⟨T, hT⟩ := hasSum_toReal_renyiDiv_fisherRaoKLFlow hV₀ hVstar h0 hρ hq
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 hq.ne'
  refine ⟨T, fun t ht ↦ ?_⟩
  have h1 := (hasSum_nat_add_iff' 1).mpr (hT t ht)
  have h0_term :
      (∑ i ∈ Finset.range 1,
        (q ^ (i + 2) - q) / (q - 1) *
          (cumulant (gibbsLogRatio V₀ Vstar) (i + 2) (gibbsMeasure Vstar) /
            ((i + 2).factorial : ℝ)) * Real.exp (-(i + 2 : ℕ) * t)) =
      q * variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) / 2 * Real.exp (-2 * t) := by
    rw [Finset.sum_range_one]
    have hfac2 : ((0 + 2).factorial : ℝ) = 2 := by norm_num
    simp only [zero_add, hfac2, cumulant_two_eq_variance h0, Nat.cast_ofNat]
    field_simp [hq1]
  rw [h0_term] at h1
  refine h1.congr_fun fun n ↦ ?_
  have hn : n + 1 + 2 = n + 3 := by omega
  rw [hn]

/-- **Theorem 1 & Lemma 2 (`main.tex:297-303, 556-560`, $q$-Rényi divergence)**:
for $q \in (1, \infty)$ along any Fisher–Rao gradient flow $\rho_t$ initialized at
$\rho_0 \propto e^{-V_0}$,
$\mathcal{R}_q(\rho_t \Vert \pi) - \frac{q \kappa_2}{2} e^{-2t} = O_q(e^{-3t})$ as $t \to \infty$,
where $\kappa_2 = \mathrm{Var}_\pi(\log(\rho_0 / \pi))$. -/
theorem isBigO_toReal_renyiDiv_fisherRaoKLFlow_sub_quad {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (h0 : 0 ∈ interior (integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)))
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ)
    {q : ℝ} (hq : 1 < q) :
    (fun t : ℝ ↦
        (renyiDiv (ENNReal.ofReal q)
            (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))
            (gibbsMeasure Vstar)).toReal -
          q * variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) / 2 * Real.exp (-2 * t))
      =O[atTop] (fun t : ℝ ↦ Real.exp (-3 * t)) := by
  have : IsProbabilityMeasure (gibbsMeasure Vstar) := isProbabilityMeasure_gibbsMeasure hVstar
  obtain ⟨δ, hδ, hren⟩ := exists_Ioo_hasSum_renyi_cgf h0 hq.ne'
  have hbig := isBigO_renyi_cgf_sub_quad h0 hq.ne'
  rw [cumulant_two_eq_variance h0] at hbig
  have htend : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hcomp := hbig.comp_tendsto htend
  let T : ℝ := max 1 (-Real.log (δ / 2))
  refine hcomp.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop T] with t ht
    dsimp only [Function.comp_def]
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
    have ht_log : -Real.log (δ / 2) ≤ t := (le_max_right _ _).trans ht
    have hexp_lt : Real.exp (-t) < δ := by
      have h1 : Real.exp (-t) ≤ Real.exp (Real.log (δ / 2)) :=
        Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_log (half_pos hδ)] at h1
      linarith
    have hτ_mem : 1 - Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht_pos)), sub_lt_self 1 (Real.exp_pos _)⟩
    have hs_mem : Real.exp (-t) ∈ Set.Ioo (-δ) δ :=
      ⟨lt_trans (neg_lt_zero.2 hδ) (Real.exp_pos _), hexp_lt⟩
    have hq_mem : q * (1 - (1 - Real.exp (-t))) ∈
        integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) := by
      rw [sub_sub_cancel]
      exact interior_subset (hren (Real.exp (-t)) hs_mem).2.1
    rw [withDensity_fisherRaoKLFlow_eq_fisherRaoMeasure hV₀ hVstar hρ ht_pos.le,
      fisherRaoMeasure_def,
      toReal_renyiDiv_annealedMeasure_eq hV₀ hVstar hq ⟨hτ_mem.1.le, hτ_mem.2.le⟩ hq_mem,
      sub_sub_cancel]
    have hexp2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hexp2]
  · filter_upwards with t
    dsimp only [Function.comp_def]
    rw [← Real.exp_nat_mul]
    ring_nf

/-- Explicit constant-and-threshold form of
**Theorem 1 (`main.tex:297-303`, $q$-Rényi divergence)**:
for $q \in (1, \infty)$ there exist $C > 0$ and $T \in \mathbb{R}$ such that for all $t \ge T$,
$\left|\mathcal{R}_q(\rho_t \Vert \pi) - \frac{q \kappa_2}{2} e^{-2t}\right| \le C e^{-3t}$. -/
theorem exists_bound_toReal_renyiDiv_fisherRaoKLFlow_sub_quad {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (h0 : 0 ∈ interior (integrableExpSet (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar)))
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ)
    {q : ℝ} (hq : 1 < q) :
    ∃ C > 0, ∃ T : ℝ, ∀ t ≥ T,
      |(renyiDiv (ENNReal.ofReal q)
          (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))
          (gibbsMeasure Vstar)).toReal -
        q * variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) / 2 * Real.exp (-2 * t)| ≤
        C * Real.exp (-3 * t) := by
  obtain ⟨C, hbound⟩ :=
    (isBigO_toReal_renyiDiv_fisherRaoKLFlow_sub_quad hV₀ hVstar h0 hρ hq).bound
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨T, hT⟩ := hbound
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), T, fun t ht ↦ ?_⟩
  have h1 := hT t ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- **Combined Theorem 1 under Assumption (A2) and subcritical partition
tail**: for any Fisher–Rao KL gradient flow $\rho_t$ initialized at $\rho_0 \propto e^{-V_0}$,
both $\mathrm{KL}(\rho_t \Vert \pi)$ and $\mathcal{R}_q(\rho_t \Vert \pi)$ ($q \in (1, \infty)$)
satisfy the $O(e^{-3t})$ expansion around $\frac{\kappa_2}{2} e^{-2t}$ and
$\frac{q \kappa_2}{2} e^{-2t}$. -/
theorem main_expansion_of_assumptionA2 {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {α : ℝ} (hA2 : SatisfiesAssumptionA2 V₀ Vstar α)
    (hTail : α = 0 ∨ HasSubcriticalPartitionTail Vstar)
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ) :
    ((fun t : ℝ ↦
        (klDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))
            (gibbsMeasure Vstar)).toReal -
          variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) / 2 * Real.exp (-2 * t))
      =O[atTop] (fun t : ℝ ↦ Real.exp (-3 * t))) ∧
    ∀ {q : ℝ}, 1 < q →
      ((fun t : ℝ ↦
          (renyiDiv (ENNReal.ofReal q)
              (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))
              (gibbsMeasure Vstar)).toReal -
            q * variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) / 2 * Real.exp (-2 * t))
        =O[atTop] (fun t : ℝ ↦ Real.exp (-3 * t))) := by
  obtain ⟨_, _, _, h0⟩ := exists_Ioo_subset_integrableExpSet_gibbsLogRatio hV₀ hVstar hA2 hTail
  exact ⟨isBigO_toReal_klDiv_fisherRaoKLFlow_sub_quad hV₀ hVstar h0 hρ,
    fun hq ↦ isBigO_toReal_renyiDiv_fisherRaoKLFlow_sub_quad hV₀ hVstar h0 hρ hq⟩

/-- **Unconditional Assumption (B) specialization of Theorem 1**: under the
warm-start domination condition $\inf_x \rho_0(x) / \pi(x) \ge e^{-M}$, the $O(e^{-3t})$ expansion
holds with no auxiliary tail hypothesis on $V_*$. -/
theorem main_expansion_of_assumptionB {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hB : SatisfiesAssumptionB V₀ Vstar)
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsFisherRaoKLFlow Vstar (gibbsDensity V₀) ρ) :
    ((fun t : ℝ ↦
        (klDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))
            (gibbsMeasure Vstar)).toReal -
          variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) / 2 * Real.exp (-2 * t))
      =O[atTop] (fun t : ℝ ↦ Real.exp (-3 * t))) ∧
    ∀ {q : ℝ}, 1 < q →
      ((fun t : ℝ ↦
          (renyiDiv (ENNReal.ofReal q)
              (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))
              (gibbsMeasure Vstar)).toReal -
            q * variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) / 2 * Real.exp (-2 * t))
        =O[atTop] (fun t : ℝ ↦ Real.exp (-3 * t))) :=
  main_expansion_of_assumptionA2 hV₀ hVstar
    (hB.satisfiesAssumptionA2_zero hVstar) (Or.inl rfl) hρ

end TheoremOne

/-! ### Non-vacuity witness on shifted 1D Gaussians -/

section NonVacuityWitness

private noncomputable def evalZeroMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_evalZeroMeasEquiv :
    MeasurePreserving evalZeroMeasEquiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma integrable_evalZero_iff {g : ℝ → ℝ} :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) volume ↔ Integrable g volume := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) = g ∘ evalZeroMeasEquiv := rfl
  rw [heq]
  exact measurePreserving_evalZeroMeasEquiv.integrable_comp_emb
    evalZeroMeasEquiv.measurableEmbedding

/-- **Intended-domain non-vacuity witness**: on $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`), the
shifted quadratic potentials $V_*(x) = \frac{1}{2} x_0^2$ and $V_0(x) = \frac{1}{2} (x_0 - 1)^2$
define genuine Gaussian Gibbs measures satisfying **(A1)**, **(A2)** (with $\alpha = 1$), and
`HasSubcriticalPartitionTail`, with strictly positive leading asymptotic variance
$\kappa_2 = \mathrm{Var}_\pi(\log(\rho_0 / \pi)) > 0$. -/
theorem exists_gaussian_assumptionA1_assumptionA2_subcriticalTail :
    ∃ (V₀ Vstar : EuclideanSpace ℝ (Fin 1) → ℝ),
      Integrable (fun x ↦ Real.exp (-V₀ x)) volume ∧
      Integrable (fun x ↦ Real.exp (-Vstar x)) volume ∧
      SatisfiesAssumptionA1 Vstar ∧
      SatisfiesAssumptionA2 V₀ Vstar 1 ∧
      HasSubcriticalPartitionTail Vstar ∧
      0 < variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) := by
  let Vstar : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * x 0 ^ 2
  let V₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 - 1) ^ 2
  have hVstar_int : Integrable (fun x ↦ Real.exp (-Vstar x)) volume := by
    rw [integrable_evalZero_iff (g := fun t : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * t ^ 2)))]
    have h0 : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    refine h0.congr (ae_of_all _ fun t ↦ ?_)
    ring_nf
  have hV₀_int : Integrable (fun x ↦ Real.exp (-V₀ x)) volume := by
    rw [integrable_evalZero_iff (g := fun t : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * (t - 1) ^ 2)))]
    have h0 : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    refine (h0.comp_sub_right 1).congr (ae_of_all _ fun t ↦ ?_)
    ring_nf
  have hA2 : SatisfiesAssumptionA2 V₀ Vstar 1 := by
    refine ⟨zero_le_one, (lt_ciInf_gibbsDensity_div_rpow_iff hVstar_int (1 + 1)).2 ?_⟩
    rw [exists_pos_mul_gibbsDensity_rpow_le_iff_exists_le_sub hV₀_int hVstar_int (1 + 1)]
    refine ⟨-1, fun x ↦ ?_⟩
    dsimp [Vstar, V₀]
    nlinarith [sq_nonneg (x 0 + 1)]
  have hTail : HasSubcriticalPartitionTail Vstar := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    rw [integrable_evalZero_iff
      (g := fun t : ℝ ↦ Real.exp (-(1 - (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * t ^ 2)))]
    have h0 : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * t ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
    refine h0.congr (ae_of_all _ fun t ↦ ?_)
    ring_nf
  obtain ⟨_, _, _, h0⟩ :=
    exists_Ioo_subset_integrableExpSet_gibbsLogRatio hV₀_int hVstar_int hA2 (Or.inr hTail)
  have hA1 : SatisfiesAssumptionA1 Vstar := by
    rw [SatisfiesAssumptionA1, gibbsMeasure_def, integrable_tilted_iff hVstar_int]
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-Vstar x) • Vstar x) =
        fun x ↦ Real.exp (-((1 / 2 : ℝ) * x 0 ^ 2)) * ((1 / 2 : ℝ) * x 0 ^ 2) := by
      ext x
      dsimp [Vstar]
    rw [heq, integrable_evalZero_iff
      (g := fun t : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * t ^ 2)) * ((1 / 2 : ℝ) * t ^ 2))]
    have h0' : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume := by
      simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (-1 : ℝ) < 2)
    refine (h0'.const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun t ↦ ?_)
    ring_nf
  have hvar_pos : 0 < variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) := by
    have : IsProbabilityMeasure (gibbsMeasure Vstar) :=
      isProbabilityMeasure_gibbsMeasure hVstar_int
    have hmem : MemLp (gibbsLogRatio V₀ Vstar) 2 (gibbsMeasure Vstar) :=
      memLp_of_mem_interior_integrableExpSet h0 2
    have hae : AEMeasurable (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) := hmem.aemeasurable
    refine lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm fun hvar0 ↦ ?_)
    rw [variance_eq_integral hae] at hvar0
    have hint_sq : Integrable
        (fun x ↦ (gibbsLogRatio V₀ Vstar x - ∫ y, gibbsLogRatio V₀ Vstar y ∂gibbsMeasure Vstar) ^ 2)
        (gibbsMeasure Vstar) :=
      (hmem.sub (memLp_const _)).integrable_sq
    have hsq_ae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq).1 hvar0
    have hconst_ae : (gibbsLogRatio V₀ Vstar) =ᵐ[gibbsMeasure Vstar]
        fun _ ↦ ∫ y, gibbsLogRatio V₀ Vstar y ∂gibbsMeasure Vstar := by
      filter_upwards [hsq_ae] with x hx
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 hx)
    have hae_vol : (gibbsLogRatio V₀ Vstar) =ᵐ[volume]
        fun _ ↦ ∫ y, gibbsLogRatio V₀ Vstar y ∂gibbsMeasure Vstar :=
      (volume_absolutelyContinuous_gibbsMeasure hVstar_int).ae_le hconst_ae
    have hcont : Continuous (gibbsLogRatio V₀ Vstar) := by
      have h1 : gibbsLogRatio V₀ Vstar = fun x ↦
          Vstar x - V₀ x + Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀) :=
        funext (gibbsLogRatio_eq hV₀_int hVstar_int)
      rw [h1]
      dsimp [Vstar, V₀]
      fun_prop
    have hall : ∀ x, gibbsLogRatio V₀ Vstar x =
        ∫ y, gibbsLogRatio V₀ Vstar y ∂gibbsMeasure Vstar :=
      fun x ↦ congrFun ((hcont.ae_eq_iff_eq volume continuous_const).1 hae_vol) x
    let e0 : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 0)
    let e1 : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
    have h01 : gibbsLogRatio V₀ Vstar e0 = gibbsLogRatio V₀ Vstar e1 :=
      (hall e0).trans (hall e1).symm
    rw [gibbsLogRatio_eq hV₀_int hVstar_int e0, gibbsLogRatio_eq hV₀_int hVstar_int e1] at h01
    have he0 : e0 0 = 0 := by simp [e0]
    have he1 : e1 0 = 1 := by simp [e1]
    dsimp [Vstar, V₀] at h01
    rw [he0, he1] at h01
    linarith
  exact ⟨V₀, Vstar, hV₀_int, hVstar_int, hA1, hA2, hTail, hvar_pos⟩

end NonVacuityWitness

end Papers.arxiv_2302_12229
