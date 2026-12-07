module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v3),
   https://arxiv.org/abs/2305.15659v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_15659.AuxiliaryGeometry
public import Papers.arxiv_2305_15659.Defs
public import Papers.arxiv_2305_15659.MarkovTelescope
public import Papers.arxiv_2305_15659.RandomlySmoothedStep
public import Papers.arxiv_2305_15659.RandomlySmoothedWarmup
public import Papers.arxiv_2305_15659.TaylorCalculus
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Expected Trace Descent and Escape Guarantees for Randomly Smoothed Perturbation

This module establishes the one-step expected trace-descent and trace-drift bounds for Randomly
Smoothed Perturbation (`rsStep`) together with the high-probability convergence guarantees
(`rs_escape_sharp_minima_from_basin` and `rs_escape_sharp_minima`) showing that `Algorithm 1`
returns an `(ε, √ε)`-flat local minimum in `T = Θ(ε⁻³ δ⁻⁴)` iterations with probability at least
`1 - 2 δ`.

## Main declarations

- `Papers.arxiv_2305_15659.rs_trace_descent_formal`,
  `Papers.arxiv_2305_15659.rs_trace_descent`, and
  `Papers.arxiv_2305_15659.rs_trace_descent_small`: one-step expected trace change bounds in
  the large- and small-gradient regimes of `tr̄ ∘ Φ`.
- `Papers.arxiv_2305_15659.rs_escape_sharp_minima_from_basin`: high-probability escape
  guarantee starting from the invariant sublevel basin `f(x₀) - f(Φ(x₀)) ≤ (2 β³ / α) η ρ²`.
- `Papers.arxiv_2305_15659.rs_escape_sharp_minima`: full `Theorem 1` guarantee combining initial
  Polyak--Łojasiewicz gradient descent (`η' = 1 / β`) with `T = Θ(ε⁻³ δ⁻⁴)` steps of Randomly
  Smoothed Perturbation.

## Source correspondence

- One-step expected trace descent:
  `main_ICML.tex` (Section 3.2, lines 487--538, Appendix B,
  lines 961--971, and Appendix D.6, lines 1286--1324, `arXiv:2305.15659v3`).
- Main escape theorem for Randomly Smoothed Perturbation:
  `main_ICML.tex` (Section 3.1, lines 425--430, and Appendix B, lines 917--1002,
  `arXiv:2305.15659v3`).

## Formalization Notes

- Both `rs_escape_sharp_minima` and `Theorem 1` (`main_ICML.tex:427`) require the initial point
  `x₀` to stay inside `Metric.thickening ζ XStar` during the Polyak--Łojasiewicz gradient-descent
  warm-up (`η' = 1 / β`). Because `LocalMinimaNeighborhood` and `SmoothnessBounds` are assumed
  only on `Metric.thickening ζ XStar`, starting arbitrarily close to the boundary of
  `Metric.thickening ζ XStar` can exit the neighborhood on the very first step
  (`x₀ - (1 / β) ∇f(x₀)`), as certified by `fullThickening_warmup_exit_counterexample`
  (`WarmupExitCounterexample.lean`).
  Accordingly, `rs_escape_sharp_minima` refines the initialization radius to `ζ₀ ∈ (0, ζ)` while
  `rs_escape_sharp_minima_from_basin` handles all `x₀ ∈ Metric.thickening ζ XStar` whose
  sublevel set lies inside the invariant basin.
-/

open Filter MeasureTheory Metric Set Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section TraceDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma rs_step_pointwise_trace_upper
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {η η' ρ eps0 : ℝ} {x : E}
    (hx : x ∈ Metric.thickening ζ XStar)
    (hη_pos : 0 < η) (hη_beta : η ≤ 1 / sb.beta) (hρ_pos : 0 < ρ) (heps0_pos : 0 < eps0)
    (hgrad : ‖gradient f x‖ ≤ eps0)
    (h4ρ_lt : 4 * ρ < ζ)
    (heps0_βρ : eps0 ≤ sb.beta * ρ)
    (hdist_ρ3 : ‖x - Φ x‖ ≤ (1 / 3) * ρ)
    (hηρ_dPhi : sb.boundD2Phi * sb.beta * η * ρ ≤ sb.boundDPhi)
    (hηeps0_dPhi : sb.boundD2Phi * η * eps0 ≤ (1 / 2) * sb.boundDPhi)
    (hPhi_step_lt : 3 * sb.boundDPhi * sb.beta * η * ρ < ζ)
    (g : Metric.sphere (0 : E) 1) :
    let L0 := sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f
    let partr := gradient (normalizedHessianTrace f ∘ Φ) (Φ x)
    let xPlus := rsStep f η η' ρ eps0 x g
    xPlus ∈ Metric.thickening ζ XStar ∧
    normalizedHessianTrace f (Φ xPlus) - normalizedHessianTrace f (Φ x) ≤
      -η * ⟪partr, fderiv ℝ Φ x (rsPerturbDir f ρ x g)⟫ +
        4 * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
  intro L0 partr xPlus
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have hdPhi_pos : 0 < sb.boundDPhi := sb.bound_dPhi_pos
  have hd2Phi_pos : 0 < sb.boundD2Phi := sb.bound_d2Phi_pos
  have hL0_pos : 0 < L0 := add_pos (mul_pos hd2Phi_pos sb.bound_d3f_pos)
    (mul_pos hdPhi_pos sb.bound_d4f_pos)
  have hxPlus_eq : xPlus = x - η • (gradient f x + rsPerturbDir f ρ x g) := by
    dsimp [xPlus]; rw [rsStep_of_le hgrad, rsPerturbDir_def]
  have hxρ_mem : x + ρ • (g : E) ∈ Metric.thickening ζ XStar := by
    apply Metric.ball_subset_thickening (hnb.Phi_mem_xStar x hx) ζ
    rw [mem_ball, dist_eq_norm]
    have hsplit : x + ρ • (g : E) - Φ x = (x - Φ x) + ρ • (g : E) := by abel
    have hn : ‖ρ • (g : E)‖ = ρ := by
      rw [norm_smul, norm_eq_of_mem_sphere g, mul_one, Real.norm_of_nonneg hρ_pos.le]
    linarith [hsplit ▸ norm_add_le (x - Φ x) (ρ • (g : E))]
  have hv_norm : ‖rsPerturbDir f ρ x g‖ ≤ sb.beta * ρ :=
    norm_rsPerturbDir_le sb hρ_pos.le hx g hxρ_mem
  have hseg_step :
      segment ℝ x (x - η • (gradient f x + rsPerturbDir f ρ x g)) ⊆
        Metric.thickening ζ XStar := by
    have hx_lt : ‖x - Φ x‖ < ζ := by linarith
    have hxPlus_lt : ‖x - η • (gradient f x + rsPerturbDir f ρ x g) - Φ x‖ < ζ := by
      have hsplit : x - η • (gradient f x + rsPerturbDir f ρ x g) - Φ x =
          (x - Φ x) - η • gradient f x - η • rsPerturbDir f ρ x g := by rw [smul_add]; abel
      have hn1 := norm_sub_le (x - Φ x - η • gradient f x) (η • rsPerturbDir f ρ x g)
      have hn2 := norm_sub_le (x - Φ x) (η • gradient f x)
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le] at hn1 hn2
      have h2 := mul_le_mul_of_nonneg_left (hgrad.trans heps0_βρ) hη_pos.le
      have h3 := mul_le_mul_of_nonneg_left hv_norm hη_pos.le
      have hβη : sb.beta * η ≤ 1 := (le_div_iff₀' hβ_pos).mp hη_beta
      have hη_br : η * (sb.beta * ρ) ≤ ρ := by
        linarith [mul_le_mul_of_nonneg_right hβη hρ_pos.le]
      rw [hsplit]; linarith
    exact segment_subset_thickening_of_ball_Phi hnb hx hx_lt hxPlus_lt
  have hxPlus_mem : xPlus ∈ Metric.thickening ζ XStar := by
    rw [hxPlus_eq]; exact hseg_step (right_mem_segment ℝ _ _)
  have hη_small :
      3 * sb.boundD2Phi ^ 2 * η ^ 2 * ‖rsPerturbDir f ρ x g‖ ^ 2 ≤ 4 * sb.boundDPhi ^ 2 := by
    have h1 : sb.boundD2Phi * η * ‖rsPerturbDir f ρ x g‖ ≤ sb.boundDPhi := by
      linarith [mul_le_mul_of_nonneg_left hv_norm (mul_nonneg hd2Phi_pos.le hη_pos.le)]
    have hsq := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg hd2Phi_pos.le hη_pos.le) (norm_nonneg _)) h1 2
    linarith [sq_nonneg sb.boundDPhi,
      (by ring : 3 * sb.boundD2Phi ^ 2 * η ^ 2 * ‖rsPerturbDir f ρ x g‖ ^ 2 =
        3 * (sb.boundD2Phi * η * ‖rsPerturbDir f ρ x g‖) ^ 2)]
  have hest := Phi_sub_Phi_estimates hnb sb hη_pos
    (inner_rsPerturbDir_gradient_eq_zero f ρ x g) hη_small hseg_step
  have hPhi_diff_sq :
      ‖Φ xPlus - Φ x‖ ^ 2 ≤ 6 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
    have hstep2 : ‖Φ xPlus - Φ x‖ ^ 2 ≤
        4 * sb.boundDPhi ^ 2 * η ^ 2 * ‖rsPerturbDir f ρ x g‖ ^ 2 +
          3 * sb.boundD2Phi ^ 2 * η ^ 4 * ‖gradient f x‖ ^ 4 := by
      simpa only [hxPlus_eq] using hest.2.1
    have hv_sq : ‖rsPerturbDir f ρ x g‖ ^ 2 ≤ (sb.beta * ρ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
    have hg_pow4 : ‖gradient f x‖ ^ 4 ≤ eps0 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hgrad 4
    have h1 : 4 * sb.boundDPhi ^ 2 * η ^ 2 * ‖rsPerturbDir f ρ x g‖ ^ 2 ≤
        4 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hv_sq
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg sb.boundDPhi))
          (sq_nonneg η))
      linarith
    have hsq_d : (sb.boundD2Phi * η * eps0) ^ 2 ≤ ((1 / 2) * sb.boundDPhi) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg hd2Phi_pos.le hη_pos.le) heps0_pos.le)
        hηeps0_dPhi 2
    have hsq_e : eps0 ^ 2 ≤ (sb.beta * ρ) ^ 2 := pow_le_pow_left₀ heps0_pos.le heps0_βρ 2
    have hmul := mul_le_mul hsq_d hsq_e (sq_nonneg _) (sq_nonneg _)
    have h2 : 3 * sb.boundD2Phi ^ 2 * η ^ 4 * ‖gradient f x‖ ^ 4 ≤
        2 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
      calc
        3 * sb.boundD2Phi ^ 2 * η ^ 4 * ‖gradient f x‖ ^ 4
            ≤ 3 * sb.boundD2Phi ^ 2 * η ^ 4 * eps0 ^ 4 :=
              mul_le_mul_of_nonneg_left hg_pow4 (by positivity)
        _ = 3 * ((sb.boundD2Phi * η * eps0) ^ 2 * eps0 ^ 2) * η ^ 2 := by ring
        _ ≤ 3 * (((1 / 2) * sb.boundDPhi) ^ 2 * (sb.beta * ρ) ^ 2) * η ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul zero_le_three)
                (sq_nonneg η)
        _ ≤ 2 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
              have : 0 ≤ sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by positivity
              linarith
    linarith
  have hPhi_seg : segment ℝ (Φ x) (Φ xPlus) ⊆ Metric.thickening ζ XStar := by
    have h6_le_9 : 6 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 ≤
        (3 * sb.boundDPhi * sb.beta * η * ρ) ^ 2 := by
      have : 0 ≤ sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by positivity
      linarith [(by ring : (3 * sb.boundDPhi * sb.beta * η * ρ) ^ 2 =
        9 * (sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2))]
    have hle_3 : ‖Φ xPlus - Φ x‖ ≤ 3 * sb.boundDPhi * sb.beta * η * ρ := by
      rw [← Real.sqrt_sq (norm_nonneg (Φ xPlus - Φ x)),
        ← Real.sqrt_sq (by positivity : 0 ≤ 3 * sb.boundDPhi * sb.beta * η * ρ)]
      exact Real.sqrt_le_sqrt (hPhi_diff_sq.trans h6_le_9)
    exact ((convex_ball (Φ x) ζ).segment_subset (mem_ball_self hnb.zeta_pos)
      (by simpa only [mem_ball, dist_eq_norm] using hle_3.trans_lt hPhi_step_lt)).trans
      (Metric.ball_subset_thickening (hnb.Phi_mem_xStar x hx) ζ)
  have hPhi_mem : Φ x ∈ Metric.thickening ζ XStar :=
    Metric.self_subset_thickening hnb.zeta_pos XStar (hnb.Phi_mem_xStar x hx)
  have hpartr_eq_fderiv :
      partr = fderiv ℝ Φ (Φ x) (gradient (normalizedHessianTrace f) (Φ x)) :=
    gradient_normalizedHessianTrace_comp_eq_fderiv_of_mem_xStar hnb sb
      (hnb.Phi_mem_xStar x hx)
  have hquad := trace_comp_Phi_smooth_upper_bound hnb sb
    (hnb.Phi_mem_xStar x hx) (hnb.Phi_mem_xStar xPlus hxPlus_mem) hPhi_seg
  let r_Phi := Φ xPlus - Φ x - (-η • fderiv ℝ Φ x (rsPerturbDir f ρ x g))
  have hest1 : ‖r_Phi‖ ≤
      (sb.boundD2Phi / 2) * η ^ 2 * (‖gradient f x‖ ^ 2 + ‖rsPerturbDir f ρ x g‖ ^ 2) := by
    simpa only [r_Phi, hxPlus_eq] using hest.1
  have hr_norm : ‖r_Phi‖ ≤ sb.boundD2Phi * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
    have hg_sq := pow_le_pow_left₀ (norm_nonneg _) (hgrad.trans heps0_βρ) 2
    have hv_sq := pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
    calc
      ‖r_Phi‖ ≤
          (sb.boundD2Phi / 2) * η ^ 2 * (‖gradient f x‖ ^ 2 + ‖rsPerturbDir f ρ x g‖ ^ 2) :=
          hest1
      _ ≤ (sb.boundD2Phi / 2) * η ^ 2 * ((sb.beta * ρ) ^ 2 + (sb.beta * ρ) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hg_sq hv_sq) (by positivity)
      _ = sb.boundD2Phi * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by ring
  have hinner_split :
      ⟪partr, Φ xPlus - Φ x⟫ =
        -η * ⟪partr, fderiv ℝ Φ x (rsPerturbDir f ρ x g)⟫ + ⟪partr, r_Phi⟫ := by
    have hsplit : Φ xPlus - Φ x = (-η • fderiv ℝ Φ x (rsPerturbDir f ρ x g)) + r_Phi :=
      (add_sub_cancel _ _).symm
    rw [hsplit, inner_add_right, neg_smul, inner_neg_right, inner_smul_right]; ring
  have hrem_inner : ⟪partr, r_Phi⟫ ≤ L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
    by_cases hf0 : fderiv ℝ Φ (Φ x) = 0
    · have hp0 : partr = 0 := by rw [hpartr_eq_fderiv, hf0, zero_apply]
      rw [hp0, inner_zero_left]; positivity
    · have hdPhi_ge1 :=
        one_le_bound_dPhi_of_fderiv_Phi_ne_zero hnb sb (hnb.Phi_mem_xStar x hx) hf0
      have hpartr_norm : ‖partr‖ ≤ sb.boundD3f := by
        rw [hpartr_eq_fderiv]
        calc
          ‖fderiv ℝ Φ (Φ x) (gradient (normalizedHessianTrace f) (Φ x))‖
              ≤ ‖fderiv ℝ Φ (Φ x)‖ * ‖gradient (normalizedHessianTrace f) (Φ x)‖ :=
                (fderiv ℝ Φ (Φ x)).le_opNorm _
          _ ≤ 1 * sb.boundD3f :=
              mul_le_mul (norm_fderiv_Phi_le_one_of_mem_xStar hnb sb (hnb.Phi_mem_xStar x hx))
                (norm_gradient_normalizedHessianTrace_le hnb.contDiffOn_f sb hPhi_mem)
                (norm_nonneg _) zero_le_one
          _ = sb.boundD3f := one_mul _
      have hd3_d2 : ‖partr‖ * sb.boundD2Phi ≤ L0 := by
        dsimp [L0]
        linarith [mul_le_mul_of_nonneg_right hpartr_norm hd2Phi_pos.le,
          mul_nonneg hdPhi_pos.le sb.bound_d4f_pos.le]
      have h1_dPhi_sq : 1 ≤ sb.boundDPhi ^ 2 := by
        simpa using pow_le_pow_left₀ zero_le_one hdPhi_ge1 2
      calc
        ⟪partr, r_Phi⟫ ≤ ‖partr‖ * ‖r_Phi‖ := real_inner_le_norm _ _
        _ ≤ ‖partr‖ * (sb.boundD2Phi * sb.beta ^ 2 * η ^ 2 * ρ ^ 2) :=
            mul_le_mul_of_nonneg_left hr_norm (norm_nonneg _)
        _ = (‖partr‖ * sb.boundD2Phi) * (sb.beta ^ 2 * η ^ 2 * ρ ^ 2) := by ring
        _ ≤ L0 * (sb.beta ^ 2 * η ^ 2 * ρ ^ 2) :=
            mul_le_mul_of_nonneg_right hd3_d2 (by positivity)
        _ ≤ (L0 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2) * sb.boundDPhi ^ 2 := by
            linarith [mul_le_mul_of_nonneg_left h1_dPhi_sq
              (by positivity : 0 ≤ L0 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2)]
        _ = L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by ring
  have hquad_err : (1 / 2) * L0 * ‖Φ xPlus - Φ x‖ ^ 2 ≤
      3 * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hPhi_diff_sq (by positivity : 0 ≤ (1 / 2) * L0)]
  refine ⟨hxPlus_mem, ?_⟩
  dsimp only [L0, partr, xPlus] at hquad ⊢
  linarith

private lemma rs_step_expected_trace_quadratic
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {η η' ρ eps0 : ℝ} {x : E}
    (hx : x ∈ Metric.thickening ζ XStar)
    (hη_pos : 0 < η) (hη_beta : η ≤ 1 / sb.beta) (hρ_pos : 0 < ρ) (heps0_pos : 0 < eps0)
    (hgrad : ‖gradient f x‖ ≤ eps0)
    (h4ρ_lt : 4 * ρ < ζ)
    (heps0_βρ : eps0 ≤ sb.beta * ρ)
    (hdist_ρ3 : ‖x - Φ x‖ ≤ (1 / 3) * ρ)
    (hηρ_dPhi : sb.boundD2Phi * sb.beta * η * ρ ≤ sb.boundDPhi)
    (hηeps0_dPhi : sb.boundD2Phi * η * eps0 ≤ (1 / 2) * sb.boundDPhi)
    (hPhi_step_lt : 3 * sb.boundDPhi * sb.beta * η * ρ < ζ) :
    let L0 := sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f
    let partr := gradient (normalizedHessianTrace f ∘ Φ) (Φ x)
    ∫ g : Metric.sphere (0 : E) 1,
        normalizedHessianTrace f (Φ (rsStep f η η' ρ eps0 x g))
        ∂TauCeti.Probability.uniformSphereMeasure E -
      normalizedHessianTrace f (Φ x) ≤
      -(1 / 2) * η * ρ ^ 2 * ‖partr‖ ^ 2 + (1 / 3) * L0 * η * ρ ^ 3 * ‖partr‖ +
        4 * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
  intro L0 partr
  have hL0_pos : 0 < L0 :=
    add_pos (mul_pos sb.bound_d2Phi_pos sb.bound_d3f_pos)
      (mul_pos sb.bound_dPhi_pos sb.bound_d4f_pos)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hball : Metric.closedBall x ρ ⊆ Metric.thickening ζ XStar := fun z hz ↦ by
    apply Metric.ball_subset_thickening (hnb.Phi_mem_xStar x hx) ζ
    rw [mem_ball, dist_eq_norm]
    rw [mem_closedBall, dist_eq_norm] at hz
    have hsplit : z - Φ x = (z - x) + (x - Φ x) := by abel
    linarith [hsplit ▸ norm_add_le (z - x) (x - Φ x)]
  have hp := fun g ↦ rs_step_pointwise_trace_upper hnb sb hx hη_pos hη_beta hρ_pos heps0_pos
    hgrad h4ρ_lt heps0_βρ hdist_ρ3 hηρ_dPhi hηeps0_dPhi hPhi_step_lt (η' := η') g
  have hgrad_contOn : ContinuousOn (gradient f) (Metric.thickening ζ XStar) := fun z hz ↦ by
    have hc4 : ContDiffAt ℝ 4 f z :=
      hnb.contDiffOn_f.contDiffAt (Metric.isOpen_thickening.mem_nhds hz)
    have hc1 : ContDiffAt ℝ 1 (gradient f) z := by
      simpa using TauCeti.contDiffAt_iteratedGradientChain hc4 0 (m := 1) (by norm_num)
    exact hc1.continuousAt.continuousWithinAt
  have htr_on : ContinuousOn (normalizedHessianTrace f) (Metric.thickening ζ XStar) :=
    fun z hz ↦ by
      have hc3 : ContDiffAt ℝ 3 f z :=
        (hnb.contDiffOn_f.contDiffAt (Metric.isOpen_thickening.mem_nhds hz)).of_le (by norm_num)
      exact (differentiableAt_normalizedHessianTrace hc3).continuousAt.continuousWithinAt
  have htr_comp : ContinuousOn (fun z ↦ normalizedHessianTrace f (Φ z))
      (Metric.thickening ζ XStar) :=
    htr_on.comp hnb.contDiffOn_Phi.continuousOn fun z hz ↦
      Metric.self_subset_thickening hnb.zeta_pos XStar (hnb.Phi_mem_xStar z hz)
  have hcont_perturb : Continuous (fun g : Metric.sphere (0 : E) 1 ↦ rsPerturbDir f ρ x g) := by
    have hproj_cont : Continuous (projPerp (gradient f x)) :=
      ((Submodule.span ℝ {gradient f x})ᗮ.starProjection).continuous
    refine hproj_cont.comp (hgrad_contOn.comp_continuous
      (continuous_const.add (continuous_const.smul continuous_subtype_val)) fun g ↦ hball ?_)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      norm_eq_of_mem_sphere g, mul_one, Real.norm_of_nonneg hρ_pos.le]
  have hxPlus_cont : Continuous (fun g : Metric.sphere (0 : E) 1 ↦ rsStep f η η' ρ eps0 x g) := by
    have hfun : (fun g : Metric.sphere (0 : E) 1 ↦ rsStep f η η' ρ eps0 x g) =
        fun g ↦ x - η • (gradient f x + rsPerturbDir f ρ x g) := by
      ext g; rw [rsStep_of_le hgrad, rsPerturbDir_def]
    rw [hfun]
    exact continuous_const.sub (continuous_const.smul (continuous_const.add hcont_perturb))
  have hint_next : Integrable (fun g : Metric.sphere (0 : E) 1 ↦
      normalizedHessianTrace f (Φ (rsStep f η η' ρ eps0 x g))) μ :=
    integrable_uniformSphereMeasure_of_continuous
      (htr_comp.comp_continuous hxPlus_cont fun g ↦ (hp g).1)
  have hint_v : Integrable (fun g : Metric.sphere (0 : E) 1 ↦
      fderiv ℝ Φ x (rsPerturbDir f ρ x g)) μ :=
    integrable_uniformSphereMeasure_of_continuous ((fderiv ℝ Φ x).continuous.comp hcont_perturb)
  have hint1 : Integrable (fun g : Metric.sphere (0 : E) 1 ↦
      -η * ⟪partr, fderiv ℝ Φ x (rsPerturbDir f ρ x g)⟫) μ :=
    ((hint_v.inner_const partr).congr (Eventually.of_forall fun g ↦ by
      dsimp only; rw [real_inner_comm])).const_mul (-η)
  have hint_mono :
      ∫ g : Metric.sphere (0 : E) 1,
          normalizedHessianTrace f (Φ (rsStep f η η' ρ eps0 x g)) ∂μ -
        normalizedHessianTrace f (Φ x) ≤
      -η * ⟪partr, ∫ g : Metric.sphere (0 : E) 1, fderiv ℝ Φ x (rsPerturbDir f ρ x g) ∂μ⟫ +
        4 * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
    have hconst_int : ∫ _g : Metric.sphere (0 : E) 1, normalizedHessianTrace f (Φ x) ∂μ =
        normalizedHessianTrace f (Φ x) := by simp
    rw [← hconst_int, ← integral_sub hint_next (integrable_const (normalizedHessianTrace f (Φ x)))]
    calc
      ∫ g : Metric.sphere (0 : E) 1,
          (normalizedHessianTrace f (Φ (rsStep f η η' ρ eps0 x g)) -
            normalizedHessianTrace f (Φ x)) ∂μ
          ≤ ∫ g : Metric.sphere (0 : E) 1,
              (-η * ⟪partr, fderiv ℝ Φ x (rsPerturbDir f ρ x g)⟫ +
                4 * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2) ∂μ :=
            integral_mono (hint_next.sub (integrable_const _))
              (hint1.add (integrable_const _)) fun g ↦ (hp g).2
      _ = -η * ⟪partr, ∫ g : Metric.sphere (0 : E) 1, fderiv ℝ Φ x (rsPerturbDir f ρ x g) ∂μ⟫ +
            4 * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
            rw [integral_add hint1 (integrable_const _), integral_const, smul_eq_mul,
              probReal_univ, one_mul, integral_const_mul, integral_inner hint_v partr]
  have hpartr_eq_fderiv :
      partr = fderiv ℝ Φ (Φ x) (gradient (normalizedHessianTrace f) (Φ x)) :=
    gradient_normalizedHessianTrace_comp_eq_fderiv_of_mem_xStar hnb sb
      (hnb.Phi_mem_xStar x hx)
  let E_v := ∫ g : Metric.sphere (0 : E) 1, fderiv ℝ Φ x (rsPerturbDir f ρ x g) ∂μ
  let target := ((1 / 2) * ρ ^ 2) • partr
  have hE_diff : ‖E_v - target‖ ≤ (1 / 3) * L0 * ρ ^ 3 := by
    have hexp := rs_trace_gradient_expectation hnb sb hρ_pos.le hx hball
    have hrew : target =
        ((1 / 2) * ρ ^ 2) • fderiv ℝ Φ (Φ x) (gradient (normalizedHessianTrace f) (Φ x)) := by
      dsimp [target]; rw [← hpartr_eq_fderiv]
    have hexp' : ‖E_v - target‖ ≤ (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ + (1 / 6) * L0 * ρ ^ 3 := by
      rw [hrew]; exact hexp
    linarith [mul_le_mul_of_nonneg_left hdist_ρ3 (by positivity : 0 ≤ (1 / 2) * L0 * ρ ^ 2)]
  have h1 : ⟪partr, E_v⟫ = (1 / 2) * ρ ^ 2 * ‖partr‖ ^ 2 + ⟪partr, E_v - target⟫ := by
    calc
      ⟪partr, E_v⟫ = ⟪partr, target + (E_v - target)⟫ := by rw [add_sub_cancel]
      _ = ⟪partr, target⟫ + ⟪partr, E_v - target⟫ := inner_add_right _ _ _
      _ = (1 / 2) * ρ ^ 2 * ‖partr‖ ^ 2 + ⟪partr, E_v - target⟫ := by
            dsimp [target]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have h2 : -⟪partr, E_v - target⟫ ≤ ‖partr‖ * ((1 / 3) * L0 * ρ ^ 3) :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hE_diff (norm_nonneg _)))
  have hinner_main : -η * ⟪partr, E_v⟫ ≤
      -(1 / 2) * η * ρ ^ 2 * ‖partr‖ ^ 2 + (1 / 3) * L0 * η * ρ ^ 3 * ‖partr‖ := by
    rw [h1]; linarith [mul_le_mul_of_nonneg_left h2 hη_pos.le]
  linarith

private lemma rs_trace_descent_of_c_ge
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {c_η ε δ η' : ℝ} (hc_η : 32 ≤ c_η)
    (hε_pos : 0 < ε) (hε_le : ε ≤ (rsSmallSqrtBound α sb c_η) ^ 2)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    {x : E} (hx : x ∈ Metric.thickening ζ XStar) :
    let L0 := sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f
    let D := L0 ^ 3 * sb.boundDPhi ^ 2 * sb.beta ^ 2
    let η := (1 / (c_η * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)) * δ * ε
    let ρ := (1 / (32 * L0)) * δ * Real.sqrt ε
    let eps0 := (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
    let partr := gradient (normalizedHessianTrace f ∘ Φ) (Φ x)
    ‖gradient f x‖ ≤ eps0 →
    (Real.sqrt ε ≤ ‖partr‖ →
      ∫ g : Metric.sphere (0 : E) 1,
          normalizedHessianTrace f (Φ (rsStep f η η' ρ eps0 x g))
          ∂TauCeti.Probability.uniformSphereMeasure E -
        normalizedHessianTrace f (Φ x) ≤
        -(1 / (4 * 32 ^ 2 * c_η * D)) * δ ^ 3 * ε ^ 3) ∧
    (‖partr‖ ≤ Real.sqrt ε →
      ∫ g : Metric.sphere (0 : E) 1,
          normalizedHessianTrace f (Φ (rsStep f η η' ρ eps0 x g))
          ∂TauCeti.Probability.uniformSphereMeasure E -
        normalizedHessianTrace f (Φ x) ≤
        (1 / (4 * 32 ^ 2 * c_η * D)) * δ ^ 4 * ε ^ 3) := by
  intro L0 D η ρ eps0 partr hgrad
  obtain ⟨hη_pos, hη_beta, _, hρ_pos, heps0_pos, _, h4ρ_lt, heps0_βρ, heps0_ρ3, hηρ_dPhi,
    hηeps0_dPhi, hPhi_step_lt⟩ :=
    rs_params_regimes_of_le_sqrtBound hnb sb hc_η hε_pos hε_le hδ_pos hδ_lt
  have hα_pos : 0 < α := hnb.alpha_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have hdPhi_pos : 0 < sb.boundDPhi := sb.bound_dPhi_pos
  have hc_pos : 0 < c_η := by linarith
  have hL0_pos : 0 < L0 := add_pos (mul_pos sb.bound_d2Phi_pos sb.bound_d3f_pos)
    (mul_pos hdPhi_pos sb.bound_d4f_pos)
  have hD_pos : 0 < D := mul_pos (mul_pos (pow_pos hL0_pos 3) (pow_pos hdPhi_pos 2))
    (pow_pos hβ_pos 2)
  have hdist_ρ3 : ‖x - Φ x‖ ≤ (1 / 3) * ρ :=
    ((local_pl_and_lipschitz_bounds hnb sb hx).2.2.1.trans
      (mul_le_mul_of_nonneg_left hgrad (by positivity))).trans heps0_ρ3
  have hexp_quad := rs_step_expected_trace_quadratic hnb sb hx hη_pos hη_beta hρ_pos heps0_pos
    hgrad h4ρ_lt heps0_βρ hdist_ρ3 hηρ_dPhi hηeps0_dPhi hPhi_step_lt (η' := η')
  have hsq_ε : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε_pos.le
  have hpow3_ε : (Real.sqrt ε) ^ 3 = ε * Real.sqrt ε := by rw [pow_succ, hsq_ε]
  have hη_alt : η = (L0 ^ 2 / (c_η * D)) * δ * ε := by
    dsimp [η, D]; field_simp [hc_pos.ne', hL0_pos.ne', hdPhi_pos.ne', hβ_pos.ne']
  have hρ_sq : ρ ^ 2 = (1 / (32 ^ 2 * L0 ^ 2)) * δ ^ 2 * ε := by
    dsimp [ρ]; rw [mul_pow, mul_pow, hsq_ε]; field_simp [hL0_pos.ne']
  have hρ_pow3 : ρ ^ 3 = (1 / (32 ^ 3 * L0 ^ 3)) * δ ^ 3 * (ε * Real.sqrt ε) := by
    dsimp [ρ]; rw [mul_pow, mul_pow, hpow3_ε]; field_simp [hL0_pos.ne']
  have hterm1 :
      -(1 / 2) * η * ρ ^ 2 * ‖partr‖ ^ 2 =
        ((1 / (2 * 32 ^ 2 * c_η * D)) * δ ^ 3 * ε ^ 2) * (-‖partr‖ ^ 2) := by
    rw [hη_alt, hρ_sq]; field_simp [hc_pos.ne', hL0_pos.ne', hD_pos.ne']
  have hterm2 :
      (1 / 3) * L0 * η * ρ ^ 3 * ‖partr‖ ≤
        ((1 / (2 * 32 ^ 2 * c_η * D)) * δ ^ 3 * ε ^ 2) *
          ((1 / 4) * δ * Real.sqrt ε * ‖partr‖) := by
    have heq_lhs :
        (1 / 3) * L0 * η * ρ ^ 3 * ‖partr‖ =
          (1 / (3 * 32 ^ 3 * c_η * D)) * (δ ^ 4 * ε ^ 2 * Real.sqrt ε * ‖partr‖) := by
      rw [hη_alt, hρ_pow3]; field_simp [hc_pos.ne', hL0_pos.ne', hD_pos.ne']
    have hcoeff : 1 / (3 * 32 ^ 3 * c_η * D) ≤ 1 / (8 * 32 ^ 2 * c_η * D) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : 0 ≤ c_η * D := mul_nonneg hc_pos.le hD_pos.le
      linarith
    rw [heq_lhs]
    exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq
      (by field_simp [hc_pos.ne', hD_pos.ne']; ring)
  have hterm3 :
      4 * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 ≤
        ((1 / (2 * 32 ^ 2 * c_η * D)) * δ ^ 3 * ε ^ 2) * ((1 / 4) * δ * ε) := by
    have hD_sub : sb.boundDPhi ^ 2 * sb.beta ^ 2 = D / L0 ^ 3 := by
      dsimp [D]; field_simp [hL0_pos.ne']
    have heq_lhs :
        4 * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 =
          (4 / (32 ^ 2 * c_η ^ 2 * D)) * (δ ^ 4 * ε ^ 3) := by
      calc
        4 * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2
            = 4 * L0 * (sb.boundDPhi ^ 2 * sb.beta ^ 2) * η ^ 2 * ρ ^ 2 := by ring
        _ = 4 * L0 * (D / L0 ^ 3) * η ^ 2 * ρ ^ 2 := by rw [hD_sub]
        _ = (4 / (32 ^ 2 * c_η ^ 2 * D)) * (δ ^ 4 * ε ^ 3) := by
            rw [hη_alt, hρ_sq]; field_simp [hc_pos.ne', hL0_pos.ne', hD_pos.ne']
    have hcoeff : 4 / (32 ^ 2 * c_η ^ 2 * D) ≤ 1 / (8 * 32 ^ 2 * c_η * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 0 ≤ 32 ^ 2 * c_η * D := by positivity
      calc
        4 * (8 * 32 ^ 2 * c_η * D) = 32 * (32 ^ 2 * c_η * D) := by ring
        _ ≤ c_η * (32 ^ 2 * c_η * D) := mul_le_mul_of_nonneg_right hc_η h2
        _ = 1 * (32 ^ 2 * c_η ^ 2 * D) := by ring
    rw [heq_lhs]
    exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq
      (by field_simp [hc_pos.ne', hD_pos.ne']; ring)
  have hquad_bound :
      ∫ g : Metric.sphere (0 : E) 1,
          normalizedHessianTrace f (Φ (rsStep f η η' ρ eps0 x g))
          ∂TauCeti.Probability.uniformSphereMeasure E -
        normalizedHessianTrace f (Φ x) ≤
        ((1 / (2 * 32 ^ 2 * c_η * D)) * δ ^ 3 * ε ^ 2) *
          (-‖partr‖ ^ 2 + (1 / 4) * δ * Real.sqrt ε * ‖partr‖ + (1 / 4) * δ * ε) := by
    dsimp only [L0, partr] at hexp_quad
    linarith [hexp_quad, hterm1, hterm2, hterm3]
  have hS_nn : 0 ≤ (1 / (2 * 32 ^ 2 * c_η * D)) * δ ^ 3 * ε ^ 2 := by positivity
  refine ⟨fun hlarge ↦ ?_, fun hsmall ↦ ?_⟩
  · have hε_le_sq : ε ≤ ‖partr‖ ^ 2 :=
      hsq_ε.symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hlarge 2)
    have hsqrt_le : Real.sqrt ε * ‖partr‖ ≤ ‖partr‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hlarge (norm_nonneg partr)).trans_eq (sq ‖partr‖).symm
    have hpoly : -‖partr‖ ^ 2 + (1 / 4) * δ * Real.sqrt ε * ‖partr‖ + (1 / 4) * δ * ε ≤
        -(1 / 2) * ε := by
      linarith [mul_le_mul hδ_lt.le hsqrt_le (by positivity) zero_le_one,
        mul_le_mul hδ_lt.le hε_le_sq hε_pos.le zero_le_one]
    exact hquad_bound.trans ((mul_le_mul_of_nonneg_left hpoly hS_nn).trans_eq
      (by field_simp [hc_pos.ne', hD_pos.ne']; ring))
  · have hsqrt_le : Real.sqrt ε * ‖partr‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hε_pos.le)
    have hpoly : -‖partr‖ ^ 2 + (1 / 4) * δ * Real.sqrt ε * ‖partr‖ + (1 / 4) * δ * ε ≤
        (1 / 2) * δ * ε := by
      linarith [mul_le_mul_of_nonneg_left hsqrt_le hδ_pos.le, sq_nonneg ‖partr‖]
    exact hquad_bound.trans ((mul_le_mul_of_nonneg_left hpoly hS_nn).trans_eq
      (by field_simp [hc_pos.ne', hD_pos.ne']; ring))

/-- Formal one-step expected trace change inequality: under `LocalMinimaNeighborhood` and
`SmoothnessBounds`, there exist an absolute constant `c > 0` (`c = 1 / 131072`) and a threshold
`ε_max > 0` such that for all `0 < ε ≤ ε_max`, `δ ∈ (0, 1)`, and `x ∈ Metric.thickening ζ XStar`
with `‖∇f(x)‖ ≤ eps0`, the one-step expected Hessian trace change satisfies both the `Ω(δ³ ε³)`
descent bound when `‖∇(tr̄ ∘ Φ)(Φ(x))‖ ≥ √ε` and the `O(δ⁴ ε³)` drift bound when
`‖∇(tr̄ ∘ Φ)(Φ(x))‖ ≤ √ε`. -/
theorem rs_trace_descent_formal
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (sb : SmoothnessBounds f Φ XStar ζ) :
    let L0 := sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f
    let D := L0 ^ 3 * sb.boundDPhi ^ 2 * sb.beta ^ 2
    ∃ c > (0 : ℝ), ∃ ε_max > (0 : ℝ), ∀ ⦃ε δ η' : ℝ⦄, 0 < ε → ε ≤ ε_max → 0 < δ → δ < 1 →
      let η := (1 / (32 * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)) * δ * ε
      let ρ := (1 / (32 * L0)) * δ * Real.sqrt ε
      let eps0 := (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
      ∀ ⦃x : E⦄, x ∈ Metric.thickening ζ XStar → ‖gradient f x‖ ≤ eps0 →
        let partr := gradient (normalizedHessianTrace f ∘ Φ) (Φ x)
        (Real.sqrt ε ≤ ‖partr‖ →
          ∫ g : Metric.sphere (0 : E) 1, normalizedHessianTrace f (Φ (rsStep f η η' ρ eps0 x g))
              ∂TauCeti.Probability.uniformSphereMeasure E -
            normalizedHessianTrace f (Φ x) ≤ -(c / D) * δ ^ 3 * ε ^ 3) ∧
        (‖partr‖ ≤ Real.sqrt ε →
          ∫ g : Metric.sphere (0 : E) 1, normalizedHessianTrace f (Φ (rsStep f η η' ρ eps0 x g))
              ∂TauCeti.Probability.uniformSphereMeasure E -
            normalizedHessianTrace f (Φ x) ≤ (c / D) * δ ^ 4 * ε ^ 3) := by
  intro L0 D
  refine ⟨1 / (4 * 32 ^ 3 : ℝ), by norm_num, (rsSmallSqrtBound α sb 32) ^ 2,
    sq_pos_of_pos (rsSmallSqrtBound_pos hnb sb le_rfl), ?_⟩
  intro ε δ η' hε_pos hε_le hδ_pos hδ_lt η ρ eps0 x hx hgrad partr
  have hmain :=
    rs_trace_descent_of_c_ge hnb sb (η' := η') le_rfl hε_pos hε_le hδ_pos hδ_lt hx hgrad
  have hL0_pos : 0 < L0 := add_pos (mul_pos sb.bound_d2Phi_pos sb.bound_d3f_pos)
    (mul_pos sb.bound_dPhi_pos sb.bound_d4f_pos)
  have hD_pos : 0 < D := mul_pos (mul_pos (pow_pos hL0_pos 3) (pow_pos sb.bound_dPhi_pos 2))
    (pow_pos sb.beta_pos 2)
  have hconst_eq : (1 / (4 * 32 ^ 3 : ℝ)) / D = 1 / (4 * 32 ^ 2 * 32 * D) := by
    field_simp [hD_pos.ne']
  simpa only [hconst_eq] using hmain

/-- Large-gradient trace descent corollary: when `√ε ≤ ‖∇(tr̄ ∘ Φ)(Φ(x))‖`, one step of Randomly
Smoothed Perturbation decreases `tr̄(Φ(x))` in expectation by at least `(c / D) * δ ^ 3 * ε ^ 3`. -/
theorem rs_trace_descent
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (sb : SmoothnessBounds f Φ XStar ζ) :
    let L0 := sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f
    ∃ c > (0 : ℝ), ∃ ε_max > (0 : ℝ),
      ∀ ⦃ε δ η' : ℝ⦄, 0 < ε → ε ≤ ε_max → 0 < δ → δ < 1 →
        let η := (1 / (32 * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)) * δ * ε
        let ρ := (1 / (32 * L0)) * δ * Real.sqrt ε
        ∀ ⦃x : E⦄, x ∈ Metric.thickening ζ XStar →
          ‖gradient f x‖ ≤ (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ →
          Real.sqrt ε ≤ ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ →
          ∫ g : Metric.sphere (0 : E) 1,
              normalizedHessianTrace f (Φ (rsStep f η η' ρ
                ((2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ) x g))
              ∂TauCeti.Probability.uniformSphereMeasure E -
            normalizedHessianTrace f (Φ x) ≤
            -(c / (L0 ^ 3 * sb.boundDPhi ^ 2 * sb.beta ^ 2)) * δ ^ 3 * ε ^ 3 := by
  obtain ⟨c, hc, ε_max, hε_max, hformal⟩ := rs_trace_descent_formal hnb sb
  exact ⟨c, hc, ε_max, hε_max, fun ε δ η' hε hεm hδ0 hδ1 x hx hgrad hlarge ↦
    (hformal hε hεm hδ0 hδ1 hx hgrad).1 hlarge⟩

/-- Small-gradient trace drift corollary: when `‖∇(tr̄ ∘ Φ)(Φ(x))‖ ≤ √ε`, one step of Randomly
Smoothed Perturbation increases `tr̄(Φ(x))` in expectation by at most `(c / D) * δ ^ 4 * ε ^ 3`. -/
theorem rs_trace_descent_small
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (sb : SmoothnessBounds f Φ XStar ζ) :
    let L0 := sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f
    let D := L0 ^ 3 * sb.boundDPhi ^ 2 * sb.beta ^ 2
    ∃ c > (0 : ℝ), ∃ ε_max > (0 : ℝ), ∀ ⦃ε δ η' : ℝ⦄, 0 < ε → ε ≤ ε_max → 0 < δ → δ < 1 →
      ∀ ⦃x : E⦄, x ∈ Metric.thickening ζ XStar →
        let η := (1 / (32 * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)) * δ * ε
        let ρ := (1 / (32 * L0)) * δ * Real.sqrt ε
        let eps0 := (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
        ‖gradient f x‖ ≤ eps0 →
        ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ ≤ Real.sqrt ε →
        ∫ g : Metric.sphere (0 : E) 1, normalizedHessianTrace f (Φ (rsStep f η η' ρ eps0 x g))
            ∂TauCeti.Probability.uniformSphereMeasure E -
          normalizedHessianTrace f (Φ x) ≤ (c / D) * δ ^ 4 * ε ^ 3 := by
  obtain ⟨c, hc, ε_max, hε_max, hformal⟩ := rs_trace_descent_formal hnb sb
  exact ⟨c, hc, ε_max, hε_max, fun ε δ η' hε hεm hδ0 hδ1 x hx hgrad hsmall ↦
    (hformal hε hεm hδ0 hδ1 hx hgrad).2 hsmall⟩

end TraceDescent

section EscapeGuarantees

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] in
private lemma closedBall_subset_thickening_of_mem_sub
    {XStar : Set E} {ζ ρ : ℝ} {x : E} (hρ : 0 ≤ ρ)
    (hx : x ∈ Metric.thickening (ζ - ρ) XStar) :
    x ∈ Metric.thickening ζ XStar ∧
    Metric.closedBall x ρ ⊆ Metric.thickening ζ XStar := by
  obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.mp hx
  refine ⟨Metric.mem_thickening_iff.mpr ⟨z, hz, by linarith⟩, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall] at hy
  exact Metric.mem_thickening_iff.mpr ⟨z, hz,
    (dist_triangle y x z).trans_lt (by linarith)⟩

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma continuousOn_gradient_f_thickening
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) :
    ContinuousOn (gradient f) (Metric.thickening ζ XStar) := fun z hz ↦ by
  have hc4 : ContDiffAt ℝ 4 f z :=
    hnb.contDiffOn_f.contDiffAt (Metric.isOpen_thickening.mem_nhds hz)
  have hc1 : ContDiffAt ℝ 1 (gradient f) z := by
    simpa using TauCeti.contDiffAt_iteratedGradientChain hc4 0 (m := 1) (by norm_num)
  exact hc1.continuousAt.continuousWithinAt

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma continuousOn_trace_comp_Phi_thickening
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) :
    ContinuousOn (fun z ↦ normalizedHessianTrace f (Φ z)) (Metric.thickening ζ XStar) := by
  have htr_on : ContinuousOn (normalizedHessianTrace f) (Metric.thickening ζ XStar) :=
    fun z hz ↦ by
      have hc3 : ContDiffAt ℝ 3 f z :=
        (hnb.contDiffOn_f.contDiffAt (Metric.isOpen_thickening.mem_nhds hz)).of_le (by norm_num)
      exact (differentiableAt_normalizedHessianTrace hc3).continuousAt.continuousWithinAt
  exact htr_on.comp hnb.contDiffOn_Phi.continuousOn fun z hz ↦
    Metric.self_subset_thickening hnb.zeta_pos XStar (hnb.Phi_mem_xStar z hz)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma continuousOn_grad_trace_comp_Phi_thickening
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ) :
    ContinuousOn (fun z ↦ gradient (normalizedHessianTrace f ∘ Φ) (Φ z))
      (Metric.thickening ζ XStar) := by
  have hg_lip : ∀ u ∈ Metric.thickening ζ XStar, ∀ v ∈ Metric.thickening ζ XStar,
      ‖fderiv ℝ Φ u (gradient (normalizedHessianTrace f) u) -
          fderiv ℝ Φ v (gradient (normalizedHessianTrace f) v)‖ ≤
        (sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f) * ‖u - v‖ := by
    intro u hu v hv
    let u₁ := gradient (normalizedHessianTrace f) u
    let u₂ := gradient (normalizedHessianTrace f) v
    have hsplit : fderiv ℝ Φ u u₁ - fderiv ℝ Φ v u₂ =
        (fderiv ℝ Φ u - fderiv ℝ Φ v) u₁ + fderiv ℝ Φ v (u₁ - u₂) := by simp [map_sub]
    rw [hsplit]
    calc
      ‖(fderiv ℝ Φ u - fderiv ℝ Φ v) u₁ + fderiv ℝ Φ v (u₁ - u₂)‖
          ≤ ‖fderiv ℝ Φ u - fderiv ℝ Φ v‖ * ‖u₁‖ + ‖fderiv ℝ Φ v‖ * ‖u₁ - u₂‖ :=
            (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
              (ContinuousLinearMap.le_opNorm _ _))
      _ ≤ (sb.boundD2Phi * ‖u - v‖) * sb.boundD3f + sb.boundDPhi * (sb.boundD4f * ‖u - v‖) :=
          add_le_add
            (mul_le_mul (sb.lipschitz_fderiv_Phi u hu v hv)
              (norm_gradient_normalizedHessianTrace_le hnb.contDiffOn_f sb hu) (norm_nonneg _)
              (mul_nonneg sb.bound_d2Phi_pos.le (norm_nonneg _)))
            (mul_le_mul (sb.norm_fderiv_Phi_le v hv)
              (lipschitz_gradient_normalizedHessianTrace hnb.contDiffOn_f sb hu hv)
              (norm_nonneg _) sb.bound_dPhi_pos.le)
      _ = (sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f) * ‖u - v‖ := by ring
  have hg_cont : ContinuousOn (fun u ↦ fderiv ℝ Φ u (gradient (normalizedHessianTrace f) u))
      (Metric.thickening ζ XStar) := by
    refine Metric.continuousOn_iff.mpr fun u hu ε hε ↦ ?_
    let L0 := sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f
    have hL0_pos : 0 < L0 := add_pos (mul_pos sb.bound_d2Phi_pos sb.bound_d3f_pos)
      (mul_pos sb.bound_dPhi_pos sb.bound_d4f_pos)
    refine ⟨ε / L0, div_pos hε hL0_pos, fun v hv huv ↦ ?_⟩
    rw [dist_eq_norm] at huv ⊢
    exact (hg_lip v hv u hu).trans_lt
      ((mul_lt_mul_of_pos_left huv hL0_pos).trans_eq (mul_div_cancel₀ ε hL0_pos.ne'))
  have hcomp := hg_cont.comp hnb.contDiffOn_Phi.continuousOn fun z hz ↦
    Metric.self_subset_thickening hnb.zeta_pos XStar (hnb.Phi_mem_xStar z hz)
  refine hcomp.congr fun z hz ↦ ?_
  exact gradient_normalizedHessianTrace_comp_eq_fderiv_of_mem_xStar hnb sb
    (hnb.Phi_mem_xStar z hz)

omit [Nontrivial E] in
private lemma measurable_rsSurrogateFromGrad
    {g_meas : E → E} (hg_meas : Measurable g_meas) (η η' ρ eps0 : ℝ) :
    Measurable fun p : E × Metric.sphere (0 : E) 1 ↦
      if ‖g_meas p.1‖ ≤ eps0 then
        p.1 - η • (g_meas p.1 + projPerp (g_meas p.1) (g_meas (p.1 + ρ • (p.2 : E))))
      else
        p.1 - η' • g_meas p.1 := by
  classical
  have heq : (fun p : E × Metric.sphere (0 : E) 1 ↦
      if ‖g_meas p.1‖ ≤ eps0 then
        p.1 - η • (g_meas p.1 + projPerp (g_meas p.1) (g_meas (p.1 + ρ • (p.2 : E))))
      else
        p.1 - η' • g_meas p.1) =
      fun p : E × Metric.sphere (0 : E) 1 ↦
        if ‖g_meas p.1‖ ≤ eps0 then
          p.1 - η • (g_meas p.1 +
            (g_meas (p.1 + ρ • (p.2 : E)) -
              (⟪g_meas p.1, g_meas (p.1 + ρ • (p.2 : E))⟫ / ‖g_meas p.1‖ ^ 2) • g_meas p.1))
        else
          p.1 - η' • g_meas p.1 := by
    ext p
    rw [projPerp_eq_sub]
  rw [heq]
  have hgx : Measurable fun p : E × Metric.sphere (0 : E) 1 ↦ g_meas p.1 :=
    hg_meas.comp measurable_fst
  have hshift_cont : Continuous fun q : E × E ↦ q.1 + ρ • q.2 :=
    continuous_fst.add (continuous_const.smul continuous_snd)
  have hshift : Measurable fun p : E × Metric.sphere (0 : E) 1 ↦ p.1 + ρ • (p.2 : E) :=
    hshift_cont.measurable.comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hg_shift : Measurable fun p : E × Metric.sphere (0 : E) 1 ↦ g_meas (p.1 + ρ • (p.2 : E)) :=
    hg_meas.comp hshift
  have hpair : Measurable fun p : E × Metric.sphere (0 : E) 1 ↦
      (g_meas p.1, g_meas (p.1 + ρ • (p.2 : E))) := hgx.prodMk hg_shift
  have hproj_raw : Measurable fun q : E × E ↦
      q.2 - (⟪q.1, q.2⟫ / ‖q.1‖ ^ 2) • q.1 := by
    have hinner : Measurable fun q : E × E ↦ ⟪q.1, q.2⟫ :=
      (continuous_fst.inner continuous_snd).measurable
    have hnsq : Measurable fun q : E × E ↦ ‖q.1‖ ^ 2 :=
      ((continuous_fst.norm).pow 2).measurable
    have hsm : Measurable fun q : E × E ↦ (⟪q.1, q.2⟫ / ‖q.1‖ ^ 2) • q.1 :=
      continuous_smul.measurable.comp ((hinner.div hnsq).prodMk measurable_fst)
    exact measurable_snd.sub hsm
  have hproj : Measurable fun p : E × Metric.sphere (0 : E) 1 ↦
      g_meas (p.1 + ρ • (p.2 : E)) -
        (⟪g_meas p.1, g_meas (p.1 + ρ • (p.2 : E))⟫ / ‖g_meas p.1‖ ^ 2) • g_meas p.1 :=
    hproj_raw.comp hpair
  have hcomb1_cont : Continuous fun q : E × E × E ↦ q.1 - η • (q.2.1 + q.2.2) :=
    continuous_fst.sub
      (continuous_const.smul
        ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)))
  have hbranch1 : Measurable fun p : E × Metric.sphere (0 : E) 1 ↦
      p.1 - η • (g_meas p.1 +
        (g_meas (p.1 + ρ • (p.2 : E)) -
          (⟪g_meas p.1, g_meas (p.1 + ρ • (p.2 : E))⟫ / ‖g_meas p.1‖ ^ 2) • g_meas p.1)) :=
    hcomb1_cont.measurable.comp (measurable_fst.prodMk (hgx.prodMk hproj))
  have hcomb2_cont : Continuous fun q : E × E ↦ q.1 - η' • q.2 :=
    continuous_fst.sub (continuous_const.smul continuous_snd)
  have hbranch2 : Measurable fun p : E × Metric.sphere (0 : E) 1 ↦ p.1 - η' • g_meas p.1 :=
    hcomb2_cont.measurable.comp (measurable_fst.prodMk hgx)
  have hcond : MeasurableSet {p : E × Metric.sphere (0 : E) 1 | ‖g_meas p.1‖ ≤ eps0} :=
    (continuous_norm.measurable.comp hgx) measurableSet_Iic
  exact Measurable.ite hcond hbranch1 hbranch2

omit [Nontrivial E] in
private lemma exists_measurable_rsStep_surrogate
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α η η' ρ eps0 : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (hρ : 0 ≤ ρ) :
    ∃ mstep : E → Metric.sphere (0 : E) 1 → E,
      Measurable (Function.uncurry mstep) ∧
      ∀ x ∈ Metric.thickening (ζ - ρ) XStar, ∀ g : Metric.sphere (0 : E) 1,
        rsStep f η η' ρ eps0 x g = mstep x g := by
  classical
  have hg_ex : ∃ g_meas : E → E, Measurable g_meas ∧
      ∀ z ∈ Metric.thickening ζ XStar, g_meas z = gradient f z :=
    ⟨(Metric.thickening ζ XStar).piecewise (gradient f) fun _ ↦ 0,
     measurable_piecewise_of_continuousOn_open Metric.isOpen_thickening
       (continuousOn_gradient_f_thickening hnb) 0,
     fun z hz ↦ Set.piecewise_eq_of_mem _ _ _ hz⟩
  obtain ⟨g_meas, hg_meas, hg_eq⟩ := hg_ex
  refine ⟨fun x g ↦
      if ‖g_meas x‖ ≤ eps0 then
        x - η • (g_meas x + projPerp (g_meas x) (g_meas (x + ρ • (g : E))))
      else
        x - η' • g_meas x,
    measurable_rsSurrogateFromGrad hg_meas η η' ρ eps0, ?_⟩
  intro x hx g
  obtain ⟨hxU, hball⟩ := closedBall_subset_thickening_of_mem_sub hρ hx
  have hxρU : x + ρ • (g : E) ∈ Metric.thickening ζ XStar := by
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      norm_eq_of_mem_sphere g, mul_one, Real.norm_of_nonneg hρ]
  dsimp only
  rw [rsStep_def, hg_eq x hxU, hg_eq (x + ρ • (g : E)) hxρU]

omit [Nontrivial E] in
private lemma measurableSet_good_and_else_inter
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α ρ ε eps0 : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    (hρ : 0 ≤ ρ) :
    let U_inv := Metric.thickening (ζ - ρ) XStar
    MeasurableSet (U_inv ∩ {x : E | IsApproxFlatLocalMin f Φ ε (Real.sqrt ε) x}) ∧
    MeasurableSet (U_inv ∩ {x : E | eps0 < ‖gradient f x‖}) := by
  intro U_inv
  have hU_sub : U_inv ⊆ Metric.thickening ζ XStar :=
    fun x hx ↦ (closedBall_subset_thickening_of_mem_sub hρ hx).1
  have hU_open : IsOpen U_inv := Metric.isOpen_thickening
  have hPhi_cont : ContinuousOn Φ U_inv := hnb.contDiffOn_Phi.continuousOn.mono hU_sub
  have hd_cont : ContinuousOn (fun x ↦ ‖x - Φ x‖) U_inv :=
    (continuousOn_id.sub hPhi_cont).norm
  have hg_cont : ContinuousOn (fun x ↦ ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖) U_inv :=
    ((continuousOn_grad_trace_comp_Phi_thickening hnb sb).mono hU_sub).norm
  have hgf_cont : ContinuousOn (fun x ↦ ‖gradient f x‖) U_inv :=
    ((continuousOn_gradient_f_thickening hnb).mono hU_sub).norm
  have hgood1 : MeasurableSet (U_inv ∩ {x : E | ‖x - Φ x‖ ≤ ε}) := by
    classical
    let dm := U_inv.piecewise (fun x ↦ ‖x - Φ x‖) fun _ ↦ (0 : ℝ)
    have hdm : Measurable dm := measurable_piecewise_of_continuousOn_open hU_open hd_cont 0
    have heq : U_inv ∩ {x : E | ‖x - Φ x‖ ≤ ε} = U_inv ∩ dm ⁻¹' Iic ε := by
      ext x
      by_cases hx : x ∈ U_inv <;> simp [hx, dm, Set.piecewise_eq_of_mem]
    rw [heq]
    exact hU_open.measurableSet.inter (hdm measurableSet_Iic)
  have hgood2 : MeasurableSet
      (U_inv ∩ {x : E | ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ ≤ Real.sqrt ε}) := by
    classical
    let gm := U_inv.piecewise (fun x ↦ ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖)
      fun _ ↦ (0 : ℝ)
    have hgm : Measurable gm := measurable_piecewise_of_continuousOn_open hU_open hg_cont 0
    have heq :
        U_inv ∩ {x : E | ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ ≤ Real.sqrt ε} =
          U_inv ∩ gm ⁻¹' Iic (Real.sqrt ε) := by
      ext x
      by_cases hx : x ∈ U_inv <;> simp [hx, gm, Set.piecewise_eq_of_mem]
    rw [heq]
    exact hU_open.measurableSet.inter (hgm measurableSet_Iic)
  have hgood : MeasurableSet (U_inv ∩ {x : E | IsApproxFlatLocalMin f Φ ε (Real.sqrt ε) x}) := by
    have heq : U_inv ∩ {x : E | IsApproxFlatLocalMin f Φ ε (Real.sqrt ε) x} =
        (U_inv ∩ {x : E | ‖x - Φ x‖ ≤ ε}) ∩
          (U_inv ∩ {x : E | ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ ≤ Real.sqrt ε}) := by
      ext x; simp [isApproxFlatLocalMin_iff]; tauto
    rw [heq]
    exact hgood1.inter hgood2
  have helse : MeasurableSet (U_inv ∩ {x : E | eps0 < ‖gradient f x‖}) :=
    (hgf_cont.isOpen_inter_preimage hU_open isOpen_Ioi).measurableSet
  exact ⟨hgood, helse⟩

/-- High-probability escape from sharp minima starting in the invariant sublevel basin
`f(x₀) - f(Φ(x₀)) ≤ (2 β³ / α) η ρ²`: for sufficiently small `ε > 0`, `δ ∈ (0, 1)`, and
`T ≥ ⌈2 β / (δ Δ)⌉₊` (`T = Ω(D / (ε³ δ⁴))`), Randomly Smoothed Perturbation returns an
`(ε, √ε)`-flat local minimum with probability at least `1 - 2 δ`. -/
theorem rs_escape_sharp_minima_from_basin
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ) :
    let L0 := sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f
    let D := L0 ^ 3 * sb.boundDPhi ^ 2 * sb.beta ^ 2
    ∃ c > (0 : ℝ), ∃ ε_max > (0 : ℝ),
      ∀ ⦃ε δ η' : ℝ⦄, 0 < ε → ε ≤ ε_max → 0 < δ → δ < 1 →
        let c_η := max (32 : ℝ)
          ((2 * sb.beta ^ (5 / 2 : ℝ) / (32 * L0 * α ^ 2)) ^ 2 /
            (L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2))
        let η := (1 / (c_η * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)) * δ * ε
        let ρ := (1 / (32 * L0)) * δ * Real.sqrt ε
        let eps0 := (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
        ∀ ⦃x0 : E⦄, x0 ∈ Metric.thickening ζ XStar →
          f x0 - f (Φ x0) ≤ (2 * sb.beta ^ 3 / α) * η * ρ ^ 2 →
          ∀ ⦃T : ℕ⦄, ⌈(2 * sb.beta * D) / (c * δ ^ 4 * ε ^ 3)⌉₊ ≤ T →
            1 - 2 * δ ≤
              (rsMeasure E T).real
                {ω : RSSampleSpace E T |
                  IsApproxFlatLocalMin f Φ ε (Real.sqrt ε) (rsOutput f η η' ρ eps0 x0 T ω)} := by
  intro L0 D
  have hα_pos : 0 < α := hnb.alpha_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have hdPhi_pos : 0 < sb.boundDPhi := sb.bound_dPhi_pos
  have hL0_pos : 0 < L0 := add_pos (mul_pos sb.bound_d2Phi_pos sb.bound_d3f_pos)
    (mul_pos hdPhi_pos sb.bound_d4f_pos)
  have hD_pos : 0 < D := mul_pos (mul_pos (pow_pos hL0_pos 3) (pow_pos hdPhi_pos 2))
    (pow_pos hβ_pos 2)
  have hβ52_pos : 0 < sb.beta ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hβ_pos _
  let c_η : ℝ := max (32 : ℝ)
    ((2 * sb.beta ^ (5 / 2 : ℝ) / (32 * L0 * α ^ 2)) ^ 2 /
      (L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2))
  have hc_η_ge : 32 ≤ c_η := le_max_left _ _
  have hc_η_pos : 0 < c_η := by linarith
  let c : ℝ := 1 / (4 * 32 ^ 2 * c_η)
  have hc_pos : 0 < c := one_div_pos.mpr (by positivity)
  refine ⟨c, hc_pos, (rsSmallSqrtBound α sb c_η) ^ 2,
    sq_pos_of_pos (rsSmallSqrtBound_pos hnb sb hc_η_ge), ?_⟩
  intro ε δ η' hε_pos hε_le hδ_pos hδ_lt c_η' η ρ eps0 x0 hx0 hbasin T hT_ge
  have hc_eq : c_η' = c_η := rfl
  obtain ⟨hη_pos, hη_beta, hη_alpha, hρ_pos, heps0_pos, hrad, h4ρ_lt, _, heps0_ρ3, _, _, _⟩ :=
    rs_params_regimes_of_le_sqrtBound hnb sb hc_η_ge hε_pos hε_le hδ_pos hδ_lt
  have hdist_le_ε : (1 / α) * eps0 ≤ ε := by
    let C_η := 1 / (c_η * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)
    have hCη_le : C_η ≤ (32 * L0 * α ^ 2 / (2 * sb.beta ^ (5 / 2 : ℝ))) ^ 2 := by
      have hc2 : (2 * sb.beta ^ (5 / 2 : ℝ) / (32 * L0 * α ^ 2)) ^ 2 /
          (L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2) ≤ c_η := le_max_right _ _
      have hmul := (div_le_iff₀ (by positivity : 0 < L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)).mp hc2
      dsimp only [C_η]
      rw [div_le_iff₀ (by positivity)]
      calc
        1 = ((32 * L0 * α ^ 2 / (2 * sb.beta ^ (5 / 2 : ℝ))) ^ 2) *
            ((2 * sb.beta ^ (5 / 2 : ℝ) / (32 * L0 * α ^ 2)) ^ 2) := by
              field_simp [hL0_pos.ne', hα_pos.ne', hβ52_pos.ne']
        _ ≤ ((32 * L0 * α ^ 2 / (2 * sb.beta ^ (5 / 2 : ℝ))) ^ 2) *
            (c_η * (L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)) :=
              mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
        _ = (32 * L0 * α ^ 2 / (2 * sb.beta ^ (5 / 2 : ℝ))) ^ 2 *
            (c_η * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2) := by ring
    have hsqrt_Cη : Real.sqrt C_η ≤ 32 * L0 * α ^ 2 / (2 * sb.beta ^ (5 / 2 : ℝ)) :=
      (Real.sqrt_le_sqrt hCη_le).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrt_δ : Real.sqrt δ ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ_lt.le
    have hsqrt_η : Real.sqrt η ≤ Real.sqrt C_η * Real.sqrt ε := by
      have hη_le : η ≤ C_η * ε := by
        dsimp only [η, c_η', C_η]
        have hd1 : δ * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hδ_lt.le hε_pos.le
        linarith [mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ C_η)]
      exact (Real.sqrt_le_sqrt hη_le).trans_eq (Real.sqrt_mul (by positivity) ε)
    have hρ_le : ρ ≤ (1 / (32 * L0)) * Real.sqrt ε := by
      dsimp only [ρ]
      have hd1 : δ * Real.sqrt ε ≤ 1 * Real.sqrt ε :=
        mul_le_mul_of_nonneg_right hδ_lt.le (Real.sqrt_nonneg ε)
      linarith [mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ 1 / (32 * L0))]
    have hsq_ε : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
    calc
      (1 / α) * eps0
          = (2 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2) * Real.sqrt η * ρ := by
              dsimp only [eps0]; ring
      _ ≤ (2 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2) *
            ((Real.sqrt C_η * Real.sqrt ε) * ((1 / (32 * L0)) * Real.sqrt ε)) := by
            have hm := mul_le_mul hsqrt_η hρ_le hρ_pos.le (by positivity)
            linarith [mul_le_mul_of_nonneg_left hm
              (by positivity : 0 ≤ 2 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2)]
      _ = ((2 * sb.beta ^ (5 / 2 : ℝ) / (32 * L0 * α ^ 2)) * Real.sqrt C_η) *
            (Real.sqrt ε * Real.sqrt ε) := by
            field_simp [hL0_pos.ne', hα_pos.ne']
      _ ≤ ((2 * sb.beta ^ (5 / 2 : ℝ) / (32 * L0 * α ^ 2)) *
            (32 * L0 * α ^ 2 / (2 * sb.beta ^ (5 / 2 : ℝ)))) * ε := by
            rw [hsq_ε]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqrt_Cη (by positivity)) hε_pos.le
      _ = ε := by field_simp [hL0_pos.ne', hα_pos.ne', hβ52_pos.ne']
  let U_inv := Metric.thickening (ζ - ρ) XStar
  have hmem_sub_of_dist : ∀ {z : E}, z ∈ Metric.thickening ζ XStar →
      ‖z - Φ z‖ ≤ (1 / α) * eps0 → z ∈ U_inv := by
    intro z hz hzd
    refine Metric.mem_thickening_iff.mpr ⟨Φ z, hnb.Phi_mem_xStar z hz, ?_⟩
    rw [dist_eq_norm]
    linarith [heps0_ρ3]
  obtain ⟨mstep, hmstep, hagree⟩ :=
    exists_measurable_rsStep_surrogate (η := η) (η' := η') (eps0 := eps0) hnb hρ_pos.le
  obtain ⟨hGood_meas, hElse_meas⟩ :=
    measurableSet_good_and_else_inter (ε := ε) (eps0 := eps0) hnb sb hρ_pos.le
  let Δ : ℝ := (c / D) * δ ^ 3 * ε ^ 3
  have hΔ_pos : 0 < Δ := by positivity
  have hT_bound_pos : 0 < (2 * sb.beta * D) / (c * δ ^ 4 * ε ^ 3) := by positivity
  have hT_pos : 0 < T := (Nat.ceil_pos.mpr hT_bound_pos).trans_le hT_ge
  have hT_real : (2 * sb.beta * D) / (c * δ ^ 4 * ε ^ 3) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hT_ge)
  have hK_le : sb.beta + (sb.beta + Δ) * ((0 : ℕ) : ℝ) ≤ (δ / 2) * (T : ℝ) * Δ := by
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hmul := (div_le_iff₀ (by positivity : 0 < c * δ ^ 4 * ε ^ 3)).mp hT_real
    dsimp only [Δ]
    calc
      sb.beta = (1 / 2) * ((2 * sb.beta * D) / D) := by field_simp [hD_pos.ne']
      _ ≤ (1 / 2) * (((T : ℝ) * (c * δ ^ 4 * ε ^ 3)) / D) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right hmul hD_pos.le
      _ = (δ / 2) * (T : ℝ) * ((c / D) * δ ^ 3 * ε ^ 3) := by ring
  have hiter_inv : ∀ (ω : Fin T → Metric.sphere (0 : E) 1) (t : ℕ) (ht : t ≤ T),
      let xt := rsIterate f η η' ρ eps0 x0 ω t ht
      xt ∈ U_inv ∧ ‖gradient f xt‖ ≤ eps0 := by
    intro ω t ht
    obtain ⟨h1, _, h3, h4⟩ := rsIterate_stay_near hnb sb hη_pos hη_beta hη_alpha hρ_pos.le rfl
      hrad hx0 hbasin ω t ht
    exact ⟨hmem_sub_of_dist h1 h4, h3⟩
  have hmem_T : ∀ (ω : Fin T → Metric.sphere (0 : E) 1) (ξ : Metric.sphere (0 : E) 1),
      rsStep f η η' ρ eps0 (rsIterate f η η' ρ eps0 x0 ω T le_rfl) ξ ∈ U_inv := by
    intro ω ξ
    obtain ⟨h1, h2, _, _⟩ := rsIterate_stay_near hnb sb hη_pos hη_beta hη_alpha hρ_pos.le rfl
      hrad hx0 hbasin ω T le_rfl
    obtain ⟨hs1, _, _, hs4⟩ := rsStep_stay_near_of_basin (η' := η') hnb sb hη_pos hη_beta
      hη_alpha hρ_pos.le rfl hrad h1 h2 ξ
    exact hmem_sub_of_dist hs1 hs4
  have hU_sub : U_inv ⊆ Metric.thickening ζ XStar :=
    fun z hz ↦ (closedBall_subset_thickening_of_mem_sub hρ_pos.le hz).1
  let ψ : E → ℝ := fun z ↦ normalizedHessianTrace f (Φ z)
  have hψ_cont : ContinuousOn ψ U_inv := (continuousOn_trace_comp_Phi_thickening hnb).mono hU_sub
  have hψ_range : ∀ z ∈ U_inv, 0 ≤ ψ z ∧ ψ z ≤ sb.beta := fun z hz ↦ by
    have hzStar : Φ z ∈ XStar := hnb.Phi_mem_xStar z (hU_sub hz)
    exact ⟨normalizedHessianTrace_nonneg_of_mem_xStar hnb hzStar,
      normalizedHessianTrace_le_beta_of_mem hnb.contDiffOn_f sb
        (Metric.self_subset_thickening hnb.zeta_pos XStar hzStar)⟩
  have hc_div : c / D = 1 / (4 * 32 ^ 2 * c_η * D) := by
    dsimp [c]; field_simp [hc_η_pos.ne', hD_pos.ne']
  have hmarkov := markov_escape_high_prob
    (TauCeti.Probability.uniformSphereMeasure E)
    (step := rsStep f η η' ρ eps0) (mstep := mstep)
    (U := U_inv) Metric.isOpen_thickening hT_pos
    (iter := fun ω t ht ↦ rsIterate f η η' ρ eps0 x0 ω t ht)
    (fun ω h ↦ rsIterate_zero f η η' ρ eps0 x0 ω h)
    (fun ω t ht ↦ rsIterate_succ f η η' ρ eps0 x0 ω t ht)
    hmstep hagree
    (fun ω t ht ↦ (hiter_inv ω t ht).1) hmem_T
    hψ_cont hβ_pos hψ_range
    (Good := {x : E | IsApproxFlatLocalMin f Φ ε (Real.sqrt ε) x})
    (ElseSet := {x : E | eps0 < ‖gradient f x‖})
    hGood_meas hElse_meas
    (T0 := 0) (K_else := 0) hΔ_pos hδ_pos hδ_lt
    (fun ω ↦ ⟨∅, le_rfl, fun k _ hk ↦ False.elim
      ((not_lt_of_ge (hiter_inv ω (k.val + 1) (Nat.succ_le_of_lt k.isLt)).2) hk)⟩)
    (fun x hxU hxBad hxNotElse ↦ by
      have hgrad : ‖gradient f x‖ ≤ eps0 := not_lt.mp hxNotElse
      have hxdist : ‖x - Φ x‖ ≤ ε :=
        ((local_pl_and_lipschitz_bounds hnb sb (hU_sub hxU)).2.2.1.trans
          (mul_le_mul_of_nonneg_left hgrad (by positivity))).trans hdist_le_ε
      have hlarge : Real.sqrt ε ≤ ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ := by
        by_contra hlt
        exact hxBad ⟨hxdist, (lt_of_not_ge hlt).le⟩
      have hd := (rs_trace_descent_of_c_ge hnb sb (η' := η') hc_η_ge hε_pos hε_le hδ_pos hδ_lt
        (hU_sub hxU) hgrad).1 hlarge
      simpa only [Δ, hc_div, neg_mul] using hd)
    (fun x hxU hxGood hxNotElse ↦ by
      have hgrad : ‖gradient f x‖ ≤ eps0 := not_lt.mp hxNotElse
      have hd := (rs_trace_descent_of_c_ge hnb sb (η' := η') hc_η_ge hε_pos hε_le hδ_pos hδ_lt
        (hU_sub hxU) hgrad).2 hxGood.2
      have hrhs : (1 / (4 * 32 ^ 2 * c_η * D)) * δ ^ 4 * ε ^ 3 = δ * Δ := by
        dsimp only [Δ]; rw [hc_div]; ring
      exact hd.trans_eq hrhs)
    (by simp only [Nat.cast_zero]; positivity)
    hK_le
  simpa only [rsMeasure_def, rsOutput_def, Set.mem_ofPred_eq] using hmarkov

private lemma rs_escape_apply_markov
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {ε δ η ρ eps0 c_η D Δ ζ₀ : ℝ} {T T0 K : ℕ}
    (hc_η_ge : 32 ≤ c_η)
    (hε_pos : 0 < ε)
    (hε_le_sb : ε ≤ (rsSmallSqrtBound α sb c_η) ^ 2)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hη_pos : 0 < η) (hη_beta : η ≤ 1 / sb.beta) (hη_alpha : η ≤ 2 / α)
    (hρ_pos : 0 < ρ)
    (heps0_eq : eps0 = (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ)
    (hrad :
      (2 / α) * (1 + sb.beta * η) * Real.sqrt (sb.beta * η) * (sb.beta * ρ) +
        η * (sb.beta * ρ) + ρ < ζ)
    (heps0_ρ3 : (1 / α) * eps0 ≤ (1 / 3) * ρ)
    (h4ρ_lt : 4 * ρ < ζ)
    (hζ₀_pos : 0 < ζ₀)
    (hζ₀_rad :
      (1 + Real.sqrt (sb.beta / α) +
        (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α)) * ζ₀ < ζ / 2)
    (hζ_sub : ζ / 2 ≤ ζ - ρ)
    {x0 : E} (hx0 : x0 ∈ Metric.thickening ζ₀ XStar)
    (hT_pos : 0 < T)
    (hT0_bd : (2 / (α * (1 / sb.beta))) *
      Real.log (Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0) + 1 ≤
      (T0 : ℝ))
    (hT0_pos_bd : 1 ≤ (T0 : ℝ))
    (hT0_le_T : T0 ≤ T)
    (hK_bd : (1 / (2 * α)) * eps0 ^ 2 ≤ (K : ℝ) * (eps0 ^ 2 / (2 * sb.beta)))
    (hΔ_pos : 0 < Δ)
    (hT0_ceil_le : (T0 : ℝ) ≤ (δ / 2) * (T : ℝ))
    (hK_le : sb.beta + (sb.beta + Δ) * ((K + 2 : ℕ) : ℝ) ≤ (δ / 2) * (T : ℝ) * Δ)
    (hη_raw :
      1 / (c_η * (sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f) *
        sb.boundDPhi ^ 2 * sb.beta ^ 2) * δ * ε = η)
    (hρ_raw :
      1 / (32 * (sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f)) *
        δ * Real.sqrt ε = ρ)
    (hD_raw :
      (sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f) ^ 3 *
        sb.boundDPhi ^ 2 * sb.beta ^ 2 = D)
    (hΔ_eq : 1 / (4 * 32 ^ 2 * c_η * D) * δ ^ 3 * ε ^ 3 = Δ)
    (hdist_le_ε : (1 / α) * eps0 ≤ ε) :
    1 - 2 * δ ≤
      (rsMeasure E T).real
        {ω : RSSampleSpace E T |
          IsApproxFlatLocalMin f Φ ε (Real.sqrt ε)
            (rsOutput f η (1 / sb.beta) ρ eps0 x0 T ω)} := by
  let U_inv := Metric.thickening (ζ - ρ) XStar
  have hU_sub : U_inv ⊆ Metric.thickening ζ XStar :=
    fun z hz ↦ (closedBall_subset_thickening_of_mem_sub hρ_pos.le hz).1
  obtain ⟨mstep, hmstep, hagree⟩ :=
    exists_measurable_rsStep_surrogate (η := η) (η' := 1 / sb.beta) (eps0 := eps0) hnb hρ_pos.le
  obtain ⟨hGood_meas, hElse_meas⟩ :=
    measurableSet_good_and_else_inter (ε := ε) (eps0 := eps0) hnb sb hρ_pos.le
  let ψ : E → ℝ := fun z ↦ normalizedHessianTrace f (Φ z)
  have hψ_cont : ContinuousOn ψ U_inv := (continuousOn_trace_comp_Phi_thickening hnb).mono hU_sub
  have hψ_range : ∀ z ∈ U_inv, 0 ≤ ψ z ∧ ψ z ≤ sb.beta := fun z hz ↦ by
    have hzStar : Φ z ∈ XStar := hnb.Phi_mem_xStar z (hU_sub hz)
    exact ⟨normalizedHessianTrace_nonneg_of_mem_xStar hnb hzStar,
      normalizedHessianTrace_le_beta_of_mem hnb.contDiffOn_f sb
        (Metric.self_subset_thickening hnb.zeta_pos XStar hzStar)⟩
  have hbounds : ∀ (ω : Fin T → Metric.sphere (0 : E) 1),
      (∀ t (ht : t ≤ T), rsIterate f η (1 / sb.beta) ρ eps0 x0 ω t ht ∈ U_inv) ∧
      (∀ gs_T : Metric.sphere (0 : E) 1,
        rsStep f η (1 / sb.beta) ρ eps0
          (rsIterate f η (1 / sb.beta) ρ eps0 x0 ω T le_rfl) gs_T ∈ U_inv) ∧
      (∃ S : Finset (Fin T), S.card ≤ K + 2 ∧
        ∀ k : Fin T, T0 ≤ k.val →
          eps0 < ‖gradient f (rsIterate f η (1 / sb.beta) ρ eps0 x0 ω (k.val + 1)
            (Nat.succ_le_of_lt k.isLt))‖ →
          k ∈ S) := fun ω ↦
    rs_warmup_and_post_bounds hnb sb hη_pos hη_beta hη_alpha hρ_pos heps0_eq hrad heps0_ρ3
      h4ρ_lt hζ₀_pos hζ₀_rad hζ_sub hx0 hT0_bd hT0_pos_bd hT0_le_T K hK_bd ω
  have hmarkov := markov_escape_high_prob
    (TauCeti.Probability.uniformSphereMeasure E)
    (step := rsStep f η (1 / sb.beta) ρ eps0) (mstep := mstep)
    (U := U_inv) Metric.isOpen_thickening hT_pos
    (iter := fun ω t ht ↦ rsIterate f η (1 / sb.beta) ρ eps0 x0 ω t ht)
    (fun ω h ↦ rsIterate_zero f η (1 / sb.beta) ρ eps0 x0 ω h)
    (fun ω t ht ↦ rsIterate_succ f η (1 / sb.beta) ρ eps0 x0 ω t ht)
    hmstep hagree
    (fun ω t ht ↦ (hbounds ω).1 t ht) (fun ω gs_T ↦ (hbounds ω).2.1 gs_T)
    hψ_cont sb.beta_pos hψ_range
    (Good := {x : E | IsApproxFlatLocalMin f Φ ε (Real.sqrt ε) x})
    (ElseSet := {x : E | eps0 < ‖gradient f x‖})
    hGood_meas hElse_meas
    (T0 := T0) (K_else := K + 2) hΔ_pos hδ_pos hδ_lt
    (fun ω ↦ (hbounds ω).2.2)
    (fun x hxU hxBad hxNotElse ↦ by
      have hgrad : ‖gradient f x‖ ≤ eps0 := not_lt.mp hxNotElse
      have hα_pos : 0 < α := hnb.alpha_pos
      have hxdist : ‖x - Φ x‖ ≤ ε :=
        ((local_pl_and_lipschitz_bounds hnb sb (hU_sub hxU)).2.2.1.trans
          (mul_le_mul_of_nonneg_left hgrad (by positivity))).trans hdist_le_ε
      have hlarge : Real.sqrt ε ≤ ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ := by
        by_contra hlt
        exact hxBad ⟨hxdist, (lt_of_not_ge hlt).le⟩
      have hd := (rs_trace_descent_of_c_ge hnb sb (η' := 1 / sb.beta) hc_η_ge hε_pos hε_le_sb
        hδ_pos hδ_lt (hU_sub hxU)
        (by rw [hη_raw, hρ_raw, ← heps0_eq]; exact hgrad)).1 hlarge
      rw [hη_raw, hρ_raw, ← heps0_eq, hD_raw] at hd
      exact hd.trans_eq (by rw [← hΔ_eq]; ring))
    (fun x hxU hxGood hxNotElse ↦ by
      have hgrad : ‖gradient f x‖ ≤ eps0 := not_lt.mp hxNotElse
      have hd := (rs_trace_descent_of_c_ge hnb sb (η' := 1 / sb.beta) hc_η_ge hε_pos hε_le_sb
        hδ_pos hδ_lt (hU_sub hxU)
        (by rw [hη_raw, hρ_raw, ← heps0_eq]; exact hgrad)).2 hxGood.2
      rw [hη_raw, hρ_raw, ← heps0_eq, hD_raw] at hd
      exact hd.trans_eq (by rw [← hΔ_eq]; ring))
    hT0_ceil_le hK_le
  simpa only [rsMeasure_def, rsOutput_def, Set.mem_ofPred_eq] using hmarkov

/-- Main escape theorem for Randomly Smoothed Perturbation:
under `LocalMinimaNeighborhood` and `SmoothnessBounds`, for all sufficiently small `ε > 0`,
`δ ∈ (0, 1)`, and initial points `x₀ ∈ Metric.thickening ζ₀ XStar` (with `ζ₀ ∈ (0, ζ)`),
`Algorithm 1` with `η = C_η δ ε`, `η' = 1 / β`, `ρ = C_ρ δ √ε`, `eps0 = C_{ε₀} δ^{3/2} ε`, and
`T = ⌈C_T ε^{-3} δ^{-4}⌉₊` returns an `(ε, √ε)`-flat local minimum with probability at least
`1 - 2 δ`. -/
theorem rs_escape_sharp_minima
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ) :
    ∃ ζ₀ ∈ Ioo (0 : ℝ) ζ, ∃ ε_max > (0 : ℝ),
      ∃ C_η > (0 : ℝ), ∃ C_ρ > (0 : ℝ), ∃ C_eps0 > (0 : ℝ), ∃ C_T > (0 : ℝ),
        ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε ≤ ε_max → 0 < δ → δ < 1 →
          let η := C_η * δ * ε
          let ρ := C_ρ * δ * Real.sqrt ε
          let eps0 := C_eps0 * δ ^ (3 / 2 : ℝ) * ε
          let T := ⌈C_T * ε ^ (-3 : ℝ) * δ ^ (-4 : ℝ)⌉₊
          ∀ ⦃x0 : E⦄, x0 ∈ Metric.thickening ζ₀ XStar →
            1 - 2 * δ ≤
              (rsMeasure E T).real
                {ω : RSSampleSpace E T |
                  IsApproxFlatLocalMin f Φ ε (Real.sqrt ε)
                    (rsOutput f η (1 / sb.beta) ρ eps0 x0 T ω)} := by
  have hα_pos : 0 < α := hnb.alpha_pos
  have hζ_pos : 0 < ζ := hnb.zeta_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have hdPhi_pos : 0 < sb.boundDPhi := sb.bound_dPhi_pos
  let L0 : ℝ := sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f
  have hL0_pos : 0 < L0 := add_pos (mul_pos sb.bound_d2Phi_pos sb.bound_d3f_pos)
    (mul_pos hdPhi_pos sb.bound_d4f_pos)
  let D : ℝ := L0 ^ 3 * sb.boundDPhi ^ 2 * sb.beta ^ 2
  have hD_pos : 0 < D := mul_pos (mul_pos (pow_pos hL0_pos 3) (pow_pos hdPhi_pos 2))
    (pow_pos hβ_pos 2)
  have hβ52_pos : 0 < sb.beta ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hβ_pos _
  let c_η : ℝ := max (32 : ℝ)
    ((2 * sb.beta ^ (5 / 2 : ℝ) / (32 * L0 * α ^ 2)) ^ 2 /
      (L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2))
  have hc_η_ge : 32 ≤ c_η := le_max_left _ _
  have hc_η_pos : 0 < c_η := by linarith
  let C_η : ℝ := 1 / (c_η * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)
  let C_ρ : ℝ := 1 / (32 * L0)
  let C_eps0 : ℝ := (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ
  have hCη_pos : 0 < C_η := one_div_pos.mpr (by positivity)
  have hCρ_pos : 0 < C_ρ := one_div_pos.mpr (by positivity)
  have hCeps0_pos : 0 < C_eps0 := by dsimp [C_eps0]; positivity
  let R_ζ : ℝ := 1 + Real.sqrt (sb.beta / α) +
    (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α)
  have hRζ_ge : 1 ≤ R_ζ := by
    have : 0 ≤ Real.sqrt (sb.beta / α) +
        (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α) := by positivity
    dsimp [R_ζ]; linarith
  let ζ₀ : ℝ := ζ / (4 * R_ζ)
  have hζ₀_pos : 0 < ζ₀ := div_pos hζ_pos (by positivity)
  have hζ₀_lt : ζ₀ < ζ := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hζ_pos, hRζ_ge]
  have hζ₀_rad : R_ζ * ζ₀ < ζ / 2 := by
    have hmul : R_ζ * ζ₀ = ζ / 4 := by
      dsimp [ζ₀]; field_simp [(by linarith : (0 : ℝ) < R_ζ).ne']
    linarith [hζ_pos]
  let c_desc : ℝ := 1 / (4 * 32 ^ 2 * c_η)
  have hcd_pos : 0 < c_desc := one_div_pos.mpr (by positivity)
  let K : ℕ := ⌈sb.beta / α⌉₊
  let B_ζ : ℝ := Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt ((sb.beta / 2) * ζ₀ ^ 2)
  have hBζ_pos : 0 < B_ζ := mul_pos (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (by positivity))
  let C_w : ℝ := (2 / (α * (1 / sb.beta))) * (B_ζ / C_eps0) + 1
  have hCw_pos : 0 < C_w := by positivity
  let C_base : ℝ :=
    (2 * (sb.beta + (sb.beta + c_desc / D) * ((K + 2 : ℕ) : ℝ)) * D) / c_desc
  have hCb_pos : 0 < C_base := by positivity
  let C_T : ℝ := max 4 (max (4 * C_w) (2 * C_base))
  have hCT_pos : 0 < C_T := by positivity
  let ε_max : ℝ := min 1 ((rsSmallSqrtBound α sb c_η) ^ 2)
  have hε_max_pos : 0 < ε_max := lt_min zero_lt_one
    (sq_pos_of_pos (rsSmallSqrtBound_pos hnb sb hc_η_ge))
  refine ⟨ζ₀, ⟨hζ₀_pos, hζ₀_lt⟩, ε_max, hε_max_pos, C_η, hCη_pos, C_ρ, hCρ_pos,
    C_eps0, hCeps0_pos, C_T, hCT_pos, ?_⟩
  intro ε δ hε_pos hε_le hδ_pos hδ_lt η ρ eps0 T x0 hx0
  have hε_le_1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hε_le_sb : ε ≤ (rsSmallSqrtBound α sb c_η) ^ 2 := hε_le.trans (min_le_right _ _)
  obtain ⟨hη_pos, hη_beta, hη_alpha, hρ_pos, _, hrad, h4ρ_lt, _, heps0_ρ3_raw, _, _, _⟩ :=
    rs_params_regimes_of_le_sqrtBound hnb sb hc_η_ge hε_pos hε_le_sb hδ_pos hδ_lt
  have heps0_pos : 0 < eps0 := by dsimp only [eps0]; positivity
  have hζ_sub : ζ / 2 ≤ ζ - ρ := by linarith
  have heps0_eq : eps0 = (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ := by
    have hsqrt_η : Real.sqrt η = Real.sqrt C_η * Real.sqrt δ * Real.sqrt ε := by
      dsimp only [η]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hsqrt_δ_sq : Real.sqrt δ * δ = δ ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hδ_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsq_ε : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
    dsimp only [eps0, C_eps0, ρ]
    rw [hsqrt_η]
    calc
      (2 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ * δ ^ (3 / 2 : ℝ) * ε
          = (2 * sb.beta ^ (5 / 2 : ℝ) / α) * (Real.sqrt C_η * (Real.sqrt δ * δ)) *
              C_ρ * (Real.sqrt ε * Real.sqrt ε) := by rw [hsqrt_δ_sq, hsq_ε]; ring
      _ = (2 * sb.beta ^ (5 / 2 : ℝ) / α) * (Real.sqrt C_η * Real.sqrt δ * Real.sqrt ε) *
            (C_ρ * δ * Real.sqrt ε) := by ring
  have heps0_raw :
      2 * sb.beta ^ (5 / 2 : ℝ) / α *
          Real.sqrt (1 / (c_η * (sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f) *
            sb.boundDPhi ^ 2 * sb.beta ^ 2) * δ * ε) *
          (1 / (32 * (sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f)) * δ *
            Real.sqrt ε) =
        eps0 := by
    dsimp only [η, C_η, ρ, C_ρ, L0] at heps0_eq
    exact heps0_eq.symm
  have heps0_ρ3 : (1 / α) * eps0 ≤ (1 / 3) * ρ := by
    dsimp only [ρ, C_ρ, L0]
    rw [← heps0_raw]
    exact heps0_ρ3_raw
  have hdist_le_ε : (1 / α) * eps0 ≤ ε := by
    simpa only [heps0_eq] using
      rs_c_eta_inv_dist_le_eps hnb sb hε_pos hδ_pos hδ_lt
  have hinv_powers : ε ^ (-3 : ℝ) = (ε ^ 3)⁻¹ ∧ δ ^ (-4 : ℝ) = (δ ^ 4)⁻¹ ∧
      δ ^ (-(3 / 2 : ℝ)) = (δ ^ (3 / 2 : ℝ))⁻¹ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.rpow_neg hε_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · rw [Real.rpow_neg hδ_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · exact Real.rpow_neg hδ_pos.le (3 / 2 : ℝ)
  have hCT_ge_4 : 4 ≤ C_T := le_max_left _ _
  have hCT_ge_w : 4 * C_w ≤ C_T := (le_max_left _ _).trans (le_max_right _ _)
  have hCT_ge_b : 2 * C_base ≤ C_T := (le_max_right _ _).trans (le_max_right _ _)
  have hε_m3_pos : 0 < ε ^ (-3 : ℝ) := Real.rpow_pos_of_pos hε_pos _
  have hδ_m4_pos : 0 < δ ^ (-4 : ℝ) := Real.rpow_pos_of_pos hδ_pos _
  have hT_bound_pos : 0 < C_T * ε ^ (-3 : ℝ) * δ ^ (-4 : ℝ) := by positivity
  have hT_pos : 0 < T := Nat.ceil_pos.mpr hT_bound_pos
  have hT_real : C_T * ε ^ (-3 : ℝ) * δ ^ (-4 : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  let Δ : ℝ := (c_desc / D) * δ ^ 3 * ε ^ 3
  have hΔ_pos : 0 < Δ := by positivity
  have hε_cub_inv : ε⁻¹ ≤ ε ^ (-3 : ℝ) := by
    rw [hinv_powers.1]
    have hε_sq_le_1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε_le_1
    have hε3_le_ε : ε ^ 3 ≤ ε := by
      calc
        ε ^ 3 = ε ^ 2 * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hε_sq_le_1 hε_pos.le
        _ = ε := one_mul ε
    exact inv_anti₀ (pow_pos hε_pos 3) hε3_le_ε
  have hζ₀_lt_half : ζ₀ < ζ / 2 := by
    have : ζ₀ ≤ R_ζ * ζ₀ := by simpa using mul_le_mul_of_nonneg_right hRζ_ge hζ₀_pos.le
    linarith [hζ₀_rad]
  obtain ⟨zStar, hzStar, hxz⟩ := Metric.mem_thickening_iff.mp hx0
  have hx0_mem : x0 ∈ Metric.thickening ζ XStar :=
    Metric.mem_thickening_iff.mpr ⟨zStar, hzStar, by linarith⟩
  have hseg_z0_full : segment ℝ zStar x0 ⊆ Metric.thickening ζ XStar := by
    have hx0_ball : x0 ∈ Metric.ball zStar (ζ / 2) := by
      simpa [Metric.mem_ball] using hxz.trans hζ₀_lt_half
    exact (((convex_ball zStar (ζ / 2)).segment_subset
      (Metric.mem_ball_self (half_pos hζ_pos)) hx0_ball).trans
      fun w hw ↦ Metric.mem_thickening_iff.mpr ⟨zStar, hzStar, hw⟩).trans
      fun w hw ↦ by
        obtain ⟨u, hu, hwu⟩ := Metric.mem_thickening_iff.mp hw
        exact Metric.mem_thickening_iff.mpr ⟨u, hu, by linarith [hζ_pos]⟩
  have hf_Phi0 : f (Φ x0) = f zStar := by
    rw [f_Phi_eq_of_segment_mem hnb hseg_z0_full, hnb.Phi_eq_self_of_mem zStar hzStar]
  have hx0_sub_bd : f x0 - f (Φ x0) ≤ (sb.beta / 2) * ζ₀ ^ 2 := by
    have hdesc0 := descent_lemma_of_lipschitz_gradient hnb sb hseg_z0_full
    rw [hnb.gradient_eq_zero_of_mem zStar hzStar, inner_zero_left, add_zero] at hdesc0
    rw [hf_Phi0]
    have hdist_sq : ‖x0 - zStar‖ ^ 2 ≤ ζ₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hxz.le) 2
    linarith [mul_le_mul_of_nonneg_left hdist_sq (by positivity : 0 ≤ sb.beta / 2)]
  have hM0_le_B : Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) ≤ B_ζ :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx0_sub_bd) (Real.sqrt_nonneg _)
  let logTerm : ℝ := (2 / (α * (1 / sb.beta))) *
    Real.log (Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0) + 1
  have hlog_le_Cw : logTerm ≤ C_w * ε⁻¹ * δ ^ (-(3 / 2 : ℝ)) := by
    have hε_inv_ge1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε_le_1
    have hδ_inv_ge1 : 1 ≤ δ ^ (-(3 / 2 : ℝ)) := by
      rw [hinv_powers.2.2]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)).mpr
        (Real.rpow_le_one hδ_pos.le hδ_lt.le (by positivity))
    have h1_le_prod : 1 ≤ ε⁻¹ * δ ^ (-(3 / 2 : ℝ)) := one_le_mul_of_one_le_of_one_le
      hε_inv_ge1 hδ_inv_ge1
    have hB_over_eps : B_ζ / eps0 = (B_ζ / C_eps0) * ε⁻¹ * δ ^ (-(3 / 2 : ℝ)) := by
      dsimp only [eps0]
      rw [hinv_powers.2.2]
      field_simp [hCeps0_pos.ne', hε_pos.ne', (Real.rpow_pos_of_pos hδ_pos _).ne']
    have hlog_bd :
        Real.log (Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0) ≤
          B_ζ / eps0 := by
      have hratio_le : Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0 ≤
          B_ζ / eps0 := div_le_div_of_nonneg_right hM0_le_B heps0_pos.le
      rcases le_or_gt
          (Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0) 0 with
          hle0 | hgt0
      · have hlog0 : Real.log (Real.sqrt (2 * sb.beta ^ 2 / α) *
            Real.sqrt (f x0 - f (Φ x0)) / eps0) ≤ 0 := by
          rcases eq_or_lt_of_le hle0 with h0 | hlt0
          · rw [h0, Real.log_zero]
          · exact False.elim ((div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)) heps0_pos.le).not_gt hlt0)
        exact hlog0.trans (div_nonneg hBζ_pos.le heps0_pos.le)
      · exact (Real.log_le_sub_one_of_pos hgt0).trans (by linarith)
    dsimp only [logTerm, C_w]
    calc
      (2 / (α * (1 / sb.beta))) *
          Real.log (Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0) + 1
          ≤ (2 / (α * (1 / sb.beta))) * ((B_ζ / C_eps0) * ε⁻¹ * δ ^ (-(3 / 2 : ℝ))) +
              1 * (ε⁻¹ * δ ^ (-(3 / 2 : ℝ))) :=
            add_le_add (mul_le_mul_of_nonneg_left (hlog_bd.trans_eq hB_over_eps) (by positivity))
              (by linarith)
      _ = ((2 / (α * (1 / sb.beta))) * (B_ζ / C_eps0) + 1) * ε⁻¹ * δ ^ (-(3 / 2 : ℝ)) := by ring
  let T0 : ℕ := ⌈max 1 logTerm⌉₊
  have hT0_pos_bd : 1 ≤ (T0 : ℝ) := (le_max_left 1 logTerm).trans (Nat.le_ceil _)
  have hT0_bd : logTerm ≤ (T0 : ℝ) := (le_max_right 1 logTerm).trans (Nat.le_ceil _)
  have hε3_ge1 : 1 ≤ ε ^ (-3 : ℝ) := by
    rw [hinv_powers.1]
    exact (one_le_inv₀ (pow_pos hε_pos 3)).mpr (pow_le_one₀ hε_pos.le hε_le_1)
  have hδ3_eq : δ ^ (-3 : ℝ) = (δ ^ 3)⁻¹ := by
    rw [Real.rpow_neg hδ_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hδ3_ge1 : 1 ≤ δ ^ (-3 : ℝ) := by
    rw [hδ3_eq]
    exact (one_le_inv₀ (pow_pos hδ_pos 3)).mpr (pow_le_one₀ hδ_pos.le hδ_lt.le)
  have hprod3_ge1 : 1 ≤ ε ^ (-3 : ℝ) * δ ^ (-3 : ℝ) :=
    one_le_mul_of_one_le_of_one_le hε3_ge1 hδ3_ge1
  have hδ_inv : δ * δ ^ (-4 : ℝ) = δ ^ (-3 : ℝ) := by
    rw [hinv_powers.2.1, hδ3_eq]
    field_simp [hδ_pos.ne']
  have hT0_ceil_le : (T0 : ℝ) ≤ (δ / 2) * (T : ℝ) := by
    have hCw_ge1 : 1 ≤ C_w := by
      have hnn : 0 ≤ (2 / (α * (1 / sb.beta))) * (B_ζ / C_eps0) := by positivity
      dsimp [C_w]; linarith
    have h1_le_rhs : 1 ≤ C_w * ε ^ (-3 : ℝ) * δ ^ (-3 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCw_ge1 hε3_ge1) hδ3_ge1
    have hδ32_le_3 : δ ^ (-(3 / 2 : ℝ)) ≤ δ ^ (-3 : ℝ) := by
      rw [hinv_powers.2.2, hδ3_eq]
      refine inv_anti₀ (pow_pos hδ_pos 3) ?_
      have h3 : δ ^ 3 = δ ^ (3 : ℝ) := by norm_cast
      rw [h3]
      exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt.le (by norm_num)
    have hlog2 : logTerm ≤ C_w * ε ^ (-3 : ℝ) * δ ^ (-3 : ℝ) := by
      calc
        logTerm ≤ C_w * ε⁻¹ * δ ^ (-(3 / 2 : ℝ)) := hlog_le_Cw
        _ ≤ C_w * ε ^ (-3 : ℝ) * δ ^ (-3 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hε_cub_inv hCw_pos.le)
              hδ32_le_3 (Real.rpow_pos_of_pos hδ_pos _).le (by positivity)
    have hlog_le_half : max 1 logTerm ≤ C_w * ε ^ (-3 : ℝ) * δ ^ (-3 : ℝ) :=
      max_le h1_le_rhs hlog2
    have hT0_lt : (T0 : ℝ) < max 1 logTerm + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhalf_ge : C_w * ε ^ (-3 : ℝ) * δ ^ (-3 : ℝ) + 1 ≤ (δ / 2) * (T : ℝ) := by
      have hT_mul : (δ / 2) * (C_T * ε ^ (-3 : ℝ) * δ ^ (-4 : ℝ)) ≤ (δ / 2) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left hT_real (by positivity)
      have h1 : (δ / 2) * (C_T * ε ^ (-3 : ℝ) * δ ^ (-4 : ℝ)) =
          (C_T / 2) * ε ^ (-3 : ℝ) * δ ^ (-3 : ℝ) := by
        calc
          (δ / 2) * (C_T * ε ^ (-3 : ℝ) * δ ^ (-4 : ℝ))
              = (C_T / 2) * ε ^ (-3 : ℝ) * (δ * δ ^ (-4 : ℝ)) := by ring
          _ = (C_T / 2) * ε ^ (-3 : ℝ) * δ ^ (-3 : ℝ) := by rw [hδ_inv]
      have hpart1 : C_w * ε ^ (-3 : ℝ) * δ ^ (-3 : ℝ) ≤
          (C_T / 4) * ε ^ (-3 : ℝ) * δ ^ (-3 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hε_m3_pos.le)
          (Real.rpow_pos_of_pos hδ_pos _).le
      have hpart2 : (1 : ℝ) ≤ (C_T / 4) * ε ^ (-3 : ℝ) * δ ^ (-3 : ℝ) := by
        have hCT4_ge1 : 1 ≤ C_T / 4 := by linarith
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hCT4_ge1 hε3_ge1) hδ3_ge1
      linarith
    linarith
  have hT0_le_T : T0 ≤ T := by
    have hT0_lt_T : (T0 : ℝ) < (T : ℝ) := by
      have h1 : (δ / 2) * (T : ℝ) < 1 * (T : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith) (Nat.cast_pos.mpr hT_pos)
      linarith
    exact Nat.cast_le.mp hT0_lt_T.le
  have hK_bd : (1 / (2 * α)) * eps0 ^ 2 ≤ (K : ℝ) * (eps0 ^ 2 / (2 * sb.beta)) := by
    have hce : sb.beta / α ≤ (K : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hce (by positivity : 0 ≤ eps0 ^ 2 / (2 * sb.beta))
    have heq_l : (sb.beta / α) * (eps0 ^ 2 / (2 * sb.beta)) = (1 / (2 * α)) * eps0 ^ 2 := by
      field_simp [hα_pos.ne', hβ_pos.ne']
    exact hmul.trans_eq' heq_l
  have hK_le : sb.beta + (sb.beta + Δ) * ((K + 2 : ℕ) : ℝ) ≤ (δ / 2) * (T : ℝ) * Δ := by
    have hΔ_le_cD : Δ ≤ c_desc / D := by
      dsimp only [Δ]
      have h1 : δ ^ 3 * ε ^ 3 ≤ 1 := by
        have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_lt.le
        have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le hε_le_1
        exact (mul_le_mul hδ3 hε3 (by positivity) zero_le_one).trans_eq (mul_one 1)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1 (div_nonneg hcd_pos.le hD_pos.le)
    have hlhs_le : sb.beta + (sb.beta + Δ) * ((K + 2 : ℕ) : ℝ) ≤
        sb.beta + (sb.beta + c_desc / D) * ((K + 2 : ℕ) : ℝ) := by
      gcongr
    have hrhs_ge : (C_base * (c_desc / D)) ≤ (δ / 2) * (T : ℝ) * Δ := by
      have hT_mul : (δ / 2) * (C_T * ε ^ (-3 : ℝ) * δ ^ (-4 : ℝ)) ≤ (δ / 2) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left hT_real (by positivity)
      have h_eq : (δ / 2) * (C_T * ε ^ (-3 : ℝ) * δ ^ (-4 : ℝ)) * Δ =
          (C_T / 2) * (c_desc / D) * (δ * δ ^ 3 * δ ^ (-4 : ℝ)) * (ε ^ (-3 : ℝ) * ε ^ 3) := by
        dsimp only [Δ]; ring
      have hδ_pow4 : δ * δ ^ 3 * δ ^ (-4 : ℝ) = 1 := by
        rw [hinv_powers.2.1]; field_simp [hδ_pos.ne']
      have hε_pow3 : ε ^ (-3 : ℝ) * ε ^ 3 = 1 := by
        rw [hinv_powers.1]; field_simp [hε_pos.ne']
      have h_eq' :
          (δ / 2) * (C_T * ε ^ (-3 : ℝ) * δ ^ (-4 : ℝ)) * Δ = (C_T / 2) * (c_desc / D) := by
        rw [h_eq, hδ_pow4, hε_pow3, mul_one, mul_one]
      have hbase_le : C_base ≤ C_T / 2 := by linarith
      calc
        C_base * (c_desc / D) ≤ (C_T / 2) * (c_desc / D) :=
          mul_le_mul_of_nonneg_right hbase_le (by positivity)
        _ = (δ / 2) * (C_T * ε ^ (-3 : ℝ) * δ ^ (-4 : ℝ)) * Δ := h_eq'.symm
        _ ≤ (δ / 2) * (T : ℝ) * Δ := mul_le_mul_of_nonneg_right hT_mul hΔ_pos.le
    have hCbase_eq : C_base * (c_desc / D) =
        2 * (sb.beta + (sb.beta + c_desc / D) * ((K + 2 : ℕ) : ℝ)) := by
      dsimp only [C_base]
      field_simp [hcd_pos.ne', hD_pos.ne']
    have h2pos : 0 ≤ sb.beta + (sb.beta + c_desc / D) * ((K + 2 : ℕ) : ℝ) := by positivity
    linarith
  have hη_raw :
      1 / (c_η * (sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f) *
        sb.boundDPhi ^ 2 * sb.beta ^ 2) * δ * ε = η := rfl
  have hρ_raw :
      1 / (32 * (sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f)) *
        δ * Real.sqrt ε = ρ := rfl
  have hD_raw :
      (sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f) ^ 3 *
        sb.boundDPhi ^ 2 * sb.beta ^ 2 = D := rfl
  have hΔ_eq : 1 / (4 * 32 ^ 2 * c_η * D) * δ ^ 3 * ε ^ 3 = Δ := by
    dsimp only [Δ, c_desc]; field_simp [hc_η_pos.ne', hD_pos.ne']
  exact rs_escape_apply_markov hnb sb hc_η_ge hε_pos hε_le_sb hδ_pos hδ_lt hη_pos hη_beta
    hη_alpha hρ_pos heps0_eq hrad heps0_ρ3 h4ρ_lt hζ₀_pos hζ₀_rad hζ_sub hx0 hT_pos hT0_bd
    hT0_pos_bd hT0_le_T hK_bd hΔ_pos hT0_ceil_le hK_le hη_raw hρ_raw hD_raw hΔ_eq hdist_le_ε

end EscapeGuarantees

end Papers.arxiv_2305_15659
