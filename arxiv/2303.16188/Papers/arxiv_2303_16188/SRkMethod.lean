module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188 (v7), https://arxiv.org/abs/2303.16188v7.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2303_16188.SRkLinear
public import Papers.arxiv_2303_16188.SRkPathwise
public import Papers.arxiv_2303_16188.StochasticSequences

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Explicit Local Superlinear and Two-Stage Convergence of `SR-k` Methods

This module formalizes Theorem 4.3 and Appendix D of Chengchang Liu, Cheng Chen, and Luo Luo,
*Symmetric Rank-$k$ Methods*, `arXiv:2303.16188v7`, under standard Lean axioms. Algorithm 1 and
global linear convergence (Theorem 4.2) are formalized in `Papers.arxiv_2303_16188.SRkLinear`,
full-rank Newton recovery (Corollary 4.6) is formalized in
`Papers.arxiv_2303_16188.SRkNewtonRecovery`, and the deterministic pathwise telescoping and
cumulative exponent bounds are formalized in `Papers.arxiv_2303_16188.SRkPathwise`.

## Main declarations

- `Papers.arxiv_2303_16188.integrable_div_newtonDecrement_randSRkIter`: Bochner integrability
  of $U \mapsto \lambda(x_{t+1}) / \lambda(x_t)$ under `stdGaussianSeqMeasure d k`.
- `Papers.arxiv_2303_16188.integral_div_newtonDecrement_randSRkIter_le`: expected one-step ratio
  decay $\mathbb{E}[\lambda(x_{t+1}) / \lambda(x_t)] \le 2 d \varkappa \eta_0 (1 - k / d)^t$.
- `Papers.arxiv_2303_16188.newtonDecrement_greedySRkIter_succ_le`,
  `Papers.arxiv_2303_16188.div_newtonDecrement_greedySRkIter_le`: deterministic one-step decay
  $\lambda(x_{t+1}) \le 2 d \varkappa \eta_0 (1 - k / d)^t \lambda(x_t)$ for greedy `SR-k`.
- `Papers.arxiv_2303_16188.prob_two_stage_randSRkIter`,
  `Papers.arxiv_2303_16188.measureReal_two_stage_randSRkIter`: high-probability two-stage
  superlinear convergence for randomized `SR-k` (Theorem 4.3(a)).
- `Papers.arxiv_2303_16188.two_stage_greedySRkIter`: deterministic two-stage superlinear
  convergence for greedy `SR-k` (Theorem 4.3(b)).

## Source correspondence

- Section 4 (`symmetric-rank-k-preprint.tex`, lines 845–871) and Appendix D
  (`symmetric-rank-k-preprint.tex`, lines 1698–1853):
  - Theorem 4.3:
    `integrable_div_newtonDecrement_randSRkIter`, `integral_div_newtonDecrement_randSRkIter_le`,
    `newtonDecrement_greedySRkIter_succ_le`, `div_newtonDecrement_greedySRkIter_le`,
    `prob_two_stage_randSRkIter`, `measureReal_two_stage_randSRkIter`, `two_stage_greedySRkIter`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter Topology TauCeti.Probability
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2303_16188

/-! ### 1. Prefix Representation, Borel Measurability, and Infinite-Product Fubini -/

private lemma continuous_gradient_of_isLSmooth {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} (hL : IsLSmooth f L) : Continuous (gradient f) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.nonneg⟩) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hL.norm_gradient_sub_le x y).continuous

private lemma isHermitian_of_hessian_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {G : Matrix (Fin d) (Fin d) ℝ} (hf : Differentiable ℝ f)
    (h2f : DifferentiableAt ℝ (fderiv ℝ f) x) (hHG : hessianMatrix f x ≤ G) : G.IsHermitian :=
  (add_sub_cancel (hessianMatrix f x) G) ▸
    (isHermitian_hessianMatrix hf h2f).add (Matrix.le_iff.mp hHG).isHermitian

private lemma hessianMatrix_trace_pos {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hd : 0 < d) (hf : Differentiable ℝ f) (hμ : IsMuStronglyConvex f μ)
    {x : EuclideanSpace ℝ (Fin d)} (h2f : DifferentiableAt ℝ (fderiv ℝ f) x) :
    0 < (hessianMatrix f x).trace := by
  have hle : 0 ≤ (hessianMatrix f x - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).trace :=
    Finset.sum_nonneg fun i _ ↦ by
      simpa [mulVec, dotProduct, Pi.single_apply] using
        (Matrix.le_iff.mp (hessianMatrix_ge_smul_one hf hμ h2f)).dotProduct_mulVec_nonneg
          (Pi.single i 1)
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at hle
  linarith [mul_pos (Nat.cast_pos.mpr hd) hμ.pos]

private lemma measurable_localNorm_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hhess : Continuous (hessianMatrix f))
    {x v : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun ω ↦ localNorm f (x ω) (v ω)) :=
  (funext fun _ ↦ localNorm_def f _ _) ▸ measurable_weightedNorm_comp (hhess.measurable.comp hx) hv

private lemma measurable_newtonDecrement_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hgrad : Continuous (gradient f))
    (hhess : Continuous (hessianMatrix f)) {x : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : Measurable x) : Measurable (fun ω ↦ newtonDecrement f (x ω)) :=
  (funext fun _ ↦ newtonDecrement_def f _) ▸ measurable_weightedNorm_comp
    (TauCeti.measurable_matrix_inv.comp (hhess.measurable.comp hx)) (hgrad.measurable.comp hx)

private lemma measurable_srkMeasure_div_trace {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H G : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : Measurable H) (hG : Measurable G) :
    Measurable (fun ω ↦ srkMeasure (H ω) (G ω) / (H ω).trace) := by
  have htr : ∀ {K : Ω → Matrix (Fin d) (Fin d) ℝ}, Measurable K →
      Measurable (fun ω ↦ (K ω).trace) := fun hK ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ (Matrix.measurable_apply (i := i)).comp hK
  exact (funext fun _ ↦ by rw [srkMeasure_def] : (fun ω ↦ srkMeasure (H ω) (G ω) /
    (H ω).trace) = fun ω ↦ (G ω - H ω).trace / (H ω).trace) ▸ (htr (hG.sub hH)).div (htr hH)

private def randSRkStatePrefix {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) :
    (t : ℕ) → (Finset.range t → Matrix (Fin d) (Fin k) ℝ) →
      EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0, _ => (x₀, G₀)
  | t + 1, w =>
      let p := randSRkStatePrefix f M x₀ G₀ t
        (fun i ↦ w ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩)
      let x' := qnNextPoint f p.1 p.2
      (x', srkUpdate (qnScaledEst f M p.1 p.2) (hessianMatrix f x')
        (w ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩))

private lemma randSRkState_eq_prefix {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    randSRkState f M x₀ G₀ U t = randSRkStatePrefix f M x₀ G₀ t ((Finset.range t).restrict U) := by
  induction t with
  | zero => rw [randSRkState_zero]; rfl
  | succ t ih => rw [randSRkState_succ, randSRkIter_def, randSRkEst_def, ih]; rfl

private lemma isHermitian_randSRkStatePrefix_snd {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH_herm : ∀ x, (hessianMatrix f x).IsHermitian) (hG₀ : G₀.IsHermitian) :
    ∀ (t : ℕ) (w : Finset.range t → Matrix (Fin d) (Fin k) ℝ),
      (randSRkStatePrefix f M x₀ G₀ t w).2.IsHermitian
  | 0, _ => hG₀
  | t + 1, w => by
      dsimp only [randSRkStatePrefix]; refine isHermitian_srkUpdate ?_ (hH_herm _) _
      rw [qnScaledEst_def]
      exact (isHermitian_randSRkStatePrefix_snd hH_herm hG₀ t _).smul (IsSelfAdjoint.all _)

private lemma measurable_randSRkStatePrefix {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hgrad : Continuous (gradient f)) (hhess : Continuous (hessianMatrix f))
    (hH_herm : ∀ x, (hessianMatrix f x).IsHermitian) (hG₀ : G₀.IsHermitian) (t : ℕ) :
    Measurable (randSRkStatePrefix (k := k) f M x₀ G₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    dsimp only [randSRkStatePrefix]
    have hproj : Measurable (fun (w : Finset.range (t + 1) → Matrix (Fin d) (Fin k) ℝ)
        (i : Finset.range t) ↦
        w ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hp := ih.comp hproj
    have hx' := measurable_qnNextPoint_comp hgrad hp.fst hp.snd
    refine hx'.prodMk (measurable_srkUpdate
      (measurable_qnScaledEst_comp (M := M) hgrad hhess hp.fst hp.snd)
      (hhess.measurable.comp hx') (measurable_pi_apply _) fun w ↦ ?_)
    rw [qnScaledEst_def]
    exact ((isHermitian_randSRkStatePrefix_snd hH_herm hG₀ t _).smul
      (IsSelfAdjoint.all _)).sub (hH_herm _)

private lemma integral_restrict_eval_infinitePi {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (t : ℕ)
    {Φ : (Finset.range t → α) × α → ℝ} (hΦ_meas : Measurable Φ)
    {B : ℝ} (hΦ_bdd : ∀ p, |Φ p| ≤ B) :
    ∫ ω, Φ ((Finset.range t).restrict ω, ω t) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) =
      ∫ ω, (∫ u, Φ ((Finset.range t).restrict ω, u) ∂ν)
        ∂(Measure.infinitePi fun _ : ℕ ↦ ν) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ ν
  have hind := ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (fun _ ↦ measurable_id)).indepFun_finset
    (Finset.range t) {t} (by simp [Finset.mem_range]) (fun _ ↦ measurable_pi_apply _)).comp
    measurable_id (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))
  have hm_res : Measurable ((Finset.range t).restrict : (ℕ → α) → _) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hm_ev : Measurable (Function.eval t : (ℕ → α) → α) := measurable_pi_apply t
  have hmap_prod : P.map (fun ω ↦ ((Finset.range t).restrict ω, ω t)) =
      (P.map (Finset.range t).restrict).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hm_res.aemeasurable hm_ev.aemeasurable).mp hind,
      (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ ν) t).map_eq]
  have : IsProbabilityMeasure (P.map (Finset.range t).restrict) :=
    ⟨by rw [Measure.map_apply hm_res .univ, Set.preimage_univ, measure_univ]⟩
  have hInt_prod : Integrable Φ ((P.map (Finset.range t).restrict).prod ν) :=
    (integrable_const B).mono' hΦ_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hΦ_bdd p))
  calc ∫ ω, Φ ((Finset.range t).restrict ω, ω t) ∂P
      = ∫ p, Φ p ∂(P.map (fun ω ↦ ((Finset.range t).restrict ω, ω t))) :=
        (integral_map (hm_res.prodMk hm_ev).aemeasurable hΦ_meas.aestronglyMeasurable).symm
    _ = ∫ w, (∫ u, Φ (w, u) ∂ν) ∂(P.map (Finset.range t).restrict) := by
        rw [hmap_prod, integral_prod _ hInt_prod]
    _ = ∫ ω, (∫ u, Φ ((Finset.range t).restrict ω, u) ∂ν) ∂P :=
        integral_map hm_res.aemeasurable
          hΦ_meas.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable

private lemma sq_add_one_le_exp_two {r : ℝ} (hr : 0 ≤ r) : (1 + r) ^ 2 ≤ Real.exp (2 * r) :=
  (pow_le_pow_left₀ (add_nonneg zero_le_one hr)
    ((add_comm 1 r).le.trans (Real.add_one_le_exp r)) 2).trans_eq
    (by rw [← Real.exp_nat_mul]; ring_nf)

/-! ### 2. Integrability and Expected/Greedy Ratio Decay (Theorem 4.3) -/

private def srkDelta {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L μ M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : ℝ :=
  (d : ℝ) * condNumber L μ *
    (srkMeasure (hessianMatrix f (randSRkIter f M x₀ G₀ U t)) (randSRkEst f M x₀ G₀ U t) /
      (hessianMatrix f (randSRkIter f M x₀ G₀ U t)).trace)

private def srkTheta {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L μ M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : ℝ :=
  srkDelta f L μ M x₀ G₀ U t +
    2 * (d : ℝ) * condNumber L μ * (M * newtonDecrement f (randSRkIter f M x₀ G₀ U t))

private def srkWeight {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L μ M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : ℝ :=
  Real.exp (- ∑ j ∈ Finset.range t, srkStepCost f k L μ M x₀
    (randSRkIter f M x₀ G₀ U j) (randSRkIter f M x₀ G₀ U (j + 1)))

private lemma measurable_srkStepCost_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hgrad : Continuous (gradient f))
    (hhess : Continuous (hessianMatrix f)) (k : ℕ) (L μ M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {x x' : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : Measurable x) (hx' : Measurable x') :
    Measurable (fun ω ↦ srkStepCost f k L μ M x₀ (x ω) (x' ω)) := by
  simp_rw [srkStepCost_def]
  exact (measurable_const.mul (measurable_const.mul
    (measurable_localNorm_comp hhess hx (hx'.sub hx)))).add
    (measurable_const.mul (measurable_const.mul
      (measurable_newtonDecrement_comp hgrad hhess hx)))

private lemma randSRk_one_step_bounds {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    let x := randSRkIter f M x₀ G₀ U t
    let x' := randSRkIter f M x₀ G₀ U (t + 1)
    let L0 := M * newtonDecrement f x₀
    let δ := srkDelta f L μ M x₀ G₀ U t
    localNorm f x (x' - x) ≤ newtonDecrement f x ∧ newtonDecrement f x ≤ newtonDecrement f x₀ ∧
      0 ≤ δ ∧ δ ≤ (d : ℝ) * condNumber L μ * (3 * η₀ / 2 - 1) ∧
      newtonDecrement f x' ≤
        (1 + L0 / 2) * (δ + M * newtonDecrement f x / 2) * newtonDecrement f x ∧
      newtonDecrement f x' ≤ (1 + L0 / 2) * (3 * η₀ / 2 - 1 + L0 / 2) * newtonDecrement f x := by
  intro x x' L0 δ
  have hf := hL.differentiable
  obtain ⟨hlo, hhi, hlam_geom⟩ :=
    randSRk_linear_convergence h2f hL hμ hSC hη₀ hinit hG₀_lo hG₀_hi U t
  have hHx_pd := posDef_hessianMatrix hf hμ (h2f (randSRkIter f M x₀ G₀ U t))
  have hG_pd : (randSRkEst f M x₀ G₀ U t).PosDef := by
    simpa only [add_sub_cancel] using hHx_pd.add_posSemidef (Matrix.le_iff.mp hlo)
  have hx'_eq : x' = qnNextPoint f x (randSRkEst f M x₀ G₀ U t) := randSRkIter_succ f M x₀ G₀ U t
  have hr_le : localNorm f x (x' - x) ≤ newtonDecrement f x := by
    rw [hx'_eq, qnNextPoint_def]; exact quasiNewton_step_localNorm_le hG_pd (by linarith) hlo hhi
  have hlam_le_0 : newtonDecrement f x ≤ newtonDecrement f x₀ := by
    have hpow : (1 - 1 / (2 * η₀)) ^ t ≤ 1 := pow_le_one₀
      (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith)))
      (sub_le_self _ (by positivity))
    exact hlam_geom.trans (by nlinarith [newtonDecrement_nonneg f x₀])
  have hϰ_nn : 0 ≤ condNumber L μ := by rw [condNumber_def]; exact div_nonneg hL.nonneg hμ.pos.le
  have hδ_nn : 0 ≤ δ := mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hϰ_nn)
    (div_nonneg (srkMeasure_nonneg hlo) hHx_pd.posSemidef.trace_nonneg)
  have hδ_hi : δ ≤ (d : ℝ) * condNumber L μ * (3 * η₀ / 2 - 1) :=
    mul_le_mul_of_nonneg_left (srkMeasure_div_trace_le hHx_pd (by linarith) hhi)
      (mul_nonneg (Nat.cast_nonneg d) hϰ_nn)
  obtain ⟨hμH, hHL⟩ := hessianMatrix_bounds hL hμ (h2f x)
  have hG_δ : randSRkEst f M x₀ G₀ U t ≤ (1 + δ) • hessianMatrix f x := by
    have h1 := le_one_add_srkMeasure_smul hμ.pos hμH hHL hlo
    rwa [show condNumber L μ * (d : ℝ) * srkMeasure (hessianMatrix f x)
        (randSRkEst f M x₀ G₀ U t) / (hessianMatrix f x).trace = δ by dsimp [δ, srkDelta]; ring]
      at h1
  have hMr_le_x := mul_le_mul_of_nonneg_left hr_le hSC.nonneg
  have hMr_nn : 0 ≤ M * localNorm f x (x' - x) := mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
  have hL0_nn : 0 ≤ L0 := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  have hstep_δ : newtonDecrement f x' ≤
      (1 + L0 / 2) * (δ + M * newtonDecrement f x / 2) * newtonDecrement f x := by
    have h1 := quasiNewton_step_one_add_le hf h2f hμ hSC hδ_nn hlo hG_δ
    dsimp only at h1; rw [← hx'_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by nlinarith [hSC.nonneg]) (by linarith) (by positivity) (by linarith))
      (newtonDecrement_nonneg f x))
  have hstep_unif : newtonDecrement f x' ≤
      (1 + L0 / 2) * (3 * η₀ / 2 - 1 + L0 / 2) * newtonDecrement f x := by
    have h1 := quasiNewton_step_one_add_le (δ := 3 * η₀ / 2 - 1) hf h2f hμ hSC
      (by linarith) hlo (by simpa only [add_sub_cancel] using hhi)
    dsimp only at h1; rw [← hx'_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by nlinarith [hSC.nonneg]) (by nlinarith [hSC.nonneg]) (by linarith)
        (by linarith))
      (newtonDecrement_nonneg f x))
  exact ⟨hr_le, hlam_le_0, hδ_nn, hδ_hi, hstep_δ, hstep_unif⟩

/-- Bochner integrability of the one-step Newton decrement ratio
`U ↦ newtonDecrement f (x_{t+1}) / newtonDecrement f (x_t)` under `stdGaussianSeqMeasure d k`. -/
theorem integrable_div_newtonDecrement_randSRkIter {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (t : ℕ) :
    Integrable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
      newtonDecrement f (randSRkIter f M x₀ G₀ U (t + 1)) /
        newtonDecrement f (randSRkIter f M x₀ G₀ U t))
      (stdGaussianSeqMeasure d k) := by
  have hf := hL.differentiable
  have hgrad := continuous_gradient_of_isLSmooth hL
  have hhess := continuous_hessianMatrix_of_stronglySelfConcordant hf h2f hSC
  have hmeas_it : ∀ s, Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
      newtonDecrement f (randSRkIter f M x₀ G₀ U s)) := fun s ↦
    measurable_newtonDecrement_comp hgrad hhess (measurable_randSRkIter hgrad hhess
      (fun x ↦ isHermitian_hessianMatrix hf (h2f x))
      (isHermitian_of_hessian_le hf (h2f x₀) hG₀_lo) s)
  let L0 := M * newtonDecrement f x₀
  have hL0_nn : 0 ≤ L0 := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f x₀)
  refine (integrable_const ((1 + L0 / 2) * (3 * η₀ / 2 - 1 + L0 / 2))).mono'
    ((hmeas_it (t + 1)).div (hmeas_it t)).aestronglyMeasurable (ae_of_all _ fun U ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (newtonDecrement_nonneg f _) (newtonDecrement_nonneg f _))]
  rcases (newtonDecrement_nonneg f (randSRkIter f M x₀ G₀ U t)).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact mul_nonneg (by linarith) (by linarith)
  · rw [div_le_iff₀ hpos]
    exact (randSRk_one_step_bounds h2f hL hμ hSC hη₀ hinit hG₀_lo hG₀_hi U t).2.2.2.2.2

private lemma srk_rescaled_delta_le {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hd_pos : 0 < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    let x := randSRkIter f M x₀ G₀ U t
    let x' := randSRkIter f M x₀ G₀ U (t + 1)
    let G' := qnScaledEst f M x (randSRkEst f M x₀ G₀ U t)
    hessianMatrix f x' ≤ G' ∧
      (d : ℝ) * condNumber L μ * (srkMeasure (hessianMatrix f x') G' / (hessianMatrix f x').trace) ≤
        Real.exp (2 * (M * localNorm f x (x' - x))) * srkTheta f L μ M x₀ G₀ U t := by
  intro x x' G'
  have hf := hL.differentiable
  obtain ⟨hlo, hhi, _⟩ := randSRk_linear_convergence h2f hL hμ hSC hη₀ hinit hG₀_lo hG₀_hi U t
  have hr_le := (randSRk_one_step_bounds h2f hL hμ hSC hη₀ hinit hG₀_lo hG₀_hi U t).1
  have hx'_eq : x' = qnNextPoint f x (randSRkEst f M x₀ G₀ U t) := randSRkIter_succ f M x₀ G₀ U t
  have hG'_eq : G' = (1 + M * localNorm f x (x - x')) • randSRkEst f M x₀ G₀ U t := by
    dsimp [G']; rw [qnScaledEst_def, ← hx'_eq, localNorm_sub_comm]
  refine ⟨hG'_eq ▸ (rescaled_hessian_loewner_bounds (x_plus := x') hSC (by linarith) hlo hhi).1, ?_⟩
  have hH'_tr_pos := hessianMatrix_trace_pos hd_pos hf hμ (h2f x')
  have hresc := srkMeasure_rescaled_le (x_plus := x') hf h2f hμ hSC hlo
  dsimp only at hresc; rw [← hG'_eq, localNorm_sub_comm f x x x'] at hresc
  let r := M * localNorm f x (x' - x)
  have hdiv : srkMeasure (hessianMatrix f x') G' / (hessianMatrix f x').trace ≤
      (1 + r) ^ 2 * (srkMeasure (hessianMatrix f x) (randSRkEst f M x₀ G₀ U t) /
        (hessianMatrix f x).trace + 2 * r) := by
    rw [div_le_iff₀ hH'_tr_pos]; simpa [r, mul_assoc] using hresc
  have hϰ_nn : 0 ≤ condNumber L μ := by rw [condNumber_def]; exact div_nonneg hL.nonneg hμ.pos.le
  have hr_nn : 0 ≤ r := mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
  have hinner : (d : ℝ) * condNumber L μ *
      (srkMeasure (hessianMatrix f x) (randSRkEst f M x₀ G₀ U t) / (hessianMatrix f x).trace +
        2 * r) ≤ srkTheta f L μ M x₀ G₀ U t := by
    dsimp [srkTheta, srkDelta]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le hSC.nonneg)
      (by positivity : 0 ≤ 2 * ((d : ℝ) * condNumber L μ))]
  have hinner_nn : 0 ≤ (d : ℝ) * condNumber L μ *
      (srkMeasure (hessianMatrix f x) (randSRkEst f M x₀ G₀ U t) / (hessianMatrix f x).trace +
        2 * r) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hϰ_nn)
      (add_nonneg (div_nonneg (srkMeasure_nonneg hlo)
        (posDef_hessianMatrix hf hμ (h2f x)).posSemidef.trace_nonneg) (by positivity))
  exact ((mul_le_mul_of_nonneg_left hdiv (mul_nonneg (Nat.cast_nonneg d) hϰ_nn)).trans_eq
    (by ring)).trans (mul_le_mul (sq_add_one_le_exp_two hr_nn) hinner hinner_nn (Real.exp_nonneg _))

private lemma srkWeight_bounds {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsLSmooth f L) (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    0 ≤ srkWeight f L μ M x₀ G₀ U t ∧ srkWeight f L μ M x₀ G₀ U t ≤ 1 := by
  have hϰ_nn : 0 ≤ condNumber L μ := by rw [condNumber_def]; exact div_nonneg hL.nonneg hμ.pos.le
  have hq_pos : 0 < 1 - (k : ℝ) / (d : ℝ) := by
    rw [sub_pos, div_lt_one (Nat.cast_pos.mpr (lt_of_lt_of_le hk_pos hk_lt.le))]
    exact Nat.cast_lt.mpr hk_lt
  have hL0_nn : 0 ≤ M * newtonDecrement f x₀ := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (Finset.sum_nonneg fun _ _ ↦ by
      rw [srkStepCost_def]
      exact add_nonneg (mul_nonneg zero_le_two
        (mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)))
        (mul_nonneg (by positivity) (mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)))))⟩

private lemma srk_succ_le_theta {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    0 ≤ srkTheta f L μ M x₀ G₀ U t ∧
      newtonDecrement f (randSRkIter f M x₀ G₀ U (t + 1)) ≤
        (1 + M * newtonDecrement f x₀ / 2) * srkTheta f L μ M x₀ G₀ U t *
          newtonDecrement f (randSRkIter f M x₀ G₀ U t) := by
  have hd_pos : 0 < d := lt_of_lt_of_le hk_pos hk_lt.le
  have hϰ_ge : 1 ≤ condNumber L μ := (one_le_condNumber hd_pos hL hμ).2
  have hϰ_nn : 0 ≤ condNumber L μ := by linarith
  have hdc : (1 : ℝ) ≤ (d : ℝ) * condNumber L μ :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hd_pos) hϰ_ge
  have hb := randSRk_one_step_bounds h2f hL hμ hSC hη₀ hinit hG₀_lo hG₀_hi U t
  dsimp only at hb
  have hLt_nn : 0 ≤ M * newtonDecrement f (randSRkIter f M x₀ G₀ U t) :=
    mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  have hL0_nn : 0 ≤ M * newtonDecrement f x₀ := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  have hθ_nn : 0 ≤ srkTheta f L μ M x₀ G₀ U t := add_nonneg hb.2.2.1 (by positivity)
  have h2 : srkDelta f L μ M x₀ G₀ U t + M * newtonDecrement f (randSRkIter f M x₀ G₀ U t) / 2 ≤
      srkTheta f L μ M x₀ G₀ U t := by dsimp [srkTheta]; nlinarith [hdc, hLt_nn]
  exact ⟨hθ_nn, hb.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (by linarith)) (newtonDecrement_nonneg f _))⟩

private lemma srkWeight_succ_step {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) {val : ℝ}
    (hval : val ≤ srkWeight f L μ M x₀ G₀ U (t + 1) *
      ((1 - (k : ℝ) / (d : ℝ)) * Real.exp (2 * (M * localNorm f (randSRkIter f M x₀ G₀ U t)
        (randSRkIter f M x₀ G₀ U (t + 1) - randSRkIter f M x₀ G₀ U t))) *
        srkTheta f L μ M x₀ G₀ U t)) :
    val + srkWeight f L μ M x₀ G₀ U (t + 1) * (2 * (d : ℝ) * condNumber L μ *
        (M * newtonDecrement f (randSRkIter f M x₀ G₀ U (t + 1)))) ≤
      (1 - (k : ℝ) / (d : ℝ)) * (srkWeight f L μ M x₀ G₀ U t * srkTheta f L μ M x₀ G₀ U t) := by
  have hd_pos : 0 < d := lt_of_lt_of_le hk_pos hk_lt.le
  have hϰ_ge : 1 ≤ condNumber L μ := (one_le_condNumber hd_pos hL hμ).2
  have hq_pos : 0 < 1 - (k : ℝ) / (d : ℝ) := by
    rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hd_pos)]; exact Nat.cast_lt.mpr hk_lt
  obtain ⟨hθ_nn, hstep⟩ := srk_succ_le_theta h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi U t
  let r := M * localNorm f (randSRkIter f M x₀ G₀ U t)
    (randSRkIter f M x₀ G₀ U (t + 1) - randSRkIter f M x₀ G₀ U t)
  let Lt := M * newtonDecrement f (randSRkIter f M x₀ G₀ U t)
  let L0 := M * newtonDecrement f x₀
  let q := 1 - (k : ℝ) / (d : ℝ)
  let c := 2 * (d : ℝ) * condNumber L μ
  let θ := srkTheta f L μ M x₀ G₀ U t
  let Lnext := M * newtonDecrement f (randSRkIter f M x₀ G₀ U (t + 1))
  let sc := srkStepCost f k L μ M x₀ (randSRkIter f M x₀ G₀ U t) (randSRkIter f M x₀ G₀ U (t + 1))
  have hr_nn : 0 ≤ r := mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
  have hLt_nn : 0 ≤ Lt := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  have hL0_nn : 0 ≤ L0 := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  have hLnext_le : Lnext ≤ (1 + L0 / 2) * θ * Lt :=
    (mul_le_mul_of_nonneg_left hstep hSC.nonneg).trans_eq (by ring)
  have hsum : q * Real.exp (2 * r) * θ + c * Lnext ≤ q * Real.exp sc * θ := by
    have h1 : q * Real.exp (2 * r) * θ + c * Lnext ≤
        q * (Real.exp (2 * r) + (c / q) * (1 + L0 / 2) * Lt) * θ := by
      have hcL := mul_le_mul_of_nonneg_left hLnext_le (by positivity : 0 ≤ c)
      have h2 : q * Real.exp (2 * r) + c * (1 + L0 / 2) * Lt =
          q * (Real.exp (2 * r) + (c / q) * (1 + L0 / 2) * Lt) := by
        calc q * Real.exp (2 * r) + c * (1 + L0 / 2) * Lt
            = q * Real.exp (2 * r) + (q * (c / q)) * (1 + L0 / 2) * Lt := by
              rw [mul_div_cancel₀ _ hq_pos.ne']
          _ = q * (Real.exp (2 * r) + (c / q) * (1 + L0 / 2) * Lt) := by ring
      nlinarith
    have hterm_nn : 0 ≤ (c / q) * (1 + L0 / 2) * Lt := by positivity
    have h3 : Real.exp (2 * r) + (c / q) * (1 + L0 / 2) * Lt ≤ Real.exp sc := by
      have hsc : sc = 2 * r + (c / q) * (1 + L0 / 2) * Lt := by
        dsimp only [sc, r, c, q, L0, Lt]; rw [srkStepCost_def]
      rw [hsc, Real.exp_add]
      nlinarith [Real.add_one_le_exp ((c / q) * (1 + L0 / 2) * Lt),
        Real.one_le_exp (by linarith : 0 ≤ 2 * r)]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hq_pos.le) hθ_nn)
  have hW_split : srkWeight f L μ M x₀ G₀ U (t + 1) =
      srkWeight f L μ M x₀ G₀ U t * Real.exp (-sc) := by
    dsimp only [srkWeight, sc]; rw [Finset.sum_range_succ, neg_add, Real.exp_add]
  have hinv : Real.exp (-sc) * Real.exp sc = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc val + srkWeight f L μ M x₀ G₀ U (t + 1) * (c * Lnext)
      ≤ srkWeight f L μ M x₀ G₀ U (t + 1) * (q * Real.exp (2 * r) * θ + c * Lnext) := by linarith
    _ ≤ srkWeight f L μ M x₀ G₀ U t * (Real.exp (-sc) * (q * Real.exp sc * θ)) := by
        rw [hW_split, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _))
          (Real.exp_nonneg _)
    _ = q * (srkWeight f L μ M x₀ G₀ U t * θ) * (Real.exp (-sc) * Real.exp sc) := by ring
    _ = q * (srkWeight f L μ M x₀ G₀ U t * θ) := by rw [hinv, mul_one]

private lemma srkTheta_zero_le {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hη₀ : 1 ≤ η₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    srkTheta f L μ M x₀ G₀ U 0 ≤
      (η₀ - 1) * (d : ℝ) * condNumber L μ +
        2 * (d : ℝ) * condNumber L μ * (M * newtonDecrement f x₀) := by
  have hϰ_nn : 0 ≤ condNumber L μ := by rw [condNumber_def]; exact div_nonneg hL.nonneg hμ.pos.le
  have hdiv0 :=
    srkMeasure_div_trace_le (posDef_hessianMatrix hL.differentiable hμ (h2f x₀)) hη₀ hG₀_hi
  dsimp only [srkTheta, srkDelta]; rw [randSRkIter_zero, randSRkEst_zero]
  linarith [mul_le_mul_of_nonneg_left hdiv0 (mul_nonneg (Nat.cast_nonneg d) hϰ_nn)]

private lemma integrable_srkWeight_parts {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (s : ℕ) :
    Integrable (fun U ↦ srkWeight f L μ M x₀ G₀ U s * srkDelta f L μ M x₀ G₀ U s)
        (stdGaussianSeqMeasure d k) ∧
      Integrable (fun U ↦ srkWeight f L μ M x₀ G₀ U s * (2 * (d : ℝ) * condNumber L μ *
          (M * newtonDecrement f (randSRkIter f M x₀ G₀ U s))))
        (stdGaussianSeqMeasure d k) ∧
      Integrable (fun U ↦ srkWeight f L μ M x₀ G₀ U s * srkTheta f L μ M x₀ G₀ U s)
        (stdGaussianSeqMeasure d k) := by
  have hf := hL.differentiable
  have hϰ_ge : 1 ≤ condNumber L μ := (one_le_condNumber (lt_of_lt_of_le hk_pos hk_lt.le) hL hμ).2
  have hgrad := continuous_gradient_of_isLSmooth hL
  have hhess := continuous_hessianMatrix_of_stronglySelfConcordant hf h2f hSC
  have hH_herm : ∀ x, (hessianMatrix f x).IsHermitian :=
    fun x ↦ isHermitian_hessianMatrix hf (h2f x)
  have hG₀_herm := isHermitian_of_hessian_le hf (h2f x₀) hG₀_lo
  have hm_it := measurable_randSRkIter (k := k) (M := M) (x₀ := x₀) (G₀ := G₀)
    hgrad hhess hH_herm hG₀_herm
  have hm_est := measurable_randSRkEst (k := k) (M := M) (x₀ := x₀) (G₀ := G₀)
    hgrad hhess hH_herm hG₀_herm
  have hm_W : Measurable (fun U ↦ srkWeight f L μ M x₀ G₀ U s) :=
    Real.continuous_exp.measurable.comp ((Finset.measurable_sum (Finset.range s) fun j _ ↦
      measurable_srkStepCost_comp hgrad hhess k L μ M x₀ (hm_it j) (hm_it (j + 1))).neg)
  have hWδ : Integrable (fun U ↦ srkWeight f L μ M x₀ G₀ U s * srkDelta f L μ M x₀ G₀ U s)
      (stdGaussianSeqMeasure d k) := by
    refine (integrable_const ((d : ℝ) * condNumber L μ * (3 * η₀ / 2 - 1))).mono'
      (hm_W.mul (measurable_const.mul (measurable_srkMeasure_div_trace
        (hhess.measurable.comp (hm_it s)) (hm_est s)))).aestronglyMeasurable
      (ae_of_all _ fun U ↦ ?_)
    have hW := srkWeight_bounds hL hμ hSC hk_pos hk_lt (x₀ := x₀) (G₀ := G₀) U s
    have hb := randSRk_one_step_bounds h2f hL hμ hSC hη₀ hinit hG₀_lo hG₀_hi U s
    dsimp only at hb; rw [Real.norm_of_nonneg (mul_nonneg hW.1 hb.2.2.1)]
    exact (mul_le_mul_of_nonneg_right hW.2 hb.2.2.1).trans (by simpa using hb.2.2.2.1)
  have hWL : Integrable (fun U ↦ srkWeight f L μ M x₀ G₀ U s * (2 * (d : ℝ) * condNumber L μ *
      (M * newtonDecrement f (randSRkIter f M x₀ G₀ U s)))) (stdGaussianSeqMeasure d k) := by
    refine (integrable_const (2 * (d : ℝ) * condNumber L μ * (M * newtonDecrement f x₀))).mono'
      (hm_W.mul (measurable_const.mul (measurable_const.mul
        (measurable_newtonDecrement_comp hgrad hhess (hm_it s))))).aestronglyMeasurable
      (ae_of_all _ fun U ↦ ?_)
    have hW := srkWeight_bounds hL hμ hSC hk_pos hk_lt (x₀ := x₀) (G₀ := G₀) U s
    have hb := randSRk_one_step_bounds h2f hL hμ hSC hη₀ hinit hG₀_lo hG₀_hi U s
    have hL_nn : 0 ≤ M * newtonDecrement f (randSRkIter f M x₀ G₀ U s) :=
      mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
    rw [Real.norm_of_nonneg (mul_nonneg hW.1 (mul_nonneg (by positivity) hL_nn))]
    exact (mul_le_mul hW.2 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb.2.1 hSC.nonneg)
      (by positivity)) (mul_nonneg (by positivity) hL_nn) zero_le_one).trans_eq (one_mul _)
  have heq : (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
        srkWeight f L μ M x₀ G₀ U s * srkTheta f L μ M x₀ G₀ U s) =
      fun U ↦ srkWeight f L μ M x₀ G₀ U s * srkDelta f L μ M x₀ G₀ U s +
        srkWeight f L μ M x₀ G₀ U s * (2 * (d : ℝ) * condNumber L μ *
          (M * newtonDecrement f (randSRkIter f M x₀ G₀ U s))) := funext fun _ ↦ mul_add _ _ _
  exact ⟨hWδ, hWL, heq ▸ hWδ.add hWL⟩

private lemma srk_martingale_step {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (s : ℕ) :
    ∫ U, srkWeight f L μ M x₀ G₀ U (s + 1) * srkTheta f L μ M x₀ G₀ U (s + 1)
        ∂(stdGaussianSeqMeasure d k) ≤
      (1 - (k : ℝ) / (d : ℝ)) *
        ∫ U, srkWeight f L μ M x₀ G₀ U s * srkTheta f L μ M x₀ G₀ U s
          ∂(stdGaussianSeqMeasure d k) := by
  have hf := hL.differentiable
  have hd_pos : 0 < d := lt_of_lt_of_le hk_pos hk_lt.le
  have hϰ_ge : 1 ≤ condNumber L μ := (one_le_condNumber hd_pos hL hμ).2
  have hq_pos : 0 < 1 - (k : ℝ) / (d : ℝ) := by
    rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hd_pos)]; exact Nat.cast_lt.mpr hk_lt
  have hgrad := continuous_gradient_of_isLSmooth hL
  have hhess := continuous_hessianMatrix_of_stronglySelfConcordant hf h2f hSC
  have hH_herm : ∀ x, (hessianMatrix f x).IsHermitian :=
    fun x ↦ isHermitian_hessianMatrix hf (h2f x)
  have hG₀_herm := isHermitian_of_hessian_le hf (h2f x₀) hG₀_lo
  let prefState : ∀ j ≤ s, (Finset.range s → Matrix (Fin d) (Fin k) ℝ) →
      EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ := fun j hj w ↦
    randSRkStatePrefix f M x₀ G₀ j
      (fun i ↦ w ⟨i.1, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp i.2) hj)⟩)
  have hpref_eq : ∀ j (hj : j ≤ s) U,
      prefState j hj ((Finset.range s).restrict U) = randSRkState f M x₀ G₀ U j := fun _ _ _ ↦ by
    rw [randSRkState_eq_prefix]; rfl
  have hmeas_pref : ∀ j (hj : j ≤ s), Measurable (prefState j hj) := fun j _ ↦
    (measurable_randSRkStatePrefix hgrad hhess hH_herm hG₀_herm j).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  let W_pref : (Finset.range s → Matrix (Fin d) (Fin k) ℝ) → ℝ := fun w ↦
    Real.exp (- ∑ j ∈ (Finset.range (s + 1)).attach,
      let p := prefState j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)) w
      srkStepCost f k L μ M x₀ p.1 (qnNextPoint f p.1 p.2))
  have hW_pref_eq : ∀ U,
      W_pref ((Finset.range s).restrict U) = srkWeight f L μ M x₀ G₀ U (s + 1) := by
    intro U; dsimp only [W_pref, srkWeight]; congr 2
    rw [← Finset.sum_attach (Finset.range (s + 1))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hpref_eq j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)) U,
      ← randSRkIter_def, ← randSRkEst_def, ← randSRkIter_succ]
  have hmeas_Wpref : Measurable W_pref :=
    Real.continuous_exp.measurable.comp ((Finset.measurable_sum _ fun j _ ↦ by
      have hp := hmeas_pref j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))
      exact measurable_srkStepCost_comp hgrad hhess k L μ M x₀ hp.fst
        (measurable_qnNextPoint_comp hgrad hp.fst hp.snd)).neg)
  let Φ : (Finset.range s → Matrix (Fin d) (Fin k) ℝ) × Matrix (Fin d) (Fin k) ℝ → ℝ :=
    fun wu ↦
      let p := prefState s le_rfl wu.1; let x' := qnNextPoint f p.1 p.2
      W_pref wu.1 * ((d : ℝ) * condNumber L μ *
        (srkMeasure (hessianMatrix f x') (srkUpdate (qnScaledEst f M p.1 p.2)
          (hessianMatrix f x') wu.2) / (hessianMatrix f x').trace))
  have hΦ_eq : ∀ U, Φ ((Finset.range s).restrict U, U s) =
      srkWeight f L μ M x₀ G₀ U (s + 1) * srkDelta f L μ M x₀ G₀ U (s + 1) := fun U ↦ by
    dsimp only [Φ, srkDelta]
    rw [hW_pref_eq U, hpref_eq s le_rfl U, randSRkIter_succ, randSRkEst_succ,
      randSRkIter_def, randSRkEst_def]
  have hmeas_Φ : Measurable Φ := by
    have fstM : Measurable (Prod.fst :
        (Finset.range s → Matrix (Fin d) (Fin k) ℝ) × Matrix (Fin d) (Fin k) ℝ →
          Finset.range s → Matrix (Fin d) (Fin k) ℝ) := measurable_fst
    have hp := (hmeas_pref s le_rfl).comp fstM
    have hx' := measurable_qnNextPoint_comp hgrad hp.fst hp.snd
    have hH' := hhess.measurable.comp hx'
    have hupd := measurable_srkUpdate
      (measurable_qnScaledEst_comp (M := M) hgrad hhess hp.fst hp.snd) hH' measurable_snd
      fun wu ↦ by
        dsimp only [Function.comp_apply, prefState]; rw [qnScaledEst_def]
        exact ((isHermitian_randSRkStatePrefix_snd (M := M) hH_herm hG₀_herm s _).smul
          (IsSelfAdjoint.all _)).sub (hH_herm _)
    exact (hmeas_Wpref.comp fstM).mul
      (measurable_const.mul (measurable_srkMeasure_div_trace hH' hupd))
  have hΦ_bdd : ∀ wu, |Φ wu| ≤ (d : ℝ) * condNumber L μ * (3 * η₀ / 2 - 1) := fun ⟨w, u⟩ ↦ by
    let Uwu : ℕ → Matrix (Fin d) (Fin k) ℝ := fun i ↦
      if hi : i < s then w ⟨i, Finset.mem_range.mpr hi⟩ else u
    have hres : (Finset.range s).restrict Uwu = w := by
      funext ⟨i, hi⟩; simp only [Finset.restrict, Uwu, Finset.mem_range.mp hi, dite_true]
    have heq : Φ (w, u) =
        srkWeight f L μ M x₀ G₀ Uwu (s + 1) * srkDelta f L μ M x₀ G₀ Uwu (s + 1) := by
      rw [← hres, ← (by simp [Uwu] : Uwu s = u), hΦ_eq Uwu]
    have hW := srkWeight_bounds hL hμ hSC hk_pos hk_lt (x₀ := x₀) (G₀ := G₀) Uwu (s + 1)
    have hb := randSRk_one_step_bounds h2f hL hμ hSC hη₀ hinit hG₀_lo hG₀_hi Uwu (s + 1)
    dsimp only at hb; rw [heq, abs_of_nonneg (mul_nonneg hW.1 hb.2.2.1)]
    exact (mul_le_mul_of_nonneg_right hW.2 hb.2.2.1).trans (by simpa using hb.2.2.2.1)
  have hfub : ∫ U, srkWeight f L μ M x₀ G₀ U (s + 1) * srkDelta f L μ M x₀ G₀ U (s + 1)
        ∂(stdGaussianSeqMeasure d k) =
      ∫ U, (∫ u, Φ ((Finset.range s).restrict U, u) ∂(stdGaussianMatrix d k))
        ∂(stdGaussianSeqMeasure d k) := by
    simp_rw [← hΦ_eq]; rw [stdGaussianSeqMeasure_def]
    exact integral_restrict_eval_infinitePi (stdGaussianMatrix d k) s hmeas_Φ hΦ_bdd
  have hinner_le : ∀ U, ∫ u, Φ ((Finset.range s).restrict U, u) ∂(stdGaussianMatrix d k) ≤
      srkWeight f L μ M x₀ G₀ U (s + 1) *
        ((1 - (k : ℝ) / (d : ℝ)) * Real.exp (2 * (M * localNorm f (randSRkIter f M x₀ G₀ U s)
          (randSRkIter f M x₀ G₀ U (s + 1) - randSRkIter f M x₀ G₀ U s))) *
          srkTheta f L μ M x₀ G₀ U s) := fun U ↦ by
    let x' := randSRkIter f M x₀ G₀ U (s + 1)
    let G' := qnScaledEst f M (randSRkIter f M x₀ G₀ U s) (randSRkEst f M x₀ G₀ U s)
    let H' := hessianMatrix f x'
    have hH'_tr_pos := hessianMatrix_trace_pos hd_pos hf hμ (h2f x')
    rw [show (fun u ↦ Φ ((Finset.range s).restrict U, u)) = fun u ↦
        (srkWeight f L μ M x₀ G₀ U (s + 1) * ((d : ℝ) * condNumber L μ / H'.trace)) *
          srkMeasure H' (srkUpdate G' H' u) from funext fun u ↦ by
      dsimp only [Φ]
      rw [hW_pref_eq U, hpref_eq s le_rfl U, ← randSRkIter_def, ← randSRkEst_def,
        ← randSRkIter_succ]; ring, integral_const_mul]
    obtain ⟨hH'_le, hresc_δ⟩ :=
      srk_rescaled_delta_le h2f hL hμ hSC hd_pos hη₀ hinit hG₀_lo hG₀_hi U s
    have hWnn := (srkWeight_bounds hL hμ hSC hk_pos hk_lt (x₀ := x₀) (G₀ := G₀) U (s + 1)).1
    calc srkWeight f L μ M x₀ G₀ U (s + 1) * ((d : ℝ) * condNumber L μ / H'.trace) *
          ∫ u, srkMeasure H' (srkUpdate G' H' u) ∂(stdGaussianMatrix d k)
        ≤ srkWeight f L μ M x₀ G₀ U (s + 1) * ((d : ℝ) * condNumber L μ / H'.trace) *
            ((1 - (k : ℝ) / (d : ℝ)) * srkMeasure H' G') :=
          mul_le_mul_of_nonneg_left (integral_srkMeasure_srkUpdate_le hH'_le hk_lt.le)
            (by positivity)
      _ = srkWeight f L μ M x₀ G₀ U (s + 1) * ((1 - (k : ℝ) / (d : ℝ)) *
            ((d : ℝ) * condNumber L μ * (srkMeasure H' G' / H'.trace))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hresc_δ hq_pos.le) hWnn
      _ = _ := by ring
  have hint_slice : Integrable
      (fun U ↦ ∫ u, Φ ((Finset.range s).restrict U, u) ∂(stdGaussianMatrix d k))
      (stdGaussianSeqMeasure d k) := by
    have hm_res : Measurable ((Finset.range s).restrict : (ℕ → Matrix (Fin d) (Fin k) ℝ) → _) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    refine (integrable_const ((d : ℝ) * condNumber L μ * (3 * η₀ / 2 - 1))).mono'
      (hmeas_Φ.stronglyMeasurable.integral_prod_right'.measurable.comp hm_res).aestronglyMeasurable
      (ae_of_all _ fun U ↦ (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _) (ae_of_all _ fun u ↦ by
          simpa [Real.norm_eq_abs] using hΦ_bdd ((Finset.range s).restrict U, u))).trans_eq
        (by simp)))
  obtain ⟨hWδ1, hWL1, _⟩ :=
    integrable_srkWeight_parts h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi (s + 1)
  obtain ⟨_, _, hWθ0⟩ :=
    integrable_srkWeight_parts h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi s
  have heq : (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
        srkWeight f L μ M x₀ G₀ U (s + 1) * srkTheta f L μ M x₀ G₀ U (s + 1)) =
      fun U ↦ srkWeight f L μ M x₀ G₀ U (s + 1) * srkDelta f L μ M x₀ G₀ U (s + 1) +
        srkWeight f L μ M x₀ G₀ U (s + 1) * (2 * (d : ℝ) * condNumber L μ *
          (M * newtonDecrement f (randSRkIter f M x₀ G₀ U (s + 1)))) := funext fun _ ↦ mul_add _ _ _
  calc ∫ U, srkWeight f L μ M x₀ G₀ U (s + 1) * srkTheta f L μ M x₀ G₀ U (s + 1)
        ∂(stdGaussianSeqMeasure d k)
      = ∫ U, ((∫ u, Φ ((Finset.range s).restrict U, u) ∂(stdGaussianMatrix d k)) +
          srkWeight f L μ M x₀ G₀ U (s + 1) * (2 * (d : ℝ) * condNumber L μ *
            (M * newtonDecrement f (randSRkIter f M x₀ G₀ U (s + 1)))))
          ∂(stdGaussianSeqMeasure d k) := by
        rw [heq, integral_add hWδ1 hWL1, hfub, ← integral_add hint_slice hWL1]
    _ ≤ ∫ U, (1 - (k : ℝ) / (d : ℝ)) * (srkWeight f L μ M x₀ G₀ U s * srkTheta f L μ M x₀ G₀ U s)
          ∂(stdGaussianSeqMeasure d k) :=
        integral_mono (hint_slice.add hWL1) (hWθ0.const_mul _) fun U ↦
          srkWeight_succ_step h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi U s (hinner_le U)
    _ = (1 - (k : ℝ) / (d : ℝ)) * ∫ U, srkWeight f L μ M x₀ G₀ U s * srkTheta f L μ M x₀ G₀ U s
          ∂(stdGaussianSeqMeasure d k) := integral_const_mul _ _

private lemma newtonDecrement_succ_le_of_weight {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L μ M η₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 2) * (((d - k : ℕ) : ℝ) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    newtonDecrement f (randSRkIter f M x₀ G₀ U (t + 1)) ≤
      ((1 + M * newtonDecrement f x₀ / 2) * Real.exp (srkExponentSup f k L μ M η₀ x₀)) *
        (srkWeight f L μ M x₀ G₀ U t * srkTheta f L μ M x₀ G₀ U t) *
        newtonDecrement f (randSRkIter f M x₀ G₀ U t) := by
  have hlin_init := init_superlinear_implies_linear hL hμ hk_pos hk_lt hη₀ hinit
  have hL0_nn : 0 ≤ M * newtonDecrement f x₀ := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  obtain ⟨_, hE_sum⟩ := pathwise_exponent_bounds h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi
  obtain ⟨hθ_nn, hstep⟩ :=
    srk_succ_le_theta h2f hL hμ hSC hk_pos hk_lt hη₀ hlin_init hG₀_lo hG₀_hi U t
  have hθ_le : srkTheta f L μ M x₀ G₀ U t ≤ Real.exp (srkExponentSup f k L μ M η₀ x₀) *
      (srkWeight f L μ M x₀ G₀ U t * srkTheta f L μ M x₀ G₀ U t) := by
    calc srkTheta f L μ M x₀ G₀ U t
        = (Real.exp (srkExponentSup f k L μ M η₀ x₀) *
            Real.exp (-(srkExponentSup f k L μ M η₀ x₀))) * srkTheta f L μ M x₀ G₀ U t := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ (Real.exp (srkExponentSup f k L μ M η₀ x₀) * srkWeight f L μ M x₀ G₀ U t) *
            srkTheta f L μ M x₀ G₀ U t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (neg_le_neg (hE_sum U t))) (Real.exp_nonneg _)) hθ_nn
      _ = _ := by ring
  exact hstep.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_le (by linarith))
    (newtonDecrement_nonneg f _)).trans_eq (by ring))

/-- **Expected one-step Newton decrement ratio decay for randomized `SR-k` (Theorem 4.3).**
Under `0 < k < d`, `1 ≤ η₀`,
`M * λ(x₀) ≤ (ln 2 / 2) * ((d - k) / (η₀ * d^2 * ϰ))`, and `∇²f(x₀) ≤ G₀ ≤ η₀ • ∇²f(x₀)`,
for every `t : ℕ`:
`∫ U, λ(x_{t+1}) / λ(x_t) ∂(stdGaussianSeqMeasure d k) ≤ 2 * d * ϰ * η₀ * (1 - k / d) ^ t`. -/
theorem integral_div_newtonDecrement_randSRkIter_le {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 2) * (((d - k : ℕ) : ℝ) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (t : ℕ) :
    ∫ U, newtonDecrement f (randSRkIter f M x₀ G₀ U (t + 1)) /
        newtonDecrement f (randSRkIter f M x₀ G₀ U t) ∂(stdGaussianSeqMeasure d k) ≤
      2 * (d : ℝ) * condNumber L μ * η₀ * (1 - (k : ℝ) / (d : ℝ)) ^ t := by
  have hq_pos : 0 < 1 - (k : ℝ) / (d : ℝ) := by
    rw [sub_pos, div_lt_one (Nat.cast_pos.mpr (lt_of_lt_of_le hk_pos hk_lt.le))]
    exact Nat.cast_lt.mpr hk_lt
  have hlin_init := init_superlinear_implies_linear hL hμ hk_pos hk_lt hη₀ hinit
  let L0 := M * newtonDecrement f x₀; let q := 1 - (k : ℝ) / (d : ℝ)
  have hWθ_ind : ∫ U, srkWeight f L μ M x₀ G₀ U t * srkTheta f L μ M x₀ G₀ U t
        ∂(stdGaussianSeqMeasure d k) ≤
      q ^ t * ((η₀ - 1) * (d : ℝ) * condNumber L μ + 2 * (d : ℝ) * condNumber L μ * L0) := by
    induction t with
    | zero =>
      have hW0 : ∀ U : ℕ → Matrix (Fin d) (Fin k) ℝ, srkWeight f L μ M x₀ G₀ U 0 = 1 :=
        fun _ ↦ by simp [srkWeight]
      obtain ⟨_, _, hWθ0⟩ :=
        integrable_srkWeight_parts h2f hL hμ hSC hk_pos hk_lt hη₀ hlin_init hG₀_lo hG₀_hi 0
      have hconst : ∫ _ : ℕ → Matrix (Fin d) (Fin k) ℝ,
          ((η₀ - 1) * (d : ℝ) * condNumber L μ + 2 * (d : ℝ) * condNumber L μ * L0)
            ∂(stdGaussianSeqMeasure d k) =
          (η₀ - 1) * (d : ℝ) * condNumber L μ + 2 * (d : ℝ) * condNumber L μ * L0 := by
        simp [measureReal_def]
      simpa only [pow_zero, one_mul, hW0] using
        (integral_mono (by simpa [hW0] using hWθ0) (integrable_const _)
          (srkTheta_zero_le h2f hL hμ hη₀ hG₀_hi)).trans_eq hconst
    | succ s ih =>
      exact (srk_martingale_step h2f hL hμ hSC hk_pos hk_lt hη₀ hlin_init hG₀_lo hG₀_hi s).trans
        ((mul_le_mul_of_nonneg_left ih hq_pos.le).trans_eq (by rw [pow_succ']; ring))
  obtain ⟨hE_alg, _⟩ := pathwise_exponent_bounds h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi
  obtain ⟨_, _, hWθt⟩ :=
    integrable_srkWeight_parts h2f hL hμ hSC hk_pos hk_lt hη₀ hlin_init hG₀_lo hG₀_hi t
  have hL0_nn : 0 ≤ L0 := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  have hdiv_pt : ∀ U : ℕ → Matrix (Fin d) (Fin k) ℝ,
      newtonDecrement f (randSRkIter f M x₀ G₀ U (t + 1)) /
        newtonDecrement f (randSRkIter f M x₀ G₀ U t) ≤
        ((1 + L0 / 2) * Real.exp (srkExponentSup f k L μ M η₀ x₀)) *
          (srkWeight f L μ M x₀ G₀ U t * srkTheta f L μ M x₀ G₀ U t) := fun U ↦ by
    rcases (newtonDecrement_nonneg f (randSRkIter f M x₀ G₀ U t)).eq_or_lt with h0 | hpos
    · have hW := srkWeight_bounds hL hμ hSC hk_pos hk_lt (x₀ := x₀) (G₀ := G₀) U t
      have hθ := (srk_succ_le_theta h2f hL hμ hSC hk_pos hk_lt hη₀ hlin_init hG₀_lo hG₀_hi U t).1
      rw [← h0, div_zero]; exact mul_nonneg (by positivity) (mul_nonneg hW.1 hθ)
    · rw [div_le_iff₀ hpos]
      exact newtonDecrement_succ_le_of_weight h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi U t
  calc ∫ U, newtonDecrement f (randSRkIter f M x₀ G₀ U (t + 1)) /
        newtonDecrement f (randSRkIter f M x₀ G₀ U t) ∂(stdGaussianSeqMeasure d k)
      ≤ ((1 + L0 / 2) * Real.exp (srkExponentSup f k L μ M η₀ x₀)) *
          ∫ U, srkWeight f L μ M x₀ G₀ U t * srkTheta f L μ M x₀ G₀ U t
            ∂(stdGaussianSeqMeasure d k) :=
        (integral_mono (integrable_div_newtonDecrement_randSRkIter h2f hL hμ hSC hη₀ hlin_init
          hG₀_lo hG₀_hi t) (hWθt.const_mul _) hdiv_pt).trans_eq (integral_const_mul _ _)
    _ ≤ ((1 + L0 / 2) * Real.exp (srkExponentSup f k L μ M η₀ x₀) *
          ((η₀ - 1) * (d : ℝ) * condNumber L μ + 2 * (d : ℝ) * condNumber L μ * L0)) * q ^ t :=
        (mul_le_mul_of_nonneg_left hWθ_ind (by positivity)).trans_eq (by ring)
    _ ≤ 2 * (d : ℝ) * condNumber L μ * η₀ * q ^ t :=
        mul_le_mul_of_nonneg_right hE_alg (pow_nonneg hq_pos.le t)

/-- **Deterministic one-step Newton decrement decay for greedy `SR-k` (Theorem 4.3).** Under `0
< k < d`, `1 ≤ η₀`,
`M * λ(x₀) ≤ (ln 2 / 2) * ((d - k) / (η₀ * d^2 * ϰ))`, and `∇²f(x₀) ≤ G₀ ≤ η₀ • ∇²f(x₀)`,
for every `t : ℕ`:
`λ(x_{t+1}) ≤ 2 * d * ϰ * η₀ * (1 - k / d) ^ t * λ(x_t)`. -/
theorem newtonDecrement_greedySRkIter_succ_le {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 2) * (((d - k : ℕ) : ℝ) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (t : ℕ) :
    newtonDecrement f (greedySRkIter f M k x₀ G₀ (t + 1)) ≤
      2 * (d : ℝ) * condNumber L μ * η₀ * (1 - (k : ℝ) / (d : ℝ)) ^ t *
        newtonDecrement f (greedySRkIter f M k x₀ G₀ t) := by
  have hd_pos : 0 < d := lt_of_lt_of_le hk_pos hk_lt.le
  have hϰ_nn : 0 ≤ condNumber L μ := by rw [condNumber_def]; exact div_nonneg hL.nonneg hμ.pos.le
  have hq_pos : 0 < 1 - (k : ℝ) / (d : ℝ) := by
    rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hd_pos)]; exact Nat.cast_lt.mpr hk_lt
  have hlin_init := init_superlinear_implies_linear hL hμ hk_pos hk_lt hη₀ hinit
  let U := greedyDirSeq f M k x₀ G₀; let L0 := M * newtonDecrement f x₀
  let q := 1 - (k : ℝ) / (d : ℝ)
  have hWθ_ind : srkWeight f L μ M x₀ G₀ U t * srkTheta f L μ M x₀ G₀ U t ≤
      q ^ t * ((η₀ - 1) * (d : ℝ) * condNumber L μ + 2 * (d : ℝ) * condNumber L μ * L0) := by
    induction t with
    | zero => simpa [srkWeight] using srkTheta_zero_le h2f hL hμ hη₀ hG₀_hi U
    | succ s ih =>
      let x' := randSRkIter f M x₀ G₀ U (s + 1)
      let G' := qnScaledEst f M (randSRkIter f M x₀ G₀ U s) (randSRkEst f M x₀ G₀ U s)
      let H' := hessianMatrix f x'
      have hH'_tr_pos := hessianMatrix_trace_pos hd_pos hL.differentiable hμ (h2f x')
      obtain ⟨hH'_le, hresc_δ⟩ :=
        srk_rescaled_delta_le h2f hL hμ hSC hd_pos hη₀ hlin_init hG₀_lo hG₀_hi U s
      have hG_succ : randSRkEst f M x₀ G₀ U (s + 1) =
          srkUpdate G' H' (greedyCoordMatrix k (G' - H')) := by
        rw [← greedySRkEst_eq_randSRkEst, greedySRkEst_succ]
        simp only [x', G', H', U, greedySRkIter_eq_randSRkIter, greedySRkEst_eq_randSRkEst,
          randSRkIter_succ]
      have hδ_next : srkWeight f L μ M x₀ G₀ U (s + 1) * srkDelta f L μ M x₀ G₀ U (s + 1) ≤
          srkWeight f L μ M x₀ G₀ U (s + 1) *
            (q * Real.exp (2 * (M * localNorm f (randSRkIter f M x₀ G₀ U s)
              (randSRkIter f M x₀ G₀ U (s + 1) - randSRkIter f M x₀ G₀ U s))) *
              srkTheta f L μ M x₀ G₀ U s) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        dsimp only [srkDelta]; rw [hG_succ]
        calc (d : ℝ) * condNumber L μ *
              (srkMeasure H' (srkUpdate G' H' (greedyCoordMatrix k (G' - H'))) / H'.trace)
            ≤ q * ((d : ℝ) * condNumber L μ * (srkMeasure H' G' / H'.trace)) :=
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (srkMeasure_srkUpdate_greedyCoordMatrix_le hH'_le hk_lt.le) hH'_tr_pos.le)
                (by positivity)).trans_eq (by ring)
          _ ≤ _ := mul_le_mul_of_nonneg_left hresc_δ hq_pos.le
          _ = _ := by ring
      have hstep :=
        srkWeight_succ_step h2f hL hμ hSC hk_pos hk_lt hη₀ hlin_init hG₀_lo hG₀_hi U s hδ_next
      have heq : srkWeight f L μ M x₀ G₀ U (s + 1) * srkTheta f L μ M x₀ G₀ U (s + 1) =
          srkWeight f L μ M x₀ G₀ U (s + 1) * srkDelta f L μ M x₀ G₀ U (s + 1) +
            srkWeight f L μ M x₀ G₀ U (s + 1) * (2 * (d : ℝ) * condNumber L μ *
              (M * newtonDecrement f (randSRkIter f M x₀ G₀ U (s + 1)))) := mul_add _ _ _
      exact (heq ▸ hstep.trans (mul_le_mul_of_nonneg_left ih hq_pos.le)).trans_eq
        (by rw [pow_succ']; ring)
  obtain ⟨hE_alg, _⟩ := pathwise_exponent_bounds h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi
  have hL0_nn : 0 ≤ L0 := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
  have hpt :=
    newtonDecrement_succ_le_of_weight h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi U t
  rw [greedySRkIter_eq_randSRkIter, greedySRkIter_eq_randSRkIter]
  have hfac_le : (1 + L0 / 2) * Real.exp (srkExponentSup f k L μ M η₀ x₀) *
      (srkWeight f L μ M x₀ G₀ U t * srkTheta f L μ M x₀ G₀ U t) ≤
      2 * (d : ℝ) * condNumber L μ * η₀ * q ^ t :=
    ((mul_le_mul_of_nonneg_left hWθ_ind (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hE_alg (pow_nonneg hq_pos.le t))
  exact hpt.trans (mul_le_mul_of_nonneg_right hfac_le (newtonDecrement_nonneg f _))

/-- **Deterministic one-step Newton decrement ratio decay for greedy `SR-k` (Theorem 4.3).** -/
theorem div_newtonDecrement_greedySRkIter_le {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 2) * (((d - k : ℕ) : ℝ) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (t : ℕ) :
    newtonDecrement f (greedySRkIter f M k x₀ G₀ (t + 1)) /
        newtonDecrement f (greedySRkIter f M k x₀ G₀ t) ≤
      2 * (d : ℝ) * condNumber L μ * η₀ * (1 - (k : ℝ) / (d : ℝ)) ^ t := by
  have hd_pos : 0 < d := lt_of_lt_of_le hk_pos hk_lt.le
  have hϰ_ge : 1 ≤ condNumber L μ := (one_le_condNumber hd_pos hL hμ).2
  have hq_nn : 0 ≤ 1 - (k : ℝ) / (d : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hd_pos)]; exact Nat.cast_le.mpr hk_lt.le
  rcases (newtonDecrement_nonneg f (greedySRkIter f M k x₀ G₀ t)).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; positivity
  · rw [div_le_iff₀ hpos]
    exact newtonDecrement_greedySRkIter_succ_le h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi t

/-! ### 3. Two-Stage Superlinear Convergence (Theorem 4.3(a) and 4.3(b)) -/

private lemma exists_threshold_mul_pow_le_half_clean {q C num den : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C) (h2C_ge : 1 ≤ 2 * C)
    (h2C : 2 * C = num) (h1mq : 1 - q = den) :
    ∃ t₀ : ℕ, C * q ^ t₀ ≤ 1 / 2 ∧ (t₀ : ℝ) ≤ (1 / den) * Real.log num + 1 := by
  obtain ⟨t₀, ht₀_half, ht₀_le⟩ := exists_threshold_mul_pow_le_half hq hC
  refine ⟨t₀, ht₀_half, ?_⟩
  rw [max_eq_right (div_nonneg (Real.log_nonneg h2C_ge) (sub_pos.mpr hq.2).le), h2C, h1mq,
    div_eq_mul_one_div, mul_comm] at ht₀_le
  exact ht₀_le

/-- **High-probability two-stage superlinear convergence for randomized `SR-k` (Theorem 4.3(a),
`ENNReal` measure form).** For any failure probability `δ ∈ Set.Ioo (0 : ℝ) 1`,
there exists a transition index `t₀ : ℕ` with
`(t₀ : ℝ) ≤ ((d + k) / k) * Real.log (4 * d ^ 3 * condNumber L μ * η₀ / (k ^ 2 * δ)) + 1`
such that with `stdGaussianSeqMeasure d k`-probability at least `ENNReal.ofReal (1 - δ)`,
for all `t : ℕ`,
`λ(x_{t₀ + t}) ≤
  (1 - k / (d + k)) ^ (t * (t - 1) / 2) * (1 / 2) ^ t * (1 - 1 / (2 * η₀)) ^ t₀ * λ(x₀)`. -/
theorem prob_two_stage_randSRkIter {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ δ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 2) * (((d - k : ℕ) : ℝ) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t₀ : ℕ,
      (t₀ : ℝ) ≤ ((d : ℝ) + (k : ℝ)) / (k : ℝ) *
        Real.log (4 * (d : ℝ) ^ 3 * condNumber L μ * η₀ / ((k : ℝ) ^ 2 * δ)) + 1 ∧
      ENNReal.ofReal (1 - δ) ≤ stdGaussianSeqMeasure d k
        {U | ∀ t : ℕ,
          newtonDecrement f (randSRkIter f M x₀ G₀ U (t₀ + t)) ≤
            (1 - (k : ℝ) / ((d : ℝ) + (k : ℝ))) ^ (t * (t - 1) / 2) *
              (1 / 2) ^ t * (1 - 1 / (2 * η₀)) ^ t₀ * newtonDecrement f x₀} := by
  have hd_pos : 0 < d := lt_of_lt_of_le hk_pos hk_lt.le
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hϰ_ge : 1 ≤ condNumber L μ := (one_le_condNumber hd_pos hL hμ).2
  have hlin_init := init_superlinear_implies_linear hL hμ hk_pos hk_lt hη₀ hinit
  let a : ℝ := 2 * (d : ℝ) * condNumber L μ * η₀; let α : ℝ := (d : ℝ) / (k : ℝ)
  let q_r : ℝ := 1 - (k : ℝ) / ((d : ℝ) + (k : ℝ)); let C : ℝ := a * α ^ 2 / δ
  have hα : 1 < α := (one_lt_div hk_real_pos).mpr (Nat.cast_lt.mpr hk_lt)
  have hqr_Ioo : q_r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [q_r]; rw [sub_pos, div_lt_one (by linarith)]; linarith,
     by dsimp [q_r]; rw [sub_lt_self_iff]; positivity⟩
  have h2C_ge : 1 ≤ 2 * C := by
    have ha_ge : 2 ≤ a := by
      have := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hd_pos) hϰ_ge) hη₀
      dsimp [a]; linarith
    have hnum : 1 ≤ 2 * (a * α ^ 2) := by nlinarith [hα.le]
    dsimp [C]; rw [← mul_div_assoc, one_le_div hδ.1]; linarith [hδ.2]
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hC_pos : 0 < C := by dsimp [C]; have := hδ.1; positivity
  obtain ⟨t₀, ht₀_half, ht₀_le⟩ := exists_threshold_mul_pow_le_half_clean hqr_Ioo hC_pos h2C_ge
    (show 2 * C = 4 * (d : ℝ) ^ 3 * condNumber L μ * η₀ / ((k : ℝ) ^ 2 * δ) by
      dsimp [C, a, α]; field_simp [hk_real_pos.ne', hδ.1.ne']; ring)
    (show 1 - q_r = (k : ℝ) / ((d : ℝ) + (k : ℝ)) by dsimp [q_r]; ring)
  rw [one_div_div] at ht₀_le
  have h1α_eq : 1 - 1 / α = 1 - (k : ℝ) / (d : ℝ) := by
    dsimp [α]; field_simp [hk_real_pos.ne', hd_real_pos.ne']
  have hqr_eq : 1 - 1 / (1 + α) = q_r := by
    dsimp [α, q_r]; field_simp [hk_real_pos.ne', (by linarith : (d : ℝ) + (k : ℝ) ≠ 0)]; ring
  have hprob := prob_forall_le_of_integral_geometric (μ := stdGaussianSeqMeasure d k)
    (X := fun t U ↦ newtonDecrement f (randSRkIter f M x₀ G₀ U (t + 1)) /
      newtonDecrement f (randSRkIter f M x₀ G₀ U t))
    (fun t ↦ integrable_div_newtonDecrement_randSRkIter h2f hL hμ hSC hη₀ hlin_init hG₀_lo hG₀_hi t)
    (fun _ ↦ ae_of_all _ fun _ ↦
      div_nonneg (newtonDecrement_nonneg f _) (newtonDecrement_nonneg f _))
    ha_pos.le hα hδ
    (fun t ↦ h1α_eq ▸ integral_div_newtonDecrement_randSRkIter_le h2f hL hμ hSC hk_pos hk_lt hη₀
      hinit hG₀_lo hG₀_hi t)
  refine ⟨t₀, ht₀_le, hprob.trans (measure_mono fun U hU t ↦ ?_)⟩
  have hratio : ∀ s, newtonDecrement f (randSRkIter f M x₀ G₀ U (s + 1)) ≤
      C * q_r ^ s * newtonDecrement f (randSRkIter f M x₀ G₀ U s) := fun s ↦ by
    rcases (newtonDecrement_nonneg f (randSRkIter f M x₀ G₀ U s)).eq_or_lt with h0 | hpos
    · have h1 := (randSRk_one_step_bounds h2f hL hμ hSC hη₀ hlin_init hG₀_lo hG₀_hi U s).2.2.2.2.2
      rw [← h0, mul_zero] at h1 ⊢; exact h1
    · rw [← div_le_iff₀ hpos]; simpa only [C, hqr_eq] using hU s
  simpa only [randSRkIter_zero] using le_pow_choose_two_of_ratio_bound
    (fun _ ↦ newtonDecrement_nonneg f _) hqr_Ioo.1.le (fun s ↦ by
      simpa only [randSRkIter_zero] using
        (randSRk_linear_convergence h2f hL hμ hSC hη₀ hlin_init hG₀_lo hG₀_hi U s).2.2)
    hratio ht₀_half t

/-- **High-probability two-stage superlinear convergence for randomized `SR-k` (Theorem 4.3(a),
real-valued `Measure.real` form).** -/
theorem measureReal_two_stage_randSRkIter {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ δ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 2) * (((d - k : ℕ) : ℝ) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t₀ : ℕ,
      (t₀ : ℝ) ≤ ((d : ℝ) + (k : ℝ)) / (k : ℝ) *
        Real.log (4 * (d : ℝ) ^ 3 * condNumber L μ * η₀ / ((k : ℝ) ^ 2 * δ)) + 1 ∧
      1 - δ ≤ (stdGaussianSeqMeasure d k).real
        {U | ∀ t : ℕ,
          newtonDecrement f (randSRkIter f M x₀ G₀ U (t₀ + t)) ≤
            (1 - (k : ℝ) / ((d : ℝ) + (k : ℝ))) ^ (t * (t - 1) / 2) *
              (1 / 2) ^ t * (1 - 1 / (2 * η₀)) ^ t₀ * newtonDecrement f x₀} := by
  obtain ⟨t₀, ht₀_bd, hprob⟩ :=
    prob_two_stage_randSRkIter h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi hδ
  refine ⟨t₀, ht₀_bd, ?_⟩
  rw [Measure.real, ← ENNReal.toReal_ofReal (r := 1 - δ) (by linarith [hδ.2])]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hprob

/-- **Deterministic two-stage superlinear convergence for greedy `SR-k` (Theorem 4.3(b)).**
There exists a transition index `t₀ : ℕ` with
`(t₀ : ℝ) ≤ (d / k) * Real.log (4 * d * condNumber L μ * η₀) + 1` such that for all `t : ℕ`,
`λ(x_{t₀ + t}) ≤
  (1 - k / d) ^ (t * (t - 1) / 2) * (1 / 2) ^ t * (1 - 1 / (2 * η₀)) ^ t₀ * λ(x₀)`. -/
theorem two_stage_greedySRkIter {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_pos : 0 < k) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 2) * (((d - k : ℕ) : ℝ) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) :
    ∃ t₀ : ℕ,
      (t₀ : ℝ) ≤ (d : ℝ) / (k : ℝ) * Real.log (4 * (d : ℝ) * condNumber L μ * η₀) + 1 ∧
      ∀ t : ℕ,
        newtonDecrement f (greedySRkIter f M k x₀ G₀ (t₀ + t)) ≤
          (1 - (k : ℝ) / (d : ℝ)) ^ (t * (t - 1) / 2) *
            (1 / 2) ^ t * (1 - 1 / (2 * η₀)) ^ t₀ * newtonDecrement f x₀ := by
  have hd_pos : 0 < d := lt_of_lt_of_le hk_pos hk_lt.le
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hϰ_ge : 1 ≤ condNumber L μ := (one_le_condNumber hd_pos hL hμ).2
  have hlin_init := init_superlinear_implies_linear hL hμ hk_pos hk_lt hη₀ hinit
  let q : ℝ := 1 - (k : ℝ) / (d : ℝ)
  let C : ℝ := 2 * (d : ℝ) * condNumber L μ * η₀
  have hq_Ioo : q ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [q]; rw [sub_pos, div_lt_one hd_real_pos]; exact Nat.cast_lt.mpr hk_lt,
     by dsimp [q]; rw [sub_lt_self_iff]; positivity⟩
  have h2C_ge : 1 ≤ 2 * C := by
    have := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hd_pos) hϰ_ge) hη₀
    dsimp [C]; linarith
  have hC_pos : 0 < C := by dsimp [C]; positivity
  obtain ⟨t₀, ht₀_half, ht₀_le⟩ := exists_threshold_mul_pow_le_half_clean hq_Ioo hC_pos h2C_ge
    (show 2 * C = 4 * (d : ℝ) * condNumber L μ * η₀ by dsimp [C]; ring)
    (show 1 - q = (k : ℝ) / (d : ℝ) by dsimp [q]; ring)
  rw [one_div_div] at ht₀_le
  refine ⟨t₀, ht₀_le, fun t ↦ ?_⟩
  simpa only [greedySRkIter_zero] using le_pow_choose_two_of_ratio_bound
    (fun _ ↦ newtonDecrement_nonneg f _) hq_Ioo.1.le (fun s ↦ by
      simpa only [greedySRkIter_zero] using
        (greedySRk_linear_convergence h2f hL hμ hSC hη₀ hlin_init hG₀_lo hG₀_hi s).2.2)
    (newtonDecrement_greedySRkIter_succ_le h2f hL hμ hSC hk_pos hk_lt hη₀ hinit hG₀_lo hG₀_hi)
    ht₀_half t

end Papers.arxiv_2303_16188
