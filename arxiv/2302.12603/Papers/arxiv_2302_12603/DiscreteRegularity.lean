module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragičević, Xiao Tang,
   "Parameterized shadowing for nonautonomous dynamics", arXiv:2302.12603,
   https://arxiv.org/abs/2302.12603, DOI: https://doi.org/10.1016/j.jmaa.2023.127584. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12603.DiscreteShadowing
public import Papers.arxiv_2302_12603.ResidualJets

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Discrete-Time Parameterized Shadowing Regularity ($C^k$) and Hyers–Ulam Stability

This module formalizes $C^k$ parameter dependence of discrete-time shadowed trajectories
$x^\lambda_n = y^\lambda_n + z^\lambda_n$ for nonautonomous semilinear difference equations
$x_{n+1} = A_n x_n + f_\lambda(n, x_n)$ on arbitrary real Banach spaces without hyperbolicity,
together with discrete parameterized $C^k$ Hyers–Ulam stability under exponential dichotomy and an
infinite-dimensional Banach-space witness on $\mathbb{N} \to_b \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2302_12603.contDiffOn_discreteFixedPoint_of_contracting`: $C^k$ fixed-point
  regularity for $\hat{\mathcal{T}}_\lambda$ on $\mathbb{Z} \to_b X$.
- `Papers.arxiv_2302_12603.discreteGreenMultilinear`,
  `Papers.arxiv_2302_12603.contDiffOn_uncurry_discreteShadowingOp`: multilinear Green-series lift
  and joint $C^k$ regularity of `discreteShadowingOp`.
- `Papers.arxiv_2302_12603.isPartialContDiffOnSnd_discreteShadowingOp`,
  `Papers.arxiv_2302_12603.iteratedFDeriv_discreteShadowingOp_snd_apply`,
  `Papers.arxiv_2302_12603.isPartialContDiffOnFst_discreteShadowingOp`,
  `Papers.arxiv_2302_12603.iteratedFDeriv_discreteShadowingOp_fst_apply`: partial $C^k$
  regularity and explicit Green-series formulas for derivatives of $\hat{\mathcal{T}}_\lambda$.
- `Papers.arxiv_2302_12603.contDiffOn_discreteShadowingFixedPoint`,
  `Papers.arxiv_2302_12603.contDiffOn_discreteShadowedSol`,
  `Papers.arxiv_2302_12603.discreteShadowedSol_spec_and_contDiffOn`: $C^k$ regularity of discrete
  shadowing fixed points and shadowed trajectories.
- `Papers.arxiv_2302_12603.norm_iteratedFDeriv_discreteComp_sub_le`,
  `Papers.arxiv_2302_12603.norm_iteratedFDeriv_discreteComp_sub_le_top`,
  `Papers.arxiv_2302_12603.exists_const_norm_iteratedFDeriv_discreteComp_sub_le`,
  `Papers.arxiv_2302_12603.exists_discrete_counterexample_order_two`: discrete Faà di Bruno
  bounds and top-order counterexample.
- `Papers.arxiv_2302_12603.contDiffOn_discreteShadowedSol_of_exponentialDichotomy`,
  `Papers.arxiv_2302_12603.exists_infiniteDim_discreteCkShadowing_witness`: discrete $C^k$
  Hyers–Ulam stability and infinite-dimensional witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.12603`) Section 4
(`\label{sec: discrete time}`, `\label{thm-diff disc}`, `\label{lem: diff fixed point disc}`,
`\label{lem: diff T z disc}`, `\label{high-deriva disc}`, `\label{lem-diff T lambda disc}`,
`\label{high-deriva-zeta disc}`, `\label{estimate-high-deriva disc}`, and Remark lines 1293–1295).

## Formalization notes

See `README.md#formalization-notes`: in `\label{estimate-high-deriva disc}`, the Lipschitz
factor $\|\mathbf{z}\|_\infty$ holds for $1 \le i \le k$
(`norm_iteratedFDeriv_discreteComp_sub_le`), whereas at $i = k + 1$ the $C^{k+1}$ hypothesis gives
a $(1 + \|\mathbf{z}\|_\infty)$ bound (`norm_iteratedFDeriv_discreteComp_sub_le_top`;
counterexample `exists_discrete_counterexample_order_two`). Both `\label{lem-diff T lambda disc}`
and `\label{thm-diff disc}` hold unconditionally under their exact source hypotheses.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_12603
open BoundedContinuousFunction Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

/-! ### 1. Fixed-point regularity on `ℤ →ᵇ X` (`\label{lem: diff fixed point disc}`) -/
section DiscreteLemma6
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If $(\lambda, \mathbf{z}) \mapsto \hat{\mathcal{T}}_\lambda \mathbf{z}$ is $C^k$ on an open set
$W \subseteq S \times (\mathbb{Z} \to_b X)$ containing
$\{(\lambda, \mathbf{z}^{\bar\lambda}) : \lambda, \bar\lambda \in S\}$, then
$\lambda \mapsto \mathbf{z}^\lambda$ is $C^k$ on $S$. -/
theorem contDiffOn_discreteFixedPoint_of_contracting {k : ℕ} {A : ℤ → X ≃L[ℝ] X}
    {P : ℤ → X →L[ℝ] X} {f : E → ℤ × X → X} {y : E → ℤ → X} {S : Set E} (hS_open : IsOpen S)
    {c ε : ℤ → ℝ} (hc_nonneg : ∀ n : ℤ, 0 ≤ c n)
    (hf_lip : ∀ lam ∈ S, ∀ n : ℤ, ∀ x₁ x₂ : X, ‖f lam (n, x₁) - f lam (n, x₂)‖ ≤ c n * ‖x₁ - x₂‖)
    (hc_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ c (n - 1) * ‖discreteGreenKernel A P m n‖))
    (hq_bdd : BddAbove (Set.range fun m ↦ ∑' n, c (n - 1) * ‖discreteGreenKernel A P m n‖))
    (hq : discreteContractionConst A P c < 1)
    (hε_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ ε (n - 1) * ‖discreteGreenKernel A P m n‖))
    (hL_bdd : BddAbove (Set.range fun m ↦ ∑' n, ε (n - 1) * ‖discreteGreenKernel A P m n‖))
    (hy_pse : ∀ lam ∈ S, ∀ n : ℤ, ‖y lam (n + 1) - A n (y lam n) - f lam (n, y lam n)‖ ≤ ε n)
    {W : Set (E × (ℤ →ᵇ X))} (hW : IsOpen W)
    (hSW : {p : E × (ℤ →ᵇ X) |
      p.1 ∈ S ∧ ∃ lam' ∈ S, p.2 = discreteShadowingFixedPoint A P f y lam'} ⊆ W)
    (hT_ck : ContDiffOn ℝ (k : ℕ∞) (Function.uncurry (discreteShadowingOp A P f y)) W) :
    ContDiffOn ℝ (k : ℕ∞) (discreteShadowingFixedPoint A P f y) S :=
  contDiffOn_fixedPoint_of_contracting hS_open hW
    (discreteContractionConst_nonneg hc_nonneg hq_bdd) hq hSW
    (fun lam hlam ↦ discreteShadowingFixedPoint_spec hc_nonneg (hf_lip lam hlam) hc_sum hq_bdd
      hε_sum hL_bdd (hy_pse lam hlam) hq)
    (fun lam hlam z₁ z₂ ↦ norm_discreteShadowingOp_sub_le hc_nonneg (hf_lip lam hlam) hc_sum
      hq_bdd hε_sum hL_bdd (hy_pse lam hlam) z₁ z₂) hT_ck
end DiscreteLemma6

/-! ### 2. Multilinear Green-series lift and joint $C^k$ regularity of `discreteShadowingOp` -/
section DiscreteGreenLift
private lemma norm_evalCLM_discrete_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℤ) : ‖BoundedContinuousFunction.evalCLM ℝ n (β := X)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa [one_mul] using z.norm_coe_le_norm n

private lemma hasFDerivWithinAt_of_norm_sub_sq_le {Z₁ Z₂ : Type*} [NormedAddCommGroup Z₁]
    [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] {U : Set Z₁} {g : Z₁ → Z₂}
    {L' : Z₁ →L[ℝ] Z₂} {p : Z₁} {B : ℝ}
    (hbd : ∀ q ∈ U, ‖g q - g p - L' (q - p)‖ ≤ B * ‖q - p‖ ^ 2) : HasFDerivWithinAt g L' U p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc; set B₁ := max B 0 + 1; have hB₁_pos : 0 < B₁ := by positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p (div_pos hc hB₁_pos))] with q hqU hqB
  have hqp_lt : ‖q - p‖ < c / B₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hqB
  calc ‖g q - g p - L' (q - p)‖ ≤ B₁ * ‖q - p‖ ^ 2 := (hbd q hqU).trans <|
          mul_le_mul_of_nonneg_right ((le_max_left B 0).trans (by linarith)) (sq_nonneg _)
    _ = (B₁ * ‖q - p‖) * ‖q - p‖ := by ring
    _ ≤ c * ‖q - p‖ := mul_le_mul_of_nonneg_right
        ((mul_lt_mul_of_pos_left hqp_lt hB₁_pos).le.trans_eq (mul_div_cancel₀ c hB₁_pos.ne'))
        (norm_nonneg _)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Continuous multilinear lift of `Φ : ℤ → G [×m]→L[ℝ] X` dominated by `K * w n`. -/
@[expose] def discreteGreenMultilinear (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) {m : ℕ}
    (Φ : ℤ → G [×m]→L[ℝ] X) {w : ℤ → ℝ} {K : ℝ} (hw_nonneg : ∀ n : ℤ, 0 ≤ w n)
    (hw_sum : ∀ r : ℤ, Summable (fun n : ℤ ↦ w (n - 1) * ‖discreteGreenKernel A P r n‖))
    (hL_bdd : BddAbove (Set.range fun r ↦ ∑' n, w (n - 1) * ‖discreteGreenKernel A P r n‖))
    (hK : 0 ≤ K) (hΦ_bd : ∀ n : ℤ, ‖Φ n‖ ≤ K * w n) : G [×m]→L[ℝ] (ℤ →ᵇ X) := by
  have hv_bd : ∀ (v : Fin m → G) (n : ℤ), ‖Φ n v‖ ≤ (K * ∏ i, ‖v i‖) * w n := fun v n ↦
    ((Φ n).le_opNorm v).trans <| (mul_le_mul_of_nonneg_right (hΦ_bd n)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by ring)
  have hsum_bd : ∀ (v : Fin m → G) (r : ℤ),
      ‖discreteGreenSum A P (fun n ↦ Φ n v) r‖ ≤ K * discreteErrorConst A P w * ∏ i, ‖v i‖ :=
    fun v r ↦ (norm_discreteGreenSum_le_mul_discreteErrorConst
      (mul_nonneg hK (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (hv_bd v) hw_sum hL_bdd r
      ).trans_eq (by ring)
  let toFun : (Fin m → G) → (ℤ →ᵇ X) := fun v ↦
    discreteGreenSumBCF A P (fun n ↦ Φ n v) (K * discreteErrorConst A P w * ∏ i, ‖v i‖) (hsum_bd v)
  let M_raw : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ G) (ℤ →ᵇ X) :=
    { toFun := toFun
      map_update_add' := by
        intro dec v i x y; ext r; simp only [toFun, discreteGreenSumBCF_apply, add_apply]
        rw [show (fun n : ℤ ↦ Φ n (@Function.update _ _ dec v i (x + y))) =
            (fun n : ℤ ↦ Φ n (@Function.update _ _ dec v i x)) +
              (fun n : ℤ ↦ Φ n (@Function.update _ _ dec v i y)) from
          funext fun n ↦ (Φ n).toMultilinearMap.map_update_add' v i x y]
        exact discreteGreenSum_add (summable_discreteGreenKernel_of_le_mul (hv_bd _) hw_sum r)
          (summable_discreteGreenKernel_of_le_mul (hv_bd _) hw_sum r)
      map_update_smul' := by
        intro dec v i c x; ext r; simp only [toFun, discreteGreenSumBCF_apply]
        rw [show (fun n : ℤ ↦ Φ n (@Function.update _ _ dec v i (c • x))) =
            c • (fun n : ℤ ↦ Φ n (@Function.update _ _ dec v i x)) from
          funext fun n ↦ (Φ n).toMultilinearMap.map_update_smul' v i c x]
        exact discreteGreenSum_smul c _ r }
  exact M_raw.mkContinuous (K * discreteErrorConst A P w) fun v ↦ norm_discreteGreenSumBCF_le
    (mul_nonneg (mul_nonneg hK (discreteErrorConst_nonneg hw_nonneg hL_bdd))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (hsum_bd v)

@[simp] lemma discreteGreenMultilinear_apply_apply (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    {m : ℕ} (Φ : ℤ → G [×m]→L[ℝ] X) {w : ℤ → ℝ} {K : ℝ} (hw_nonneg : ∀ n : ℤ, 0 ≤ w n)
    (hw_sum : ∀ r : ℤ, Summable (fun n : ℤ ↦ w (n - 1) * ‖discreteGreenKernel A P r n‖))
    (hL_bdd : BddAbove (Set.range fun r ↦ ∑' n, w (n - 1) * ‖discreteGreenKernel A P r n‖))
    (hK : 0 ≤ K) (hΦ_bd : ∀ n : ℤ, ‖Φ n‖ ≤ K * w n) (v : Fin m → G) (r : ℤ) :
    discreteGreenMultilinear A P Φ hw_nonneg hw_sum hL_bdd hK hΦ_bd v r =
      discreteGreenSum A P (fun n ↦ Φ n v) r := rfl

lemma norm_discreteGreenMultilinear_le (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) {m : ℕ}
    (Φ : ℤ → G [×m]→L[ℝ] X) {w : ℤ → ℝ} {K : ℝ} (hw_nonneg : ∀ n : ℤ, 0 ≤ w n)
    (hw_sum : ∀ r : ℤ, Summable (fun n : ℤ ↦ w (n - 1) * ‖discreteGreenKernel A P r n‖))
    (hL_bdd : BddAbove (Set.range fun r ↦ ∑' n, w (n - 1) * ‖discreteGreenKernel A P r n‖))
    (hK : 0 ≤ K) (hΦ_bd : ∀ n : ℤ, ‖Φ n‖ ≤ K * w n) :
    ‖discreteGreenMultilinear A P Φ hw_nonneg hw_sum hL_bdd hK hΦ_bd‖ ≤
      K * discreteErrorConst A P w :=
  ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg hK (discreteErrorConst_nonneg hw_nonneg hL_bdd)) fun v ↦
      (BoundedContinuousFunction.norm_le (mul_nonneg
        (mul_nonneg hK (discreteErrorConst_nonneg hw_nonneg hL_bdd))
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).mpr fun r ↦
        (norm_discreteGreenSum_le_mul_discreteErrorConst
          (mul_nonneg hK (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          (fun n ↦ ((Φ n).le_opNorm v).trans <| (mul_le_mul_of_nonneg_right (hΦ_bd n)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by ring))
          hw_sum hL_bdd r).trans_eq (by ring)
end DiscreteGreenLift

private lemma contDiffOn_jointPointwiseResidual_disc {E X Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {S : Set E} {A₀ : X →L[ℝ] X} {F : E × X → X} {y₀ w₀ : E → X}
    {ev : Y →L[ℝ] X} {N : ℕ} (hF_cd : ContDiffOn ℝ (N : ℕ∞) F (S ×ˢ univ))
    (hy₀_cd : ContDiffOn ℝ (N : ℕ∞) y₀ S) (hw₀_cd : ContDiffOn ℝ (N : ℕ∞) w₀ S) :
    ContDiffOn ℝ (N : ℕ∞) (jointPointwiseResidual A₀ F y₀ w₀ ev) (S ×ˢ univ) := by
  have hy_fst : ContDiffOn ℝ (N : ℕ∞) (fun p : E × Y ↦ y₀ p.1) (S ×ˢ univ) :=
    hy₀_cd.comp (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffOn fun _ hp ↦ hp.1
  have hw_fst : ContDiffOn ℝ (N : ℕ∞) (fun p : E × Y ↦ w₀ p.1) (S ×ˢ univ) :=
    hw₀_cd.comp (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffOn fun _ hp ↦ hp.1
  have harg : ContDiffOn ℝ (N : ℕ∞) (fun p : E × Y ↦ (p.1, y₀ p.1 + ev p.2)) (S ×ˢ univ) :=
    (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffOn.prodMk
      (hy_fst.add (ev.comp (ContinuousLinearMap.snd ℝ E Y)).contDiff.contDiffOn)
  exact (((A₀.contDiff.comp_contDiffOn hy_fst).add
    (hF_cd.comp harg fun _ hp ↦ ⟨hp.1, mem_univ _⟩)).sub hw_fst).congr fun p _ ↦ by
      simp [jointPointwiseResidual_apply]

private lemma discrete_pseudo_deriv_jet_bound {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set E} (hS_open : IsOpen S) {A : ℤ → X ≃L[ℝ] X}
    {f : E → ℤ × X → X} {y : E → ℤ → X} {k : ℕ} {C₀ : ℝ} {ε : ℤ → ℝ}
    (hf_cd : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun p : E × X ↦ f p.1 (n, p.2)) (S ×ˢ univ))
    (hy_cd : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun lam ↦ y lam n) S)
    (hpse_deriv : ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 → ∀ n : ℤ, ∀ lam ∈ S,
      ‖iteratedFDeriv ℝ i (fun μ ↦ y μ (n + 1)) lam -
        (A n : X →L[ℝ] X).compContinuousMultilinearMap (iteratedFDeriv ℝ i (fun μ ↦ y μ n) lam) -
        iteratedFDeriv ℝ i (fun μ ↦ f μ (n, y μ n)) lam‖ ≤ C₀ * ε n)
    {lam : E} (hlam : lam ∈ S) (n : ℤ) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) :
    ‖iteratedFDeriv ℝ j (fun μ ↦ y μ (n + 1) - A n (y μ n) - f μ (n, y μ n)) lam‖ ≤ C₀ * ε n := by
  have hy_at : ContDiffAt ℝ (j : ℕ∞) (fun μ ↦ y μ n) lam :=
    ((hy_cd n).contDiffAt (hS_open.mem_nhds hlam)).of_le (by norm_cast)
  have hw_at : ContDiffAt ℝ (j : ℕ∞) (fun μ ↦ y μ (n + 1)) lam :=
    ((hy_cd (n + 1)).contDiffAt (hS_open.mem_nhds hlam)).of_le (by norm_cast)
  have hf_at : ContDiffAt ℝ (j : ℕ∞) (fun μ ↦ f μ (n, y μ n)) lam :=
    (((hf_cd n).contDiffAt ((hS_open.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ _⟩)).of_le
      (by norm_cast)).comp lam (contDiffAt_id.prodMk hy_at)
  have hAy_at : ContDiffAt ℝ (j : ℕ∞) (fun μ ↦ A n (y μ n)) lam :=
    (A n : X →L[ℝ] X).contDiff.contDiffAt.comp lam hy_at
  have h1 := iteratedFDeriv_sub_apply (hw_at.sub hAy_at) hf_at
  have h2 := iteratedFDeriv_sub_apply hw_at hAy_at
  have h3 := (A n : X →L[ℝ] X).iteratedFDeriv_comp_left hy_at (le_rfl : (j : ℕ∞ω) ≤ (j : ℕ∞))
  change iteratedFDeriv ℝ j (fun μ ↦ y μ (n + 1) - A n (y μ n) - f μ (n, y μ n)) lam = _ at h1
  change iteratedFDeriv ℝ j (fun μ ↦ y μ (n + 1) - A n (y μ n)) lam = _ at h2
  change iteratedFDeriv ℝ j (fun μ ↦ A n (y μ n)) lam = _ at h3
  rw [h1, h2, h3]; exact hpse_deriv j hj1 hjk n lam hlam

section DiscreteSmoothHyps
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X}
  {f : E → ℤ × X → X} {y : E → ℤ → X} {S : Set E} (hS_open : IsOpen S) {c ε : ℤ → ℝ} {k : ℕ}
  (hk : 1 ≤ k) {C₀ : ℝ} (hC₀ : 0 < C₀) (hc_nonneg : ∀ n : ℤ, 0 ≤ c n)
  (hf_lip : ∀ lam ∈ S, ∀ n : ℤ, ∀ x₁ x₂ : X, ‖f lam (n, x₁) - f lam (n, x₂)‖ ≤ c n * ‖x₁ - x₂‖)
  (hc_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ c (n - 1) * ‖discreteGreenKernel A P m n‖))
  (hq_bdd : BddAbove (Set.range fun m ↦ ∑' n, c (n - 1) * ‖discreteGreenKernel A P m n‖))
  (hε_pos : ∀ n : ℤ, 0 < ε n)
  (hε_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ ε (n - 1) * ‖discreteGreenKernel A P m n‖))
  (hL_bdd : BddAbove (Set.range fun m ↦ ∑' n, ε (n - 1) * ‖discreteGreenKernel A P m n‖))
  (hy_pse : ∀ lam ∈ S, ∀ n : ℤ, ‖y lam (n + 1) - A n (y lam n) - f lam (n, y lam n)‖ ≤ ε n)
  (hf_cd : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun p : E × X ↦ f p.1 (n, p.2)) (S ×ˢ univ))
  (hf_bd : ∀ i j : ℕ, 2 ≤ i → i ≤ k + 1 → j ≤ i → ∀ lam ∈ S, ∀ n : ℤ, ∀ x : X,
    ‖mixedPartialFDeriv (i - j) j (fun p : E × X ↦ f p.1 (n, p.2)) lam x‖ ≤ C₀ * ε n)
  (hy_cd : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun lam ↦ y lam n) S)
  (hpse_deriv : ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 → ∀ n : ℤ, ∀ lam ∈ S,
    ‖iteratedFDeriv ℝ i (fun μ ↦ y μ (n + 1)) lam -
      (A n : X →L[ℝ] X).compContinuousMultilinearMap (iteratedFDeriv ℝ i (fun μ ↦ y μ n) lam) -
      iteratedFDeriv ℝ i (fun μ ↦ f μ (n, y μ n)) lam‖ ≤ C₀ * ε n)
  (hy_loc_bd : ∀ lam₀ ∈ S, ∃ M > 1, ∃ S₀ ∈ 𝓝 lam₀, ∀ lam ∈ S₀, ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
    ∀ n : ℤ, ‖iteratedFDeriv ℝ i (fun μ ↦ y μ n) lam‖ ≤ M)
include hS_open hk hC₀ hc_nonneg hf_lip hc_sum hq_bdd hε_pos hε_sum hL_bdd hy_pse hf_cd hf_bd
  hy_cd hpse_deriv hy_loc_bd

private lemma exists_local_taylor_discreteShadowingOp {lam₀ : E} (hlam₀ : lam₀ ∈ S) (z₀ : ℤ →ᵇ X) :
    ∃ U_loc : Set (E × (ℤ →ᵇ X)), IsOpen U_loc ∧ (lam₀, z₀) ∈ U_loc ∧
      ContDiffOn ℝ (k : ℕ∞) (Function.uncurry (discreteShadowingOp A P f y)) U_loc ∧
      ∀ p ∈ U_loc, ∀ m : ℕ, m ≤ k → ∀ (v : Fin m → E × (ℤ →ᵇ X)) (r : ℤ),
        iteratedFDeriv ℝ m (Function.uncurry (discreteShadowingOp A P f y)) p v r =
          discreteGreenSum A P (fun n ↦ iteratedFDeriv ℝ m
            (jointPointwiseResidual (A n : X →L[ℝ] X) (fun q : E × X ↦ f q.1 (n, q.2))
              (fun μ ↦ y μ n) (fun μ ↦ y μ (n + 1))
              (BoundedContinuousFunction.evalCLM ℝ n)) p v) r := by
  let w : ℤ → ℝ := fun n ↦ ε n + c n
  have hw_nonneg : ∀ n : ℤ, 0 ≤ w n := fun n ↦ add_nonneg (hε_pos n).le (hc_nonneg n)
  have hw_eq : ∀ r : ℤ, (fun n : ℤ ↦ w (n - 1) * ‖discreteGreenKernel A P r n‖) =
      fun n : ℤ ↦ ε (n - 1) * ‖discreteGreenKernel A P r n‖ +
        c (n - 1) * ‖discreteGreenKernel A P r n‖ := fun _ ↦ funext fun _ ↦ by dsimp [w]; ring
  have hw_sum : ∀ r : ℤ, Summable (fun n : ℤ ↦ w (n - 1) * ‖discreteGreenKernel A P r n‖) :=
    fun r ↦ by rw [hw_eq r]; exact (hε_sum r).add (hc_sum r)
  have hw_bdd : BddAbove (Set.range fun r ↦ ∑' n, w (n - 1) * ‖discreteGreenKernel A P r n‖) := by
    obtain ⟨Bε, hBε⟩ := hL_bdd; obtain ⟨Bc, hBc⟩ := hq_bdd; refine ⟨Bε + Bc, fun _ ⟨r, hr⟩ ↦ ?_⟩
    rw [← hr]; dsimp only; rw [hw_eq r, (hε_sum r).tsum_add (hc_sum r)]
    exact add_le_add (hBε ⟨r, rfl⟩) (hBc ⟨r, rfl⟩)
  obtain ⟨M, hM1, S₀, hS₀_nhds, hy_S₀⟩ := hy_loc_bd lam₀ hlam₀
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem (hS_open.mem_nhds hlam₀) hS₀_nhds) with
    ⟨δ, hδ_pos, hball_sub⟩
  let B_E : Set E := Metric.ball lam₀ δ; let U_loc : Set (E × (ℤ →ᵇ X)) := B_E ×ˢ Metric.ball z₀ 1
  have hU_open : IsOpen U_loc := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hU_conv : Convex ℝ U_loc := (convex_ball lam₀ δ).prod (convex_ball z₀ 1)
  have hp₀_U : (lam₀, z₀) ∈ U_loc := ⟨Metric.mem_ball_self hδ_pos, Metric.mem_ball_self zero_lt_one⟩
  have hBE_S : B_E ⊆ S := fun _ h ↦ (hball_sub h).1
  have hBE_S₀ : B_E ⊆ S₀ := fun _ h ↦ (hball_sub h).2
  let M_pt : ℤ → E × (ℤ →ᵇ X) → X := fun n ↦ jointPointwiseResidual (A n : X →L[ℝ] X)
    (fun q : E × X ↦ f q.1 (n, q.2)) (fun lam ↦ y lam n) (fun lam ↦ y lam (n + 1))
    (BoundedContinuousFunction.evalCLM ℝ n)
  let K_jet : ℝ := jointResidualFactor C₀ M (‖z₀‖ + 1) k
  have hK_nonneg : 0 ≤ K_jet := jointResidualFactor_nonneg hC₀.le hM1.le (by positivity) k
  have hLw_nonneg : 0 ≤ discreteErrorConst A P w := discreteErrorConst_nonneg hw_nonneg hw_bdd
  have hM_pt : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (M_pt n) (S ×ˢ univ) ∧
      ∀ m ≤ k + 1, ∀ p ∈ U_loc, ‖iteratedFDeriv ℝ m (M_pt n) p‖ ≤ K_jet * w n := fun n ↦
    contDiffOn_and_norm_iteratedFDeriv_jointPointwiseResidual_le hS_open hBE_S
      (norm_evalCLM_discrete_le_one n) hk hC₀.le (hε_pos n).le (hc_nonneg n) hM1.le zero_le_one z₀
      (hf_cd n) (fun lam hlam ↦ hf_lip lam (hBE_S hlam) n)
      (fun m l hm2 hm_le hl lam hlam x ↦ hf_bd m l hm2 hm_le hl lam (hBE_S hlam) n x)
      (hy_cd n) (hy_cd (n + 1)) (fun lam hlam j hj1 hjk ↦ hy_S₀ lam (hBE_S₀ hlam) j hj1 hjk n)
      (fun lam hlam ↦ hy_pse lam (hBE_S hlam) n)
      (fun lam hlam j hj1 hjk ↦ discrete_pseudo_deriv_jet_bound hS_open hf_cd hy_cd hpse_deriv
        (hBE_S hlam) n hj1 hjk)
  let P_T : (E × (ℤ →ᵇ X)) → FormalMultilinearSeries ℝ (E × (ℤ →ᵇ X)) (ℤ →ᵇ X) := fun p m ↦ by
    classical
    exact if h : p ∈ U_loc ∧ m ≤ k + 1 then
      discreteGreenMultilinear A P (fun n ↦ iteratedFDeriv ℝ m (M_pt n) p) hw_nonneg hw_sum hw_bdd
        hK_nonneg (fun n ↦ (hM_pt n).2 m h.2 p h.1) else 0
  have hP_T_eq : ∀ {p : E × (ℤ →ᵇ X)} (hp : p ∈ U_loc) {m : ℕ} (hm : m ≤ k + 1)
      (v : Fin m → E × (ℤ →ᵇ X)) (r : ℤ),
      P_T p m v r = discreteGreenSum A P (fun n ↦ iteratedFDeriv ℝ m (M_pt n) p v) r := by
    intro p hp m hm v r
    have heq : P_T p m = discreteGreenMultilinear A P (fun n ↦ iteratedFDeriv ℝ m (M_pt n) p)
        hw_nonneg hw_sum hw_bdd hK_nonneg (fun n ↦ (hM_pt n).2 m hm p hp) := by
      dsimp only [P_T]; split_ifs with h <;> [rfl; exact absurd ⟨hp, hm⟩ h]
    rw [heq]
    exact discreteGreenMultilinear_apply_apply A P _ hw_nonneg hw_sum hw_bdd hK_nonneg _ v r
  have hPT_sum : ∀ {p : E × (ℤ →ᵇ X)} (hp : p ∈ U_loc) {m : ℕ} (hm : m ≤ k + 1)
      (v : Fin m → E × (ℤ →ᵇ X)) (r : ℤ), Summable (fun n : ℤ ↦ discreteGreenKernel A P r n
        (iteratedFDeriv ℝ m (M_pt (n - 1)) p v)) := fun {p} hp {m} hm v r ↦
    summable_discreteGreenKernel_of_le_mul (ε := w) (K := K_jet * ∏ i, ‖v i‖)
      (fun n ↦ ((iteratedFDeriv ℝ m (M_pt n) p).le_opNorm v).trans <|
        (mul_le_mul_of_nonneg_right ((hM_pt n).2 m hm p hp)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by ring)) hw_sum r
  have htaylor : HasFTaylorSeriesUpToOn (k : ℕ∞)
      (Function.uncurry (discreteShadowingOp A P f y)) P_T U_loc := by
    refine ⟨fun p hp ↦ ?_, fun m hm p hp ↦ ?_, fun m hm ↦ ?_⟩
    · ext r; rw [ContinuousMultilinearMap.curry0_apply, hP_T_eq hp (Nat.zero_le _),
        Function.uncurry_apply_pair, discreteShadowingOp_apply hc_nonneg (hf_lip p.1 (hBE_S hp.1))
          hc_sum hq_bdd hε_sum hL_bdd (hy_pse p.1 (hBE_S hp.1)) p.2 r, discreteShadowingOpFun_def]
      congr 1; ext n; simp [M_pt, jointPointwiseResidual_apply, discreteResidual_apply, add_comm]
    · have hm_lt : m < k := by exact_mod_cast hm
      have hm_le : m ≤ k + 1 := by omega
      have hm1_le : m + 1 ≤ k + 1 := by omega
      have hm2_le : 2 + m ≤ k + 1 := by omega
      refine hasFDerivWithinAt_of_norm_sub_sq_le (B := K_jet * discreteErrorConst A P w)
        fun q hq ↦ ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      have hprod0 : 0 ≤ ∏ i : Fin m, ‖v i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun r ↦ ?_
      simp only [sub_apply, ContinuousMultilinearMap.curryLeft_apply]
      let gq : ℤ → X := fun n ↦ iteratedFDeriv ℝ m (M_pt n) q v
      let gp : ℤ → X := fun n ↦ iteratedFDeriv ℝ m (M_pt n) p v
      let gd : ℤ → X := fun n ↦ iteratedFDeriv ℝ (m + 1) (M_pt n) p (Fin.cons (q - p) v)
      have hsum_q : Summable (fun n : ℤ ↦ discreteGreenKernel A P r n (gq (n - 1))) :=
        hPT_sum hq hm_le v r
      have hsum_p : Summable (fun n : ℤ ↦ discreteGreenKernel A P r n (gp (n - 1))) :=
        hPT_sum hp hm_le v r
      have hsum_d : Summable (fun n : ℤ ↦ discreteGreenKernel A P r n (gd (n - 1))) :=
        hPT_sum hp hm1_le (Fin.cons (q - p) v) r
      have hsum_qp : Summable (fun n : ℤ ↦ discreteGreenKernel A P r n ((gq - gp) (n - 1))) :=
        (hsum_q.sub hsum_p).congr fun n ↦ by simp [Pi.sub_apply, map_sub]
      rw [hP_T_eq hq hm_le v r, hP_T_eq hp hm_le v r, hP_T_eq hp hm1_le (Fin.cons (q - p) v) r]
      change ‖discreteGreenSum A P gq r - discreteGreenSum A P gp r -
        discreteGreenSum A P gd r‖ ≤ _
      rw [← discreteGreenSum_sub hsum_q hsum_p, ← discreteGreenSum_sub hsum_qp hsum_d]
      refine (norm_discreteGreenSum_le_mul_discreteErrorConst
        (K := K_jet * ‖q - p‖ ^ 2 * ∏ i, ‖v i‖) (by positivity) (fun n ↦ ?_) hw_sum hw_bdd r
        ).trans_eq (by ring)
      have hiter_cd : ContDiffOn ℝ (2 : ℕ∞) (iteratedFDeriv ℝ m (M_pt n)) U_loc := fun x hx ↦
        (((hM_pt n).1.contDiffAt ((hS_open.prod isOpen_univ).mem_nhds ⟨hBE_S hx.1, mem_univ _⟩)
          ).iteratedFDeriv_right (m := ((2 : ℕ) : ℕ∞ω)) (by
            change ((2 : ℕ) : ℕ∞ω) + (m : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω); exact_mod_cast hm2_le)
        ).contDiffWithinAt
      have hiter_bd2 : ∀ x ∈ U_loc,
          ‖iteratedFDeriv ℝ 2 (iteratedFDeriv ℝ m (M_pt n)) x‖ ≤ K_jet * w n := fun x hx ↦ by
        rw [TauCeti.norm_iteratedFDeriv_iteratedFDeriv]; exact (hM_pt n).2 (2 + m) hm2_le x hx
      have hquad := norm_sub_fderiv_le_of_norm_iteratedFDeriv_two_le hU_open hU_conv
        hiter_cd hiter_bd2 hp hq
      have hΔ_eq : (gq - gp - gd) n = (iteratedFDeriv ℝ m (M_pt n) q -
          iteratedFDeriv ℝ m (M_pt n) p - fderiv ℝ (iteratedFDeriv ℝ m (M_pt n)) p (q - p)) v := by
        simp [gq, gp, gd, iteratedFDeriv_succ_apply_left]
      rw [hΔ_eq]; exact (ContinuousMultilinearMap.le_opNorm _ v).trans
        ((mul_le_mul_of_nonneg_right hquad hprod0).trans_eq (by ring))
    · have hm_le : m ≤ k := by exact_mod_cast hm
      have hm_le' : m ≤ k + 1 := by omega
      have hm1 : 1 + m ≤ k + 1 := by omega
      refine (LipschitzOnWith.of_dist_le_mul
        (K := Real.toNNReal (K_jet * discreteErrorConst A P w)) fun q hq p hp ↦ ?_).continuousOn
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hK_nonneg hLw_nonneg)]
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      have hprod0 : 0 ≤ ∏ i : Fin m, ‖v i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun r ↦ ?_
      simp only [sub_apply]
      let gq : ℤ → X := fun n ↦ iteratedFDeriv ℝ m (M_pt n) q v
      let gp : ℤ → X := fun n ↦ iteratedFDeriv ℝ m (M_pt n) p v
      have hsum_q : Summable (fun n : ℤ ↦ discreteGreenKernel A P r n (gq (n - 1))) :=
        hPT_sum hq hm_le' v r
      have hsum_p : Summable (fun n : ℤ ↦ discreteGreenKernel A P r n (gp (n - 1))) :=
        hPT_sum hp hm_le' v r
      rw [hP_T_eq hq hm_le' v r, hP_T_eq hp hm_le' v r]
      change ‖discreteGreenSum A P gq r - discreteGreenSum A P gp r‖ ≤ _
      rw [← discreteGreenSum_sub hsum_q hsum_p]
      refine (norm_discreteGreenSum_le_mul_discreteErrorConst
        (K := K_jet * ‖q - p‖ * ∏ i, ‖v i‖) (by positivity) (fun n ↦ ?_) hw_sum hw_bdd r
        ).trans_eq (by ring)
      have hdiff_it : ∀ x ∈ U_loc, DifferentiableAt ℝ (iteratedFDeriv ℝ m (M_pt n)) x := fun x hx ↦
        ((hM_pt n).1.contDiffAt ((hS_open.prod isOpen_univ).mem_nhds ⟨hBE_S hx.1, mem_univ _⟩)
          ).differentiableAt_iteratedFDeriv (by norm_cast; omega)
      have hbd_it : ∀ x ∈ U_loc, ‖fderiv ℝ (iteratedFDeriv ℝ m (M_pt n)) x‖ ≤ K_jet * w n :=
        fun x hx ↦ by
          rw [← norm_iteratedFDeriv_one, TauCeti.norm_iteratedFDeriv_iteratedFDeriv]
          exact (hM_pt n).2 (1 + m) hm1 x hx
      have hmv := hU_conv.norm_image_sub_le_of_norm_fderiv_le hdiff_it hbd_it hp hq
      change ‖(iteratedFDeriv ℝ m (M_pt n) q - iteratedFDeriv ℝ m (M_pt n) p) v‖ ≤ _
      exact (ContinuousMultilinearMap.le_opNorm _ v).trans
        ((mul_le_mul_of_nonneg_right hmv hprod0).trans_eq (by ring))
  refine ⟨U_loc, hU_open, hp₀_U, htaylor.contDiffOn, fun p hp m hm v r ↦ ?_⟩
  have heq_within : P_T p m =
      iteratedFDerivWithin ℝ m (Function.uncurry (discreteShadowingOp A P f y)) U_loc p :=
    htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hm) hU_open.uniqueDiffOn hp
  rw [← iteratedFDerivWithin_of_isOpen m hU_open hp, ← heq_within, hP_T_eq hp (by omega)]

/-- Joint $C^k$ regularity of $(\lambda, \mathbf{z}) \mapsto \hat{\mathcal{T}}_\lambda \mathbf{z}$
on $S \times (\mathbb{Z} \to_b X)$. -/
theorem contDiffOn_uncurry_discreteShadowingOp :
    ContDiffOn ℝ (k : ℕ∞) (Function.uncurry (discreteShadowingOp A P f y)) (S ×ˢ univ) := by
  intro ⟨lam₀, z₀⟩ ⟨hlam₀, _⟩
  obtain ⟨U_loc, hU_open, hp₀_U, hU_cd, _⟩ :=
    exists_local_taylor_discreteShadowingOp hS_open hk hC₀ hc_nonneg hf_lip hc_sum hq_bdd
      hε_pos hε_sum hL_bdd hy_pse hf_cd hf_bd hy_cd hpse_deriv hy_loc_bd hlam₀ z₀
  exact (hU_cd.contDiffAt (hU_open.mem_nhds hp₀_U)).contDiffWithinAt

/-! ### 3. Partial $C^k$ regularity of `discreteShadowingOp` -/
/-- Partial $C^k$ regularity of the state slice $\mathbf{z} \mapsto \hat{\mathcal{T}}_\lambda
\mathbf{z}$ on $S \times (\mathbb{Z} \to_b X)$. -/
theorem isPartialContDiffOnSnd_discreteShadowingOp :
    IsPartialContDiffOnSnd k (Function.uncurry (discreteShadowingOp A P f y)) (S ×ˢ univ) :=
  isPartialContDiffOnSnd_of_contDiffOn (hS_open.prod isOpen_univ)
    (contDiffOn_uncurry_discreteShadowingOp hS_open hk hC₀ hc_nonneg hf_lip hc_sum hq_bdd
      hε_pos hε_sum hL_bdd hy_pse hf_cd hf_bd hy_cd hpse_deriv hy_loc_bd)

/-- Explicit Green-series formula for the $i$-th state Fréchet derivative of
$\hat{\mathcal{T}}_\lambda \mathbf{z}$ ($1 \le i \le k$). -/
theorem iteratedFDeriv_discreteShadowingOp_snd_apply {lam : E} (hlam : lam ∈ S) (z : ℤ →ᵇ X)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (η : Fin i → ℤ →ᵇ X) (m : ℤ) :
    iteratedFDeriv ℝ i (discreteShadowingOp A P f y lam) z η m =
      ∑' r : ℤ, discreteGreenKernel A P m r
        (iteratedFDeriv ℝ i (fun x : X ↦ f lam (r - 1, x)) (y lam (r - 1) + z (r - 1))
          (fun j ↦ η j (r - 1))) := by
  obtain ⟨U_loc, hU_open, hp₀_U, hU_cd, hU_iter⟩ :=
    exists_local_taylor_discreteShadowingOp hS_open hk hC₀ hc_nonneg hf_lip hc_sum hq_bdd
      hε_pos hε_sum hL_bdd hy_pse hf_cd hf_bd hy_cd hpse_deriv hy_loc_bd hlam z
  have hT_at : ContDiffAt ℝ (i : ℕ∞) (Function.uncurry (discreteShadowingOp A P f y)) (lam, z) :=
    (hU_cd.contDiffAt (hU_open.mem_nhds hp₀_U)).of_le (by norm_cast)
  have hslice := DFunLike.congr_fun (iteratedFDeriv_slice_snd hT_at) η
  change iteratedFDeriv ℝ i (discreteShadowingOp A P f y lam) z η = _ at hslice
  rw [hslice, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    hU_iter (lam, z) hp₀_U i hik _ m, discreteGreenSum_def]
  congr 1; ext r; congr 1; let n : ℤ := r - 1
  let M_n : E × (ℤ →ᵇ X) → X := jointPointwiseResidual (A n : X →L[ℝ] X)
    (fun q : E × X ↦ f q.1 (n, q.2)) (fun μ ↦ y μ n) (fun μ ↦ y μ (n + 1))
    (BoundedContinuousFunction.evalCLM ℝ n)
  have hM_cd := contDiffOn_jointPointwiseResidual_disc (A₀ := (A n : X →L[ℝ] X))
    (ev := BoundedContinuousFunction.evalCLM ℝ n) (hf_cd n) (hy_cd n) (hy_cd (n + 1))
  have hM_at : ContDiffAt ℝ (i : ℕ∞) M_n (lam, z) :=
    (hM_cd.contDiffAt ((hS_open.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ _⟩)).of_le
      (by norm_cast; omega)
  have hM_slice := DFunLike.congr_fun (iteratedFDeriv_slice_snd (p := (lam, z)) hM_at) η
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hM_slice; rw [← hM_slice]
  let ev_n : (ℤ →ᵇ X) →L[ℝ] X := BoundedContinuousFunction.evalCLM ℝ n
  let g_n : X → X := fun x ↦ f lam (n, y lam n + x)
  have hg_cd : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) g_n :=
    (hf_cd n).comp_contDiff (contDiff_const.prodMk (contDiff_const.add contDiff_id))
      fun _ ↦ ⟨hlam, mem_univ _⟩
  have hconst_add : (fun w : ℤ →ᵇ X ↦ M_n (lam, w)) =
      (g_n ∘ ev_n) + fun _ ↦ A n (y lam n) - y lam (n + 1) := by
    ext w; simp only [M_n, jointPointwiseResidual_apply, g_n, ev_n, Function.comp_apply,
      Pi.add_apply, BoundedContinuousFunction.evalCLM_apply, ContinuousLinearEquiv.coe_coe]; abel
  rw [hconst_add, iteratedFDeriv_add_apply
    ((hg_cd.comp ev_n.contDiff).contDiffAt.of_le (by norm_cast; omega)) contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero,
    ev_n.iteratedFDeriv_comp_right hg_cd z (by norm_cast; omega),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hshift := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun x : X ↦ f lam (n, x)) i
    (y lam n) (ev_n z)
  change iteratedFDeriv ℝ i g_n (ev_n z) = _ at hshift; rw [hshift]; rfl

/-- Partial $C^k$ regularity of the parameter slice
$\lambda \mapsto \hat{\mathcal{T}}_\lambda \mathbf{z}$ on $S \times (\mathbb{Z} \to_b X)$. -/
theorem isPartialContDiffOnFst_discreteShadowingOp :
    IsPartialContDiffOnFst k (Function.uncurry (discreteShadowingOp A P f y)) (S ×ˢ univ) :=
  isPartialContDiffOnFst_of_contDiffOn (hS_open.prod isOpen_univ)
    (contDiffOn_uncurry_discreteShadowingOp hS_open hk hC₀ hc_nonneg hf_lip hc_sum hq_bdd
      hε_pos hε_sum hL_bdd hy_pse hf_cd hf_bd hy_cd hpse_deriv hy_loc_bd)

/-- Explicit Green-series formula for the $i$-th parameter Fréchet derivative of
$\hat{\mathcal{T}}_\lambda \mathbf{z}$ ($i \le k$). -/
theorem iteratedFDeriv_discreteShadowingOp_fst_apply {lam : E} (hlam : lam ∈ S) (z : ℤ →ᵇ X)
    {i : ℕ} (hik : i ≤ k) (μ : Fin i → E) (m : ℤ) :
    iteratedFDeriv ℝ i (fun lam' ↦ discreteShadowingOp A P f y lam' z) lam μ m =
      ∑' r : ℤ, discreteGreenKernel A P m r
        (iteratedFDeriv ℝ i (fun lam' : E ↦ A (r - 1) (y lam' (r - 1)) +
          f lam' (r - 1, y lam' (r - 1) + z (r - 1)) - y lam' r) lam μ) := by
  obtain ⟨U_loc, hU_open, hp₀_U, hU_cd, hU_iter⟩ :=
    exists_local_taylor_discreteShadowingOp hS_open hk hC₀ hc_nonneg hf_lip hc_sum hq_bdd
      hε_pos hε_sum hL_bdd hy_pse hf_cd hf_bd hy_cd hpse_deriv hy_loc_bd hlam z
  have hT_at : ContDiffAt ℝ (i : ℕ∞) (Function.uncurry (discreteShadowingOp A P f y)) (lam, z) :=
    (hU_cd.contDiffAt (hU_open.mem_nhds hp₀_U)).of_le (by norm_cast)
  have hslice := DFunLike.congr_fun (iteratedFDeriv_slice_fst hT_at) μ
  change iteratedFDeriv ℝ i (fun lam' ↦ discreteShadowingOp A P f y lam' z) lam μ = _ at hslice
  rw [hslice, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    hU_iter (lam, z) hp₀_U i hik _ m, discreteGreenSum_def]
  congr 1; ext r; congr 1; let n : ℤ := r - 1
  let M_n : E × (ℤ →ᵇ X) → X := jointPointwiseResidual (A n : X →L[ℝ] X)
    (fun q : E × X ↦ f q.1 (n, q.2)) (fun μ' ↦ y μ' n) (fun μ' ↦ y μ' (n + 1))
    (BoundedContinuousFunction.evalCLM ℝ n)
  have hM_cd := contDiffOn_jointPointwiseResidual_disc (A₀ := (A n : X →L[ℝ] X))
    (ev := BoundedContinuousFunction.evalCLM ℝ n) (hf_cd n) (hy_cd n) (hy_cd (n + 1))
  have hM_at : ContDiffAt ℝ (i : ℕ∞) M_n (lam, z) :=
    (hM_cd.contDiffAt ((hS_open.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ _⟩)).of_le
      (by norm_cast; omega)
  have hslice_M := DFunLike.congr_fun (iteratedFDeriv_slice_fst (p := (lam, z)) hM_at) μ
  have hM_fst : (fun y₁ : E ↦ M_n (y₁, z)) = fun lam' : E ↦
      A (r - 1) (y lam' (r - 1)) + f lam' (r - 1, y lam' (r - 1) + z (r - 1)) - y lam' r := by
    ext lam'; simp [M_n, jointPointwiseResidual_apply, n, sub_add_cancel]
  change iteratedFDeriv ℝ i (fun y₁ : E ↦ M_n (y₁, z)) lam μ = _ at hslice_M
  rw [hM_fst] at hslice_M; exact hslice_M.symm

/-! ### 4. Fixed-point and shadowed-solution smoothness (`\label{thm-diff disc}`) -/
section DiscreteMainTheorem
variable [CompleteSpace E] (hq : discreteContractionConst A P c < 1)
include hq
/-- Banach-space $C^k$ regularity of $\lambda \mapsto \mathbf{z}^\lambda \in \mathbb{Z} \to_b X$
on $S$. -/
theorem contDiffOn_discreteShadowingFixedPoint :
    ContDiffOn ℝ (k : ℕ∞) (discreteShadowingFixedPoint A P f y) S :=
  contDiffOn_discreteFixedPoint_of_contracting hS_open hc_nonneg hf_lip hc_sum hq_bdd hq
    hε_sum hL_bdd hy_pse (hS_open.prod isOpen_univ) (fun _ hp ↦ ⟨hp.1, mem_univ _⟩)
    (contDiffOn_uncurry_discreteShadowingOp hS_open hk hC₀ hc_nonneg hf_lip hc_sum hq_bdd
      hε_pos hε_sum hL_bdd hy_pse hf_cd hf_bd hy_cd hpse_deriv hy_loc_bd)

/-- Parameterized $C^k$ regularity of discrete-time shadowed trajectories
$\lambda \mapsto x^\lambda_n = y^\lambda_n + z^\lambda_n$ on $S$ for every $n \in \mathbb{Z}$. -/
theorem contDiffOn_discreteShadowedSol (n : ℤ) :
    ContDiffOn ℝ (k : ℕ∞) (fun lam ↦ discreteShadowedSol A P f y lam n) S :=
  ((hy_cd n).of_le (by norm_cast; omega)).add
    ((BoundedContinuousFunction.evalCLM ℝ n (β := X)).contDiff.comp_contDiffOn
      (contDiffOn_discreteShadowingFixedPoint hS_open hk hC₀ hc_nonneg hf_lip hc_sum hq_bdd
        hε_pos hε_sum hL_bdd hy_pse hf_cd hf_bd hy_cd hpse_deriv hy_loc_bd hq))

/-- Combined unique discrete shadowing and $C^k$ parameter-regularity statement on $S$. -/
theorem discreteShadowedSol_spec_and_contDiffOn (hlin : HasNoNonzeroBoundedLinearDiffSol A) :
    (∀ lam ∈ S, IsSemilinearDiffSol A (f lam) (discreteShadowedSol A P f y lam) ∧
      (∀ n : ℤ, ‖discreteShadowedSol A P f y lam n - y lam n‖ ≤
        discreteErrorConst A P ε / (1 - discreteContractionConst A P c)) ∧
      ∀ x : ℤ → X, IsSemilinearDiffSol A (f lam) x →
        (∃ M : ℝ, ∀ n : ℤ, ‖x n - y lam n‖ ≤ M) →
          x = discreteShadowedSol A P f y lam) ∧
      ∀ n : ℤ, ContDiffOn ℝ (k : ℕ∞) (fun lam ↦ discreteShadowedSol A P f y lam n) S :=
  ⟨fun lam hlam ↦ ⟨isSemilinearDiffSol_discreteShadowedSol hc_nonneg (hf_lip lam hlam) hc_sum
      hq_bdd hε_sum hL_bdd (hy_pse lam hlam) hq,
    norm_discreteShadowedSol_sub_le hc_nonneg (hf_lip lam hlam) hc_sum hq_bdd hε_sum hL_bdd
      (hy_pse lam hlam) hq,
    fun _ hx_sol ⟨_, hx_bdd⟩ ↦ eq_discreteShadowedSol_of_isSemilinearDiffSol hc_nonneg
      (hf_lip lam hlam) hc_sum hq_bdd hε_sum hL_bdd (hy_pse lam hlam) hq hlin hx_sol hx_bdd⟩,
    contDiffOn_discreteShadowedSol hS_open hk hC₀ hc_nonneg hf_lip hc_sum hq_bdd hε_pos hε_sum
      hL_bdd hy_pse hf_cd hf_bd hy_cd hpse_deriv hy_loc_bd hq⟩
end DiscreteMainTheorem
end DiscreteSmoothHyps

/-! ### 5. Faà di Bruno difference estimates and discrete counterexample -/
section DiscreteLemma9
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Uniform Lipschitz-in-`z` Faà di Bruno estimate ($1 \le i \le k$) for parameter derivatives of
$f_\lambda(n, y^\lambda_n + z_n) - f_\lambda(n, y^\lambda_n)$ with constant `highDerivConst i`. -/
theorem norm_iteratedFDeriv_discreteComp_sub_le {S : Set E} (hS : IsOpen S) {f : E → ℤ × X → X}
    {y : E → ℤ → X} {ε : ℤ → ℝ} {C₀ M : ℝ} (hM1 : 1 ≤ M) {k : ℕ}
    (hf_cd : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun p : E × X ↦ f p.1 (n, p.2)) (S ×ˢ univ))
    (hf_bd : ∀ m l : ℕ, 2 ≤ m → m ≤ k + 1 → l ≤ m → ∀ lam ∈ S, ∀ n : ℤ, ∀ x : X,
      ‖mixedPartialFDeriv (m - l) l (fun p : E × X ↦ f p.1 (n, p.2)) lam x‖ ≤ C₀ * ε n)
    (hy_cd : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun lam ↦ y lam n) S) {lam : E}
    (hlam : lam ∈ S)
    (hy_bd : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ∀ n : ℤ, ‖iteratedFDeriv ℝ j (fun μ ↦ y μ n) lam‖ ≤ M)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (z : ℤ →ᵇ X) (n : ℤ) :
    ‖iteratedFDeriv ℝ i (fun μ ↦ f μ (n, y μ n + z n)) lam -
        iteratedFDeriv ℝ i (fun μ ↦ f μ (n, y μ n)) lam‖ ≤
      C₀ * ε n * highDerivConst i * M ^ i * ‖z‖ := by
  have hK₀ : 0 ≤ C₀ * ε n :=
    (norm_nonneg _).trans (hf_bd 2 0 le_rfl (by omega) zero_le_two lam hlam n 0)
  exact (norm_iteratedFDeriv_comp_add_sub_le hS hi1 hlam hK₀ hM1
    ((hf_cd n).of_le (by norm_cast; omega))
    (fun m l hm2 _ hl x ↦ hf_bd m l hm2 (by omega) hl lam hlam n x)
    (((hy_cd n).contDiffAt (hS.mem_nhds hlam)).of_le (by norm_cast; omega))
    (fun j hj1 _ ↦ hy_bd j hj1 (by omega) n) (z n)).trans
    (mul_le_mul_of_nonneg_left (z.norm_coe_le_norm n)
      (mul_nonneg (mul_nonneg hK₀ (highDerivConst_pos i).le) (by positivity)))

/-- Top-order ($i = k + 1$) discrete Faà di Bruno boundedness estimate with factor `1 + ‖z‖`. -/
theorem norm_iteratedFDeriv_discreteComp_sub_le_top {S : Set E} (hS : IsOpen S) {f : E → ℤ × X → X}
    {y : E → ℤ → X} {ε : ℤ → ℝ} {C₀ M : ℝ} (hM1 : 1 ≤ M) {k : ℕ} (hk : 1 ≤ k)
    (hf_cd : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun p : E × X ↦ f p.1 (n, p.2)) (S ×ˢ univ))
    (hf_bd : ∀ m l : ℕ, 2 ≤ m → m ≤ k + 1 → l ≤ m → ∀ lam ∈ S, ∀ n : ℤ, ∀ x : X,
      ‖mixedPartialFDeriv (m - l) l (fun p : E × X ↦ f p.1 (n, p.2)) lam x‖ ≤ C₀ * ε n)
    (hy_cd : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun lam ↦ y lam n) S) {lam : E}
    (hlam : lam ∈ S)
    (hy_bd : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ∀ n : ℤ, ‖iteratedFDeriv ℝ j (fun μ ↦ y μ n) lam‖ ≤ M)
    (z : ℤ →ᵇ X) (n : ℤ) :
    ‖iteratedFDeriv ℝ (k + 1) (fun μ ↦ f μ (n, y μ n + z n)) lam -
        iteratedFDeriv ℝ (k + 1) (fun μ ↦ f μ (n, y μ n)) lam‖ ≤
      C₀ * ε n * highDerivConst (k + 1) * M ^ (k + 1) * (1 + ‖z‖) := by
  have hK₀ : 0 ≤ C₀ * ε n :=
    (norm_nonneg _).trans (hf_bd 2 0 le_rfl (by omega) zero_le_two lam hlam n 0)
  exact (norm_iteratedFDeriv_comp_add_sub_le_of_top hS (by omega : 2 ≤ k + 1) hlam hK₀ hM1
    (hf_cd n) (fun m l hm2 hm_le hl x ↦ hf_bd m l hm2 hm_le hl lam hlam n x)
    ((hy_cd n).contDiffAt (hS.mem_nhds hlam)) (fun j hj1 hj_le ↦ hy_bd j hj1 hj_le n) (z n)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (z.norm_coe_le_norm n) 1)
      (mul_nonneg (mul_nonneg hK₀ (highDerivConst_pos (k + 1)).le) (by positivity)))

/-- Local neighborhood Faà di Bruno difference bound around $\lambda_* \in S$ ($1 \le i \le k$). -/
theorem exists_const_norm_iteratedFDeriv_discreteComp_sub_le {S : Set E} (hS : IsOpen S)
    {f : E → ℤ × X → X} {y : E → ℤ → X} {ε : ℤ → ℝ} {C₀ M : ℝ} (hM1 : 1 ≤ M) {k : ℕ}
    (hf_cd : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun p : E × X ↦ f p.1 (n, p.2)) (S ×ˢ univ))
    (hf_bd : ∀ m l : ℕ, 2 ≤ m → m ≤ k + 1 → l ≤ m → ∀ lam ∈ S, ∀ n : ℤ, ∀ x : X,
      ‖mixedPartialFDeriv (m - l) l (fun p : E × X ↦ f p.1 (n, p.2)) lam x‖ ≤ C₀ * ε n)
    (hy_cd : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun lam ↦ y lam n) S) {lam_star : E}
    (hlam_star : lam_star ∈ S) {S₀ : Set E} (hS₀_nhds : S₀ ∈ 𝓝 lam_star)
    (hy_bd : ∀ lam ∈ S₀, ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ∀ n : ℤ,
      ‖iteratedFDeriv ℝ j (fun μ ↦ y μ n) lam‖ ≤ M) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∃ U ∈ 𝓝 lam_star, ∃ N > 0, ∀ lam ∈ U, ∀ z : ℤ →ᵇ X, ∀ n : ℤ,
      ‖iteratedFDeriv ℝ i (fun μ ↦ f μ (n, y μ n + z n)) lam -
          iteratedFDeriv ℝ i (fun μ ↦ f μ (n, y μ n)) lam‖ ≤ C₀ * ε n * N * M ^ i * ‖z‖ :=
  ⟨S ∩ S₀, Filter.inter_mem (hS.mem_nhds hlam_star) hS₀_nhds, highDerivConst i,
    highDerivConst_pos i, fun lam ⟨hlamS, hlamS₀⟩ z n ↦
      norm_iteratedFDeriv_discreteComp_sub_le hS hM1 hf_cd hf_bd hy_cd hlamS (hy_bd lam hlamS₀)
        hi1 hik z n⟩
end DiscreteLemma9

section DiscreteCounterexample
private def ceKernel (τ : ℝ) : ℝ := Real.sqrt |τ| / (1 + τ ^ 6)
private lemma continuous_ceKernel : Continuous ceKernel := by
  unfold ceKernel; fun_prop (disch := intro x; positivity)
private lemma ceKernel_nonneg (τ : ℝ) : 0 ≤ ceKernel τ := by unfold ceKernel; positivity
private lemma abs_pow_six (τ : ℝ) : |τ| ^ 6 = τ ^ 6 := by
  calc |τ| ^ 6 = (|τ| ^ 2) ^ 3 := by ring
    _ = (τ ^ 2) ^ 3 := by rw [sq_abs]
    _ = τ ^ 6 := by ring
private lemma ceKernel_le_two_inv_one_add_sq (τ : ℝ) : ceKernel τ ≤ 2 * (1 + τ ^ 2)⁻¹ := by
  unfold ceKernel; rw [div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  rcases le_total |τ| 1 with h1 | h1
  · have hs : Real.sqrt |τ| ≤ 1 := (Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one
    have hτ2 : τ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg τ) h1
    nlinarith [Real.sqrt_nonneg |τ|, show 0 ≤ τ ^ 6 by positivity]
  · have hs : Real.sqrt |τ| ≤ |τ| :=
      (Real.sqrt_le_sqrt (by nlinarith : |τ| ≤ |τ| ^ 2)).trans_eq (Real.sqrt_sq (abs_nonneg τ))
    have hmul : Real.sqrt |τ| * (1 + τ ^ 2) ≤ |τ| * (1 + |τ| ^ 2) := by
      rw [sq_abs]; exact mul_le_mul_of_nonneg_right hs (by positivity)
    linarith [abs_pow_six τ, pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 6),
      pow_le_pow_right₀ h1 (by norm_num : 3 ≤ 6), pow_one |τ|,
      show |τ| * (1 + |τ| ^ 2) = |τ| ^ 1 + |τ| ^ 3 by ring]
private lemma ceKernel_le_one (τ : ℝ) : ceKernel τ ≤ 1 := by
  unfold ceKernel; rw [div_le_one (by positivity)]
  rcases le_total |τ| 1 with h1 | h1
  · linarith [(Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one, show 0 ≤ τ ^ 6 by positivity]
  · have hs : Real.sqrt |τ| ≤ |τ| :=
      (Real.sqrt_le_sqrt (by nlinarith : |τ| ≤ |τ| ^ 2)).trans_eq (Real.sqrt_sq (abs_nonneg τ))
    linarith [abs_pow_six τ, pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 6), pow_one |τ|]
private def cePrim1 (s : ℝ) : ℝ := ∫ τ in (0 : ℝ)..s, ceKernel τ
private lemma hasStrictDerivAt_cePrim1 (s : ℝ) : HasStrictDerivAt cePrim1 (ceKernel s) s :=
  continuous_ceKernel.integral_hasStrictDerivAt 0 s
private lemma contDiff_cePrim1 : ContDiff ℝ 1 cePrim1 :=
  contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasStrictDerivAt_cePrim1 s).hasDerivAt.differentiableAt, by
    rw [show deriv cePrim1 = ceKernel from
      funext fun s ↦ (hasStrictDerivAt_cePrim1 s).hasDerivAt.deriv]; exact continuous_ceKernel⟩
private lemma abs_cePrim1_le_four (s : ℝ) : |cePrim1 s| ≤ 4 := by
  have hint_inv : ∀ a b : ℝ, IntervalIntegrable (fun τ : ℝ ↦ 2 * (1 + τ ^ 2)⁻¹) volume a b :=
    fun a b ↦ ((Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).const_mul 2
      ).intervalIntegrable a b
  have hle_at : ∀ a b : ℝ, a ≤ b →
      (∫ τ in a..b, ceKernel τ) ≤ 2 * (Real.arctan b - Real.arctan a) := fun a b hab ↦
    (intervalIntegral.integral_mono_on hab (continuous_ceKernel.intervalIntegrable a b)
      (hint_inv a b) fun τ _ ↦ ceKernel_le_two_inv_one_add_sq τ).trans_eq (by
        rw [intervalIntegral.integral_const_mul]; simp)
  have hpi : Real.pi < 4 := Real.pi_lt_four
  rcases le_total 0 s with hs | hs
  · have h0 : 0 ≤ cePrim1 s := intervalIntegral.integral_nonneg hs fun τ _ ↦ ceKernel_nonneg τ
    rw [abs_of_nonneg h0]; have h1 : cePrim1 s ≤ _ := hle_at 0 s hs
    rw [Real.arctan_zero, sub_zero] at h1; linarith [Real.arctan_lt_pi_div_two s]
  · have hneg : cePrim1 s = -(∫ τ in s..(0 : ℝ), ceKernel τ) := by
      dsimp only [cePrim1]; rw [intervalIntegral.integral_symm s 0]
    rw [hneg, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hs fun τ _ ↦ ceKernel_nonneg τ)]
    have h1 := hle_at s 0 hs; rw [Real.arctan_zero, zero_sub] at h1
    linarith [Real.neg_pi_div_two_lt_arctan s]
private def cePrim2 (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, cePrim1 s
private lemma hasStrictDerivAt_cePrim2 (u : ℝ) : HasStrictDerivAt cePrim2 (cePrim1 u) u :=
  contDiff_cePrim1.continuous.integral_hasStrictDerivAt 0 u
private lemma contDiff_cePrim2 : ContDiff ℝ 2 cePrim2 := by
  rw [← (by norm_num : ((1 : ℕ) + 1 : ℕ∞ω) = 2), contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasStrictDerivAt_cePrim2 u).hasDerivAt.differentiableAt, ⟨?_, ?_⟩⟩
  · intro h; nomatch h
  · rw [show deriv cePrim2 = cePrim1 from
      funext fun u ↦ (hasStrictDerivAt_cePrim2 u).hasDerivAt.deriv]; exact contDiff_cePrim1
private lemma fderiv_cePrim2_eq (u : ℝ) :
    fderiv ℝ cePrim2 u = (1 : ℝ →L[ℝ] ℝ).smulRight (cePrim1 u) := by
  ext; simp [fderiv_eq_smul_deriv, (hasStrictDerivAt_cePrim2 u).hasDerivAt.deriv]
private lemma norm_iteratedFDeriv_two_cePrim2_le (u : ℝ) : ‖iteratedFDeriv ℝ 2 cePrim2 u‖ ≤ 1 := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  let R1 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  have hcomp : HasFDerivAt (fderiv ℝ cePrim2)
      (R1.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (ceKernel u))) u := by
    rw [funext fderiv_cePrim2_eq]
    exact R1.hasFDerivAt.comp u (hasStrictDerivAt_cePrim1 u).hasDerivAt.hasFDerivAt
  rw [hcomp.fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
  rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ ?_
  change ‖b * (a * ceKernel u)‖ ≤ ‖a‖ * ‖b‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (ceKernel_nonneg u)]
  nlinarith [ceKernel_le_one u, mul_nonneg (abs_nonneg a) (abs_nonneg b)]
private lemma iteratedFDeriv_two_cePrim2 (u : ℝ) :
    iteratedFDeriv ℝ 2 cePrim2 u ![1, 1] = ceKernel u := by
  rw [iteratedFDeriv_two_apply, funext fderiv_cePrim2_eq]
  let R1 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  have hcomp : HasFDerivAt (fun x ↦ R1 (cePrim1 x)) (R1.comp (fderiv ℝ cePrim1 u)) u :=
    R1.hasFDerivAt.comp u (hasStrictDerivAt_cePrim1 u).hasDerivAt.differentiableAt.hasFDerivAt
  change (fderiv ℝ (fun x ↦ R1 (cePrim1 x)) u 1) 1 = ceKernel u
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv,
    (hasStrictDerivAt_cePrim1 u).hasDerivAt.deriv]; simp [R1]
private lemma summable_and_bddAbove_weight_mul_greenKernel (a : ℝ) (ha : 0 ≤ a) (w : ℤ → ℝ)
    (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1) :
    (∀ m : ℤ, Summable (fun n : ℤ ↦ a * w (n - 1) * ‖discreteGreenKernel
      (fun _ : ℤ ↦ expNegOneEquiv ℝ) (fun _ : ℤ ↦ ContinuousLinearMap.id ℝ ℝ) m n‖)) ∧
    BddAbove (Set.range fun m ↦ ∑' n : ℤ, a * w (n - 1) * ‖discreteGreenKernel
      (fun _ : ℤ ↦ expNegOneEquiv ℝ) (fun _ : ℤ ↦ ContinuousLinearMap.id ℝ ℝ) m n‖) := by
  have hED := hasDiscreteExponentialDichotomy_expNegOne ℝ
  have hle : ∀ m n : ℤ, a * w (n - 1) * ‖discreteGreenKernel (fun _ : ℤ ↦ expNegOneEquiv ℝ)
      (fun _ : ℤ ↦ ContinuousLinearMap.id ℝ ℝ) m n‖ ≤ a * ‖discreteGreenKernel
      (fun _ : ℤ ↦ expNegOneEquiv ℝ) (fun _ : ℤ ↦ ContinuousLinearMap.id ℝ ℝ) m n‖ := fun m n ↦ by
    have hwn := hw1 (n - 1); calc a * w (n - 1) * _ ≤ a * 1 * _ := by gcongr
      _ = a * _ := by ring
  have hsum := fun m : ℤ ↦ Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg ha (hw0 (n - 1))) (norm_nonneg _)) (hle m)
    (hED.summable_mul_norm_discreteGreenKernel a m)
  refine ⟨hsum, ⟨a * 1 * ((1 + Real.exp (-1)) / (1 - Real.exp (-1))), fun _ ⟨m, hm⟩ ↦ hm ▸ ?_⟩⟩
  exact ((hsum m).tsum_le_tsum (hle m) (hED.summable_mul_norm_discreteGreenKernel a m)).trans
    (hED.tsum_mul_norm_discreteGreenKernel_le ha m)

/-- Discrete-time counterexample at $k = 1$, $i = k + 1 = 2$ showing that the second parameter
derivative difference of $f_\lambda(n, y^\lambda_n + z_n) - f_\lambda(n, y^\lambda_n)$ cannot
satisfy a uniform Lipschitz bound in $\|\mathbf{z}\|_\infty$ even when all discrete $C^1$-shadowing
hypotheses hold on $X = E = \mathbb{R}$, $S = (-1, 1)$, and $\mathbf{y}^\lambda \equiv 0$. -/
theorem exists_discrete_counterexample_order_two :
    ∃ (A : ℤ → ℝ ≃L[ℝ] ℝ) (P : ℤ → ℝ →L[ℝ] ℝ) (f : ℝ → ℤ × ℝ → ℝ) (y : ℝ → ℤ → ℝ)
      (S : Set ℝ) (c ε : ℤ → ℝ) (C₀ M : ℝ),
      IsOpen S ∧ (0 : ℝ) ∈ S ∧ 0 < C₀ ∧ 1 < M ∧ HasDiscreteExponentialDichotomy A P 1 1 ∧
      (∀ n : ℤ, 0 ≤ c n) ∧
      (∀ lam ∈ S, ∀ n : ℤ, ∀ x₁ x₂ : ℝ, ‖f lam (n, x₁) - f lam (n, x₂)‖ ≤ c n * ‖x₁ - x₂‖) ∧
      (∀ m : ℤ, Summable (fun n : ℤ ↦ c (n - 1) * ‖discreteGreenKernel A P m n‖)) ∧
      BddAbove (Set.range fun m ↦ ∑' n, c (n - 1) * ‖discreteGreenKernel A P m n‖) ∧
      discreteContractionConst A P c < 1 ∧ (∀ n : ℤ, 0 < ε n) ∧
      (∀ m : ℤ, Summable (fun n : ℤ ↦ ε (n - 1) * ‖discreteGreenKernel A P m n‖)) ∧
      BddAbove (Set.range fun m ↦ ∑' n, ε (n - 1) * ‖discreteGreenKernel A P m n‖) ∧
      (∀ lam ∈ S, ∀ n : ℤ, ‖y lam (n + 1) - A n (y lam n) - f lam (n, y lam n)‖ ≤ ε n) ∧
      (∀ n : ℤ, ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞) (fun p : ℝ × ℝ ↦ f p.1 (n, p.2)) (S ×ˢ univ)) ∧
      (∀ m l : ℕ, 2 ≤ m → m ≤ 1 + 1 → l ≤ m → ∀ lam ∈ S, ∀ n : ℤ, ∀ x : ℝ,
        ‖mixedPartialFDeriv (m - l) l (fun p : ℝ × ℝ ↦ f p.1 (n, p.2)) lam x‖ ≤ C₀ * ε n) ∧
      (∀ n : ℤ, ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞) (fun lam ↦ y lam n) S) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ 1 + 1 → ∀ n : ℤ, ∀ lam ∈ S,
        ‖iteratedFDeriv ℝ m (fun μ ↦ y μ (n + 1)) lam -
          (A n : ℝ →L[ℝ] ℝ).compContinuousMultilinearMap (iteratedFDeriv ℝ m (fun μ ↦ y μ n) lam) -
          iteratedFDeriv ℝ m (fun μ ↦ f μ (n, y μ n)) lam‖ ≤ C₀ * ε n) ∧
      (∀ lam ∈ S, ∀ m : ℕ, 1 ≤ m → m ≤ 1 + 1 → ∀ n : ℤ,
        ‖iteratedFDeriv ℝ m (fun μ ↦ y μ n) lam‖ ≤ M) ∧
      ¬ ∃ N > 0, ∀ z : ℤ →ᵇ ℝ, ‖iteratedFDeriv ℝ 2 (fun μ ↦ f μ (0, y μ 0 + z 0)) 0 -
        iteratedFDeriv ℝ 2 (fun μ ↦ f μ (0, y μ 0)) 0‖ ≤ C₀ * ε 0 * N * M ^ 2 * ‖z‖ := by
  let δ : ℝ := 1 / 100; let w_n : ℤ → ℝ := fun n ↦ ((2 : ℝ) ^ n.natAbs)⁻¹
  let A : ℤ → ℝ ≃L[ℝ] ℝ := fun _ ↦ expNegOneEquiv ℝ
  let P : ℤ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let f : ℝ → ℤ × ℝ → ℝ := fun lam p ↦ δ * w_n p.1 * cePrim2 (lam + p.2)
  let y : ℝ → ℤ → ℝ := fun _ _ ↦ 0; let S : Set ℝ := Set.Ioo (-1 : ℝ) 1
  let c : ℤ → ℝ := fun n ↦ 4 * δ * w_n n; let ε : ℤ → ℝ := fun n ↦ 4 * δ * w_n n
  have hw0 : ∀ n, 0 ≤ w_n n := fun n ↦ by change 0 ≤ ((2 : ℝ) ^ n.natAbs)⁻¹; positivity
  have hw1 : ∀ n, w_n n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hc_sb := summable_and_bddAbove_weight_mul_greenKernel (4 * δ) (by dsimp [δ]; positivity)
    w_n hw0 hw1
  have hce2_lip : ∀ u v : ℝ, |cePrim2 u - cePrim2 v| ≤ 4 * |u - v| := fun u v ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ)
      (f := cePrim2) (C := 4) (fun t _ ↦ (hasStrictDerivAt_cePrim2 t).hasDerivAt.differentiableAt)
      (fun t _ ↦ by
        rw [(hasStrictDerivAt_cePrim2 t).hasDerivAt.deriv]; exact abs_cePrim1_le_four t)
      convex_univ (mem_univ v) (mem_univ u)
  refine ⟨A, P, f, y, S, c, ε, 1, 2, isOpen_Ioo, ⟨by norm_num, by norm_num⟩, zero_lt_one,
    by norm_num, hasDiscreteExponentialDichotomy_expNegOne ℝ,
    fun n ↦ by dsimp only [c, δ, w_n]; positivity, ?_, hc_sb.1, hc_sb.2, ?_,
    fun n ↦ by dsimp only [ε, δ, w_n]; positivity, hc_sb.1, hc_sb.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam _ n x₁ x₂; dsimp only [f, c]
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp [δ, w_n]; positivity)]
    have hlip2 : |cePrim2 (lam + x₁) - cePrim2 (lam + x₂)| ≤ 4 * ‖x₁ - x₂‖ := by
      simpa [Real.norm_eq_abs, add_sub_add_left_eq_sub] using hce2_lip (lam + x₁) (lam + x₂)
    calc δ * w_n n * |cePrim2 (lam + x₁) - cePrim2 (lam + x₂)| ≤ δ * w_n n * (4 * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left hlip2 (by dsimp [δ, w_n]; positivity)
      _ = 4 * δ * w_n n * ‖x₁ - x₂‖ := by ring
  · have hED := hasDiscreteExponentialDichotomy_expNegOne ℝ
    have hem1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by positivity)
        (by linarith [Real.add_one_le_exp (1 : ℝ)])
    refine (ciSup_le fun m ↦ ((hc_sb.1 m).tsum_le_tsum (fun n ↦ by
      have hwn := hw1 (n - 1); change 4 * δ * w_n (n - 1) * _ ≤ 4 * δ * _
      calc 4 * δ * w_n (n - 1) * _ ≤ 4 * δ * 1 * _ := by gcongr
        _ = 4 * δ * _ := by ring) (hED.summable_mul_norm_discreteGreenKernel (4 * δ) m)).trans
      (hED.tsum_mul_norm_discreteGreenKernel_le (by dsimp [δ]; positivity) m)).trans_lt ?_
    dsimp only [δ]; rw [mul_one, ← mul_div_assoc, div_lt_iff₀ (by linarith)]; linarith
  · intro lam hlam n; have hmv := hce2_lip lam 0
    rw [show cePrim2 0 = 0 from intervalIntegral.integral_same, sub_zero, sub_zero] at hmv
    have hce_le : |cePrim2 lam| ≤ 4 := by
      have : |lam| ≤ 1 := abs_le.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩; linarith
    dsimp only [y, f, ε]; rw [map_zero, sub_zero, zero_sub, add_zero, norm_neg, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by dsimp [δ, w_n]; positivity)]
    exact (mul_le_mul_of_nonneg_left hce_le (by dsimp [δ, w_n]; positivity)).trans_eq (by ring)
  · intro n; exact (contDiff_const.mul (contDiff_cePrim2.comp (contDiff_fst.add contDiff_snd))
      : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ δ * w_n n * cePrim2 (p.1 + p.2))).contDiffOn
  · intro m l hm2 hm_le hl_le lam _ n x; obtain rfl : m = 2 := by omega
    let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
    have hF_eq : (fun p : ℝ × ℝ ↦ f p.1 (n, p.2)) = (δ * w_n n) • (cePrim2 ∘ L) := by
      ext p; simp [f, L, smul_eq_mul]
    have hF_cd2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ f p.1 (n, p.2)) := by
      rw [hF_eq]; exact (contDiff_const_smul (δ * w_n n)).comp (contDiff_cePrim2.comp L.contDiff)
    have hmix_le := norm_mixedPartialFDeriv_le (a := 2 - l) (b := l) (y₁ := lam) (y₂ := x)
      (by rw [Nat.sub_add_cancel hl_le]; exact hF_cd2.contDiffAt)
    rw [Nat.sub_add_cancel hl_le] at hmix_le
    have hL_norm : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun p ↦ by
      change ‖p.1 + p.2‖ ≤ 2 * ‖p‖
      exact (norm_add_le _ _).trans ((add_le_add (norm_fst_le p) (norm_snd_le p)).trans_eq
        (by ring))
    refine hmix_le.trans ?_
    rw [hF_eq, iteratedFDeriv_const_smul_apply (contDiff_cePrim2.comp L.contDiff).contDiffAt,
      norm_smul, Real.norm_of_nonneg (by dsimp [δ, w_n]; positivity)]
    have hcomp_le := L.norm_iteratedFDeriv_comp_right_le contDiff_cePrim2 (lam, x)
      (le_rfl : (2 : ℕ∞ω) ≤ (2 : ℕ))
    have hH2 := norm_iteratedFDeriv_two_cePrim2_le (L (lam, x))
    calc (δ * w_n n) * ‖iteratedFDeriv ℝ 2 (cePrim2 ∘ L) (lam, x)‖
        ≤ (δ * w_n n) * (‖iteratedFDeriv ℝ 2 cePrim2 (L (lam, x))‖ * ‖L‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcomp_le (by dsimp [δ, w_n]; positivity)
      _ ≤ (δ * w_n n) * (1 * 2 ^ 2) := by gcongr
      _ = 1 * ε n := by dsimp only [ε]; ring
  · intro _; exact contDiffOn_const
  · intro m hm1 hm_le n lam _
    have hf0 : (fun μ : ℝ ↦ f μ (n, y μ n)) = (δ * w_n n) • cePrim2 := by
      ext μ; simp [f, y, smul_eq_mul]
    have hA0 : (A n : ℝ →L[ℝ] ℝ).compContinuousMultilinearMap (0 : ℝ [×m]→L[ℝ] ℝ) = 0 := by
      ext : 1; simp
    change ‖iteratedFDeriv ℝ m (fun _ : ℝ ↦ (0 : ℝ)) lam - (A n : ℝ →L[ℝ] ℝ
      ).compContinuousMultilinearMap (iteratedFDeriv ℝ m (fun _ : ℝ ↦ (0 : ℝ)) lam) -
      iteratedFDeriv ℝ m (fun μ : ℝ ↦ f μ (n, y μ n)) lam‖ ≤ 1 * ε n
    rw [hf0, iteratedFDeriv_const_of_ne (by omega : m ≠ 0) (0 : ℝ)]
    simp only [Pi.zero_apply, hA0, sub_zero, zero_sub, norm_neg]
    have hcd_m : ContDiffAt ℝ (m : ℕ∞) cePrim2 lam := contDiff_cePrim2.contDiffAt.of_le
      (by change ((m : ℕ) : ℕ∞ω) ≤ ((2 : ℕ) : ℕ∞ω); exact_mod_cast (by omega : m ≤ 2))
    rw [iteratedFDeriv_const_smul_apply hcd_m, norm_smul,
      Real.norm_of_nonneg (by dsimp [δ, w_n]; positivity)]
    have hce_m : ‖iteratedFDeriv ℝ m cePrim2 lam‖ ≤ 4 := by
      rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
      · rw [norm_iteratedFDeriv_one, fderiv_cePrim2_eq, ContinuousLinearMap.norm_smulRight_apply,
          norm_one, one_mul, Real.norm_eq_abs]; exact abs_cePrim1_le_four lam
      · exact (norm_iteratedFDeriv_two_cePrim2_le lam).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left hce_m (by dsimp [δ, w_n]; positivity)).trans_eq
      (by dsimp only [ε]; ring)
  · intro lam _ m hm1 _ _; change ‖iteratedFDeriv ℝ m (fun _ : ℝ ↦ (0 : ℝ)) lam‖ ≤ 2
    rw [iteratedFDeriv_const_of_ne (by omega : m ≠ 0) (0 : ℝ), Pi.zero_apply, norm_zero]; norm_num
  · rintro ⟨N, hN_pos, hbd⟩; let K : ℝ := 1 * ε 0 * N * (2 : ℝ) ^ 2
    have hK_pos : 0 < K := by
      dsimp only [K]; rw [show ε 0 = 4 * δ by simp [ε, w_n]]; dsimp only [δ]; positivity
    let r : ℝ := min (1 / 2) ((δ / (2 * K + 1)) ^ 2)
    have hr_pos : 0 < r := lt_min (by norm_num) (sq_pos_of_pos (by dsimp [δ]; positivity))
    have hr_lt_one : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hsqrt_le : Real.sqrt r ≤ δ / (2 * K + 1) :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by dsimp [δ]; positivity))
    have hspec := hbd (BoundedContinuousFunction.const ℤ r)
    rw [norm_const_eq, Real.norm_eq_abs, abs_of_pos hr_pos,
      show (fun μ : ℝ ↦ f μ (0, y μ 0 + BoundedContinuousFunction.const ℤ r 0)) =
        δ • (fun μ ↦ cePrim2 (μ + r)) by ext μ; simp [f, y, w_n, smul_eq_mul],
      show (fun μ : ℝ ↦ f μ (0, y μ 0)) = δ • cePrim2 by ext μ; simp [f, y, w_n, smul_eq_mul]]
      at hspec
    have hev_r : iteratedFDeriv ℝ 2 (δ • (fun μ ↦ cePrim2 (μ + r))) 0 ![1, 1] = δ * ceKernel r := by
      have hcd_sh : ContDiffAt ℝ 2 (fun μ : ℝ ↦ cePrim2 (μ + r)) 0 :=
        (contDiff_cePrim2.comp (contDiff_id.add contDiff_const)).contDiffAt
      rw [iteratedFDeriv_const_smul_apply hcd_sh, smul_apply, smul_eq_mul]
      congr 1; rw [iteratedFDeriv_comp_add_right, zero_add]; exact iteratedFDeriv_two_cePrim2 r
    have hev_0 : iteratedFDeriv ℝ 2 (δ • cePrim2) 0 ![1, 1] = 0 := by
      rw [iteratedFDeriv_const_smul_apply contDiff_cePrim2.contDiffAt]
      simp [iteratedFDeriv_two_cePrim2, ceKernel]
    have hop := (iteratedFDeriv ℝ 2 (δ • (fun μ ↦ cePrim2 (μ + r))) 0 -
      iteratedFDeriv ℝ 2 (δ • cePrim2) 0).le_opNorm ![1, 1]
    rw [show (∏ i : Fin 2, ‖(![1, 1] : Fin 2 → ℝ) i‖) = 1 by simp [Fin.prod_univ_two], mul_one,
      sub_apply, hev_r, hev_0, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by dsimp [δ]; positivity) (ceKernel_nonneg r))] at hop
    have hker_lb : (δ / 2) * Real.sqrt r ≤ δ * ceKernel r := by
      dsimp only [ceKernel]; rw [abs_of_pos hr_pos]
      have hr6 : 1 + r ^ 6 ≤ 2 := by linarith [pow_le_pow_left₀ hr_pos.le hr_lt_one.le 6]
      exact (by ring : (δ / 2) * Real.sqrt r = δ * (Real.sqrt r / 2)).trans_le
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.sqrt_nonneg r)
          (by positivity) hr6) (by dsimp [δ]; positivity))
    have hK_lt : K * Real.sqrt r < δ / 2 := (mul_le_mul_of_nonneg_left hsqrt_le hK_pos.le).trans_lt
      (by rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]
          have : 0 < δ := by dsimp [δ]; positivity
          nlinarith)
    have hupper : K * r < (δ / 2) * Real.sqrt r := by
      conv_lhs => rw [(Real.mul_self_sqrt hr_pos.le).symm]
      exact (by ring : K * (Real.sqrt r * Real.sqrt r) = (K * Real.sqrt r) * Real.sqrt r).trans_lt
        (mul_lt_mul_of_pos_right hK_lt (Real.sqrt_pos.mpr hr_pos))
    exact not_le_of_gt hupper (hker_lb.trans (hop.trans hspec))
end DiscreteCounterexample

/-! ### 6. Discrete $C^k$ Hyers–Ulam stability and infinite-dimensional witness -/
section DiscreteRemark3AndWitness
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
/-- Discrete-time parameterized $C^k$ Hyers–Ulam stability when $x_{n+1} = A_n x_n$ admits a
discrete exponential dichotomy with constants $D, \rho > 0$. -/
theorem contDiffOn_discreteShadowedSol_of_exponentialDichotomy
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {D ρ : ℝ} {f : E → ℤ × X → X} {y : E → ℤ → X}
    {S : Set E} (hS_open : IsOpen S) {c ε : ℝ} {k : ℕ} (hk : 1 ≤ k) {C : ℝ} (hC : 0 < C)
    (hED : HasDiscreteExponentialDichotomy A P D ρ) (hc : 0 ≤ c)
    (hf_lip : ∀ lam ∈ S, ∀ n : ℤ, ∀ x₁ x₂ : X, ‖f lam (n, x₁) - f lam (n, x₂)‖ ≤ c * ‖x₁ - x₂‖)
    (hq : c * D * ((1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ))) < 1) (hε : 0 < ε)
    (hy_pse : ∀ lam ∈ S, ∀ n : ℤ, ‖y lam (n + 1) - A n (y lam n) - f lam (n, y lam n)‖ ≤ ε)
    (hf_cd : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun p : E × X ↦ f p.1 (n, p.2)) (S ×ˢ univ))
    (hf_bd : ∀ i j : ℕ, 2 ≤ i → i ≤ k + 1 → j ≤ i → ∀ lam ∈ S, ∀ n : ℤ, ∀ x : X,
      ‖mixedPartialFDeriv (i - j) j (fun p : E × X ↦ f p.1 (n, p.2)) lam x‖ ≤ C)
    (hy_cd : ∀ n : ℤ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun lam ↦ y lam n) S)
    (hpse_deriv : ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 → ∀ n : ℤ, ∀ lam ∈ S,
      ‖iteratedFDeriv ℝ i (fun μ ↦ y μ (n + 1)) lam -
        (A n : X →L[ℝ] X).compContinuousMultilinearMap (iteratedFDeriv ℝ i (fun μ ↦ y μ n) lam) -
        iteratedFDeriv ℝ i (fun μ ↦ f μ (n, y μ n)) lam‖ ≤ C)
    (hy_loc_bd : ∀ lam₀ ∈ S, ∃ M > 1, ∃ S₀ ∈ 𝓝 lam₀, ∀ lam ∈ S₀, ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
      ∀ n : ℤ, ‖iteratedFDeriv ℝ i (fun μ ↦ y μ n) lam‖ ≤ M) (n : ℤ) :
    ContDiffOn ℝ (k : ℕ∞) (fun lam ↦ discreteShadowedSol A P f y lam n) S := by
  have hC₀_mul : (C / ε) * ε = C := div_mul_cancel₀ C hε.ne'
  exact contDiffOn_discreteShadowedSol hS_open hk (div_pos hC hε) (fun _ ↦ hc) hf_lip
    (hED.summable_mul_norm_discreteGreenKernel c)
    (hED.bddAbove_tsum_mul_norm_discreteGreenKernel hc) (fun _ ↦ hε)
    (hED.summable_mul_norm_discreteGreenKernel ε)
    (hED.bddAbove_tsum_mul_norm_discreteGreenKernel hε.le) hy_pse hf_cd
    (fun i j hi2 hik hj lam hlam m x ↦ by rw [hC₀_mul]; exact hf_bd i j hi2 hik hj lam hlam m x)
    hy_cd (fun i hi1 hik m lam hlam ↦ by rw [hC₀_mul]; exact hpse_deriv i hi1 hik m lam hlam)
    hy_loc_bd ((hED.discreteContractionConst_const_le hc).trans_lt hq) n

/-- Infinite-dimensional non-vacuity witness on $X = \mathbb{N} \to_b \mathbb{R}$, $E = \mathbb{R}$,
and $S = (0, 1)$ for discrete unique shadowing and $C^k$ parameter regularity ($1 \le k$). -/
theorem exists_infiniteDim_discreteCkShadowing_witness (k : ℕ) (hk : 1 ≤ k) :
    ∃ (A : ℤ → (ℕ →ᵇ ℝ) ≃L[ℝ] (ℕ →ᵇ ℝ)) (P : ℤ → (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ))
      (f : ℝ → ℤ × (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)) (y : ℝ → ℤ → (ℕ →ᵇ ℝ)) (S : Set ℝ),
      IsOpen S ∧ (1 / 2 : ℝ) ∈ S ∧
      (∀ lam ∈ S, ∃! x : ℤ → (ℕ →ᵇ ℝ), IsSemilinearDiffSol A (f lam) x ∧
        ∀ n : ℤ, ‖x n - y lam n‖ ≤ (1 * 1 * ((1 + Real.exp (-1)) / (1 - Real.exp (-1)))) /
          (1 - (1 / 4) * 1 * ((1 + Real.exp (-1)) / (1 - Real.exp (-1))))) ∧
      (∀ n : ℤ, ContDiffOn ℝ (k : ℕ∞) (fun lam ↦ discreteShadowedSol A P f y lam n) S) := by
  let A : ℤ → (ℕ →ᵇ ℝ) ≃L[ℝ] (ℕ →ᵇ ℝ) := fun _ ↦ expNegOneEquiv (ℕ →ᵇ ℝ)
  let P : ℤ → (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ (ℕ →ᵇ ℝ)
  let f : ℝ → ℤ × (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ) := fun _ q ↦ (1 / 4 : ℝ) • q.2
  let y : ℝ → ℤ → (ℕ →ᵇ ℝ) := fun lam _ ↦ BoundedContinuousFunction.const ℕ (lam / 2)
  let S : Set ℝ := Set.Ioo (0 : ℝ) 1; have hED := hasDiscreteExponentialDichotomy_expNegOne (ℕ →ᵇ ℝ)
  have hem1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by positivity)
      (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hq : (1 / 4 : ℝ) * 1 * ((1 + Real.exp (-1)) / (1 - Real.exp (-1))) < 1 := by
    rw [mul_one, ← mul_div_assoc, div_lt_iff₀ (by linarith)]; linarith
  have hlip : ∀ lam ∈ S, ∀ n : ℤ, ∀ x₁ x₂ : ℕ →ᵇ ℝ,
      ‖f lam (n, x₁) - f lam (n, x₂)‖ ≤ (1 / 4 : ℝ) * ‖x₁ - x₂‖ := fun _ _ _ x₁ x₂ ↦ by
    dsimp only [f]; rw [← smul_sub (1 / 4 : ℝ), norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hc1 : |3 / 4 - Real.exp (-1)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Real.exp_pos (-1)], by linarith [Real.exp_pos (-1)]⟩
  have hstep_const : ∀ u : ℝ, BoundedContinuousFunction.const ℕ (u / 2) -
      expNegOneEquiv (ℕ →ᵇ ℝ) (BoundedContinuousFunction.const ℕ (u / 2)) -
      (1 / 4 : ℝ) • BoundedContinuousFunction.const ℕ (u / 2) =
      BoundedContinuousFunction.const ℕ ((3 / 4 - Real.exp (-1)) * (u / 2)) := fun u ↦ by
    have hexp : expNegOneEquiv (ℕ →ᵇ ℝ) (BoundedContinuousFunction.const ℕ (u / 2)) =
        Real.exp (-1) • BoundedContinuousFunction.const ℕ (u / 2) := rfl
    rw [hexp]; ext j; simp; ring
  have hpse : ∀ lam ∈ S, ∀ n : ℤ,
      ‖y lam (n + 1) - A n (y lam n) - f lam (n, y lam n)‖ ≤ 1 := fun lam hlam _ ↦ by
    dsimp only [y, A, f]; rw [hstep_const lam, norm_const_eq, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hc1 (abs_le.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩)
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hconst_bound : ∀ u : ℝ, ‖BoundedContinuousFunction.const ℕ (u / 2)‖ ≤ ‖u‖ := fun u ↦ by
    rw [norm_const_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith [abs_nonneg u]
  let L_y : ℝ →L[ℝ] (ℕ →ᵇ ℝ) :=
    { toFun := fun lam ↦ BoundedContinuousFunction.const ℕ (lam / 2)
      map_add' := fun a b ↦ by ext j; simp [add_div]
      map_smul' := fun r a ↦ by ext j; simp [mul_div_assoc]
      cont := LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
          show BoundedContinuousFunction.const ℕ (a / 2) -
            BoundedContinuousFunction.const ℕ (b / 2) =
            BoundedContinuousFunction.const ℕ ((a - b) / 2) by ext j; simp [sub_div]]
        exact hconst_bound (a - b)) }
  have hLy_norm : ‖L_y‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun lam ↦
    (hconst_bound lam).trans_eq (one_mul _).symm
  let L_f : (ℝ × (ℕ →ᵇ ℝ)) →L[ℝ] (ℕ →ᵇ ℝ) := (1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ (ℕ →ᵇ ℝ)
  let L_f1 : ℝ →L[ℝ] (ℕ →ᵇ ℝ) := ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (ℕ →ᵇ ℝ)).comp L_y
  refine ⟨A, P, f, y, S, isOpen_Ioo, ⟨by norm_num, by norm_num⟩,
    existsUnique_isSemilinearDiffSol_of_exponentialDichotomy hED (by norm_num) hlip hq
      zero_lt_one hpse,
    fun n ↦ contDiffOn_discreteShadowedSol_of_exponentialDichotomy isOpen_Ioo hk zero_lt_one hED
      (by norm_num) hlip hq zero_lt_one hpse (fun _ ↦ L_f.contDiff.contDiffOn)
      (fun i j hi2 _ hj lam _ _ x ↦ by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hi2
        change ‖mixedPartialFDeriv (i - j) j L_f lam x‖ ≤ 1
        refine (norm_mixedPartialFDeriv_le L_f.contDiff.contDiffAt).trans ?_
        rw [Nat.sub_add_cancel hj, hd, L_f.iteratedFDeriv_add_two d (lam, x), norm_zero]
        exact zero_le_one) (fun _ ↦ L_y.contDiff.contDiffOn)
      (fun i hi1 _ m lam _ ↦ by
        rcases eq_or_ne i 1 with rfl | hi1'
        · refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v ↦ ?_
          rw [one_mul, sub_apply, sub_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe,
            Function.comp_apply]; simp only [iteratedFDeriv_one_apply]
          rw [show fderiv ℝ (fun μ : ℝ ↦ y μ (m + 1)) lam = L_y from L_y.fderiv,
            show fderiv ℝ (fun μ : ℝ ↦ f μ (m, y μ m)) lam = L_f1 from L_f1.fderiv]
          change ‖L_y (v 0) - A m (L_y (v 0)) - L_f1 (v 0)‖ ≤ ∏ j, ‖v j‖
          rw [show L_y (v 0) - A m (L_y (v 0)) - L_f1 (v 0) = _ from hstep_const (v 0),
            norm_const_eq, Real.norm_eq_abs, abs_mul, abs_div,
            abs_of_pos (two_pos : (0 : ℝ) < 2), Fin.prod_univ_one, Real.norm_eq_abs]
          exact (mul_le_mul hc1 (by linarith [abs_nonneg (v 0)]) (by positivity)
            zero_le_one).trans_eq (one_mul _)
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
          change ‖iteratedFDeriv ℝ i (L_y : ℝ → (ℕ →ᵇ ℝ)) lam - (A m : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ)
            ).compContinuousMultilinearMap (iteratedFDeriv ℝ i (L_y : ℝ → (ℕ →ᵇ ℝ)) lam) -
            iteratedFDeriv ℝ i (L_f1 : ℝ → (ℕ →ᵇ ℝ)) lam‖ ≤ 1
          rw [hd, L_y.iteratedFDeriv_add_two d lam, L_f1.iteratedFDeriv_add_two d lam,
            show (A m : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ)).compContinuousMultilinearMap
              (0 : ℝ [×d + 2]→L[ℝ] (ℕ →ᵇ ℝ)) = 0 by ext v; simp]; simp)
      (fun _ _ ↦ ⟨2, by norm_num, univ, univ_mem, fun lam _ i hi1 _ _ ↦ by
        change ‖iteratedFDeriv ℝ i (L_y : ℝ → (ℕ →ᵇ ℝ)) lam‖ ≤ 2
        exact ((L_y.norm_iteratedFDeriv_le_norm hi1 lam).trans hLy_norm).trans (by norm_num)⟩) n⟩
end DiscreteRemark3AndWitness
end Papers.arxiv_2302_12603
end
