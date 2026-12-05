module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenzheng Guo, Jing Zhao, Qiao-Li Dong, "A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems",
arXiv:2307.05287 (v1), https://arxiv.org/abs/2307.05287. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2307_05287.Estimators
public import Papers.arxiv_2307_05287.Minibatch

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# SARAH Variance Reduction Bounds (Appendix B and Proposition 3.1)

Formalizes the SARAH variance-reduction analysis for STiBPALM from Chenzheng Guo, Jing Zhao, and
Qiao-Li Dong, *"A stochastic two-step inertial Bregman proximal alternating linearized minimization
algorithm for nonconvex and nonsmooth problems"*, `arXiv:2307.05287v1` (Proposition 3.1 and
Appendix B, Lemmas B.1–B.3), under standard Lean axioms.

## Source correspondence (`arXiv:2307.05287v1`)

- Section 3, Definition 3.3: `sarahSampleSpace`, `sarahSampleWeight`,
  `IsSARAHRun`.
- Appendix B, `(B.1)`: `sarahV`, `vUpsilon_sarahV_succ`, `vGamma_sarahV_succ`.
- Appendix B, Lemma B.1 (`\label{lem54}`, `(B.2)`–`(B.5)`): `sarah_mse_x_bound`,
  `sarah_mse_y_bound`, `sarah_mse_bound`, `sarah_l1_bound` (with the typographical index misprint
  `(u_k, y_k)` / `(x_{k+1}, v_k)` on the RHS of Lemma B.1 corrected to `k - 1`, matching `(B.1)`).
- Appendix B, Lemma B.2 (`\label{lem55}`, `(B.6)`): `sarah_geom_decay`.
- Appendix B, Lemma B.3: `sarah_estimator_conv`.
- Section 3, Proposition 3.1 (`\label{pro1}`, SARAH part): `isVarianceReducedEstimator_sarah`.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2307_05287

/-! ### 1. SARAH Sampling Space, Variance-Tracking Vector, and Execution Predicate -/

/-- Finite sample space `{true, false} × powersetCard b univ` encoding the independent
Bernoulli(`1 / p`) full-gradient refresh indicator (`true` iff `p_k = 0`) together with a
uniformly drawn `b`-element minibatch of `Fin n`. -/
def sarahSampleSpace (n b : ℕ) : Finset (Bool × Finset (Fin n)) :=
  ({true, false} : Finset Bool) ×ˢ Finset.powersetCard b (Finset.univ : Finset (Fin n))

/-- Definitional unfolding of `sarahSampleSpace`. -/
theorem sarahSampleSpace_def (n b : ℕ) : sarahSampleSpace n b =
    ({true, false} : Finset Bool) ×ˢ Finset.powersetCard b (Finset.univ : Finset (Fin n)) := by rfl

/-- Sampling probability weight on `sarahSampleSpace n b`: `(1 / p) * |P|⁻¹` on `a.1 = true`
(full gradient) and `(1 - 1 / p) * |P|⁻¹` on `a.1 = false` (recursive minibatch step). -/
noncomputable def sarahSampleWeight (n b : ℕ) (p : ℝ) (a : Bool × Finset (Fin n)) : ℝ :=
  (if a.1 then 1 / p else 1 - 1 / p) *
    ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card : ℝ)⁻¹

/-- Definitional unfolding of `sarahSampleWeight`. -/
theorem sarahSampleWeight_def (n b : ℕ) (p : ℝ) (a : Bool × Finset (Fin n)) :
    sarahSampleWeight n b p a = (if a.1 then 1 / p else 1 - 1 / p) *
      ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card : ℝ)⁻¹ := by rfl

section SARAHVector

variable {n : ℕ} {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey] {Ω : Type*}
  (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
  (z : ℕ → Ω → BlockSpace Ex Ey) (estX : ℕ → Ω → Ex) (estY : ℕ → Ω → Ey)

/-- Two-component SARAH variance-tracking vector `sarahV` (`s = 2`):
`sarahV 0 _ _ = 0`, `sarahV (k + 1) 0 ω = ‖estX k ω - ∇_x H(u_k ω, y_k ω)‖`, and
`sarahV (k + 1) 1 ω = ‖estY k ω - ∇_y H(x_{k+1} ω, v_k ω)‖`. -/
noncomputable def sarahV : ℕ → Fin 2 → Ω → ℝ
  | 0, _, _ => 0
  | k + 1, i, ω => if i.val = 0 then
      ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖
    else
      ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖

@[simp, grind =] theorem sarahV_zero (i : Fin 2) (ω : Ω) :
    sarahV P sched z estX estY 0 i ω = 0 := by rfl

@[simp, grind =] theorem sarahV_succ_zero (k : ℕ) (ω : Ω) :
    sarahV P sched z estX estY (k + 1) 0 ω =
      ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ := by rfl

@[simp, grind =] theorem sarahV_succ_one (k : ℕ) (ω : Ω) :
    sarahV P sched z estX estY (k + 1) 1 ω =
      ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖ := by rfl

/-- Pointwise nonnegativity `0 ≤ sarahV P sched z estX estY k i ω`. -/
theorem sarahV_nonneg (k : ℕ) (i : Fin 2) (ω : Ω) : 0 ≤ sarahV P sched z estX estY k i ω := by
  cases k with | zero => exact le_rfl | succ k => fin_cases i <;> exact norm_nonneg _

@[simp, grind =] theorem vUpsilon_sarahV_zero (ω : Ω) :
    vUpsilon 2 (sarahV P sched z estX estY) 0 ω = 0 := by simp [vUpsilon_def]

@[simp, grind =] theorem vUpsilon_sarahV_succ (k : ℕ) (ω : Ω) :
    vUpsilon 2 (sarahV P sched z estX estY) (k + 1) ω =
      ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ^ 2 +
        ‖estY k ω -
          P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖ ^ 2 := by
  rw [vUpsilon_def, Fin.sum_univ_two, sarahV_succ_zero, sarahV_succ_one]

@[simp, grind =] theorem vGamma_sarahV_zero (ω : Ω) :
    vGamma 2 (sarahV P sched z estX estY) 0 ω = 0 := by simp [vGamma_def]

@[simp, grind =] theorem vGamma_sarahV_succ (k : ℕ) (ω : Ω) :
    vGamma 2 (sarahV P sched z estX estY) (k + 1) ω =
      ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ +
        ‖estY k ω -
          P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖ := by
  rw [vGamma_def, Fin.sum_univ_two, sarahV_succ_zero, sarahV_succ_one]

end SARAHVector

/-- Execution predicate for a bounded STiBPALM trajectory driven by the SARAH gradient estimator
(Definition 3.3 and Proposition 3.1). At `k = 0` both `estX 0` and `estY 0` equal the exact full
partial gradients; at `k + 1` each block independently refreshes to the full gradient with
probability `1 / p` (`px/py = 0`) and otherwise applies the recursive minibatch difference with
uniform `b`-element subsets `Ix (k + 1)`, `Iy (k + 1)` independent of `ℱ (k + 1)` and `ℱx (k + 1)`
respectively. -/
structure IsSARAHRun {n : ℕ} {Ex Ey : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (b : ℕ) (p : ℝ) (ℱ ℱx : Filtration ℕ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : ℕ → Ω → BlockSpace Ex Ey) (estX : ℕ → Ω → Ex) (estY : ℕ → Ω → Ey)
    (px py : ℕ → Ω → ℕ) (Ix Iy : ℕ → Ω → Finset (Fin n)) (M : ℝ) : Prop where
  /-- Nonempty minibatch size `1 ≤ b`. -/
  hb1 : 1 ≤ b
  /-- Minibatch size bounded by sample count `b ≤ n`. -/
  hbn : b ≤ n
  /-- Refresh parameter satisfies `1 ≤ p` (so `1 / p ∈ (0, 1]`). -/
  hp : 1 ≤ p
  /-- Strict positivity of the Lipschitz modulus `M > 0`. -/
  hM_pos : 0 < M
  /-- The intermediate filtration `ℱx k` contains `ℱ k`. -/
  hℱ_le_ℱx : ∀ k, ℱ k ≤ ℱx k
  /-- The intermediate filtration `ℱx k` is contained in `ℱ (k + 1)`. -/
  hℱx_le_succ : ∀ k, ℱx k ≤ ℱ (k + 1)
  /-- The iterate process `z` is strongly adapted to `ℱ`. -/
  adapted_z : StronglyAdapted ℱ z
  /-- The updated `x`-block `x_{k+1}` is `ℱx k`-strongly measurable. -/
  sm_x_succ_ℱx : ∀ k, StronglyMeasurable[ℱx k] (fun ω ↦ (z (k + 1) ω).fst)
  /-- `estX k` is `ℱ (k + 1)`-strongly measurable. -/
  sm_estX : ∀ k, StronglyMeasurable[ℱ (k + 1)] (estX k)
  /-- `estY k` is `ℱ (k + 1)`-strongly measurable. -/
  sm_estY : ∀ k, StronglyMeasurable[ℱ (k + 1)] (estY k)
  /-- Exact full partial gradient initialization in `x` at `k = 0`. -/
  estX_zero : ∀ ω, estX 0 ω = P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) 0) (z 0 ω).snd
  /-- Exact full partial gradient initialization in `y` at `k = 0`. -/
  estY_zero : ∀ ω, estY 0 ω = P.fullGradHY (z 1 ω).fst (extrapY sched (fun m ↦ (z m ω).snd) 0)
  /-- SARAH recursive update in `x` at step `k + 1`. -/
  estX_succ : ∀ k ω, estX (k + 1) ω = sarahGradXStep P.gradHX b (px (k + 1) ω) (Ix (k + 1) ω)
    (extrapX sched (fun m ↦ (z m ω).fst) (k + 1)) (extrapX sched (fun m ↦ (z m ω).fst) k)
    (z (k + 1) ω).snd (z k ω).snd (estX k ω)
  /-- SARAH recursive update in `y` at step `k + 1`. -/
  estY_succ : ∀ k ω, estY (k + 1) ω = sarahGradYStep P.gradHY b (py (k + 1) ω) (Iy (k + 1) ω)
    (z (k + 2) ω).fst (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) (k + 1))
    (extrapY sched (fun m ↦ (z m ω).snd) k) (estY k ω)
  /-- Almost-sure membership of the `x`-block sample `(px (k + 1) = 0, Ix (k + 1))`. -/
  sampleX_mem : ∀ k, ∀ᵐ ω ∂μ, (decide (px (k + 1) ω = 0), Ix (k + 1) ω) ∈ sarahSampleSpace n b
  /-- Measurability of the `x`-block sample fiber events. -/
  sampleX_meas : ∀ k, ∀ a ∈ sarahSampleSpace n b,
    MeasurableSet[mΩ] {ω | (decide (px (k + 1) ω = 0), Ix (k + 1) ω) = a}
  /-- Independence of the `x`-block sample at step `k + 1` from `ℱ (k + 1)`. -/
  sampleX_indep : ∀ k, ∀ a ∈ sarahSampleSpace n b, ∀ A, MeasurableSet[ℱ (k + 1)] A →
    μ (A ∩ {ω | (decide (px (k + 1) ω = 0), Ix (k + 1) ω) = a}) =
      μ A * μ {ω | (decide (px (k + 1) ω = 0), Ix (k + 1) ω) = a}
  /-- Exact sampling probability law of `(px (k + 1) = 0, Ix (k + 1))`. -/
  sampleX_prob : ∀ k, ∀ a ∈ sarahSampleSpace n b,
    μ.real {ω | (decide (px (k + 1) ω = 0), Ix (k + 1) ω) = a} = sarahSampleWeight n b p a
  /-- Almost-sure membership of the `y`-block sample `(py (k + 1) = 0, Iy (k + 1))`. -/
  sampleY_mem : ∀ k, ∀ᵐ ω ∂μ, (decide (py (k + 1) ω = 0), Iy (k + 1) ω) ∈ sarahSampleSpace n b
  /-- Measurability of the `y`-block sample fiber events. -/
  sampleY_meas : ∀ k, ∀ a ∈ sarahSampleSpace n b,
    MeasurableSet[mΩ] {ω | (decide (py (k + 1) ω = 0), Iy (k + 1) ω) = a}
  /-- Independence of the `y`-block sample at step `k + 1` from `ℱx (k + 1)`. -/
  sampleY_indep : ∀ k, ∀ a ∈ sarahSampleSpace n b, ∀ A, MeasurableSet[ℱx (k + 1)] A →
    μ (A ∩ {ω | (decide (py (k + 1) ω = 0), Iy (k + 1) ω) = a}) =
      μ A * μ {ω | (decide (py (k + 1) ω = 0), Iy (k + 1) ω) = a}
  /-- Exact sampling probability law of `(py (k + 1) = 0, Iy (k + 1))`. -/
  sampleY_prob : ∀ k, ∀ a ∈ sarahSampleSpace n b,
    μ.real {ω | (decide (py (k + 1) ω = 0), Iy (k + 1) ω) = a} = sarahSampleWeight n b p a
  /-- Boundedness of the trajectory and extrapolated points in a product set `B₁ × B₂` on which
  each component gradient `∇H_i` is `M`-Lipschitz. -/
  bdd_lip : ∃ (B₁ : Set Ex) (B₂ : Set Ey), Bornology.IsBounded B₁ ∧ Bornology.IsBounded B₂ ∧
    (∀ k ω, (z k ω).fst ∈ B₁ ∧ (z k ω).snd ∈ B₂ ∧
      extrapX sched (fun m ↦ (z m ω).fst) k ∈ B₁ ∧ extrapY sched (fun m ↦ (z m ω).snd) k ∈ B₂) ∧
    (∀ i : Fin n, ∀ z₁ ∈ {w : BlockSpace Ex Ey | w.fst ∈ B₁ ∧ w.snd ∈ B₂},
      ∀ z₂ ∈ {w : BlockSpace Ex Ey | w.fst ∈ B₁ ∧ w.snd ∈ B₂},
        ‖mkBlock (P.gradHX i z₁.fst z₁.snd) (P.gradHY i z₁.fst z₁.snd) -
          mkBlock (P.gradHX i z₂.fst z₂.snd) (P.gradHY i z₂.fst z₂.snd)‖ ≤ M * ‖z₁ - z₂‖)

/-! ### 2. Deterministic SARAH Minibatch, Extrapolation, and Conditional-Step Helpers -/

section GenericHelpers

private lemma integrable_norm_and_sq_of_bdd {Ω E : Type*} [SeminormedAddCommGroup E]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ) {f : Ω → E}
    (hf_sm : StronglyMeasurable[m] f) {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C) :
    Integrable (fun ω ↦ ‖f ω‖) μ ∧ Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := by
  have hm' := (hf_sm.mono hm).aestronglyMeasurable (μ := μ)
  exact ⟨(integrable_const (max C 0)).mono' hm'.norm (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (hC ω).trans (le_max_left _ _)),
    (integrable_const ((max C 0) ^ 2)).mono' (hm'.norm.pow 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hC ω).trans (le_max_left _ _)) 2)⟩

private lemma norm_sum_finset_le_n_mul {F : Type*} [SeminormedAddCommGroup F] {n : ℕ}
    (T : Finset (Fin n)) (f : Fin n → F) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖∑ i ∈ T, f i‖ ≤ (n : ℝ) * B := by
  refine (norm_sum_le T f).trans ((Finset.sum_le_sum fun i _ ↦ hf i).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (T.card_le_univ.trans_eq (Fintype.card_fin n))) hB

private lemma avg_fin_norm_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (hn : 0 < n) (f : Fin n → F) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, f i‖ ≤ B := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  exact (mul_le_mul_of_nonneg_left (norm_sum_finset_le_n_mul Finset.univ f hB hf)
    (by positivity)).trans_eq (by field_simp [hn_pos.ne'])

private lemma avg_sarah_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b n : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (e : E) (d : Fin n → E) :
    ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card : ℝ)⁻¹ *
      ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)),
        ‖e + ((b : ℝ)⁻¹ • ∑ i ∈ B, d i - (n : ℝ)⁻¹ • ∑ j : Fin n, d j)‖ ^ 2 ≤
      ‖e‖ ^ 2 + (n : ℝ)⁻¹ * ∑ j : Fin n, ‖d j‖ ^ 2 := by
  let S := Finset.powersetCard b (Finset.univ : Finset (Fin n))
  let gBar : E := (n : ℝ)⁻¹ • ∑ j : Fin n, d j
  let gB : Finset (Fin n) → E := fun B ↦ (b : ℝ)⁻¹ • ∑ i ∈ B, d i
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_powersetCard_univ_pos hbn)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hsum_gB : ∑ B ∈ S, gB B = (S.card : ℝ) • gBar := by
    have havg : (S.card : ℝ)⁻¹ • ∑ B ∈ S, gB B = gBar := avg_powersetCard_sum_eq hb1 hbn d
    rw [← havg, smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]
  have heq : (S.card : ℝ)⁻¹ * ∑ B ∈ S, ‖e + (gB B - gBar)‖ ^ 2 =
      ‖e‖ ^ 2 - ‖gBar‖ ^ 2 + (S.card : ℝ)⁻¹ * ∑ B ∈ S, ‖gB B‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun B _ ↦ (by
        rw [show e + (gB B - gBar) = (e - gBar) + gB B by abel, norm_add_sq_real, norm_sub_sq_real]
        ring : ‖e + (gB B - gBar)‖ ^ 2 =
          (‖e‖ ^ 2 + ‖gBar‖ ^ 2 - 2 * ⟪e, gBar⟫_ℝ) + ‖gB B‖ ^ 2 + 2 * ⟪e - gBar, gB B⟫_ℝ),
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← inner_sum, hsum_gB, real_inner_smul_right (x := e - gBar),
      inner_sub_left, real_inner_self_eq_norm_sq]
    field_simp [hS_pos.ne']; ring
  have hbound : (S.card : ℝ)⁻¹ * ∑ B ∈ S, ‖gB B‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖d j‖ ^ 2 := by
    rw [← show (S.card : ℝ)⁻¹ * ∑ B ∈ S, ((b : ℝ)⁻¹ * ∑ i ∈ B, ‖d i‖ ^ 2) =
        (n : ℝ)⁻¹ * ∑ j : Fin n, ‖d j‖ ^ 2 by
      simpa only [smul_eq_mul] using avg_powersetCard_sum_eq (E := ℝ) hb1 hbn (fun j ↦ ‖d j‖ ^ 2)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B hB ↦ ?_) (inv_nonneg.mpr hS_pos.le)
    have hsq : ‖∑ i ∈ B, d i‖ ^ 2 ≤ (b : ℝ) * ∑ i ∈ B, ‖d i‖ ^ 2 := by
      simpa [(Finset.mem_powersetCard.mp hB).2] using (pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_le B d) 2).trans (sq_sum_le_card_mul_sum_sq (s := B) (f := fun i ↦ ‖d i‖))
    rw [show gB B = (b : ℝ)⁻¹ • ∑ i ∈ B, d i from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), mul_pow]
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by field_simp [hb_pos.ne'])
  change (S.card : ℝ)⁻¹ * ∑ B ∈ S, ‖e + (gB B - gBar)‖ ^ 2 ≤ _
  rw [heq]; linarith [sq_nonneg ‖gBar‖]

private lemma sum_sq_norm_avg_le {E : Type*} [SeminormedAddCommGroup E] {n : ℕ} (hn : 0 < n)
    (d : Fin n → E) {Bnd : ℝ} (hd : ∀ j : Fin n, ‖d j‖ ≤ Bnd) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, ‖d j‖ ^ 2 ≤ Bnd ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ j : Fin n, ‖d j‖ ^ 2 ≤ (n : ℝ) * Bnd ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ pow_le_pow_left₀ (norm_nonneg _) (hd j) 2
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hn_pos.ne'])

private lemma avg_sarah_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b n : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (e : E) (d : Fin n → E)
    {Bnd : ℝ} (hBnd : 0 ≤ Bnd) (hd : ∀ j : Fin n, ‖d j‖ ≤ Bnd) :
    ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card : ℝ)⁻¹ *
      ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)),
        ‖e + ((b : ℝ)⁻¹ • ∑ i ∈ B, d i - (n : ℝ)⁻¹ • ∑ j : Fin n, d j)‖ ≤ ‖e‖ + Bnd := by
  let S := Finset.powersetCard b (Finset.univ : Finset (Fin n))
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_powersetCard_univ_pos hbn)
  let f B := ‖e + ((b : ℝ)⁻¹ • ∑ i ∈ B, d i - (n : ℝ)⁻¹ • ∑ j : Fin n, d j)‖
  have hcs : ((S.card : ℝ)⁻¹ * ∑ B ∈ S, f B) ^ 2 ≤ (S.card : ℝ)⁻¹ * ∑ B ∈ S, (f B) ^ 2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := S) (f := f))
      (sq_nonneg _)).trans_eq (by field_simp [hS_pos.ne'])
  refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg e) hBnd)
  nlinarith [hcs.trans (avg_sarah_sq_le hb1 hbn e d), sum_sq_norm_avg_le (by omega) d hd,
    norm_nonneg e]

private lemma sum_sarahSampleSpace_eq {n b : ℕ} (p : ℝ) (f : Bool × Finset (Fin n) → ℝ)
    (hf_true : ∀ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)), f (true, B) = 0) :
    ∑ a ∈ sarahSampleSpace n b, sarahSampleWeight n b p a * f a =
      (1 - 1 / p) * (((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card : ℝ)⁻¹ *
        ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)), f (false, B)) := by
  rw [sarahSampleSpace_def, Finset.sum_product]
  simp only [Finset.sum_pair (by decide : (true : Bool) ≠ false), sarahSampleWeight_def, ↓reduceIte,
    Bool.false_eq_true]
  rw [Finset.sum_eq_zero fun B hB ↦ by rw [hf_true B hB, mul_zero], zero_add]
  simp_rw [mul_assoc, ← Finset.mul_sum]

private lemma sarah_step_condExp_bounds {Ω E : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {S_rv : Ω → Bool × Finset (Fin n)} {e_new e_old : Ω → E} {d : Fin n → Ω → E} {Bnd : Ω → ℝ}
    (hS_mem : ∀ᵐ ω ∂μ, S_rv ω ∈ sarahSampleSpace n b)
    (hS_meas : ∀ a ∈ sarahSampleSpace n b, MeasurableSet[mΩ] {ω | S_rv ω = a})
    (hS_indep : ∀ a ∈ sarahSampleSpace n b, ∀ A, MeasurableSet[m] A →
      μ (A ∩ {ω | S_rv ω = a}) = μ A * μ {ω | S_rv ω = a})
    (hS_prob : ∀ a ∈ sarahSampleSpace n b, μ.real {ω | S_rv ω = a} = sarahSampleWeight n b p a)
    (hrec : ∀ ω, e_new ω = if (S_rv ω).1 then 0
      else e_old ω + ((b : ℝ)⁻¹ • ∑ i ∈ (S_rv ω).2, d i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, d j ω))
    (he_sm : StronglyMeasurable[m] e_old) (hd_sm : ∀ i, StronglyMeasurable[m] (d i))
    {Ce Cd : ℝ} (hCe : ∀ ω, ‖e_old ω‖ ≤ Ce) (hCd : ∀ i ω, ‖d i ω‖ ≤ Cd)
    (hBnd_nn : ∀ ω, 0 ≤ Bnd ω) (hBnd : ∀ i ω, ‖d i ω‖ ≤ Bnd ω) :
    μ[fun ω ↦ ‖e_new ω‖ ^ 2 | m] ≤ᵐ[μ] (fun ω ↦ (1 - 1 / p) * (‖e_old ω‖ ^ 2 + (Bnd ω) ^ 2)) ∧
    μ[fun ω ↦ ‖e_new ω‖ | m] ≤ᵐ[μ] (fun ω ↦ Real.sqrt (1 - 1 / p) * (‖e_old ω‖ + Bnd ω)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1p : 0 ≤ 1 - 1 / p := by linarith [(div_le_one hp_pos).mpr hp]
  have h1p_le_sqrt : 1 - 1 / p ≤ Real.sqrt (1 - 1 / p) := (Real.sqrt_sq h1p).symm.le.trans
    (Real.sqrt_le_sqrt (by nlinarith [div_nonneg zero_le_one hp_pos.le]))
  let br : Bool × Finset (Fin n) → Ω → E := fun a ω ↦
    if a.1 then 0 else e_old ω + ((b : ℝ)⁻¹ • ∑ i ∈ a.2, d i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, d j ω)
  have hrec' : ∀ ω, e_new ω = br (S_rv ω) ω := fun ω ↦ by dsimp only [br]; rw [hrec ω]
  have hbr_sm : ∀ a, StronglyMeasurable[m] (br a) := fun a ↦ by
    dsimp only [br]; cases a.1 with
    | true => simpa only [↓reduceIte] using (stronglyMeasurable_const (b := (0 : E)))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact he_sm.add (((Finset.stronglyMeasurable_fun_sum a.2 fun i _ ↦ hd_sm i).const_smul _).sub
        ((Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hd_sm j).const_smul _))
  have hbr_int : ∀ a, Integrable (fun ω ↦ ‖br a ω‖) μ ∧ Integrable (fun ω ↦ ‖br a ω‖ ^ 2) μ :=
    fun a ↦ integrable_norm_and_sq_of_bdd hm (hbr_sm a)
      (C := max Ce 0 + ((b : ℝ)⁻¹ + (n : ℝ)⁻¹) * (n : ℝ) * max Cd 0) fun ω ↦ by
        dsimp only [br]; cases a.1 with
        | true => simp only [↓reduceIte, norm_zero]; positivity
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hT : ∀ (c : ℝ) (_ : 0 ≤ c) (T : Finset (Fin n)),
              ‖c • ∑ i ∈ T, d i ω‖ ≤ c * ((n : ℝ) * max Cd 0) := fun c hc T ↦ by
            rw [norm_smul, Real.norm_of_nonneg hc]
            exact mul_le_mul_of_nonneg_left (norm_sum_finset_le_n_mul T (fun i ↦ d i ω)
              (le_max_right Cd 0) fun i ↦ (hCd i ω).trans (le_max_left _ _)) hc
          linarith [(norm_add_le _ _).trans (add_le_add ((hCe ω).trans (le_max_left Ce 0))
            ((norm_sub_le _ _).trans (add_le_add (hT _ (inv_nonneg.mpr (Nat.cast_nonneg b)) a.2)
              (hT _ (inv_nonneg.mpr (Nat.cast_nonneg n)) Finset.univ))))]
  simp_rw [hrec']; refine ⟨?_, ?_⟩
  · refine (condExp_finset_indep_eq_sum hm hS_mem hS_meas hS_indep hS_prob
      (g := fun a ω ↦ ‖br a ω‖ ^ 2) (fun a _ ↦ (hbr_sm a).norm.pow 2)
      (fun a _ ↦ (hbr_int a).2)).mono fun ω hω ↦ ?_
    dsimp only at hω ⊢
    rw [hω, sum_sarahSampleSpace_eq p (fun a ↦ ‖br a ω‖ ^ 2) (fun _ _ ↦ by simp [br])]
    simp only [br, Bool.false_eq_true, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left ((avg_sarah_sq_le hb1 hbn (e_old ω) (fun i ↦ d i ω)).trans
      (add_le_add le_rfl (sum_sq_norm_avg_le (by omega) (fun j ↦ d j ω) (fun j ↦ hBnd j ω)))) h1p
  · refine (condExp_finset_indep_eq_sum hm hS_mem hS_meas hS_indep hS_prob
      (g := fun a ω ↦ ‖br a ω‖) (fun a _ ↦ (hbr_sm a).norm)
      (fun a _ ↦ (hbr_int a).1)).mono fun ω hω ↦ ?_
    dsimp only at hω ⊢
    rw [hω, sum_sarahSampleSpace_eq p (fun a ↦ ‖br a ω‖) (fun _ _ ↦ by simp [br])]
    simp only [br, Bool.false_eq_true, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (avg_sarah_norm_le hb1 hbn (e_old ω) (fun i ↦ d i ω)
      (hBnd_nn ω) (fun j ↦ hBnd j ω)) h1p).trans
        (mul_le_mul_of_nonneg_right h1p_le_sqrt (add_nonneg (norm_nonneg _) (hBnd_nn ω)))

private lemma histAt_succ_sub_one {α : Type*} (z : ℕ → α) (k : ℕ) :
    histAt z (((k + 1 : ℕ) : ℤ) - 1) = z k := by
  rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, histAt_natCast]

private lemma histAt_succ_sub_two {α : Type*} (z : ℕ → α) (k : ℕ) :
    histAt z (((k + 1 : ℕ) : ℤ) - 2) = histAt z ((k : ℤ) - 1) := by congr 1; omega

private lemma histAt_succ_sub_three {α : Type*} (z : ℕ → α) (k : ℕ) :
    histAt z (((k + 1 : ℕ) : ℤ) - 3) = histAt z ((k : ℤ) - 2) := by congr 1; omega

private lemma histAt_map {α β : Type*} (f : α → β) (z : ℕ → α) (t : ℤ) :
    f (histAt z t) = histAt (fun m ↦ f (z m)) t := by rw [histAt_def, histAt_def]; split_ifs <;> rfl

private lemma norm_histAt_le {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E} {R : ℝ}
    (hx : ∀ m, ‖x m‖ ≤ R) (t : ℤ) : ‖histAt x t‖ ≤ R := by rw [histAt_def]; split_ifs <;> exact hx _

private lemma norm_mkBlock_sub_le {Ex Ey : Type*} [SeminormedAddCommGroup Ex]
    [SeminormedAddCommGroup Ey] (x₁ x₀ : Ex) (y₁ y₀ : Ey) :
    ‖mkBlock x₁ y₁ - mkBlock x₀ y₀‖ ≤ ‖x₁ - x₀‖ + ‖y₁ - y₀‖ := by
  simpa [WithLp.sub_fst, WithLp.sub_snd] using norm_block_le_add (mkBlock x₁ y₁ - mkBlock x₀ y₀)

private lemma integral_le_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} {B : ℝ}
    (hg_nn : ∀ ω, 0 ≤ g ω) (hg : Integrable g μ) (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) μ)
    (hle : ∫ ω, (g ω) ^ 2 ∂μ ≤ B) : ∫ ω, g ω ∂μ ≤ Real.sqrt B := by
  set m := ∫ ω, g ω ∂μ
  have hquad : 0 ≤ ∫ ω, ((g ω) ^ 2 - 2 * m * g ω + m ^ 2) ∂μ :=
    integral_nonneg fun ω ↦ show (0 : ℝ) ≤ _ by nlinarith [sq_nonneg (g ω - m)]
  have hsub : Integrable (fun ω ↦ (g ω) ^ 2 - 2 * m * g ω) μ := hg2.sub (hg.const_mul _)
  rw [integral_add hsub (integrable_const _), integral_sub hg2 (hg.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hquad
  exact (Real.sqrt_sq (integral_nonneg hg_nn)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

private lemma extrap_step_bounds {E : Type*} [SeminormedAddCommGroup E]
    {u x : ℕ → E} {γ₁ γ₂ : ℝ} (k : ℕ)
    (hu_le : ∀ m, ‖u m - x m‖ ≤ γ₁ * ‖x m - histAt x ((m : ℤ) - 1)‖ +
      γ₂ * ‖histAt x ((m : ℤ) - 1) - histAt x ((m : ℤ) - 2)‖)
    (hu_sq : ∀ m, ‖u m - x m‖ ^ 2 ≤ 2 * γ₁ ^ 2 * ‖x m - histAt x ((m : ℤ) - 1)‖ ^ 2 +
      2 * γ₂ ^ 2 * ‖histAt x ((m : ℤ) - 1) - histAt x ((m : ℤ) - 2)‖ ^ 2) :
    ‖u (k + 1) - u k‖ ^ 2 ≤ 3 * (1 + 2 * γ₁ ^ 2) * ‖x (k + 1) - x k‖ ^ 2 +
        6 * (γ₁ ^ 2 + γ₂ ^ 2) * ‖x k - histAt x ((k : ℤ) - 1)‖ ^ 2 +
        6 * γ₂ ^ 2 * ‖histAt x ((k : ℤ) - 1) - histAt x ((k : ℤ) - 2)‖ ^ 2 ∧
    ‖u (k + 1) - u k‖ ≤ (1 + γ₁) * ‖x (k + 1) - x k‖ +
        (γ₁ + γ₂) * ‖x k - histAt x ((k : ℤ) - 1)‖ +
        γ₂ * ‖histAt x ((k : ℤ) - 1) - histAt x ((k : ℤ) - 2)‖ := by
  have hu1 := hu_le (k + 1); have hu1_sq := hu_sq (k + 1)
  rw [histAt_succ_sub_one, histAt_succ_sub_two] at hu1 hu1_sq
  have htri : ‖u (k + 1) - u k‖ ≤ ‖u (k + 1) - x (k + 1)‖ + ‖x (k + 1) - x k‖ + ‖u k - x k‖ := by
    rw [show u (k + 1) - u k = (u (k + 1) - x (k + 1)) + (x (k + 1) - x k) - (u k - x k) by abel]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine ⟨?_, by linarith [hu_le k]⟩
  set a := ‖u (k + 1) - x (k + 1)‖; set b := ‖x (k + 1) - x k‖; set c := ‖u k - x k‖
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, hu_sq k,
    sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma l1_block_combo_le {Ex Ey : Type*}
    [SeminormedAddCommGroup Ex] [SeminormedAddCommGroup Ey]
    (γ₁ γ₂ : ℝ) (d₁ d₂ d₃ : BlockSpace Ex Ey) :
    ((1 + γ₁) * ‖d₁.fst‖ + (2 + γ₁) * ‖d₁.snd‖) +
        (γ₁ + γ₂) * (‖d₂.fst‖ + ‖d₂.snd‖) + γ₂ * (‖d₃.fst‖ + ‖d₃.snd‖) ≤
      Real.sqrt (6 * (1 + 2 * γ₁ ^ 2 + γ₂ ^ 2)) * (‖d₁‖ + ‖d₂‖ + ‖d₃‖) := by
  set C := Real.sqrt (6 * (1 + 2 * γ₁ ^ 2 + γ₂ ^ 2))
  have hC_sq : C ^ 2 = 6 * (1 + 2 * γ₁ ^ 2 + γ₂ ^ 2) := Real.sq_sqrt (by positivity)
  have hcs2 : ∀ (a b : ℝ) (d : BlockSpace Ex Ey), a ^ 2 + b ^ 2 ≤ C ^ 2 →
      a * ‖d.fst‖ + b * ‖d.snd‖ ≤ C * ‖d‖ := fun a b d hab ↦ by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2 d]
    exact (show (a * ‖d.fst‖ + b * ‖d.snd‖) ^ 2 ≤ (a ^ 2 + b ^ 2) * (‖d.fst‖ ^ 2 + ‖d.snd‖ ^ 2) by
      nlinarith [sq_nonneg (b * ‖d.fst‖ - a * ‖d.snd‖)]).trans
        (mul_le_mul_of_nonneg_right hab (by positivity))
  linarith [hcs2 (1 + γ₁) (2 + γ₁) d₁ (by rw [hC_sq]; nlinarith [sq_nonneg (10 * γ₁ - 3)]),
    hcs2 (γ₁ + γ₂) (γ₁ + γ₂) d₂ (by rw [hC_sq]; nlinarith [sq_nonneg (γ₁ - γ₂)]),
    hcs2 γ₂ γ₂ d₃ (by rw [hC_sq]; nlinarith [sq_nonneg γ₁, sq_nonneg γ₂])]

private lemma mse_combine_le {c M γ₁ γ₂ ex ey dx0 dz0 x1 y1 x2 y2 x3 y3 : ℝ}
    (hc : 0 ≤ c) (hdx : dx0 ≤ dz0) (hdz : 0 ≤ dz0) (hx1 : 0 ≤ x1) (hy1 : 0 ≤ y1)
    (hx2 : 0 ≤ x2) (hy2 : 0 ≤ y2) (hx3 : 0 ≤ x3) (hy3 : 0 ≤ y3) :
    c * (ex + 3 * M ^ 2 * (1 + 2 * γ₁ ^ 2) * x1 + 6 * M ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2) * x2 +
        6 * M ^ 2 * γ₂ ^ 2 * x3 + M ^ 2 * y1) +
      c * (ey + M ^ 2 * dx0 + 3 * M ^ 2 * (1 + 2 * γ₁ ^ 2) * y1 +
        6 * M ^ 2 * (γ₁ ^ 2 + γ₂ ^ 2) * y2 + 6 * M ^ 2 * γ₂ ^ 2 * y3) ≤
      c * (ex + ey) + 6 * c * M ^ 2 * (1 + 2 * γ₁ ^ 2 + γ₂ ^ 2) *
        (dz0 + (x1 + y1) + (x2 + y2) + (x3 + y3)) := by
  have h1 : dx0 + y1 + 3 * (1 + 2 * γ₁ ^ 2) * (x1 + y1) + 6 * (γ₁ ^ 2 + γ₂ ^ 2) * (x2 + y2) +
      6 * γ₂ ^ 2 * (x3 + y3) ≤ 6 * (1 + 2 * γ₁ ^ 2 + γ₂ ^ 2) *
        (dz0 + (x1 + y1) + (x2 + y2) + (x3 + y3)) := by nlinarith [sq_nonneg γ₁, sq_nonneg γ₂]
  linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hc (sq_nonneg M))]

end GenericHelpers

/-! ### 3. Measurability, Boundedness, and Conditional Variance Bounds (Lemma B.1) -/

section SARAHAnalysis

private lemma sarah_step_bdd {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {n b : ℕ}
    (S : Finset (Fin n)) (g₁ g₀ : Fin n → F) (prev : F) {Rg Ck : ℝ} (hRg : 0 ≤ Rg)
    (hg₁ : ∀ i, ‖g₁ i‖ ≤ Rg) (hg₀ : ∀ i, ‖g₀ i‖ ≤ Rg) (hprev : ‖prev‖ ≤ Ck) :
    ‖(b : ℝ)⁻¹ • ∑ i ∈ S, (g₁ i - g₀ i) + prev‖ ≤ (b : ℝ)⁻¹ * (n : ℝ) * (2 * Rg) + Ck := by
  have hb_nn : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg b)
  refine (norm_add_le _ _).trans (add_le_add ?_ hprev)
  rw [norm_smul, Real.norm_of_nonneg hb_nn, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_sum_finset_le_n_mul S (fun i ↦ g₁ i - g₀ i) (B := 2 * Rg)
    (by positivity) fun i ↦ (norm_sub_le _ _).trans (by linarith [hg₁ i, hg₀ i])) hb_nn

private lemma sm_extrap_comb {Ω E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℕ → Ω → E} (hx : StronglyAdapted ℱ x)
    (c₁ c₂ : ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ x k ω + c₁ • (x k ω - histAt (fun m ↦ x m ω) ((k : ℤ) - 1)) +
      c₂ • (histAt (fun m ↦ x m ω) ((k : ℤ) - 1) - histAt (fun m ↦ x m ω) ((k : ℤ) - 2))) :=
  ((hx k).add (((hx k).sub (StronglyMeasurable.histAt hx k 1)).const_smul _)).add
    (((StronglyMeasurable.histAt hx k 1).sub (StronglyMeasurable.histAt hx k 2)).const_smul _)

private lemma continuous_block_components {Ex Ey : Type*}
    [NormedAddCommGroup Ex] [NormedAddCommGroup Ey] {fx : Ex → Ey → Ex} {fy : Ex → Ey → Ey}
    (hc : Continuous (fun w : BlockSpace Ex Ey ↦ mkBlock (fx w.fst w.snd) (fy w.fst w.snd))) :
    Continuous (fun q : Ex × Ey ↦ fx q.1 q.2) ∧ Continuous (fun q : Ex × Ey ↦ fy q.1 q.2) := by
  have hcomp := hc.comp (WithLp.prod_continuous_toLp 2 Ex Ey)
  exact ⟨((WithLp.continuous_fst 2 Ex Ey).comp hcomp).congr fun _ ↦ by simp,
    ((WithLp.continuous_snd 2 Ex Ey).comp hcomp).congr fun _ ↦ by simp⟩

private lemma condExp_tower_affine {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ)
    {f g h : Ω → ℝ} {c a : ℝ} (hg_sm : StronglyMeasurable[m₁] g) (hg_int : Integrable g μ)
    (hh_int : Integrable h μ) (hle : μ[f | m₂] ≤ᵐ[μ] fun ω ↦ c * (g ω + a * h ω)) :
    μ[f | m₁] ≤ᵐ[μ] fun ω ↦ c * (g ω + a * μ[h | m₁] ω) := by
  have hce_g : μ[g | m₁] = g := condExp_of_stronglyMeasurable (hm₁₂.trans hm₂) hg_sm hg_int
  filter_upwards [condExp_condExp_of_le hm₁₂ hm₂ (μ := μ) (f := f),
    condExp_mono (m := m₁) integrable_condExp (show Integrable (fun ω ↦ c * (g ω + a * h ω)) μ
      from (hg_int.add (hh_int.const_mul a)).const_mul c) hle,
    condExp_smul c (fun ω ↦ g ω + a * h ω) m₁, condExp_add hg_int (hh_int.const_mul a) m₁,
    condExp_smul a h m₁] with ω h1 h2 h3 h4 h5
  have h3' : μ[fun ω' ↦ c * (g ω' + a * h ω') | m₁] ω = c * μ[fun ω' ↦ g ω' + a * h ω' | m₁] ω := h3
  have h4' : μ[fun ω' ↦ g ω' + a * h ω' | m₁] ω = μ[g | m₁] ω + μ[fun ω' ↦ a * h ω' | m₁] ω := h4
  have h5' : μ[fun ω' ↦ a * h ω' | m₁] ω = a * μ[h | m₁] ω := h5
  exact (h1.symm.trans_le h2).trans_eq (by rw [h3', h4', hce_g, h5'])

variable {n : ℕ} {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : StandingAssumptions n Ex Ey} {sched : InertialSchedule}
  {b : ℕ} {p : ℝ} {ℱ ℱx : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {z : ℕ → Ω → BlockSpace Ex Ey} {estX : ℕ → Ω → Ex} {estY : ℕ → Ω → Ey}
  {px py : ℕ → Ω → ℕ} {Ix Iy : ℕ → Ω → Finset (Fin n)} {M : ℝ}

private abbrev uPt (sched : InertialSchedule) (z : ℕ → Ω → BlockSpace Ex Ey) (k : ℕ) (ω : Ω) :
    Ex := extrapX sched (fun m ↦ (z m ω).fst) k

private abbrev vPt (sched : InertialSchedule) (z : ℕ → Ω → BlockSpace Ex Ey) (k : ℕ) (ω : Ω) :
    Ey := extrapY sched (fun m ↦ (z m ω).snd) k

private noncomputable abbrev errX (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (z : ℕ → Ω → BlockSpace Ex Ey) (estX : ℕ → Ω → Ex) (k : ℕ) (ω : Ω) : Ex :=
  estX k ω - P.fullGradHX (uPt sched z k ω) (z k ω).snd

private noncomputable abbrev errY (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (z : ℕ → Ω → BlockSpace Ex Ey) (estY : ℕ → Ω → Ey) (k : ℕ) (ω : Ω) : Ey :=
  estY k ω - P.fullGradHY (z (k + 1) ω).fst (vPt sched z k ω)

section RunHelpers

variable (h : IsSARAHRun P sched b p ℱ ℱx μ z estX estY px py Ix Iy M)
include h

private lemma one_sub_inv_p_nonneg : 0 ≤ 1 - 1 / p := by
  linarith [(div_le_one (lt_of_lt_of_le zero_lt_one h.hp)).mpr h.hp]

private lemma sm_fst (k : ℕ) : StronglyMeasurable[ℱ k] (fun ω ↦ (z k ω).fst) :=
  (WithLp.continuous_fst 2 Ex Ey).comp_stronglyMeasurable (h.adapted_z k)

private lemma sm_snd (k : ℕ) : StronglyMeasurable[ℱ k] (fun ω ↦ (z k ω).snd) :=
  (WithLp.continuous_snd 2 Ex Ey).comp_stronglyMeasurable (h.adapted_z k)

private lemma sm_extrapX (k : ℕ) : StronglyMeasurable[ℱ k] (uPt sched z k) := by
  rw [show uPt sched z k = _ from funext fun _ ↦ extrapX_def sched _ k]
  exact sm_extrap_comb (sm_fst h) _ _ k

private lemma sm_extrapY (k : ℕ) : StronglyMeasurable[ℱ k] (vPt sched z k) := by
  rw [show vPt sched z k = _ from funext fun _ ↦ extrapY_def sched _ k]
  exact sm_extrap_comb (sm_snd h) _ _ k

private lemma sm_errX (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (errX P sched z estX k) :=
  (h.sm_estX k).sub (((continuous_block_components P.continuous_fullGradH).1.comp_stronglyMeasurable
    ((sm_extrapX h k).prodMk (sm_snd h k))).mono (ℱ.mono (Nat.le_succ k)))

private lemma sm_errY (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (errY P sched z estY k) :=
  (h.sm_estY k).sub (((continuous_block_components P.continuous_fullGradH).2.comp_stronglyMeasurable
    ((h.sm_x_succ_ℱx k).prodMk ((sm_extrapY h k).mono (h.hℱ_le_ℱx k)))).mono (h.hℱx_le_succ k))

private lemma adapted_sarahV (i : Fin 2) :
    StronglyAdapted ℱ (fun k ω ↦ sarahV P sched z estX estY k i ω)
  | 0 => stronglyMeasurable_const
  | k + 1 => by fin_cases i <;> [exact (sm_errX h k).norm; exact (sm_errY h k).norm]

private lemma exists_uniform_bounds :
    ∃ (Rz Rg : ℝ), 0 ≤ Rz ∧ 0 ≤ Rg ∧ (∀ k ω, ‖z k ω‖ ≤ Rz ∧ ‖vPt sched z k ω‖ ≤ Rz) ∧
      (∀ k ω i, ‖P.gradHX i (uPt sched z k ω) (z k ω).snd‖ ≤ Rg ∧
        ‖P.gradHY i (z (k + 1) ω).fst (vPt sched z k ω)‖ ≤ Rg) ∧
      (∀ k ω, ‖P.fullGradHX (uPt sched z k ω) (z k ω).snd‖ ≤ Rg ∧
        ‖P.fullGradHY (z (k + 1) ω).fst (vPt sched z k ω)‖ ≤ Rg) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hmem, hlip⟩ := h.bdd_lip
  obtain ⟨R₁, hR₁⟩ := hB₁.subset_closedBall (0 : Ex)
  obtain ⟨R₂, hR₂⟩ := hB₂.subset_closedBall (0 : Ey)
  set R := max R₁ (max R₂ 0)
  have hR_nn : 0 ≤ R := (le_max_right R₂ 0).trans (le_max_right R₁ _)
  have hB₁R : ∀ x ∈ B₁, ‖x‖ ≤ R := fun x hx ↦
    (dist_zero_right x ▸ Metric.mem_closedBall.mp (hR₁ hx)).trans (le_max_left _ _)
  have hB₂R : ∀ y ∈ B₂, ‖y‖ ≤ R := fun y hy ↦ (dist_zero_right y ▸
    Metric.mem_closedBall.mp (hR₂ hy)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hwn : ∀ w : BlockSpace Ex Ey, w.fst ∈ B₁ → w.snd ∈ B₂ → ‖w‖ ≤ 2 * R := fun w hx hy ↦ by
    linarith [norm_block_le_add w, hB₁R w.fst hx, hB₂R w.snd hy]
  have ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h0; exact zero_ne_one (by rw [← measure_empty (μ := μ),
      ← (Set.eq_empty_iff_forall_notMem.mpr fun ω _ ↦ h0 ⟨ω⟩ : Set.univ = ∅), measure_univ])
  let F : Fin n → BlockSpace Ex Ey → BlockSpace Ex Ey :=
    fun i w ↦ mkBlock (P.gradHX i w.fst w.snd) (P.gradHY i w.fst w.snd)
  set G₀ : ℝ := ∑ i : Fin n, ‖F i (z 0 ω₀)‖
  have hG₀_nn : 0 ≤ G₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_nn : 0 ≤ M := h.hM_pos.le
  have hG : ∀ x y, x ∈ B₁ → y ∈ B₂ → ∀ i : Fin n,
      ‖P.gradHX i x y‖ ≤ G₀ + 4 * M * R ∧ ‖P.gradHY i x y‖ ≤ G₀ + 4 * M * R := fun x y hx hy i ↦ by
    set w : BlockSpace Ex Ey := mkBlock x y
    have hw : w.fst ∈ B₁ ∧ w.snd ∈ B₂ := ⟨by simpa [w] using hx, by simpa [w] using hy⟩
    have hw₀ : (z 0 ω₀).fst ∈ B₁ ∧ (z 0 ω₀).snd ∈ B₂ := ⟨(hmem 0 ω₀).1, (hmem 0 ω₀).2.1⟩
    have hjoint : ‖F i w‖ ≤ G₀ + 4 * M * R := by
      have hd : ‖F i w - F i (z 0 ω₀)‖ ≤ M * (4 * R) :=
        (hlip i w hw (z 0 ω₀) hw₀).trans (mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (by linarith [hwn w hw.1 hw.2, hwn _ hw₀.1 hw₀.2])) hM_nn)
      linarith [norm_le_norm_sub_add (F i w) (F i (z 0 ω₀)), Finset.single_le_sum
        (f := fun j : Fin n ↦ ‖F j (z 0 ω₀)‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)]
    exact ⟨(by simpa [F, w] using norm_fst_le_block (F i w) : _ ≤ ‖F i w‖).trans hjoint,
      (by simpa [F, w] using norm_snd_le_block (F i w) : _ ≤ ‖F i w‖).trans hjoint⟩
  refine ⟨2 * R, G₀ + 4 * M * R, by positivity, by positivity,
    fun k ω ↦ ⟨hwn (z k ω) (hmem k ω).1 (hmem k ω).2.1, by linarith [hB₂R _ (hmem k ω).2.2.2]⟩,
    fun k ω i ↦ ⟨(hG _ _ (hmem k ω).2.2.1 (hmem k ω).2.1 i).1,
      (hG _ _ (hmem (k + 1) ω).1 (hmem k ω).2.2.2 i).2⟩, fun k ω ↦ ⟨?_, ?_⟩⟩
  · rw [StandingAssumptions.fullGradHX_apply]; exact avg_fin_norm_le P.hn _ (by positivity)
      fun i ↦ (hG _ _ (hmem k ω).2.2.1 (hmem k ω).2.1 i).1
  · rw [StandingAssumptions.fullGradHY_apply]; exact avg_fin_norm_le P.hn _ (by positivity)
      fun i ↦ (hG _ _ (hmem (k + 1) ω).1 (hmem k ω).2.2.2 i).2

private lemma exists_bdd_est (k : ℕ) : ∃ C ≥ 0, ∀ ω, ‖estX k ω‖ ≤ C ∧ ‖estY k ω‖ ≤ C := by
  obtain ⟨_, Rg, _, hRg, _, hgrad, hfull⟩ := exists_uniform_bounds h
  induction k with
  | zero => exact ⟨Rg, hRg, fun ω ↦ by rw [h.estX_zero ω, h.estY_zero ω]; exact hfull 0 ω⟩
  | succ k ih =>
    obtain ⟨Ck, _, hCk⟩ := ih
    refine ⟨max Rg ((b : ℝ)⁻¹ * (n : ℝ) * (2 * Rg) + Ck),
      hRg.trans (le_max_left _ _), fun ω ↦ ⟨?_, ?_⟩⟩
    · rw [h.estX_succ k ω]; by_cases hp0 : px (k + 1) ω = 0
      · rw [hp0, sarahGradXStep_zero, ← StandingAssumptions.fullGradHX_apply]
        exact (hfull (k + 1) ω).1.trans (le_max_left _ _)
      · rw [sarahGradXStep_of_ne_zero _ _ hp0]; exact (sarah_step_bdd (Ix (k + 1) ω) _ _ _ hRg
          (fun i ↦ (hgrad (k + 1) ω i).1) (fun i ↦ (hgrad k ω i).1) (hCk ω).1).trans
            (le_max_right _ _)
    · rw [h.estY_succ k ω]; by_cases hp0 : py (k + 1) ω = 0
      · rw [hp0, sarahGradYStep_zero, ← StandingAssumptions.fullGradHY_apply]
        exact (hfull (k + 1) ω).2.trans (le_max_left _ _)
      · rw [sarahGradYStep_of_ne_zero _ _ hp0]; exact (sarah_step_bdd (Iy (k + 1) ω) _ _ _ hRg
          (fun i ↦ (hgrad (k + 1) ω i).2) (fun i ↦ (hgrad k ω i).2) (hCk ω).2).trans
            (le_max_right _ _)

private lemma integrable_err_pairs (k : ℕ) :
    (Integrable (fun ω ↦ ‖errX P sched z estX k ω‖) μ ∧
      Integrable (fun ω ↦ ‖errX P sched z estX k ω‖ ^ 2) μ) ∧
    (Integrable (fun ω ↦ ‖errY P sched z estY k ω‖) μ ∧
      Integrable (fun ω ↦ ‖errY P sched z estY k ω‖ ^ 2) μ) := by
  obtain ⟨_, Rg, _, _, _, _, hfull⟩ := exists_uniform_bounds h
  obtain ⟨Ck, _, hCk⟩ := exists_bdd_est h k
  exact ⟨integrable_norm_and_sq_of_bdd (ℱ.le (k + 1)) (sm_errX h k) (C := Ck + Rg) fun ω ↦
      (norm_sub_le _ _).trans (add_le_add (hCk ω).1 (hfull k ω).1),
    integrable_norm_and_sq_of_bdd (ℱ.le (k + 1)) (sm_errY h k) (C := Ck + Rg) fun ω ↦
      (norm_sub_le _ _).trans (add_le_add (hCk ω).2 (hfull k ω).2)⟩

private lemma integrable_sarahV_pair : ∀ (k : ℕ) (i : Fin 2),
    Integrable (fun ω ↦ sarahV P sched z estX estY k i ω) μ ∧
      Integrable (fun ω ↦ (sarahV P sched z estX estY k i ω) ^ 2) μ
  | 0, _ => ⟨by simp, by simp⟩
  | k + 1, i => by
    fin_cases i <;> [exact (integrable_err_pairs h k).1; exact (integrable_err_pairs h k).2]

private lemma integrable_diff_pairs (k : ℕ) :
    (Integrable (fun ω ↦ ‖z (k + 1) ω - z k ω‖) μ ∧
      Integrable (fun ω ↦ ‖z (k + 1) ω - z k ω‖ ^ 2) μ) ∧
    (Integrable (fun ω ↦ ‖(z (k + 1) ω).fst - (z k ω).fst‖) μ ∧
      Integrable (fun ω ↦ ‖(z (k + 1) ω).fst - (z k ω).fst‖ ^ 2) μ) := by
  obtain ⟨Rz, _, _, _, hRz, _, _⟩ := exists_uniform_bounds h
  have hdz : ∀ ω, ‖z (k + 1) ω - z k ω‖ ≤ 2 * Rz := fun ω ↦
    ((norm_sub_le _ _).trans (add_le_add (hRz (k + 1) ω).1 (hRz k ω).1)).trans_eq (two_mul Rz).symm
  exact ⟨integrable_norm_and_sq_of_bdd (ℱ.le (k + 1))
      ((h.adapted_z (k + 1)).sub ((h.adapted_z k).mono (ℱ.mono (Nat.le_succ k)))) hdz,
    integrable_norm_and_sq_of_bdd (ℱ.le (k + 1))
      ((sm_fst h (k + 1)).sub ((sm_fst h k).mono (ℱ.mono (Nat.le_succ k)))) fun ω ↦
      (norm_fst_le_block (z (k + 1) ω - z k ω)).trans (hdz ω)⟩

private lemma integrable_hist_diff_sq (k j : ℕ) :
    Integrable (fun ω ↦ ‖histAt (fun m ↦ z m ω) ((k : ℤ) - (j : ℤ)) -
      histAt (fun m ↦ z m ω) ((k : ℤ) - ((j + 1 : ℕ) : ℤ))‖ ^ 2) μ := by
  obtain ⟨Rz, _, _, _, hRz, _, _⟩ := exists_uniform_bounds h
  exact (integrable_norm_and_sq_of_bdd (ℱ.le k) ((StronglyMeasurable.histAt h.adapted_z k j).sub
    (StronglyMeasurable.histAt h.adapted_z k (j + 1))) (C := 2 * Rz) fun ω ↦
    ((norm_sub_le _ _).trans (add_le_add (norm_histAt_le (fun m ↦ (hRz m ω).1) _)
      (norm_histAt_le (fun m ↦ (hRz m ω).1) _))).trans_eq (two_mul Rz).symm).2

private lemma bdd_lip_grad_le (i : Fin n) (k : ℕ) (ω : Ω) :
    ‖P.gradHX i (uPt sched z (k + 1) ω) (z (k + 1) ω).snd -
        P.gradHX i (uPt sched z k ω) (z k ω).snd‖ ≤
      M * ‖mkBlock (uPt sched z (k + 1) ω) (z (k + 1) ω).snd -
        mkBlock (uPt sched z k ω) (z k ω).snd‖ ∧
    ‖P.gradHY i (z (k + 2) ω).fst (vPt sched z (k + 1) ω) -
        P.gradHY i (z (k + 1) ω).fst (vPt sched z k ω)‖ ≤
      M * ‖mkBlock (z (k + 2) ω).fst (vPt sched z (k + 1) ω) -
        mkBlock (z (k + 1) ω).fst (vPt sched z k ω)‖ := by
  obtain ⟨B₁, B₂, _, _, hmem, hlip⟩ := h.bdd_lip
  have hcomp : ∀ x₁ y₁ x₀ y₀, x₁ ∈ B₁ → y₁ ∈ B₂ → x₀ ∈ B₁ → y₀ ∈ B₂ →
      ‖P.gradHX i x₁ y₁ - P.gradHX i x₀ y₀‖ ≤ M * ‖mkBlock x₁ y₁ - mkBlock x₀ y₀‖ ∧
      ‖P.gradHY i x₁ y₁ - P.gradHY i x₀ y₀‖ ≤ M * ‖mkBlock x₁ y₁ - mkBlock x₀ y₀‖ :=
    fun x₁ y₁ x₀ y₀ hx₁ hy₁ hx₀ hy₀ ↦ by
      have h1 := hlip i (mkBlock x₁ y₁) ⟨by simpa using hx₁, by simpa using hy₁⟩
        (mkBlock x₀ y₀) ⟨by simpa using hx₀, by simpa using hy₀⟩
      exact ⟨by simpa [WithLp.sub_fst] using (norm_fst_le_block _).trans h1,
        by simpa [WithLp.sub_snd] using (norm_snd_le_block _).trans h1⟩
  exact ⟨(hcomp _ _ _ _ (hmem (k + 1) ω).2.2.1 (hmem (k + 1) ω).2.1 (hmem k ω).2.2.1
      (hmem k ω).2.1).1, (hcomp _ _ _ _ (hmem (k + 2) ω).1 (hmem (k + 1) ω).2.2.2
      (hmem (k + 1) ω).1 (hmem k ω).2.2.2).2⟩

private lemma sarah_x_cores (k : ℕ) :
    (μ[fun ω ↦ ‖errX P sched z estX (k + 1) ω‖ ^ 2 | ℱ (k + 1)] ≤ᵐ[μ] fun ω ↦
      (1 - 1 / p) * (‖errX P sched z estX k ω‖ ^ 2 +
        (M * ‖mkBlock (uPt sched z (k + 1) ω) (z (k + 1) ω).snd -
          mkBlock (uPt sched z k ω) (z k ω).snd‖) ^ 2)) ∧
    (μ[fun ω ↦ ‖errX P sched z estX (k + 1) ω‖ | ℱ (k + 1)] ≤ᵐ[μ] fun ω ↦
      Real.sqrt (1 - 1 / p) * (‖errX P sched z estX k ω‖ +
        M * ‖mkBlock (uPt sched z (k + 1) ω) (z (k + 1) ω).snd -
          mkBlock (uPt sched z k ω) (z k ω).snd‖)) := by
  obtain ⟨_, Rg, _, _, _, hgrad, hfull⟩ := exists_uniform_bounds h
  obtain ⟨Ck, _, hCk⟩ := exists_bdd_est h k
  have hc := fun i ↦ (continuous_block_components (P.continuous_gradHTerm i)).1
  refine sarah_step_condExp_bounds (ℱ.le (k + 1)) h.hb1 h.hbn h.hp
    (S_rv := fun ω ↦ (decide (px (k + 1) ω = 0), Ix (k + 1) ω))
    (h.sampleX_mem k) (h.sampleX_meas k) (h.sampleX_indep k) (h.sampleX_prob k)
    (fun ω ↦ by
      dsimp only [errX]; rw [h.estX_succ k ω]; by_cases hp0 : px (k + 1) ω = 0
      · simp [hp0, StandingAssumptions.fullGradHX_apply]
      · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte,
          sarahGradXStep_of_ne_zero _ _ hp0, StandingAssumptions.fullGradHX_apply,
          Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]; abel) (sm_errX h k)
    (fun i ↦ ((hc i).comp_stronglyMeasurable ((sm_extrapX h (k + 1)).prodMk (sm_snd h (k + 1)))).sub
      (((hc i).comp_stronglyMeasurable ((sm_extrapX h k).prodMk (sm_snd h k))).mono
        (ℱ.mono (Nat.le_succ k)))) (Ce := Ck + Rg) (Cd := 2 * Rg)
    (fun ω ↦ (norm_sub_le _ _).trans (add_le_add (hCk ω).1 (hfull k ω).1))
    (fun i ω ↦ (norm_sub_le _ _).trans (by linarith [(hgrad (k + 1) ω i).1, (hgrad k ω i).1]))
    (fun _ ↦ mul_nonneg h.hM_pos.le (norm_nonneg _)) (fun i ω ↦ (bdd_lip_grad_le h i k ω).1)

private lemma sarah_y_cores (k : ℕ) :
    (μ[fun ω ↦ ‖errY P sched z estY (k + 1) ω‖ ^ 2 | ℱx (k + 1)] ≤ᵐ[μ] fun ω ↦
      (1 - 1 / p) * (‖errY P sched z estY k ω‖ ^ 2 +
        (M * ‖mkBlock (z (k + 2) ω).fst (vPt sched z (k + 1) ω) -
          mkBlock (z (k + 1) ω).fst (vPt sched z k ω)‖) ^ 2)) ∧
    (μ[fun ω ↦ ‖errY P sched z estY (k + 1) ω‖ | ℱx (k + 1)] ≤ᵐ[μ] fun ω ↦
      Real.sqrt (1 - 1 / p) * (‖errY P sched z estY k ω‖ +
        M * ‖mkBlock (z (k + 2) ω).fst (vPt sched z (k + 1) ω) -
          mkBlock (z (k + 1) ω).fst (vPt sched z k ω)‖)) := by
  obtain ⟨_, Rg, _, _, _, hgrad, hfull⟩ := exists_uniform_bounds h
  obtain ⟨Ck, _, hCk⟩ := exists_bdd_est h k
  have hc := fun i ↦ (continuous_block_components (P.continuous_gradHTerm i)).2
  refine sarah_step_condExp_bounds (ℱx.le (k + 1)) h.hb1 h.hbn h.hp
    (S_rv := fun ω ↦ (decide (py (k + 1) ω = 0), Iy (k + 1) ω))
    (h.sampleY_mem k) (h.sampleY_meas k) (h.sampleY_indep k) (h.sampleY_prob k)
    (fun ω ↦ by
      dsimp only [errY]; rw [h.estY_succ k ω]; by_cases hp0 : py (k + 1) ω = 0
      · simp [hp0, StandingAssumptions.fullGradHY_apply]
      · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte,
          sarahGradYStep_of_ne_zero _ _ hp0, StandingAssumptions.fullGradHY_apply,
          Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]; abel)
    ((sm_errY h k).mono (h.hℱ_le_ℱx (k + 1)))
    (fun i ↦ ((hc i).comp_stronglyMeasurable ((h.sm_x_succ_ℱx (k + 1)).prodMk
        ((sm_extrapY h (k + 1)).mono (h.hℱ_le_ℱx (k + 1))))).sub
      (((hc i).comp_stronglyMeasurable ((h.sm_x_succ_ℱx k).prodMk
        ((sm_extrapY h k).mono (h.hℱ_le_ℱx k)))).mono ((h.hℱx_le_succ k).trans (h.hℱ_le_ℱx _))))
    (Ce := Ck + Rg) (Cd := 2 * Rg)
    (fun ω ↦ (norm_sub_le _ _).trans (add_le_add (hCk ω).2 (hfull k ω).2))
    (fun i ω ↦ (norm_sub_le _ _).trans (by linarith [(hgrad (k + 1) ω i).2, (hgrad k ω i).2]))
    (fun _ ↦ mul_nonneg h.hM_pos.le (norm_nonneg _)) (fun i ω ↦ (bdd_lip_grad_le h i k ω).2)

end RunHelpers

/-- **Appendix B, `(B.4)`**: conditional MSE bound for the `x`-block SARAH estimator at step `k + 1`
given `ℱ (k + 1)`. -/
theorem sarah_mse_x_bound (h : IsSARAHRun P sched b p ℱ ℱx μ z estX estY px py Ix Iy M) (k : ℕ) :
    μ[fun ω ↦ ‖estX (k + 1) ω -
        P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) (k + 1)) (z (k + 1) ω).snd‖ ^ 2 |
        ℱ (k + 1)] ≤ᵐ[μ] fun ω ↦
      (1 - 1 / p) * (‖estX k ω -
          P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ^ 2 +
        3 * M ^ 2 * (1 + 2 * sched.γ₁ ^ 2) * ‖(z (k + 1) ω).fst - (z k ω).fst‖ ^ 2 +
        6 * M ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2) *
          ‖(z k ω).fst - histAt (fun m ↦ (z m ω).fst) ((k : ℤ) - 1)‖ ^ 2 +
        6 * M ^ 2 * sched.γ₂ ^ 2 *
          ‖histAt (fun m ↦ (z m ω).fst) ((k : ℤ) - 1) -
            histAt (fun m ↦ (z m ω).fst) ((k : ℤ) - 2)‖ ^ 2 +
        M ^ 2 * ‖(z (k + 1) ω).snd - (z k ω).snd‖ ^ 2) := by
  filter_upwards [(sarah_x_cores h k).1] with ω hω
  refine hω.trans (mul_le_mul_of_nonneg_left ?_ (one_sub_inv_p_nonneg h))
  rw [mul_pow, norm_block_sub_sq, mkBlock_fst, mkBlock_fst, mkBlock_snd, mkBlock_snd]
  nlinarith [(extrap_step_bounds k (norm_extrapX_sub_le sched (fun m ↦ (z m ω).fst))
    (norm_extrapX_sub_sq_le sched (fun m ↦ (z m ω).fst))).1, sq_nonneg M]

/-- **Appendix B, `(B.5)`**: conditional MSE bound for the `y`-block SARAH estimator at step `k + 1`
given `ℱ (k + 1)`. -/
theorem sarah_mse_y_bound (h : IsSARAHRun P sched b p ℱ ℱx μ z estX estY px py Ix Iy M) (k : ℕ) :
    μ[fun ω ↦ ‖estY (k + 1) ω -
        P.fullGradHY (z (k + 2) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) (k + 1))‖ ^ 2 |
        ℱ (k + 1)] ≤ᵐ[μ] fun ω ↦
      (1 - 1 / p) * (‖estY k ω -
          P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖ ^ 2 +
        M ^ 2 * μ[fun ω' ↦ ‖(z (k + 2) ω').fst - (z (k + 1) ω').fst‖ ^ 2 | ℱ (k + 1)] ω +
        3 * M ^ 2 * (1 + 2 * sched.γ₁ ^ 2) * ‖(z (k + 1) ω).snd - (z k ω).snd‖ ^ 2 +
        6 * M ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2) *
          ‖(z k ω).snd - histAt (fun m ↦ (z m ω).snd) ((k : ℤ) - 1)‖ ^ 2 +
        6 * M ^ 2 * sched.γ₂ ^ 2 *
          ‖histAt (fun m ↦ (z m ω).snd) ((k : ℤ) - 1) -
            histAt (fun m ↦ (z m ω).snd) ((k : ℤ) - 2)‖ ^ 2) := by
  let g : Ω → ℝ := fun ω ↦ ‖errY P sched z estY k ω‖ ^ 2 +
    3 * M ^ 2 * (1 + 2 * sched.γ₁ ^ 2) * ‖(z (k + 1) ω).snd - (z k ω).snd‖ ^ 2 +
    6 * M ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2) *
      ‖(z k ω).snd - histAt (fun m ↦ (z m ω).snd) ((k : ℤ) - 1)‖ ^ 2 +
    6 * M ^ 2 * sched.γ₂ ^ 2 *
      ‖histAt (fun m ↦ (z m ω).snd) ((k : ℤ) - 1) - histAt (fun m ↦ (z m ω).snd) ((k : ℤ) - 2)‖ ^ 2
  have hleF := ℱ.mono (Nat.le_succ k)
  have hy0 := sm_snd h (k + 1); have hy1 := (sm_snd h k).mono hleF
  have hy2 := (StronglyMeasurable.histAt (sm_snd h) k 1).mono hleF
  have hy3 := (StronglyMeasurable.histAt (sm_snd h) k 2).mono hleF
  have hsm_g : StronglyMeasurable[ℱ (k + 1)] g :=
    ((((sm_errY h k).norm.pow 2).add (stronglyMeasurable_const.mul ((hy0.sub hy1).norm.pow 2))).add
      (stronglyMeasurable_const.mul ((hy1.sub hy2).norm.pow 2))).add
      (stronglyMeasurable_const.mul ((hy2.sub hy3).norm.pow 2))
  have hint_g : Integrable g μ := by
    obtain ⟨Rz, _, _, _, hRz, _, _⟩ := exists_uniform_bounds h
    have hzy m ω := (norm_snd_le_block (z m ω)).trans (hRz m ω).1
    have hby (t : ℤ) ω := norm_histAt_le (fun m ↦ hzy m ω) t
    have hsq : ∀ {f₁ f₂ : Ω → Ey}, StronglyMeasurable[ℱ (k + 1)] f₁ →
        StronglyMeasurable[ℱ (k + 1)] f₂ → (∀ ω, ‖f₁ ω‖ ≤ Rz) → (∀ ω, ‖f₂ ω‖ ≤ Rz) →
        Integrable (fun ω ↦ ‖f₁ ω - f₂ ω‖ ^ 2) μ := fun hf₁ hf₂ hb₁ hb₂ ↦
      (integrable_norm_and_sq_of_bdd (μ := μ) (ℱ.le (k + 1)) (hf₁.sub hf₂) (C := 2 * Rz) fun ω ↦
        ((norm_sub_le _ _).trans (add_le_add (hb₁ ω) (hb₂ ω))).trans_eq (two_mul Rz).symm).2
    exact ((((integrable_err_pairs h k).2.2.add ((hsq hy0 hy1 (hzy _) (hzy _)).const_mul _)).add
      ((hsq hy1 hy2 (hzy _) (hby _)).const_mul _)).add ((hsq hy2 hy3 (hby _) (hby _)).const_mul _))
  have hle_ℱx : μ[fun ω ↦ ‖errY P sched z estY (k + 1) ω‖ ^ 2 | ℱx (k + 1)] ≤ᵐ[μ]
      fun ω ↦ (1 - 1 / p) * (g ω + M ^ 2 * ‖(z (k + 2) ω).fst - (z (k + 1) ω).fst‖ ^ 2) :=
    (sarah_y_cores h k).1.mono fun ω hω ↦ hω.trans (mul_le_mul_of_nonneg_left (by
      rw [mul_pow, norm_block_sub_sq, mkBlock_fst, mkBlock_fst, mkBlock_snd, mkBlock_snd]
      dsimp only [g]; nlinarith [(extrap_step_bounds k (norm_extrapY_sub_le sched
        (fun m ↦ (z m ω).snd)) (norm_extrapY_sub_sq_le sched (fun m ↦ (z m ω).snd))).1,
        sq_nonneg M]) (one_sub_inv_p_nonneg h))
  filter_upwards [condExp_tower_affine (h.hℱ_le_ℱx (k + 1)) (ℱx.le (k + 1)) hsm_g hint_g
    (integrable_diff_pairs h (k + 1)).2.2 hle_ℱx] with ω hω
  dsimp only [g, errY, vPt] at hω; exact hω.trans_eq (by ring_nf)

/-- **Appendix B, Lemma B.1 (MSE bound)**: for every `k : ℕ`, the SARAH gradient estimator satisfies
the conditional MSE inequality with exact constant
`V₁ = 6 * (1 - 1 / p) * M ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2)`. -/
theorem sarah_mse_bound (h : IsSARAHRun P sched b p ℱ ℱx μ z estX estY px py Ix Iy M) (k : ℕ) :
    μ[fun ω ↦
      ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ^ 2 +
        ‖estY k ω -
          P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖ ^ 2 | ℱ k]
      ≤ᵐ[μ] fun ω ↦ (1 - 1 / p) * vUpsilon 2 (sarahV P sched z estX estY) k ω +
        (6 * (1 - 1 / p) * M ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) *
          (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω +
            ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
            ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2 +
            ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖ ^ 2) := by
  have h1p : 0 ≤ 1 - 1 / p := one_sub_inv_p_nonneg h
  cases k with
  | zero =>
    rw [show (fun ω ↦ ‖errX P sched z estX 0 ω‖ ^ 2 + ‖errY P sched z estY 0 ω‖ ^ 2) = 0 from
      funext fun ω ↦ by simp [errX, errY, h.estX_zero ω, h.estY_zero ω], condExp_zero]
    refine (condExp_nonneg (m := ℱ 0) (μ := μ)
      (ae_of_all _ fun ω ↦ sq_nonneg ‖z 1 ω - z 0 ω‖)).mono fun ω (h0 : 0 ≤ _) ↦ ?_
    simp only [Pi.zero_apply, vUpsilon_sarahV_zero, mul_zero, zero_add]; positivity
  | succ k =>
    filter_upwards [condExp_add (integrable_err_pairs h (k + 1)).1.2
        (integrable_err_pairs h (k + 1)).2.2 (ℱ (k + 1)),
      sarah_mse_x_bound h k, sarah_mse_y_bound h k,
      condExp_mono (m := ℱ (k + 1)) (integrable_diff_pairs h (k + 1)).2.2
        (integrable_diff_pairs h (k + 1)).1.2 (ae_of_all _ fun ω ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le_block (z (k + 2) ω - z (k + 1) ω)) 2),
      condExp_nonneg (m := ℱ (k + 1)) (μ := μ)
        (ae_of_all _ fun ω ↦ sq_nonneg ‖z (k + 2) ω - z (k + 1) ω‖)] with
      ω hadd_ω hx_ω hy_ω hmono_ω hnn_ω
    change μ[fun ω' ↦ ‖errX P sched z estX (k + 1) ω'‖ ^ 2 +
      ‖errY P sched z estY (k + 1) ω'‖ ^ 2 | ℱ (k + 1)] ω = _ at hadd_ω
    have h1 := WithLp.prod_norm_sq_eq_of_L2 (z (k + 1) ω - z k ω)
    have h2 := WithLp.prod_norm_sq_eq_of_L2 (z k ω - histAt (fun m ↦ z m ω) ((k : ℤ) - 1))
    have h3 := WithLp.prod_norm_sq_eq_of_L2
      (histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2))
    simp only [WithLp.sub_fst, WithLp.sub_snd, histAt_map WithLp.fst, histAt_map WithLp.snd]
      at h1 h2 h3
    rw [hadd_ω, vUpsilon_sarahV_succ, histAt_natCast, histAt_succ_sub_one, histAt_succ_sub_two,
      histAt_succ_sub_three, h1, h2, h3]
    exact (add_le_add hx_ω hy_ω).trans (mse_combine_le h1p hmono_ω hnn_ω
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _))

/-- **Appendix B, Lemma B.1 (`L¹` bound)**: for every `k : ℕ`, the SARAH gradient estimator
satisfies the conditional `L¹` error inequality with exact constant
`V₂ = M * Real.sqrt (6 * (1 - 1 / p) * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2))`. -/
theorem sarah_l1_bound (h : IsSARAHRun P sched b p ℱ ℱx μ z estX estY px py Ix Iy M) (k : ℕ) :
    μ[fun ω ↦
      ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ +
        ‖estY k ω -
          P.fullGradHY (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)‖ | ℱ k]
      ≤ᵐ[μ] fun ω ↦ Real.sqrt (1 - 1 / p) * vGamma 2 (sarahV P sched z estX estY) k ω +
        (M * Real.sqrt (6 * (1 - 1 / p) * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2))) *
          (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ | ℱ k] ω +
            ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ +
            ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ +
            ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖) := by
  have h1p : 0 ≤ 1 - 1 / p := one_sub_inv_p_nonneg h
  cases k with
  | zero =>
    rw [show (fun ω ↦ ‖errX P sched z estX 0 ω‖ + ‖errY P sched z estY 0 ω‖) = 0 from
      funext fun ω ↦ by simp [errX, errY, h.estX_zero ω, h.estY_zero ω], condExp_zero]
    refine (condExp_nonneg (m := ℱ 0) (μ := μ)
      (ae_of_all _ fun ω ↦ norm_nonneg (z 1 ω - z 0 ω))).mono fun ω (h0 : 0 ≤ _) ↦ ?_
    have := h.hM_pos; simp only [Pi.zero_apply, vGamma_sarahV_zero, mul_zero, zero_add]; positivity
  | succ k =>
    let r := Real.sqrt (1 - 1 / p)
    let g : Ω → ℝ := fun ω ↦ ‖errY P sched z estY k ω‖ +
      M * ‖vPt sched z (k + 1) ω - vPt sched z k ω‖
    have hsm_dv := (sm_extrapY h (k + 1)).sub ((sm_extrapY h k).mono (ℱ.mono (Nat.le_succ k)))
    have hsm_g : StronglyMeasurable[ℱ (k + 1)] g :=
      (sm_errY h k).norm.add (stronglyMeasurable_const.mul hsm_dv.norm)
    have hint_g : Integrable g μ := by
      obtain ⟨Rz, _, _, _, hRz, _, _⟩ := exists_uniform_bounds h
      exact (integrable_err_pairs h k).2.1.add (((integrable_norm_and_sq_of_bdd (μ := μ)
        (ℱ.le (k + 1)) hsm_dv (C := 2 * Rz) fun ω ↦ ((norm_sub_le _ _).trans
          (add_le_add (hRz (k + 1) ω).2 (hRz k ω).2)).trans_eq (two_mul Rz).symm).1).const_mul M)
    have hle_ℱx : μ[fun ω ↦ ‖errY P sched z estY (k + 1) ω‖ | ℱx (k + 1)] ≤ᵐ[μ]
        fun ω ↦ r * (g ω + M * ‖(z (k + 2) ω).fst - (z (k + 1) ω).fst‖) :=
      (sarah_y_cores h k).2.mono fun ω hω ↦ hω.trans (mul_le_mul_of_nonneg_left (by
        dsimp only [g]; nlinarith [norm_mkBlock_sub_le (z (k + 2) ω).fst (z (k + 1) ω).fst
          (vPt sched z (k + 1) ω) (vPt sched z k ω), h.hM_pos]) (Real.sqrt_nonneg _))
    filter_upwards [condExp_add (integrable_err_pairs h (k + 1)).1.1
        (integrable_err_pairs h (k + 1)).2.1 (ℱ (k + 1)), (sarah_x_cores h k).2,
      condExp_tower_affine (h.hℱ_le_ℱx (k + 1)) (ℱx.le (k + 1)) hsm_g hint_g
        (integrable_diff_pairs h (k + 1)).2.1 hle_ℱx,
      condExp_mono (m := ℱ (k + 1)) (integrable_diff_pairs h (k + 1)).2.1
        (integrable_diff_pairs h (k + 1)).1.1
        (ae_of_all _ fun ω ↦ norm_fst_le_block (z (k + 2) ω - z (k + 1) ω)),
      condExp_nonneg (m := ℱ (k + 1)) (μ := μ)
        (ae_of_all _ fun ω ↦ norm_nonneg (z (k + 2) ω - z (k + 1) ω))] with
      ω hadd_ω hx_ω hy_ω hdx_le hdz_nn
    change μ[fun ω' ↦ ‖errX P sched z estX (k + 1) ω'‖ +
      ‖errY P sched z estY (k + 1) ω'‖ | ℱ (k + 1)] ω = _ at hadd_ω
    set dx0 := μ[fun ω' ↦ ‖(z (k + 2) ω').fst - (z (k + 1) ω').fst‖ | ℱ (k + 1)] ω
    set dz0 := μ[fun ω' ↦ ‖z (k + 2) ω' - z (k + 1) ω'‖ | ℱ (k + 1)] ω
    have hcombo := l1_block_combo_le sched.γ₁ sched.γ₂ (z (k + 1) ω - z k ω)
      (z k ω - histAt (fun m ↦ z m ω) ((k : ℤ) - 1))
      (histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2))
    simp only [WithLp.sub_fst, WithLp.sub_snd, histAt_map WithLp.fst, histAt_map WithLp.snd]
      at hcombo
    set C := Real.sqrt (6 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2))
    have hinner : ‖mkBlock (uPt sched z (k + 1) ω) (z (k + 1) ω).snd -
          mkBlock (uPt sched z k ω) (z k ω).snd‖ + ‖vPt sched z (k + 1) ω - vPt sched z k ω‖ +
        dx0 ≤ C * (dz0 + ‖z (k + 1) ω - z k ω‖ + ‖z k ω - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ +
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖) := by
      have : (1 : ℝ) ≤ C := (by simp : (1 : ℝ) = Real.sqrt 1) ▸
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg sched.γ₁, sq_nonneg sched.γ₂])
      have : dx0 ≤ dz0 := hdx_le; have : 0 ≤ dz0 := hdz_nn
      nlinarith [norm_mkBlock_sub_le (uPt sched z (k + 1) ω) (uPt sched z k ω)
        (z (k + 1) ω).snd (z k ω).snd, (extrap_step_bounds k (norm_extrapX_sub_le sched
        (fun m ↦ (z m ω).fst)) (norm_extrapX_sub_sq_le sched (fun m ↦ (z m ω).fst))).2,
        (extrap_step_bounds k (norm_extrapY_sub_le sched (fun m ↦ (z m ω).snd))
        (norm_extrapY_sub_sq_le sched (fun m ↦ (z m ω).snd))).2]
    have hscaled := mul_le_mul_of_nonneg_left hinner
      (mul_nonneg (Real.sqrt_nonneg (1 - 1 / p)) h.hM_pos.le)
    have hV2 : r * M * C =
        M * Real.sqrt (6 * (1 - 1 / p) * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) := by
      dsimp only [r, C]; rw [mul_comm _ M, mul_assoc, ← Real.sqrt_mul h1p]; congr 2; ring
    have hadd_xy := add_le_add hx_ω hy_ω
    rw [hadd_ω, vGamma_sarahV_succ, histAt_natCast, histAt_succ_sub_one, histAt_succ_sub_two,
      histAt_succ_sub_three, ← hV2]
    dsimp only [errX, errY, uPt, vPt, g, r, Pi.add_apply] at hadd_xy hscaled ⊢; linarith

/-! ### 4. Geometric Decay and Estimator Convergence (Appendix B, Lemmas B.2–B.3) -/

/-- **Appendix B, Lemma B.2 (`(B.6)`)**: geometric decay of `vUpsilon 2 (sarahV ...)` with exact
rate `ρ = 1 / p` and constant
`V_Υ = 6 * (1 - 1 / p) * M ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2)`. -/
theorem sarah_geom_decay (h : IsSARAHRun P sched b p ℱ ℱx μ z estX estY px py Ix Iy M) (k : ℕ) :
    μ[vUpsilon 2 (sarahV P sched z estX estY) (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦
      (1 - 1 / p) * vUpsilon 2 (sarahV P sched z estX estY) k ω +
        (6 * (1 - 1 / p) * M ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) *
          (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω +
            ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
            ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2 +
            ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖ ^ 2) := by
  rw [show vUpsilon 2 (sarahV P sched z estX estY) (k + 1) = _ from
    funext fun ω ↦ vUpsilon_sarahV_succ P sched z estX estY k ω]; exact sarah_mse_bound h k

private lemma geom_rec_unroll {r : ℝ} (hr0 : 0 ≤ r) {u a : ℕ → ℝ} (hu0 : u 0 = 0)
    (hstep : ∀ k, u (k + 1) ≤ r * u k + a k) :
    ∀ k, u k ≤ ∑ l ∈ Finset.range k, r ^ (k - 1 - l) * a l := fun k ↦ by
  induction k with | zero => simp [hu0] | succ k ih =>
    refine (hstep k).trans ((add_le_add (mul_le_mul_of_nonneg_left ih hr0) le_rfl).trans_eq ?_)
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [show k - l = (k - 1 - l) + 1 by have := Finset.mem_range.mp hl; omega, pow_succ]; ring

/-- **Appendix B, Lemma B.3 (Estimator convergence)**: if `𝔼 ‖z_k - z_{k-1}‖² → 0`, then
`𝔼 Υ_k → 0` and `𝔼 Γ_k → 0` as `k → ∞`. -/
theorem sarah_estimator_conv (h : IsSARAHRun P sched b p ℱ ℱx μ z estX estY px py Ix Iy M)
    (hlim : Tendsto (fun k : ℕ ↦
      ∫ ω, ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, vUpsilon 2 (sarahV P sched z estX estY) k ω ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, vGamma 2 (sarahV P sched z estX estY) k ω ∂μ) atTop (𝓝 0) := by
  let v := sarahV P sched z estX estY
  let u : ℕ → ℝ := fun k ↦ ∫ ω, vUpsilon 2 v k ω ∂μ
  let d : ℕ → ℝ := fun k ↦
    ∫ ω, ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 ∂μ
  let V : ℝ := 6 * (1 - 1 / p) * M ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2)
  have h1p := one_sub_inv_p_nonneg h; have hd_nn k : 0 ≤ d k := integral_nonneg fun _ ↦ sq_nonneg _
  have h1p_lt1 : 1 - 1 / p < 1 := by
    linarith [div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one h.hp)]
  let a : ℕ → ℝ := fun k ↦ V * (d (k + 1) + d k + d (k - 1) + d (k - 2))
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (by dsimp only [V]; positivity)
    (by linarith [hd_nn (k + 1), hd_nn k, hd_nn (k - 1), hd_nn (k - 2)])
  have hint_up : ∀ k, Integrable (vUpsilon 2 v k) μ := fun k ↦ by
    rw [show vUpsilon 2 v k = _ from funext fun ω ↦ vUpsilon_def 2 v k ω]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (integrable_sarahV_pair h k i).2
  have hshift : ∀ k j : ℕ, ∫ ω, ‖histAt (fun m ↦ z m ω) ((k : ℤ) - j) -
      histAt (fun m ↦ z m ω) ((k : ℤ) - ((j + 1 : ℕ) : ℤ))‖ ^ 2 ∂μ = d (k - j) := fun k j ↦ by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
    by_cases hkj : j ≤ k
    · rw [show ((k - j : ℕ) : ℤ) = (k : ℤ) - j by omega,
        show ((k : ℤ) - j - 1) = (k : ℤ) - ((j + 1 : ℕ) : ℤ) by omega]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hkj), Nat.cast_zero]
      simp only [histAt_def, show (k : ℤ) - j ≤ 0 by omega, le_refl,
        show (k : ℤ) - ((j + 1 : ℕ) : ℤ) ≤ 0 by omega, show (0 : ℤ) - 1 ≤ 0 by omega, ↓reduceIte]
  have hstep : ∀ k, u (k + 1) ≤ (1 - 1 / p) * u k + a k := fun k ↦ by
    let zH (ω : Ω) (t : ℤ) := histAt (fun m ↦ z m ω) t
    let f1 : Ω → ℝ := fun ω ↦ μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω
    let f2 : Ω → ℝ := fun ω ↦ ‖zH ω k - zH ω ((k : ℤ) - 1)‖ ^ 2
    let f3 : Ω → ℝ := fun ω ↦ ‖zH ω ((k : ℤ) - 1) - zH ω ((k : ℤ) - 2)‖ ^ 2
    let f4 : Ω → ℝ := fun ω ↦ ‖zH ω ((k : ℤ) - 2) - zH ω ((k : ℤ) - 3)‖ ^ 2
    have hf2 : Integrable f2 μ := by simpa [f2, zH] using integrable_hist_diff_sq h k 0
    have hf3 : Integrable f3 μ := by simpa [f3, zH] using integrable_hist_diff_sq h k 1
    have hf4 : Integrable f4 μ := by simpa [f4, zH] using integrable_hist_diff_sq h k 2
    have hf12 : Integrable (fun ω ↦ f1 ω + f2 ω) μ := integrable_condExp.add hf2
    have hf123 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) μ := hf12.add hf3
    have hf1234 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω + f4 ω) μ := hf123.add hf4
    have hle := integral_mono_ae integrable_condExp (show Integrable (fun ω ↦
      (1 - 1 / p) * vUpsilon 2 v k ω + V * (f1 ω + f2 ω + f3 ω + f4 ω)) μ from
      ((hint_up k).const_mul _).add (hf1234.const_mul V)) (sarah_geom_decay h k)
    have heq1 : ∫ ω, f1 ω ∂μ = d (k + 1) := (integral_condExp (ℱ.le k)).trans (integral_congr_ae
      (ae_of_all _ fun ω ↦ by dsimp only; rw [histAt_natCast, histAt_succ_sub_one]))
    have heq3 : ∫ ω, f3 ω ∂μ = d (k - 1) := by simpa [f3, zH] using hshift k 1
    have heq4 : ∫ ω, f4 ω ∂μ = d (k - 2) := by simpa [f4, zH] using hshift k 2
    rw [integral_condExp (ℱ.le k), integral_add ((hint_up k).const_mul _) (hf1234.const_mul V),
      integral_const_mul, integral_const_mul, integral_add hf123 hf4, integral_add hf12 hf3,
      integral_add integrable_condExp hf2, heq1, heq3, heq4] at hle; exact hle
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have h0 := (((hlim.comp (tendsto_add_atTop_nat 1)).add hlim).add
      (hlim.comp (tendsto_sub_atTop_nat 1))).add (hlim.comp (tendsto_sub_atTop_nat 2))
    simpa only [a, d, Function.comp_apply, add_zero, mul_zero] using h0.const_mul V
  have hu_lim : Tendsto u atTop (𝓝 0) := squeeze_zero
    (fun k ↦ integral_nonneg fun ω ↦ vUpsilon_nonneg 2 v k ω)
    (geom_rec_unroll h1p (by simp [u, v]) hstep) (tendsto_geom_conv_zero h1p h1p_lt1 ha_nn ha_lim)
  have hg_le : ∀ k, ∫ ω, vGamma 2 v k ω ∂μ ≤ Real.sqrt (2 * u k) := fun k ↦ by
    have hg_eq : vGamma 2 v k = fun ω ↦ ∑ i : Fin 2, v k i ω := funext fun ω ↦ vGamma_def 2 v k ω
    have hsq : ∀ ω, (vGamma 2 v k ω) ^ 2 ≤ 2 * vUpsilon 2 v k ω := fun ω ↦ vGamma_sq_le 2 v k ω
    have hg2 : Integrable (fun ω ↦ (vGamma 2 v k ω) ^ 2) μ := ((hint_up k).const_mul 2).mono'
      ((by rw [hg_eq]; exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        adapted_sarahV h i k).pow 2 : StronglyMeasurable[ℱ k] _).mono (ℱ.le k)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq ω)
    exact integral_le_sqrt_integral_sq (vGamma_nonneg 2 (sarahV_nonneg P sched z estX estY) k)
      (by rw [hg_eq]; exact integrable_finsetSum _ fun i _ ↦ (integrable_sarahV_pair h k i).1)
      hg2 ((integral_mono hg2 ((hint_up k).const_mul 2) hsq).trans_eq (integral_const_mul 2 _))
  exact ⟨hu_lim, squeeze_zero (fun k ↦ integral_nonneg fun ω ↦
      vGamma_nonneg 2 (sarahV_nonneg P sched z estX estY) k ω) hg_le (by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp (by simpa only [mul_zero] using hu_lim.const_mul 2))⟩

/-! ### 5. Proposition 3.1 (SARAH Part) -/

/-- **Section 3, Proposition 3.1 (SARAH part)**: every bounded SARAH run for STiBPALM satisfies
`IsVarianceReducedEstimator` with `s = 2`, variance-tracking vector `sarahV`, and exact constants
`V₁ = V_Υ = 6 * (1 - 1 / p) * M ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2)`,
`V₂ = M * Real.sqrt (6 * (1 - 1 / p) * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2))`, and `ρ = 1 / p`. -/
theorem isVarianceReducedEstimator_sarah
    (h : IsSARAHRun P sched b p ℱ ℱx μ z estX estY px py Ix Iy M) :
    IsVarianceReducedEstimator P sched ℱ μ z estX estY 2 (sarahV P sched z estX estY)
      (6 * (1 - 1 / p) * M ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2))
      (M * Real.sqrt (6 * (1 - 1 / p) * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2)))
      (6 * (1 - 1 / p) * M ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2))
      (1 / p) := by
  have h1p := one_sub_inv_p_nonneg h; have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one h.hp
  have h1p_le1 : 1 - 1 / p ≤ 1 := by linarith [div_nonneg zero_le_one hp_pos.le]
  have hsqrt_le1 : Real.sqrt (1 - 1 / p) ≤ 1 := (Real.sqrt_le_sqrt h1p_le1).trans Real.sqrt_one.le
  exact
    { V₁_nonneg := by positivity, V_Υ_nonneg := by positivity
      V₂_nonneg := mul_nonneg h.hM_pos.le (Real.sqrt_nonneg _)
      ρ_mem := ⟨div_pos zero_lt_one hp_pos, (div_le_one hp_pos).mpr h.hp⟩
      v_nonneg := sarahV_nonneg P sched z estX estY, adapted_v := adapted_sarahV h
      integrable_v_sq := fun k i ↦ (integrable_sarahV_pair h k i).2
      integrable_v := fun k i ↦ (integrable_sarahV_pair h k i).1
      integrable_err_sq := fun k ↦ (integrable_err_pairs h k).1.2.add (integrable_err_pairs h k).2.2
      integrable_err := fun k ↦ (integrable_err_pairs h k).1.1.add (integrable_err_pairs h k).2.1
      integrable_diff_sq := fun k ↦ (integrable_diff_pairs h k).1.2
      integrable_diff := fun k ↦ (integrable_diff_pairs h k).1.1
      mse_bound := fun k ↦ (sarah_mse_bound h k).mono fun ω hω ↦ by
        nlinarith [vUpsilon_nonneg 2 (sarahV P sched z estX estY) k ω]
      l1_bound := fun k ↦ (sarah_l1_bound h k).mono fun ω hω ↦ by
        nlinarith [vGamma_nonneg 2 (sarahV_nonneg P sched z estX estY) k ω]
      geom_decay := sarah_geom_decay h, estimator_conv := sarah_estimator_conv h }

end SARAHAnalysis

end Papers.arxiv_2307_05287
