module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Liu, Ta Duy Nguyen, Thien Hang
   Nguyen, Alina Ene, Huy Lê Nguyen, "High Probability Convergence of Stochastic Gradient
   Methods", arXiv:2302.14843, https://arxiv.org/abs/2302.14843. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import Papers.arxiv_2302_14843.CondSubgaussianMartingale

/-!
# Convex Stochastic Mirror Descent: Core Concentration (`arXiv:2302.14843`, Section 3.1)

This module formalizes Algorithm 1 (`alg:md`, Stochastic Mirror Descent), the reusable backward
quadratic weight recurrence, the deterministic one-step descent inequality
(`lem:md-basic-analysis`), the conditional exponential moment bound
(`thm:md-concentration-subgaussian`), and the general weighted high-probability convergence bound
(`cor:md-convergence`) on an arbitrary real normed vector space `E` under standard Lean axioms.
Concrete step-size schedules, `thm:md-convergence`, and the Rademacher non-vacuity witness live in
`Papers.arxiv_2302_14843.MirrorDescentConvergence`.

## Main declarations

- `Papers.arxiv_2302_14843.sum_inv_Icc_le_one_add_log`: harmonic sum bound
  `∑_{t=1}^T 1 / t ≤ 1 + log T`.
- `Papers.arxiv_2302_14843.backwardWeightSeq`,
  `Papers.arxiv_2302_14843.backwardWeightSeq_bounds`: backward recurrence
  `w_{t-1} = w_t + a_t w_t^2` with `w_T = 1 / (2 C)` and `C = ∑_{i=1}^T a_i`.
- `Papers.arxiv_2302_14843.IsSMDSequence`: formalization of Algorithm 1 (`alg:md`).
- `Papers.arxiv_2302_14843.smd_basic_analysis`: one-step deterministic descent inequality
  (`lem:md-basic-analysis`).
- `Papers.arxiv_2302_14843.smd_concentration_subgaussian`: conditional MGF bound
  (`thm:md-concentration-subgaussian`).
- `Papers.arxiv_2302_14843.smd_convergence_of_weights`: general weighted high-probability bound
  (`cor:md-convergence`).

## Source correspondence

- `convex.tex:16-29`: `IsSMDSequence`.
- `convex.tex:72-79`, `appendix.tex:78-121`:
  `smd_basic_analysis`.
- `convex.tex:117-163`:
  `smd_concentration_subgaussian`.
- `convex.tex:166-174`, `appendix.tex:123-146`:
  `smd_convergence_of_weights`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2302_14843

/-! ### Reusable Helpers: Harmonic Sum, Backward Weight Recurrence, and Bregman Measurability -/

section Helpers

/-- Harmonic sum upper bound `∑_{t=1}^T 1/t ≤ 1 + log T` for every `1 ≤ T`. -/
theorem sum_inv_Icc_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (T : ℝ) := by
  have hsplit : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 T := by simp
  rw [hsplit, Finset.sum_insert hnotmem, Nat.cast_one, div_one]
  have hbij : ∑ t ∈ Finset.Icc 2 T, (1 : ℝ) / (t : ℝ) =
      ∑ t ∈ Finset.Icc 1 (T - 1), (1 : ℝ) / ((t : ℝ) + 1) := by
    refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro b hb; rw [Finset.mem_Icc] at hb
      refine ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Icc] at ht
      have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]; ring
      rw [hcast]
  rw [hbij]
  have hlog := Optimization.sum_inv_succ_le_log (T - 1)
  have hTcast : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by
    rw [Nat.cast_sub hT, Nat.cast_one]; ring
  rw [hTcast] at hlog
  linarith

/-- Backward quadratic weight recurrence defined from terminal weight `wT` at index `T`:
`w_{t-1} = w_t + a_t * w_t ^ 2` for `1 ≤ t ≤ T` (indexed by steps backward `k = T - t`). -/
def backwardWeightAux (a : ℕ → ℝ) (T : ℕ) (wT : ℝ) : ℕ → ℝ
  | 0 => wT
  | k + 1 =>
    let prev := backwardWeightAux a T wT k
    prev + a (T - k) * prev ^ 2

/-- Backward weight sequence `t ↦ w_t` satisfying `w_T = wT` and `w_{t-1} = w_t + a_t * w_t^2`
for all `1 ≤ t ≤ T`. -/
def backwardWeightSeq (a : ℕ → ℝ) (T : ℕ) (wT : ℝ) (t : ℕ) : ℝ :=
  backwardWeightAux a T wT (T - t)

/-- Definitional unfolding of `backwardWeightSeq`. -/
theorem backwardWeightSeq_def (a : ℕ → ℝ) (T : ℕ) (wT : ℝ) (t : ℕ) :
    backwardWeightSeq a T wT t = backwardWeightAux a T wT (T - t) := by
  rfl

@[simp]
theorem backwardWeightSeq_top (a : ℕ → ℝ) (T : ℕ) (wT : ℝ) :
    backwardWeightSeq a T wT T = wT := by
  simp [backwardWeightSeq_def, backwardWeightAux]

/-- One-step backward recurrence identity `w (t - 1) = w t + a t * (w t) ^ 2` for `1 ≤ t ≤ T`. -/
theorem backwardWeightSeq_pred (a : ℕ → ℝ) {T t : ℕ} (wT : ℝ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    backwardWeightSeq a T wT (t - 1) =
      backwardWeightSeq a T wT t + a t * backwardWeightSeq a T wT t ^ 2 := by
  have hsub : T - (t - 1) = (T - t) + 1 := by omega
  have hidx : T - (T - t) = t := by omega
  simp only [backwardWeightSeq_def, hsub, backwardWeightAux, hidx]

/-- Bounds for `w := backwardWeightSeq a T (1 / (2 * C))` when `C = ∑_{i=1}^T a i > 0` and
`a i ≥ 0` on `Icc 1 T`: for all `t ≤ T`, `w` is antitone,
`1 / (2 * C) ≤ w t ≤ 1 / (C + ∑_{i=1}^t a i) ≤ 1 / C`. -/
theorem backwardWeightSeq_bounds {a : ℕ → ℝ} {T : ℕ} (ha : ∀ i ∈ Finset.Icc 1 T, 0 ≤ a i)
    (hC : 0 < ∑ i ∈ Finset.Icc 1 T, a i) :
    let C := ∑ i ∈ Finset.Icc 1 T, a i
    let w := backwardWeightSeq a T (1 / (2 * C))
    (∀ t ≤ T, 1 / (2 * C) ≤ w t) ∧
    (∀ t ≤ T, w t ≤ 1 / (C + ∑ i ∈ Finset.Icc 1 t, a i)) ∧
    (∀ t ∈ Finset.Icc 1 T, w t ≤ w (t - 1)) := by
  intro C w
  have hstep_le : ∀ t ∈ Finset.Icc 1 T, w t ≤ w (t - 1) := fun t ht ↦ by
    rw [Finset.mem_Icc] at ht
    dsimp only [w]
    rw [backwardWeightSeq_pred a (1 / (2 * C)) ht.1 ht.2]
    have ha_t : 0 ≤ a t := ha t (Finset.mem_Icc.mpr ht)
    nlinarith [sq_nonneg (backwardWeightSeq a T (1 / (2 * C)) t)]
  have hlo : ∀ k ≤ T, 1 / (2 * C) ≤ w (T - k) := by
    intro k hk
    induction k with
    | zero => simp [w]
    | succ k ih =>
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      have ht1 : 1 ≤ T - k := by omega
      have htT : T - k ≤ T := by omega
      have hpred : T - (k + 1) = (T - k) - 1 := by omega
      rw [hpred]
      exact (ih hk').trans (hstep_le (T - k) (Finset.mem_Icc.mpr ⟨ht1, htT⟩))
  have hhi : ∀ k ≤ T, w (T - k) ≤ 1 / (C + ∑ i ∈ Finset.Icc 1 (T - k), a i) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.sub_zero, w, backwardWeightSeq_top]
      have h2 : C + C = 2 * C := by ring
      rw [show ∑ i ∈ Finset.Icc 1 T, a i = C from rfl, h2]
    | succ k ih =>
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      let t := T - k
      have ht1 : 1 ≤ t := by omega
      have htT : t ≤ T := by omega
      have hpred : T - (k + 1) = t - 1 := by omega
      rw [hpred]
      dsimp only [w]
      rw [backwardWeightSeq_pred a (1 / (2 * C)) ht1 htT]
      have hih : backwardWeightSeq a T (1 / (2 * C)) t ≤
          1 / (C + ∑ i ∈ Finset.Icc 1 t, a i) := ih hk'
      have hwt_nn : 0 ≤ backwardWeightSeq a T (1 / (2 * C)) t :=
        le_trans (by positivity : (0 : ℝ) ≤ 1 / (2 * C)) (hlo k hk')
      have ha_t : 0 ≤ a t := ha t (Finset.mem_Icc.mpr ⟨ht1, htT⟩)
      have hsum_nn_prev : 0 ≤ ∑ i ∈ Finset.Icc 1 (t - 1), a i :=
        Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hi).1, le_trans (Finset.mem_Icc.mp hi).2 (by omega)⟩)
      have hsum_split : ∑ i ∈ Finset.Icc 1 t, a i =
          (∑ i ∈ Finset.Icc 1 (t - 1), a i) + a t := by
        have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
      set D_curr : ℝ := C + ∑ i ∈ Finset.Icc 1 t, a i
      set D_prev : ℝ := C + ∑ i ∈ Finset.Icc 1 (t - 1), a i
      have hD_prev_pos : 0 < D_prev := by linarith
      have hD_curr_eq : D_curr = D_prev + a t := by
        dsimp [D_curr, D_prev]; linarith
      have hD_curr_pos : 0 < D_curr := by linarith
      have hD_le : D_prev ≤ D_curr := by linarith
      have hsq : backwardWeightSeq a T (1 / (2 * C)) t ^ 2 ≤ (1 / D_curr) ^ 2 := by
        nlinarith [hih, hwt_nn]
      calc
        backwardWeightSeq a T (1 / (2 * C)) t +
            a t * backwardWeightSeq a T (1 / (2 * C)) t ^ 2
            ≤ 1 / D_curr + a t * (1 / D_curr) ^ 2 := by nlinarith [hih, hsq, ha_t]
        _ = 1 / D_curr + a t / (D_curr * D_curr) := by ring
        _ ≤ 1 / D_curr + a t / (D_prev * D_curr) := by gcongr
        _ = 1 / D_prev := by
          have h1 : D_prev ≠ 0 := hD_prev_pos.ne'
          have h2 : D_curr ≠ 0 := hD_curr_pos.ne'
          field_simp
          linarith
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, hstep_le⟩
  · simpa only [Nat.sub_sub_self ht] using hlo (T - t) (Nat.sub_le T t)
  · simpa only [Nat.sub_sub_self ht] using hhi (T - t) (Nat.sub_le T t)

/-- Continuity on `𝒳` of the Bregman divergence `y ↦ bregmanDivergence ψ x₀ y` when `ψ` is
differentiable on `𝒳` and `fderiv ℝ ψ` is continuous on `𝒳`. -/
theorem continuousOn_bregmanDivergence_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝒳 : Set E} {ψ : E → ℝ} (hψ_diff : ∀ x ∈ 𝒳, DifferentiableAt ℝ ψ x)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳) (x₀ : E) :
    ContinuousOn (fun y ↦ bregmanDivergence ψ x₀ y) 𝒳 := by
  have hψ_cont : ContinuousOn ψ 𝒳 :=
    fun y hy ↦ (hψ_diff y hy).continuousAt.continuousWithinAt
  have hpair : ContinuousOn (fun y : E ↦ (fderiv ℝ ψ y, x₀ - y)) 𝒳 :=
    hψ_fderiv_cont.prodMk (continuousOn_const.sub continuousOn_id)
  have hlin : ContinuousOn (fun y : E ↦ (fderiv ℝ ψ y) (x₀ - y)) 𝒳 :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn hpair
  have heq : (fun y ↦ bregmanDivergence ψ x₀ y) =
      fun y ↦ ψ x₀ - ψ y - (fderiv ℝ ψ y) (x₀ - y) := by
    ext y; exact bregmanDivergence_def ψ x₀ y
  rw [heq]
  exact (continuousOn_const.sub hψ_cont).sub hlin

/-- Zero-step Bregman proximal minimizer is a fixed point under `1`-strong convexity. -/
theorem eq_of_isMinOn_bregmanProxObj_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝒳 : Set E} {ψ : E → ℝ} {y z : E} (hψ : StrongConvexOn 𝒳 1 ψ)
    (hy : y ∈ 𝒳) (hz : z ∈ 𝒳) (hψ_diff : DifferentiableAt ℝ ψ y)
    (hmin : IsMinOn (Optimization.bregmanProxObj ψ 0 1 y) 𝒳 z) :
    z = y := by
  have h1 := Optimization.bregmanProx_eq_of_isMinOn hψ zero_lt_one zero_lt_one hz hmin
  have h2 := Optimization.bregmanProx_zero hψ zero_lt_one zero_lt_one hy hψ_diff
  exact h1.symm.trans h2

end Helpers

/-! ### Algorithm 1 (`alg:md`), Increments, and One-Step Descent (`lem:md-basic-analysis`) -/

section AlgorithmAndBasic

/-- Formalization of Algorithm 1 (`alg:md`, Stochastic Mirror Descent): iterates `x 1, ..., x (T+1)`
stay in `𝒳`, are adapted to `ℱ`, stochastic gradients `hn 1, ..., hn T` are `ℱ (t+1)`-measurable,
and each `x (t+1) ω` solves the Bregman proximal subproblem over `𝒳`. -/
def IsSMDSequence {Ω E : Type*} [m0 : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℱ : Filtration ℕ m0) (T : ℕ) (𝒳 : Set E) (ψ : E → ℝ) (η : ℕ → ℝ)
    (x : ℕ → Ω → E) (hn : ℕ → Ω → StrongDual ℝ E) : Prop :=
  (∀ t ∈ Finset.Icc 1 (T + 1), StronglyMeasurable[ℱ t] (x t) ∧ ∀ ω, x t ω ∈ 𝒳) ∧
  (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t) ∧
    ∀ ω, IsMinOn (Optimization.bregmanProxObj ψ (η t • hn t ω) 1 (x t ω)) 𝒳 (x (t + 1) ω))

/-- Definitional unfolding of `IsSMDSequence`. -/
theorem isSMDSequence_def {Ω E : Type*} [m0 : MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℱ : Filtration ℕ m0) (T : ℕ) (𝒳 : Set E) (ψ : E → ℝ) (η : ℕ → ℝ)
    (x : ℕ → Ω → E) (hn : ℕ → Ω → StrongDual ℝ E) :
    IsSMDSequence ℱ T 𝒳 ψ η x hn =
      ((∀ t ∈ Finset.Icc 1 (T + 1), StronglyMeasurable[ℱ t] (x t) ∧ ∀ ω, x t ω ∈ 𝒳) ∧
      (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t) ∧
        ∀ ω, IsMinOn (Optimization.bregmanProxObj ψ (η t • hn t ω) 1 (x t ω)) 𝒳
          (x (t + 1) ω))) := by
  rfl

/-- Logical equivalence characterizing `IsSMDSequence`. -/
@[simp]
theorem isSMDSequence_iff {Ω E : Type*} [m0 : MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ℱ : Filtration ℕ m0} {T : ℕ} {𝒳 : Set E} {ψ : E → ℝ} {η : ℕ → ℝ}
    {x : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} :
    IsSMDSequence ℱ T 𝒳 ψ η x hn ↔
      (∀ t ∈ Finset.Icc 1 (T + 1), StronglyMeasurable[ℱ t] (x t) ∧ ∀ ω, x t ω ∈ 𝒳) ∧
      (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t) ∧
        ∀ ω, IsMinOn (Optimization.bregmanProxObj ψ (η t • hn t ω) 1 (x t ω)) 𝒳
          (x (t + 1) ω)) := by
  rfl

/-- One-step SMD potential increment `A_t` from `lem:md-basic-analysis`. -/
noncomputable def smdIncrement {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ψ : E → ℝ) (G : ℝ) (η : ℕ → ℝ) (x : ℕ → Ω → E) (xStar : E) (t : ℕ) (ω : Ω) : ℝ :=
  η t * (f (x t ω) - f xStar) - η t ^ 2 * G ^ 2 +
    bregmanDivergence ψ xStar (x (t + 1) ω) - bregmanDivergence ψ xStar (x t ω)

/-- Definitional unfolding of `smdIncrement`. -/
theorem smdIncrement_def {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ψ : E → ℝ) (G : ℝ) (η : ℕ → ℝ) (x : ℕ → Ω → E) (xStar : E) (t : ℕ) :
    smdIncrement f ψ G η x xStar t = fun ω ↦
      η t * (f (x t ω) - f xStar) - η t ^ 2 * G ^ 2 +
        bregmanDivergence ψ xStar (x (t + 1) ω) - bregmanDivergence ψ xStar (x t ω) := by
  rfl

@[simp]
theorem smdIncrement_apply {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ψ : E → ℝ) (G : ℝ) (η : ℕ → ℝ) (x : ℕ → Ω → E) (xStar : E) (t : ℕ) (ω : Ω) :
    smdIncrement f ψ G η x xStar t ω =
      η t * (f (x t ω) - f xStar) - η t ^ 2 * G ^ 2 +
        bregmanDivergence ψ xStar (x (t + 1) ω) - bregmanDivergence ψ xStar (x t ω) := by
  rfl

/-- Weighted SMD martingale increment `Z_t = w_t A_t - 6 σ^2 η_t^2 w_t^2 D_ψ(x*, x_t)`. -/
noncomputable def smdWeightedIncrement {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ψ : E → ℝ) (G σ : ℝ) (η w : ℕ → ℝ) (x : ℕ → Ω → E) (xStar : E) (t : ℕ) (ω : Ω) : ℝ :=
  w t * smdIncrement f ψ G η x xStar t ω -
    (6 * σ ^ 2 * η t ^ 2 * w t ^ 2) * bregmanDivergence ψ xStar (x t ω)

/-- Definitional unfolding of `smdWeightedIncrement`. -/
theorem smdWeightedIncrement_def {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ψ : E → ℝ) (G σ : ℝ) (η w : ℕ → ℝ) (x : ℕ → Ω → E) (xStar : E) (t : ℕ) :
    smdWeightedIncrement f ψ G σ η w x xStar t = fun ω ↦
      w t * smdIncrement f ψ G η x xStar t ω -
        (6 * σ ^ 2 * η t ^ 2 * w t ^ 2) * bregmanDivergence ψ xStar (x t ω) := by
  rfl

@[simp]
theorem smdWeightedIncrement_apply {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ψ : E → ℝ) (G σ : ℝ) (η w : ℕ → ℝ) (x : ℕ → Ω → E) (xStar : E) (t : ℕ) (ω : Ω) :
    smdWeightedIncrement f ψ G σ η w x xStar t ω =
      w t * smdIncrement f ψ G η x xStar t ω -
        (6 * σ ^ 2 * η t ^ 2 * w t ^ 2) * bregmanDivergence ψ xStar (x t ω) := by
  rfl

/-- One-step deterministic descent inequality for Stochastic Mirror Descent
(`lem:md-basic-analysis`). -/
theorem smd_basic_analysis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝒳 : Set E} {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G η : ℝ}
    {x_t x_next xStar : E} {hn_t : StrongDual ℝ E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ x ∈ 𝒳, HasFDerivWithinAt f (gradf x) 𝒳 x)
    (hG : ∀ x ∈ 𝒳, ‖gradf x‖ ≤ G)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ x ∈ 𝒳, DifferentiableAt ℝ ψ x)
    (hx_t : x_t ∈ 𝒳) (hx_next : x_next ∈ 𝒳) (hxStar : xStar ∈ 𝒳)
    (hη : 0 ≤ η)
    (hmin_prox : IsMinOn (Optimization.bregmanProxObj ψ (η • hn_t) 1 x_t) 𝒳 x_next) :
    η * (f x_t - f xStar) - η ^ 2 * G ^ 2 +
        bregmanDivergence ψ xStar x_next - bregmanDivergence ψ xStar x_t ≤
      η * (hn_t - gradf x_t) (xStar - x_t) + η ^ 2 * ‖hn_t - gradf x_t‖ ^ 2 := by
  have hstep := Optimization.bregman_prox_mirror_step_le hψ zero_lt_one zero_lt_one
    hx_next hx_t hxStar hmin_prox (hψ_diff x_next hx_next) (hψ_diff x_t hx_t)
  have htan : f x_t + gradf x_t (xStar - x_t) ≤ f xStar :=
    (convexOn_iff_tangent_le_of_hasFDerivWithinAt hf.1 hgradf).mp hf xStar hxStar x_t hx_t
  have hgrad_split : gradf x_t (x_t - xStar) =
      (hn_t - gradf x_t) (xStar - x_t) + hn_t (x_t - xStar) := by
    have hneg : xStar - x_t = -(x_t - xStar) := by abel
    rw [hneg, map_neg, FunLike.coe_sub, Pi.sub_apply]
    ring
  have hf_gap : f x_t - f xStar ≤ (hn_t - gradf x_t) (xStar - x_t) + hn_t (x_t - xStar) := by
    have hneg : xStar - x_t = -(x_t - xStar) := by abel
    rw [hneg, map_neg] at htan
    linarith
  have hf_mul : η * (f x_t - f xStar) ≤
      η * (hn_t - gradf x_t) (xStar - x_t) + (η • hn_t) (x_t - xStar) := by
    have hmul := mul_le_mul_of_nonneg_left hf_gap hη
    simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_add] using hmul
  have hnorm_smul : ‖η • hn_t‖ ^ 2 / (2 * 1 * 1) = η ^ 2 * ‖hn_t‖ ^ 2 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hη, mul_pow]
    ring
  have hhn_eq : hn_t = (hn_t - gradf x_t) + gradf x_t := by abel
  have htri : ‖hn_t‖ ≤ ‖hn_t - gradf x_t‖ + G := by
    have h1 : ‖hn_t‖ ≤ ‖hn_t - gradf x_t‖ + ‖gradf x_t‖ :=
      (congrArg norm hhn_eq).le.trans (norm_add_le _ _)
    linarith [hG x_t hx_t]
  have hsq : ‖hn_t‖ ^ 2 ≤ 2 * (‖hn_t - gradf x_t‖ ^ 2 + G ^ 2) := by
    have h1 : ‖hn_t‖ ^ 2 ≤ (‖hn_t - gradf x_t‖ + G) ^ 2 := by
      nlinarith [htri, norm_nonneg hn_t, norm_nonneg (hn_t - gradf x_t), hG x_t hx_t]
    nlinarith [sq_nonneg (‖hn_t - gradf x_t‖ - G)]
  have hquad : η ^ 2 * ‖hn_t‖ ^ 2 / 2 ≤ η ^ 2 * (‖hn_t - gradf x_t‖ ^ 2 + G ^ 2) := by
    nlinarith [sq_nonneg η, hsq]
  rw [hnorm_smul, one_mul] at hstep
  linarith

end AlgorithmAndBasic

/-! ### Conditional MGF Concentration (`thm:md-concentration-subgaussian`) and Weighted Bound -/

section Concentration

variable {Ω E : Type*} [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure[m0] Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma smd_step_mgf_props (ℱ : Filtration ℕ m0) (T : ℕ) {𝒳 : Set E}
    {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G σ : ℝ} {η w : ℕ → ℝ}
    {x : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ z ∈ 𝒳, HasFDerivWithinAt f (gradf z) 𝒳 z)
    (hG : ∀ z ∈ 𝒳, ‖gradf z‖ ≤ G)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ z ∈ 𝒳, DifferentiableAt ℝ ψ z)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳)
    (hsmd : IsSMDSequence ℱ T 𝒳 ψ η x hn)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hwη : ∀ t ∈ Finset.Icc 1 T, w t * η t ^ 2 ≤ 1 / (4 * σ ^ 2)) :
    (∀ t ∈ Finset.Icc 1 T,
      StronglyMeasurable[ℱ (t + 1)] (smdWeightedIncrement f ψ G σ η w x xStar t)) ∧
    (∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ Real.exp (smdWeightedIncrement f ψ G σ η w x xStar t ω)) P) ∧
    (∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ Real.exp (smdWeightedIncrement f ψ G σ η w x xStar t ω) | ℱ t] ≤ᵐ[P]
        fun _ ↦ Real.exp (3 * σ ^ 2 * w t * η t ^ 2)) := by
  have hf_cont : ContinuousOn f 𝒳 := fun z hz ↦ (hgradf z hz).continuousWithinAt
  have hD_cont : ContinuousOn (fun y ↦ bregmanDivergence ψ xStar y) 𝒳 :=
    continuousOn_bregmanDivergence_right hψ_diff hψ_fderiv_cont xStar
  have hZm : ∀ t ∈ Finset.Icc 1 T,
      StronglyMeasurable[ℱ (t + 1)] (smdWeightedIncrement f ψ G σ η w x xStar t) := by
    intro t ht
    have ht1 : t ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, Nat.le_succ_of_le (Finset.mem_Icc.mp ht).2⟩
    have ht2 : t + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.le_succ_of_le (Finset.mem_Icc.mp ht).1,
        Nat.succ_le_succ (Finset.mem_Icc.mp ht).2⟩
    have hxt : StronglyMeasurable[ℱ (t + 1)] (x t) :=
      ((isSMDSequence_iff.mp hsmd).1 t ht1).1.mono (ℱ.mono (Nat.le_succ t))
    have hfx : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ f (x t ω)) :=
      ContinuousOn.comp_stronglyMeasurable_of_mem hxt ((isSMDSequence_iff.mp hsmd).1 t ht1).2
        hf_cont
    have hDt : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ bregmanDivergence ψ xStar (x t ω)) :=
      ContinuousOn.comp_stronglyMeasurable_of_mem hxt ((isSMDSequence_iff.mp hsmd).1 t ht1).2
        hD_cont
    have hDnext : StronglyMeasurable[ℱ (t + 1)]
        (fun ω ↦ bregmanDivergence ψ xStar (x (t + 1) ω)) :=
      ContinuousOn.comp_stronglyMeasurable_of_mem ((isSMDSequence_iff.mp hsmd).1 (t + 1) ht2).1
        ((isSMDSequence_iff.mp hsmd).1 (t + 1) ht2).2 hD_cont
    have hA : StronglyMeasurable[ℱ (t + 1)] (smdIncrement f ψ G η x xStar t) := by
      rw [smdIncrement_def]
      exact ((((hfx.sub stronglyMeasurable_const).const_mul (η t)).sub
        stronglyMeasurable_const).add hDnext).sub hDt
    rw [smdWeightedIncrement_def]
    exact (hA.const_mul (w t)).sub (hDt.const_mul _)
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ Real.exp (smdWeightedIncrement f ψ G σ η w x xStar t ω)) P ∧
        P[fun ω ↦ Real.exp (smdWeightedIncrement f ψ G σ η w x xStar t ω) | ℱ t] ≤ᵐ[P]
          fun _ ↦ Real.exp (3 * σ ^ 2 * w t * η t ^ 2) := by
    intro t ht
    have ht1 : t ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, Nat.le_succ_of_le (Finset.mem_Icc.mp ht).2⟩
    have ht2 : t + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.le_succ_of_le (Finset.mem_Icc.mp ht).1,
        Nat.succ_le_succ (Finset.mem_Icc.mp ht).2⟩
    have hσ : 0 < σ := (hξ_sg t ht).pos
    let a : Ω → E := fun ω ↦ (w t * η t) • (xStar - x t ω)
    let b : ℝ := Real.sqrt (w t) * η t
    let v_fn : Ω → ℝ := fun ω ↦ (6 * σ ^ 2 * η t ^ 2 * w t ^ 2) * bregmanDivergence ψ xStar (x t ω)
    have ha_sm : StronglyMeasurable[ℱ t] a :=
      (stronglyMeasurable_const.sub ((isSMDSequence_iff.mp hsmd).1 t ht1).1).const_smul (w t * η t)
    have hv_sm : StronglyMeasurable[ℱ t] v_fn :=
      (ContinuousOn.comp_stronglyMeasurable_of_mem ((isSMDSequence_iff.mp hsmd).1 t ht1).1
        ((isSMDSequence_iff.mp hsmd).1 t ht1).2 hD_cont).const_mul _
    have hb0 : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) (hη t ht)
    have hb_sq : b ^ 2 = w t * η t ^ 2 := by
      dsimp [b]; rw [mul_pow, Real.sq_sqrt (hw t ht)]
    have hb1 : b ≤ 1 / (2 * σ) := by
      have hsq_le : b ^ 2 ≤ (1 / (2 * σ)) ^ 2 := by
        rw [hb_sq]; convert hwη t ht using 1; ring
      nlinarith [hb0, show (0 : ℝ) < 1 / (2 * σ) by positivity]
    have hc₀ : ∀ᵐ ω ∂P,
        3 * (‖a ω‖ ^ 2 + b ^ 2) * σ ^ 2 - v_fn ω ≤ 3 * σ ^ 2 * w t * η t ^ 2 := by
      refine ae_of_all P fun ω ↦ ?_
      have hquad := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar
        (((isSMDSequence_iff.mp hsmd).1 t ht1).2 ω)
        (hψ_diff (x t ω) (((isSMDSequence_iff.mp hsmd).1 t ht1).2 ω))
      have hquad_mul := mul_le_mul_of_nonneg_left hquad
        (show (0 : ℝ) ≤ 6 * σ ^ 2 * η t ^ 2 * w t ^ 2 by positivity)
      have hanorm : ‖a ω‖ ^ 2 = (w t * η t) ^ 2 * ‖xStar - x t ω‖ ^ 2 := by
        dsimp [a]
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hw t ht) (hη t ht)), mul_pow]
      dsimp [v_fn]
      rw [hanorm, hb_sq]
      linarith [show 3 * ((w t * η t) ^ 2 * ‖xStar - x t ω‖ ^ 2 + w t * η t ^ 2) * σ ^ 2 -
          6 * σ ^ 2 * η t ^ 2 * w t ^ 2 * (1 / 2 * ‖xStar - x t ω‖ ^ 2) =
          3 * σ ^ 2 * w t * η t ^ 2 by ring]
    have hZ_le : smdWeightedIncrement f ψ G σ η w x xStar t ≤ᵐ[P]
        fun ω ↦ (hn t ω - gradf (x t ω)) (a ω) + b ^ 2 * ‖hn t ω - gradf (x t ω)‖ ^ 2 - v_fn ω := by
      refine ae_of_all P fun ω ↦ ?_
      have hbas := smd_basic_analysis hf hgradf hG hψ hψ_diff
        (((isSMDSequence_iff.mp hsmd).1 t ht1).2 ω)
        (((isSMDSequence_iff.mp hsmd).1 (t + 1) ht2).2 ω)
        hxStar (hη t ht) (((isSMDSequence_iff.mp hsmd).2 t ht).2 ω)
      have hmul := mul_le_mul_of_nonneg_left hbas (hw t ht)
      simp only [smdWeightedIncrement_apply, smdIncrement_apply, a, v_fn, map_smul, smul_eq_mul]
      rw [hb_sq]
      linarith
    have hres := condExp_exp_dual_le (ℱ.le t) (hξm t ht) (hξ_mean t ht) (hξ_sg t ht) ha_sm hb0 hb1
      hv_sm hc₀ ((hZm t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable hZ_le
    refine ⟨hres.1, ?_⟩
    filter_upwards [hres.2, hc₀] with ω hω1 hω2
    exact hω1.trans (Real.exp_le_exp.mpr hω2)
  exact ⟨hZm, fun t ht ↦ (hstep t ht).1, fun t ht ↦ (hstep t ht).2⟩

/-- Conditional MGF bound for Stochastic Mirror Descent (`thm:md-concentration-subgaussian`). -/
theorem smd_concentration_subgaussian (ℱ : Filtration ℕ m0) (T : ℕ) {𝒳 : Set E}
    {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G σ : ℝ} {η w : ℕ → ℝ}
    {x : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ z ∈ 𝒳, HasFDerivWithinAt f (gradf z) 𝒳 z)
    (hG : ∀ z ∈ 𝒳, ‖gradf z‖ ≤ G)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ z ∈ 𝒳, DifferentiableAt ℝ ψ z)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳)
    (hsmd : IsSMDSequence ℱ T 𝒳 ψ η x hn)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hwη : ∀ t ∈ Finset.Icc 1 T, w t * η t ^ 2 ≤ 1 / (4 * σ ^ 2)) :
    ∀ t ∈ Finset.Icc 1 (T + 1),
      Integrable (fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T,
        smdWeightedIncrement f ψ G σ η w x xStar i ω)) P ∧
      P[fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T,
          smdWeightedIncrement f ψ G σ η w x xStar i ω) | ℱ t] ≤ᵐ[P]
        fun _ ↦ Real.exp (3 * σ ^ 2 * ∑ i ∈ Finset.Icc t T, w i * η i ^ 2) := by
  obtain ⟨hZm, hZint, hZcond⟩ := smd_step_mgf_props ℱ T hf hgradf hG hψ hψ_diff hψ_fderiv_cont
    hxStar hsmd hξm hξ_mean hξ_sg hη hw hwη
  intro t ht
  have hmain := condExp_exp_sum_Icc_le ℱ T (smdWeightedIncrement f ψ G σ η w x xStar)
    (fun i ↦ 3 * σ ^ 2 * w i * η i ^ 2) hZm hZint hZcond t ht
  have hsum : ∑ i ∈ Finset.Icc t T, 3 * σ ^ 2 * w i * η i ^ 2 =
      3 * σ ^ 2 * ∑ i ∈ Finset.Icc t T, w i * η i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  simpa only [hsum] using hmain

/-- General weighted high-probability convergence bound for Stochastic Mirror Descent
(`cor:md-convergence`). -/
theorem smd_convergence_of_weights (ℱ : Filtration ℕ m0) (T : ℕ) {𝒳 : Set E}
    {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G σ δ : ℝ} {η w : ℕ → ℝ}
    {x : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ z ∈ 𝒳, HasFDerivWithinAt f (gradf z) 𝒳 z)
    (hG : ∀ z ∈ 𝒳, ‖gradf z‖ ≤ G)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ z ∈ 𝒳, DifferentiableAt ℝ ψ z)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳)
    (hsmd : IsSMDSequence ℱ T 𝒳 ψ η x hn)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hwη : ∀ t ∈ Finset.Icc 1 T, w t * η t ^ 2 ≤ 1 / (4 * σ ^ 2))
    (hw_rec : ∀ t ∈ Finset.Icc 1 T, w t + 6 * σ ^ 2 * η t ^ 2 * w t ^ 2 ≤ w (t - 1))
    (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω |
      ∑ t ∈ Finset.Icc 1 T, w t * η t * (f (x t ω) - f xStar) +
          w T * bregmanDivergence ψ xStar (x (T + 1) ω) ≤
        w 0 * bregmanDivergence ψ xStar (x 1 ω) +
          (G ^ 2 + 3 * σ ^ 2) * ∑ t ∈ Finset.Icc 1 T, w t * η t ^ 2 +
          Real.log (1 / δ)} := by
  obtain ⟨hZm, hZint, hZcond⟩ := smd_step_mgf_props ℱ T hf hgradf hG hψ hψ_diff hψ_fderiv_cont
    hxStar hsmd hξm hξ_mean hξ_sg hη hw hwη
  have hprob := measureReal_sum_Icc_le_prob ℱ T (smdWeightedIncrement f ψ G σ η w x xStar)
    (fun i ↦ 3 * σ ^ 2 * w i * η i ^ 2) hZm hZint hZcond hδ
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have htele : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N,
      (w t * bregmanDivergence ψ xStar (x (t + 1) ω) -
        w (t - 1) * bregmanDivergence ψ xStar (x t ω)) =
      w N * bregmanDivergence ψ xStar (x (N + 1) ω) -
        w 0 * bregmanDivergence ψ xStar (x 1 ω) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hS1_ge :
      ∑ t ∈ Finset.Icc 1 T, w t * η t * (f (x t ω) - f xStar) -
        G ^ 2 * ∑ t ∈ Finset.Icc 1 T, w t * η t ^ 2 +
        (w T * bregmanDivergence ψ xStar (x (T + 1) ω) -
          w 0 * bregmanDivergence ψ xStar (x 1 ω)) ≤
      ∑ t ∈ Finset.Icc 1 T, smdWeightedIncrement f ψ G σ η w x xStar t ω := by
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        w t * η t * (f (x t ω) - f xStar) - G ^ 2 * (w t * η t ^ 2) +
          (w t * bregmanDivergence ψ xStar (x (t + 1) ω) -
            w (t - 1) * bregmanDivergence ψ xStar (x t ω)) ≤
        smdWeightedIncrement f ψ G σ η w x xStar t ω := fun t ht ↦ by
      have ht1 : t ∈ Finset.Icc 1 (T + 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, Nat.le_succ_of_le (Finset.mem_Icc.mp ht).2⟩
      have hD_nn : 0 ≤ bregmanDivergence ψ xStar (x t ω) := by
        have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar
          (((isSMDSequence_iff.mp hsmd).1 t ht1).2 ω)
          (hψ_diff (x t ω) (((isSMDSequence_iff.mp hsmd).1 t ht1).2 ω))
        have hnn : 0 ≤ (1 : ℝ) / 2 * ‖xStar - x t ω‖ ^ 2 := by positivity
        exact hnn.trans hq
      have hrec := hw_rec t ht
      simp only [smdWeightedIncrement_apply, smdIncrement_apply]
      nlinarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htele T] at hsum_le
    exact hsum_le
  have hcsum : ∑ i ∈ Finset.Icc 1 T, 3 * σ ^ 2 * w i * η i ^ 2 =
      3 * σ ^ 2 * ∑ i ∈ Finset.Icc 1 T, w i * η i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

end Concentration

/-! ### Shared Non-Vacuity Witness Helpers -/

section WitnessHelpers

/-- Minimizer characterization of the 1D Euclidean Bregman proximal map on `[-1, 1]`. -/
theorem isMinOn_bregmanProxObj_Icc_clamp (y g η : ℝ) :
    IsMinOn
      (Optimization.bregmanProxObj (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2)
        ((η * g) • ContinuousLinearMap.id ℝ ℝ) 1 y)
      (Set.Icc (-1 : ℝ) 1) (max (-1) (min 1 (y - η * g))) := by
  have h1 : (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) = fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z; simp [Real.norm_eq_abs, sq_abs]
  have h2 : ((η * g) • ContinuousLinearMap.id ℝ ℝ) = innerSL ℝ (η * g) := by
    ext; simp [innerSL_apply_apply, RCLike.inner_apply]
  rw [h1, h2, Optimization.isMinOn_bregmanProxObj_half_norm_sq_iff zero_lt_one]
  intro z hz
  change ‖max (-1) (min 1 (y - η * g)) - (y - (1 : ℝ)⁻¹ • (η * g))‖ ^ 2 ≤
    ‖z - (y - (1 : ℝ)⁻¹ • (η * g))‖ ^ 2
  simp only [inv_one, one_smul, Real.norm_eq_abs, sq_abs]
  set u : ℝ := y - η * g
  rcases le_or_gt u (-1) with hu | hu
  · rw [min_eq_right (by linarith), max_eq_left hu]; nlinarith [hz.1]
  · rcases le_or_gt 1 u with hu1 | hu1
    · rw [min_eq_left hu1, show max (-1 : ℝ) 1 = 1 by norm_num]; nlinarith [hz.2]
    · rw [min_eq_right hu1.le, max_eq_right hu.le, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _

/-- Analytic and Bregman properties of `ψ(z) = (1/2) z^2` on `[-1, 1]`. -/
theorem half_sq_Icc_props :
    let ψ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    bregmanDivergence ψ 0 1 = 1 / 2 ∧
    StrongConvexOn (Set.Icc (-1 : ℝ) 1) 1 ψ ∧
    (∀ z ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ ψ z) ∧
    ContinuousOn (fderiv ℝ ψ) (Set.Icc (-1 : ℝ) 1) ∧
    (∀ z ∈ Set.Icc (-1 : ℝ) 1,
      HasFDerivWithinAt ψ (z • ContinuousLinearMap.id ℝ ℝ) (Set.Icc (-1 : ℝ) 1) z) ∧
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) ψ := by
  intro ψ
  have htoSpan : ∀ c : ℝ,
      ContinuousLinearMap.toSpanSingleton ℝ c = c • ContinuousLinearMap.id ℝ ℝ := fun c ↦ by
    ext; simp [ContinuousLinearMap.toSpanSingleton_apply]
  have hψ_eq : ψ = fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z; simp [ψ, Real.norm_eq_abs, sq_abs]
  have hD0 : bregmanDivergence ψ 0 1 = 1 / 2 := by
    rw [hψ_eq, bregmanDivergence_half_norm_sq]; norm_num
  have hconv_Icc : Convex ℝ (Set.Icc (-1 : ℝ) 1) := convex_Icc (-1) 1
  have hψ_sc : StrongConvexOn (Set.Icc (-1 : ℝ) 1) 1 ψ := by
    rw [hψ_eq]; exact Optimization.strongConvexOn_half_norm_sq hconv_Icc
  have hψ_diff : ∀ z ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ ψ z := fun z _ ↦ by
    dsimp [ψ]; fun_prop
  have hψ_hasFDeriv : ∀ z : ℝ, HasFDerivAt ψ (z • ContinuousLinearMap.id ℝ ℝ) z := fun z ↦ by
    have hd : HasDerivAt ψ z z := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) ((1 / 2 : ℝ) * (2 * z ^ (2 - 1)))
          z := (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)
      convert h1 using 1; ring
    simpa only [htoSpan] using hd.hasFDerivAt
  have hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) (Set.Icc (-1 : ℝ) 1) := by
    have heq : fderiv ℝ ψ = fun z : ℝ ↦ z • ContinuousLinearMap.id ℝ ℝ :=
      funext fun z ↦ (hψ_hasFDeriv z).fderiv
    rw [heq]; exact (continuous_id.smul continuous_const).continuousOn
  have hψ_conv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) ψ :=
    strongConvexOn_zero.mp (hψ_sc.mono zero_le_one)
  exact ⟨hD0, hψ_sc, hψ_diff, hψ_fderiv_cont,
    fun z _ ↦ (hψ_hasFDeriv z).hasFDerivWithinAt, hψ_conv⟩

/-- Measurability, conditional zero-mean, and conditional 1-subgaussianity for a dual-valued
stochastic gradient noise matching `rademacherNoise T 1 t ω • id`. -/
theorem rademacherDualNoise_props (T : ℕ) {x : ℕ → (Fin T → Bool) → ℝ}
    {gradf : ℝ → StrongDual ℝ ℝ} {hn : ℕ → (Fin T → Bool) → StrongDual ℝ ℝ}
    (hξ_eq : ∀ t ω, hn t ω - gradf (x t ω) =
      rademacherNoise T 1 t ω • ContinuousLinearMap.id ℝ ℝ) :
    (∀ t ∈ Finset.Icc 1 T,
      AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) (rademacherProdMeasure T)) ∧
    (∀ t ∈ Finset.Icc 1 T,
      (rademacherProdMeasure T)[fun ω ↦ hn t ω - gradf (x t ω) | rademacherFiltration T t] =ᵐ[
        rademacherProdMeasure T] 0) ∧
    (∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) 1 (rademacherFiltration T t)
        (rademacherProdMeasure T)) := by
  let smulId : ℝ →L[ℝ] StrongDual ℝ ℝ :=
    ContinuousLinearMap.smulRight (1 : StrongDual ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
  have hsmulId : ∀ r : ℝ, smulId r = r • ContinuousLinearMap.id ℝ ℝ := fun r ↦ by simp [smulId]
  have hξ_comp : ∀ t, (fun ω ↦ hn t ω - gradf (x t ω)) = smulId ∘ rademacherNoise T 1 t :=
    fun t ↦ funext fun ω ↦ by rw [Function.comp_apply, hsmulId, hξ_eq t ω]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hξ_comp t]
    exact (smulId.continuous.comp_stronglyMeasurable
      ((stronglyMeasurable_rademacherNoise T 1 ht).mono
        ((rademacherFiltration T).le (t + 1)))).aestronglyMeasurable
  · rw [hξ_comp t]
    have hrad := isCondSubgaussian_rademacherNoise (T := T) (σ := 1) zero_lt_one ht
    have hcomp := smulId.comp_condExp_comm (m := rademacherFiltration T t)
      (Integrable.of_finite : Integrable (rademacherNoise T 1 t) (rademacherProdMeasure T))
    filter_upwards [hcomp, hrad.2] with ω hω1 hω2
    rw [← hω1, Function.comp_apply, hω2, Pi.zero_apply, map_zero]; rfl
  · have hnorm_eq : ∀ ω, ‖hn t ω - gradf (x t ω)‖ ^ 2 = rademacherNoise T 1 t ω ^ 2 := fun ω ↦ by
      rw [hξ_eq t ω, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one, sq_abs]
    have hrad := (isCondSubgaussian_rademacherNoise (T := T) (σ := 1) zero_lt_one ht).1
    rw [isCondSubgaussian_iff] at hrad ⊢
    refine ⟨hrad.1, fun lam hlam ↦ ?_⟩
    simp_rw [hnorm_eq]
    exact hrad.2 lam hlam

end WitnessHelpers

end Papers.arxiv_2302_14843
