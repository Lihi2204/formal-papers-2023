module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Hao Sun, Liang Ding,
   Dacheng Tao, "Efficient Federated Learning via Local Adaptive Amended Optimizer with Linear
   Speedup", arXiv:2308.00522 (v1), https://arxiv.org/abs/2308.00522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00522.StochasticBase

import Mathlib.Tactic.Positivity

/-!
# Measurability, Coordinate Independence, and Uniform Trajectory Bounds for FedLADA

Measurability of local and global FedLADA rollouts on the canonical product spaces from
`StochasticBase.lean`, coordinatewise independence of `roundLocalRollout` and `roundLocalGrad`
under single-sample updates, and `∀ᵐ` uniform bounds along `trajRollout`.

## Main declarations

- `Papers.arxiv_2308_00522.norm_le_sqrt_dim_mul_of_linfNorm_le`
- `Papers.arxiv_2308_00522.measurable_hadamard`,
  `Papers.arxiv_2308_00522.measurable_vecSq`,
  `Papers.arxiv_2308_00522.measurable_vecMax`,
  `Papers.arxiv_2308_00522.measurable_invSqrt`,
  `Papers.arxiv_2308_00522.measurable_serverAverage`
- `Papers.arxiv_2308_00522.measurable_roundClientOracle_eval`,
  `Papers.arxiv_2308_00522.measurable_roundLocalRollout`,
  `Papers.arxiv_2308_00522.measurable_roundLocalGrad`,
  `Papers.arxiv_2308_00522.measurable_roundDetEMA`,
  `Papers.arxiv_2308_00522.measurable_roundStep`,
  `Papers.arxiv_2308_00522.measurable_prefixRollout`,
  `Papers.arxiv_2308_00522.measurable_prefixRollout_z`,
  `Papers.arxiv_2308_00522.measurable_trajRollout`,
  `Papers.arxiv_2308_00522.measurable_of_assumptionSmoothness`
- `Papers.arxiv_2308_00522.roundLocalRollout_update_eq_of_le`,
  `Papers.arxiv_2308_00522.roundLocalGrad_update_eq_of_le`,
  `Papers.arxiv_2308_00522.linfNorm_roundClientOracle_le`,
  `Papers.arxiv_2308_00522.ae_trajRollout_uniform_bounds`

## Source correspondence

- `src/method.tex:116-134`, `src/convergence_analysis.tex:21-35`: measurability, causal
  filtration structure (`ξ_{i, s}` only affects steps `> s`), and uniform AMSGrad bounds along
  every trajectory.
-/

@[expose] public section

namespace Papers.arxiv_2308_00522

open InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

noncomputable section

section MeasurabilityAndBounds

/-- Euclidean norm bound `‖v‖ ≤ √d * B` from an `ℓ_∞` bound `linfNorm v ≤ B`. -/
theorem norm_le_sqrt_dim_mul_of_linfNorm_le {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hB : 0 ≤ B) (hv : linfNorm v ≤ B) :
    ‖v‖ ≤ √(d : ℝ) * B := by
  have hsq := (norm_sq_le_dim_mul_linfNorm_sq v).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfNorm_nonneg v) hv 2) (Nat.cast_nonneg d))
  calc
    ‖v‖ = √(‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ ≤ √((d : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(d : ℝ) * B := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hB]

private lemma measurable_euclidean {α : Type*} {d : ℕ} [MeasurableSpace α]
    {f : α → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ j : Fin d, Measurable (fun a ↦ f a j)) : Measurable f := by
  have hfun : f = fun a ↦ WithLp.toLp 2 (fun j ↦ f a j) := by
    ext a j
    rfl
  rw [hfun]
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr hf)

private lemma measurable_coord {α : Type*} {d : ℕ} [MeasurableSpace α]
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (j : Fin d) :
    Measurable (fun a ↦ f a j) :=
  (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp hf)

theorem measurable_hadamard {α : Type*} {d : ℕ} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ hadamard (f a) (g a)) :=
  measurable_euclidean fun j ↦ by
    have hfun : (fun a ↦ hadamard (f a) (g a) j) = fun a ↦ f a j * g a j :=
      funext fun a ↦ hadamard_apply _ _ j
    rw [hfun]
    exact (measurable_coord hf j).mul (measurable_coord hg j)

theorem measurable_vecSq {α : Type*} {d : ℕ} [MeasurableSpace α]
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) :
    Measurable (fun a ↦ vecSq (f a)) :=
  measurable_hadamard hf hf

theorem measurable_vecMax {α : Type*} {d : ℕ} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ vecMax (f a) (g a)) :=
  measurable_euclidean fun j ↦ by
    have hfun : (fun a ↦ vecMax (f a) (g a) j) = fun a ↦ max (f a j) (g a j) :=
      funext fun a ↦ vecMax_apply _ _ j
    rw [hfun]
    exact (measurable_coord hf j).max (measurable_coord hg j)

theorem measurable_invSqrt {α : Type*} {d : ℕ} [MeasurableSpace α]
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) :
    Measurable (fun a ↦ invSqrt (f a)) :=
  measurable_euclidean fun j ↦ by
    have hfun : (fun a ↦ invSqrt (f a) j) = fun a ↦ 1 / Real.sqrt (f a j) :=
      funext fun a ↦ invSqrt_apply _ j
    rw [hfun]
    exact measurable_const.div (Real.continuous_sqrt.measurable.comp (measurable_coord hf j))

theorem measurable_serverAverage {α : Type*} {m d : ℕ} [MeasurableSpace α]
    (S_t : α → Finset (Fin m)) (hS : Measurable S_t)
    (v : Fin m → α → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, Measurable (v i)) :
    Measurable (fun a ↦ serverAverage (S_t a) (fun i ↦ v i a)) := by
  have hcard : Measurable (fun a ↦ (1 / ((S_t a).card : ℝ))) :=
    measurable_const.div
      ((Measurable.of_discrete (f := fun s : Finset (Fin m) ↦ (s.card : ℝ))).comp hS)
  have hsum : Measurable (fun a ↦ ∑ i ∈ S_t a, v i a) := by
    have hrew : (fun a ↦ ∑ i ∈ S_t a, v i a) =
        fun a ↦ ∑ i : Fin m, if i ∈ S_t a then v i a else 0 := by
      funext a
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [hrew]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hmem : MeasurableSet {a : α | i ∈ S_t a} :=
      MeasurableSet.preimage
        (MeasurableSet.of_discrete : MeasurableSet {s : Finset (Fin m) | i ∈ s}) hS
    exact Measurable.ite hmem (hv i) measurable_const
  have hfun : (fun a ↦ serverAverage (S_t a) (fun i ↦ v i a)) =
      fun a ↦ (1 / ((S_t a).card : ℝ)) • ∑ i ∈ S_t a, v i a :=
    funext fun a ↦ serverAverage_def _ _
  rw [hfun]
  exact hcard.smul hsum

theorem measurable_roundClientOracle_eval {α : Type*} {d m : ℕ} {Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (ξ_fun : α → RoundNoise m cfg.K Ω) (hξ : Measurable ξ_fun)
    (x_fun : α → EuclideanSpace ℝ (Fin d)) (hx : Measurable x_fun)
    (i : Fin m) (s : ℕ) :
    Measurable (fun a ↦ roundClientOracle cfg gradF_loc g_est (ξ_fun a) i s (x_fun a)) := by
  by_cases hs : 1 ≤ s ∧ s ≤ cfg.K
  · let r : Fin cfg.K := ⟨s - 1, by omega⟩
    have hpair : Measurable (fun a ↦ (x_fun a, ξ_fun a (i, r))) :=
      hx.prodMk ((measurable_pi_apply (i, r)).comp hξ)
    have hfun :
        (fun a ↦ roundClientOracle cfg gradF_loc g_est (ξ_fun a) i s (x_fun a)) =
          fun a ↦ g_est i (x_fun a) (ξ_fun a (i, r)) :=
      funext fun a ↦ roundClientOracle_apply_of_mem cfg gradF_loc g_est _ i hs.1 hs.2 _
    rw [hfun]
    exact (hGest_meas i).comp hpair
  · have hfun :
        (fun a ↦ roundClientOracle cfg gradF_loc g_est (ξ_fun a) i s (x_fun a)) =
          fun a ↦ gradF_loc i (x_fun a) :=
      funext fun a ↦ roundClientOracle_apply_of_not_mem cfg gradF_loc g_est _ i hs _
    rw [hfun]
    exact (hGrad_meas i).comp hx

/-- Measurability of all four components of `roundLocalRollout` whenever the initial global
state components and noise map `ξ_fun` are measurable. -/
theorem measurable_roundLocalRollout {α : Type*} {d m : ℕ} {Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (st_fun : α → FedLADAGlobalState d)
    (hx0 : Measurable (fun a ↦ (st_fun a).x))
    (hv0 : Measurable (fun a ↦ (st_fun a).v))
    (hga0 : Measurable (fun a ↦ (st_fun a).g_a))
    (ξ_fun : α → RoundNoise m cfg.K Ω) (hξ : Measurable ξ_fun)
    (i : Fin m) (τ : ℕ) :
    Measurable (fun a ↦ (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i τ).x) ∧
      Measurable (fun a ↦ (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i τ).m) ∧
      Measurable (fun a ↦ (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i τ).v) ∧
      Measurable
        (fun a ↦ (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i τ).vHat) := by
  induction τ with
  | zero =>
    refine ⟨hx0, measurable_const, hv0, hv0⟩
  | succ k ih =>
    rcases ih with ⟨ih_x, ih_m, ih_v, ih_vHat⟩
    have hg : Measurable (fun a ↦
        roundClientOracle cfg gradF_loc g_est (ξ_fun a) i (k + 1)
          (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i k).x) :=
      measurable_roundClientOracle_eval cfg gradF_loc g_est hGrad_meas hGest_meas
        ξ_fun hξ _ ih_x i (k + 1)
    have hm : Measurable (fun a ↦
        (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).m) := by
      have hfun : (fun a ↦
          (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).m) =
          fun a ↦ cfg.β₁ • (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i k).m +
            (1 - cfg.β₁) • roundClientOracle cfg gradF_loc g_est (ξ_fun a) i (k + 1)
              (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i k).x :=
        funext fun a ↦ by rw [roundLocalRollout_succ, fedLADALocalStep_m]
      rw [hfun]
      exact (ih_m.const_smul cfg.β₁).add (hg.const_smul (1 - cfg.β₁))
    have hv : Measurable (fun a ↦
        (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).v) := by
      have hfun : (fun a ↦
          (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).v) =
          fun a ↦ cfg.β₂ • (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i k).v +
            (1 - cfg.β₂) • vecSq (roundClientOracle cfg gradF_loc g_est (ξ_fun a) i (k + 1)
              (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i k).x) :=
        funext fun a ↦ by rw [roundLocalRollout_succ, fedLADALocalStep_v]
      rw [hfun]
      exact (ih_v.const_smul cfg.β₂).add ((measurable_vecSq hg).const_smul (1 - cfg.β₂))
    have hvHat : Measurable (fun a ↦
        (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).vHat) := by
      have hfun : (fun a ↦
          (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).vHat) =
          fun a ↦ vecMax
            (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).v
            (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i k).vHat :=
        funext fun a ↦ by
          rw [roundLocalRollout_succ, fedLADALocalStep_vHat]
          rfl
      rw [hfun]
      exact measurable_vecMax hv ih_vHat
    have hϑ : Measurable (fun a ↦
        (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).vartheta) := by
      have hfun : (fun a ↦
          (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).vartheta) =
          fun a ↦ invSqrt
            (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).vHat :=
        funext fun a ↦ FedLADALocalState.vartheta_def _
      rw [hfun]
      exact measurable_invSqrt hvHat
    have hx : Measurable (fun a ↦
        (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).x) := by
      have hfun : (fun a ↦
          (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).x) =
          fun a ↦ (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i k).x -
            cfg.η_l •
              (cfg.α • hadamard
                (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).m
                (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (k + 1)).vartheta +
                (1 - cfg.α) • (st_fun a).g_a) :=
        funext fun a ↦ by
          rw [roundLocalRollout_succ, fedLADALocalStep_x]
      rw [hfun]
      exact ih_x.sub ((((measurable_hadamard hm hϑ).const_smul cfg.α).add
        (hga0.const_smul (1 - cfg.α))).const_smul cfg.η_l)
    exact ⟨hx, hm, hv, hvHat⟩

theorem measurable_roundLocalGrad {α : Type*} {d m : ℕ} {Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (st_fun : α → FedLADAGlobalState d)
    (hx0 : Measurable (fun a ↦ (st_fun a).x))
    (hv0 : Measurable (fun a ↦ (st_fun a).v))
    (hga0 : Measurable (fun a ↦ (st_fun a).g_a))
    (ξ_fun : α → RoundNoise m cfg.K Ω) (hξ : Measurable ξ_fun)
    (i : Fin m) (τ : ℕ) :
    Measurable (fun a ↦ roundLocalGrad cfg (st_fun a) gradF_loc g_est (ξ_fun a) i τ) := by
  have hloc := measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas hGest_meas
    st_fun hx0 hv0 hga0 ξ_fun hξ i (τ - 1)
  have hfun : (fun a ↦ roundLocalGrad cfg (st_fun a) gradF_loc g_est (ξ_fun a) i τ) =
      fun a ↦ roundClientOracle cfg gradF_loc g_est (ξ_fun a) i τ
        (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (τ - 1)).x :=
    funext fun a ↦ roundLocalGrad_def _ _ _ _ _ _ _
  rw [hfun]
  exact measurable_roundClientOracle_eval cfg gradF_loc g_est hGrad_meas hGest_meas
    ξ_fun hξ _ hloc.1 i τ

theorem measurable_roundDetEMA {α : Type*} {d m : ℕ} {Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (st_fun : α → FedLADAGlobalState d)
    (hx0 : Measurable (fun a ↦ (st_fun a).x))
    (hv0 : Measurable (fun a ↦ (st_fun a).v))
    (hga0 : Measurable (fun a ↦ (st_fun a).g_a))
    (ξ_fun : α → RoundNoise m cfg.K Ω) (hξ : Measurable ξ_fun)
    (i : Fin m) (τ : ℕ) :
    Measurable (fun a ↦ roundDetEMA cfg (st_fun a) gradF_loc g_est (ξ_fun a) i τ) := by
  induction τ with
  | zero =>
    have hfun : (fun a ↦ roundDetEMA cfg (st_fun a) gradF_loc g_est (ξ_fun a) i 0) =
        fun _ ↦ 0 := funext fun _ ↦ roundDetEMA_zero _ _ _ _ _ _
    rw [hfun]
    exact measurable_const
  | succ n ih =>
    have hloc := measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas hGest_meas
      st_fun hx0 hv0 hga0 ξ_fun hξ i n
    have hfun : (fun a ↦ roundDetEMA cfg (st_fun a) gradF_loc g_est (ξ_fun a) i (n + 1)) =
        fun a ↦ cfg.β₁ • roundDetEMA cfg (st_fun a) gradF_loc g_est (ξ_fun a) i n +
          (1 - cfg.β₁) • gradF_loc i
            (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i n).x :=
      funext fun _ ↦ roundDetEMA_succ _ _ _ _ _ _ _
    rw [hfun]
    exact (ih.const_smul cfg.β₁).add (((hGrad_meas i).comp hloc.1).const_smul (1 - cfg.β₁))

/-- Measurability of all components of `fedLADARoundStep` driven by `roundLocalGrad`. -/
theorem measurable_roundStep {α : Type*} {d m : ℕ} {Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (S_fun : α → Finset (Fin m)) (hS : Measurable S_fun)
    (st_fun : α → FedLADAGlobalState d)
    (hx0 : Measurable (fun a ↦ (st_fun a).x))
    (hv0 : Measurable (fun a ↦ (st_fun a).v))
    (hga0 : Measurable (fun a ↦ (st_fun a).g_a))
    (ξ_fun : α → RoundNoise m cfg.K Ω) (hξ : Measurable ξ_fun) :
    let step := fun a ↦
      fedLADARoundStep cfg (S_fun a) (st_fun a)
        (roundLocalGrad cfg (st_fun a) gradF_loc g_est (ξ_fun a))
    Measurable (fun a ↦ (step a).x) ∧
      Measurable (fun a ↦ (step a).v) ∧
      Measurable (fun a ↦ (step a).g_a) ∧
      Measurable (fun a ↦ (step a).xPrev) := by
  intro step
  have hloc : ∀ i : Fin m,
      Measurable (fun a ↦
        (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i cfg.K).x) ∧
      Measurable (fun a ↦
        (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i cfg.K).vHat) := fun i ↦ by
    have h := measurable_roundLocalRollout cfg gradF_loc g_est hGrad_meas hGest_meas
      st_fun hx0 hv0 hga0 ξ_fun hξ i cfg.K
    exact ⟨h.1, h.2.2.2⟩
  have hv_next : Measurable (fun a ↦ (step a).v) := by
    have hrew : (fun a ↦ (step a).v) =
        fun a ↦ serverAverage (S_fun a) fun i ↦
          (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i cfg.K).vHat := by
      ext a j
      simp [step, fedLADARoundStep_v, roundLocalRollout_eq_fedLADALocalRollout]
    rw [hrew]
    exact measurable_serverAverage S_fun hS _ fun i ↦ (hloc i).2
  have hx_next : Measurable (fun a ↦ (step a).x) := by
    have hrew : (fun a ↦ (step a).x) =
        fun a ↦ (st_fun a).x - cfg.η_g • serverAverage (S_fun a) fun i ↦
          (st_fun a).x -
            (roundLocalRollout cfg (st_fun a) gradF_loc g_est (ξ_fun a) i cfg.K).x := by
      ext a j
      simp [step, fedLADARoundStep_x, roundLocalRollout_eq_fedLADALocalRollout]
    rw [hrew]
    exact hx0.sub ((measurable_serverAverage S_fun hS _ fun i ↦ hx0.sub (hloc i).1).const_smul
      cfg.η_g)
  have hga_next : Measurable (fun a ↦ (step a).g_a) := by
    have hrew : (fun a ↦ (step a).g_a) =
        fun a ↦ (1 / (cfg.η_g * cfg.η_l * (cfg.K : ℝ))) • ((st_fun a).x - (step a).x) :=
      funext fun a ↦ by rw [fedLADARoundStep_g_a]
    rw [hrew]
    exact (hx0.sub hx_next).const_smul (1 / (cfg.η_g * cfg.η_l * (cfg.K : ℝ)))
  have hxPrev_next : Measurable (fun a ↦ (step a).xPrev) := by
    have hrew : (fun a ↦ (step a).xPrev) = fun a ↦ (st_fun a).x :=
      funext fun a ↦ by rw [fedLADARoundStep_xPrev]
    rw [hrew]
    exact hx0
  exact ⟨hx_next, hv_next, hga_next, hxPrev_next⟩

/-- Measurability of all components of `prefixRollout` on `Fin t → RoundSample m cfg.K Ω`. -/
theorem measurable_prefixRollout {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable (fun h : Fin t → RoundSample m cfg.K Ω ↦
        (prefixRollout cfg gradF_loc g_est x₀ t h).x) ∧
      Measurable (fun h ↦ (prefixRollout cfg gradF_loc g_est x₀ t h).v) ∧
      Measurable (fun h ↦ (prefixRollout cfg gradF_loc g_est x₀ t h).g_a) ∧
      Measurable (fun h ↦ (prefixRollout cfg gradF_loc g_est x₀ t h).xPrev) := by
  induction t with
  | zero => exact ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩
  | succ n ih =>
    have hinit : Measurable (Fin.init : (Fin (n + 1) → RoundSample m cfg.K Ω) →
        Fin n → RoundSample m cfg.K Ω) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
    have hlast : Measurable (fun h : Fin (n + 1) → RoundSample m cfg.K Ω ↦ h (Fin.last n)) :=
      measurable_pi_apply (Fin.last n)
    have hS : Measurable (fun h : Fin (n + 1) → RoundSample m cfg.K Ω ↦ (h (Fin.last n)).1) :=
      measurable_fst.comp hlast
    have hξ : Measurable (fun h : Fin (n + 1) → RoundSample m cfg.K Ω ↦ (h (Fin.last n)).2) :=
      measurable_snd.comp hlast
    have hstep := measurable_roundStep cfg gradF_loc g_est hGrad_meas hGest_meas
      _ hS (fun h ↦ prefixRollout cfg gradF_loc g_est x₀ n (Fin.init h))
      (ih.1.comp hinit) (ih.2.1.comp hinit) (ih.2.2.1.comp hinit) _ hξ
    simpa only [prefixRollout_succ] using hstep

/-- Measurability of `z` along `prefixRollout`. -/
theorem measurable_prefixRollout_z {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable (fun h : Fin t → RoundSample m cfg.K Ω ↦
      (prefixRollout cfg gradF_loc g_est x₀ t h).z cfg) := by
  have hm := measurable_prefixRollout cfg gradF_loc g_est hGrad_meas hGest_meas x₀ t
  have hfun : (fun h : Fin t → RoundSample m cfg.K Ω ↦
      (prefixRollout cfg gradF_loc g_est x₀ t h).z cfg) =
      fun h ↦ (1 / cfg.α) • (prefixRollout cfg gradF_loc g_est x₀ t h).x -
        ((1 - cfg.α) / cfg.α) • (prefixRollout cfg gradF_loc g_est x₀ t h).xPrev :=
    funext fun h ↦ FedLADAGlobalState.z_def _ _
  rw [hfun]
  exact (hm.1.const_smul (1 / cfg.α)).sub (hm.2.2.2.const_smul ((1 - cfg.α) / cfg.α))

/-- Measurability of all components of `trajRollout` and `(trajRollout ...).z cfg`. -/
theorem measurable_trajRollout {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (cfg : FedLADAParams)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (hGrad_meas : ∀ i, Measurable (gradF_loc i))
    (hGest_meas : ∀ i, Measurable (Function.uncurry (g_est i)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable (fun ω : TrajSample m cfg.K Ω ↦ (trajRollout cfg gradF_loc g_est x₀ ω t).x) ∧
      Measurable (fun ω ↦ (trajRollout cfg gradF_loc g_est x₀ ω t).v) ∧
      Measurable (fun ω ↦ (trajRollout cfg gradF_loc g_est x₀ ω t).g_a) ∧
      Measurable (fun ω ↦ (trajRollout cfg gradF_loc g_est x₀ ω t).xPrev) ∧
      Measurable (fun ω ↦ (trajRollout cfg gradF_loc g_est x₀ ω t).z cfg) := by
  have hm := measurable_prefixRollout cfg gradF_loc g_est hGrad_meas hGest_meas x₀ t
  have hres := measurable_prefixRestrict (α := RoundSample m cfg.K Ω) t
  have hrew : ∀ ω, trajRollout cfg gradF_loc g_est x₀ ω t =
      prefixRollout cfg gradF_loc g_est x₀ t (prefixRestrict t ω) :=
    fun ω ↦ trajRollout_eq_prefixRollout cfg gradF_loc g_est x₀ ω t
  simp_rw [hrew]
  refine ⟨hm.1.comp hres, hm.2.1.comp hres, hm.2.2.1.comp hres, hm.2.2.2.comp hres, ?_⟩
  exact (measurable_prefixRollout_z cfg gradF_loc g_est hGrad_meas hGest_meas x₀ t).comp hres

/-- Smoothness (`AssumptionSmoothness`) automatically yields measurability of each client
gradient `gradF_loc i` and the global objective `globalObj F_loc` and gradient `globalGrad`. -/
theorem measurable_of_assumptionSmoothness {d m : ℕ}
    {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hSmooth : AssumptionSmoothness F_loc gradF_loc L) :
    (∀ i, Measurable (gradF_loc i)) ∧
      Measurable (globalObj F_loc) ∧
      Measurable (globalGrad gradF_loc) := by
  have hL := hSmooth.L_nonneg
  have hGrad_cont : ∀ i, Continuous (gradF_loc i) := fun i ↦ by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc
      ‖gradF_loc i y - gradF_loc i x‖ ≤ L * ‖y - x‖ := hSmooth.lipschitz i y x
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hL
      _ < ε := by
        have : L * (ε / (L + 1)) = ε * (L / (L + 1)) := by ring
        have hlt : L / (L + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        nlinarith
  have hF_cont : ∀ i, Continuous (F_loc i) := fun i ↦ by
    rw [continuous_iff_continuousAt]
    exact fun x ↦ (hSmooth.hasGrad i x).hasFDerivAt.continuousAt
  refine ⟨fun i ↦ (hGrad_cont i).measurable, ?_, ?_⟩
  · have hrew : globalObj F_loc = fun x ↦ (1 / (m : ℝ)) * ∑ i : Fin m, F_loc i x :=
      funext (globalObj_def F_loc)
    rw [hrew]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ (hF_cont i).measurable).const_mul
      (1 / (m : ℝ))
  · have hrew : globalGrad gradF_loc =
        fun x ↦ (1 / (m : ℝ)) • ∑ i : Fin m, gradF_loc i x :=
      funext (globalGrad_def gradF_loc)
    rw [hrew]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ (hGrad_cont i).measurable).const_smul
      (1 / (m : ℝ))

/-- Coordinate independence of `roundLocalRollout`: updating coordinate `(i₀, r₀)` of `ξ`
leaves `roundLocalRollout cfg st gradF_loc g_est ξ i k` unchanged whenever `i₀ ≠ i ∨ k ≤ r₀.1`. -/
theorem roundLocalRollout_update_eq_of_le {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i i₀ : Fin m) (r₀ : Fin cfg.K) (x : Ω)
    {k : ℕ} (hk : i₀ ≠ i ∨ k ≤ r₀.1) :
    roundLocalRollout cfg st gradF_loc g_est (Function.update ξ (i₀, r₀) x) i k =
      roundLocalRollout cfg st gradF_loc g_est ξ i k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have ihn : roundLocalRollout cfg st gradF_loc g_est (Function.update ξ (i₀, r₀) x) i n =
        roundLocalRollout cfg st gradF_loc g_est ξ i n :=
      ih (hk.imp id fun h ↦ Nat.le_of_succ_le h)
    have hor :
        roundClientOracle cfg gradF_loc g_est (Function.update ξ (i₀, r₀) x) i (n + 1)
            (roundLocalRollout cfg st gradF_loc g_est
              (Function.update ξ (i₀, r₀) x) i n).x =
          roundClientOracle cfg gradF_loc g_est ξ i (n + 1)
            (roundLocalRollout cfg st gradF_loc g_est ξ i n).x := by
      rw [ihn]
      by_cases hn : 1 ≤ n + 1 ∧ n + 1 ≤ cfg.K
      · rw [roundClientOracle_apply_of_mem cfg gradF_loc g_est _ i hn.1 hn.2,
          roundClientOracle_apply_of_mem cfg gradF_loc g_est _ i hn.1 hn.2]
        have hne : (i, ⟨n + 1 - 1, by omega⟩) ≠ (i₀, r₀) := by
          intro heq
          rcases Prod.ext_iff.mp heq with ⟨hi, hr⟩
          have hr_val := congrArg Fin.val hr
          dsimp at hr_val
          rcases hk with hne_i | hle
          · exact hne_i hi.symm
          · omega
        rw [Function.update_of_ne hne]
      · rw [roundClientOracle_apply_of_not_mem cfg gradF_loc g_est _ i hn,
          roundClientOracle_apply_of_not_mem cfg gradF_loc g_est _ i hn]
    rw [roundLocalRollout_succ, roundLocalRollout_succ]
    dsimp only
    rw [hor, ihn]

theorem roundLocalGrad_update_eq_of_le {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    (st : FedLADAGlobalState d)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : RoundNoise m cfg.K Ω) (i i₀ : Fin m) (r₀ : Fin cfg.K) (x : Ω)
    {s : ℕ} (hs : i₀ ≠ i ∨ s ≤ r₀.1) :
    roundLocalGrad cfg st gradF_loc g_est (Function.update ξ (i₀, r₀) x) i s =
      roundLocalGrad cfg st gradF_loc g_est ξ i s := by
  rw [roundLocalGrad_def, roundLocalGrad_def]
  have hloc := roundLocalRollout_update_eq_of_le cfg st gradF_loc g_est ξ i i₀ r₀ x
    (hs.imp id fun h ↦ (Nat.sub_le s 1).trans h)
  rw [hloc]
  by_cases hsK : 1 ≤ s ∧ s ≤ cfg.K
  · rw [roundClientOracle_apply_of_mem cfg gradF_loc g_est _ i hsK.1 hsK.2,
      roundClientOracle_apply_of_mem cfg gradF_loc g_est _ i hsK.1 hsK.2]
    have hne : (i, ⟨s - 1, by omega⟩) ≠ (i₀, r₀) := by
      intro heq
      rcases Prod.ext_iff.mp heq with ⟨hi, hr⟩
      have hr_val := congrArg Fin.val hr
      dsimp at hr_val
      rcases hs with hne_i | hle
      · exact hne_i hi.symm
      · omega
    rw [Function.update_of_ne hne]
  · rw [roundClientOracle_apply_of_not_mem cfg gradF_loc g_est _ i hsK,
      roundClientOracle_apply_of_not_mem cfg gradF_loc g_est _ i hsK]

theorem linfNorm_roundClientOracle_le {d m : ℕ} {Ω : Type*} (cfg : FedLADAParams)
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {G_g : ℝ} (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (ξ : RoundNoise m cfg.K Ω) (i : Fin m) (s : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    linfNorm (roundClientOracle cfg gradF_loc g_est ξ i s x) ≤ G_g := by
  by_cases hs : 1 ≤ s ∧ s ≤ cfg.K
  · rw [roundClientOracle_apply_of_mem cfg gradF_loc g_est ξ i hs.1 hs.2]
    exact h2.stoch_linf_le i x _
  · rw [roundClientOracle_apply_of_not_mem cfg gradF_loc g_est ξ i hs]
    exact h2.local_linf_le i x

/-- Almost-everywhere bounds on `v^t`, `ϑ`, and `roundAdaptiveDirection` along `trajRollout`. -/
theorem ae_trajRollout_uniform_bounds {d m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hS : 0 < S) (hSm : S ≤ m)
    (cfg : FedLADAParams) (hK : 0 < cfg.K)
    (hβ₁0 : 0 ≤ cfg.β₁) (hβ₁1 : cfg.β₁ ≤ 1)
    (hβ₂0 : 0 ≤ cfg.β₂) (hβ₂1 : cfg.β₂ ≤ 1)
    {G_g G_ϑ : ℝ} (hε : 0 < cfg.ε_v) (hεG : cfg.ε_v ≤ G_g) (hGϑ : 1 / cfg.ε_v ≤ G_ϑ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (h2 : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂trajMeasure m S cfg.K μ, ∀ t : ℕ,
      let st := trajRollout cfg gradF_loc g_est x₀ ω t
      (trajActiveSet ω t).Nonempty ∧ (trajActiveSet ω t).card = S ∧
      (∀ j : Fin d, cfg.ε_v ^ 2 ≤ st.v j ∧ st.v j ≤ G_g ^ 2) ∧
      (∀ i τ, linfNorm (roundLocalRollout cfg st gradF_loc g_est (ω t).2 i τ).m ≤ G_g) ∧
      (∀ i τ, linfNorm (roundLocalRollout cfg st gradF_loc g_est (ω t).2 i τ).vartheta ≤ G_ϑ) ∧
      ‖roundAdaptiveDirection cfg (trajActiveSet ω t) st
          (roundLocalGrad cfg st gradF_loc g_est (ω t).2)‖ ^ 2 ≤
        (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by
  refine (ae_trajMeasure_activeSet hS hSm μ).mono fun ω hω t ↦ ?_
  have hS_ne : ∀ t', (trajActiveSet ω t').Nonempty := fun t' ↦ (hω t').1
  let g_fb := closedLoopGlobalFeedback cfg (trajActiveSet ω) x₀ (trajOracle cfg gradF_loc g_est ω)
  have hg_linf : ∀ t' i τ, linfNorm (g_fb t' i τ) ≤ G_g := fun t' i τ ↦
    linfNorm_roundClientOracle_le cfg h2 _ i τ _
  have hroll_eq : ∀ t', trajRollout cfg gradF_loc g_est x₀ ω t' =
      fedLADARollout cfg (trajActiveSet ω) x₀ g_fb t' := fun t' ↦
    (fedLADARollout_closedLoopGlobalFeedback cfg (trajActiveSet ω) x₀
      (trajOracle cfg gradF_loc g_est ω) t').symm
  have hv_low : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ (trajRollout cfg gradF_loc g_est x₀ ω t).v j := by
    intro j
    rw [hroll_eq t]
    exact fedLADARollout_v_ge_eps_sq cfg (trajActiveSet ω) hS_ne x₀ g_fb t j
  have hv_high : ∀ j : Fin d, (trajRollout cfg gradF_loc g_est x₀ ω t).v j ≤ G_g ^ 2 := by
    intro j
    rw [hroll_eq t]
    exact fedLADARollout_v_le_sq cfg hβ₂0 hβ₂1 hε.le hεG (trajActiveSet ω) hS_ne x₀ g_fb
      hg_linf t j
  have hm_linf : ∀ i τ, linfNorm
      (roundLocalRollout cfg (trajRollout cfg gradF_loc g_est x₀ ω t)
        gradF_loc g_est (ω t).2 i τ).m ≤ G_g := fun i τ ↦ by
    rw [roundLocalRollout_eq_fedLADALocalRollout]
    exact (linfNorm_fedLADALocalRollout_m_le cfg hβ₁0 hβ₁1 _ _ _ _
      (hε.le.trans hεG) τ fun s _ ↦ linfNorm_roundClientOracle_le cfg h2 _ i s _).2
  have hϑ_linf : ∀ i τ, linfNorm
      (roundLocalRollout cfg (trajRollout cfg gradF_loc g_est x₀ ω t)
        gradF_loc g_est (ω t).2 i τ).vartheta ≤ G_ϑ := fun i τ ↦ by
    let loc := roundLocalRollout cfg (trajRollout cfg gradF_loc g_est x₀ ω t)
      gradF_loc g_est (ω t).2 i τ
    have hlow : ∀ j : Fin d, cfg.ε_v ^ 2 ≤ loc.vHat j := fun j ↦ by
      dsimp only [loc]
      rw [roundLocalRollout_eq_fedLADALocalRollout]
      exact fedLADALocalRollout_vHat_ge_of_init cfg _ _ _ _ (cfg.ε_v ^ 2) (hv_low j) τ
    have hhigh : ∀ j : Fin d, loc.vHat j ≤ G_g ^ 2 := fun j ↦ by
      dsimp only [loc]
      rw [roundLocalRollout_eq_fedLADALocalRollout]
      exact (fedLADALocalRollout_vHat_le_of_init cfg hβ₂0 hβ₂1 _ _ _ _ (hv_high j) τ fun s _ ↦
        (sq_apply_le_linfNorm_sq _ j).trans (pow_le_pow_left₀ (linfNorm_nonneg _)
          (linfNorm_roundClientOracle_le cfg h2 _ i s _) 2)).2
    exact (fedLADALocalRollout_vartheta_bounds hε hεG hlow hhigh).2.trans hGϑ
  have hdir : ‖roundAdaptiveDirection cfg (trajActiveSet ω t)
      (trajRollout cfg gradF_loc g_est x₀ ω t)
      (roundLocalGrad cfg (trajRollout cfg gradF_loc g_est x₀ ω t)
        gradF_loc g_est (ω t).2)‖ ^ 2 ≤ (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by
    rw [roundAdaptiveDirection_def]
    have hcard_Icc : (Finset.Icc 1 cfg.K).card = cfg.K := by simp
    have hS_t := (hω t).1
    set hst := trajRollout cfg gradF_loc g_est x₀ ω t
    let f_avg := fun i τ ↦
      hadamard (fedLADALocalRollout cfg hst.x hst.v hst.g_a
          (roundLocalGrad cfg hst gradF_loc g_est (ω t).2 i) τ).m
        (fedLADALocalRollout cfg hst.x hst.v hst.g_a
          (roundLocalGrad cfg hst gradF_loc g_est (ω t).2 i) τ).vartheta
    have hterm : ∀ i ∈ trajActiveSet ω t, ∀ τ ∈ Finset.Icc 1 cfg.K,
        ‖f_avg i τ‖ ^ 2 ≤ (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := fun i _ τ _ ↦ by
      dsimp only [f_avg]
      rw [← roundLocalRollout_eq_fedLADALocalRollout]
      have hm2 := (norm_sq_le_dim_mul_linfNorm_sq _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfNorm_nonneg _) (hm_linf i τ) 2)
          (Nat.cast_nonneg d))
      have hϑ2 : linfNorm (roundLocalRollout cfg hst gradF_loc g_est (ω t).2 i τ).vartheta ^ 2 ≤
          G_ϑ ^ 2 :=
        pow_le_pow_left₀ (linfNorm_nonneg _) (hϑ_linf i τ) 2
      calc
        ‖hadamard _ _‖ ^ 2 ≤ ‖_‖ ^ 2 * linfNorm _ ^ 2 := norm_hadamard_sq_le _ _
        _ ≤ ((d : ℝ) * G_g ^ 2) * G_ϑ ^ 2 :=
            mul_le_mul hm2 hϑ2 (sq_nonneg _) (by positivity)
        _ = (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by ring
    have hbd := norm_sum_sq_le_card_mul_sum
      ((trajActiveSet ω t) ×ˢ Finset.Icc 1 cfg.K) (fun p ↦ f_avg p.1 p.2)
    have hcard_prod :
        (((trajActiveSet ω t) ×ˢ Finset.Icc 1 cfg.K).card : ℝ) =
          ((trajActiveSet ω t).card : ℝ) * (cfg.K : ℝ) := by
      rw [Finset.card_product, hcard_Icc, Nat.cast_mul]
    have hpos_prod : 0 < ((trajActiveSet ω t).card : ℝ) * (cfg.K : ℝ) := by
      have h1 : (0 : ℝ) < (trajActiveSet ω t).card := Nat.cast_pos.mpr hS_t.card_pos
      have h2 : (0 : ℝ) < cfg.K := Nat.cast_pos.mpr hK
      positivity
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsum_eq :
        (∑ i ∈ trajActiveSet ω t, ∑ τ ∈ Finset.Icc 1 cfg.K, f_avg i τ) =
          ∑ p ∈ (trajActiveSet ω t) ×ˢ Finset.Icc 1 cfg.K, f_avg p.1 p.2 :=
      (Finset.sum_product (trajActiveSet ω t) (Finset.Icc 1 cfg.K)
        (fun p ↦ f_avg p.1 p.2)).symm
    have hsum_le :
        (∑ p ∈ (trajActiveSet ω t) ×ˢ Finset.Icc 1 cfg.K, ‖f_avg p.1 p.2‖ ^ 2) ≤
          ((trajActiveSet ω t).card : ℝ) * (cfg.K : ℝ) * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) := by
      calc
        ∑ p ∈ (trajActiveSet ω t) ×ˢ Finset.Icc 1 cfg.K, ‖f_avg p.1 p.2‖ ^ 2
          ≤ ∑ _p ∈ (trajActiveSet ω t) ×ˢ Finset.Icc 1 cfg.K, ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) :=
            Finset.sum_le_sum fun p hp ↦
              hterm p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
        _ = ((trajActiveSet ω t).card : ℝ) * (cfg.K : ℝ) * ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_prod]
    have hgoal :
        (1 / (((trajActiveSet ω t).card : ℝ) * (cfg.K : ℝ))) ^ 2 *
            ‖∑ i ∈ trajActiveSet ω t, ∑ τ ∈ Finset.Icc 1 cfg.K, f_avg i τ‖ ^ 2 ≤
          (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by
      rw [hsum_eq]
      calc
        (1 / (((trajActiveSet ω t).card : ℝ) * (cfg.K : ℝ))) ^ 2 *
            ‖∑ p ∈ (trajActiveSet ω t) ×ˢ Finset.Icc 1 cfg.K, f_avg p.1 p.2‖ ^ 2
          ≤ (1 / (((trajActiveSet ω t).card : ℝ) * (cfg.K : ℝ))) ^ 2 *
              (((trajActiveSet ω t).card : ℝ) * (cfg.K : ℝ) *
                (((trajActiveSet ω t).card : ℝ) * (cfg.K : ℝ) *
                  ((d : ℝ) * G_g ^ 2 * G_ϑ ^ 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [hcard_prod] at hbd
            exact hbd.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
        _ = (d : ℝ) * G_g ^ 2 * G_ϑ ^ 2 := by field_simp [hpos_prod.ne']
    exact hgoal
  exact ⟨(hω t).1, (hω t).2, fun j ↦ ⟨hv_low j, hv_high j⟩, hm_linf, hϑ_linf, hdir⟩

end MeasurabilityAndBounds

end

end Papers.arxiv_2308_00522
