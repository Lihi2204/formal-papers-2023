/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Deepak Gouda, Hassan Naveed, Salil Kamath, "Parameter-free version of Adaptive Gradient Methods
for Strongly-Convex Functions", arXiv:2306.06613 (v1), https://arxiv.org/abs/2306.06613. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.WeightedProjection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Core Definitions for Parameter-Free SC-AdaGrad (`arXiv:2306.06613v1`)

Defines the mathematical objects of Gouda, Naveed, and Kamath (`arXiv:2306.06613v1`):

- `Papers.«arxiv-2306.06613».IsFirstOrderStrongConvex`: Definition 1 (`main.tex` §3.2).
- `surrogateLoss`, `surrogateGrad`: quadratic surrogate loss Eq. (1) and gradient (Algorithm 2).
- `numExpertsGap`, `expertEta`, `priorNormConst`, `priorWeight`: dyadic learning-rate grid and
  telescoping initial weights (`main.tex` §4 and Appendix A).
- `MetaExpertState`, `metaAction`, `expertMatrix`, `metaExpertStep`, `metaExpertRollout`,
  `roundSurrogateGrad`, `roundSurrogateLoss`, `unnormMetaWeight`: coupled Algorithms 1 and 2.
-/

public section

namespace Papers.arxiv_2306_06613

open Filter Matrix PaperLib Set
open scoped InnerProductSpace MatrixOrder Topology

/-- First-order strong convexity condition on `C`: `f` is `lam`-strongly convex on `C` with
respect to gradient map `g` if `f x₂ + ⟪g x₂, x₁ - x₂⟫_ℝ + (lam / 2) * ‖x₁ - x₂‖ ^ 2 ≤ f x₁`
for all `x₁, x₂ ∈ C`. -/
def IsFirstOrderStrongConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (lam : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x₁ ∈ C, ∀ x₂ ∈ C, f x₂ + ⟪g x₂, x₁ - x₂⟫_ℝ + lam / 2 * ‖x₁ - x₂‖ ^ 2 ≤ f x₁

/-- Definitional unfolding of `IsFirstOrderStrongConvex`. -/
theorem isFirstOrderStrongConvex_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (lam : ℝ) (f : E → ℝ) (g : E → E) :
    IsFirstOrderStrongConvex C lam f g ↔
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, f x₂ + ⟪g x₂, x₁ - x₂⟫_ℝ + lam / 2 * ‖x₁ - x₂‖ ^ 2 ≤ f x₁ := by
  rfl

/-- Surrogate loss `s_t^η(x) = -η * ⟪x_t - x, g_t⟫_ℝ + η ^ 2 * G ^ 2 * ‖x_t - x‖ ^ 2`. -/
noncomputable def surrogateLoss {d : ℕ} (η G : ℝ) (x_t g_t x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -η * ⟪x_t - x, g_t⟫_ℝ + η ^ 2 * G ^ 2 * ‖x_t - x‖ ^ 2

/-- Definitional unfolding of `surrogateLoss`. -/
theorem surrogateLoss_def {d : ℕ} (η G : ℝ) (x_t g_t x : EuclideanSpace ℝ (Fin d)) :
    surrogateLoss η G x_t g_t x =
      -η * ⟪x_t - x, g_t⟫_ℝ + η ^ 2 * G ^ 2 * ‖x_t - x‖ ^ 2 := by
  rfl

/-- Evaluating `surrogateLoss` at `x_t` yields `0`. -/
@[simp]
theorem surrogateLoss_self {d : ℕ} (η G : ℝ) (x_t g_t : EuclideanSpace ℝ (Fin d)) :
    surrogateLoss η G x_t g_t x_t = 0 := by
  simp [surrogateLoss_def]

/-- Surrogate gradient `∇ s_t^η(x) = η • g_t + (2 * η ^ 2 * G ^ 2) • (x - x_t)`. -/
noncomputable def surrogateGrad {d : ℕ} (η G : ℝ) (x_t g_t x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  η • g_t + (2 * η ^ 2 * G ^ 2) • (x - x_t)

/-- Definitional unfolding of `surrogateGrad`. -/
theorem surrogateGrad_def {d : ℕ} (η G : ℝ) (x_t g_t x : EuclideanSpace ℝ (Fin d)) :
    surrogateGrad η G x_t g_t x = η • g_t + (2 * η ^ 2 * G ^ 2) • (x - x_t) := by
  rfl

/-- Grid index upper bound `k = ⌈(1 / 2) * log_2 T⌉`. -/
noncomputable def numExpertsGap (T : ℕ) : ℕ :=
  Nat.ceil ((1 / 2 : ℝ) * Real.logb 2 T)

/-- Definitional unfolding of `numExpertsGap`. -/
theorem numExpertsGap_def (T : ℕ) :
    numExpertsGap T = Nat.ceil ((1 / 2 : ℝ) * Real.logb 2 T) := by
  rfl

/-- Dyadic expert learning rate `η_i = 2 ^ (-i) / (5 * G * D)`. -/
noncomputable def expertEta (G D : ℝ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(i : ℤ)) / (5 * G * D)

/-- Definitional unfolding of `expertEta`. -/
theorem expertEta_def (G D : ℝ) (i : ℕ) :
    expertEta G D i = (2 : ℝ) ^ (-(i : ℤ)) / (5 * G * D) := by
  rfl

/-- Normalization factor `c = 1 + 1 / (1 + k)` in the expert prior weights. -/
noncomputable def priorNormConst (k : ℕ) : ℝ :=
  1 + 1 / ((k : ℝ) + 1)

/-- Definitional unfolding of `priorNormConst`. -/
theorem priorNormConst_def (k : ℕ) :
    priorNormConst k = 1 + 1 / ((k : ℝ) + 1) := by
  rfl

/-- Initial expert weight `π_1^{η_i} = c / (3 * (i + 1) * (i + 2))`. -/
noncomputable def priorWeight (k i : ℕ) : ℝ :=
  priorNormConst k / (3 * ((i : ℝ) + 1) * ((i : ℝ) + 2))

/-- Definitional unfolding of `priorWeight`. -/
theorem priorWeight_def (k i : ℕ) :
    priorWeight k i = priorNormConst k / (3 * ((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
  rfl

/-- State of the coupled meta-expert algorithm (`N` experts in `EuclideanSpace ℝ (Fin d)`),
storing each expert's decision vector `expertX`, diagonal accumulated squared surrogate gradient
vector `expertV`, and meta-algorithm weight `metaWeight`. -/
@[ext]
structure MetaExpertState (d N : ℕ) where
  /-- Current decision vector `x_t^e ∈ ℝ^d` for each expert `e`. -/
  expertX : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Accumulated squared surrogate gradient `v_t^e ∈ ℝ^d` for each expert `e`. -/
  expertV : Fin N → Fin d → ℝ
  /-- Current meta-algorithm weight `w_t^e` for each expert `e`. -/
  metaWeight : Fin N → ℝ

/-- Aggregate meta-learner decision
`x_t = (∑ e, w_t^e * η_e * x_t^e) / (∑ e, w_t^e * η_e)`. -/
noncomputable def metaAction {d N : ℕ} (η : Fin N → ℝ) (st : MetaExpertState d N) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ e : Fin N, st.metaWeight e * η e)⁻¹ •
    ∑ e : Fin N, (st.metaWeight e * η e) • st.expertX e

/-- Definitional unfolding of `metaAction`. -/
theorem metaAction_def {d N : ℕ} (η : Fin N → ℝ) (st : MetaExpertState d N) :
    metaAction η st =
      (∑ e : Fin N, st.metaWeight e * η e)⁻¹ •
        ∑ e : Fin N, (st.metaWeight e * η e) • st.expertX e := by
  rfl

/-- Diagonal preconditioning matrix `A = diag(v) + δ I = diag(fun j ↦ v j + δ)`. -/
noncomputable def expertMatrix {d : ℕ} (δ : ℝ) (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun j ↦ v j + δ)

/-- Definitional unfolding of `expertMatrix`. -/
theorem expertMatrix_def {d : ℕ} (δ : ℝ) (v : Fin d → ℝ) :
    expertMatrix δ v = Matrix.diagonal (fun j ↦ v j + δ) := by
  rfl

/-- One coupled update step of Algorithms 1 and 2 on observing gradient oracle `g`. -/
noncomputable def metaExpertStep {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : MetaExpertState d N) : MetaExpertState d N :=
  let xMeta := metaAction η st
  let gt := g xMeta
  let sGrad : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun e ↦ surrogateGrad (η e) G xMeta gt (st.expertX e)
  let nextV : Fin N → Fin d → ℝ :=
    fun e j ↦ st.expertV e j + sGrad e j ^ 2
  let nextX : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun e ↦
      let A := expertMatrix δ (nextV e)
      Optimization.weightedProj C A (st.expertX e - α • A⁻¹.toEuclideanLin (sGrad e))
  let denom : ℝ :=
    ∑ e : Fin N, st.metaWeight e * Real.exp (-surrogateLoss (η e) G xMeta gt (st.expertX e))
  let nextW : Fin N → ℝ :=
    fun e ↦ st.metaWeight e * Real.exp (-surrogateLoss (η e) G xMeta gt (st.expertX e)) / denom
  { expertX := nextX, expertV := nextV, metaWeight := nextW }

/-- Multi-round rollout of the coupled meta-expert algorithm starting from `x_0^e = 0`, `v_0^e = 0`,
and initial weights `π₀`. -/
noncomputable def metaExpertRollout {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℕ → MetaExpertState d N
  | 0 => { expertX := 0, expertV := 0, metaWeight := π₀ }
  | t + 1 => metaExpertStep C G δ α η (g t) (metaExpertRollout C G δ α η π₀ g t)

/-- At round `0`, every expert starts at `0`. -/
@[simp]
theorem metaExpertRollout_zero_expertX {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (e : Fin N) :
    (metaExpertRollout C G δ α η π₀ g 0).expertX e = 0 := by
  rfl

/-- At round `0`, every expert starts with zero accumulated squared gradient `0`. -/
@[simp]
theorem metaExpertRollout_zero_expertV {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (e : Fin N) (j : Fin d) :
    (metaExpertRollout C G δ α η π₀ g 0).expertV e j = 0 := by
  rfl

/-- At round `0`, the meta weights equal `π₀`. -/
@[simp]
theorem metaExpertRollout_zero_metaWeight {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (e : Fin N) :
    (metaExpertRollout C G δ α η π₀ g 0).metaWeight e = π₀ e := by
  rfl

/-- Surrogate gradient vector of expert `e` at round `t`. -/
noncomputable def roundSurrogateGrad {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  let st := metaExpertRollout C G δ α η π₀ g t
  let xMeta := metaAction η st
  surrogateGrad (η e) G xMeta (g t xMeta) (st.expertX e)

/-- Definitional unfolding of `roundSurrogateGrad`. -/
theorem roundSurrogateGrad_def {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) :
    roundSurrogateGrad C G δ α η π₀ g t e =
      let st := metaExpertRollout C G δ α η π₀ g t
      let xMeta := metaAction η st
      surrogateGrad (η e) G xMeta (g t xMeta) (st.expertX e) := by
  rfl

/-- Surrogate loss incurred by expert `e` at round `t` along `metaExpertRollout`. -/
noncomputable def roundSurrogateLoss {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) : ℝ :=
  let st := metaExpertRollout C G δ α η π₀ g t
  let xMeta := metaAction η st
  surrogateLoss (η e) G xMeta (g t xMeta) (st.expertX e)

/-- Definitional unfolding of `roundSurrogateLoss`. -/
theorem roundSurrogateLoss_def {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) :
    roundSurrogateLoss C G δ α η π₀ g t e =
      let st := metaExpertRollout C G δ α η π₀ g t
      let xMeta := metaAction η st
      surrogateLoss (η e) G xMeta (g t xMeta) (st.expertX e) := by
  rfl

/-- One-step accumulator update for `expertV`. -/
theorem metaExpertRollout_succ_expertV {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) (j : Fin d) :
    (metaExpertRollout C G δ α η π₀ g (t + 1)).expertV e j =
      (metaExpertRollout C G δ α η π₀ g t).expertV e j +
        roundSurrogateGrad C G δ α η π₀ g t e j ^ 2 := by
  rfl

/-- One-step iterate update for `expertX`. -/
theorem metaExpertRollout_succ_expertX {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) :
    (metaExpertRollout C G δ α η π₀ g (t + 1)).expertX e =
      let st := metaExpertRollout C G δ α η π₀ g t
      let A := expertMatrix δ ((metaExpertRollout C G δ α η π₀ g (t + 1)).expertV e)
      Optimization.weightedProj C A
        (st.expertX e - α • A⁻¹.toEuclideanLin (roundSurrogateGrad C G δ α η π₀ g t e)) := by
  rfl

/-- One-step weight update for `metaWeight` along `metaExpertRollout`. -/
theorem metaExpertRollout_succ_metaWeight {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) :
    (metaExpertRollout C G δ α η π₀ g (t + 1)).metaWeight e =
      (metaExpertRollout C G δ α η π₀ g t).metaWeight e *
          Real.exp (-roundSurrogateLoss C G δ α η π₀ g t e) /
        ∑ e' : Fin N,
          (metaExpertRollout C G δ α η π₀ g t).metaWeight e' *
            Real.exp (-roundSurrogateLoss C G δ α η π₀ g t e') := by
  rfl

/-- Unnormalized cumulative exponential weight
`U_t^e = π₀ e * exp(-∑ s < t, s_s^{η_e}(x_s^{η_e}))`. -/
noncomputable def unnormMetaWeight {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) : ℝ :=
  π₀ e * Real.exp (-∑ s ∈ Finset.range t, roundSurrogateLoss C G δ α η π₀ g s e)

/-- Definitional unfolding of `unnormMetaWeight`. -/
theorem unnormMetaWeight_def {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (e : Fin N) :
    unnormMetaWeight C G δ α η π₀ g t e =
      π₀ e * Real.exp (-∑ s ∈ Finset.range t, roundSurrogateLoss C G δ α η π₀ g s e) := by
  rfl

/-- At round `0`, `unnormMetaWeight` equals `π₀`. -/
@[simp]
theorem unnormMetaWeight_zero {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G δ α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (e : Fin N) :
    unnormMetaWeight C G δ α η π₀ g 0 e = π₀ e := by
  simp [unnormMetaWeight_def]

end Papers.arxiv_2306_06613
