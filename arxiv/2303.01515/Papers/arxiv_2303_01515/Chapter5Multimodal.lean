module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, "Optimization-Based Deep
   learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis",
   arXiv:2303.01515 (v1), https://arxiv.org/abs/2303.01515v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01515.Chapter5Smoothness
public import Papers.arxiv_2303_01515.DescentAndCoercivity

import Mathlib.Topology.Bases

/-!
# Chapter 5: Joint Multimodal MRI Reconstruction and Synthesis LOA Convergence

Formalization of Chapter 5 Algorithm 1 (`alg:lda_chp5`), fixed-`ε` inner convergence
(`lem:inner_chp5`), smoothed objective decay (repaired `lem:phi_decay_chp5` with `+ 3 m ε`), and
Clarke stationary subsequence convergence (Theorem 3, `theorem`) for the Chapter 5 joint
multimodal MRI reconstruction and synthesis model from Wanyu Bian's dissertation
*Optimization-Based Deep learning methods for Magnetic Resonance Imaging Reconstruction and
Synthesis* (`arXiv:2303.01515v1`), proved under standard Lean axioms.

## Main declarations

- Chapter 5 Algorithm 1 (`alg:lda_chp5`): `multimodalStep`, `multimodalFixedSeq`, `multimodalIter`,
  `multimodalState`, `multimodalEps`, `multimodalReducesAt`.
- Convergence lemmas and main theorem: `multimodalFixedSeq_grad_tendsto_zero`,
  `multimodalFixedSeq_exists_grad_lt`, `multimodalFixedSeq_exceedance_le` (`lem:inner_chp5`),
  `multimodalIter_psi_add_eps_antitone_step`, `multimodalIter_psi_add_eps_le`
  (`lem:phi_decay_chp5`), `multimodalIter_exists_next_reduction`,
  `multimodalIter_subseq_clarke_stationary` (Theorem 3, `theorem`),
  `chapter5_multimodal_nonvacuous_witness`.

## Source correspondence

- `tex/chapter5.tex` (lines 107–113): Main Theorem (Theorem 3, `theorem`) and coercivity
  assumption.
- `tex/chapter5.tex` (lines 133–197): Lemma 6 (`lem:inner_chp5`), Lemma 7 (`lem:phi_decay_chp5`),
  proof of Theorem 3, and Chapter 5 Algorithm 1 (`alg:lda_chp5`).

## Formalization Notes

See `README.md#formalization-notes`. In Lemma `lem:phi_decay_chp5`, summing over all three
modalities yields the sharp smoothing offset `+ 3 m ε` (rather than `+ m ε`), and the local
Lipschitz property of `∇Ψ^ε` (`r_lips_chp5`) holds on every closed ball rather than globally (see
`Papers/arxiv_2303_01515/Chapter5Smoothness.lean`).
-/

open Filter Set
open scoped InnerProductSpace Topology

public section

namespace Papers.arxiv_2303_01515

/-! ### Part 2: Chapter 5 Algorithm 1 (`alg:lda_chp5`) -/

section Algorithm2

variable {E Y₁ Y₂ F : Type*} {m : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
variable [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
variable (h : Fin 3 → Fin m → E → F)
variable (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E) (γ : ℝ)

/-- One backtracking gradient descent update for the Chapter 5 smoothed objective `Ψ^ε`
(Chapter 5 Algorithm 1, Lines 3–8). -/
noncomputable def multimodalStep (ε : ℝ) (X : MultimodalState E)
    (αInit ρ a : ℝ) : MultimodalState E :=
  X - gdBacktrackStep (multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε)
      (multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε) X αInit ρ a •
    multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε X

/-- Definitional unfolding of `multimodalStep`. -/
theorem multimodalStep_def (ε : ℝ) (X : MultimodalState E) (αInit ρ a : ℝ) :
    multimodalStep A₁ A₂ f₁ f₂ h gSyn γ ε X αInit ρ a =
      X - gdBacktrackStep (multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε)
          (multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε) X αInit ρ a •
        multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε X := by
  rfl

/-- Fixed-`ε` inner backtracking sequence for Chapter 5 (`lem:inner_chp5`). -/
noncomputable def multimodalFixedSeq (ε : ℝ) (X₀ : MultimodalState E)
    (αInit : ℕ → ℝ) (ρ a : ℝ) : ℕ → MultimodalState E
  | 0 => X₀
  | t + 1 => multimodalStep A₁ A₂ f₁ f₂ h gSyn γ ε
      (multimodalFixedSeq ε X₀ αInit ρ a t) (αInit t) ρ a

/-- Definitional equation for `multimodalFixedSeq`. -/
theorem multimodalFixedSeq_def (ε : ℝ) (X₀ : MultimodalState E) (αInit : ℕ → ℝ) (ρ a : ℝ) :
    multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a =
      Nat.rec X₀ (fun t xt ↦
        multimodalStep A₁ A₂ f₁ f₂ h gSyn γ ε xt (αInit t) ρ a) := by
  funext t; induction t with | zero => rfl | succ t ih => simp [multimodalFixedSeq, ih]

/-- Initial iterate of `multimodalFixedSeq`. -/
@[simp]
theorem multimodalFixedSeq_zero (ε : ℝ) (X₀ : MultimodalState E) (αInit : ℕ → ℝ) (ρ a : ℝ) :
    multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a 0 = X₀ := by
  rfl

/-- Successor step of `multimodalFixedSeq`. -/
@[simp]
theorem multimodalFixedSeq_succ (ε : ℝ) (X₀ : MultimodalState E) (αInit : ℕ → ℝ) (ρ a : ℝ)
    (t : ℕ) :
    multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a (t + 1) =
      multimodalStep A₁ A₂ f₁ f₂ h gSyn γ ε
        (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a t) (αInit t) ρ a := by
  rfl

section IterSeq

variable (X₀ : MultimodalState E) (ε₀ : ℝ) (αInit : ℕ → ℝ) (ρ η a σ : ℝ)

/-- Full Chapter 5 Algorithm 1 (`alg:lda_chp5`) state-and-smoothing trajectory `(X_t, ε_t)`. -/
noncomputable def multimodalIter : ℕ → MultimodalState E × ℝ
  | 0 => (X₀, ε₀)
  | t + 1 =>
    let cur := multimodalIter t
    let XNext := multimodalStep A₁ A₂ f₁ f₂ h gSyn γ cur.2 cur.1 (αInit t) ρ a
    let εNext := if ‖multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ cur.2 XNext‖ < σ * η * cur.2
      then η * cur.2 else cur.2
    (XNext, εNext)

/-- State iterate `X_t` produced by Chapter 5 Algorithm 1. -/
noncomputable def multimodalState (t : ℕ) : MultimodalState E :=
  (multimodalIter A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t).1

/-- Definitional unfolding of `multimodalState`. -/
theorem multimodalState_def (t : ℕ) :
    multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t =
      (multimodalIter A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t).1 := by
  rfl

/-- Initial state `X₀`. -/
@[simp]
theorem multimodalState_zero :
    multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ 0 = X₀ := by
  rfl

/-- Successor relation for `multimodalState`. -/
@[simp]
theorem multimodalState_succ (t : ℕ) :
    multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (t + 1) =
      multimodalStep A₁ A₂ f₁ f₂ h gSyn γ
        (multimodalIter A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t).2
        (multimodalIter A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t).1 (αInit t) ρ a := by
  rfl

/-- Smoothing parameter `ε_t` produced by Chapter 5 Algorithm 1. -/
noncomputable def multimodalEps (t : ℕ) : ℝ :=
  (multimodalIter A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t).2

/-- Definitional unfolding of `multimodalEps`. -/
theorem multimodalEps_def (t : ℕ) :
    multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t =
      (multimodalIter A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t).2 := by
  rfl

/-- Initial smoothing parameter `ε₀`. -/
@[simp]
theorem multimodalEps_zero :
    multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ 0 = ε₀ := by
  rfl

/-- Line 9 reduction criterion of Chapter 5 Algorithm 1 (`alg:lda_chp5`, line 192). -/
def multimodalReducesAt (t : ℕ) : Prop :=
  ‖multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ
      (multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t)
      (multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (t + 1))‖ <
    σ * η * multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t

/-- Definitional unfolding of `multimodalReducesAt`. -/
theorem multimodalReducesAt_def (t : ℕ) :
    multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t ↔
      ‖multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ
          (multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t)
          (multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (t + 1))‖ <
        σ * η * multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t := by
  rfl

end IterSeq

end Algorithm2

section IterEpsLemmas

variable {E Y₁ Y₂ F : Type*} {m : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
variable [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Successor formula for `multimodalEps` when `multimodalReducesAt` holds. -/
theorem multimodalEps_succ_of_reduces
    {A₁ : E →L[ℝ] Y₁} {A₂ : E →L[ℝ] Y₂} {f₁ : Y₁} {f₂ : Y₂}
    {h : Fin 3 → Fin m → E → F} {gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E}
    {γ : ℝ} {X₀ : MultimodalState E} {ε₀ : ℝ} {αInit : ℕ → ℝ} {ρ η a σ : ℝ} {t : ℕ}
    (hred : multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t) :
    multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (t + 1) =
      η * multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t :=
  ite_eq_left_iff.mpr fun hn ↦ absurd hred hn

/-- Successor formula for `multimodalEps` when `multimodalReducesAt` fails. -/
theorem multimodalEps_succ_of_not_reduces
    {A₁ : E →L[ℝ] Y₁} {A₂ : E →L[ℝ] Y₂} {f₁ : Y₁} {f₂ : Y₂}
    {h : Fin 3 → Fin m → E → F} {gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E}
    {γ : ℝ} {X₀ : MultimodalState E} {ε₀ : ℝ} {αInit : ℕ → ℝ} {ρ η a σ : ℝ} {t : ℕ}
    (hn : ¬ multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t) :
    multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (t + 1) =
      multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t :=
  ite_eq_right_iff.mpr fun hred ↦ absurd hred hn

/-- Positivity of `multimodalEps t` whenever `0 < ε₀` and `0 < η`. -/
theorem multimodalEps_pos
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F) (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ : ℝ) (X₀ : MultimodalState E) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (αInit : ℕ → ℝ)
    (ρ η a σ : ℝ) (hη : 0 < η) (t : ℕ) :
    0 < multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t := by
  induction t with
  | zero => simpa using hε₀
  | succ t ih =>
    by_cases hr : multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t
    · rw [multimodalEps_succ_of_reduces hr]; exact mul_pos hη ih
    · rw [multimodalEps_succ_of_not_reduces hr]; exact ih

/-- Monotonicity step `ε_{t+1} ≤ ε_t` whenever `0 < ε₀`, `0 < η`, and `η ≤ 1`. -/
theorem multimodalEps_succ_le
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F) (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ : ℝ) (X₀ : MultimodalState E) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (αInit : ℕ → ℝ)
    (ρ η a σ : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (t : ℕ) :
    multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (t + 1) ≤
      multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t := by
  have ht := multimodalEps_pos A₁ A₂ f₁ f₂ h gSyn γ X₀ hε₀ αInit ρ η a σ hη0 t
  by_cases hr : multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t
  · rw [multimodalEps_succ_of_reduces hr]; exact mul_le_of_le_one_left ht.le hη1
  · rw [multimodalEps_succ_of_not_reduces hr]

private theorem multimodalIter_eq_fixedSeq_of_no_reduce
    (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
    (h : Fin 3 → Fin m → E → F) (gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E)
    (γ : ℝ) (X₀ : MultimodalState E) (ε₀ : ℝ) (αInit : ℕ → ℝ) (ρ η a σ : ℝ) (t₀ : ℕ) {n : ℕ}
    (hno : ∀ k < n, ¬ multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (t₀ + k)) :
    ∀ k ≤ n,
      multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (t₀ + k) =
        multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t₀ ∧
      multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (t₀ + k) =
        multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ
          (multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t₀)
          (multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t₀)
          (fun j ↦ αInit (t₀ + j)) ρ a k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    have hnk := hno k (Nat.lt_of_succ_le hk)
    refine ⟨?_, ?_⟩
    · rw [← Nat.add_assoc, multimodalEps_succ_of_not_reduces hnk, ihk.1]
    · rw [← Nat.add_assoc, multimodalState_succ, ← multimodalEps_def, ← multimodalState_def,
        ihk.1, ihk.2, multimodalFixedSeq_succ]

end IterEpsLemmas

/-! ### Part 3: Lemma `lem:inner_chp5`, Repaired `lem:phi_decay_chp5`, and Main Theorem -/

section ConvergenceAndMain

variable {E Y₁ Y₂ F : Type*} {m : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
variable [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable (A₁ : E →L[ℝ] Y₁) (A₂ : E →L[ℝ] Y₂) (f₁ : Y₁) (f₂ : Y₂)
variable {h : Fin 3 → Fin m → E → F}
variable {gSyn : WithLp 2 (FeatureTensor m F × FeatureTensor m F) → E} (γ : ℝ)
variable {Mh Lh Mg Lg : ℝ}
variable (hMh : 0 ≤ Mh) (hLh : 0 ≤ Lh) (hMg : 0 ≤ Mg) (hLg : 0 ≤ Lg)
variable (hh_diff : ∀ i j, Differentiable ℝ (h i j))
variable (hh_bd : ∀ i j x, ‖fderiv ℝ (h i j) x‖ ≤ Mh)
variable (hh_lip : ∀ i j x y, ‖fderiv ℝ (h i j) x - fderiv ℝ (h i j) y‖ ≤ Lh * ‖x - y‖)
variable (hg_diff : Differentiable ℝ gSyn) (hg_bd : ∀ z, ‖fderiv ℝ gSyn z‖ ≤ Mg)
variable (hg_lip : ∀ z₁ z₂, ‖fderiv ℝ gSyn z₁ - fderiv ℝ gSyn z₂‖ ≤ Lg * ‖z₁ - z₂‖)
include hMh hLh hMg hLg hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip

private theorem multimodalStep_descent_of_mem
    {ε R₀ αInit ρ a : ℝ} (hε : 0 < ε) (hR₀ : 0 ≤ R₀)
    (hα0 : 0 < αInit) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    {X : MultimodalState E} (hX : X ∈ Metric.closedBall (0 : MultimodalState E) R₀) :
    let G₀ := multimodalGradBound A₁ A₂ f₁ f₂ h gSyn γ Mh Mg R₀
    let R := R₀ + 1
    let LR := multimodalSmoothedLipConst A₁ A₂ h gSyn γ Mh Lh Mg Lg ε R
    let XNext := multimodalStep A₁ A₂ f₁ f₂ h gSyn γ ε X αInit ρ a
    multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε XNext -
        multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε X ≤
      -(1 / a) * ‖XNext - X‖ ^ 2 ∧
    min αInit (min (ρ / (G₀ + 1)) (ρ / (LR / 2 + 1 / a))) ≤ gdBacktrackStep
      (multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε)
      (multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε) X αInit ρ a := by
  intro G₀ R LR XNext
  have hG₀ := multimodalGradBound_nonneg A₁ A₂ f₁ f₂ h gSyn (γ := γ) hMh hMg hR₀
  have hLip := isLipschitzGradOn_multimodalSmoothedObjective_closedBall A₁ A₂ f₁ f₂ γ
    hMh hLh hMg hLg hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hε (by positivity : 0 ≤ R)
  have hg_bd_X := norm_multimodalSmoothedGrad_le_closedBall A₁ A₂ f₁ f₂ γ
    hMh hLh hMg hLg hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hε hX
  exact ⟨gdBacktrackStep_decrease_of_isLipschitzGradOn_add_one hLip hX hG₀ hg_bd_X hα0 hρ0 hρ1 ha,
    le_gdBacktrackStep_of_isLipschitzGradOn_add_one hLip hX hG₀ hg_bd_X hα0 hρ0 hρ1 ha⟩

section WithCoercivity

variable (hcoer : VariationalAnalysis.IsCoercive
  (fun X ↦ (multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ X : EReal)))
include hcoer

private theorem multimodalFixedSeq_descent_data {ε : ℝ} (hε : 0 < ε)
    (X₀ : MultimodalState E) {αInit : ℕ → ℝ} {αMin ρ a : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t : ℕ, αMin ≤ αInit t) :
    let X := multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a
    let Ψe := multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε
    let gΨe := multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, ‖gΨe (X t)‖ ^ 2 ≤ C * (Ψe (X t) - Ψe (X (t + 1))) := by
  intro X Ψe gΨe
  obtain ⟨R₀, hR₀, hsub⟩ := exists_bound_of_isCoercive hcoer (Ψe X₀ + 3 * (m : ℝ) * ε)
  set G₀ := multimodalGradBound A₁ A₂ f₁ f₂ h gSyn γ Mh Mg R₀
  set R := R₀ + 1
  set LR := multimodalSmoothedLipConst A₁ A₂ h gSyn γ Mh Lh Mg Lg ε R
  have hG₀ := multimodalGradBound_nonneg A₁ A₂ f₁ f₂ h gSyn (γ := γ) hMh hMg hR₀
  have hLR0 := multimodalSmoothedLipConst_nonneg A₁ A₂ h gSyn (γ := γ)
    hMh hLh hMg hLg hε (by positivity : 0 ≤ R)
  have hInv : ∀ t : ℕ, X t ∈ Metric.closedBall (0 : MultimodalState E) R₀ ∧ Ψe (X t) ≤ Ψe X₀ := by
    intro t
    induction t with
    | zero =>
      exact ⟨hsub X₀ (multimodalObjective_le_multimodalSmoothedObjective_add
        A₁ A₂ f₁ f₂ h gSyn γ ε X₀), le_rfl⟩
    | succ t ih =>
      have hdesc := (multimodalStep_descent_of_mem A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg hh_diff hh_bd
        hh_lip hg_diff hg_bd hg_lip hε hR₀ (hαMin.trans_le (hαInit t))
        hρ0 hρ1 ha ih.1).1
      have hnonpos : -(1 / a) * ‖X (t + 1) - X t‖ ^ 2 ≤ 0 := by
        have : 0 ≤ (1 / a) * ‖X (t + 1) - X t‖ ^ 2 := by positivity
        linarith
      change Ψe (X (t + 1)) - Ψe (X t) ≤ -(1 / a) * ‖X (t + 1) - X t‖ ^ 2 at hdesc
      have hle0 : Ψe (X (t + 1)) ≤ Ψe X₀ := by linarith [hdesc, ih.2]
      have hobj : multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ (X (t + 1)) ≤
          Ψe X₀ + 3 * (m : ℝ) * ε :=
        (multimodalObjective_le_multimodalSmoothedObjective_add
          A₁ A₂ f₁ f₂ h gSyn γ ε (X (t + 1))).trans (add_le_add hle0 le_rfl)
      exact ⟨hsub (X (t + 1)) hobj, hle0⟩
  set c₀ := min αMin (min (ρ / (G₀ + 1)) (ρ / (LR / 2 + 1 / a)))
  have hc₀ : 0 < c₀ :=
    lt_min hαMin (lt_min (div_pos hρ0 (by positivity)) (div_pos hρ0 (by positivity)))
  refine ⟨a / c₀ ^ 2, div_pos ha (sq_pos_of_pos hc₀), fun t ↦ ?_⟩
  obtain ⟨hdesc, hstep_lb⟩ := multimodalStep_descent_of_mem A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg
    hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hε hR₀ (hαMin.trans_le (hαInit t))
    hρ0 hρ1 ha (hInv t).1
  set αt := gdBacktrackStep Ψe gΨe (X t) (αInit t) ρ a
  have hc₀_le : c₀ ≤ αt :=
    (min_le_min_right (min (ρ / (G₀ + 1)) (ρ / (LR / 2 + 1 / a))) (hαInit t)).trans hstep_lb
  have hαt_pos : 0 < αt := hc₀.trans_le hc₀_le
  have hnorm_sq : ‖X (t + 1) - X t‖ ^ 2 = αt ^ 2 * ‖gΨe (X t)‖ ^ 2 := by
    have hdiff : X (t + 1) - X t = -(αt • gΨe (X t)) := by
      change (X t - αt • gΨe (X t)) - X t = -(αt • gΨe (X t)); abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hαt_pos.le, mul_pow]
  have hc_sq : c₀ ^ 2 * ‖gΨe (X t)‖ ^ 2 ≤ ‖X (t + 1) - X t‖ ^ 2 := by
    rw [hnorm_sq]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₀.le hc₀_le 2) (sq_nonneg _)
  have h1 : (1 / a) * (c₀ ^ 2 * ‖gΨe (X t)‖ ^ 2) ≤ Ψe (X t) - Ψe (X (t + 1)) := by
    change Ψe (X (t + 1)) - Ψe (X t) ≤ -(1 / a) * ‖X (t + 1) - X t‖ ^ 2 at hdesc
    have : (1 / a) * (c₀ ^ 2 * ‖gΨe (X t)‖ ^ 2) ≤ (1 / a) * ‖X (t + 1) - X t‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hc_sq (by positivity)
    linarith
  calc ‖gΨe (X t)‖ ^ 2
      = a / c₀ ^ 2 * ((1 / a) * (c₀ ^ 2 * ‖gΨe (X t)‖ ^ 2)) := by
        field_simp [ha.ne', hc₀.ne']
    _ ≤ a / c₀ ^ 2 * (Ψe (X t) - Ψe (X (t + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Chapter 5, Lemma `lem:inner_chp5` Part 1 (`tex/chapter5.tex:136`)**: for fixed `ε > 0`,
the smoothed gradient norms along `multimodalFixedSeq` converge to `0`. -/
theorem multimodalFixedSeq_grad_tendsto_zero [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε)
    (X₀ : MultimodalState E) {αInit : ℕ → ℝ} {αMin ρ a : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t : ℕ, αMin ≤ αInit t) :
    Tendsto (fun t : ℕ ↦ ‖multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε
      (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a t)‖) atTop (𝓝 0) := by
  obtain ⟨C, hC, hstep⟩ := multimodalFixedSeq_descent_data A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg
    hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hcoer hε X₀ hρ0 hρ1 ha hαMin hαInit
  obtain ⟨Ψ_lb, hΨ_lb⟩ := bddBelow_range_of_continuous_isCoercive
    (continuous_multimodalObjective A₁ A₂ f₁ f₂ γ (fun i j ↦ (hh_diff i j).continuous)
      hg_diff.continuous) hcoer
  have hlb (t : ℕ) : Ψ_lb - 3 * (m : ℝ) * ε ≤ multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε
      (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a t) := by
    linarith [hΨ_lb (Set.mem_range_self
        (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a t)),
      multimodalObjective_le_multimodalSmoothedObjective_add A₁ A₂ f₁ f₂ h gSyn γ ε
        (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a t)]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_zero_of_le_mul_diff hC.le (fun _ ↦ sq_nonneg _) hstep hlb)
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Chapter 5, Lemma `lem:inner_chp5` Part 2 (`tex/chapter5.tex:137`)**: for any threshold
`thresh > 0`, `multimodalFixedSeq` meets `‖∇Ψ^ε(X_{t+1})‖ < thresh` in finitely many steps. -/
theorem multimodalFixedSeq_exists_grad_lt [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε)
    (X₀ : MultimodalState E) {αInit : ℕ → ℝ} {αMin ρ a : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t : ℕ, αMin ≤ αInit t)
    {thresh : ℝ} (hthresh : 0 < thresh) :
    ∃ t : ℕ, ‖multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε
      (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a (t + 1))‖ < thresh :=
  (((multimodalFixedSeq_grad_tendsto_zero A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg hh_diff hh_bd hh_lip
    hg_diff hg_bd hg_lip hcoer hε X₀ hρ0 hρ1 ha hαMin hαInit).comp
      (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hthresh)).exists

/-- Quantitative exceedance cardinality bound for `multimodalFixedSeq`: for every `thresh > 0`,
the set of indices `t` with `thresh ≤ ‖∇Ψ^ε(X_{t+1})‖` is finite with `O(1 / thresh²)` bound. -/
theorem multimodalFixedSeq_exceedance_le [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε)
    (X₀ : MultimodalState E) {αInit : ℕ → ℝ} {αMin ρ a : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hαMin : 0 < αMin)
    (hαInit : ∀ t : ℕ, αMin ≤ αInit t) :
    ∃ C Φ_lb : ℝ, 0 ≤ C ∧
      (∀ t : ℕ, Φ_lb ≤ multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε
        (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a t)) ∧
      ∀ {thresh : ℝ}, 0 < thresh →
        let S : Set ℕ := {t : ℕ | thresh ≤ ‖multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε
          (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a (t + 1))‖}
        S.Finite ∧ (S.ncard : ℝ) ≤ (C / thresh ^ 2) *
          (multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε X₀ - Φ_lb) := by
  obtain ⟨C, hC, hstep⟩ := multimodalFixedSeq_descent_data A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg
    hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hcoer hε X₀ hρ0 hρ1 ha hαMin hαInit
  obtain ⟨Ψ_lb, hΨ_lb⟩ := bddBelow_range_of_continuous_isCoercive
    (continuous_multimodalObjective A₁ A₂ f₁ f₂ γ (fun i j ↦ (hh_diff i j).continuous)
      hg_diff.continuous) hcoer
  have hlb (t : ℕ) : Ψ_lb - 3 * (m : ℝ) * ε ≤ multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε
      (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a t) := by
    linarith [hΨ_lb (Set.mem_range_self
        (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a t)),
      multimodalObjective_le_multimodalSmoothedObjective_add A₁ A₂ f₁ f₂ h gSyn γ ε
        (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a t)]
  refine ⟨C, Ψ_lb - 3 * (m : ℝ) * ε, hC.le, hlb, fun {thresh} hthresh ↦ ?_⟩
  have hfin := finite_and_ncard_le_of_le_mul_diff hC.le hthresh (fun _ ↦ sq_nonneg _) hstep hlb
  have hset : {t : ℕ | thresh ≤ ‖multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε
        (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a (t + 1))‖} =
      {t : ℕ | thresh ^ 2 ≤ ‖multimodalSmoothedGrad A₁ A₂ f₁ f₂ h gSyn γ ε
        (multimodalFixedSeq A₁ A₂ f₁ f₂ h gSyn γ ε X₀ αInit ρ a (t + 1))‖ ^ 2} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hle ↦ pow_le_pow_left₀ hthresh.le hle 2,
      fun hle ↦ le_of_sq_le_sq hle (norm_nonneg _)⟩
  rw [hset]
  simpa only [multimodalFixedSeq_zero] using hfin

private theorem multimodalIter_decay_invariant
    (X₀ : MultimodalState E) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {αInit : ℕ → ℝ} {ρ η a σ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1) (ha : 0 < a)
    (hαInit : ∀ t : ℕ, 0 < αInit t) :
    let X := multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ
    let eps := multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ
    let Ψe := multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧
      (∀ t : ℕ, X t ∈ Metric.closedBall (0 : MultimodalState E) R₀ ∧
        Ψe (eps t) (X t) + 3 * (m : ℝ) * eps t ≤ Ψe ε₀ X₀ + 3 * (m : ℝ) * ε₀) ∧
      (∀ t : ℕ, Ψe (eps (t + 1)) (X (t + 1)) + 3 * (m : ℝ) * eps (t + 1) ≤
        Ψe (eps t) (X t) + 3 * (m : ℝ) * eps t) := by
  intro X eps Ψe
  obtain ⟨R₀, hR₀, hsub⟩ := exists_bound_of_isCoercive hcoer (Ψe ε₀ X₀ + 3 * (m : ℝ) * ε₀)
  have step_of_mem (t : ℕ) (hXt : X t ∈ Metric.closedBall (0 : MultimodalState E) R₀) :
      Ψe (eps (t + 1)) (X (t + 1)) + 3 * (m : ℝ) * eps (t + 1) ≤
        Ψe (eps t) (X t) + 3 * (m : ℝ) * eps t := by
    have hεt := multimodalEps_pos A₁ A₂ f₁ f₂ h gSyn γ X₀ hε₀ αInit ρ η a σ hη0 t
    have hε_next := multimodalEps_pos A₁ A₂ f₁ f₂ h gSyn γ X₀ hε₀ αInit ρ η a σ hη0 (t + 1)
    have hε_le := multimodalEps_succ_le A₁ A₂ f₁ f₂ h gSyn γ X₀ hε₀ αInit ρ η a σ hη0 hη1 t
    have hdesc := (multimodalStep_descent_of_mem A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg hh_diff hh_bd
      hh_lip hg_diff hg_bd hg_lip hεt hR₀ (hαInit t) hρ0 hρ1 ha hXt).1
    have hnonpos : -(1 / a) * ‖X (t + 1) - X t‖ ^ 2 ≤ 0 := by
      have : 0 ≤ (1 / a) * ‖X (t + 1) - X t‖ ^ 2 := by positivity
      linarith
    have hmono := multimodalSmoothedObjective_add_mono A₁ A₂ f₁ f₂ h gSyn γ
      hε_next.le hε_le (X (t + 1))
    change Ψe (eps t) (X (t + 1)) - Ψe (eps t) (X t) ≤ -(1 / a) * ‖X (t + 1) - X t‖ ^ 2 at hdesc
    linarith
  have hInv : ∀ t : ℕ,
      (X t ∈ Metric.closedBall (0 : MultimodalState E) R₀ ∧
        Ψe (eps t) (X t) + 3 * (m : ℝ) * eps t ≤ Ψe ε₀ X₀ + 3 * (m : ℝ) * ε₀) ∧
      Ψe (eps (t + 1)) (X (t + 1)) + 3 * (m : ℝ) * eps (t + 1) ≤
        Ψe (eps t) (X t) + 3 * (m : ℝ) * eps t := by
    intro t
    induction t with
    | zero =>
      have h0 := hsub X₀ (multimodalObjective_le_multimodalSmoothedObjective_add
        A₁ A₂ f₁ f₂ h gSyn γ ε₀ X₀)
      exact ⟨⟨h0, le_rfl⟩, step_of_mem 0 h0⟩
    | succ t ih =>
      have hle_t1 : Ψe (eps (t + 1)) (X (t + 1)) + 3 * (m : ℝ) * eps (t + 1) ≤
          Ψe ε₀ X₀ + 3 * (m : ℝ) * ε₀ := ih.2.trans ih.1.2
      have hobj := (multimodalObjective_le_multimodalSmoothedObjective_add
        A₁ A₂ f₁ f₂ h gSyn γ (eps (t + 1)) (X (t + 1))).trans hle_t1
      have ht1 := hsub (X (t + 1)) hobj
      exact ⟨⟨ht1, hle_t1⟩, step_of_mem (t + 1) ht1⟩
  exact ⟨R₀, hR₀, fun t ↦ (hInv t).1, fun t ↦ (hInv t).2⟩

/-- **Repaired Chapter 5, Lemma `lem:phi_decay_chp5` (`tex/chapter5.tex:141–150`)**: along
Chapter 5 Algorithm 1 (`alg:lda_chp5`),
`Ψ^{ε_{t+1}}(X_{t+1}) + 3 m ε_{t+1} ≤ Ψ^{ε_t}(X_t) + 3 m ε_t` for every `t : ℕ`. -/
theorem multimodalIter_psi_add_eps_antitone_step
    (X₀ : MultimodalState E) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {αInit : ℕ → ℝ} {ρ η a σ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1) (ha : 0 < a)
    (hαInit : ∀ t : ℕ, 0 < αInit t) (t : ℕ) :
    multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ
        (multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (t + 1))
        (multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (t + 1)) +
      3 * (m : ℝ) * multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (t + 1) ≤
    multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ
        (multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t)
        (multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t) +
      3 * (m : ℝ) * multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t := by
  obtain ⟨_, _, _, hstep⟩ := multimodalIter_decay_invariant A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg
    hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hcoer X₀ hε₀ hρ0 hρ1 hη0 hη1 ha hαInit
  exact hstep t

/-- **Repaired Chapter 5, Lemma `lem:phi_decay_chp5` global bound (`tex/chapter5.tex:163`)**:
`Ψ(X_t) ≤ Ψ^{ε_t}(X_t) + 3 m ε_t ≤ Ψ^{ε₀}(X₀) + 3 m ε₀` for all `t : ℕ`, and `{X_t}` remains in
a bounded coercive sublevel ball `Metric.closedBall 0 R₀`. -/
theorem multimodalIter_psi_add_eps_le
    (X₀ : MultimodalState E) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {αInit : ℕ → ℝ} {ρ η a σ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η) (hη1 : η ≤ 1) (ha : 0 < a)
    (hαInit : ∀ t : ℕ, 0 < αInit t) :
    (∀ t : ℕ,
      multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ
          (multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t) ≤
        multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ
            (multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t)
            (multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t) +
          3 * (m : ℝ) * multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t ∧
      multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ
          (multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t)
          (multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t) +
        3 * (m : ℝ) * multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t ≤
        multimodalSmoothedObjective A₁ A₂ f₁ f₂ h gSyn γ ε₀ X₀ + 3 * (m : ℝ) * ε₀) ∧
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ t : ℕ,
      multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t ∈
        Metric.closedBall (0 : MultimodalState E) R₀ := by
  obtain ⟨R₀, hR₀, hinv, _⟩ := multimodalIter_decay_invariant A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg
    hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hcoer X₀ hε₀ hρ0 hρ1 hη0 hη1 ha hαInit
  exact ⟨fun t ↦ ⟨multimodalObjective_le_multimodalSmoothedObjective_add
      A₁ A₂ f₁ f₂ h gSyn γ _ _, (hinv t).2⟩, R₀, hR₀, fun t ↦ (hinv t).1⟩

/-- Starting from any iteration `t₀ : ℕ`, Chapter 5 Algorithm 1 satisfies the Line 9 reduction
criterion at some finite future step `t ≥ t₀`. -/
theorem multimodalIter_exists_next_reduction [FiniteDimensional ℝ E]
    (X₀ : MultimodalState E) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {αInit : ℕ → ℝ} {αMin ρ η a σ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η) (hσ : 0 < σ) (ha : 0 < a)
    (hαMin : 0 < αMin) (hαInit : ∀ t : ℕ, αMin ≤ αInit t) (t₀ : ℕ) :
    ∃ t ≥ t₀, multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t := by
  by_contra hnone
  push Not at hnone
  have hno : ∀ k : ℕ, ¬ multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ
      (t₀ + k) := fun k ↦ hnone (t₀ + k) (Nat.le_add_right t₀ k)
  have hεs := multimodalEps_pos A₁ A₂ f₁ f₂ h gSyn γ X₀ hε₀ αInit ρ η a σ hη0 t₀
  obtain ⟨k, hk⟩ := multimodalFixedSeq_exists_grad_lt A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg
    hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hcoer hεs
    (multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t₀)
    (αInit := fun j ↦ αInit (t₀ + j)) hρ0 hρ1 ha hαMin (fun j ↦ hαInit (t₀ + j))
    (thresh := σ * η * multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t₀)
    (by positivity)
  have hm₀ := (multimodalIter_eq_fixedSeq_of_no_reduce A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit
    ρ η a σ t₀ (fun j _ ↦ hno j) k le_rfl).1
  have hm₁ := (multimodalIter_eq_fixedSeq_of_no_reduce A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit
    ρ η a σ t₀ (fun j _ ↦ hno j) (k + 1) le_rfl).2
  exact hno k (by rw [multimodalReducesAt_def, Nat.add_assoc, hm₀, hm₁]; exact hk)

private noncomputable def multimodalReductionSubseq [FiniteDimensional ℝ E]
    (X₀ : MultimodalState E) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {αInit : ℕ → ℝ} {αMin ρ η a σ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η) (hσ : 0 < σ) (ha : 0 < a)
    (hαMin : 0 < αMin) (hαInit : ∀ t : ℕ, αMin ≤ αInit t) : ℕ → ℕ
  | 0 => by
    classical
    exact Nat.find (p := fun t ↦ multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t)
      (by obtain ⟨t, _, ht⟩ := multimodalIter_exists_next_reduction A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg
            hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hcoer X₀ hε₀ hρ0 hρ1 hη0 hσ ha
            hαMin hαInit 0
          exact ⟨t, ht⟩)
  | l + 1 => by
    classical
    let prev := multimodalReductionSubseq X₀ hε₀ hρ0 hρ1 hη0 hσ ha hαMin hαInit l
    exact (prev + 1) + Nat.find (p := fun k ↦
        multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ ((prev + 1) + k))
      (by obtain ⟨t, ht_ge, ht⟩ := multimodalIter_exists_next_reduction A₁ A₂ f₁ f₂ γ hMh hLh
            hMg hLg hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hcoer X₀ hε₀ hρ0 hρ1 hη0 hσ ha
            hαMin hαInit (prev + 1)
          exact ⟨t - (prev + 1), by rwa [Nat.add_sub_of_le ht_ge]⟩)

/-- **Chapter 5, Main Theorem (Theorem 3, `theorem`, `tex/chapter5.tex:107–110, 152–177`)**:
Chapter 5 Algorithm 1 admits a strictly monotone subsequence of reduction steps `sub l` with
`ε_{sub l} = η ^ l * ε₀` such that `{X_{sub l + 1}}` has at least one accumulation point and every
accumulation point `Xhat` of `{X_{sub l + 1}}` is Clarke stationary (`0 ∈ ∂ Ψ(Xhat)`). -/
theorem multimodalIter_subseq_clarke_stationary [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (X₀ : MultimodalState E) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {αInit : ℕ → ℝ} {αMin ρ η a σ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η) (hη1 : η < 1) (hσ : 0 < σ) (ha : 0 < a)
    (hαMin : 0 < αMin) (hαInit : ∀ t : ℕ, αMin ≤ αInit t) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧
      (∀ l : ℕ, multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (sub l)) ∧
      (∀ l : ℕ, multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (sub l) =
        η ^ l * ε₀) ∧
      (∃ Xhat : MultimodalState E, MapClusterPt Xhat atTop
        (fun l ↦ multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (sub l + 1))) ∧
      (∀ Xhat : MultimodalState E, MapClusterPt Xhat atTop
          (fun l ↦ multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (sub l + 1)) →
        (0 : MultimodalState E) ∈
          VariationalAnalysis.clarkeGradSubdiff
            (multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ) Xhat) := by
  classical
  let sub := multimodalReductionSubseq A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg hh_diff hh_bd hh_lip
    hg_diff hg_bd hg_lip hcoer X₀ hε₀ hρ0 hρ1 hη0 hσ ha hαMin hαInit
  have hex0 : ∃ t : ℕ, multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ t := by
    obtain ⟨t, _, ht⟩ := multimodalIter_exists_next_reduction A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg
      hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hcoer X₀ hε₀ hρ0 hρ1 hη0 hσ ha hαMin hαInit 0
    exact ⟨t, ht⟩
  have hexS (l : ℕ) : ∃ k : ℕ,
      multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ ((sub l + 1) + k) := by
    obtain ⟨t, ht_ge, ht⟩ := multimodalIter_exists_next_reduction A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg
      hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hcoer X₀ hε₀ hρ0 hρ1 hη0 hσ ha
      hαMin hαInit (sub l + 1)
    exact ⟨t - (sub l + 1), by rwa [Nat.add_sub_of_le ht_ge]⟩
  have hsub0 : sub 0 = Nat.find hex0 := rfl
  have hsubS (l : ℕ) : sub (l + 1) = (sub l + 1) + Nat.find (hexS l) := rfl
  have hstrict : StrictMono sub := strictMono_nat_of_lt_succ fun l ↦ by rw [hsubS l]; omega
  have hred : ∀ l : ℕ, multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (sub l)
    | 0 => hsub0.symm ▸ Nat.find_spec hex0
    | l + 1 => (hsubS l).symm ▸ Nat.find_spec (hexS l)
  have heps : ∀ l : ℕ, multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (sub l) =
      η ^ l * ε₀ := by
    intro l
    induction l with
    | zero =>
      have hno0 : ∀ k < sub 0,
          ¬ multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (0 + k) :=
        fun k hk ↦ by simpa using Nat.find_min hex0 (hsub0 ▸ hk)
      simpa using (multimodalIter_eq_fixedSeq_of_no_reduce A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit
        ρ η a σ 0 hno0 (sub 0) le_rfl).1
    | succ l ih =>
      have hno_l : ∀ k < Nat.find (hexS l),
          ¬ multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ ((sub l + 1) + k) :=
        fun k hk ↦ Nat.find_min (hexS l) hk
      have heq_sub := (multimodalIter_eq_fixedSeq_of_no_reduce A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit
        ρ η a σ (sub l + 1) hno_l (Nat.find (hexS l)) le_rfl).1
      rw [hsubS l, heq_sub, multimodalEps_succ_of_reduces (hred l), ih, pow_succ', mul_assoc]
  obtain ⟨_, R₀, _, hball⟩ := multimodalIter_psi_add_eps_le A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg
    hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip hcoer X₀ hε₀ hρ0 hρ1 hη0 hη1.le ha
    (fun t ↦ hαMin.trans_le (hαInit t))
  obtain ⟨Xhat₀, _, hcluster₀⟩ := exists_mapClusterPt_of_closedBall (fun l ↦ hball (sub l + 1))
  refine ⟨sub, hstrict, hred, heps, ⟨Xhat₀, hcluster₀⟩, fun Xhat hcluster ↦ ?_⟩
  obtain ⟨ψ, hψ_lim, hψ_atTop⟩ := hcluster.exists_seq_tendsto
  let u : ℕ → MultimodalState E :=
    fun p ↦ multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (sub (ψ p) + 1)
  let eps : ℕ → ℝ :=
    fun p ↦ multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (sub (ψ p))
  have heps_pos (p : ℕ) : 0 < eps p := by
    dsimp only [eps]; rw [heps (ψ p)]; exact mul_pos (pow_pos hη0 _) hε₀
  have heps_zero : Tendsto eps atTop (𝓝 0) := by
    have hpow : Tendsto (fun p : ℕ ↦ η ^ ψ p * ε₀) atTop (𝓝 (0 * ε₀)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hη0.le hη1).comp hψ_atTop).mul_const ε₀
    simpa [eps, heps, zero_mul] using hpow
  have hgrad_zero : Tendsto (fun p ↦ loaSmoothedGrad
      (multimodalSmoothGrad A₁ A₂ f₁ f₂ h gSyn γ) (multimodalRegFamily h) 1 (eps p) (u p))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ by
        simpa only [← multimodalSmoothedGrad_def] using
          ((multimodalReducesAt_def A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ _).mp
            (hred (ψ p))).le)
      (by simpa [mul_zero] using (tendsto_const_nhds (x := σ * η)).mul heps_zero)
  have hsmooth_cont := continuous_multimodalSmoothGrad A₁ A₂ f₁ f₂ γ hMh hLh hMg hLg
    hh_diff hh_bd hh_lip hg_diff hg_bd hg_lip
  obtain ⟨hfam_diff, _, hfam_lip⟩ :=
    multimodalRegFamily_regularity hLh hh_diff hh_bd hh_lip
  have hfam_fderiv_cont (k : Fin 3 × Fin m) :
      ContinuousAt (fderiv ℝ (multimodalRegFamily h k)) Xhat :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Lh) fun Z₁ Z₂ ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal Lh hLh] using hfam_lip k Z₁ Z₂).continuous.continuousAt
  rw [show multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ =
      loaObjective (multimodalSmoothPart A₁ A₂ f₁ f₂ h gSyn γ) (multimodalRegFamily h) 1 from
    funext (multimodalObjective_eq_loaObjective A₁ A₂ f₁ f₂ h gSyn γ)]
  exact zero_mem_clarkeGradSubdiff_of_tendsto_loaSmoothedGrad
    (fun Z ↦ hasFDerivAt_multimodalSmoothPart (fun i j ↦ hh_diff i j (Z i))
      (hg_diff (multimodalFeatMap h Z)))
    hsmooth_cont.continuousAt (fun k Z ↦ hfam_diff k Z) hfam_fderiv_cont
    hψ_lim heps_pos heps_zero hgrad_zero

end WithCoercivity

end ConvergenceAndMain

/-! ### Non-Vacuity Intended-Domain Witness -/

section NonVacuityWitness

private theorem abs_smoothRelu_one_le (x : ℝ) : |smoothRelu 1 x| ≤ |x| + 1 := by
  have hsub := abs_smoothRelu_sub_le (zero_lt_one' ℝ) x 0
  have h0 : smoothRelu 1 0 = 1 / 4 := by
    rw [smoothRelu_of_mem_Ioo (by norm_num) (by norm_num)]; norm_num
  rw [sub_zero, h0] at hsub
  have htri : |smoothRelu 1 x| ≤ |smoothRelu 1 x - 1 / 4| + |1 / 4| := by
    simpa [sub_add_cancel] using abs_add_le (smoothRelu 1 x - 1 / 4) (1 / 4 : ℝ)
  norm_num at htri; linarith

/-- Concrete non-vacuity witness on `E = ℝ, Y₁ = ℝ, Y₂ = ℝ, F = ℝ` (`m = 1, d = 1, δ = 1`):
instantiating `A₁, A₂` as nontrivial continuous linear operators, `h` and `gSyn` via `vanillaCnn`
with smoothed ReLU (`δ = 1`), proving coercivity of `multimodalObjective` on `MultimodalState ℝ`,
and verifying all hypotheses of `multimodalIter_subseq_clarke_stationary` jointly. -/
theorem chapter5_multimodal_nonvacuous_witness :
    let A₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A₂ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f₁ : ℝ := 1
    let f₂ : ℝ := -1
    let W_in_h : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    let W_out_h : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
    let h : Fin 3 → Fin 1 → ℝ → ℝ := fun _ _ ↦ vanillaCnn 1 W_in_h .nil W_out_h
    let W_in_g : WithLp 2 (FeatureTensor 1 ℝ × FeatureTensor 1 ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ p.fst 0 + p.snd 0)
          map_add' := fun p q ↦ by ext i; simp; ring
          map_smul' := fun c p ↦ by ext i; simp; ring }
    let W_out_g : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
    let gSyn : WithLp 2 (FeatureTensor 1 ℝ × FeatureTensor 1 ℝ) → ℝ :=
      vanillaCnn 1 W_in_g .nil W_out_g
    let γ : ℝ := 1
    let X₀ : MultimodalState ℝ := 0
    let ε₀ : ℝ := 1
    let αInit : ℕ → ℝ := fun _ ↦ 1
    let ρ : ℝ := 1 / 2
    let η : ℝ := 1 / 2
    let a : ℝ := 1
    let σ : ℝ := 1
    A₁ ≠ 0 ∧ A₂ ≠ 0 ∧
      VariationalAnalysis.IsCoercive
        (fun X ↦ (multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ X : EReal)) ∧
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        (∀ l : ℕ, multimodalReducesAt A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (sub l)) ∧
        (∀ l : ℕ, multimodalEps A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (sub l) =
          η ^ l * ε₀) ∧
        (∃ Xhat : MultimodalState ℝ, MapClusterPt Xhat atTop
          (fun l ↦ multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (sub l + 1))) ∧
        (∀ Xhat : MultimodalState ℝ, MapClusterPt Xhat atTop
            (fun l ↦ multimodalState A₁ A₂ f₁ f₂ h gSyn γ X₀ ε₀ αInit ρ η a σ (sub l + 1)) →
          (0 : MultimodalState ℝ) ∈
            VariationalAnalysis.clarkeGradSubdiff
              (multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ) Xhat) := by
  intro A₁ A₂ f₁ f₂ W_in_h W_out_h h W_in_g W_out_g gSyn γ X₀ ε₀ αInit ρ η a σ
  have hA₁ : A₁ ≠ 0 := fun h0 ↦ by
    have := DFunLike.congr_fun h0 1
    simp [A₁] at this
  have hA₂ : A₂ ≠ 0 := hA₁
  have hcoer : VariationalAnalysis.IsCoercive
      (fun X ↦ (multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ X : EReal)) := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]
    intro M
    refine ⟨Real.sqrt (max 0 (28 * M + 82)), fun X hX ↦ ?_⟩
    rw [EReal.coe_le_coe_iff]
    set s := multimodalSynthMap h gSyn X
    have hs_formula : s = smoothRelu 1 (smoothRelu 1 (X 0) + smoothRelu 1 (X 1)) := by
      simp [s, multimodalSynthMap_def, h, gSyn, vanillaCnn_def, W_in_h, W_out_h, W_in_g, W_out_g]
    have hs_abs : |s| ≤ |X 0| + |X 1| + 3 := by
      rw [hs_formula]
      have h1 := abs_smoothRelu_one_le (smoothRelu 1 (X 0) + smoothRelu 1 (X 1))
      have h2 := abs_add_le (smoothRelu 1 (X 0)) (smoothRelu 1 (X 1))
      have h3 := abs_smoothRelu_one_le (X 0)
      have h4 := abs_smoothRelu_one_le (X 1)
      linarith
    have hs_sq : s ^ 2 ≤ 3 * (X 0 ^ 2 + X 1 ^ 2 + 9) := by
      have h2 : |s| ^ 2 ≤ (|X 0| + |X 1| + 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs_abs 2
      have h3 : (|X 0| + |X 1| + 3) ^ 2 ≤ 3 * (|X 0| ^ 2 + |X 1| ^ 2 + 9) := by
        nlinarith [sq_nonneg (|X 0| - |X 1|), sq_nonneg (|X 0| - 3), sq_nonneg (|X 1| - 3)]
      rw [sq_abs] at h2
      rw [sq_abs, sq_abs] at h3
      linarith
    have hX2_sq : X 2 ^ 2 ≤ 2 * (s - X 2) ^ 2 + 2 * s ^ 2 := by nlinarith [sq_nonneg (2 * s - X 2)]
    have hX0_sq : X 0 ^ 2 ≤ 2 * (X 0 - 1) ^ 2 + 2 := by nlinarith [sq_nonneg (X 0 - 2)]
    have hX1_sq : X 1 ^ 2 ≤ 2 * (X 1 + 1) ^ 2 + 2 := by nlinarith [sq_nonneg (X 1 + 2)]
    have hnorm_sq : ‖X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    have hobj_ge : multimodalObjective A₁ A₂ f₁ f₂ h gSyn γ X ≥
        (1 / 2 : ℝ) * (X 0 - 1) ^ 2 + (1 / 2 : ℝ) * (X 1 + 1) ^ 2 +
          (1 / 2 : ℝ) * (s - X 2) ^ 2 := by
      rw [multimodalObjective_def, multimodalSmoothPart_def, multimodalRegPart_def]
      have hreg0 : 0 ≤ ∑ i : Fin 3, groupL21Reg (h i) (X i) :=
        Finset.sum_nonneg fun _ _ ↦ groupL21Reg_nonneg _ _
      simp only [A₁, A₂, ContinuousLinearMap.id_apply, f₁, f₂, γ, s, Real.norm_eq_abs, sq_abs]
      linarith
    have hX_sq : max 0 (28 * M + 82) ≤ ‖X‖ ^ 2 :=
      ((Real.sq_sqrt (le_max_left _ _)).symm.le).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hX 2)
    nlinarith [le_max_right (0 : ℝ) (28 * M + 82), sq_nonneg (s - X 2)]
  obtain ⟨Mh, Lh, hMh, hLh, hh_diff, hh_bd, hh_lip⟩ :=
    vanillaCnn_regularity (zero_lt_one' ℝ) W_in_h .nil W_out_h
  obtain ⟨Mg, Lg, hMg, hLg, hg_diff, hg_bd, hg_lip⟩ :=
    vanillaCnn_regularity (zero_lt_one' ℝ) W_in_g .nil W_out_g
  refine ⟨hA₁, hA₂, hcoer, multimodalIter_subseq_clarke_stationary A₁ A₂ f₁ f₂ γ
    hMh.le hLh hMg.le hLg (fun _ _ ↦ hh_diff) (fun _ _ ↦ hh_bd) (fun _ _ ↦ hh_lip)
    hg_diff hg_bd hg_lip hcoer X₀ (zero_lt_one' ℝ) (αMin := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ↦ le_rfl)⟩

end NonVacuityWitness

end Papers.arxiv_2303_01515
