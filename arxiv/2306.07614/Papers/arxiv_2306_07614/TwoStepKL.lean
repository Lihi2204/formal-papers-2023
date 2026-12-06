module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and
   nonsmooth problems", arXiv:2306.07614 (v1), https://arxiv.org/abs/2306.07614v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2306_07614.Basic

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Descent Lemma and Abstract Two-Step Inertial KL Global Convergence

This module formalizes Section 2.5 (`Lemma 2.1`; `Assumption 2.1`; `Lemma 2.2`) of Chenzheng Guo
and Jing Zhao, *"Two-step inertial Bregman proximal alternating linearized minimization algorithm
for nonconvex and nonsmooth problems"*, `arXiv:2306.07614v1`, under standard Lean axioms:

- `Papers.arxiv_2306_07614.descent_lemma_twoSided`,
  `Papers.arxiv_2306_07614.descent_lemma_gradient`,
  `Papers.arxiv_2306_07614.descent_lemma_lipschitzWith`: two-sided Lipschitz-gradient descent
  inequality Eq. (2.5).
- `Papers.arxiv_2306_07614.ThreeStepSpace`, `Papers.arxiv_2306_07614.threeStepMk`,
  `Papers.arxiv_2306_07614.seqExt`, `Papers.arxiv_2306_07614.twoStepTripleSeq`,
  `Papers.arxiv_2306_07614.stepNormDiff`: Euclidean three-step product carrier and history
  sequence.
- `Papers.arxiv_2306_07614.SatisfiesH1`, `Papers.arxiv_2306_07614.SatisfiesH2`,
  `Papers.arxiv_2306_07614.SatisfiesH3`,
  `Papers.arxiv_2306_07614.summable_and_tendsto_of_twoStepKL`,
  `Papers.arxiv_2306_07614.summable_and_tendsto_of_isKLFunction`: abstract finite-length global
  convergence under `(H1)`–`(H3)` and the Kurdyka–Łojasiewicz property.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07614

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 2.5: Descent lemma, three-step product carrier, and abstract two-step KL lemma
(`Lemma 2.1`; `Assumption 2.1`;
`Lemma 2.2`) -/

/-- Two-sided Lipschitz-gradient descent bound: if `TauCeti.HasLipschitzGrad Lh h gh`, then
`|h u - h v - ⟪u - v, gh v⟫_ℝ| ≤ (Lh / 2) * ‖u - v‖ ^ 2`. -/
theorem descent_lemma_twoSided {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Lh : ℝ} {h : E → ℝ} {gh : E → E} (hh : TauCeti.HasLipschitzGrad Lh h gh) (u v : E) :
    |h u - h v - ⟪u - v, gh v⟫_ℝ| ≤ (Lh / 2) * ‖u - v‖ ^ 2 := by
  simpa [real_inner_comm (gh v) (u - v)] using hh.abs_sub_sub_inner_le v u
/-- Two-sided descent lemma for `ContDiff ℝ 1 h` with `Lh`-Lipschitz `gradient h`. -/
theorem descent_lemma_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Lh : ℝ} {h : E → ℝ} (hc1 : ContDiff ℝ 1 h)
    (hlip : ∀ u v : E, ‖gradient h u - gradient h v‖ ≤ Lh * ‖u - v‖) (u v : E) :
    |h u - h v - ⟪u - v, gradient h v⟫_ℝ| ≤ (Lh / 2) * ‖u - v‖ ^ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · have hLh : 0 ≤ Lh := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hlip u v)) (norm_sub_pos_iff.2 huv)
    exact descent_lemma_twoSided
      ⟨hLh, fun x ↦ (hc1.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt, hlip⟩ u v
/-- `LipschitzWith` formulation of `descent_lemma_gradient`. -/
theorem descent_lemma_lipschitzWith {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Lh : ℝ≥0} {h : E → ℝ} (hc1 : ContDiff ℝ 1 h) (hlip : LipschitzWith Lh (gradient h))
    (u v : E) : |h u - h v - ⟪u - v, gradient h v⟫_ℝ| ≤ ((Lh : ℝ) / 2) * ‖u - v‖ ^ 2 :=
  descent_lemma_gradient hc1 (fun x y ↦ by simpa [dist_eq_norm] using hlip.dist_le_mul x y) u v
/-- Euclidean three-step product space `Z × Z × Z` with `ℓ²` product norm and inner product. -/
@[nolint defsWithUnderscore]
abbrev ThreeStepSpace (Z : Type*) := WithLp 2 (Z × WithLp 2 (Z × Z))

/-- Constructor packing `(u, v, w)` into `ThreeStepSpace Z`. -/
@[nolint defsWithUnderscore]
def threeStepMk {Z : Type*} (u v w : Z) : ThreeStepSpace Z :=
  WithLp.toLp 2 (u, WithLp.toLp 2 (v, w))
theorem threeStepMk_def {Z : Type*} (u v w : Z) :
    threeStepMk u v w = WithLp.toLp 2 (u, WithLp.toLp 2 (v, w)) := by rfl

/-- First coordinate projection on `ThreeStepSpace Z`. -/
@[nolint defsWithUnderscore]
def threeStepFst {Z : Type*} (p : ThreeStepSpace Z) : Z := (WithLp.ofLp p).1
/-- Second coordinate projection on `ThreeStepSpace Z`. -/
@[nolint defsWithUnderscore]
def threeStepSnd {Z : Type*} (p : ThreeStepSpace Z) : Z := (WithLp.ofLp (WithLp.ofLp p).2).1
/-- Third coordinate projection on `ThreeStepSpace Z`. -/
@[nolint defsWithUnderscore]
def threeStepTrd {Z : Type*} (p : ThreeStepSpace Z) : Z := (WithLp.ofLp (WithLp.ofLp p).2).2

theorem threeStepFst_def {Z : Type*} (p : ThreeStepSpace Z) :
    threeStepFst p = (WithLp.ofLp p).1 := by rfl
theorem threeStepSnd_def {Z : Type*} (p : ThreeStepSpace Z) :
    threeStepSnd p = (WithLp.ofLp (WithLp.ofLp p).2).1 := by rfl
theorem threeStepTrd_def {Z : Type*} (p : ThreeStepSpace Z) :
    threeStepTrd p = (WithLp.ofLp (WithLp.ofLp p).2).2 := by rfl
@[simp, grind =] theorem threeStepFst_mk {Z : Type*} (u v w : Z) :
    threeStepFst (threeStepMk u v w) = u := by rfl
@[simp, grind =] theorem threeStepSnd_mk {Z : Type*} (u v w : Z) :
    threeStepSnd (threeStepMk u v w) = v := by rfl
@[simp, grind =] theorem threeStepTrd_mk {Z : Type*} (u v w : Z) :
    threeStepTrd (threeStepMk u v w) = w := by rfl
@[simp, grind =] theorem threeStepMk_eta {Z : Type*} (p : ThreeStepSpace Z) :
    threeStepMk (threeStepFst p) (threeStepSnd p) (threeStepTrd p) = p := by rfl

/-- Coordinatewise extensionality for `ThreeStepSpace Z`. -/
@[scoped ext] theorem threeStepSpace_ext {Z : Type*} {p q : ThreeStepSpace Z}
    (h1 : threeStepFst p = threeStepFst q) (h2 : threeStepSnd p = threeStepSnd q)
    (h3 : threeStepTrd p = threeStepTrd q) : p = q := by
  rw [← threeStepMk_eta p, ← threeStepMk_eta q, h1, h2, h3]

section ThreeStepGeom

variable {Z : Type*} [SeminormedAddCommGroup Z]

@[simp, grind =] theorem threeStepFst_sub (p q : ThreeStepSpace Z) :
    threeStepFst (p - q) = threeStepFst p - threeStepFst q := by rfl
@[simp, grind =] theorem threeStepSnd_sub (p q : ThreeStepSpace Z) :
    threeStepSnd (p - q) = threeStepSnd p - threeStepSnd q := by rfl
@[simp, grind =] theorem threeStepTrd_sub (p q : ThreeStepSpace Z) :
    threeStepTrd (p - q) = threeStepTrd p - threeStepTrd q := by rfl
@[simp, grind =] theorem threeStepMk_sub (u₁ v₁ w₁ u₂ v₂ w₂ : Z) :
    threeStepMk u₁ v₁ w₁ - threeStepMk u₂ v₂ w₂ =
      threeStepMk (u₁ - u₂) (v₁ - v₂) (w₁ - w₂) := by rfl

theorem continuous_threeStepFst : Continuous (threeStepFst (Z := Z)) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 2 Z (WithLp 2 (Z × Z)))
theorem continuous_threeStepSnd : Continuous (threeStepSnd (Z := Z)) :=
  continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 Z Z).comp
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 Z (WithLp 2 (Z × Z)))))
theorem continuous_threeStepTrd : Continuous (threeStepTrd (Z := Z)) :=
  continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 Z Z).comp
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 Z (WithLp 2 (Z × Z)))))

/-- Squared Euclidean norm formula on `ThreeStepSpace Z`. -/
theorem norm_threeStepMk_sq (u v w : Z) :
    ‖threeStepMk u v w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [threeStepMk_def, WithLp.prod_norm_sq_eq_of_L2]; simp [WithLp.prod_norm_sq_eq_of_L2]; ring

/-- Squared Euclidean norm in terms of coordinate projections on `ThreeStepSpace Z`. -/
theorem norm_threeStepSpace_sq (p : ThreeStepSpace Z) :
    ‖p‖ ^ 2 = ‖threeStepFst p‖ ^ 2 + ‖threeStepSnd p‖ ^ 2 + ‖threeStepTrd p‖ ^ 2 := by
  simpa using norm_threeStepMk_sq (threeStepFst p) (threeStepSnd p) (threeStepTrd p)

/-- Squared Euclidean distance formula on `ThreeStepSpace Z`. -/
theorem dist_threeStepMk_sq (u₁ v₁ w₁ u₂ v₂ w₂ : Z) :
    dist (threeStepMk u₁ v₁ w₁) (threeStepMk u₂ v₂ w₂) ^ 2 =
      dist u₁ u₂ ^ 2 + dist v₁ v₂ ^ 2 + dist w₁ w₂ ^ 2 := by
  rw [dist_eq_norm, threeStepMk_sub, norm_threeStepMk_sq]; simp only [dist_eq_norm]
end ThreeStepGeom

/-- Inner product formula on `ThreeStepSpace Z`. -/
theorem inner_threeStepMk {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (u₁ v₁ w₁ u₂ v₂ w₂ : Z) :
    ⟪threeStepMk u₁ v₁ w₁, threeStepMk u₂ v₂ w₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ + ⟪w₁, w₂⟫_ℝ := by
  rw [threeStepMk_def, threeStepMk_def, WithLp.prod_inner_apply, WithLp.prod_inner_apply]; ring

/-- Shifted sequence extension prepending `z_neg2` and `z_neg1` to `z : ℕ → Z`. -/
@[nolint defsWithUnderscore]
def seqExt {Z : Type*} (z_neg2 z_neg1 : Z) (z : ℕ → Z) : ℕ → Z
  | 0 => z_neg2
  | 1 => z_neg1
  | k + 2 => z k
theorem seqExt_def {Z : Type*} (z_neg2 z_neg1 : Z) (z : ℕ → Z) (n : ℕ) :
    seqExt z_neg2 z_neg1 z n = match n with | 0 => z_neg2 | 1 => z_neg1 | k + 2 => z k := by rfl
@[simp, grind =] theorem seqExt_zero {Z : Type*} (z_neg2 z_neg1 : Z) (z : ℕ → Z) :
    seqExt z_neg2 z_neg1 z 0 = z_neg2 := by rfl
@[simp, grind =] theorem seqExt_one {Z : Type*} (z_neg2 z_neg1 : Z) (z : ℕ → Z) :
    seqExt z_neg2 z_neg1 z 1 = z_neg1 := by rfl
@[simp, grind =] theorem seqExt_add_two {Z : Type*} (z_neg2 z_neg1 : Z) (z : ℕ → Z) (k : ℕ) :
    seqExt z_neg2 z_neg1 z (k + 2) = z k := by rfl

/-- Three-step history sequence `u_k = (z_k, z_{k-1}, z_{k-2})` in `ThreeStepSpace Z`. -/
@[nolint defsWithUnderscore]
def twoStepTripleSeq {Z : Type*} (z_neg2 z_neg1 : Z) (z : ℕ → Z) (k : ℕ) : ThreeStepSpace Z :=
  threeStepMk (seqExt z_neg2 z_neg1 z (k + 2))
    (seqExt z_neg2 z_neg1 z (k + 1)) (seqExt z_neg2 z_neg1 z k)
theorem twoStepTripleSeq_def {Z : Type*} (z_neg2 z_neg1 : Z) (z : ℕ → Z) (k : ℕ) :
    twoStepTripleSeq z_neg2 z_neg1 z k = threeStepMk (seqExt z_neg2 z_neg1 z (k + 2))
      (seqExt z_neg2 z_neg1 z (k + 1)) (seqExt z_neg2 z_neg1 z k) := by rfl
@[simp, grind =] theorem twoStepTripleSeq_zero {Z : Type*} (z_neg2 z_neg1 : Z) (z : ℕ → Z) :
    twoStepTripleSeq z_neg2 z_neg1 z 0 = threeStepMk (z 0) z_neg1 z_neg2 := by rfl
@[simp, grind =] theorem twoStepTripleSeq_one {Z : Type*} (z_neg2 z_neg1 : Z) (z : ℕ → Z) :
    twoStepTripleSeq z_neg2 z_neg1 z 1 = threeStepMk (z 1) (z 0) z_neg1 := by rfl
@[simp, grind =] theorem twoStepTripleSeq_add_two {Z : Type*} (z_neg2 z_neg1 : Z) (z : ℕ → Z)
    (k : ℕ) : twoStepTripleSeq z_neg2 z_neg1 z (k + 2) =
      threeStepMk (z (k + 2)) (z (k + 1)) (z k) := by rfl
@[simp, grind =] theorem threeStepFst_twoStepTripleSeq {Z : Type*} (z_neg2 z_neg1 : Z) (z : ℕ → Z)
    (k : ℕ) : threeStepFst (twoStepTripleSeq z_neg2 z_neg1 z k) = z k := by rfl

/-- Shifted step norm difference `Δ_{k-1} = ‖seqExt (k + 1) - seqExt k‖`. -/
@[nolint defsWithUnderscore]
def stepNormDiff {Z : Type*} [SeminormedAddCommGroup Z]
    (z_neg2 z_neg1 : Z) (z : ℕ → Z) (k : ℕ) : ℝ :=
  ‖seqExt z_neg2 z_neg1 z (k + 1) - seqExt z_neg2 z_neg1 z k‖
theorem stepNormDiff_def {Z : Type*} [SeminormedAddCommGroup Z]
    (z_neg2 z_neg1 : Z) (z : ℕ → Z) (k : ℕ) :
    stepNormDiff z_neg2 z_neg1 z k = ‖seqExt z_neg2 z_neg1 z (k + 1) - seqExt z_neg2 z_neg1 z k‖ :=
  by rfl
@[simp, grind =] theorem stepNormDiff_zero {Z : Type*} [SeminormedAddCommGroup Z]
    (z_neg2 z_neg1 : Z) (z : ℕ → Z) : stepNormDiff z_neg2 z_neg1 z 0 = ‖z_neg1 - z_neg2‖ := by rfl
@[simp, grind =] theorem stepNormDiff_one {Z : Type*} [SeminormedAddCommGroup Z]
    (z_neg2 z_neg1 : Z) (z : ℕ → Z) : stepNormDiff z_neg2 z_neg1 z 1 = ‖z 0 - z_neg1‖ := by rfl
@[simp, grind =] theorem stepNormDiff_add_two {Z : Type*} [SeminormedAddCommGroup Z]
    (z_neg2 z_neg1 : Z) (z : ℕ → Z) (k : ℕ) :
    stepNormDiff z_neg2 z_neg1 z (k + 2) = ‖z (k + 1) - z k‖ := by rfl

/-- Sufficient decrease condition `(H1)` for `u_k = (z_k, z_{k-1}, z_{k-2})`. -/
@[nolint defsWithUnderscore]
def SatisfiesH1 {Z : Type*} [SeminormedAddCommGroup Z]
    (F : ThreeStepSpace Z → EReal) (a : ℝ) (z_neg2 z_neg1 : Z) (z : ℕ → Z) : Prop :=
  0 < a ∧ ∀ k : ℕ, F (twoStepTripleSeq z_neg2 z_neg1 z (k + 1)) +
    ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ F (twoStepTripleSeq z_neg2 z_neg1 z k)
theorem satisfiesH1_def {Z : Type*} [SeminormedAddCommGroup Z]
    (F : ThreeStepSpace Z → EReal) (a : ℝ) (z_neg2 z_neg1 : Z) (z : ℕ → Z) :
    SatisfiesH1 F a z_neg2 z_neg1 z = (0 < a ∧ ∀ k : ℕ,
      F (twoStepTripleSeq z_neg2 z_neg1 z (k + 1)) +
        ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤
          F (twoStepTripleSeq z_neg2 z_neg1 z k)) := by rfl
@[simp, grind =] theorem satisfiesH1_iff {Z : Type*} [SeminormedAddCommGroup Z]
    {F : ThreeStepSpace Z → EReal} {a : ℝ} {z_neg2 z_neg1 : Z} {z : ℕ → Z} :
    SatisfiesH1 F a z_neg2 z_neg1 z ↔ 0 < a ∧ ∀ k : ℕ,
      F (twoStepTripleSeq z_neg2 z_neg1 z (k + 1)) +
        ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤
          F (twoStepTripleSeq z_neg2 z_neg1 z k) := by rfl

/-- Relative error condition `(H2)` for `u_k = (z_k, z_{k-1}, z_{k-2})`. -/
@[nolint defsWithUnderscore]
def SatisfiesH2 {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (F : ThreeStepSpace Z → EReal) (b : ℝ) (z_neg2 z_neg1 : Z) (z : ℕ → Z) : Prop :=
  0 < b ∧ ∀ k : ℕ, ∃ w ∈ VariationalAnalysis.innerLimitingSubdiff F
      (twoStepTripleSeq z_neg2 z_neg1 z (k + 1)),
    ‖w‖ ≤ b * (stepNormDiff z_neg2 z_neg1 z (k + 2) +
      stepNormDiff z_neg2 z_neg1 z (k + 1) + stepNormDiff z_neg2 z_neg1 z k)
theorem satisfiesH2_def {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (F : ThreeStepSpace Z → EReal) (b : ℝ) (z_neg2 z_neg1 : Z) (z : ℕ → Z) :
    SatisfiesH2 F b z_neg2 z_neg1 z = (0 < b ∧ ∀ k : ℕ,
      ∃ w ∈ VariationalAnalysis.innerLimitingSubdiff F (twoStepTripleSeq z_neg2 z_neg1 z (k + 1)),
      ‖w‖ ≤ b * (stepNormDiff z_neg2 z_neg1 z (k + 2) +
        stepNormDiff z_neg2 z_neg1 z (k + 1) + stepNormDiff z_neg2 z_neg1 z k)) := by rfl
@[simp, grind =] theorem satisfiesH2_iff {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {F : ThreeStepSpace Z → EReal} {b : ℝ} {z_neg2 z_neg1 : Z} {z : ℕ → Z} :
    SatisfiesH2 F b z_neg2 z_neg1 z ↔ 0 < b ∧ ∀ k : ℕ,
      ∃ w ∈ VariationalAnalysis.innerLimitingSubdiff F (twoStepTripleSeq z_neg2 z_neg1 z (k + 1)),
      ‖w‖ ≤ b * (stepNormDiff z_neg2 z_neg1 z (k + 2) +
        stepNormDiff z_neg2 z_neg1 z (k + 1) + stepNormDiff z_neg2 z_neg1 z k) := by rfl

/-- Continuity condition `(H3)` for `u_k = (z_k, z_{k-1}, z_{k-2})`. -/
@[nolint defsWithUnderscore]
def SatisfiesH3 {Z : Type*} [SeminormedAddCommGroup Z]
    (F : ThreeStepSpace Z → EReal) (uTilde : ThreeStepSpace Z) (z_neg2 z_neg1 : Z) (z : ℕ → Z) :
    Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧
    Tendsto (fun j ↦ twoStepTripleSeq z_neg2 z_neg1 z (σ j)) atTop (𝓝 uTilde) ∧
    Tendsto (fun j ↦ F (twoStepTripleSeq z_neg2 z_neg1 z (σ j))) atTop (𝓝 (F uTilde))
theorem satisfiesH3_def {Z : Type*} [SeminormedAddCommGroup Z]
    (F : ThreeStepSpace Z → EReal) (uTilde : ThreeStepSpace Z) (z_neg2 z_neg1 : Z) (z : ℕ → Z) :
    SatisfiesH3 F uTilde z_neg2 z_neg1 z = (∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun j ↦ twoStepTripleSeq z_neg2 z_neg1 z (σ j)) atTop (𝓝 uTilde) ∧
      Tendsto (fun j ↦ F (twoStepTripleSeq z_neg2 z_neg1 z (σ j))) atTop (𝓝 (F uTilde))) := by rfl
@[simp, grind =] theorem satisfiesH3_iff {Z : Type*} [SeminormedAddCommGroup Z]
    {F : ThreeStepSpace Z → EReal} {uTilde : ThreeStepSpace Z} {z_neg2 z_neg1 : Z} {z : ℕ → Z} :
    SatisfiesH3 F uTilde z_neg2 z_neg1 z ↔ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun j ↦ twoStepTripleSeq z_neg2 z_neg1 z (σ j)) atTop (𝓝 uTilde) ∧
      Tendsto (fun j ↦ F (twoStepTripleSeq z_neg2 z_neg1 z (σ j))) atTop (𝓝 (F uTilde)) := by rfl

/-- Real-valued equivalence for `SatisfiesH3` when `F uTilde` and `F(u_{k+1})` are finite. -/
theorem satisfiesH3_iff_tendsto_toReal {Z : Type*} [SeminormedAddCommGroup Z]
    {F : ThreeStepSpace Z → EReal} {uTilde : ThreeStepSpace Z} {z_neg2 z_neg1 : Z} {z : ℕ → Z}
    (hbot : F uTilde ≠ ⊥) (htop : F uTilde ≠ ⊤)
    (hfin : ∀ k : ℕ, F (twoStepTripleSeq z_neg2 z_neg1 z (k + 1)) ≠ ⊥ ∧
      F (twoStepTripleSeq z_neg2 z_neg1 z (k + 1)) ≠ ⊤) :
    SatisfiesH3 F uTilde z_neg2 z_neg1 z ↔ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun j ↦ twoStepTripleSeq z_neg2 z_neg1 z (σ j)) atTop (𝓝 uTilde) ∧
      Tendsto (fun j ↦ (F (twoStepTripleSeq z_neg2 z_neg1 z (σ j))).toReal)
        atTop (𝓝 (F uTilde).toReal) := by
  rw [satisfiesH3_iff]
  refine exists_congr fun σ ↦ and_congr_right fun hσ ↦ and_congr_right fun _ ↦
    tendsto_ereal_iff_tendsto_toReal hbot htop ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have h1 : 1 ≤ σ j := hj.trans (hσ.id_le j)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : σ j ≠ 0)
  rw [hk]; exact hfin k

private lemma norm_seqExt_add_sub_le_sum {Z : Type*} [SeminormedAddCommGroup Z]
    (z_neg2 z_neg1 : Z) (z : ℕ → Z) (n M : ℕ) :
    ‖seqExt z_neg2 z_neg1 z (n + M) - seqExt z_neg2 z_neg1 z n‖ ≤
      ∑ j ∈ Finset.range M, stepNormDiff z_neg2 z_neg1 z (n + j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← add_assoc, add_comm _ (stepNormDiff _ _ _ _)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (seqExt z_neg2 z_neg1 z (n + M)) _).trans
      (add_le_add le_rfl ih)

private lemma dist_twoStepTripleSeq_add_le {Z : Type*} [SeminormedAddCommGroup Z]
    (z_neg2 z_neg1 : Z) (z : ℕ → Z) (zTilde : Z) (K₀ N : ℕ) :
    dist (twoStepTripleSeq z_neg2 z_neg1 z (K₀ + 1 + N)) (threeStepMk zTilde zTilde zTilde) ≤
      2 * ((∑ j ∈ Finset.range N, stepNormDiff z_neg2 z_neg1 z (K₀ + 3 + j)) +
        dist (twoStepTripleSeq z_neg2 z_neg1 z (K₀ + 1)) (threeStepMk zTilde zTilde zTilde)) := by
  let u := twoStepTripleSeq z_neg2 z_neg1 z
  let uStar := threeStepMk zTilde zTilde zTilde
  let s := seqExt z_neg2 z_neg1 z
  let S : ℕ → ℝ := fun M ↦ ∑ j ∈ Finset.range M, stepNormDiff z_neg2 z_neg1 z (K₀ + 3 + j)
  have hS_mono : Monotone S := fun M₁ M₂ hle ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ ↦ norm_nonneg _
  have hD0 : ‖s (K₀ + 3) - zTilde‖ ^ 2 + ‖s (K₀ + 2) - zTilde‖ ^ 2 + ‖s (K₀ + 1) - zTilde‖ ^ 2 =
      dist (u (K₀ + 1)) uStar ^ 2 := by
    have : u (K₀ + 1) = threeStepMk (s (K₀ + 3)) (s (K₀ + 2)) (s (K₀ + 1)) := by rfl
    rw [this]; simpa [uStar, dist_eq_norm] using
      (dist_threeStepMk_sq (s (K₀ + 3)) (s (K₀ + 2)) (s (K₀ + 1)) zTilde zTilde zTilde).symm
  have hcoord3 : ‖s (K₀ + 3) - zTilde‖ ≤ dist (u (K₀ + 1)) uStar := by
    nlinarith [sq_nonneg ‖s (K₀ + 2) - zTilde‖, sq_nonneg ‖s (K₀ + 1) - zTilde‖,
      norm_nonneg (s (K₀ + 3) - zTilde), dist_nonneg (x := u (K₀ + 1)) (y := uStar)]
  have hcoord2 : ‖s (K₀ + 2) - zTilde‖ ≤ dist (u (K₀ + 1)) uStar := by
    nlinarith [sq_nonneg ‖s (K₀ + 3) - zTilde‖, sq_nonneg ‖s (K₀ + 1) - zTilde‖,
      norm_nonneg (s (K₀ + 2) - zTilde), dist_nonneg (x := u (K₀ + 1)) (y := uStar)]
  have hcoord1 : ‖s (K₀ + 1) - zTilde‖ ≤ dist (u (K₀ + 1)) uStar := by
    nlinarith [sq_nonneg ‖s (K₀ + 3) - zTilde‖, sq_nonneg ‖s (K₀ + 2) - zTilde‖,
      norm_nonneg (s (K₀ + 1) - zTilde), dist_nonneg (x := u (K₀ + 1)) (y := uStar)]
  have hs_le : ∀ M ≤ N, ‖s (K₀ + 3 + M) - zTilde‖ ≤ S N + dist (u (K₀ + 1)) uStar := fun M hMN ↦
    (norm_sub_le_norm_sub_add_norm_sub _ (s (K₀ + 3)) _).trans
      ((add_le_add (norm_seqExt_add_sub_le_sum z_neg2 z_neg1 z (K₀ + 3) M) hcoord3).trans
        (add_le_add (hS_mono hMN) le_rfl))
  have hS_nn : 0 ≤ S N := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hb1 : ‖s (K₀ + 1 + N + 2) - zTilde‖ ≤ S N + dist (u (K₀ + 1)) uStar := by
    rw [show K₀ + 1 + N + 2 = K₀ + 3 + N by omega]; exact hs_le N le_rfl
  have hb2 : ‖s (K₀ + 1 + N + 1) - zTilde‖ ≤ S N + dist (u (K₀ + 1)) uStar := by
    cases N with
    | zero => linarith [hcoord2]
    | succ M => rw [show K₀ + 1 + (M + 1) + 1 = K₀ + 3 + M by omega]; exact hs_le M (Nat.le_succ M)
  have hb3 : ‖s (K₀ + 1 + N) - zTilde‖ ≤ S N + dist (u (K₀ + 1)) uStar := by
    rcases N with _ | _ | M
    · linarith [hcoord1]
    · linarith [hcoord2]
    · rw [show K₀ + 1 + (M + 2) = K₀ + 3 + M by omega]; exact hs_le M (by omega)
  have huN : u (K₀ + 1 + N) =
      threeStepMk (s (K₀ + 1 + N + 2)) (s (K₀ + 1 + N + 1)) (s (K₀ + 1 + N)) := by rfl
  have hDN : dist (u (K₀ + 1 + N)) uStar ^ 2 = ‖s (K₀ + 1 + N + 2) - zTilde‖ ^ 2 +
      ‖s (K₀ + 1 + N + 1) - zTilde‖ ^ 2 + ‖s (K₀ + 1 + N) - zTilde‖ ^ 2 := by
    rw [huN]; simpa [uStar, dist_eq_norm] using dist_threeStepMk_sq
      (s (K₀ + 1 + N + 2)) (s (K₀ + 1 + N + 1)) (s (K₀ + 1 + N)) zTilde zTilde zTilde
  have hsq : dist (u (K₀ + 1 + N)) uStar ^ 2 ≤ (2 * (S N + dist (u (K₀ + 1)) uStar)) ^ 2 := by
    have hR : 0 ≤ S N + dist (u (K₀ + 1)) uStar := add_nonneg hS_nn dist_nonneg
    nlinarith [norm_nonneg (s (K₀ + 1 + N + 2) - zTilde),
      norm_nonneg (s (K₀ + 1 + N + 1) - zTilde), norm_nonneg (s (K₀ + 1 + N) - zTilde)]
  have hR : 0 ≤ 2 * (S N + dist (u (K₀ + 1)) uStar) :=
    mul_nonneg zero_le_two (add_nonneg hS_nn dist_nonneg)
  nlinarith [dist_nonneg (x := u (K₀ + 1 + N)) (y := uStar)]

private lemma sum_range_shift_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (n m : ℕ) :
    ∑ j ∈ Finset.range m, f (n + j) ≤ f n + ∑ j ∈ Finset.range m, f (n + 1 + j) := by
  induction m with
  | zero => simp [hf n]
  | succ m _ =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]; simp only [add_zero]; rw [add_comm _ (f n)]
    have hcongr : ∑ j ∈ Finset.range m, f (n + (j + 1)) = ∑ j ∈ Finset.range m, f (n + 1 + j) :=
      Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
    linarith [hf (n + 1 + m)]

section TwoStepKL

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Abstract finite-length global convergence theorem for two-step inertial methods under
`VariationalAnalysis.HasLocalSubdiffKLAt F uTilde`. -/
theorem summable_and_tendsto_of_twoStepSubdiffKL {F : ThreeStepSpace Z → EReal} {a b : ℝ}
    {z_neg2 z_neg1 : Z} {z : ℕ → Z} {uTilde : ThreeStepSpace Z}
    (hH1 : SatisfiesH1 F a z_neg2 z_neg1 z) (hH2 : SatisfiesH2 F b z_neg2 z_neg1 z)
    (hH3 : SatisfiesH3 F uTilde z_neg2 z_neg1 z)
    (hKL : VariationalAnalysis.HasLocalSubdiffKLAt F uTilde) :
    (∃ zTilde : Z, uTilde = threeStepMk zTilde zTilde zTilde) ∧
      Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖) ∧
      Tendsto z atTop (𝓝 (threeStepFst uTilde)) ∧ uTilde ∈ criticalSet F := by
  let u := twoStepTripleSeq z_neg2 z_neg1 z
  let Δs := stepNormDiff z_neg2 z_neg1 z
  rcases satisfiesH1_iff.1 hH1 with ⟨ha_pos, hdesc⟩
  rcases satisfiesH2_iff.1 hH2 with ⟨hb_pos, hrel⟩
  rcases satisfiesH3_iff.1 hH3 with ⟨σ, hσ_mono, hσ_lim, hσ_F⟩
  rcases VariationalAnalysis.hasLocalSubdiffKLAt_iff.1 hKL with ⟨hu_bot, hu_top, U, hU, η, ψ, hKL'⟩
  rcases VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hKL' with ⟨hψ, hkl_sub⟩
  have hfin : ∀ k : ℕ, F (u (k + 1)) ≠ ⊥ ∧ F (u (k + 1)) ≠ ⊤ := fun k ↦ by
    obtain ⟨w, hw, _⟩ := hrel k
    exact ⟨VariationalAnalysis.ne_bot_of_mem_limitingSubdiff hw,
      VariationalAnalysis.ne_top_of_mem_limitingSubdiff hw⟩
  let e : ℕ → ℝ := fun n ↦ (F (u n)).toReal
  let c_star : ℝ := (F uTilde).toReal
  have he_desc : ∀ k : ℕ, e (k + 2) + a * Δs (k + 3) ^ 2 ≤ e (k + 1) := fun k ↦ by
    have hk := hdesc (k + 1)
    have hΔ : ‖z (k + 2) - z (k + 1)‖ = Δs (k + 3) := (stepNormDiff_add_two _ _ _ (k + 1)).symm
    rw [hΔ, ← EReal.coe_toReal (hfin (k + 1)).2 (hfin (k + 1)).1,
      ← EReal.coe_toReal (hfin k).2 (hfin k).1, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
    exact hk
  have he_anti : Antitone (fun k ↦ e (k + 1)) := antitone_nat_of_succ_le fun k ↦ by
    linarith [he_desc k, mul_nonneg ha_pos.le (sq_nonneg (Δs (k + 3)))]
  have hσ_val : Tendsto (fun j ↦ e (σ j)) atTop (𝓝 c_star) :=
    (EReal.continuousOn_toReal.continuousAt ((isClosed_singleton.union
      isClosed_singleton).isOpen_compl.mem_nhds (by simp [hu_bot, hu_top]))).tendsto.comp hσ_F
  have hc_le : ∀ k : ℕ, c_star ≤ e (k + 1) := fun k ↦ by
    refine le_of_tendsto hσ_val ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with j hj
    have h1 : k + 1 ≤ σ j := hj.trans (hσ_mono.id_le j)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : σ j ≠ 0)
    rw [hm]; exact he_anti (by omega)
  let mσ : ℕ → ℕ := fun j ↦ σ (j + 1) - 1
  have hmσ_eq : ∀ j, mσ j + 1 = σ (j + 1) := fun j ↦ by
    have h := hσ_mono.id_le (j + 1); dsimp at h; dsimp [mσ]; omega
  have hmσ_top : Tendsto mσ atTop atTop := tendsto_atTop_atTop.2 fun N ↦
    ⟨N, fun j hj ↦ by have h := hσ_mono.id_le (j + 1); dsimp at h; dsimp [mσ]; omega⟩
  have he_lim1 : Tendsto (fun k ↦ e (k + 1)) atTop (𝓝 c_star) := by
    have hconv := tendsto_atTop_ciInf he_anti ⟨c_star, by rintro _ ⟨k, rfl⟩; exact hc_le k⟩
    have heq : (⨅ k, e (k + 1)) = c_star := tendsto_nhds_unique
      ((hconv.comp hmσ_top).congr fun j ↦ by dsimp; rw [hmσ_eq j])
      (hσ_val.comp (tendsto_add_atTop_nat 1))
    rwa [heq] at hconv
  have hΔ_nn : ∀ n, 0 ≤ Δs n := fun n ↦ by dsimp [Δs]; rw [stepNormDiff_def]; exact norm_nonneg _
  have hΔ_tendsto : Tendsto Δs atTop (𝓝 0) := by
    have hsum_sq : ∀ N : ℕ, ∑ k ∈ Finset.range N, a * Δs (k + 3) ^ 2 ≤ e 1 - c_star := fun N ↦ by
      have htel : ∑ k ∈ Finset.range N, (e (k + 1) - e (k + 2)) = e 1 - e (N + 1) := by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; ring
      exact (Finset.sum_le_sum fun k _ ↦ by linarith [he_desc k]).trans
        (htel.trans_le (by linarith [hc_le N]))
    have hsumm : Summable (fun k ↦ a * Δs (k + 3) ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ mul_nonneg ha_pos.le (sq_nonneg _)) hsum_sq
    have hsq0 : Tendsto (fun k ↦ Δs (k + 3) ^ 2) atTop (𝓝 0) := by
      simpa [inv_mul_cancel_left₀ ha_pos.ne'] using hsumm.tendsto_atTop_zero.const_mul a⁻¹
    have hsqrt := ((Real.continuous_sqrt.tendsto 0).comp hsq0).congr fun k ↦
      Real.sqrt_sq (hΔ_nn (k + 3))
    rw [Real.sqrt_zero] at hsqrt; rwa [tendsto_add_atTop_iff_nat 3] at hsqrt
  let zTilde : Z := threeStepFst uTilde
  have hu_diag : uTilde = threeStepMk zTilde zTilde zTilde := by
    have hfst := (continuous_threeStepFst.tendsto uTilde).comp hσ_lim
    have hsnd := (continuous_threeStepSnd.tendsto uTilde).comp hσ_lim
    have htrd := (continuous_threeStepTrd.tendsto uTilde).comp hσ_lim
    have h12 : ‖zTilde - threeStepSnd uTilde‖ = 0 := tendsto_nhds_unique
      ((hfst.sub hsnd).norm.congr fun _ ↦ rfl)
      (hΔ_tendsto.comp ((tendsto_add_atTop_nat 1).comp hσ_mono.tendsto_atTop))
    have h23 : ‖threeStepSnd uTilde - threeStepTrd uTilde‖ = 0 := tendsto_nhds_unique
      ((hsnd.sub htrd).norm.congr fun _ ↦ rfl) (hΔ_tendsto.comp hσ_mono.tendsto_atTop)
    have h2 : threeStepSnd uTilde = zTilde := (sub_eq_zero.1 (norm_eq_zero.1 h12)).symm
    have h3 : threeStepTrd uTilde = zTilde := h2 ▸ (sub_eq_zero.1 (norm_eq_zero.1 h23)).symm
    rw [← threeStepMk_eta uTilde, h2, h3]
  have hu_mσ : Tendsto (fun j ↦ u (mσ j + 1)) atTop (𝓝 uTilde) :=
    (hσ_lim.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by dsimp; rw [hmσ_eq j]
  have hcrit : uTilde ∈ criticalSet F := by
    choose w hw_mem hw_norm using hrel
    have h30 : Tendsto (fun j ↦ b * (Δs (mσ j + 2) + Δs (mσ j + 1) + Δs (mσ j))) atTop (𝓝 0) := by
      simpa using (((hΔ_tendsto.comp ((tendsto_add_atTop_nat 2).comp hmσ_top)).add
        (hΔ_tendsto.comp ((tendsto_add_atTop_nat 1).comp hmσ_top))).add
        (hΔ_tendsto.comp hmσ_top)).const_mul b
    have hw_zero : Tendsto (fun j ↦ w (mσ j)) atTop (𝓝 (0 : ThreeStepSpace Z)) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hw_norm (mσ j)) h30)
    exact mem_criticalSet_iff.2 (mem_innerLimitingSubdiff_of_seq_tendsto hu_bot
      (mem_effectiveDom_iff_ne_top.2 hu_top) (fun j ↦ hw_mem (mσ j)) hu_mσ
      (he_lim1.comp hmσ_top) hw_zero)
  have hsumm : Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖) := by
    have hconv_summ : Summable Δs → Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖) := fun h ↦
      ((summable_nat_add_iff 2).2 h).congr fun k ↦ stepNormDiff_add_two _ _ _ k
    by_cases hhit : ∃ k₀ : ℕ, e (k₀ + 1) = c_star
    · rcases hhit with ⟨k₀, hk₀⟩
      have hzero : ∀ k ≥ k₀, Δs (k + 3) = 0 := fun k hk ↦ by
        have h1 := le_antisymm ((he_anti (hk.trans (Nat.le_succ k))).trans_eq hk₀) (hc_le (k + 1))
        have h2 := le_antisymm ((he_anti hk).trans_eq hk₀) (hc_le k)
        exact sq_eq_zero_iff.1 (le_antisymm
          (nonpos_of_mul_nonpos_right (by linarith [he_desc k]) ha_pos) (sq_nonneg _))
      refine hconv_summ ((summable_nat_add_iff (k₀ + 3)).1 ?_)
      exact (summable_zero (α := ℝ) (β := ℕ)).congr fun j ↦
        (hzero (j + k₀) (Nat.le_add_left k₀ j)).symm
    · push Not at hhit
      have he_gt : ∀ k : ℕ, c_star < e (k + 1) := fun k ↦
        lt_of_le_of_ne (hc_le k) (Ne.symm (hhit k))
      obtain ⟨δ, hδ_pos, hball_U⟩ := Metric.mem_nhds_iff.1 hU
      let ψSeq : ℕ → ℝ := fun n ↦ ψ (e n - c_star)
      have hstep : ∀ m : ℕ, u (m + 1) ∈ Metric.ball uTilde δ → e (m + 1) < c_star + η →
          6 * Δs (m + 3) ≤ Δs (m + 2) + Δs (m + 1) + Δs m +
            (9 * b / a) * (ψSeq (m + 1) - ψSeq (m + 2)) := by
        intro m hm_ball hm_eta
        obtain ⟨w, hw_mem, hw_norm⟩ := hrel m
        have hξ := hkl_sub (u (m + 1)) (hball_U hm_ball) (hfin m).1 (hfin m).2
          ⟨he_gt m, hm_eta⟩ (innerSL ℝ w) hw_mem
        have hnorm_w : ‖innerSL ℝ w‖ = ‖w‖ :=
          (InnerProductSpace.toDual ℝ (ThreeStepSpace Z)).norm_map w
        rw [hnorm_w] at hξ
        have hderiv_pos := hψ.deriv_pos ⟨sub_pos.2 (he_gt m), by linarith⟩
        let D3 : ℝ := Δs (m + 2) + Δs (m + 1) + Δs m
        have hD3_nn : 0 ≤ D3 := add_nonneg (add_nonneg (hΔ_nn _) (hΔ_nn _)) (hΔ_nn _)
        have h1_le : 1 ≤ deriv ψ (e (m + 1) - c_star) * (b * D3) :=
          hξ.trans (mul_le_mul_of_nonneg_left hw_norm hderiv_pos.le)
        have htan : deriv ψ (e (m + 1) - c_star) * (e (m + 1) - e (m + 2)) ≤
            ψSeq (m + 1) - ψSeq (m + 2) := by
          simpa [ψSeq, sub_sub_sub_cancel_right] using hψ.mul_sub_le_sub
            (sub_nonneg.2 (hc_le (m + 1))) (sub_le_sub_right (he_anti (Nat.le_succ m)) c_star)
            (by linarith) (sub_pos.2 (he_gt m))
        have hΔψ_nn : 0 ≤ ψSeq (m + 1) - ψSeq (m + 2) :=
          (mul_nonneg hderiv_pos.le (sub_nonneg.2 (he_anti (Nat.le_succ m)))).trans htan
        have hmul : a * Δs (m + 3) ^ 2 ≤ b * D3 * (ψSeq (m + 1) - ψSeq (m + 2)) :=
          calc a * Δs (m + 3) ^ 2 = 1 * (a * Δs (m + 3) ^ 2) := (one_mul _).symm
            _ ≤ (deriv ψ (e (m + 1) - c_star) * (b * D3)) * (e (m + 1) - e (m + 2)) :=
                mul_le_mul h1_le (by linarith [he_desc m]) (mul_nonneg ha_pos.le (sq_nonneg _))
                  (mul_nonneg hderiv_pos.le (mul_nonneg hb_pos.le hD3_nn))
            _ = b * D3 * (deriv ψ (e (m + 1) - c_star) * (e (m + 1) - e (m + 2))) := by ring
            _ ≤ b * D3 * (ψSeq (m + 1) - ψSeq (m + 2)) :=
                mul_le_mul_of_nonneg_left htan (mul_nonneg hb_pos.le hD3_nn)
        have hquad : Δs (m + 3) ^ 2 ≤ ((3 * b / a) * (ψSeq (m + 1) - ψSeq (m + 2))) * (D3 / 3) := by
          rw [show ((3 * b / a) * (ψSeq (m + 1) - ψSeq (m + 2))) * (D3 / 3) =
            (b * D3 * (ψSeq (m + 1) - ψSeq (m + 2))) / a by ring]
          exact (le_div_iff₀' ha_pos).2 hmul
        have hsq : (2 * Δs (m + 3)) ^ 2 ≤
            (D3 / 3 + (3 * b / a) * (ψSeq (m + 1) - ψSeq (m + 2))) ^ 2 := by
          nlinarith [sq_nonneg (D3 / 3 - (3 * b / a) * (ψSeq (m + 1) - ψSeq (m + 2)))]
        have h2le : 2 * Δs (m + 3) ≤ D3 / 3 + (3 * b / a) * (ψSeq (m + 1) - ψSeq (m + 2)) :=
          nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
        have h93 : (9 * b / a) * (ψSeq (m + 1) - ψSeq (m + 2)) =
            3 * ((3 * b / a) * (ψSeq (m + 1) - ψSeq (m + 2))) := by ring
        dsimp only [D3] at h2le; linarith
      have hψ_mσ : Tendsto (fun j ↦ ψSeq (mσ j + 1)) atTop (𝓝 0) := by
        have hcont0 := (hψ.continuousOn 0 ⟨le_rfl, hψ.eta_pos⟩).tendsto
        rw [hψ.map_zero] at hcont0
        refine hcont0.comp (tendsto_nhdsWithin_iff.2
          ⟨by simpa [sub_self] using (he_lim1.comp hmσ_top).sub_const c_star, ?_⟩)
        filter_upwards [(he_lim1.comp hmσ_top).eventually
          (Iio_mem_nhds (lt_add_of_pos_right c_star hψ.eta_pos))] with j hj
        dsimp at hj; exact ⟨sub_nonneg.2 (hc_le (mσ j)), by linarith⟩
      let B : ℕ → ℝ := fun K₀ ↦ Δs (K₀ + 2) + (2 / 3 : ℝ) * Δs (K₀ + 1) +
        (1 / 3 : ℝ) * Δs K₀ + (3 * b / a) * ψSeq (K₀ + 1)
      have hB_mσ : Tendsto (fun j ↦ B (mσ j)) atTop (𝓝 0) := by
        simpa [B] using ((((hΔ_tendsto.comp ((tendsto_add_atTop_nat 2).comp hmσ_top)).add
          ((hΔ_tendsto.comp ((tendsto_add_atTop_nat 1).comp hmσ_top)).const_mul (2 / 3 : ℝ))).add
          ((hΔ_tendsto.comp hmσ_top).const_mul (1 / 3 : ℝ))).add (hψ_mσ.const_mul (3 * b / a)))
      have hdist_mσ : Tendsto (fun j ↦ dist (u (mσ j + 1)) uTilde) atTop (𝓝 0) := by
        simpa [dist_self] using hu_mσ.dist (tendsto_const_nhds (x := uTilde))
      have hev1 := (he_lim1.comp hmσ_top).eventually
        (Iio_mem_nhds (lt_add_of_pos_right c_star hψ.eta_pos))
      have hev2 := hdist_mσ.eventually (Iio_mem_nhds hδ_pos)
      have h20 : Tendsto (fun j ↦ 2 * (B (mσ j) + dist (u (mσ j + 1)) uTilde)) atTop (𝓝 0) := by
        simpa using (hB_mσ.add hdist_mσ).const_mul 2
      have hev3 := h20.eventually (Iio_mem_nhds hδ_pos)
      obtain ⟨J, he_K, hdist_K, h2_K⟩ := (hev1.and (hev2.and hev3)).exists
      dsimp at he_K
      let K₀ := mσ J
      let S : ℕ → ℝ := fun N ↦ ∑ j ∈ Finset.range N, Δs (K₀ + 3 + j)
      have hB_nn : 0 ≤ B K₀ := by
        have hψK_nn := hψ.nonneg ⟨sub_nonneg.2 (hc_le K₀), by linarith⟩
        have hba : 0 ≤ 3 * b / a := by positivity
        dsimp [B]; nlinarith [hΔ_nn (K₀ + 2), hΔ_nn (K₀ + 1), hΔ_nn K₀]
      have hsum_bound : ∀ N : ℕ, (∀ j ≤ N, u (K₀ + 1 + j) ∈ Metric.ball uTilde δ) →
          S (N + 1) ≤ B K₀ := fun N hballN ↦ by
        let M := N + 1
        have h6 : 6 * S M ≤ (∑ j ∈ Finset.range M, Δs (K₀ + 2 + j)) +
            (∑ j ∈ Finset.range M, Δs (K₀ + 1 + j)) + (∑ j ∈ Finset.range M, Δs (K₀ + j)) +
            (9 * b / a) * ∑ j ∈ Finset.range M, (ψSeq (K₀ + 1 + j) - ψSeq (K₀ + 2 + j)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjN : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have he_j : e ((K₀ + j) + 1) < c_star + η :=
            (he_anti (Nat.le_add_right K₀ j)).trans_lt he_K
          have hball_j : u ((K₀ + j) + 1) ∈ Metric.ball uTilde δ := by
            convert hballN j hjN using 2; omega
          have hst := hstep (K₀ + j) hball_j he_j
          rwa [show (K₀ + j) + 3 = K₀ + 3 + j by omega, show (K₀ + j) + 2 = K₀ + 2 + j by omega,
            show (K₀ + j) + 1 = K₀ + 1 + j by omega] at hst
        have htel_ψ : ∑ j ∈ Finset.range M, (ψSeq (K₀ + 1 + j) - ψSeq (K₀ + 2 + j)) =
            ψSeq (K₀ + 1) - ψSeq (K₀ + 1 + M) := by
          induction M with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih, show K₀ + 2 + m = K₀ + 1 + (m + 1) by omega]; ring
        have hs2 := sum_range_shift_le hΔ_nn (K₀ + 2) M
        have hs1 := sum_range_shift_le hΔ_nn (K₀ + 1) M
        have hs0 := sum_range_shift_le hΔ_nn K₀ M
        rw [show K₀ + 2 + 1 = K₀ + 3 by omega] at hs2
        rw [show K₀ + 1 + 1 = K₀ + 2 by omega] at hs1
        have hψM_nn : 0 ≤ ψSeq (K₀ + 1 + M) := by
          rw [show K₀ + 1 + M = K₀ + M + 1 by omega]
          exact hψ.nonneg ⟨sub_nonneg.2 (hc_le (K₀ + M)),
            by linarith [he_anti (Nat.le_add_right K₀ M)]⟩
        have h9eq : (9 * b / a) * (ψSeq (K₀ + 1) - ψSeq (K₀ + 1 + M)) =
            3 * ((3 * b / a) * ψSeq (K₀ + 1)) - (9 * b / a) * ψSeq (K₀ + 1 + M) := by ring
        have h9nn : 0 ≤ (9 * b / a) * ψSeq (K₀ + 1 + M) := mul_nonneg (by positivity) hψM_nn
        rw [htel_ψ, h9eq] at h6
        dsimp only [B, S, M] at hs2 h6 ⊢; linarith
      have hind : ∀ N : ℕ, (∀ j ≤ N, u (K₀ + 1 + j) ∈ Metric.ball uTilde δ) ∧ S N ≤ B K₀ := by
        intro N; induction N with
        | zero =>
          refine ⟨fun j hj ↦ ?_, by simpa [S] using hB_nn⟩
          rcases Nat.le_zero.1 hj with rfl; simpa [Metric.mem_ball] using hdist_K
        | succ N ih =>
          have hSN1 := hsum_bound N ih.1
          refine ⟨fun j hj ↦ ?_, hSN1⟩
          rcases Nat.of_le_succ hj with hjN | rfl
          · exact ih.1 j hjN
          · rw [Metric.mem_ball]
            have hcoord := dist_twoStepTripleSeq_add_le z_neg2 z_neg1 z zTilde K₀ (N + 1)
            rw [← hu_diag] at hcoord; linarith
      refine hconv_summ ((summable_nat_add_iff (K₀ + 3)).1 ?_)
      exact summable_of_sum_range_le (fun _ ↦ hΔ_nn _) fun N ↦ by
        convert (hind N).2 using 1
        exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
  obtain ⟨zLim, hzLim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (hsumm.congr fun k ↦ by rw [dist_comm (z k) (z (k + 1)), dist_eq_norm]))
  have hz_eq : zLim = zTilde := tendsto_nhds_unique (hzLim.comp hσ_mono.tendsto_atTop)
    (((continuous_threeStepFst.tendsto uTilde).comp hσ_lim).congr fun j ↦
      threeStepFst_twoStepTripleSeq _ _ _ (σ j))
  rw [hz_eq] at hzLim; exact ⟨⟨zTilde, hu_diag⟩, hsumm, hzLim, hcrit⟩

/-- Abstract finite-length global convergence theorem for two-step inertial methods under
`HasKLPropertyAt F uTilde`. -/
theorem summable_and_tendsto_of_twoStepKL {F : ThreeStepSpace Z → EReal} {a b : ℝ}
    {z_neg2 z_neg1 : Z} {z : ℕ → Z} {uTilde : ThreeStepSpace Z}
    (hH1 : SatisfiesH1 F a z_neg2 z_neg1 z) (hH2 : SatisfiesH2 F b z_neg2 z_neg1 z)
    (hH3 : SatisfiesH3 F uTilde z_neg2 z_neg1 z) (hKL : HasKLPropertyAt F uTilde) :
    (∃ zTilde : Z, uTilde = threeStepMk zTilde zTilde zTilde) ∧
      Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖) ∧
      Tendsto z atTop (𝓝 (threeStepFst uTilde)) ∧ uTilde ∈ criticalSet F :=
  summable_and_tendsto_of_twoStepSubdiffKL hH1 hH2 hH3
    (hasKLPropertyAt_iff_hasLocalSubdiffKLAt.1 hKL)

/-- Global `IsKLFunction` corollary of `summable_and_tendsto_of_twoStepKL`. -/
theorem summable_and_tendsto_of_isKLFunction {F : ThreeStepSpace Z → EReal} {a b : ℝ}
    {z_neg2 z_neg1 : Z} {z : ℕ → Z} {uTilde : ThreeStepSpace Z}
    (hF : IsKLFunction F) (hH1 : SatisfiesH1 F a z_neg2 z_neg1 z)
    (hH2 : SatisfiesH2 F b z_neg2 z_neg1 z) (hH3 : SatisfiesH3 F uTilde z_neg2 z_neg1 z) :
    (∃ zTilde : Z, uTilde = threeStepMk zTilde zTilde zTilde) ∧
      Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖) ∧
      Tendsto z atTop (𝓝 (threeStepFst uTilde)) ∧ uTilde ∈ criticalSet F := by
  let u := twoStepTripleSeq z_neg2 z_neg1 z
  rcases satisfiesH1_iff.1 hH1 with ⟨ha_pos, hdesc⟩
  obtain ⟨w₁, hw₁, _⟩ := (satisfiesH2_iff.1 hH2).2 0
  have hu1_top : F (u 1) < ⊤ :=
    lt_top_iff_ne_top.2 (VariationalAnalysis.ne_top_of_mem_limitingSubdiff hw₁)
  have hanti : ∀ k : ℕ, F (u (k + 1)) ≤ F (u 1) := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hnn : (0 : EReal) ≤ ((a * ‖z (k + 2) - z (k + 1)‖ ^ 2 : ℝ) : EReal) :=
        EReal.coe_nonneg.2 (mul_nonneg ha_pos.le (sq_nonneg _))
      exact (le_add_of_nonneg_right hnn).trans ((hdesc (k + 1)).trans ih)
  rcases satisfiesH3_iff.1 hH3 with ⟨σ, hσ, _, hσ_F⟩
  have hu_dom : uTilde ∈ effectiveDom F := by
    rw [mem_effectiveDom_iff]
    refine (le_of_tendsto hσ_F ?_).trans_lt hu1_top
    filter_upwards [eventually_ge_atTop 1] with j hj
    have h1 : 1 ≤ σ j := hj.trans (hσ.id_le j)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : σ j ≠ 0)
    rw [hk]; exact hanti k
  exact summable_and_tendsto_of_twoStepKL hH1 hH2 hH3 ((isKLFunction_iff.1 hF).2.2 uTilde hu_dom)
end TwoStepKL
end Papers.arxiv_2306_07614
end
end
