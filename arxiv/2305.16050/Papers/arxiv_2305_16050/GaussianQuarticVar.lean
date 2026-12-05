module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v1), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.Phi4Integral
public import Papers.arxiv_2305_16050.GaussianModel
public import Papers.arxiv_2305_16050.GaussianWick

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Gaussian Variance of the Quartic Interaction and Two-Vertex Vacuum Diagrams

Exact Gaussian variance `⟨Φ₄²⟩₀ - ⟨Φ₄⟩₀²` both at zero source (`V₁ = 0`) and for general source
`z = (V₁, V₂) ∈ posDefNegDomain p`, together with explicit Isserlis–Wick contraction of the
quadratic-in-`μ` coefficient tensor `quarticVarDeg2Coeff` and the 8 two-vertex Feynman diagrams
with exact symmetry factors `(1/72, 1/16, 1/12, 1/12, 1/8, 1/8, 1/16, 1/48)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.phi4Expect_quartic_sq_sub_sq_gaussian_zero`: centered (`V₁ = 0`)
  Gaussian variance of `phi4Quartic V₄`.
* `Papers.arxiv_2305_16050.quarticVarDeg2Coeff`,
  `Papers.arxiv_2305_16050.quarticVarDeg2Coeff_eq`: degree-2 variance coefficient tensor and its
  explicit `G₀`-diagram expansion (`1/4` double-tadpole + `1/4` bubble-tadpole + `1/6` sunset).
* `Papers.arxiv_2305_16050.phi4Expect_quartic_var_decomp`,
  `Papers.arxiv_2305_16050.halfVar_phi4Quartic_gaussian`: full degree-by-degree variance
  decomposition and all 8 two-vertex diagrams of Fig. 1 (`1/12` corrected on the 4-leg tadpole).

## Source correspondence

Formalizes the second-order `O(V₄²)` vacuum diagrams of Fig. 1 (`fig:DiagramsForW`) and
supports Fig. 9 (`fig:w-order-2`) and Fig. 12 (`fig:g4-second-order`) in
`Paper.tex` (arXiv:2305.16050v1).

## Formalization Notes

Establishes the Case-1 combinatorial correction `1/16 → 1/12` on the 4-leg tadpole diagram of
Fig. 1 (`DiagramsForW.pdf`, row 2, 1st diagram); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2305_16050

/-! ### 1. Six- and Eight-Index Contraction Algebra -/

section EightIndexContractions

variable {p : ℕ}

private lemma sum2_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, f a b) = ∑ b : β, ∑ a : α, f a b :=
  Finset.sum_comm

private lemma sum3_pull3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  have h1 : (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c :=
    Finset.sum_congr rfl fun a _ ↦ sum2_swap (f a)
  exact h1.trans (sum2_swap fun a c ↦ ∑ b : β, f a b c)

private lemma sum4_swap22 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  have h1 : (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ a : α, ∑ b : β, ∑ d : δ, f a b c d :=
    sum3_pull3 fun a b c ↦ ∑ d : δ, f a b c d
  refine h1.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
  exact sum3_pull3 fun a b d ↦ f a b c d

private lemma integrable_mul6_exp_zero {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (c : ℝ) (a b c' d e f : Fin p) :
    Integrable (fun x : FieldSpace p ↦
      (c * (x a * x b * x c' * x d * x e * x f)) * Real.exp (phi4Action 0 V₂ 0 x)) volume :=
  (integrable_coord_prod_mul_exp_zero hV₂ Finset.univ ![a, b, c', d, e, f] c).congr
    (Filter.Eventually.of_forall fun x ↦ by simp [Fin.prod_univ_six, mul_assoc])

private lemma integrable_mul8_exp_zero {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (c : ℝ)
    (a b c' d e f g h : Fin p) :
    Integrable (fun x : FieldSpace p ↦
      (c * (x a * x b * x c' * x d * x e * x f * x g * x h)) *
        Real.exp (phi4Action 0 V₂ 0 x)) volume :=
  (integrable_coord_prod_mul_exp_zero hV₂ Finset.univ ![a, b, c', d, e, f, g, h] c).congr
    (Filter.Eventually.of_forall fun x ↦ by simp [Fin.prod_univ_eight, mul_assoc])

private lemma phi4Expect_sum3 {V₂ : SymMat p}
    (f : Fin p → Fin p → Fin p → FieldSpace p → ℝ)
    (hf : ∀ b c d, Integrable (fun x ↦ f b c d x * Real.exp (phi4Action 0 V₂ 0 x)) volume) :
    phi4Expect 0 (0, V₂) (fun x ↦ ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, f b c d x) =
      ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, phi4Expect 0 (0, V₂) (f b c d) := by
  rw [phi4Expect_sum Finset.univ 0 (0, V₂) _ fun b _ ↦
    integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun c _ ↦
      integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun d _ ↦ hf b c d]
  exact Finset.sum_congr rfl fun b _ ↦ phi4Expect_sum2 Finset.univ Finset.univ (f b)
    fun c _ d _ ↦ hf b c d

private def sum8V (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) : ℝ :=
  sum4V V₄ fun a b c d ↦ sum4V V₄ fun e f g h ↦ φ a b c d e f g h

private lemma sum8V_eq (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum8V V₄ φ =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ a b c d * V₄ e f g h * φ a b c d e f g h := by
  simp only [sum8V, sum4V_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum8V_congr {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    {φ ψ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ}
    (h : ∀ a b c d e f g h', φ a b c d e f g h' = ψ a b c d e f g h') :
    sum8V V₄ φ = sum8V V₄ ψ :=
  sum4V_congr fun a b c d ↦ sum4V_congr fun e f g h' ↦ h a b c d e f g h'

private lemma sum8V_add (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (φ ψ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum8V V₄ (fun a b c d e f g h ↦ φ a b c d e f g h + ψ a b c d e f g h) =
      sum8V V₄ φ + sum8V V₄ ψ := by
  simp only [sum8V, sum4V_def, mul_add, Finset.sum_add_distrib]

private lemma sum4V_mul_sum4V (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (f g : Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum4V V₄ f * sum4V V₄ g = sum8V V₄ (fun a b c d e f' g' h ↦ f a b c d * g e f' g' h) := by
  simp only [sum8V, sum4V_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f' _ ↦
    Finset.sum_congr rfl fun g' _ ↦ Finset.sum_congr rfl fun h _ ↦ by ring

private lemma phi4Expect_sum8V {V₂ : SymMat p} (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → FieldSpace p → ℝ)
    (hf : ∀ a b c d e f g h, Integrable (fun x ↦
      (V₄ a b c d * V₄ e f g h * φ a b c d e f g h x) *
        Real.exp (phi4Action 0 V₂ 0 x)) volume) :
    phi4Expect 0 (0, V₂) (fun x ↦ sum8V V₄ (fun a b c d e f g h ↦ φ a b c d e f g h x)) =
      sum8V V₄ (fun a b c d e f g h ↦ phi4Expect 0 (0, V₂) (φ a b c d e f g h)) := by
  have hi4 (a b c d : Fin p) : Integrable (fun x : FieldSpace p ↦
      (V₄ a b c d * sum4V V₄ (fun e f g h ↦ φ a b c d e f g h x)) *
        Real.exp (phi4Action 0 V₂ 0 x)) volume := by
    by_cases h0 : V₄ a b c d = 0
    · simp only [h0, zero_mul]; exact integrable_zero _ _ _
    · have hinner : Integrable (fun x : FieldSpace p ↦
          sum4V V₄ (fun e f g h ↦ φ a b c d e f g h x) *
            Real.exp (phi4Action 0 V₂ 0 x)) volume :=
        integrable_sum4V V₄ (φ a b c d) fun e f g h ↦
          ((hf a b c d e f g h).const_mul (V₄ a b c d)⁻¹).congr
            (Filter.Eventually.of_forall fun x ↦ by
              dsimp only; rw [← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h0, one_mul])
      exact (hinner.const_mul (V₄ a b c d)).congr
        (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [show (fun x : FieldSpace p ↦ sum8V V₄ (fun a b c d e f g h ↦ φ a b c d e f g h x)) =
      fun x ↦ sum4V V₄ (fun a b c d ↦ sum4V V₄ (fun e f g h ↦ φ a b c d e f g h x)) from rfl,
    phi4Expect_sum4V V₄ _ hi4]
  simp only [sum8V]
  rw [sum4V_def V₄ (fun a b c d ↦ phi4Expect 0 (0, V₂) (fun x ↦
      sum4V V₄ (fun e f g h ↦ φ a b c d e f g h x))),
    sum4V_def V₄ (fun a b c d ↦ sum4V V₄ (fun e f g h ↦ phi4Expect 0 (0, V₂) (φ a b c d e f g h)))]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases h0 : V₄ a b c d = 0
  · simp [h0]
  · congr 1
    exact phi4Expect_sum4V V₄ (φ a b c d) fun e f g h ↦
      ((hf a b c d e f g h).const_mul (V₄ a b c d)⁻¹).congr
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h0, one_mul])

private lemma sum8V_swap01 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum8V V₄ (fun a b c d e f g h ↦ φ b a c d e f g h) = sum8V V₄ φ := sum4V_swap01 hV₄ _

private lemma sum8V_swap12 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum8V V₄ (fun a b c d e f g h ↦ φ a c b d e f g h) = sum8V V₄ φ := sum4V_swap12 hV₄ _

private lemma sum8V_swap23 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum8V V₄ (fun a b c d e f g h ↦ φ a b d c e f g h) = sum8V V₄ φ := sum4V_swap23 hV₄ _

private lemma sum8V_swap_pairs {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum8V V₄ (fun a b c d e f g h ↦ φ c d a b e f g h) = sum8V V₄ φ := sum4V_swap_pairs hV₄ _

private lemma sum8V_swap45 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum8V V₄ (fun a b c d e f g h ↦ φ a b c d f e g h) = sum8V V₄ φ :=
  sum4V_congr fun _ _ _ _ ↦ sum4V_swap01 hV₄ _

private lemma sum8V_swap56 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum8V V₄ (fun a b c d e f g h ↦ φ a b c d e g f h) = sum8V V₄ φ :=
  sum4V_congr fun _ _ _ _ ↦ sum4V_swap12 hV₄ _

private lemma sum8V_swap67 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum8V V₄ (fun a b c d e f g h ↦ φ a b c d e f h g) = sum8V V₄ φ :=
  sum4V_congr fun _ _ _ _ ↦ sum4V_swap23 hV₄ _

private def e6 (V₂ : SymMat p) (a b c d e f : Fin p) : ℝ :=
  phi4Expect 0 (0, V₂) (fun x ↦ x a * x b * x c * x d * x e * x f)

private def e8 (V₂ : SymMat p) (a b c d e f g h : Fin p) : ℝ :=
  phi4Expect 0 (0, V₂) (fun x ↦ x a * x b * x c * x d * x e * x f * x g * x h)

private lemma sum8V_e4_last3 {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (F : Fin p → Fin p → Fin p → Fin p → Fin p → ℝ)
    (u : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p) :
    sum8V V₄ (fun a b c d e f g h ↦ F a b c d e * e4 V₂ (u a b c d e) f g h) =
      3 * sum8V V₄ (fun a b c d e f g h ↦
        F a b c d e * invG V₂ (u a b c d e) f * invG V₂ g h) := by
  have ha : sum8V V₄ (fun a b c d e f g h ↦ F a b c d e * e4 V₂ (u a b c d e) f g h) =
      sum8V V₄ (fun a b c d e f g h ↦
        F a b c d e * invG V₂ (u a b c d e) f * invG V₂ g h +
        (F a b c d e * invG V₂ (u a b c d e) g * invG V₂ f h +
         F a b c d e * invG V₂ (u a b c d e) h * invG V₂ f g)) :=
    sum8V_congr fun a b c d e f g h ↦ by
      simp only [e4_def, invG_def, phi4Expect_gaussian_zero_mul_four hV₂ (u a b c d e) f g h]
      ring
  have t56 := sum8V_swap56 hV₄ (fun a b c d e f g h ↦
    F a b c d e * invG V₂ (u a b c d e) f * invG V₂ g h)
  have t57 := (sum8V_swap67 hV₄ (fun a b c d e f g h ↦
    F a b c d e * invG V₂ (u a b c d e) g * invG V₂ f h)).trans t56
  rw [ha, sum8V_add, sum8V_add, t56, t57]; ring

private lemma sum8V_E8_eq {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄) :
    sum8V V₄ (e8 V₂) =
      3 * sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a b * e6 V₂ c d e f g h) +
        4 * sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a e * e6 V₂ b c d f g h) := by
  have h1 : sum8V V₄ (e8 V₂) = sum8V V₄ (fun a b c d e f g h ↦
      (invG V₂ a b * e6 V₂ c d e f g h + invG V₂ a c * e6 V₂ b d e f g h +
        invG V₂ a d * e6 V₂ b c e f g h) +
      ((invG V₂ a e * e6 V₂ b c d f g h + invG V₂ a f * e6 V₂ b c d e g h) +
        (invG V₂ a g * e6 V₂ b c d e f h + invG V₂ a h * e6 V₂ b c d e f g))) :=
    sum8V_congr fun a b c d e f g h ↦ by
      simp only [e8, e6, invG_def, phi4Expect_gaussian_zero_mul_eight hV₂ a b c d e f g h]; ring
  have sac := sum8V_swap12 hV₄ (fun a b c d e f g h ↦ invG V₂ a b * e6 V₂ c d e f g h)
  have sad := (sum8V_swap23 hV₄ (fun a b c d e f g h ↦ invG V₂ a c * e6 V₂ b d e f g h)).trans sac
  have saf := sum8V_swap45 hV₄ (fun a b c d e f g h ↦ invG V₂ a e * e6 V₂ b c d f g h)
  have sag := (sum8V_swap56 hV₄ (fun a b c d e f g h ↦ invG V₂ a f * e6 V₂ b c d e g h)).trans saf
  have sah := (sum8V_swap67 hV₄ (fun a b c d e f g h ↦ invG V₂ a g * e6 V₂ b c d e f h)).trans sag
  rw [h1]; simp only [sum8V_add]
  rw [sac, sad, saf, sag, sah]; ring

private lemma sum8V_G_E6_ab {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄) :
    sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a b * e6 V₂ c d e f g h) =
      3 * sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a b * invG V₂ c d * invG V₂ e f * invG V₂ g h) +
        12 * sum8V V₄ (fun a b c d e f g h ↦
          invG V₂ a b * invG V₂ c e * invG V₂ d f * invG V₂ g h) := by
  have h1 : sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a b * e6 V₂ c d e f g h) =
      sum8V V₄ (fun a b c d e f g h ↦
        invG V₂ a b * invG V₂ c d * e4 V₂ e f g h +
        (invG V₂ a b * invG V₂ c e * e4 V₂ d f g h + invG V₂ a b * invG V₂ c f * e4 V₂ d e g h +
         invG V₂ a b * invG V₂ c g * e4 V₂ d e f h + invG V₂ a b * invG V₂ c h * e4 V₂ d e f g)) :=
    sum8V_congr fun a b c d e f g h ↦ by
      simp only [e6, e4_def, invG_def, phi4Expect_gaussian_zero_mul_six hV₂ c d e f g h]; ring
  have t45 := sum8V_swap45 hV₄ (fun a b c d e f g h ↦ invG V₂ a b * invG V₂ c e * e4 V₂ d f g h)
  have t46 :=
    (sum8V_swap56 hV₄ (fun a b c d e f g h ↦ invG V₂ a b * invG V₂ c f * e4 V₂ d e g h)).trans t45
  have t47 :=
    (sum8V_swap67 hV₄ (fun a b c d e f g h ↦ invG V₂ a b * invG V₂ c g * e4 V₂ d e f h)).trans t46
  have hB0 := sum8V_e4_last3 hV₂ hV₄ (fun a b c d _ ↦ invG V₂ a b * invG V₂ c d)
    (fun _ _ _ _ e ↦ e)
  have hB3 := sum8V_e4_last3 hV₂ hV₄ (fun a b c _ e ↦ invG V₂ a b * invG V₂ c e)
    (fun _ _ _ d _ ↦ d)
  rw [h1]; simp only [sum8V_add]
  rw [t45, t46, t47, hB0, hB3]; ring

private lemma sum8V_G_E6_ae {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄) :
    sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a e * e6 V₂ b c d f g h) =
      9 * sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a b * invG V₂ c e * invG V₂ d f * invG V₂ g h) +
        6 * sum8V V₄ (fun a b c d e f g h ↦
          invG V₂ a e * invG V₂ b f * invG V₂ c g * invG V₂ d h) := by
  have h1 : sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a e * e6 V₂ b c d f g h) =
      sum8V V₄ (fun a b c d e f g h ↦
        (invG V₂ a e * invG V₂ b c * e4 V₂ d f g h + invG V₂ a e * invG V₂ b d * e4 V₂ c f g h) +
        (invG V₂ a e * invG V₂ b f * e4 V₂ c d g h + invG V₂ a e * invG V₂ b g * e4 V₂ c d f h +
         invG V₂ a e * invG V₂ b h * e4 V₂ c d f g)) :=
    sum8V_congr fun a b c d e f g h ↦ by
      simp only [e6, e4_def, invG_def, phi4Expect_gaussian_zero_mul_six hV₂ b c d f g h]; ring
  have s23 := sum8V_swap23 hV₄ (fun a b c d e f g h ↦ invG V₂ a e * invG V₂ b c * e4 V₂ d f g h)
  have s56 := sum8V_swap56 hV₄ (fun a b c d e f g h ↦ invG V₂ a e * invG V₂ b f * e4 V₂ c d g h)
  have s57 :=
    (sum8V_swap67 hV₄ (fun a b c d e f g h ↦ invG V₂ a e * invG V₂ b g * e4 V₂ c d f h)).trans s56
  have hB3_1 : sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a e * invG V₂ b c * e4 V₂ d f g h) =
      3 * sum8V V₄ (fun a b c d e f g h ↦
        invG V₂ a b * invG V₂ c e * invG V₂ d f * invG V₂ g h) := by
    rw [sum8V_e4_last3 hV₂ hV₄ (fun a b c _ e ↦ invG V₂ a e * invG V₂ b c) (fun _ _ _ d _ ↦ d)]
    have h01 := sum8V_swap01 hV₄ (fun a b c d e f g h ↦
      invG V₂ a e * invG V₂ b c * invG V₂ d f * invG V₂ g h)
    have h12 := sum8V_swap12 hV₄ (fun a b c d e f g h ↦
      invG V₂ a b * invG V₂ c e * invG V₂ d f * invG V₂ g h)
    have hperm : sum8V V₄ (fun a b c d e f g h ↦
        invG V₂ a e * invG V₂ b c * invG V₂ d f * invG V₂ g h) =
        sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a b * invG V₂ c e * invG V₂ d f * invG V₂ g h) :=
      h01.symm.trans ((sum8V_congr fun _ _ _ _ _ _ _ _ ↦ by ring).trans h12)
    rw [hperm]
  have hB3_W4 : sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a e * invG V₂ b f * e4 V₂ c d g h) =
      sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a b * invG V₂ c e * invG V₂ d f * invG V₂ g h) +
        2 * sum8V V₄ (fun a b c d e f g h ↦
          invG V₂ a e * invG V₂ b f * invG V₂ c g * invG V₂ d h) := by
    have ha : sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a e * invG V₂ b f * e4 V₂ c d g h) =
        sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a e * invG V₂ b f * invG V₂ c d * invG V₂ g h +
          (invG V₂ a e * invG V₂ b f * invG V₂ c g * invG V₂ d h +
           invG V₂ a e * invG V₂ b f * invG V₂ c h * invG V₂ d g)) :=
      sum8V_congr fun a b c d e f g h ↦ by
        simp only [e4_def, invG_def, phi4Expect_gaussian_zero_mul_four hV₂ c d g h]; ring
    have hp1 : sum8V V₄ (fun a b c d e f g h ↦
          invG V₂ a e * invG V₂ b f * invG V₂ c d * invG V₂ g h) =
        sum8V V₄ (fun a b c d e f g h ↦ invG V₂ a b * invG V₂ c e * invG V₂ d f * invG V₂ g h) :=
      (sum8V_congr fun _ _ _ _ _ _ _ _ ↦ by ring).trans (sum8V_swap_pairs hV₄ _)
    have hp2 := sum8V_swap67 hV₄ (fun a b c d e f g h ↦
      invG V₂ a e * invG V₂ b f * invG V₂ c g * invG V₂ d h)
    rw [ha, sum8V_add, sum8V_add, hp1, hp2]; ring
  rw [h1]; simp only [sum8V_add]
  rw [s23, s56, s57, hB3_1, hB3_W4]; ring

private lemma sum8V_b3_eq_explicit (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (hV₄ : IsSymm4Tensor V₄) (G₀ : Matrix (Fin p) (Fin p) ℝ) :
    sum8V V₄ (fun a b c d e f g h ↦ G₀ a b * G₀ c e * G₀ d f * G₀ g h) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ a b e f * G₀ e f * G₀ a c * G₀ b d * V₄ c d g h * G₀ g h := by
  rw [← sum8V_swap_pairs hV₄ (fun a b c d e f g h ↦ G₀ a b * G₀ c e * G₀ d f * G₀ g h), sum8V_eq]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sum4_swap22 (fun c d e f ↦ ∑ g : Fin p, ∑ h : Fin p,
    V₄ a b c d * V₄ e f g h * (G₀ c d * G₀ a e * G₀ b f * G₀ g h))]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma coeff_8_zero (T1 T2 T3 : ℝ) :
    (1 / 576 : ℝ) * (3 * (3 * T1 + 12 * T2) + 4 * (9 * T2 + 6 * T3)) - (1 / 64 : ℝ) * T1 =
      (1 / 8 : ℝ) * T2 + (1 / 24 : ℝ) * T3 := by ring

/-- Centered (`V₁ = 0`) Gaussian variance of `phi4Quartic V₄`: exact triple-bubble (`1/8`) plus
watermelon (`1/24`) vacuum diagrams (`Fig. 1` row 3). -/
theorem phi4Expect_quartic_sq_sub_sq_gaussian_zero {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    phi4Expect 0 (0, V₂) (fun x ↦ phi4Quartic V₄ x ^ 2) -
        (phi4Expect 0 (0, V₂) (phi4Quartic V₄)) ^ 2 =
      (1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b e f * G₀ e f * G₀ a c * G₀ b d * V₄ c d g h * G₀ g h +
        (1 / 24 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * G₀ a e * G₀ b f * G₀ c g * G₀ d h * V₄ e f g h := by
  intro G₀
  have hsq : (fun x : FieldSpace p ↦ phi4Quartic V₄ x ^ 2) =
      fun x ↦ (1 / 576 : ℝ) * sum8V V₄ (fun a b c d e f g h ↦
        x a * x b * x c * x d * x e * x f * x g * x h) := by
    ext x; rw [sq, phi4Quartic_def]
    have hL := sum4V_mul_sum4V V₄ (fun a b c d ↦ x a * x b * x c * x d)
      (fun e f g h ↦ x e * x f * x g * x h)
    have hL' : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d * x a * x b * x c * x d) *
        (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ e f g h * x e * x f * x g * x h) =
        sum8V V₄ (fun a b c d e f g h ↦ x a * x b * x c * x d * x e * x f * x g * x h) := by
      simp only [sum4V_def, mul_assoc] at hL ⊢
      exact hL.trans (sum8V_congr fun _ _ _ _ _ _ _ _ ↦ by ring)
    calc ((1 / 24 : ℝ) * _) * ((1 / 24 : ℝ) * _) = (1 / 576 : ℝ) * (_ * _) := by ring
      _ = _ := by rw [hL']
  have hint : ∀ a b c d e f g h, Integrable (fun x : FieldSpace p ↦
      (V₄ a b c d * V₄ e f g h * (x a * x b * x c * x d * x e * x f * x g * x h)) *
        Real.exp (phi4Action 0 V₂ 0 x)) volume := fun a b c d e f g h ↦
    integrable_mul8_exp_zero hV₂ (V₄ a b c d * V₄ e f g h) a b c d e f g h
  have hmean : (phi4Expect 0 (0, V₂) (phi4Quartic V₄)) ^ 2 =
      (1 / 64 : ℝ) * sum8V V₄ (fun a b c d e f g h ↦
        invG V₂ a b * invG V₂ c d * invG V₂ e f * invG V₂ g h) := by
    rw [phi4Expect_quartic_zero hV₂ hV₄, sq,
      show ((1 / 8 : ℝ) * sum4V V₄ (fun a b c d ↦ invG V₂ a b * invG V₂ c d)) *
          ((1 / 8 : ℝ) * sum4V V₄ (fun a b c d ↦ invG V₂ a b * invG V₂ c d)) =
        (1 / 64 : ℝ) * (sum4V V₄ (fun a b c d ↦ invG V₂ a b * invG V₂ c d) *
          sum4V V₄ (fun e f g h ↦ invG V₂ e f * invG V₂ g h)) by ring,
      sum4V_mul_sum4V]
    congr 1; exact sum8V_congr fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hsq, phi4Expect_const_mul, phi4Expect_sum8V V₄ _ hint]
  have he8 : sum8V V₄ (fun a b c d e f g h ↦
      phi4Expect 0 (0, V₂) (fun x ↦ x a * x b * x c * x d * x e * x f * x g * x h)) =
      sum8V V₄ (e8 V₂) :=
    sum8V_congr fun _ _ _ _ _ _ _ _ ↦ rfl
  rw [he8, sum8V_E8_eq hV₂ hV₄, sum8V_G_E6_ab hV₂ hV₄, sum8V_G_E6_ae hV₂ hV₄, hmean, coeff_8_zero,
    sum8V_b3_eq_explicit V₄ hV₄ (invG V₂), sum8V_eq]
  refine congrArg₂ (· + ·) (congrArg ((1 / 8 : ℝ) * ·) ?_) (congrArg ((1 / 24 : ℝ) * ·) ?_)
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [invG_def, G₀]
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [invG_def, G₀]; ring

end EightIndexContractions

/-! ### 2. Quadratic-in-`μ` Variance Coefficient and Full Degree Decomposition -/

section QuarticVarDecomp

variable {p : ℕ}

/-- Quadratic-in-`μ` coefficient tensor in the shifted Gaussian variance of `phi4Quartic V₄`. -/
def quarticVarDeg2Coeff (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (V₂ : SymMat p)
    (a e : Fin p) : ℝ :=
  (1 / 36 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
      ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ a b c d * V₄ e f g h *
          phi4Expect 0 (0, V₂) (fun ξ ↦ ξ b * ξ c * ξ d * ξ f * ξ g * ξ h) +
    (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p,
      V₄ a e c d * (phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d * phi4Quartic V₄ ξ) -
        phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d) *
          phi4Expect 0 (0, V₂) (phi4Quartic V₄))

theorem quarticVarDeg2Coeff_def (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (V₂ : SymMat p)
    (a e : Fin p) :
    quarticVarDeg2Coeff V₄ V₂ a e =
      (1 / 36 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h *
              phi4Expect 0 (0, V₂) (fun ξ ↦ ξ b * ξ c * ξ d * ξ f * ξ g * ξ h) +
        (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p,
          V₄ a e c d * (phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d * phi4Quartic V₄ ξ) -
            phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d) *
              phi4Expect 0 (0, V₂) (phi4Quartic V₄)) := by rfl

private def sum6V (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (a e : Fin p)
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) : ℝ :=
  ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
    V₄ a b c d * V₄ e f g h * φ b c d f g h

private lemma sum6V_congr {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} {a e : Fin p}
    {φ ψ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ}
    (h : ∀ b c d f g h', φ b c d f g h' = ψ b c d f g h') :
    sum6V V₄ a e φ = sum6V V₄ a e ψ := by
  simp only [sum6V]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h' _ ↦ congrArg _ (h b c d f g h')

private lemma sum6V_add {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} {a e : Fin p}
    (φ ψ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum6V V₄ a e (fun b c d f g h ↦ φ b c d f g h + ψ b c d f g h) =
      sum6V V₄ a e φ + sum6V V₄ a e ψ := by
  simp only [sum6V, mul_add, Finset.sum_add_distrib]

private lemma sum6V_swap_bc {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (a e : Fin p) (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum6V V₄ a e (fun b c d f g h ↦ φ c b d f g h) = sum6V V₄ a e φ := by
  simp only [sum6V]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ by rw [hV₄.swap12 a c b d]

private lemma sum6V_swap_cd {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (a e : Fin p) (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum6V V₄ a e (fun b c d f g h ↦ φ b d c f g h) = sum6V V₄ a e φ := by
  simp only [sum6V]; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
    Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦
    Finset.sum_congr rfl fun h _ ↦ by rw [hV₄.swap23 a b d c]

private lemma sum6V_swap_bd {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (a e : Fin p) (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum6V V₄ a e (fun b c d f g h ↦ φ d c b f g h) = sum6V V₄ a e φ :=
  (sum6V_swap_bc hV₄ a e _).trans ((sum6V_swap_cd hV₄ a e _).trans (sum6V_swap_bc hV₄ a e _))

private lemma sum6V_swap_fg {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (a e : Fin p) (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum6V V₄ a e (fun b c d f g h ↦ φ b c d g f h) = sum6V V₄ a e φ := by
  simp only [sum6V]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun d _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦
    Finset.sum_congr rfl fun h _ ↦ by rw [hV₄.swap12 e g f h]

private lemma sum6V_swap_gh {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    (a e : Fin p) (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    sum6V V₄ a e (fun b c d f g h ↦ φ b c d f h g) = sum6V V₄ a e φ := by
  simp only [sum6V]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ by rw [hV₄.swap23 e f h g]

private lemma sum6V_e4_fgh {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄) (a e : Fin p)
    (F : Fin p → Fin p → Fin p → ℝ) (u : Fin p → Fin p → Fin p → Fin p) :
    sum6V V₄ a e (fun b c d f g h ↦ F b c d * e4 V₂ (u b c d) f g h) =
      3 * sum6V V₄ a e (fun b c d f g h ↦ F b c d * invG V₂ (u b c d) f * invG V₂ g h) := by
  have ha : sum6V V₄ a e (fun b c d f g h ↦ F b c d * e4 V₂ (u b c d) f g h) =
      sum6V V₄ a e (fun b c d f g h ↦
        F b c d * invG V₂ (u b c d) f * invG V₂ g h +
        (F b c d * invG V₂ (u b c d) g * invG V₂ f h +
         F b c d * invG V₂ (u b c d) h * invG V₂ f g)) :=
    sum6V_congr fun b c d f g h ↦ by
      simp only [e4_def, invG_def, phi4Expect_gaussian_zero_mul_four hV₂ (u b c d) f g h]; ring
  have tfg := sum6V_swap_fg hV₄ a e (fun b c d f g h ↦
    F b c d * invG V₂ (u b c d) f * invG V₂ g h)
  have tfh := (sum6V_swap_gh hV₄ a e (fun b c d f g h ↦
    F b c d * invG V₂ (u b c d) g * invG V₂ f h)).trans tfg
  rw [ha, sum6V_add, sum6V_add, tfg, tfh]; ring

private lemma cov_coord_phi4Quartic {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄) (c d : Fin p) :
    phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d * phi4Quartic V₄ ξ) -
        phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d) * phi4Expect 0 (0, V₂) (phi4Quartic V₄) =
      (1 / 2 : ℝ) * sum4V V₄ (fun b f g h ↦ invG V₂ c b * invG V₂ d f * invG V₂ g h) := by
  have hex : (fun ξ : FieldSpace p ↦ ξ c * ξ d * phi4Quartic V₄ ξ) =
      fun ξ ↦ (1 / 24 : ℝ) * sum4V V₄ (fun b f g h ↦ ξ c * ξ d * ξ b * ξ f * ξ g * ξ h) := by
    ext ξ; rw [phi4Quartic_def, sum4V_def, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    have hmul : ∀ b f g h : Fin p,
        ξ c * ξ d * ((1 / 24 : ℝ) * (V₄ b f g h * ξ b * ξ f * ξ g * ξ h)) =
          (1 / 24 : ℝ) * (V₄ b f g h * (ξ c * ξ d * ξ b * ξ f * ξ g * ξ h)) :=
      fun _ _ _ _ ↦ by ring
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hmul _ _ _ _
  have hint : ∀ b f g h : Fin p, Integrable (fun ξ : FieldSpace p ↦
      (V₄ b f g h * (ξ c * ξ d * ξ b * ξ f * ξ g * ξ h)) *
        Real.exp (phi4Action 0 V₂ 0 ξ)) volume := fun b f g h ↦
    integrable_mul6_exp_zero hV₂ (V₄ b f g h) c d b f g h
  rw [hex, phi4Expect_const_mul, phi4Expect_sum4V V₄ _ hint]
  have h1 : sum4V V₄ (fun b f g h ↦
        phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d * ξ b * ξ f * ξ g * ξ h)) =
      sum4V V₄ (fun b f g h ↦ invG V₂ c d * e4 V₂ b f g h +
        (invG V₂ c b * e4 V₂ d f g h + invG V₂ c f * e4 V₂ d b g h +
         invG V₂ c g * e4 V₂ d b f h + invG V₂ c h * e4 V₂ d b f g)) :=
    sum4V_congr fun b f g h ↦ by
      simp only [e4_def, invG_def, phi4Expect_gaussian_zero_mul_six hV₂ c d b f g h]; ring
  have s01 := sum4V_swap01 hV₄ (fun b f g h ↦ invG V₂ c b * e4 V₂ d f g h)
  have s02 := (sum4V_swap12 hV₄ (fun b f g h ↦ invG V₂ c f * e4 V₂ d b g h)).trans s01
  have s03 := (sum4V_swap23 hV₄ (fun b f g h ↦ invG V₂ c g * e4 V₂ d b f h)).trans s02
  have h4 : sum4V V₄ (fun b f g h ↦ invG V₂ c b * e4 V₂ d f g h) =
      3 * sum4V V₄ (fun b f g h ↦ invG V₂ c b * invG V₂ d f * invG V₂ g h) := by
    have ha : sum4V V₄ (fun b f g h ↦ invG V₂ c b * e4 V₂ d f g h) =
        sum4V V₄ (fun b f g h ↦ invG V₂ c b * invG V₂ d f * invG V₂ g h +
          (invG V₂ c b * invG V₂ d g * invG V₂ f h + invG V₂ c b * invG V₂ d h * invG V₂ f g)) :=
      sum4V_congr fun b f g h ↦ by
        simp only [e4_def, invG_def, phi4Expect_gaussian_zero_mul_four hV₂ d f g h]; ring
    have r12 := sum4V_swap12 hV₄ (fun b f g h ↦ invG V₂ c b * invG V₂ d f * invG V₂ g h)
    have r23 := (sum4V_swap23 hV₄ (fun b f g h ↦ invG V₂ c b * invG V₂ d g * invG V₂ f h)).trans r12
    rw [ha, sum4V_add, sum4V_add, r12, r23]; ring
  have h0 : sum4V V₄ (fun b f g h ↦ invG V₂ c d * e4 V₂ b f g h) =
      24 * phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d) * phi4Expect 0 (0, V₂) (phi4Quartic V₄) := by
    rw [phi4Expect_gaussian_zero_mul hV₂ c d, ← invG_def, phi4Expect_quartic_zero hV₂ hV₄]
    have he4 : sum4V V₄ (e4 V₂) = 3 * sum4V V₄ (fun b f g h ↦ invG V₂ b f * invG V₂ g h) := by
      have ha : sum4V V₄ (e4 V₂) = sum4V V₄ (fun b f g h ↦ invG V₂ b f * invG V₂ g h +
          (invG V₂ b g * invG V₂ f h + invG V₂ b h * invG V₂ f g)) :=
        sum4V_congr fun b f g h ↦ by
          simp only [e4_def, invG_def, phi4Expect_gaussian_zero_mul_four hV₂ b f g h]; ring
      have u12 := sum4V_swap12 hV₄ (fun b f g h ↦ invG V₂ b f * invG V₂ g h)
      have u23 := (sum4V_swap23 hV₄ (fun b f g h ↦ invG V₂ b g * invG V₂ f h)).trans u12
      rw [ha, sum4V_add, sum4V_add, u12, u23]; ring
    rw [show sum4V V₄ (fun b f g h ↦ invG V₂ c d * e4 V₂ b f g h) =
        invG V₂ c d * sum4V V₄ (e4 V₂) by
      simp only [sum4V_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, he4]
    ring
  rw [h1]; simp only [sum4V_add]; rw [s01, s02, s03, h4, h0]; ring

private lemma coeff_deg2_var (S1 S2 S3 : ℝ) :
    (1 / 36 : ℝ) * ((3 * S1 + 3 * S1) + ((S1 + 2 * S3) + (S1 + 2 * S3) + (S1 + 2 * S3))) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * S2) =
      ((1 / 4 : ℝ) * S1 + (1 / 4 : ℝ) * S2) + (1 / 6 : ℝ) * S3 := by ring

/-- Closed-form diagram expansion of `quarticVarDeg2Coeff` in terms of the bare propagator `G₀`. -/
theorem quarticVarDeg2Coeff_eq {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄) (a e : Fin p) :
    let G₀ := (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹
    quarticVarDeg2Coeff V₄ V₂ a e =
      (1 / 4 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * G₀ b c * G₀ d f * G₀ g h +
        (1 / 4 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a e c d * V₄ b f g h * G₀ c b * G₀ d f * G₀ g h +
        (1 / 6 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * G₀ b f * G₀ c g * G₀ d h := by
  intro G₀
  rw [quarticVarDeg2Coeff_def]
  have h1 : sum6V V₄ a e (e6 V₂) =
      sum6V V₄ a e (fun b c d f g h ↦
        (invG V₂ b c * e4 V₂ d f g h + invG V₂ b d * e4 V₂ c f g h) +
        (invG V₂ b f * e4 V₂ c d g h + invG V₂ b g * e4 V₂ c d f h +
         invG V₂ b h * e4 V₂ c d f g)) :=
    sum6V_congr fun b c d f g h ↦ by
      simp only [e6, e4_def, invG_def, phi4Expect_gaussian_zero_mul_six hV₂ b c d f g h]; ring
  have scd := sum6V_swap_cd hV₄ a e (fun b c d f g h ↦ invG V₂ b c * e4 V₂ d f g h)
  have sfg := sum6V_swap_fg hV₄ a e (fun b c d f g h ↦ invG V₂ b f * e4 V₂ c d g h)
  have sgh := (sum6V_swap_gh hV₄ a e (fun b c d f g h ↦ invG V₂ b g * e4 V₂ c d f h)).trans sfg
  have he4_1 := sum6V_e4_fgh hV₂ hV₄ a e (fun b c _ ↦ invG V₂ b c) (fun _ _ d ↦ d)
  have he4_2 : sum6V V₄ a e (fun b c d f g h ↦ invG V₂ b f * e4 V₂ c d g h) =
      sum6V V₄ a e (fun b c d f g h ↦ invG V₂ b c * invG V₂ d f * invG V₂ g h) +
        2 * sum6V V₄ a e (fun b c d f g h ↦ invG V₂ b f * invG V₂ c g * invG V₂ d h) := by
    have ha : sum6V V₄ a e (fun b c d f g h ↦ invG V₂ b f * e4 V₂ c d g h) =
        sum6V V₄ a e (fun b c d f g h ↦ invG V₂ b f * invG V₂ c d * invG V₂ g h +
          (invG V₂ b f * invG V₂ c g * invG V₂ d h + invG V₂ b f * invG V₂ c h * invG V₂ d g)) :=
      sum6V_congr fun b c d f g h ↦ by
        simp only [e4_def, invG_def, phi4Expect_gaussian_zero_mul_four hV₂ c d g h]; ring
    have hbd : sum6V V₄ a e (fun b c d f g h ↦ invG V₂ b f * invG V₂ c d * invG V₂ g h) =
        sum6V V₄ a e (fun b c d f g h ↦ invG V₂ b c * invG V₂ d f * invG V₂ g h) :=
      (sum6V_congr fun b c d f g h ↦ by rw [invG_symm hV₂ c d]; ring).trans
        (sum6V_swap_bd hV₄ a e (fun b c d f g h ↦ invG V₂ b c * invG V₂ d f * invG V₂ g h))
    have hgh := sum6V_swap_gh hV₄ a e (fun b c d f g h ↦
      invG V₂ b f * invG V₂ c g * invG V₂ d h)
    rw [ha, sum6V_add, sum6V_add, hbd, hgh]; ring
  have hcov : ∑ c : Fin p, ∑ d : Fin p, V₄ a e c d *
        (phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d * phi4Quartic V₄ ξ) -
          phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d) * phi4Expect 0 (0, V₂) (phi4Quartic V₄)) =
      (1 / 2 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ a e c d * V₄ b f g h * G₀ c b * G₀ d f * G₀ g h := by
    simp_rw [cov_coord_phi4Quartic hV₂ hV₄, sum4V_def]
    have hmv : (∑ c : Fin p, ∑ d : Fin p, V₄ a e c d * ((1 / 2 : ℝ) *
        ∑ b : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ b f g h * (invG V₂ c b * invG V₂ d f * invG V₂ g h))) =
        (1 / 2 : ℝ) * ∑ c : Fin p, ∑ d : Fin p, ∑ b : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          V₄ a e c d * V₄ b f g h * G₀ c b * G₀ d f * G₀ g h := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp only [invG_def, G₀]; ring
    rw [hmv]; congr 1
    exact sum3_pull3 fun c d b ↦ ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
      V₄ a e c d * V₄ b f g h * G₀ c b * G₀ d f * G₀ g h
  have he6 : (∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
      V₄ a b c d * V₄ e f g h * phi4Expect 0 (0, V₂) (fun ξ ↦ ξ b * ξ c * ξ d * ξ f * ξ g * ξ h)) =
      sum6V V₄ a e (e6 V₂) := rfl
  rw [he6, h1]; simp only [sum6V_add]; rw [scd, sfg, sgh, he4_1, he4_2, hcov, coeff_deg2_var]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg ((1 / 4 : ℝ) * ·) ?_) rfl)
    (congrArg ((1 / 6 : ℝ) * ·) ?_)
  · simp only [sum6V]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [invG_def, G₀]; ring
  · simp only [sum6V]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [invG_def, G₀]; ring

private lemma phi4Var_shift_odd_even {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (c0 : ℝ)
    {q1 q2 q3 q4 : FieldSpace p → ℝ}
    (hq1 : HasPolyGrowth q1) (hq2 : HasPolyGrowth q2)
    (hq3 : HasPolyGrowth q3) (hq4 : HasPolyGrowth q4)
    (h1n : ∀ x, q1 (-x) = -q1 x) (h2n : ∀ x, q2 (-x) = q2 x)
    (h3n : ∀ x, q3 (-x) = -q3 x) (h4n : ∀ x, q4 (-x) = q4 x) :
    phi4Expect 0 (0, V₂) (fun x ↦ (c0 + q1 x + q2 x + q3 x + q4 x) ^ 2) -
        (phi4Expect 0 (0, V₂) (fun x ↦ c0 + q1 x + q2 x + q3 x + q4 x)) ^ 2 =
      phi4Expect 0 (0, V₂) (fun x ↦ q1 x * q1 x) +
        2 * phi4Expect 0 (0, V₂) (fun x ↦ q1 x * q3 x) +
        (phi4Expect 0 (0, V₂) (fun x ↦ q2 x * q2 x) - (phi4Expect 0 (0, V₂) q2) ^ 2) +
        (phi4Expect 0 (0, V₂) (fun x ↦ q3 x * q3 x) +
          2 * (phi4Expect 0 (0, V₂) (fun x ↦ q2 x * q4 x) -
            phi4Expect 0 (0, V₂) q2 * phi4Expect 0 (0, V₂) q4)) +
        (phi4Expect 0 (0, V₂) (fun x ↦ q4 x ^ 2) - (phi4Expect 0 (0, V₂) q4) ^ 2) := by
  let oddF : FieldSpace p → ℝ := fun x ↦ q1 x + q3 x
  let evF : FieldSpace p → ℝ := fun x ↦ q2 x + q4 x
  have hodd := hasPolyGrowth_add hq1 hq3
  have hev := hasPolyGrowth_add hq2 hq4
  have hfn := hasPolyGrowth_add hodd hev
  have hE1 : phi4Expect 0 (0, V₂) oddF = 0 :=
    phi4Expect_gaussian_zero_neg_eq_zero V₂ fun x ↦ by simp [oddF, h1n x, h3n x]; ring
  have hE12 : phi4Expect 0 (0, V₂) (fun x ↦ oddF x * evF x) = 0 :=
    phi4Expect_gaussian_zero_neg_eq_zero V₂ fun x ↦ by
      simp [oddF, evF, h1n x, h2n x, h3n x, h4n x]; ring
  have hlin : phi4Expect 0 (0, V₂) (fun x ↦ c0 + q1 x + q2 x + q3 x + q4 x) =
      c0 + phi4Expect 0 (0, V₂) q2 + phi4Expect 0 (0, V₂) q4 := by
    have heq : (fun x ↦ c0 + q1 x + q2 x + q3 x + q4 x) = fun x ↦ c0 + (oddF x + evF x) :=
      funext fun x ↦ by simp only [oddF, evF]; ring
    rw [heq, phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_const c0))
        (integrable_of_hasPolyGrowth hV₂ hfn),
      phi4Expect_const isRepulsive4Tensor_zero hV₂,
      phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ hodd)
        (integrable_of_hasPolyGrowth hV₂ hev),
      hE1, phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ hq2)
        (integrable_of_hasPolyGrowth hV₂ hq4)]
    ring
  have hsq : phi4Expect 0 (0, V₂) (fun x ↦ (c0 + q1 x + q2 x + q3 x + q4 x) ^ 2) =
      c0 ^ 2 + 2 * c0 * (phi4Expect 0 (0, V₂) q2 + phi4Expect 0 (0, V₂) q4) +
        (phi4Expect 0 (0, V₂) (fun x ↦ q1 x * q1 x) +
          2 * phi4Expect 0 (0, V₂) (fun x ↦ q1 x * q3 x) +
          phi4Expect 0 (0, V₂) (fun x ↦ q3 x * q3 x)) +
        (phi4Expect 0 (0, V₂) (fun x ↦ q2 x * q2 x) +
          2 * phi4Expect 0 (0, V₂) (fun x ↦ q2 x * q4 x) +
          phi4Expect 0 (0, V₂) (fun x ↦ q4 x ^ 2)) := by
    have hs1 : (fun x ↦ (c0 + q1 x + q2 x + q3 x + q4 x) ^ 2) =
        fun x ↦ (c0 ^ 2 + 2 * c0 * (oddF x + evF x)) +
          ((oddF x * oddF x + 2 * (oddF x * evF x)) + evF x * evF x) :=
      funext fun x ↦ by simp only [oddF, evF]; ring
    have hO := hasPolyGrowth_mul hodd hodd
    have hOE := hasPolyGrowth_const_mul (2 : ℝ) (hasPolyGrowth_mul hodd hev)
    have hE := hasPolyGrowth_mul hev hev
    rw [hs1, phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_add
          (hasPolyGrowth_const _) (hasPolyGrowth_const_mul _ hfn)))
        (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_add (hasPolyGrowth_add hO hOE) hE)),
      phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_const _))
        (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_const_mul _ hfn)),
      phi4Expect_const isRepulsive4Tensor_zero hV₂, phi4Expect_const_mul,
      phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ hodd)
        (integrable_of_hasPolyGrowth hV₂ hev), hE1,
      phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ hq2)
        (integrable_of_hasPolyGrowth hV₂ hq4),
      phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_add hO hOE))
        (integrable_of_hasPolyGrowth hV₂ hE),
      phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ hO)
        (integrable_of_hasPolyGrowth hV₂ hOE),
      phi4Expect_const_mul, hE12]
    have hO2 : phi4Expect 0 (0, V₂) (fun x ↦ oddF x * oddF x) =
        phi4Expect 0 (0, V₂) (fun x ↦ q1 x * q1 x) +
          2 * phi4Expect 0 (0, V₂) (fun x ↦ q1 x * q3 x) +
          phi4Expect 0 (0, V₂) (fun x ↦ q3 x * q3 x) := by
      have hs : (fun x ↦ oddF x * oddF x) =
          fun x ↦ q1 x * q1 x + (2 * (q1 x * q3 x) + q3 x * q3 x) :=
        funext fun x ↦ by simp only [oddF]; ring
      rw [hs, phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_mul hq1 hq1))
          (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_add (hasPolyGrowth_const_mul _
            (hasPolyGrowth_mul hq1 hq3)) (hasPolyGrowth_mul hq3 hq3))),
        phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_const_mul _
            (hasPolyGrowth_mul hq1 hq3)))
          (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_mul hq3 hq3)), phi4Expect_const_mul]; ring
    have hE2 : phi4Expect 0 (0, V₂) (fun x ↦ evF x * evF x) =
        phi4Expect 0 (0, V₂) (fun x ↦ q2 x * q2 x) +
          2 * phi4Expect 0 (0, V₂) (fun x ↦ q2 x * q4 x) +
          phi4Expect 0 (0, V₂) (fun x ↦ q4 x ^ 2) := by
      have hs : (fun x ↦ evF x * evF x) =
          fun x ↦ q2 x * q2 x + (2 * (q2 x * q4 x) + q4 x ^ 2) :=
        funext fun x ↦ by simp only [evF]; ring
      have hq42 : HasPolyGrowth (fun x ↦ q4 x ^ 2) := by
        simpa [sq] using hasPolyGrowth_mul hq4 hq4
      rw [hs, phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_mul hq2 hq2))
          (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_add (hasPolyGrowth_const_mul _
            (hasPolyGrowth_mul hq2 hq4)) hq42)),
        phi4Expect_add 0 (0, V₂) (integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_const_mul _
            (hasPolyGrowth_mul hq2 hq4)))
          (integrable_of_hasPolyGrowth hV₂ hq42), phi4Expect_const_mul]; ring
    rw [hO2, hE2]; ring
  rw [hsq, hlin]; ring

private lemma expect_quarticDeg1_sq {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ : FieldSpace p) :
    phi4Expect 0 (0, V₂) (fun ξ ↦ quarticDeg1 V₄ μ ξ * quarticDeg1 V₄ μ ξ) =
      (1 / 36 : ℝ) * sum8V V₄ (fun a b c d e f g h ↦
        μ a * μ b * μ c * μ e * μ f * μ g * invG V₂ d h) := by
  have hs : (fun ξ ↦ quarticDeg1 V₄ μ ξ * quarticDeg1 V₄ μ ξ) = fun ξ ↦
      (1 / 36 : ℝ) * sum8V V₄ (fun a b c d e f g h ↦
        (μ a * μ b * μ c * μ e * μ f * μ g) * (ξ d * ξ h)) := by
    ext ξ; simp only [quarticDeg1_def]
    rw [show ((1 / 6 : ℝ) * _) * ((1 / 6 : ℝ) * _) = (1 / 36 : ℝ) *
        (sum4V V₄ (fun a b c d ↦ μ a * μ b * μ c * ξ d) *
          sum4V V₄ (fun e f g h ↦ μ e * μ f * μ g * ξ h)) by ring, sum4V_mul_sum4V]
    congr 1; exact sum8V_congr fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hs, phi4Expect_const_mul, phi4Expect_sum8V]
  · congr 1; refine sum8V_congr fun a b c d e f g h ↦ ?_
    rw [phi4Expect_const_mul, phi4Expect_gaussian_zero_mul hV₂ d h, invG_def]
  · intro a b c d e f g h
    exact (integrable_mul2_exp_zero hV₂
      (V₄ a b c d * V₄ e f g h * (μ a * μ b * μ c * μ e * μ f * μ g)) d h).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

private lemma expect_quarticDeg1_mul_deg3 {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄) (μ : FieldSpace p) :
    phi4Expect 0 (0, V₂) (fun ξ ↦ quarticDeg1 V₄ μ ξ * quarticDeg3 V₄ μ ξ) =
      (1 / 12 : ℝ) * sum8V V₄ (fun a b c d e f g h ↦
        μ a * μ b * μ c * μ e * invG V₂ d f * invG V₂ g h) := by
  have hs : (fun ξ ↦ quarticDeg1 V₄ μ ξ * quarticDeg3 V₄ μ ξ) = fun ξ ↦
      (1 / 36 : ℝ) * sum8V V₄ (fun a b c d e f g h ↦
        (μ a * μ b * μ c * μ e) * (ξ d * ξ f * ξ g * ξ h)) := by
    ext ξ; simp only [quarticDeg1_def, quarticDeg3_def]
    rw [show ((1 / 6 : ℝ) * _) * ((1 / 6 : ℝ) * _) = (1 / 36 : ℝ) *
        (sum4V V₄ (fun a b c d ↦ μ a * μ b * μ c * ξ d) *
          sum4V V₄ (fun e f g h ↦ μ e * ξ f * ξ g * ξ h)) by ring, sum4V_mul_sum4V]
    congr 1; exact sum8V_congr fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hs, phi4Expect_const_mul, phi4Expect_sum8V]
  · have hconst : sum8V V₄ (fun a b c d e f g h ↦
        phi4Expect 0 (0, V₂) (fun ξ ↦ (μ a * μ b * μ c * μ e) * (ξ d * ξ f * ξ g * ξ h))) =
        sum8V V₄ (fun a b c d e f g h ↦ (μ a * μ b * μ c * μ e) * e4 V₂ d f g h) :=
      sum8V_congr fun a b c d e f g h ↦ by rw [phi4Expect_const_mul, e4_def]
    rw [hconst, sum8V_e4_last3 hV₂ hV₄ (fun a b c _ e ↦ μ a * μ b * μ c * μ e)
      (fun _ _ _ d _ ↦ d)]
    ring
  · intro a b c d e f g h
    exact (integrable_mul4_exp_zero hV₂
      (V₄ a b c d * V₄ e f g h * (μ a * μ b * μ c * μ e)) d f g h).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

private lemma expect_quarticDeg2_var {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄) (μ : FieldSpace p) :
    phi4Expect 0 (0, V₂) (fun ξ ↦ quarticDeg2 V₄ μ ξ * quarticDeg2 V₄ μ ξ) -
        (phi4Expect 0 (0, V₂) (quarticDeg2 V₄ μ)) ^ 2 =
      (1 / 8 : ℝ) * sum8V V₄ (fun a b c d e f g h ↦
        μ a * μ b * μ e * μ f * invG V₂ c g * invG V₂ d h) := by
  have hs : (fun ξ ↦ quarticDeg2 V₄ μ ξ * quarticDeg2 V₄ μ ξ) = fun ξ ↦
      (1 / 16 : ℝ) * sum8V V₄ (fun a b c d e f g h ↦
        (μ a * μ b * μ e * μ f) * (ξ c * ξ d * ξ g * ξ h)) := by
    ext ξ; simp only [quarticDeg2_def]
    rw [show ((1 / 4 : ℝ) * _) * ((1 / 4 : ℝ) * _) = (1 / 16 : ℝ) *
        (sum4V V₄ (fun a b c d ↦ μ a * μ b * ξ c * ξ d) *
          sum4V V₄ (fun e f g h ↦ μ e * μ f * ξ g * ξ h)) by ring, sum4V_mul_sum4V]
    congr 1; exact sum8V_congr fun _ _ _ _ _ _ _ _ ↦ by ring
  have hm : (phi4Expect 0 (0, V₂) (quarticDeg2 V₄ μ)) ^ 2 =
      (1 / 16 : ℝ) * sum8V V₄ (fun a b c d e f g h ↦
        μ a * μ b * μ e * μ f * invG V₂ c d * invG V₂ g h) := by
    rw [phi4Expect_quarticDeg2_zero hV₂ V₄ μ, sq,
      show ((1 / 4 : ℝ) * _) * ((1 / 4 : ℝ) * _) = (1 / 16 : ℝ) *
          (sum4V V₄ (fun a b c d ↦ μ a * μ b * invG V₂ c d) *
            sum4V V₄ (fun e f g h ↦ μ e * μ f * invG V₂ g h)) by ring, sum4V_mul_sum4V]
    congr 1; exact sum8V_congr fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hs, phi4Expect_const_mul, phi4Expect_sum8V]
  · have hconst : sum8V V₄ (fun a b c d e f g h ↦
        phi4Expect 0 (0, V₂) (fun ξ ↦ (μ a * μ b * μ e * μ f) * (ξ c * ξ d * ξ g * ξ h))) =
        sum8V V₄ (fun a b c d e f g h ↦ (μ a * μ b * μ e * μ f) * e4 V₂ c d g h) :=
      sum8V_congr fun a b c d e f g h ↦ by rw [phi4Expect_const_mul, e4_def]
    have hx : sum8V V₄ (fun a b c d e f g h ↦ (μ a * μ b * μ e * μ f) * e4 V₂ c d g h) =
        sum8V V₄ (fun a b c d e f g h ↦
          μ a * μ b * μ e * μ f * invG V₂ c d * invG V₂ g h +
          (μ a * μ b * μ e * μ f * invG V₂ c g * invG V₂ d h +
           μ a * μ b * μ e * μ f * invG V₂ c h * invG V₂ d g)) :=
      sum8V_congr fun a b c d e f g h ↦ by
        simp only [e4_def, invG_def, phi4Expect_gaussian_zero_mul_four hV₂ c d g h]; ring
    have h67 := sum8V_swap67 hV₄ (fun a b c d e f g h ↦
      μ a * μ b * μ e * μ f * invG V₂ c g * invG V₂ d h)
    rw [hconst, hx, sum8V_add, sum8V_add, h67, hm]; ring
  · intro a b c d e f g h
    exact (integrable_mul4_exp_zero hV₂
      (V₄ a b c d * V₄ e f g h * (μ a * μ b * μ e * μ f)) c d g h).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

private lemma expect_quartic_deg2_bilin {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (μ : FieldSpace p) :
    phi4Expect 0 (0, V₂) (fun ξ ↦ quarticDeg3 V₄ μ ξ * quarticDeg3 V₄ μ ξ) +
        2 * (phi4Expect 0 (0, V₂) (fun ξ ↦ quarticDeg2 V₄ μ ξ * phi4Quartic V₄ ξ) -
          phi4Expect 0 (0, V₂) (quarticDeg2 V₄ μ) * phi4Expect 0 (0, V₂) (phi4Quartic V₄)) =
      ∑ a : Fin p, ∑ e : Fin p, quarticVarDeg2Coeff V₄ V₂ a e * μ a * μ e := by
  let S3 (a : Fin p) (ξ : FieldSpace p) : ℝ :=
    ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, V₄ a b c d * ξ b * ξ c * ξ d
  let S2 (a e : Fin p) (ξ : FieldSpace p) : ℝ :=
    ∑ c : Fin p, ∑ d : Fin p, V₄ a e c d * ξ c * ξ d
  have hS3_p (a : Fin p) : HasPolyGrowth (S3 a) :=
    hasPolyGrowth_sum _ _ fun b _ ↦ hasPolyGrowth_sum _ _ fun c _ ↦
      hasPolyGrowth_sum _ _ fun d _ ↦ by
        simpa [mul_assoc] using hasPolyGrowth_const_mul (V₄ a b c d)
          (hasPolyGrowth_mul (hasPolyGrowth_coord b)
            (hasPolyGrowth_mul (hasPolyGrowth_coord c) (hasPolyGrowth_coord d)))
  have hS2_p (a e : Fin p) : HasPolyGrowth (S2 a e) :=
    hasPolyGrowth_sum _ _ fun c _ ↦ hasPolyGrowth_sum _ _ fun d _ ↦ by
      simpa [mul_assoc] using hasPolyGrowth_const_mul (V₄ a e c d)
        (hasPolyGrowth_mul (hasPolyGrowth_coord c) (hasPolyGrowth_coord d))
  have hq3_mul : (fun ξ ↦ quarticDeg3 V₄ μ ξ * quarticDeg3 V₄ μ ξ) = fun ξ ↦
      (1 / 36 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, (μ a * μ e) * (S3 a ξ * S3 e ξ) := by
    ext ξ; simp only [quarticDeg3_def, sum4V_def, S3, mul_assoc]
    have hl : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        V₄ a b c d * (μ a * (ξ b * (ξ c * ξ d)))) =
        ∑ a : Fin p, μ a * S3 a ξ := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [S3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hl, show (1 / 6 : ℝ) * ((∑ a, μ a * S3 a ξ) * ((1 / 6 : ℝ) * ∑ e, μ e * S3 e ξ)) =
        (1 / 36 : ℝ) * ((∑ a, μ a * S3 a ξ) * (∑ e, μ e * S3 e ξ)) by ring, Finset.sum_mul_sum]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun e _ ↦ by
      simp only [S3]; ring
  have hE33 : phi4Expect 0 (0, V₂) (fun ξ ↦ quarticDeg3 V₄ μ ξ * quarticDeg3 V₄ μ ξ) =
      (1 / 36 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, (μ a * μ e) *
        phi4Expect 0 (0, V₂) (fun ξ ↦ S3 a ξ * S3 e ξ) := by
    rw [hq3_mul, phi4Expect_const_mul, phi4Expect_sum Finset.univ 0 (0, V₂) _ fun a _ ↦
        integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun e _ ↦
          integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_const_mul _
            (hasPolyGrowth_mul (hS3_p a) (hS3_p e)))]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [phi4Expect_sum Finset.univ 0 (0, V₂) _ fun e _ ↦
        integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_const_mul _
          (hasPolyGrowth_mul (hS3_p a) (hS3_p e)))]
    exact Finset.sum_congr rfl fun e _ ↦ phi4Expect_const_mul _ _ _ _
  have hS3_exp (a e : Fin p) : phi4Expect 0 (0, V₂) (fun ξ ↦ S3 a ξ * S3 e ξ) =
      ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ a b c d * V₄ e f g h *
          phi4Expect 0 (0, V₂) (fun ξ ↦ ξ b * ξ c * ξ d * ξ f * ξ g * ξ h) := by
    have hmul : (fun ξ ↦ S3 a ξ * S3 e ξ) = fun ξ ↦
        ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          (V₄ a b c d * V₄ e f g h) * (ξ b * ξ c * ξ d * ξ f * ξ g * ξ h) := by
      ext ξ; simp only [S3]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint6 : ∀ b c d f g h, Integrable (fun ξ : FieldSpace p ↦
        ((V₄ a b c d * V₄ e f g h) * (ξ b * ξ c * ξ d * ξ f * ξ g * ξ h)) *
          Real.exp (phi4Action 0 V₂ 0 ξ)) volume := fun b c d f g h ↦
      integrable_mul6_exp_zero hV₂ (V₄ a b c d * V₄ e f g h) b c d f g h
    rw [hmul, phi4Expect_sum3 _ fun b c d ↦
      integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun f _ ↦
      integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun g _ ↦
      integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun h _ ↦ hint6 b c d f g h]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun d _ ↦ ?_
    rw [phi4Expect_sum3 _ fun f g h ↦ hint6 b c d f g h]
    exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦
      Finset.sum_congr rfl fun h _ ↦ phi4Expect_const_mul _ _ _ _
  have hq4 := hasPolyGrowth_phi4Quartic (p := p) V₄
  have hq2_eq : quarticDeg2 V₄ μ =
      fun ξ ↦ (1 / 4 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, (μ a * μ e) * S2 a e ξ := by
    ext ξ; simp only [quarticDeg2_def, sum4V_def, S2]; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
  have hE2 : phi4Expect 0 (0, V₂) (quarticDeg2 V₄ μ) =
      (1 / 4 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, (μ a * μ e) * phi4Expect 0 (0, V₂) (S2 a e) := by
    rw [hq2_eq, phi4Expect_const_mul, phi4Expect_sum Finset.univ 0 (0, V₂) _ fun a _ ↦
        integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun e _ ↦
          integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_const_mul _ (hS2_p a e))]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [phi4Expect_sum Finset.univ 0 (0, V₂) _ fun e _ ↦
        integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_const_mul _ (hS2_p a e))]
    exact Finset.sum_congr rfl fun e _ ↦ phi4Expect_const_mul _ _ _ _
  have hE24 : phi4Expect 0 (0, V₂) (fun ξ ↦ quarticDeg2 V₄ μ ξ * phi4Quartic V₄ ξ) =
      (1 / 4 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, (μ a * μ e) *
        phi4Expect 0 (0, V₂) (fun ξ ↦ S2 a e ξ * phi4Quartic V₄ ξ) := by
    have hmul : (fun ξ ↦ quarticDeg2 V₄ μ ξ * phi4Quartic V₄ ξ) = fun ξ ↦
        (1 / 4 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, (μ a * μ e) * (S2 a e ξ * phi4Quartic V₄ ξ) := by
      ext ξ; rw [congrFun hq2_eq ξ]; simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, phi4Expect_const_mul, phi4Expect_sum Finset.univ 0 (0, V₂) _ fun a _ ↦
        integrable_finsetSum_mul_exp Finset.univ 0 (0, V₂) _ fun e _ ↦
          integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_const_mul _
            (hasPolyGrowth_mul (hS2_p a e) hq4))]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [phi4Expect_sum Finset.univ 0 (0, V₂) _ fun e _ ↦
        integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_const_mul _
          (hasPolyGrowth_mul (hS2_p a e) hq4))]
    exact Finset.sum_congr rfl fun e _ ↦ phi4Expect_const_mul _ _ _ _
  have hS2_cov (a e : Fin p) : phi4Expect 0 (0, V₂) (fun ξ ↦ S2 a e ξ * phi4Quartic V₄ ξ) -
      phi4Expect 0 (0, V₂) (S2 a e) * phi4Expect 0 (0, V₂) (phi4Quartic V₄) =
      ∑ c : Fin p, ∑ d : Fin p, V₄ a e c d *
        (phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d * phi4Quartic V₄ ξ) -
          phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d) * phi4Expect 0 (0, V₂) (phi4Quartic V₄)) := by
    have h1 : phi4Expect 0 (0, V₂) (fun ξ ↦ S2 a e ξ * phi4Quartic V₄ ξ) =
        ∑ c : Fin p, ∑ d : Fin p, V₄ a e c d *
          phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d * phi4Quartic V₄ ξ) := by
      have heq : (fun ξ ↦ S2 a e ξ * phi4Quartic V₄ ξ) = fun ξ ↦
          ∑ c : Fin p, ∑ d : Fin p, V₄ a e c d * (ξ c * ξ d * phi4Quartic V₄ ξ) := by
        ext ξ; simp only [S2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hint := fun c d ↦ integrable_of_hasPolyGrowth hV₂ (hasPolyGrowth_const_mul (V₄ a e c d)
        (hasPolyGrowth_mul (hasPolyGrowth_mul (hasPolyGrowth_coord c) (hasPolyGrowth_coord d)) hq4))
      rw [heq, phi4Expect_sum2 Finset.univ Finset.univ _ fun c _ d _ ↦ hint c d]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
        phi4Expect_const_mul _ _ _ _
    have h2 : phi4Expect 0 (0, V₂) (S2 a e) =
        ∑ c : Fin p, ∑ d : Fin p, V₄ a e c d * phi4Expect 0 (0, V₂) (fun ξ ↦ ξ c * ξ d) := by
      have heq : S2 a e = fun ξ ↦ ∑ c : Fin p, ∑ d : Fin p, V₄ a e c d * (ξ c * ξ d) := by
        ext ξ; simp only [S2, mul_assoc]
      rw [heq, phi4Expect_sum2 Finset.univ Finset.univ _ fun c _ d _ ↦
          integrable_mul2_exp_zero hV₂ (V₄ a e c d) c d]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
        phi4Expect_const_mul _ _ _ _
    rw [h1, h2, Finset.sum_mul]; simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hE33, hE24, hE2]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_sub]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [quarticVarDeg2Coeff_def, ← hS3_exp a e, ← hS2_cov a e]; ring

private lemma coeff_var_decomp (S1 S2 S3 S4 S5 : ℝ) :
    (1 / 36 : ℝ) * S1 + 2 * ((1 / 12 : ℝ) * S2) + (1 / 8 : ℝ) * S3 + S4 + S5 =
      (1 / 36 : ℝ) * S1 + (1 / 8 : ℝ) * S3 + (1 / 6 : ℝ) * S2 + S4 + S5 := by ring

/-- Exact degree-by-degree variance decomposition of `phi4Quartic V₄` under the Gaussian measure
at `z = (V₁, V₂)` in powers of `μ = (-V₂)⁻¹ V₁`. -/
theorem phi4Expect_quartic_var_decomp {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    let G₀ := (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹
    let μ := G₀.toEuclideanLin z.1
    phi4Expect 0 z (fun x ↦ phi4Quartic V₄ x ^ 2) - (phi4Expect 0 z (phi4Quartic V₄)) ^ 2 =
      (1 / 36 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * μ a * μ b * μ c * μ e * μ f * μ g * G₀ d h +
        (1 / 8 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * μ a * μ b * μ e * μ f * G₀ c g * G₀ d h +
        (1 / 6 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * μ a * μ b * μ c * μ e * G₀ d f * G₀ g h +
        ∑ a : Fin p, ∑ e : Fin p, quarticVarDeg2Coeff V₄ z.2 a e * μ a * μ e +
        (phi4Expect 0 (0, z.2) (fun ξ ↦ phi4Quartic V₄ ξ ^ 2) -
          (phi4Expect 0 (0, z.2) (phi4Quartic V₄)) ^ 2) := by
  intro G₀ μ
  have hz0 : ((0 : FieldSpace p), z.2) ∈ posDefNegDomain p :=
    (mem_posDefNegDomain_iff (0, z.2)).mpr ((mem_posDefNegDomain_iff z).mp hz)
  rw [phi4Expect_gaussian_eq_shifted_zero hz (fun x ↦ phi4Quartic V₄ x ^ 2),
    phi4Expect_gaussian_eq_shifted_zero hz (phi4Quartic V₄)]
  have hadd : (fun ξ ↦ phi4Quartic V₄ (μ + ξ)) =
      fun ξ ↦ phi4Quartic V₄ μ + quarticDeg1 V₄ μ ξ + quarticDeg2 V₄ μ ξ +
        quarticDeg3 V₄ μ ξ + phi4Quartic V₄ ξ :=
    funext fun ξ ↦ phi4Quartic_add_deg hV₄ μ ξ
  have hsq : (fun ξ ↦ phi4Quartic V₄ (μ + ξ) ^ 2) =
      fun ξ ↦ (phi4Quartic V₄ μ + quarticDeg1 V₄ μ ξ + quarticDeg2 V₄ μ ξ +
        quarticDeg3 V₄ μ ξ + phi4Quartic V₄ ξ) ^ 2 :=
    funext fun ξ ↦ by rw [phi4Quartic_add_deg hV₄ μ ξ]
  rw [hsq, hadd, phi4Var_shift_odd_even hz0 (phi4Quartic V₄ μ) (hasPolyGrowth_quarticDeg1 V₄ μ)
      (hasPolyGrowth_quarticDeg2 V₄ μ) (hasPolyGrowth_quarticDeg3 V₄ μ)
      (hasPolyGrowth_phi4Quartic V₄) (quarticDeg1_neg V₄ μ) (quarticDeg2_neg V₄ μ)
      (quarticDeg3_neg V₄ μ) (phi4Quartic_neg V₄),
    expect_quarticDeg1_sq hz0 V₄ μ, expect_quarticDeg1_mul_deg3 hz0 hV₄ μ,
    expect_quarticDeg2_var hz0 hV₄ μ, expect_quartic_deg2_bilin hz0 V₄ μ, coeff_var_decomp]
  simp only [sum8V_eq, invG_def, G₀, mul_assoc]

private lemma sum6_mul_const2 (c u v : ℝ)
    (φ : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    (c * ∑ b : Fin p, ∑ c' : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        φ b c' d f g h) * u * v =
      c * ∑ b : Fin p, ∑ c' : Fin p, ∑ d : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        φ b c' d f g h * u * v := by
  rw [mul_assoc (c * _), mul_assoc c]
  congr 1
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum2_const_mul {α β : Type*} [Fintype α] [Fintype β] (c : ℝ) (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, c * f a b) = c * ∑ a : α, ∑ b : β, f a b := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]

private lemma coeff_half_var (T1 T2 T3 T4 T5 T6 T7 T8 : ℝ) :
    (1 / 2 : ℝ) * ((1 / 36 : ℝ) * T1 + (1 / 8 : ℝ) * T2 + (1 / 6 : ℝ) * T3 +
        ((1 / 4 : ℝ) * T4 + (1 / 4 : ℝ) * T5 + (1 / 6 : ℝ) * T6) +
        ((1 / 8 : ℝ) * T7 + (1 / 24 : ℝ) * T8)) =
      (1 / 72 : ℝ) * T1 + (1 / 16 : ℝ) * T2 + (1 / 12 : ℝ) * T3 +
        ((1 / 8 : ℝ) * T4 + (1 / 8 : ℝ) * T5 + (1 / 12 : ℝ) * T6) +
        ((1 / 16 : ℝ) * T7 + (1 / 48 : ℝ) * T8) := by ring

/-- Complete 8-diagram expansion of `(1 / 2) * Var_{0, z}(Φ₄)` matching rows 2–3 of `Fig. 1`
(`1/72, 1/16, 1/12, 1/8, 1/8, 1/12, 1/16, 1/48`, repairing `1/16 → 1/12` on the 4-leg tadpole). -/
theorem halfVar_phi4Quartic_gaussian {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    let G₀ := (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹
    let μ := G₀.toEuclideanLin z.1
    (1 / 2 : ℝ) *
        (phi4Expect 0 z (fun x ↦ phi4Quartic V₄ x ^ 2) - (phi4Expect 0 z (phi4Quartic V₄)) ^ 2) =
      (1 / 72 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * μ a * μ b * μ c * μ e * μ f * μ g * G₀ d h +
        (1 / 16 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * μ a * μ b * μ e * μ f * G₀ c g * G₀ d h +
        (1 / 12 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * μ a * μ b * μ c * μ e * G₀ d f * G₀ g h +
        ((1 / 8 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
              V₄ a b c d * V₄ e f g h * G₀ b c * G₀ d f * G₀ g h * μ a * μ e +
          (1 / 8 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
              V₄ a e c d * V₄ b f g h * G₀ c b * G₀ d f * G₀ g h * μ a * μ e +
          (1 / 12 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
              V₄ a b c d * V₄ e f g h * G₀ b f * G₀ c g * G₀ d h * μ a * μ e) +
        ((1 / 16 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
              V₄ a b e f * G₀ e f * G₀ a c * G₀ b d * V₄ c d g h * G₀ g h +
          (1 / 48 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
            ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
              V₄ a b c d * G₀ a e * G₀ b f * G₀ c g * G₀ d h * V₄ e f g h) := by
  intro G₀ μ
  have hz0 : ((0 : FieldSpace p), z.2) ∈ posDefNegDomain p :=
    (mem_posDefNegDomain_iff (0, z.2)).mpr ((mem_posDefNegDomain_iff z).mp hz)
  have hdeg2_pt (a e : Fin p) : quarticVarDeg2Coeff V₄ z.2 a e * μ a * μ e =
      (1 / 4 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * G₀ b c * G₀ d f * G₀ g h * μ a * μ e +
        (1 / 4 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a e c d * V₄ b f g h * G₀ c b * G₀ d f * G₀ g h * μ a * μ e +
        (1 / 6 : ℝ) * ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * G₀ b f * G₀ c g * G₀ d h * μ a * μ e := by
    rw [quarticVarDeg2Coeff_eq hz0 hV₄]
    rw [add_mul, add_mul, add_mul, add_mul]
    rw [sum6_mul_const2, sum6_mul_const2, sum6_mul_const2]
  have hdeg2 : (∑ a : Fin p, ∑ e : Fin p, quarticVarDeg2Coeff V₄ z.2 a e * μ a * μ e) =
      (1 / 4 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * G₀ b c * G₀ d f * G₀ g h * μ a * μ e +
        (1 / 4 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a e c d * V₄ b f g h * G₀ c b * G₀ d f * G₀ g h * μ a * μ e +
        (1 / 6 : ℝ) * ∑ a : Fin p, ∑ e : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            V₄ a b c d * V₄ e f g h * G₀ b f * G₀ c g * G₀ d h * μ a * μ e := by
    simp_rw [hdeg2_pt, Finset.sum_add_distrib, sum2_const_mul]
  rw [phi4Expect_quartic_var_decomp hV₄ hz, phi4Expect_quartic_sq_sub_sq_gaussian_zero hz0 hV₄,
    hdeg2]
  exact coeff_half_var _ _ _ _ _ _ _ _

end QuarticVarDecomp

end Papers.arxiv_2305_16050
