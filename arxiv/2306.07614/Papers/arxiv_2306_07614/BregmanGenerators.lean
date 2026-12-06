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


public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.EntropicMirror
public import PaperLib.Statistics.SpatialPeriodogram.WhittleLikelihood
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Kullback–Leibler, Itakura–Saito, and Euclidean Bregman Generators

This module formalizes the Bregman distance generators and box regularity analysis of Section 4.3
(lines 1011–1038) of Chenzheng Guo and Jing Zhao, *"Two-step inertial Bregman proximal alternating
linearized minimization algorithm for nonconvex and nonsmooth problems"*, `arXiv:2306.07614v1`,
under standard Lean axioms:

- `Papers.arxiv_2306_07614.posOrthant`, `Papers.arxiv_2306_07614.klBregmanGen`,
  `Papers.arxiv_2306_07614.isBregmanGen`, `Papers.arxiv_2306_07614.euclidBregmanGen`:
  potentials, exact gradients, divergences (`Optimization.klDivergenceScalar`,
  `UnitAddTorus.itakuraSaitoDiv`), and exact image `[-μ m e^{-1}, +∞)`.
- `Papers.arxiv_2306_07614.not_strongConvexOn_posOrthant_klBregmanGen`,
  `Papers.arxiv_2306_07614.not_strongConvexOn_posOrthant_isBregmanGen`,
  `Papers.arxiv_2306_07614.strongConvexOn_Ioo_klBregmanGen`,
  `Papers.arxiv_2306_07614.strongConvexOn_Ioo_isBregmanGen`: failure of global strong convexity on
  `ℝ_{++}^m` and repaired moduli `μ / B` and `μ / B^2` on bounded boxes.
- `Papers.arxiv_2306_07614.qfpBox`,
  `Papers.arxiv_2306_07614.strongConvexOn_qfpBox_generators_36`,
  `Papers.arxiv_2306_07614.lipschitzOnWith_gradient_qfpBox_generators_36`: `[1, 3]^m` box
  regularity at `μ = 36`.
-/


public section

namespace Papers.arxiv_2306_07614

open Filter InnerProductSpace Matrix Set
open scoped Gradient NNReal RealInnerProductSpace Topology

/-! ### Positive orthant and coordinatewise helpers -/

/-- The open positive orthant `{x ∈ ℝ^m | ∀ i, 0 < x_i}`. -/
@[nolint defsWithUnderscore]
def posOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i : Fin m, 0 < x i}

/-- Definitional unfolding of `posOrthant`. -/
theorem posOrthant_def (m : ℕ) :
    posOrthant m = {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 < x i} := by rfl

@[simp, grind =]
theorem mem_posOrthant_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ posOrthant m ↔ ∀ i : Fin m, 0 < x i := by rfl

/-- `posOrthant m` is an open subset of `EuclideanSpace ℝ (Fin m)`. -/
theorem isOpen_posOrthant (m : ℕ) : IsOpen (posOrthant m) := by
  have heq : posOrthant m = ⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin m) | 0 < x i} := by
    ext x; simp [posOrthant_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private lemma convex_coord_set {m : ℕ} {I : Set ℝ} (hI : Convex ℝ I) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i ∈ I} :=
  fun _ hx _ hy _ _ ha hb hab i ↦ by
    simpa [PiLp.add_apply, PiLp.smul_apply] using hI (hx i) (hy i) ha hb hab

/-- `posOrthant m` is convex. -/
theorem convex_posOrthant (m : ℕ) : Convex ℝ (posOrthant m) := convex_coord_set (convex_Ioi 0)

private lemma norm_sq_eq_sum {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    ‖z‖ ^ 2 = ∑ i : Fin m, (z i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

private lemma hasGradientAt_sum_coord {m : ℕ} (g : Fin m → ℝ → ℝ) (g' : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (hg : ∀ i : Fin m, HasDerivAt (g i) (g' i) (x i)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, g i (z i))
      (WithLp.toLp 2 g') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord : ∀ i : Fin m, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ g i (z i))
      ((g' i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦ by
    convert (hg i).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt using 1
    ext v; simp
  refine (HasFDerivAt.fun_sum fun i _ ↦ hcoord i).congr_fderiv ?_
  ext v; simp [PiLp.inner_apply, mul_comm]

/-! ### Kullback–Leibler, Itakura–Saito, and Euclidean Bregman potentials -/

/-- Kullback–Leibler Bregman generator `φ₁(x) = μ ∑_i x_i log x_i`. -/
@[nolint defsWithUnderscore]
noncomputable def klBregmanGen {m : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  μ * ∑ i : Fin m, x i * Real.log (x i)

/-- Definitional unfolding of `klBregmanGen`. -/
theorem klBregmanGen_def {m : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    klBregmanGen μ x = μ * ∑ i : Fin m, x i * Real.log (x i) := by rfl

@[simp, grind =] theorem klBregmanGen_zero_left {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    klBregmanGen 0 x = 0 := by simp [klBregmanGen_def]

@[simp, grind =] theorem klBregmanGen_zero_right {m : ℕ} (μ : ℝ) :
    klBregmanGen μ (0 : EuclideanSpace ℝ (Fin m)) = 0 := by simp [klBregmanGen_def]

/-- On `posOrthant m`, `klBregmanGen μ` has gradient `(μ (1 + log x_i))_i`. -/
theorem hasGradientAt_klBregmanGen {m : ℕ} (μ : ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ posOrthant m) :
    HasGradientAt (klBregmanGen μ)
      (WithLp.toLp 2 fun i : Fin m ↦ μ * (1 + Real.log (x i))) x := by
  have hsum : klBregmanGen μ =
      fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, μ * (z i * Real.log (z i)) :=
    funext fun z ↦ by rw [klBregmanGen_def, Finset.mul_sum]
  rw [hsum]
  refine hasGradientAt_sum_coord (fun _ t ↦ μ * (t * Real.log t))
    (fun i ↦ μ * (1 + Real.log (x i))) x fun i ↦ ?_
  convert (Real.hasDerivAt_mul_log (hx i).ne').const_mul μ using 1; ring

/-- Explicit Kullback–Leibler Bregman divergence generated by `klBregmanGen μ` on `posOrthant m`. -/
theorem bregmanDivergence_klBregmanGen {m : ℕ} (μ : ℝ) {x y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ posOrthant m) (hy : y ∈ posOrthant m) :
    bregmanDivergence (klBregmanGen μ) x y =
      μ * ∑ i : Fin m, (x i * Real.log (x i / y i) + y i - x i) := by
  rw [(hasGradientAt_klBregmanGen μ hy).hasFDerivAt.bregmanDivergence_eq]
  simp only [klBregmanGen_def, toDual_apply_apply, PiLp.inner_apply, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial]
  have h1 : μ * ∑ i : Fin m, x i * Real.log (x i) - μ * ∑ i : Fin m, y i * Real.log (y i) -
      ∑ i : Fin m, (x i - y i) * (μ * (1 + Real.log (y i))) =
      μ * ∑ i : Fin m, (x i * (Real.log (x i) - Real.log (y i)) + y i - x i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.log_div (hx i).ne' (hy i).ne']

/-- Bridge identifying `bregmanDivergence (klBregmanGen μ)` with
`Optimization.klDivergenceScalar`. -/
theorem bregmanDivergence_klBregmanGen_eq_klDivergenceScalar {m : ℕ} (μ : ℝ)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ posOrthant m) (hy : y ∈ posOrthant m) :
    bregmanDivergence (klBregmanGen μ) x y =
      μ * ∑ i : Fin m, Optimization.klDivergenceScalar (x i) (y i) :=
  bregmanDivergence_klBregmanGen μ hx hy

private lemma neg_exp_neg_one_le_mul_log {t : ℝ} (ht : 0 < t) :
    -Real.exp (-1) ≤ t * Real.log t := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) ht)
  rw [Real.log_div (Real.exp_pos (-1)).ne' ht.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left (show -Real.log t ≤ Real.exp (-1) / t by linarith) ht.le
  rw [mul_div_cancel₀ _ ht.ne'] at hmul; linarith

/-- For `0 < μ` and `1 ≤ m`, the image of `posOrthant m` under `klBregmanGen μ` is
`[-μ m e^{-1}, +∞)`. -/
theorem image_klBregmanGen_posOrthant {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} (hμ : 0 < μ) :
    klBregmanGen μ '' posOrthant m = Set.Ici (-(μ * (m : ℝ) * Real.exp (-1))) := by
  have hμm : 0 < μ * (m : ℝ) := mul_pos hμ (Nat.cast_pos.mpr hm)
  ext y; simp only [Set.mem_image, mem_posOrthant_iff, Set.mem_Ici]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hsum : ∑ _i : Fin m, (-Real.exp (-1)) ≤ ∑ i : Fin m, x i * Real.log (x i) :=
      Finset.sum_le_sum fun i _ ↦ neg_exp_neg_one_le_mul_log (hx i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [klBregmanGen_def]; nlinarith
  · intro hy
    set t₀ := Real.exp (-1)
    set s := max 1 (y / (μ * (m : ℝ)))
    set t₁ := Real.exp s
    have ht₀_pos : 0 < t₀ := Real.exp_pos (-1)
    have hs1 : 1 ≤ s := le_max_left _ _
    have ht₀_le : t₀ ≤ t₁ := Real.exp_le_exp.mpr (by linarith only [hs1])
    set φ : ℝ → ℝ := fun t ↦ μ * (m : ℝ) * (t * Real.log t)
    have hcont : ContinuousOn φ (Icc t₀ t₁) :=
      continuousOn_const.mul (continuousOn_id.mul
        (Real.continuousOn_log.mono fun _ ht ↦ (ht₀_pos.trans_le ht.1).ne'))
    have hφ0 : φ t₀ = -(μ * (m : ℝ) * Real.exp (-1)) := by simp only [φ, t₀, Real.log_exp]; ring
    have hφ1 : y ≤ φ t₁ := by
      have hs_ge : y / (μ * (m : ℝ)) ≤ t₁ * Real.log t₁ := by
        rw [Real.log_exp]
        exact (le_max_right _ _).trans
          (le_mul_of_one_le_left (by linarith only [hs1])
            (Real.one_le_exp (by linarith only [hs1])))
      have hmul := mul_le_mul_of_nonneg_left hs_ge hμm.le
      rwa [mul_div_cancel₀ _ hμm.ne'] at hmul
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc ht₀_le hcont ⟨hφ0 ▸ hy, hφ1⟩
    refine ⟨WithLp.toLp 2 (fun _ : Fin m ↦ t), fun _ ↦ ht₀_pos.trans_le ht.1, ?_⟩
    rw [klBregmanGen_def]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc]
    exact hφt

/-- For `0 < μ` and `1 ≤ m`, `klBregmanGen μ '' posOrthant m ≠ Set.univ`. -/
theorem image_klBregmanGen_posOrthant_ne_univ {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} (hμ : 0 < μ) :
    klBregmanGen μ '' posOrthant m ≠ Set.univ := by
  rw [image_klBregmanGen_posOrthant hm hμ]
  intro h
  have hmem : -(μ * (m : ℝ) * Real.exp (-1)) - 1 ∈ Set.Ici (-(μ * (m : ℝ) * Real.exp (-1))) :=
    h ▸ Set.mem_univ _
  simp only [Set.mem_Ici] at hmem; linarith

/-- Itakura–Saito Bregman generator `φ₂(x) = -μ ∑_i log x_i`. -/
@[nolint defsWithUnderscore]
noncomputable def isBregmanGen {m : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -μ * ∑ i : Fin m, Real.log (x i)

/-- Definitional unfolding of `isBregmanGen`. -/
theorem isBregmanGen_def {m : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    isBregmanGen μ x = -μ * ∑ i : Fin m, Real.log (x i) := by rfl

@[simp, grind =] theorem isBregmanGen_zero_left {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    isBregmanGen 0 x = 0 := by simp [isBregmanGen_def]

/-- In zero dimension (`m = 0`), `isBregmanGen μ` vanishes at `0` by empty summation
(for `m ≥ 1`, `0 ∉ posOrthant m` lies outside `dom φ₂`). -/
theorem isBregmanGen_zero_right {m : ℕ} (hm : m = 0) (μ : ℝ) :
    isBregmanGen μ (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  subst hm; simp [isBregmanGen_def]

/-- On `posOrthant m`, `isBregmanGen μ` has gradient `(-μ / x_i)_i`. -/
theorem hasGradientAt_isBregmanGen {m : ℕ} (μ : ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ posOrthant m) :
    HasGradientAt (isBregmanGen μ) (WithLp.toLp 2 fun i : Fin m ↦ -(μ / x i)) x := by
  have hsum : isBregmanGen μ =
      fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, -μ * Real.log (z i) :=
    funext fun z ↦ by rw [isBregmanGen_def, Finset.mul_sum]
  rw [hsum]
  refine hasGradientAt_sum_coord (fun _ t ↦ -μ * Real.log t) (fun i ↦ -(μ / x i)) x fun i ↦ ?_
  convert (Real.hasDerivAt_log (hx i).ne').const_mul (-μ) using 1; ring

/-- Explicit Itakura–Saito Bregman divergence generated by `isBregmanGen μ` on `posOrthant m`. -/
theorem bregmanDivergence_isBregmanGen {m : ℕ} (μ : ℝ) {x y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ posOrthant m) (hy : y ∈ posOrthant m) :
    bregmanDivergence (isBregmanGen μ) x y =
      μ * ∑ i : Fin m, (x i / y i - Real.log (x i / y i) - 1) := by
  rw [(hasGradientAt_isBregmanGen μ hy).hasFDerivAt.bregmanDivergence_eq]
  simp only [isBregmanGen_def, toDual_apply_apply, PiLp.inner_apply, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial]
  have h1 : -μ * ∑ i : Fin m, Real.log (x i) - -μ * ∑ i : Fin m, Real.log (y i) -
      ∑ i : Fin m, (x i - y i) * -(μ / y i) =
      μ * ∑ i : Fin m, ((x i - y i) / y i - (Real.log (x i) - Real.log (y i))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_div (hx i).ne' (hy i).ne', sub_div, div_self (hy i).ne']; ring

/-- Bridge identifying `bregmanDivergence (isBregmanGen μ)` with `UnitAddTorus.itakuraSaitoDiv`. -/
theorem bregmanDivergence_isBregmanGen_eq_itakuraSaitoDiv {m : ℕ} (μ : ℝ)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ posOrthant m) (hy : y ∈ posOrthant m) :
    bregmanDivergence (isBregmanGen μ) x y =
      μ * ∑ i : Fin m, UnitAddTorus.itakuraSaitoDiv (x i) (y i) := by
  rw [bregmanDivergence_isBregmanGen μ hx hy]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (UnitAddTorus.itakuraSaitoDiv_of_pos (hx i) (hy i)).symm

/-- For `μ ≠ 0` and `1 ≤ m`, the image of `posOrthant m` under `isBregmanGen μ` is `Set.univ`. -/
theorem image_isBregmanGen_posOrthant {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} (hμ : μ ≠ 0) :
    isBregmanGen μ '' posOrthant m = Set.univ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext y; simp only [Set.mem_image, mem_posOrthant_iff, Set.mem_univ, iff_true]
  refine ⟨WithLp.toLp 2 (fun _ : Fin m ↦ Real.exp (-y / (μ * (m : ℝ)))),
    fun _ ↦ Real.exp_pos _, ?_⟩
  rw [isBregmanGen_def]
  simp only [Real.log_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hμ, hm_ne]

/-- Scaled Euclidean Bregman generator `φ₃(x) = (μ / 2) ‖x‖^2`. -/
@[nolint defsWithUnderscore]
noncomputable def euclidBregmanGen {m : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (μ / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `euclidBregmanGen`. -/
theorem euclidBregmanGen_def {m : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    euclidBregmanGen μ x = (μ / 2) * ‖x‖ ^ 2 := by rfl

@[simp, grind =] theorem euclidBregmanGen_zero_left {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    euclidBregmanGen 0 x = 0 := by simp [euclidBregmanGen_def]

@[simp, grind =] theorem euclidBregmanGen_zero_right {m : ℕ} (μ : ℝ) :
    euclidBregmanGen μ (0 : EuclideanSpace ℝ (Fin m)) = 0 := by simp [euclidBregmanGen_def]

/-- Everywhere on `EuclideanSpace ℝ (Fin m)`, `euclidBregmanGen μ` has gradient `μ • x`. -/
theorem hasGradientAt_euclidBregmanGen {m : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (euclidBregmanGen μ) (μ • x) x := by
  have heq : euclidBregmanGen μ = fun y : EuclideanSpace ℝ (Fin m) ↦ μ / 2 * ‖y‖ ^ 2 + 0 :=
    funext fun y ↦ by simp [euclidBregmanGen_def]
  rw [heq]; exact TauCeti.hasGradientAt_mul_norm_sq_add μ 0 x

/-- Exact gradient formula `∇ (euclidBregmanGen μ) x = μ • x`. -/
@[simp, grind =] theorem gradient_euclidBregmanGen {m : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ∇ (euclidBregmanGen μ) x = μ • x :=
  (hasGradientAt_euclidBregmanGen μ x).gradient

/-- Whenever `μ ≠ 1` and `x ≠ 0`, `∇ (euclidBregmanGen μ) x ≠ x`. -/
theorem gradient_euclidBregmanGen_ne_self {m : ℕ} {μ : ℝ} (hμ : μ ≠ 1)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    ∇ (euclidBregmanGen μ) x ≠ x := by
  rw [gradient_euclidBregmanGen]; intro heq
  rcases smul_eq_zero.mp (show (μ - 1) • x = 0 by rw [sub_smul, one_smul, heq, sub_self]) with h | h
  · exact hμ (sub_eq_zero.mp h)
  · exact hx h

/-- The Bregman divergence generated by `euclidBregmanGen μ` is `(μ / 2) ‖x - y‖^2`. -/
@[simp, grind =] theorem bregmanDivergence_euclidBregmanGen {m : ℕ} (μ : ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    bregmanDivergence (euclidBregmanGen μ) x y = (μ / 2) * ‖x - y‖ ^ 2 := by
  have heq : euclidBregmanGen μ = fun z : EuclideanSpace ℝ (Fin m) ↦ μ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    funext fun z ↦ by rw [euclidBregmanGen_def]; ring
  rw [heq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]; ring

/-- For `0 < μ` and `1 ≤ m`, the image of `Set.univ` under `euclidBregmanGen μ` is `[0, +∞)`. -/
theorem image_euclidBregmanGen_univ {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} (hμ : 0 < μ) :
    euclidBregmanGen μ '' (Set.univ : Set (EuclideanSpace ℝ (Fin m))) = Set.Ici 0 := by
  ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ici]
  refine ⟨by rintro ⟨x, rfl⟩; rw [euclidBregmanGen_def]; positivity, fun hy ↦ ?_⟩
  let i₀ : Fin m := ⟨0, hm⟩
  refine ⟨WithLp.toLp 2 (fun i : Fin m ↦ if i = i₀ then Real.sqrt (2 * y / μ) else 0), ?_⟩
  rw [euclidBregmanGen_def, norm_sq_eq_sum, Finset.sum_eq_single i₀]
  · simp only [↓reduceIte]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hμ.ne']
  · intro i _ hi; simp [hi]
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀

/-- Global `μ`-strong convexity of `euclidBregmanGen μ` on `Set.univ`. -/
theorem strongConvexOn_euclidBregmanGen {m : ℕ} (μ : ℝ) :
    StrongConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin m))) μ (euclidBregmanGen μ) := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun z _ ↦ (hasGradientAt_euclidBregmanGen μ z).hasFDerivAt.hasFDerivWithinAt)]
  intro x _ y _
  have hb := bregmanDivergence_euclidBregmanGen μ x y
  rw [(hasGradientAt_euclidBregmanGen μ y).hasFDerivAt.bregmanDivergence_eq] at hb; linarith

/-- For `1 ≤ m`, `euclidBregmanGen μ` is `1`-strongly convex on `Set.univ` iff `1 ≤ μ`. -/
theorem strongConvexOn_one_euclidBregmanGen_iff {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} :
    StrongConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin m))) 1 (euclidBregmanGen μ) ↔ 1 ≤ μ := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun z _ ↦ (hasGradientAt_euclidBregmanGen μ z).hasFDerivAt.hasFDerivWithinAt)]
  constructor
  · intro h
    let i₀ : Fin m := ⟨0, hm⟩
    let e₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else 0)
    have he₀ : ‖e₀‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum, Finset.sum_eq_single i₀]
      · simp [e₀]
      · intro i _ hi; simp [e₀, hi]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    have h1 := h e₀ (mem_univ _) 0 (mem_univ _)
    have hb := bregmanDivergence_euclidBregmanGen μ e₀ 0
    rw [(hasGradientAt_euclidBregmanGen μ 0).hasFDerivAt.bregmanDivergence_eq] at hb
    simp only [sub_zero, he₀, mul_one] at h1 hb; linarith
  · intro hμ x _ y _
    have hb := bregmanDivergence_euclidBregmanGen μ x y
    rw [(hasGradientAt_euclidBregmanGen μ y).hasFDerivAt.bregmanDivergence_eq] at hb
    nlinarith [sq_nonneg ‖x - y‖]

/-! ### Failure of global strong convexity on `posOrthant` and repaired box bounds -/

private lemma coord_bump_pair {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    ∃ x y : EuclideanSpace ℝ (Fin m), x ∈ posOrthant m ∧ y ∈ posOrthant m ∧
      ‖x - y‖ ^ 2 = 1 ∧
      (∀ F : ℝ → ℝ → ℝ, F 1 1 = 0 → ∑ i : Fin m, F (x i) (y i) = F (t + 1) t) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if i = i₀ then t else 1)
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if i = i₀ then t + 1 else 1)
  refine ⟨x, y, fun i ↦ by simp only [x]; split_ifs <;> linarith,
    fun i ↦ by simp only [y]; split_ifs <;> linarith, ?_, fun F hF ↦ ?_⟩
  · rw [norm_sq_eq_sum, Finset.sum_eq_single i₀]
    · simp [x, y]
    · intro i _ hi; simp [x, y, hi]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  · rw [Finset.sum_eq_single i₀]
    · simp [x, y]
    · intro i _ hi; simp [x, y, hi, hF]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀

/-- On `posOrthant m` (`1 ≤ m`), `klBregmanGen μ` is not `θ`-strongly convex for any `μ : ℝ` and
`θ > 0`. -/
theorem not_strongConvexOn_posOrthant_klBregmanGen {m : ℕ} (hm : 1 ≤ m) (μ : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ¬ StrongConvexOn (posOrthant m) θ (klBregmanGen μ) := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_posOrthant m)
    (fun z hz ↦ (hasGradientAt_klBregmanGen μ hz).hasFDerivAt.hasFDerivWithinAt)]
  intro hsc
  set t : ℝ := max 1 (|μ| / θ + 1)
  have ht_pos : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have ht_gt : |μ| / θ < t := by linarith [le_max_right 1 (|μ| / θ + 1)]
  obtain ⟨x, y, hx, hy, hnorm, hsum⟩ := coord_bump_pair hm ht_pos
  have htan := hsc x hx y hy
  have hbreg := bregmanDivergence_klBregmanGen_eq_klDivergenceScalar μ hx hy
  rw [(hasGradientAt_klBregmanGen μ hy).hasFDerivAt.bregmanDivergence_eq,
    hsum Optimization.klDivergenceScalar (Optimization.klDivergenceScalar_self 1)] at hbreg
  have hkl0 : 0 ≤ Optimization.klDivergenceScalar (t + 1) t :=
    Optimization.klDivergenceScalar_nonneg (by linarith) ht_pos
  have hkl_le : Optimization.klDivergenceScalar (t + 1) t ≤ 1 / (2 * t) := by
    have h := Optimization.klDivergenceScalar_le_half_inv_mul_sq
      (a := t + 1) (b := t) (m := t) ht_pos (by linarith) le_rfl
    have heq : (t⁻¹ / 2) * (t - (t + 1)) ^ 2 = 1 / (2 * t) := by field_simp [ht_pos.ne']; ring
    linarith
  have hprod : μ * Optimization.klDivergenceScalar (t + 1) t ≤ |μ| / (2 * t) :=
    (mul_le_mul_of_nonneg_right (le_abs_self μ) hkl0).trans
      ((mul_le_mul_of_nonneg_left hkl_le (abs_nonneg μ)).trans_eq (by ring))
  have hlt : |μ| / (2 * t) < θ / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith [(div_lt_iff₀ hθ).mp ht_gt]
  rw [hnorm, mul_one] at htan; linarith

/-- On `posOrthant m` (`1 ≤ m`), `isBregmanGen μ` is not `θ`-strongly convex for any `μ : ℝ` and
`θ > 0`. -/
theorem not_strongConvexOn_posOrthant_isBregmanGen {m : ℕ} (hm : 1 ≤ m) (μ : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ¬ StrongConvexOn (posOrthant m) θ (isBregmanGen μ) := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_posOrthant m)
    (fun z hz ↦ (hasGradientAt_isBregmanGen μ hz).hasFDerivAt.hasFDerivWithinAt)]
  intro hsc
  set t : ℝ := max 1 (2 * |μ| / θ + 1)
  have ht_pos : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have ht_gt : 2 * |μ| / θ < t := by linarith [le_max_right 1 (2 * |μ| / θ + 1)]
  obtain ⟨x, y, hx, hy, hnorm, hsum⟩ := coord_bump_pair hm ht_pos
  have htan := hsc x hx y hy
  have hbreg := bregmanDivergence_isBregmanGen_eq_itakuraSaitoDiv μ hx hy
  rw [(hasGradientAt_isBregmanGen μ hy).hasFDerivAt.bregmanDivergence_eq,
    hsum UnitAddTorus.itakuraSaitoDiv (UnitAddTorus.itakuraSaitoDiv_self 1)] at hbreg
  have ht1_pos : 0 < t + 1 := by linarith
  have his0 : 0 ≤ UnitAddTorus.itakuraSaitoDiv (t + 1) t := le_trans (by positivity)
    (UnitAddTorus.sq_sub_div_two_mul_max_sq_le_itakuraSaitoDiv ht1_pos ht_pos)
  have his_le : UnitAddTorus.itakuraSaitoDiv (t + 1) t ≤ 1 / t := by
    rw [UnitAddTorus.itakuraSaitoDiv_of_pos ht1_pos ht_pos]
    have hlog : 0 ≤ Real.log ((t + 1) / t) :=
      Real.log_nonneg ((one_le_div ht_pos).mpr (by linarith))
    have hdiv : (t + 1) / t - 1 = 1 / t := by field_simp [ht_pos.ne']; ring
    linarith
  have hprod : μ * UnitAddTorus.itakuraSaitoDiv (t + 1) t ≤ |μ| / t :=
    (mul_le_mul_of_nonneg_right (le_abs_self μ) his0).trans
      ((mul_le_mul_of_nonneg_left his_le (abs_nonneg μ)).trans_eq (by ring))
  have hlt : |μ| / t < θ / 2 := by
    rw [div_lt_div_iff₀ ht_pos zero_lt_two]
    linarith [(div_lt_iff₀ hθ).mp ht_gt]
  rw [hnorm, mul_one] at htan; linarith

private lemma strongConvexOn_klBregmanGen_of_subset_Ioc {m : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : Convex ℝ s) {B : ℝ}
    (hB_sub : ∀ x ∈ s, ∀ i : Fin m, x i ∈ Set.Ioc 0 B) {μ : ℝ} (hμ : 0 < μ) (hB : 0 < B) :
    StrongConvexOn s (μ / B) (klBregmanGen μ) := by
  have hs_pos : ∀ x ∈ s, x ∈ posOrthant m := fun x hx i ↦ (hB_sub x hx i).1
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt hs
    (fun z hz ↦ (hasGradientAt_klBregmanGen μ (hs_pos z hz)).hasFDerivAt.hasFDerivWithinAt)]
  intro x hx y hy
  have hbreg := bregmanDivergence_klBregmanGen_eq_klDivergenceScalar μ (hs_pos x hx) (hs_pos y hy)
  rw [(hasGradientAt_klBregmanGen μ (hs_pos y hy)).hasFDerivAt.bregmanDivergence_eq] at hbreg
  have hsum : (B⁻¹ / 2) * ‖x - y‖ ^ 2 ≤
      ∑ i : Fin m, Optimization.klDivergenceScalar (x i) (y i) := by
    rw [norm_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := Optimization.klDivergenceScalar_ge_half_inv_mul_sq (hB_sub x hx i).1.le
      (hB_sub x hx i).2 (hB_sub y hy i).1 (hB_sub y hy i).2
    simpa [PiLp.sub_apply, sub_sq_comm] using h
  have hmul := mul_le_mul_of_nonneg_left hsum hμ.le
  have hmod : μ * ((B⁻¹ / 2) * ‖x - y‖ ^ 2) = (μ / B) / 2 * ‖x - y‖ ^ 2 := by field_simp [hB.ne']
  linarith

private lemma strongConvexOn_isBregmanGen_of_subset_Ioc {m : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : Convex ℝ s) {B : ℝ}
    (hB_sub : ∀ x ∈ s, ∀ i : Fin m, x i ∈ Set.Ioc 0 B) {μ : ℝ} (hμ : 0 < μ) (hB : 0 < B) :
    StrongConvexOn s (μ / B ^ 2) (isBregmanGen μ) := by
  have hs_pos : ∀ x ∈ s, x ∈ posOrthant m := fun x hx i ↦ (hB_sub x hx i).1
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt hs
    (fun z hz ↦ (hasGradientAt_isBregmanGen μ (hs_pos z hz)).hasFDerivAt.hasFDerivWithinAt)]
  intro x hx y hy
  have hbreg := bregmanDivergence_isBregmanGen_eq_itakuraSaitoDiv μ (hs_pos x hx) (hs_pos y hy)
  rw [(hasGradientAt_isBregmanGen μ (hs_pos y hy)).hasFDerivAt.bregmanDivergence_eq] at hbreg
  have hsum : (1 / (2 * B ^ 2)) * ‖x - y‖ ^ 2 ≤
      ∑ i : Fin m, UnitAddTorus.itakuraSaitoDiv (x i) (y i) := by
    rw [norm_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmax_pos : 0 < max (x i) (y i) := lt_of_lt_of_le (hB_sub x hx i).1 (le_max_left _ _)
    have hsq : max (x i) (y i) ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ hmax_pos.le (max_le (hB_sub x hx i).2 (hB_sub y hy i).2) 2
    have hc := (div_le_div_of_nonneg_left (sq_nonneg (x i - y i)) (by positivity)
      (show 2 * max (x i) (y i) ^ 2 ≤ 2 * B ^ 2 by linarith)).trans
      (UnitAddTorus.sq_sub_div_two_mul_max_sq_le_itakuraSaitoDiv
        (hB_sub x hx i).1 (hB_sub y hy i).1)
    simp only [PiLp.sub_apply]; linarith [show 1 / (2 * B ^ 2) * (x i - y i) ^ 2 =
      (x i - y i) ^ 2 / (2 * B ^ 2) by ring]
  have hmul := mul_le_mul_of_nonneg_left hsum hμ.le
  have hmod : μ * (1 / (2 * B ^ 2) * ‖x - y‖ ^ 2) = (μ / B ^ 2) / 2 * ‖x - y‖ ^ 2 := by
    field_simp [hB.ne']
  linarith

/-- On `(0, B)^m` (`0 < μ`, `0 < B`), `klBregmanGen μ` is `(μ / B)`-strongly convex. -/
theorem strongConvexOn_Ioo_klBregmanGen {m : ℕ} {μ B : ℝ} (hμ : 0 < μ) (hB : 0 < B) :
    StrongConvexOn {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Ioo 0 B}
      (μ / B) (klBregmanGen μ) :=
  strongConvexOn_klBregmanGen_of_subset_Ioc (convex_coord_set (convex_Ioo 0 B))
    (fun _ hx i ↦ ⟨(hx i).1, (hx i).2.le⟩) hμ hB

/-- On `[a, B]^m` (`0 < μ`, `0 < a ≤ B`), `klBregmanGen μ` is `(μ / B)`-strongly convex. -/
theorem strongConvexOn_Icc_klBregmanGen {m : ℕ} {μ a B : ℝ} (hμ : 0 < μ)
    (ha : 0 < a) (haB : a ≤ B) :
    StrongConvexOn {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc a B}
      (μ / B) (klBregmanGen μ) :=
  strongConvexOn_klBregmanGen_of_subset_Ioc (convex_coord_set (convex_Icc a B))
    (fun _ hx i ↦ ⟨ha.trans_le (hx i).1, (hx i).2⟩) hμ (ha.trans_le haB)

/-- On `(0, B)^m` (`0 < μ`, `0 < B`), `isBregmanGen μ` is `(μ / B^2)`-strongly convex. -/
theorem strongConvexOn_Ioo_isBregmanGen {m : ℕ} {μ B : ℝ} (hμ : 0 < μ) (hB : 0 < B) :
    StrongConvexOn {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Ioo 0 B}
      (μ / B ^ 2) (isBregmanGen μ) :=
  strongConvexOn_isBregmanGen_of_subset_Ioc (convex_coord_set (convex_Ioo 0 B))
    (fun _ hx i ↦ ⟨(hx i).1, (hx i).2.le⟩) hμ hB

/-- On `[a, B]^m` (`0 < μ`, `0 < a ≤ B`), `isBregmanGen μ` is `(μ / B^2)`-strongly convex. -/
theorem strongConvexOn_Icc_isBregmanGen {m : ℕ} {μ a B : ℝ} (hμ : 0 < μ)
    (ha : 0 < a) (haB : a ≤ B) :
    StrongConvexOn {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc a B}
      (μ / B ^ 2) (isBregmanGen μ) :=
  strongConvexOn_isBregmanGen_of_subset_Ioc (convex_coord_set (convex_Icc a B))
    (fun _ hx i ↦ ⟨ha.trans_le (hx i).1, (hx i).2⟩) hμ (ha.trans_le haB)

/-! ### Box constraint, generator regularity at `μ = 36`, splitting, and subproblems -/

/-- The compact box constraint set `C = [1, 3]^m`. -/
@[nolint defsWithUnderscore]
def qfpBox (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i : Fin m, x i ∈ Set.Icc (1 : ℝ) 3}

/-- Definitional unfolding of `qfpBox`. -/
theorem qfpBox_def (m : ℕ) :
    qfpBox m = {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i ∈ Set.Icc (1 : ℝ) 3} := by rfl

@[simp, grind =] theorem mem_qfpBox_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ qfpBox m ↔ ∀ i : Fin m, x i ∈ Set.Icc (1 : ℝ) 3 := by rfl

/-- `qfpBox m = [1, 3]^m` is convex. -/
theorem convex_qfpBox (m : ℕ) : Convex ℝ (qfpBox m) := convex_coord_set (convex_Icc 1 3)

/-- `qfpBox m` is contained in `posOrthant m`. -/
theorem qfpBox_subset_posOrthant (m : ℕ) : qfpBox m ⊆ posOrthant m :=
  fun _ hx i ↦ zero_lt_one.trans_le (hx i).1

private lemma strongConvexOn_le_modulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {θ₁ θ₂ : ℝ} {f : E → ℝ} (h : StrongConvexOn s θ₂ f) (hθ : θ₁ ≤ θ₂) :
    StrongConvexOn s θ₁ f :=
  ⟨h.1, fun x hx y hy a b ha hb hab ↦ by
    have h2 := h.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h2 ⊢
    have hle : a * b * (θ₁ / 2 * ‖x - y‖ ^ 2) ≤ a * b * (θ₂ / 2 * ‖x - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
        (mul_nonneg ha hb)
    linarith⟩

/-- At `μ = 36`, `klBregmanGen 36`, `isBregmanGen 36`, and `euclidBregmanGen 36` are `12`-, `4`-,
and `36`-strongly convex on `qfpBox m`, hence all three are `1`-strongly convex on `qfpBox m`. -/
theorem strongConvexOn_qfpBox_generators_36 (m : ℕ) :
    StrongConvexOn (qfpBox m) 12 (klBregmanGen 36) ∧
      StrongConvexOn (qfpBox m) 4 (isBregmanGen 36) ∧
      StrongConvexOn (qfpBox m) 36 (euclidBregmanGen 36) ∧
      StrongConvexOn (qfpBox m) 1 (klBregmanGen 36) ∧
      StrongConvexOn (qfpBox m) 1 (isBregmanGen 36) ∧
      StrongConvexOn (qfpBox m) 1 (euclidBregmanGen 36) := by
  have hkl : StrongConvexOn (qfpBox m) 12 (klBregmanGen 36) := by
    rw [qfpBox_def]
    convert strongConvexOn_Icc_klBregmanGen (m := m) (μ := 36) (a := 1) (B := 3)
      (by norm_num) zero_lt_one (by norm_num) using 2; norm_num
  have his : StrongConvexOn (qfpBox m) 4 (isBregmanGen 36) := by
    rw [qfpBox_def]
    convert strongConvexOn_Icc_isBregmanGen (m := m) (μ := 36) (a := 1) (B := 3)
      (by norm_num) zero_lt_one (by norm_num) using 2; norm_num
  have heu : StrongConvexOn (qfpBox m) 36 (euclidBregmanGen 36) :=
    ⟨convex_qfpBox m, fun _ _ _ _ _ _ ha hb hab ↦
      (strongConvexOn_euclidBregmanGen 36).2 (mem_univ _) (mem_univ _) ha hb hab⟩
  exact ⟨hkl, his, heu, strongConvexOn_le_modulus hkl (by norm_num),
    strongConvexOn_le_modulus his (by norm_num), strongConvexOn_le_modulus heu (by norm_num)⟩

private lemma abs_log_sub_le_of_one_le {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| := by
  have aux : ∀ {s t : ℝ}, 1 ≤ s → s ≤ t → Real.log t - Real.log s ≤ t - s := by
    intro s t hs hst
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    have ht0 : 0 < t := hs0.trans_le hst
    have hlog := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
    rw [Real.log_div ht0.ne' hs0.ne'] at hlog
    have hdiv : t / s - 1 ≤ t - s :=
      sub_le_iff_le_add.mpr ((div_le_iff₀ hs0).mpr (by nlinarith))
    linarith
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (zero_lt_one.trans_le hu) huv)),
      abs_of_nonpos (sub_nonpos.mpr huv)]; linarith [aux hu huv]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le hv) hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]; exact aux hv hvu

/-- At `μ = 36`, `∇ (klBregmanGen 36)`, `∇ (isBregmanGen 36)`, and `∇ (euclidBregmanGen 36)` are
`36`-Lipschitz continuous on `qfpBox m`. -/
theorem lipschitzOnWith_gradient_qfpBox_generators_36 (m : ℕ) :
    LipschitzOnWith 36 (∇ (klBregmanGen (m := m) 36)) (qfpBox m) ∧
      LipschitzOnWith 36 (∇ (isBregmanGen (m := m) 36)) (qfpBox m) ∧
      LipschitzOnWith 36 (∇ (euclidBregmanGen (m := m) 36)) (qfpBox m) := by
  refine ⟨LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_,
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
  · rw [dist_eq_norm, dist_eq_norm,
      (hasGradientAt_klBregmanGen 36 (qfpBox_subset_posOrthant m hx)).gradient,
      (hasGradientAt_klBregmanGen 36 (qfpBox_subset_posOrthant m hy)).gradient]
    have hsq : ‖WithLp.toLp 2 (fun i : Fin m ↦ (36 : ℝ) * (1 + Real.log (x i))) -
        WithLp.toLp 2 (fun i : Fin m ↦ (36 : ℝ) * (1 + Real.log (y i)))‖ ^ 2 ≤
        ((36 : ℝ) * ‖x - y‖) ^ 2 := by
      rw [mul_pow, norm_sq_eq_sum, norm_sq_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply]
      have hsq_i := sq_le_sq.mpr (abs_log_sub_le_of_one_le (hx i).1 (hy i).1)
      nlinarith
    change _ ≤ (36 : ℝ) * ‖x - y‖
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
  · rw [dist_eq_norm, dist_eq_norm,
      (hasGradientAt_isBregmanGen 36 (qfpBox_subset_posOrthant m hx)).gradient,
      (hasGradientAt_isBregmanGen 36 (qfpBox_subset_posOrthant m hy)).gradient]
    have hsq : ‖WithLp.toLp 2 (fun i : Fin m ↦ -((36 : ℝ) / x i)) -
        WithLp.toLp 2 (fun i : Fin m ↦ -((36 : ℝ) / y i))‖ ^ 2 ≤ ((36 : ℝ) * ‖x - y‖) ^ 2 := by
      rw [mul_pow, norm_sq_eq_sum, norm_sq_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply]
      have hx0 : 0 < x i := zero_lt_one.trans_le (hx i).1
      have hy0 : 0 < y i := zero_lt_one.trans_le (hy i).1
      have hxy1 : 1 ≤ x i * y i := one_le_mul_of_one_le_of_one_le (hx i).1 (hy i).1
      have hdiff : (-((36 : ℝ) / x i) - -((36 : ℝ) / y i)) ^ 2 =
          36 ^ 2 * (x i - y i) ^ 2 / (x i * y i) ^ 2 := by field_simp [hx0.ne', hy0.ne']; ring
      rw [hdiff]; exact div_le_self (by positivity) (by nlinarith)
    change _ ≤ (36 : ℝ) * ‖x - y‖
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
  · rw [dist_eq_norm, dist_eq_norm, gradient_euclidBregmanGen, gradient_euclidBregmanGen,
      ← smul_sub, norm_smul]; simp

end Papers.arxiv_2306_07614

end
