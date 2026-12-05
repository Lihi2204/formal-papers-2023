module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman alternating structure-adapted proximal gradient descent algorithm for
   nonconvex and nonsmooth problems", arXiv:2306.04208 (v1), https://arxiv.org/abs/2306.04208.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2306_04208.Traces
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bregman Distance Generators and Nonconvex Quadratic Programming

Formalizes Section 4 Bregman generators (lines 1151–1160) and Section 4.1 Nonconvex Quadratic
Programming (`\label{sect4}`, eqs. `(4.1)`–`(4.3)`, lines 1161–1223) of Chenzheng Guo and Jing Zhao
(`arXiv:2306.04208v1`). Section 4.2 is in `Papers.arxiv_2306_04208.LogisticRegression`.

## Main declarations (`ABPLM.tex`, lines 1151–1223)

- Bregman generators: `posOrthant`, `itakuraSaitoPotential`, `hasGradientAt_itakuraSaitoPotential`,
  `erealBregmanDiv_itakuraSaitoPotential`, `isExtendedConvex_itakuraSaitoPotential`,
  `strongConvexOn_itakuraSaitoPotential_box`, `sqEuclideanPotential`,
  `range_sqEuclideanPotential`, `gradient_sqEuclideanPotential` (restoring `γ` on line 1158),
  `bregmanDivergence_sqEuclideanPotential`, `strongConvexOn_sqEuclideanPotential`.
- Nonconvex QP (`(4.1)`–`(4.3)`): `qpF`, `qpG`, `qpQ`, `isMinOn_qpG_iff_split`, `gradient_qpG`,
  `norm_gradient_qpG_sub_le`, `isMinOn_qp_xSubproblemObj_iff`,
  `existsUnique_isMinOn_qp_ySubproblemObj`, `isBregmanSplitting_qp`,
  `isRegularCoupledSplitting_qp`, `not_convexOn_qpWitnessG`, `qp_nonconvex_kl_witness`.
-/

public section

namespace Papers.arxiv_2306_04208

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev Joint (n m : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))

section BregmanGenerators

/-- Positive orthant `ℝᵐ_{++} = {x ∈ ℝᵐ | ∀ i, 0 < x i}` (Section 4, line 1152). -/
def posOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i, 0 < x i}
theorem posOrthant_def (m : ℕ) : posOrthant m = {x | ∀ i, 0 < x i} := by rfl
@[simp, grind =] theorem mem_posOrthant_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ posOrthant m ↔ ∀ i, 0 < x i := by rfl

/-- Openness and convexity of `posOrthant m`. -/
theorem isOpen_posOrthant (m : ℕ) : IsOpen (posOrthant m) :=
  (show posOrthant m = ⋂ i : Fin m, {x : Euc m | 0 < x i} by ext x; simp [posOrthant_def]) ▸
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
theorem convex_posOrthant (m : ℕ) : Convex ℝ (posOrthant m) := by
  intro x hx y hy a b ha hb hab i; change 0 < a * x i + b * y i
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)

/-- **Itakura–Saito Bregman potential** `φ₁(x) = -γ ∑ᵢ ln xᵢ` on `posOrthant m` and `+∞` outside. -/
noncomputable def itakuraSaitoPotential {m : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : EReal :=
  if ∀ i, 0 < x i then (((-γ * ∑ i, Real.log (x i)) : ℝ) : EReal) else ⊤
theorem itakuraSaitoPotential_def {m : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    itakuraSaitoPotential γ x =
      if ∀ i, 0 < x i then (((-γ * ∑ i, Real.log (x i)) : ℝ) : EReal) else ⊤ := by rfl
theorem itakuraSaitoPotential_ne_bot {m : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    itakuraSaitoPotential γ x ≠ ⊥ := by
  rw [itakuraSaitoPotential_def]; split_ifs
  exacts [EReal.coe_ne_bot _, fun h ↦ EReal.coe_ne_top (0 : ℝ) (top_unique (h ▸ bot_le))]
@[simp] theorem effDom_itakuraSaitoPotential {m : ℕ} (γ : ℝ) :
    effDom (itakuraSaitoPotential (m := m) γ) = posOrthant m := by
  ext x; rw [mem_effDom_iff, itakuraSaitoPotential_def, mem_posOrthant_iff]; split_ifs with h
  exacts [iff_of_true (EReal.coe_ne_top _) h, iff_of_false (fun hc ↦ hc rfl) h]
theorem toReal_itakuraSaitoPotential_of_mem {m : ℕ} (γ : ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ posOrthant m) : (itakuraSaitoPotential γ x).toReal = -γ * ∑ i, Real.log (x i) := by
  rw [itakuraSaitoPotential_def]; split_ifs with h; exacts [EReal.toReal_coe _, absurd hx h]

/-- On `posOrthant m` (`0 < m`, `0 < γ`), the real values of `itakuraSaitoPotential γ` span `ℝ`. -/
theorem range_itakuraSaitoPotential_posOrthant {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) :
    (fun x : EuclideanSpace ℝ (Fin m) ↦ (itakuraSaitoPotential γ x).toReal) '' posOrthant m =
      Set.univ := by
  ext r; simp only [Set.mem_image, Set.mem_univ, iff_true]; let i₀ : Fin m := ⟨0, hm⟩
  let x : Euc m := WithLp.toLp 2 (fun i ↦ if i = i₀ then Real.exp (-r / γ) else 1)
  have hx : x ∈ posOrthant m := fun i ↦ by dsimp [x]; split_ifs <;> positivity
  refine ⟨x, hx, ?_⟩; rw [toReal_itakuraSaitoPotential_of_mem γ hx, Finset.sum_eq_single i₀
    (fun i _ hi ↦ by simp [x, hi]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
  simp only [x, ↓reduceIte, Real.log_exp]; field_simp [hγ.ne']

/-- Gradient `∇φ₁(x) = (-γ / x₁, …, -γ / xₘ)` on `posOrthant m` (line 1154). -/
theorem hasGradientAt_itakuraSaitoPotential {m : ℕ} (γ : ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ posOrthant m) : HasGradientAt (fun z ↦ (itakuraSaitoPotential γ z).toReal)
      (WithLp.toLp 2 fun i ↦ -γ / x i) x := by
  let proj : Fin m → Euc m →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hlog : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasFDerivAt (fun z : Euc m ↦ Real.log (z i)) ((x i)⁻¹ • proj i) x := fun i _ ↦
    (show (fun z : Euc m ↦ Real.log (z i)) = Real.log ∘ proj i from rfl) ▸
      ((Real.hasDerivAt_log (hx i).ne').comp_hasFDerivAt x (proj i).hasFDerivAt).congr_fderiv
        (by ext v; simp [proj])
  have hev : (fun z ↦ (itakuraSaitoPotential γ z).toReal) =ᶠ[𝓝 x]
      fun z : Euc m ↦ -γ * ∑ i, Real.log (z i) := by
    filter_upwards [(isOpen_posOrthant m).mem_nhds hx] with z hz
    exact toReal_itakuraSaitoPotential_of_mem γ hz
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((HasFDerivAt.fun_sum hlog).const_mul (-γ)).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v; simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, proj]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hp : (EuclideanSpace.proj i) v = v i := rfl; rw [hp]; ring
theorem gradient_itakuraSaitoPotential {m : ℕ} (γ : ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ posOrthant m) : gradient (fun z ↦ (itakuraSaitoPotential γ z).toReal) x =
      WithLp.toLp 2 fun i ↦ -γ / x i := (hasGradientAt_itakuraSaitoPotential γ hx).gradient

/-- **Itakura–Saito Bregman divergence** `D_{φ₁}(x, y) = γ ∑ᵢ (xᵢ / yᵢ - ln(xᵢ / yᵢ) - 1)`. -/
theorem erealBregmanDiv_itakuraSaitoPotential {m : ℕ} (γ : ℝ) {x y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ posOrthant m) (hy : y ∈ posOrthant m) :
    Optimization.erealBregmanDiv (itakuraSaitoPotential γ) x y =
      γ * ∑ i, (x i / y i - Real.log (x i / y i) - 1) := by
  rw [erealBregmanDiv_eq_sub_inner_gradient
    (hasGradientAt_itakuraSaitoPotential γ hy).differentiableAt x,
    toReal_itakuraSaitoPotential_of_mem γ hx, toReal_itakuraSaitoPotential_of_mem γ hy,
    gradient_itakuraSaitoPotential γ hy, PiLp.inner_apply]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  have hterm : ∀ i : Fin m, (x i - y i) * (-γ / y i) = -γ * (x i / y i - 1) :=
    fun i ↦ by have hyi : y i ≠ 0 := (hy i).ne'; field_simp [hyi]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : (∑ i : Fin m, Real.log (x i)) - (∑ i : Fin m, Real.log (y i)) =
      ∑ i : Fin m, Real.log (x i / y i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Real.log_div (hx i).ne' (hy i).ne').symm
  have hrhs : γ * ∑ i : Fin m, (x i / y i - Real.log (x i / y i) - 1) =
      γ * ∑ i : Fin m, (x i / y i - 1) - γ * ∑ i : Fin m, Real.log (x i / y i) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (γ * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [hrhs, ← hsum]; ring

/-- Convexity of the Itakura–Saito potential on `posOrthant m` for `0 ≤ γ`. -/
theorem isExtendedConvex_itakuraSaitoPotential {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    IsExtendedConvex (itakuraSaitoPotential (m := m) γ) := by
  rw [isExtendedConvex_iff, effDom_itakuraSaitoPotential]
  refine ⟨itakuraSaitoPotential_ne_bot γ, convex_posOrthant m, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1d := strictConcaveOn_log_Ioi.concaveOn.neg; dsimp only
  rw [toReal_itakuraSaitoPotential_of_mem γ (convex_posOrthant m hx hy ha hb hab),
    toReal_itakuraSaitoPotential_of_mem γ hx, toReal_itakuraSaitoPotential_of_mem γ hy]
  have hm := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    h1d.2 (hx i) (hy i) ha hb hab) hγ
  simp only [smul_eq_mul, Pi.neg_apply, PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_neg_distrib] at hm ⊢; linarith

private lemma convexOn_neg_log_sub_sq_Ioc {R : ℝ} (hR : 0 < R) :
    ConvexOn ℝ (Set.Ioc 0 R) (fun t : ℝ ↦ -Real.log t - (1 / (2 * R ^ 2)) * t ^ 2) := by
  let ψ : ℝ → ℝ := fun t ↦ -Real.log t - (1 / (2 * R ^ 2)) * t ^ 2
  have hhd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ (-t⁻¹ - t / R ^ 2) t := fun t ht ↦
    (Real.hasDerivAt_log ht.ne').neg.sub <|
      ((hasDerivAt_pow 2 t).const_mul (1 / (2 * R ^ 2))).congr_deriv (by field_simp [hR.ne']; ring)
  refine MonotoneOn.convexOn_of_deriv (convex_Ioc 0 R)
    (fun t ht ↦ (hhd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hhd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
    fun s hs t ht hst ↦ ?_
  have hs' := interior_subset hs; have ht' := interior_subset ht
  rw [(hhd s hs'.1).deriv, (hhd t ht'.1).deriv]
  have hsub : (-t⁻¹ - t / R ^ 2) - (-s⁻¹ - s / R ^ 2) =
      (t - s) * (R ^ 2 - s * t) / (s * t * R ^ 2) := by
    have := hs'.1.ne'; have := ht'.1.ne'; have := hR.ne'; field_simp; ring
  have hnn : 0 ≤ (t - s) * (R ^ 2 - s * t) / (s * t * R ^ 2) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hst) (by nlinarith [hs'.1, hs'.2, ht'.1, ht'.2]))
      (mul_pos (mul_pos hs'.1 ht'.1) (sq_pos_of_pos hR)).le
  linarith

/-- `(γ / R ^ 2)`-strong convexity of `itakuraSaitoPotential γ` on `(0, R]ᵐ` (`0 ≤ γ`, `0 < R`). -/
theorem strongConvexOn_itakuraSaitoPotential_box {m : ℕ} {γ R : ℝ} (hγ : 0 ≤ γ) (hR : 0 < R) :
    StrongConvexOn {x : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < x i ∧ x i ≤ R} (γ / R ^ 2)
      (fun z ↦ (itakuraSaitoPotential γ z).toReal) := by
  let B : Set (Euc m) := {x | ∀ i, 0 < x i ∧ x i ≤ R}
  have hB : Convex ℝ B := fun x hx y hy a b ha hb hab i ↦
    ⟨convex_posOrthant m (fun j ↦ (hx j).1) (fun j ↦ (hy j).1) ha hb hab i,
      by change a * x i + b * y i ≤ R; nlinarith [(hx i).2, (hy i).2, hab]⟩
  have hval : ∀ z ∈ B, (itakuraSaitoPotential γ z).toReal - (γ / R ^ 2 / 2) * ‖z‖ ^ 2 =
      γ * ∑ i : Fin m, (-Real.log (z i) - (1 / (2 * R ^ 2)) * (z i) ^ 2) := fun z hz ↦ by
    rw [toReal_itakuraSaitoPotential_of_mem γ (fun i ↦ (hz i).1), EuclideanSpace.norm_sq_eq]
    have hn : ∑ i : Fin m, ‖z i‖ ^ 2 = ∑ i : Fin m, (z i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hn, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib]; ring
  rw [strongConvexOn_iff_convexOn_sub_half_norm_sq]
  refine ⟨hB, fun x hx y hy a b ha hb hab ↦ ?_⟩; dsimp only
  rw [hval _ (hB hx hy ha hb hab), smul_eq_mul, smul_eq_mul, hval _ hx, hval _ hy]
  have hm := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (convexOn_neg_log_sub_sq_Ioc hR).2 (hx i) (hy i) ha hb hab) hγ
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hm ⊢; linarith
theorem strongConvexOn_itakuraSaitoPotential_unitBox {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    StrongConvexOn {x : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < x i ∧ x i ≤ 1} γ
      (fun z ↦ (itakuraSaitoPotential γ z).toReal) := by
  simpa using strongConvexOn_itakuraSaitoPotential_box (m := m) hγ one_pos

/-- **Squared Euclidean Bregman potential** `φ₂(x) = (γ / 2) * ‖x‖ ^ 2` (line 1157). -/
noncomputable def sqEuclideanPotential {m : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (γ / 2) * ‖x‖ ^ 2
theorem sqEuclideanPotential_def {m : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    sqEuclideanPotential γ x = (γ / 2) * ‖x‖ ^ 2 := by rfl

/-- Range `ran φ₂ = [0, +∞)` of `sqEuclideanPotential γ` for `0 < m` and `0 < γ` (line 1158). -/
theorem range_sqEuclideanPotential {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) :
    Set.range (sqEuclideanPotential (m := m) γ) = Set.Ici 0 := by
  ext r; simp only [Set.mem_range, Set.mem_Ici]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ by rw [sqEuclideanPotential_def]; positivity, fun hr ↦ ?_⟩
  let i₀ : Fin m := ⟨0, hm⟩
  refine ⟨WithLp.toLp 2 (fun i ↦ if i = i₀ then Real.sqrt (2 * r / γ) else 0), ?_⟩
  rw [sqEuclideanPotential_def, EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀
    (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
  simp only [↓reduceIte, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : Real.sqrt (2 * r / γ) ^ 2 = 2 * r / γ := Real.sq_sqrt (by positivity)
  change (γ / 2) * Real.sqrt (2 * r / γ) ^ 2 = r; rw [hsq]; field_simp [hγ.ne']

/-- `HasGradientAt` for `sqEuclideanPotential γ`: `∇φ₂(x) = γ • x` (restoring `γ`, line 1158). -/
theorem hasGradientAt_sqEuclideanPotential {m : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (sqEuclideanPotential γ) (γ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (show sqEuclideanPotential (m := m) γ = fun z ↦ γ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) by
    ext z; rw [sqEuclideanPotential_def]; ring) ▸
    ((hasFDerivAt_half_norm_sq x).const_mul γ).congr_fderiv (by ext v; simp)
theorem differentiable_sqEuclideanPotential {m : ℕ} (γ : ℝ) :
    Differentiable ℝ (sqEuclideanPotential (m := m) γ) :=
  fun x ↦ (hasGradientAt_sqEuclideanPotential γ x).differentiableAt
@[simp] theorem gradient_sqEuclideanPotential {m : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    gradient (sqEuclideanPotential γ) x = γ • x := (hasGradientAt_sqEuclideanPotential γ x).gradient
theorem norm_gradient_sqEuclideanPotential_sub_le {m : ℕ} (γ : ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖gradient (sqEuclideanPotential γ) x - gradient (sqEuclideanPotential γ) y‖ ≤
      |γ| * ‖x - y‖ := by
  rw [gradient_sqEuclideanPotential, gradient_sqEuclideanPotential, ← smul_sub, norm_smul,
    Real.norm_eq_abs]
@[simp] theorem bregmanDivergence_sqEuclideanPotential {m : ℕ} (γ : ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    bregmanDivergence (sqEuclideanPotential γ) x y = (γ / 2) * ‖x - y‖ ^ 2 := by
  rw [bregmanDivergence_eq_sub_inner_gradient (differentiable_sqEuclideanPotential γ y) x,
    gradient_sqEuclideanPotential, sqEuclideanPotential_def, sqEuclideanPotential_def,
    norm_sub_sq_real, real_inner_smul_left, inner_sub_right, real_inner_comm y x,
    real_inner_self_eq_norm_sq]; ring

/-- Global `γ`-strong convexity of `sqEuclideanPotential γ` on `ℝᵐ` (line 1160). -/
theorem strongConvexOn_sqEuclideanPotential {m : ℕ} (γ : ℝ) :
    StrongConvexOn Set.univ γ (sqEuclideanPotential (m := m) γ) := by
  rw [strongConvexOn_iff_convexOn_sub_half_norm_sq]
  exact (show (fun x : Euc m ↦ sqEuclideanPotential γ x - (γ / 2) * ‖x‖ ^ 2) = fun _ ↦ 0 by
    ext x; rw [sqEuclideanPotential_def]; ring) ▸ convexOn_const 0 convex_univ

end BregmanGenerators

section CoupledHelpers

/-- `C¹` smoothness and joint gradient formula for `(x, y) ↦ (μ / 2) * ‖x - y‖ ^ 2`. -/
theorem contDiff_and_hasGradientAt_half_mul_norm_sub_sq {n : ℕ} (μ : ℝ) :
    ContDiff ℝ 1 (fun w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      (μ / 2) * ‖w.fst - w.snd‖ ^ 2) ∧
    ∀ z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      HasGradientAt (fun w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        (μ / 2) * ‖w.fst - w.snd‖ ^ 2)
        (jointPair (μ • (z.fst - z.snd)) (-(μ • (z.fst - z.snd)))) z := by
  have hgrad : ∀ z : Joint n n, HasGradientAt (fun w : Joint n n ↦ (μ / 2) * ‖w.fst - w.snd‖ ^ 2)
      (jointPair (μ • (z.fst - z.snd)) (-(μ • (z.fst - z.snd)))) z := fun z ↦ by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc n) (Euc n)
    let diffL := (ContinuousLinearMap.fst ℝ (Euc n) (Euc n) -
      ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp e.toContinuousLinearMap
    have hfn : (fun w : Joint n n ↦ (μ / 2) * ‖w.fst - w.snd‖ ^ 2) = sqEuclideanPotential μ ∘ diffL
        := by ext w; simp [sqEuclideanPotential_def, diffL, e]
    rw [hasGradientAt_iff_hasFDerivAt, hfn]
    refine ((hasGradientAt_sqEuclideanPotential μ (diffL z)).hasFDerivAt.comp z
      diffL.hasFDerivAt).congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    have hdz : diffL z = z.fst - z.snd := rfl; have hdv : diffL v = v.fst - v.snd := rfl
    rw [hdz, hdv]; conv_rhs => rw [← jointPair_eta v]
    rw [inner_jointPair, inner_neg_left, inner_sub_right]; ring
  refine ⟨contDiff_one_of_differentiable_lip_grad (fun z ↦ (hgrad z).differentiableAt)
    (show 0 ≤ 2 * |μ| by positivity) fun z₁ z₂ ↦ ?_, hgrad⟩
  rw [(hgrad z₁).gradient, (hgrad z₂).gradient, ← jointPair_sub]
  set d : Euc n := (z₁.fst - z₁.snd) - (z₂.fst - z₂.snd)
  rw [show μ • (z₁.fst - z₁.snd) - μ • (z₂.fst - z₂.snd) = μ • d by simp [d, smul_sub],
    show -(μ • (z₁.fst - z₁.snd)) - -(μ • (z₂.fst - z₂.snd)) = -(μ • d) by
      simp only [d, smul_sub]; abel]
  have htri : ‖d‖ ≤ ‖(z₁ - z₂).fst‖ + ‖(z₁ - z₂).snd‖ :=
    (show d = (z₁ - z₂).fst - (z₁ - z₂).snd by dsimp [d]; abel) ▸ norm_sub_le _ _
  have hsq := norm_jointPair_sq (z₁ - z₂).fst (z₁ - z₂).snd; rw [jointPair_eta] at hsq
  have hd2 : ‖d‖ ^ 2 ≤ 2 * ‖z₁ - z₂‖ ^ 2 := by
    nlinarith [sq_nonneg (‖(z₁ - z₂).fst‖ - ‖(z₁ - z₂).snd‖),
      mul_self_le_mul_self (norm_nonneg d) htri, hsq]
  have hlhs : ‖jointPair (μ • d) (-(μ • d))‖ ^ 2 ≤ (2 * |μ| * ‖z₁ - z₂‖) ^ 2 := by
    rw [norm_jointPair_sq, norm_neg, norm_smul, Real.norm_eq_abs]; nlinarith [sq_nonneg |μ|]
  nlinarith [norm_nonneg (jointPair (μ • d) (-(μ • d))),
    show 0 ≤ 2 * |μ| * ‖z₁ - z₂‖ by positivity]

/-- Product inclusion `∂_x Q(x, y) × ∂_y Q(x, y) ⊆ ∂Q(x, y)` (Assumption 3.2(ii)) for separable
proper extended-real blocks plus a jointly `C¹` coupling `s`. -/
theorem subdiff_prod_subset_of_sep_add_contDiff {n m : ℕ}
    {f₁ : EuclideanSpace ℝ (Fin n) → EReal} {f₂ : EuclideanSpace ℝ (Fin m) → EReal}
    {s : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → ℝ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {gy : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hb₁ : ∀ x, f₁ x ≠ ⊥) (hb₂ : ∀ y, f₂ y ≠ ⊥) (hs : ContDiff ℝ 1 s)
    (hgrad : ∀ x y, HasGradientAt s (jointPair (gx x y) (gy x y)) (jointPair x y))
    {x px : EuclideanSpace ℝ (Fin n)} {y py : EuclideanSpace ℝ (Fin m)}
    (hdom : jointPair x y ∈ effDom (fun z ↦ (f₁ z.fst + f₂ z.snd) + (s z : EReal)))
    (hpx : px ∈ partialSubdiffX (fun z ↦ (f₁ z.fst + f₂ z.snd) + (s z : EReal)) x y)
    (hpy : py ∈ partialSubdiffY (fun z ↦ (f₁ z.fst + f₂ z.snd) + (s z : EReal)) x y) :
    jointPair px py ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ (f₁ z.fst + f₂ z.snd) + (s z : EReal)) (jointPair x y) := by
  have htop₁ : f₁ x ≠ ⊤ :=
    fun ht ↦ mem_effDom_iff.1 hdom <| by simp [ht, EReal.top_add_of_ne_bot (hb₂ y)]
  have htop₂ : f₂ y ≠ ⊤ :=
    fun ht ↦ mem_effDom_iff.1 hdom <| by simp [ht, EReal.add_top_of_ne_bot (hb₁ x)]
  have hf₁x : f₁ x = ((f₁ x).toReal : EReal) := (EReal.coe_toReal htop₁ (hb₁ x)).symm
  have hf₂y : f₂ y = ((f₂ y).toReal : EReal) := (EReal.coe_toReal htop₂ (hb₂ y)).symm
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc n) (Euc m)
  let inlL := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euc n) (Euc m))
  let inrL := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euc n) (Euc m))
  have hinl : ∀ u, inlL u = jointPair u 0 :=
    fun u ↦ by rw [← jointPair_eta (inlL u), jointPair_eq_iff]; exact ⟨rfl, rfl⟩
  have hinr : ∀ v, inrL v = jointPair 0 v :=
    fun v ↦ by rw [← jointPair_eta (inrL v), jointPair_eq_iff]; exact ⟨rfl, rfl⟩
  have hjp_x : ∀ u, inlL u + jointPair 0 y = jointPair u y :=
    fun u ↦ by rw [hinl u, ← jointPair_add, add_zero, zero_add]
  have hjp_y : ∀ v, jointPair x 0 + inrL v = jointPair x v :=
    fun v ↦ by rw [hinr v, ← jointPair_add, add_zero, zero_add]
  have hsx_fn : (fun u ↦ (f₂ y).toReal + s (jointPair u y)) =
      fun u ↦ (f₂ y).toReal + (s ∘ fun w ↦ inlL w + jointPair 0 y) u := by ext u; simp [hjp_x u]
  have hsy_fn : (fun v ↦ (f₁ x).toReal + s (jointPair x v)) =
      fun v ↦ (f₁ x).toReal + (s ∘ fun w ↦ jointPair x 0 + inrL w) v := by ext v; simp [hjp_y v]
  have hsx_cd := hsx_fn ▸ contDiff_const.add (hs.comp (inlL.contDiff.add contDiff_const))
  have hsy_cd := hsy_fn ▸ contDiff_const.add (hs.comp (contDiff_const.add inrL.contDiff))
  have hsx_grad : HasGradientAt (fun u ↦ (f₂ y).toReal + s (jointPair u y)) (gx x y) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hsx_fn]
    exact (((hjp_x x ▸ (hgrad x y).hasFDerivAt : HasFDerivAt s _ (inlL x + jointPair 0 y)).comp x
      (inlL.hasFDerivAt.add_const _)).const_add _).congr_fderiv (by ext u; simp [hinl u])
  have hsy_grad : HasGradientAt (fun v ↦ (f₁ x).toReal + s (jointPair x v)) (gy x y) y := by
    rw [hasGradientAt_iff_hasFDerivAt, hsy_fn]
    exact (((hjp_y y ▸ (hgrad x y).hasFDerivAt : HasFDerivAt s _ (jointPair x 0 + inrL y)).comp y
      (inrL.hasFDerivAt.const_add _)).const_add _).congr_fderiv (by ext v; simp [hinr v])
  have hpx' : px - gx x y ∈ VariationalAnalysis.innerLimitingSubdiff f₁ x := by
    have hfun : (fun u ↦ (f₁ u + f₂ y) + (s (jointPair u y) : EReal)) =
        fun u ↦ f₁ u + (((f₂ y).toReal + s (jointPair u y) : ℝ) : EReal) := by
      ext u; rw [EReal.coe_add, ← hf₂y, add_assoc]
    rw [mem_partialSubdiffX_iff] at hpx; simp only [jointPair_fst, jointPair_snd] at hpx
    rwa [hfun, mem_innerLimitingSubdiff_add_contDiff_iff hsx_cd, hsx_grad.gradient] at hpx
  have hpy' : py - gy x y ∈ VariationalAnalysis.innerLimitingSubdiff f₂ y := by
    have hfun : (fun v ↦ (f₁ x + f₂ v) + (s (jointPair x v) : EReal)) =
        fun v ↦ f₂ v + (((f₁ x).toReal + s (jointPair x v) : ℝ) : EReal) := by
      ext v; rw [EReal.coe_add, ← hf₁x]; ac_rfl
    rw [mem_partialSubdiffY_iff] at hpy; simp only [jointPair_fst, jointPair_snd] at hpy
    rwa [hfun, mem_innerLimitingSubdiff_add_contDiff_iff hsy_cd, hsy_grad.gradient] at hpy
  rw [mem_innerLimitingSubdiff_add_contDiff_iff hs, (hgrad x y).gradient, ← jointPair_sub,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  have he_jp : e (jointPair x y) = (x, y) := Prod.ext (jointPair_fst x y) (jointPair_snd x y)
  have hprod := VariationalAnalysis.mem_limitingSubdiff_add_prod hpx' hpy'; rw [← he_jp] at hprod
  have hpull := (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e
    (φ := fun p ↦ f₁ p.1 + f₂ p.2) (x := jointPair x y)).2 hprod
  have hclm : innerSL ℝ (jointPair (px - gx x y) (py - gy x y)) =
      ((innerSL ℝ (px - gx x y)).coprod (innerSL ℝ (py - gy x y))).comp e.toContinuousLinearMap
      := by
    ext w; conv_lhs => rw [(jointPair_eta w).symm]
    change ⟪jointPair (px - gx x y) (py - gy x y), jointPair w.fst w.snd⟫_ℝ =
      ⟪px - gx x y, w.fst⟫_ℝ + ⟪py - gy x y, w.snd⟫_ℝ; exact inner_jointPair _ _ _ _
  exact hclm.symm ▸ hpull
end CoupledHelpers
section NonconvexQP

/-- Zero `x`-smooth block `f(x) ≡ 0` in the nonconvex QP splitting (`ABPLM.tex`, line 1198). -/
def qpF {n : ℕ} (_ : EuclideanSpace ℝ (Fin n)) : ℝ := 0
theorem qpF_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : qpF x = 0 := by rfl
private lemma gradient_qpF {n : ℕ} (x : Euc n) : gradient (qpF (n := n)) x = 0 :=
  (hasGradientAt_iff_hasFDerivAt.2 (by rw [map_zero]; exact hasFDerivAt_const 0 x)).gradient

/-- Quadratic objective `g(y) = (1 / 2) yᵀ A y + bᵀ y` (`\label{(4.1)}`, line 1198). -/
noncomputable def qpG {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : EuclideanSpace ℝ (Fin n)) :
    ℝ := (1 / 2 : ℝ) * ⟪y, Matrix.toLpLin 2 2 A y⟫_ℝ + ⟪b, y⟫_ℝ
theorem qpG_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : EuclideanSpace ℝ (Fin n)) :
    qpG A b y = (1 / 2 : ℝ) * ⟪y, Matrix.toLpLin 2 2 A y⟫_ℝ + ⟪b, y⟫_ℝ := by rfl

/-- Nonsmooth nonseparable penalized coupling `Q(x, y) = ι_S(x) + (μ / 2) ‖x - y‖²` (`(4.3)`). -/
noncomputable def qpQ {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : EReal :=
  VariationalAnalysis.charIndicator S z.fst + (((μ / 2) * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal)
theorem qpQ_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    qpQ S μ z = VariationalAnalysis.charIndicator S z.fst +
      (((μ / 2) * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal) := by rfl
@[simp] theorem effDom_qpQ {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (μ : ℝ) :
    effDom (qpQ S μ) =
      {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) | z.fst ∈ S} := by
  ext z; rw [mem_effDom_iff, qpQ_def]; simp only [Set.mem_ofPred_eq]; by_cases hz : z.fst ∈ S
  · rw [VariationalAnalysis.charIndicator_of_mem hz, zero_add]
    exact iff_of_true (EReal.coe_ne_top _) hz
  · rw [VariationalAnalysis.charIndicator_of_notMem hz, EReal.top_add_coe]
    exact iff_of_false (fun h ↦ h rfl) hz

/-- Equivalence between `(4.1)` and the equality-constrained splitting `(4.2)`. -/
theorem isMinOn_qpG_iff_split {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ S) :
    IsMinOn (qpG A b) S xStar ↔
      IsMinOn (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        (qpG A b z.snd : EReal) + VariationalAnalysis.charIndicator S z.fst)
        {z | z.fst = z.snd} (jointPair xStar xStar) := by
  refine ⟨fun hmin z hz ↦ ?_, fun hmin x hx ↦ ?_⟩
  · change (qpG A b (jointPair xStar xStar).snd : EReal) +
        VariationalAnalysis.charIndicator S (jointPair xStar xStar).fst ≤
      (qpG A b z.snd : EReal) + VariationalAnalysis.charIndicator S z.fst
    rw [jointPair_fst, jointPair_snd, VariationalAnalysis.charIndicator_of_mem hxStar, add_zero]
    by_cases hzs : z.fst ∈ S
    · rw [VariationalAnalysis.charIndicator_of_mem hzs, add_zero, EReal.coe_le_coe_iff]
      exact hmin (hz ▸ hzs)
    · rw [VariationalAnalysis.charIndicator_of_notMem hzs,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · have hle : (qpG A b (jointPair xStar xStar).snd : EReal) +
        VariationalAnalysis.charIndicator S (jointPair xStar xStar).fst ≤
      (qpG A b (jointPair x x).snd : EReal) +
        VariationalAnalysis.charIndicator S (jointPair x x).fst :=
      hmin (show (jointPair x x).fst = (jointPair x x).snd by simp)
    rwa [jointPair_fst, jointPair_snd, jointPair_fst, jointPair_snd,
      VariationalAnalysis.charIndicator_of_mem hxStar,
      VariationalAnalysis.charIndicator_of_mem hx, add_zero, add_zero, EReal.coe_le_coe_iff] at hle

/-- `HasGradientAt` for `qpG A b` when `A` is symmetric: `∇g(y) = A y + b` (line 1219). -/
theorem hasGradientAt_qpG {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (qpG A b) (Matrix.toLpLin 2 2 A y + b) y := by
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A
  have hT_symm : ∀ u v, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ := fun u v ↦ by
    have hadj : T.adjoint = T := by
      dsimp [T]
      rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hA]
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
  have hquad : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪z, T z⟫_ℝ) (innerSL ℝ (T y)) y := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨c / (‖T‖ + 1), div_pos hc (by positivity), fun h hh ↦ ?_⟩; rw [dist_zero_right] at hh
    have hrem : (1 / 2 : ℝ) * ⟪y + h, T (y + h)⟫_ℝ - (1 / 2 : ℝ) * ⟪y, T y⟫_ℝ -
        (innerSL ℝ (T y)) h = (1 / 2 : ℝ) * ⟪h, T h⟫_ℝ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, innerSL_apply_apply,
        hT_symm y h, real_inner_comm (T y) h]; ring
    rw [hrem, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := (abs_real_inner_le_norm h (T h)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm h) (norm_nonneg h))
    have h2 : ‖h‖ * (‖T‖ + 1) ≤ c := ((lt_div_iff₀ (by positivity : (0 : ℝ) < ‖T‖ + 1)).1 hh).le
    nlinarith [norm_nonneg h, norm_nonneg T, mul_le_mul_of_nonneg_right h2 (norm_nonneg h)]
  rw [show qpG A b = fun z ↦ (1 / 2 : ℝ) * ⟪z, T z⟫_ℝ + ⟪b, z⟫_ℝ by
      ext z; simp [qpG_def, T, Matrix.toEuclideanLin], hasGradientAt_iff_hasFDerivAt]
  exact (hquad.add (innerSL ℝ b).hasFDerivAt).congr_fderiv
    (by ext v; simp [T, Matrix.toEuclideanLin])
theorem differentiable_qpG {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin n)) : Differentiable ℝ (qpG A b) :=
  fun y ↦ (hasGradientAt_qpG hA b y).differentiableAt
theorem gradient_qpG {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b y : EuclideanSpace ℝ (Fin n)) :
    gradient (qpG A b) y = Matrix.toLpLin 2 2 A y + b := (hasGradientAt_qpG hA b y).gradient
theorem norm_gradient_qpG_sub_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (qpG A b) y₁ - gradient (qpG A b) y₂‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ * ‖y₁ - y₂‖ := by
  rw [gradient_qpG hA, gradient_qpG hA, add_sub_add_right_eq_sub, ← map_sub]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A).le_opNorm (y₁ - y₂)

/-- Reduction of the Nonconvex QP `x`-subproblem to minimization over `S` (lines 1208–1211). -/
theorem isMinOn_qp_xSubproblemObj_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (μ : ℝ)
    (ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ) (xHat yHat : EuclideanSpace ℝ (Fin n))
    {xNext : EuclideanSpace ℝ (Fin n)} (hxNext : xNext ∈ S) :
    IsMinOn (xSubproblemObj qpF (qpQ S μ) ϕ₁ xHat yHat) Set.univ xNext ↔
      IsMinOn (fun x ↦ (μ / 2) * ‖x - yHat‖ ^ 2 + bregmanDivergence ϕ₁ x xHat) S xNext := by
  have hval : ∀ {x : Euc n}, x ∈ S → xSubproblemObj qpF (qpQ S μ) ϕ₁ xHat yHat x =
      (((μ / 2) * ‖x - yHat‖ ^ 2 + bregmanDivergence ϕ₁ x xHat : ℝ) : EReal) := fun hx ↦ by
    rw [xSubproblemObj_def, qpQ_def, jointPair_fst, jointPair_snd, gradient_qpF, inner_zero_left,
      zero_add, VariationalAnalysis.charIndicator_of_mem hx, zero_add, ← EReal.coe_add]
  refine ⟨fun hmin x hx ↦ ?_, fun hmin x _ ↦ ?_⟩
  · have hle := hmin (Set.mem_univ x)
    change xSubproblemObj qpF (qpQ S μ) ϕ₁ xHat yHat xNext ≤
      xSubproblemObj qpF (qpQ S μ) ϕ₁ xHat yHat x at hle
    rwa [hval hxNext, hval hx, EReal.coe_le_coe_iff] at hle
  · change xSubproblemObj qpF (qpQ S μ) ϕ₁ xHat yHat xNext ≤
      xSubproblemObj qpF (qpQ S μ) ϕ₁ xHat yHat x
    by_cases hx : x ∈ S
    · rw [hval hxNext, hval hx, EReal.coe_le_coe_iff]; exact hmin hx
    · rw [hval hxNext, xSubproblemObj_def, qpQ_def, jointPair_fst,
        VariationalAnalysis.charIndicator_of_notMem hx, EReal.top_add_coe, EReal.top_add_coe]
      exact le_top

/-- Unique closed-form global minimizer of the Nonconvex QP `y`-subproblem (line 1223). -/
theorem existsUnique_isMinOn_qp_ySubproblemObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (b : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))}
    {μ lam : ℝ} (hμlam : 0 < μ + lam) {xNext yHat : EuclideanSpace ℝ (Fin n)}
    (hxNext : xNext ∈ S) :
    let yStar := (1 / (μ + lam)) • (μ • xNext + lam • yHat - Matrix.toLpLin 2 2 A yHat - b)
    IsMinOn (ySubproblemObj (qpQ S μ) (qpG A b) (sqEuclideanPotential lam) xNext yHat)
      Set.univ yStar ∧
    ∀ y, IsMinOn (ySubproblemObj (qpQ S μ) (qpG A b) (sqEuclideanPotential lam) xNext yHat)
      Set.univ y → y = yStar := by
  intro yStar; set gHat : Euc n := Matrix.toLpLin 2 2 A yHat + b
  let ψ : Euc n → ℝ := fun y ↦
    (μ / 2) * ‖xNext - y‖ ^ 2 + (⟪gHat, y⟫_ℝ + (lam / 2) * ‖y - yHat‖ ^ 2)
  have hobj : ∀ y, ySubproblemObj (qpQ S μ) (qpG A b) (sqEuclideanPotential lam) xNext yHat y =
      (ψ y : EReal) := fun y ↦ by
    rw [ySubproblemObj_def, qpQ_def, jointPair_fst, jointPair_snd,
      VariationalAnalysis.charIndicator_of_mem hxNext, zero_add, gradient_qpG hA,
      bregmanDivergence_sqEuclideanPotential, ← EReal.coe_add]
  have hlin : (μ + lam) • yStar = μ • xNext + lam • yHat - gHat := by
    dsimp only [yStar, gHat]; rw [smul_smul, mul_one_div_cancel hμlam.ne', one_smul, sub_sub]
  have hsq : ∀ y, ψ y - ψ yStar = ((μ + lam) / 2) * ‖y - yStar‖ ^ 2 := fun y ↦ by
    set d : Euc n := y - yStar; have hy : y = yStar + d := (add_sub_cancel yStar y).symm
    have h1 : ‖xNext - (yStar + d)‖ ^ 2 =
        ‖xNext - yStar‖ ^ 2 + 2 * ⟪yStar - xNext, d⟫_ℝ + ‖d‖ ^ 2 := by
      rw [norm_sub_rev xNext (yStar + d), norm_sub_rev xNext yStar,
        show yStar + d - xNext = (yStar - xNext) + d by abel, norm_add_sq_real]
    have h2 : ‖(yStar + d) - yHat‖ ^ 2 =
        ‖yStar - yHat‖ ^ 2 + 2 * ⟪yStar - yHat, d⟫_ℝ + ‖d‖ ^ 2 := by
      rw [show yStar + d - yHat = (yStar - yHat) + d by abel, norm_add_sq_real]
    have hzero : ⟪μ • (yStar - xNext) + gHat + lam • (yStar - yHat), d⟫_ℝ = 0 := by
      have hv : μ • (yStar - xNext) + gHat + lam • (yStar - yHat) =
          (μ + lam) • yStar - (μ • xNext + lam • yHat - gHat) := by
        rw [smul_sub, smul_sub, add_smul]; abel
      rw [hv, hlin, sub_self, inner_zero_left]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hzero
    dsimp only [ψ]; conv_lhs => rw [hy]; rw [h1, h2, inner_add_right]
    have hid : (μ / 2) * (‖xNext - yStar‖ ^ 2 + 2 * ⟪yStar - xNext, d⟫_ℝ + ‖d‖ ^ 2) +
        ((⟪gHat, yStar⟫_ℝ + ⟪gHat, d⟫_ℝ) +
          (lam / 2) * (‖yStar - yHat‖ ^ 2 + 2 * ⟪yStar - yHat, d⟫_ℝ + ‖d‖ ^ 2)) -
        ((μ / 2) * ‖xNext - yStar‖ ^ 2 + (⟪gHat, yStar⟫_ℝ + (lam / 2) * ‖yStar - yHat‖ ^ 2)) =
        (μ * ⟪yStar - xNext, d⟫_ℝ + ⟪gHat, d⟫_ℝ + lam * ⟪yStar - yHat, d⟫_ℝ) +
          ((μ + lam) / 2) * ‖d‖ ^ 2 := by ring
    rw [hid, hzero, zero_add]
  refine ⟨fun y _ ↦ ?_, fun y hy ↦ ?_⟩
  · change ySubproblemObj _ _ _ _ _ yStar ≤ ySubproblemObj _ _ _ _ _ y
    rw [hobj, hobj, EReal.coe_le_coe_iff]
    linarith [hsq y, show 0 ≤ ((μ + lam) / 2) * ‖y - yStar‖ ^ 2 by positivity]
  · have hm := hy (Set.mem_univ yStar)
    change ySubproblemObj (qpQ S μ) (qpG A b) (sqEuclideanPotential lam) xNext yHat y ≤
      ySubproblemObj (qpQ S μ) (qpG A b) (sqEuclideanPotential lam) xNext yHat yStar at hm
    rw [hobj, hobj, EReal.coe_le_coe_iff] at hm; exact sub_eq_zero.1 (norm_eq_zero.1
      (sq_eq_zero_iff.1 (le_antisymm (by nlinarith [hsq y, hμlam]) (sq_nonneg _))))

private lemma qp_quadratic_lower_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (b c : Euc n) {r μ : ℝ} (hμ : 0 ≤ μ) {x y : Euc n} (hx : x ∈ Metric.closedBall c r) :
    ((μ - ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖) / 2) * ‖y‖ ^ 2 -
        (‖b‖ + μ * (‖c‖ + r)) * ‖y‖ ≤ (μ / 2) * ‖x - y‖ ^ 2 + qpG A b y := by
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A
  have hx_norm : ‖x‖ ≤ ‖c‖ + r := by
    have hxc : ‖x - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    linarith [norm_sub_norm_le x c]
  have hA_lb : -(‖T‖ * ‖y‖ ^ 2) ≤ ⟪y, Matrix.toLpLin 2 2 A y⟫_ℝ := by
    have h1 := (abs_real_inner_le_norm y (T y)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg y))
    change -(‖T‖ * ‖y‖ ^ 2) ≤ ⟪y, T y⟫_ℝ; nlinarith [(abs_le.1 h1).1]
  have hxy_lb : ‖y‖ ^ 2 - 2 * (‖c‖ + r) * ‖y‖ ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real]; nlinarith [sq_nonneg ‖x‖, (le_abs_self _).trans
      ((abs_real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_right hx_norm (norm_nonneg y)))]
  rw [qpG_def]; nlinarith [(abs_le.1 (abs_real_inner_le_norm b y)).1,
    mul_le_mul_of_nonneg_left hxy_lb (show 0 ≤ μ / 2 by positivity)]

/-- Standing **Assumption 3.1** (`IsBregmanSplitting`) for the penalized nonconvex QP `(4.3)`. -/
theorem isBregmanSplitting_qp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b c : EuclideanSpace ℝ (Fin n)) {r μ lam θ₁ η₁ : ℝ} {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr : 0 ≤ r) (hμ : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ < μ)
    (hlam : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ < lam)
    (hθ₁ : 0 < θ₁) (hη₁ : 0 ≤ η₁) (hdiff_ϕ₁ : Differentiable ℝ ϕ₁)
    (hsc_ϕ₁ : StrongConvexOn Set.univ θ₁ ϕ₁)
    (hlip_ϕ₁ : ∀ x₁ x₂, ‖gradient ϕ₁ x₁ - gradient ϕ₁ x₂‖ ≤ η₁ * ‖x₁ - x₂‖) :
    IsBregmanSplitting qpF (qpQ (Metric.closedBall c r) μ) (qpG A b)
      ϕ₁ (sqEuclideanPotential lam) 0
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ θ₁ lam η₁ lam := by
  set LA : ℝ := ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖
  have hLA_nn : 0 ≤ LA := norm_nonneg _; have hμ_nn : 0 ≤ μ := hLA_nn.trans hμ.le
  have hlam_nn : 0 ≤ lam := hLA_nn.trans hlam.le
  set δ : ℝ := (μ - LA) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  set K : ℝ := ‖b‖ + μ * (‖c‖ + r)
  have hcd_pen := (contDiff_and_hasGradientAt_half_mul_norm_sub_sq (n := n) μ).1
  refine
    { exists_lower_bound := ⟨-(K ^ 2 / (4 * δ)), fun z ↦ ?_⟩, contDiff_f := contDiff_const
      contDiff_g := contDiff_one_of_differentiable_lip_grad (differentiable_qpG hA b) hLA_nn
        (norm_gradient_qpG_sub_le hA b), nonneg_Lf := le_rfl, nonneg_Lg := hLA_nn
      lip_grad_g := norm_gradient_qpG_sub_le hA b, lip_grad_f := fun x₁ x₂ ↦ by simp [gradient_qpF]
      proper_Q := isProper_iff_nonempty_effDom.2 ⟨fun _ ↦ EReal.add_ne_bot_iff.2
          ⟨VariationalAnalysis.charIndicator_ne_bot _ _, EReal.coe_ne_bot _⟩,
        ⟨jointPair c c, by rw [effDom_qpQ]; simp [jointPair_fst, hr]⟩⟩
      lsc_Q := by
        let ind := VariationalAnalysis.charIndicator (Metric.closedBall c r)
        have hdom : effDom (fun z : Joint n n ↦ ind z.fst) = (·.fst) ⁻¹' Metric.closedBall c r := by
          ext z; simp [ind, VariationalAnalysis.charIndicator_eq_top_iff]
        have hlsc_ind := IsClosedExtendedFun.lowerSemicontinuous (isClosedExtendedFun_iff.2
          ⟨hdom ▸ isClosed_closedBall.preimage continuous_joint_fst,
            (continuousOn_const (c := (0 : EReal)).congr fun z hz ↦
              VariationalAnalysis.charIndicator_of_mem
                (by simpa [ind, VariationalAnalysis.charIndicator_eq_top_iff] using hz)
              ).lowerSemicontinuousOn⟩)
        exact hlsc_ind.add' (continuous_coe_real_ereal.comp hcd_pen.continuous).lowerSemicontinuous
          fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
      diff_ϕ₁ := hdiff_ϕ₁, diff_ϕ₂ := differentiable_sqEuclideanPotential lam
      strongConvex_ϕ₁ := hsc_ϕ₁, strongConvex_ϕ₂ := strongConvexOn_sqEuclideanPotential lam
      lt_θ₁ := hθ₁, lt_θ₂ := hlam, nonneg_η₁ := hη₁, nonneg_η₂ := hlam_nn, lip_grad_ϕ₁ := hlip_ϕ₁
      lip_grad_ϕ₂ := fun y₁ y₂ ↦ by
        simpa [abs_of_nonneg hlam_nn] using norm_gradient_sqEuclideanPotential_sub_le lam y₁ y₂ }
  by_cases hz : z.fst ∈ Metric.closedBall c r
  · rw [objectiveL_def, qpF_def, qpQ_def, VariationalAnalysis.charIndicator_of_mem hz,
      EReal.coe_zero, zero_add, zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hlb := qp_quadratic_lower_bound (A := A) b c hμ_nn hz (y := z.snd)
    change δ * ‖z.snd‖ ^ 2 - K * ‖z.snd‖ ≤ _ at hlb; have h4 : 0 < 4 * δ := by positivity
    have hmul : 0 ≤ (4 * δ) * (δ * ‖z.snd‖ ^ 2 - K * ‖z.snd‖ + K ^ 2 / (4 * δ)) := by
      have hk : (4 * δ) * (K ^ 2 / (4 * δ)) = K ^ 2 := mul_div_cancel₀ _ h4.ne'
      nlinarith [sq_nonneg (2 * δ * ‖z.snd‖ - K)]
    linarith [nonneg_of_mul_nonneg_right hmul h4]
  · rw [objectiveL_def, qpQ_def, VariationalAnalysis.charIndicator_of_notMem hz, EReal.top_add_coe,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

/-- Standing **Assumption 3.2** (`IsRegularCoupledSplitting`) for the penalized nonconvex QP. -/
theorem isRegularCoupledSplitting_qp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    {μ : ℝ} (hμ : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ < μ) :
    IsRegularCoupledSplitting qpF (qpQ (Metric.closedBall c r) μ) (qpG A b) := by
  let S := Metric.closedBall c r; set LA : ℝ := ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖
  have hμ_nn : 0 ≤ μ := (norm_nonneg _).trans hμ.le
  set δ : ℝ := (μ - LA) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  set K : ℝ := ‖b‖ + μ * (‖c‖ + r)
  obtain ⟨hcd_pen, hgrad_pen⟩ := contDiff_and_hasGradientAt_half_mul_norm_sub_sq (n := n) μ
  refine
    { coercive_L := ?_
      isClosed_effDom_Q := by
        rw [effDom_qpQ]; exact isClosed_closedBall.preimage continuous_joint_fst
      subdiff_prod_subset := fun x y hdom px hpx py hpy ↦ by
        rw [show qpQ S μ = fun z ↦ (VariationalAnalysis.charIndicator S z.fst + (0 : EReal)) +
            (((μ / 2) * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal) by ext z; simp [qpQ_def]]
          at hdom hpx hpy ⊢
        exact subdiff_prod_subset_of_sep_add_contDiff
          (fun u ↦ VariationalAnalysis.charIndicator_ne_bot S u) (fun _ ↦ EReal.zero_ne_bot)
          hcd_pen (fun u v ↦ by simpa using hgrad_pen (jointPair u v)) hdom hpx hpy
      exists_decomposition :=
        ⟨fun x y ↦ (μ / 2) * ‖x - y‖ ^ 2, VariationalAnalysis.charIndicator S,
          fun x ↦ VariationalAnalysis.charIndicator_ne_bot S x,
          fun x y ↦ by rw [qpQ_def, jointPair_fst, jointPair_snd, add_comm],
          continuousOn_const (c := (0 : EReal)).congr fun x hx ↦
            VariationalAnalysis.charIndicator_of_mem
              (by simpa [VariationalAnalysis.charIndicator_eq_top_iff] using hx),
          hcd_pen.continuous.continuousOn, fun y ↦
            (show (fun x : Euc n ↦ (μ / 2) * ‖x - y‖ ^ 2) = fun x ↦ sqEuclideanPotential μ (x - y)
              by ext x; rw [sqEuclideanPotential_def]) ▸ (contDiff_one_of_differentiable_lip_grad
              (differentiable_sqEuclideanPotential μ) (abs_nonneg μ)
              (norm_gradient_sqEuclideanPotential_sub_le μ)).comp (contDiff_id.sub contDiff_const),
          fun _ _ _ _ _ ↦ by
            have hg : ∀ x y : Euc n, gradient (fun u ↦ (μ / 2) * ‖u - y‖ ^ 2) x = μ • (x - y) :=
              fun x y ↦ (show HasGradientAt (fun u ↦ (μ / 2) * ‖u - y‖ ^ 2) (μ • (x - y)) x by
                rw [hasGradientAt_iff_hasFDerivAt]
                exact ((hasGradientAt_sqEuclideanPotential μ (x - y)).hasFDerivAt.comp x
                  ((hasFDerivAt_id x).sub_const y)).congr_fderiv (by ext v; rfl)).gradient
            refine ⟨|μ| + 1, by positivity, fun x _ y _ y' _ ↦ ?_⟩
            rw [hg, hg, ← smul_sub, sub_sub_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              norm_sub_rev y' y]; nlinarith [norm_nonneg (y - y')]⟩ }
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]; intro M
  let Y₀ : ℝ := max 1 ((|K| + max M 0 + 1) / δ)
  refine ⟨Real.sqrt ((‖c‖ + r) ^ 2 + Y₀ ^ 2), fun z hz ↦ ?_⟩; by_cases hzs : z.fst ∈ S
  · rw [objectiveL_def, qpF_def, qpQ_def, VariationalAnalysis.charIndicator_of_mem hzs,
      EReal.coe_zero, zero_add, zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hx_norm : ‖z.fst‖ ≤ ‖c‖ + r := by
      have hxc : ‖z.fst - c‖ ≤ r := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hzs
      linarith [norm_sub_norm_le z.fst c]
    have hz_sq : (‖c‖ + r) ^ 2 + Y₀ ^ 2 ≤ ‖z‖ ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hz
      rwa [← sq, ← sq, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hsq
    have hy_sq : Y₀ ^ 2 ≤ ‖z.snd‖ ^ 2 := by
      have hj := norm_jointPair_sq z.fst z.snd; rw [jointPair_eta] at hj
      nlinarith [norm_nonneg z.fst, show 0 ≤ ‖c‖ + r by linarith [norm_nonneg z.fst]]
    have hy_ge : Y₀ ≤ ‖z.snd‖ := by
      nlinarith [norm_nonneg z.snd, show 0 < Y₀ by dsimp [Y₀]; positivity]
    have hy1 : 1 ≤ ‖z.snd‖ := (le_max_left _ _).trans hy_ge
    have hδy : |K| + max M 0 + 1 ≤ δ * ‖z.snd‖ := by
      linarith [(div_le_iff₀ hδ).1 ((le_max_right _ _).trans hy_ge)]
    have hlb := qp_quadratic_lower_bound (A := A) b c hμ_nn hzs (y := z.snd)
    change δ * ‖z.snd‖ ^ 2 - K * ‖z.snd‖ ≤ _ at hlb
    have hprod := mul_le_mul_of_nonneg_right (by linarith [le_abs_self K] :
      max M 0 + 1 ≤ δ * ‖z.snd‖ - K) (norm_nonneg z.snd)
    nlinarith [le_max_left M 0, mul_le_mul_of_nonneg_left hy1 (by positivity : 0 ≤ max M 0 + 1)]
  · rw [objectiveL_def, qpQ_def, VariationalAnalysis.charIndicator_of_notMem hzs, EReal.top_add_coe,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

/-- Concrete indefinite `2 × 2` matrix `diag(-1, 1)` for the Section 4.1 KŁ witness. -/
abbrev qpWitnessMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]

/-- Closed ball `Metric.closedBall 0 2` in `ℝ²` for the Section 4.1 KŁ witness. -/
noncomputable abbrev qpWitnessSet : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2

/-- Coupled QP objective on `ℝ² × ℝ²` for the Section 4.1 nonconvex KŁ witness. -/
noncomputable abbrev qpWitnessObjective :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → EReal :=
  objectiveL qpF (qpQ qpWitnessSet 3) (qpG qpWitnessMatrix 0)

/-- `qpG qpWitnessMatrix 0` is genuinely nonconvex on `ℝ²` (`A = diag(-1, 1)` is indefinite). -/
theorem not_convexOn_qpWitnessG : ¬ ConvexOn ℝ Set.univ (qpG qpWitnessMatrix 0) := by
  intro hconv; let u : Euc 2 := WithLp.toLp 2 ![2, 0]; let v : Euc 2 := WithLp.toLp 2 ![-2, 0]
  have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = 0 := by ext i; fin_cases i <;> simp [u, v]
  have hu : qpG qpWitnessMatrix 0 u = -2 := by
    simp [qpG_def, qpWitnessMatrix, u, PiLp.inner_apply, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have hv : qpG qpWitnessMatrix 0 v = -2 := by
    simp [qpG_def, qpWitnessMatrix, v, PiLp.inner_apply, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have hineq := hconv.2 (Set.mem_univ u) (Set.mem_univ v)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hmid, hu, hv, qpG_def, map_zero, inner_zero_right, mul_zero,
    add_zero] at hineq; linarith

/-- **Joint Intended-Domain Non-Vacuity Witness (Section 4.1)**: on `ℝ² × ℝ²`, the indefinite
ball-constrained penalized QP (`A = diag(-1, 1)`, `S = closedBall 0 2`, `μ = 3`) has nonconvex `g`
and jointly satisfies `IsBregmanSplitting`, `IsRegularCoupledSplitting`, and `IsSubdiffKLFun`. -/
theorem qp_nonconvex_kl_witness :
    ¬ ConvexOn ℝ Set.univ (qpG qpWitnessMatrix 0) ∧
    IsBregmanSplitting qpF (qpQ qpWitnessSet 3) (qpG qpWitnessMatrix 0)
      (sqEuclideanPotential 1) (sqEuclideanPotential 2) 0
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) qpWitnessMatrix‖ 1 2 1 2 ∧
    IsRegularCoupledSplitting qpF (qpQ qpWitnessSet 3) (qpG qpWitnessMatrix 0) ∧
    VariationalAnalysis.IsSubdiffKLFun qpWitnessObjective := by
  have hsymm : qpWitnessMatrix.IsSymm := Matrix.isSymm_diagonal _
  have hnorm_le : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) qpWitnessMatrix‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) qpWitnessMatrix v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp [qpWitnessMatrix, EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal, Fin.sum_univ_two]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) qpWitnessMatrix v),
      norm_nonneg v]
  refine ⟨not_convexOn_qpWitnessG,
    isBregmanSplitting_qp hsymm 0 0 (by norm_num) (by linarith) (by linarith) one_pos zero_le_one
      (differentiable_sqEuclideanPotential 1) (strongConvexOn_sqEuclideanPotential 1)
      (fun x₁ x₂ ↦ by simp [gradient_sqEuclideanPotential]),
    isRegularCoupledSplitting_qp qpWitnessMatrix 0 0 2 (by linarith), ?_⟩
  let eLin : (Fin 4 → ℝ) ≃ₗ[ℝ] Joint 2 2 :=
    { toFun := fun w ↦ jointPair (WithLp.toLp 2 ![w 0, w 1]) (WithLp.toLp 2 ![w 2, w 3])
      map_add' := fun u v ↦ by
        rw [← jointPair_add, jointPair_eq_iff]; refine ⟨?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← jointPair_smul, jointPair_eq_iff]
        refine ⟨?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)
      invFun := fun z ↦ ![z.fst 0, z.fst 1, z.snd 0, z.snd 1]
      left_inv := fun w ↦ by ext i; fin_cases i <;> simp
      right_inv := fun z ↦ by
        rw [← jointPair_eta z, jointPair_eq_iff]
        exact ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩ }
  refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
    eLin.toContinuousLinearEquiv ?_
  let X := MvPolynomial.X (R := ℝ) (σ := Fin 4); let C := MvPolynomial.C (R := ℝ) (σ := Fin 4)
  let Pball := X 0 ^ 2 + X 1 ^ 2 - C 4
  let Pquad := C (3 / 2 : ℝ) * ((X 0 - X 2) ^ 2 + (X 1 - X 3) ^ 2) +
    C (1 / 2 : ℝ) * (-X 2 ^ 2 + X 3 ^ 2)
  convert VariationalAnalysis.isSemialgebraicEReal_add
    (VariationalAnalysis.isSemialgebraicEReal_charIndicator
      (TauCeti.isSemialgebraic_eval_nonpos Pball))
    (VariationalAnalysis.isSemialgebraicEReal_mvPolynomial Pquad) using 1
  ext w; let x : Euc 2 := WithLp.toLp 2 ![w 0, w 1]; let y : Euc 2 := WithLp.toLp 2 ![w 2, w 3]
  have hmem_iff : x ∈ qpWitnessSet ↔ MvPolynomial.eval w Pball ≤ 0 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnsq : ‖x‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      simp [x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
    have hp : MvPolynomial.eval w Pball = w 0 ^ 2 + w 1 ^ 2 - 4 := by simp [Pball, X, C]
    rw [hp]; have hnn := norm_nonneg x; exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  have hind_eq : VariationalAnalysis.charIndicator qpWitnessSet x =
      VariationalAnalysis.charIndicator {u : Fin 4 → ℝ | MvPolynomial.eval u Pball ≤ 0} w := by
    by_cases hm : x ∈ qpWitnessSet
    · rw [VariationalAnalysis.charIndicator_of_mem hm,
        VariationalAnalysis.charIndicator_of_mem (hmem_iff.1 hm)]
    · rw [VariationalAnalysis.charIndicator_of_notMem hm,
        VariationalAnalysis.charIndicator_of_notMem (mt hmem_iff.2 hm)]
  have hquad_eq : (3 / 2 : ℝ) * ‖x - y‖ ^ 2 + qpG qpWitnessMatrix 0 y =
      MvPolynomial.eval w Pquad := by
    simp [Pquad, X, C, x, y, qpG_def, qpWitnessMatrix, EuclideanSpace.norm_sq_eq, PiLp.inner_apply,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two, sq_abs]; ring
  change objectiveL qpF (qpQ qpWitnessSet 3) (qpG qpWitnessMatrix 0) (jointPair x y) = _
  rw [objectiveL_jointPair, qpF_def, EReal.coe_zero, zero_add, qpQ_def, jointPair_fst,
    jointPair_snd, add_assoc, ← EReal.coe_add, hind_eq, hquad_eq]

end NonconvexQP

end Papers.arxiv_2306_04208
