module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14235.ProblemSetup
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Entropy, KL Divergence, and Lower-Level Mirror Descent for `arXiv:2306.14235`

Formalizes Appendix B, Lemmas 1–2 (`lemma:GlobBndErr`, `lemma:Lipschtz-ln_h`), Lemmas 12–14
(`lemma:Dynamics-h^k,t`, `lemma:FixedPoint-h^k,t`, `lemma:Iters_SmplxIntr`), and Remark 4
(`remark:FP-indp_alpha`): entropy/objective gradients, Pinsker/Bregman bounds, strong convexity,
closed-form PMD optimality, variational KKT optimality and uniqueness of `h*(y)`, interior
invariance of `ℋ̃` for `0 ≤ α_k` and `η α_k ≤ 1`, global KL bound, and Lipschitz bounds on `ℋ̃`.
-/

public section

namespace Papers.arxiv_2306_14235

open Filter Set Topology
open scoped InnerProductSpace

section PreliminariesAndGradients

variable {ι : Type*} {β : ι → Type*} {α : Type*}

/-- Coordinatewise logarithm `∇ ψ̄_H(h) = ln(h)` for `h : LowerSpace ι β`. -/
noncomputable def gradLog (h : LowerSpace ι β) : LowerSpace ι β :=
  WithLp.toLp 2 fun p ↦ Real.log (h.ofLp p)

/-- Definitional equation for `gradLog`. -/
theorem gradLog_def (h : LowerSpace ι β) :
    gradLog h = WithLp.toLp 2 fun p ↦ Real.log (h.ofLp p) := (rfl)

/-- Coordinate evaluation of `gradLog`. -/
@[simp] theorem gradLog_apply (h : LowerSpace ι β) (p : Σ i, β i) :
    (gradLog h).ofLp p = Real.log (h.ofLp p) := (rfl)

/-- Rewrites `gradGEta` in terms of `gradH` and `gradLog`. -/
theorem gradGEta_eq_gradH_add_smul_gradLog [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
    [Fintype α] [Nonempty α] [DecidableEq α]
    (P : ProblemData ι β α) (h : LowerSpace ι β) (y : UpperSpace α) :
    gradGEta P h y = gradH P.g h y + P.η • gradLog h := by rw [gradGEta_def]; rfl

private lemma hasDerivAt_negEntropy1D {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (Real.log x) x := by
  have h := ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx)).sub (hasDerivAt_id' x)
  rwa [show 1 * Real.log x + x * x⁻¹ - 1 = Real.log x by rw [mul_inv_cancel₀ hx]; ring] at h

private lemma hasGradientAt_sum_negEntropy {κ : Type*} [Fintype κ]
    {p : EuclideanSpace ℝ κ} (hp : ∀ j, 0 < p.ofLp j) :
    HasGradientAt (fun q : EuclideanSpace ℝ κ ↦
        ∑ j, (q.ofLp j * Real.log (q.ofLp j) - q.ofLp j))
      (WithLp.toLp 2 fun j ↦ Real.log (p.ofLp j)) p := by
  let L (j : κ) : EuclideanSpace ℝ κ →L[ℝ] ℝ :=
    { toFun := fun q ↦ q.ofLp j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j }
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (hasDerivAt_negEntropy1D (hp j).ne').comp_hasFDerivAt p (L j).hasFDerivAt).congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    show ∀ j, (L j) v = v.ofLp j from fun _ ↦ rfl, mul_comm]

/-- Gradient of the single-block negative Shannon entropy on the positive orthant. -/
theorem hasGradientAt_shannonNegEntropy {κ : Type*} [Fintype κ]
    {p : EuclideanSpace ℝ κ} (hp : ∀ j, 0 < p.ofLp j) :
    HasGradientAt shannonNegEntropy (WithLp.toLp 2 fun j ↦ Real.log (p.ofLp j)) p := by
  rw [show (shannonNegEntropy (κ := κ)) = fun q ↦
    ∑ j, (q.ofLp j * Real.log (q.ofLp j) - q.ofLp j) from funext shannonNegEntropy_def]
  exact hasGradientAt_sum_negEntropy hp

/-- Gradient of the product negative Shannon entropy on the positive orthant. -/
theorem hasGradientAt_prodNegEntropy [Fintype ι] [∀ i, Fintype (β i)]
    {h : LowerSpace ι β} (hh : ∀ p, 0 < h.ofLp p) :
    HasGradientAt prodNegEntropy (gradLog h) h := by
  rw [show (prodNegEntropy (ι := ι) (β := β)) = fun q : LowerSpace ι β ↦
      ∑ p : Σ i, β i, (q.ofLp p * Real.log (q.ofLp p) - q.ofLp p) by
    ext q; simp [prodNegEntropy_def, shannonNegEntropy_def, Fintype.sum_sigma], gradLog_def]
  exact hasGradientAt_sum_negEntropy hh

private lemma hasGradientAt_g_slice [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
    [Fintype α] [Nonempty α] [DecidableEq α] (P : ProblemData ι β α)
    {h : LowerSpace ι β} {y : UpperSpace α} (hh : h ∈ P.Uh) (hy : y ∈ P.Uy) :
    HasGradientAt (fun h' ↦ P.g (joinZY h' y)) (gradH P.g h y) h := by
  have hd : DifferentiableAt ℝ P.g (joinZY h y) :=
    (P.hg_contDiff.differentiableOn (by simp)).differentiableAt
      (P.domain_isOpen.mem_nhds (P.joinZY_mem_domain hh hy))
  have hjoin : DifferentiableAt ℝ (fun h' : LowerSpace ι β ↦ joinZY h' y) h := by
    rw [show (fun h' : LowerSpace ι β ↦ joinZY h' y) =
      fun h' ↦ joinZYLeftCLM h' + joinZYRightCLM y from funext fun h' ↦ joinZY_eq_add_clm h' y]
    exact joinZYLeftCLM.differentiableAt.add_const _
  rw [gradH_eq_gradient P.g hd]; exact (hd.comp h hjoin).hasGradientAt

/-- Gradient of the regularized lower-level objective `g^η(·, y)` on `P.Uh ∩ {h > 0}`. -/
theorem hasGradientAt_gEta [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
    [Fintype α] [Nonempty α] [DecidableEq α] (P : ProblemData ι β α) {h : LowerSpace ι β}
    {y : UpperSpace α} (hh : h ∈ P.Uh) (hh_pos : ∀ p, 0 < h.ofLp p) (hy : y ∈ P.Uy) :
    HasGradientAt (fun h' ↦ gEta P h' y) (gradGEta P h y) h := by
  rw [show (fun h' ↦ gEta P h' y) = fun h' ↦ P.g (joinZY h' y) + P.η * prodNegEntropy h' from
      funext fun h' ↦ gEta_def P h' y, hasGradientAt_iff_hasFDerivAt]
  refine ((hasGradientAt_g_slice P hh hy).hasFDerivAt.add
    ((hasGradientAt_prodNegEntropy hh_pos).hasFDerivAt.const_mul P.η)).congr_fderiv ?_
  ext v; simp [gradGEta_eq_gradH_add_smul_gradLog]

end PreliminariesAndGradients

section ConvexityAndKL

variable {ι : Type*} {β : ι → Type*}

private lemma mem_simplexBlock_iff_of_fintype {i : ι} [Fintype (β i)] {p : BlockSpace β i} :
    p ∈ simplexBlock β i ↔ (∀ j, 0 ≤ p.ofLp j) ∧ ∑ j, p.ofLp j = 1 := by
  rw [simplexBlock_def, Set.mem_ofPred_eq, Convexity.StdSimplex.range_toFun_comp_weights]
  simp [Set.mem_iInter]

private lemma blockVec_mem_simplexBlock {h : LowerSpace ι β} (hh : h ∈ simplexProd ι β) (i : ι) :
    blockVec h i ∈ simplexBlock β i := by rw [simplexProd_def] at hh; exact hh i

private lemma coord_le_one_of_simplexBlock {i : ι} [Finite (β i)] {p : BlockSpace β i}
    (hp : p ∈ simplexBlock β i) (j : β i) : p.ofLp j ≤ 1 := by
  let : Fintype (β i) := Fintype.ofFinite (β i)
  have hi := mem_simplexBlock_iff_of_fintype.mp hp
  simpa [hi.2] using Finset.single_le_sum (fun j' _ ↦ hi.1 j') (Finset.mem_univ j)

private lemma convexOn_finset_sum {E κ : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Finset κ} {f : κ → E → ℝ}
    (hf : ∀ k ∈ t, ConvexOn ℝ s (f k)) : ConvexOn ℝ s (fun x ↦ ∑ k ∈ t, f k x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hs
  | @insert a t ha ih =>
      rw [show (fun x ↦ ∑ k ∈ insert a t, f k x) =
        (fun x ↦ f a x) + fun x ↦ ∑ k ∈ t, f k x from funext fun x ↦ Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma convexOn_negEntropy1D_sub_half_sq :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ t * Real.log t - t - (1 / 2 : ℝ) * t ^ 2) := by
  let φ : ℝ → ℝ := fun t ↦ t * Real.log t - t - (1 / 2 : ℝ) * t ^ 2
  have hd1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (Real.log t - t) t := fun t ht ↦
    (hasDerivAt_negEntropy1D ht.1.ne').sub
      (by simpa using (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
  have hd2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv φ) (t⁻¹ - 1) t := fun t ht ↦
    ((Real.hasDerivAt_log ht.1.ne').sub (hasDerivAt_id' t)).congr_of_eventuallyEq
      (Set.EqOn.eventuallyEq_of_mem (fun u hu ↦ (hd1 u hu).deriv) (isOpen_Ioo.mem_nhds ht))
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) ((Real.continuous_mul_log.sub
      continuous_id).sub (continuous_const.mul (continuous_pow 2))).continuousOn
    (by rw [interior_Icc]; exact fun t ht ↦ (hd1 t ht).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; exact fun t ht ↦ (hd2 t ht).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [Function.iterate_succ_apply', Function.iterate_one, (hd2 t ht).deriv]
  linarith [(one_le_inv₀ ht.1).mpr ht.2.le]

private lemma convexOn_tangent_le_1d {s : Set ℝ} {φ : ℝ → ℝ} {x y d : ℝ}
    (hφ : ConvexOn ℝ s φ) (hx : x ∈ s) (hy : y ∈ s) (hd : HasDerivAt φ d y) :
    φ y + d * (x - y) ≤ φ x := by
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have := hφ.le_slope_of_hasDerivAt hy hx hyx hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hyx)] at this; linarith
  · simp
  · have := hφ.slope_le_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at this; linarith

/-- Elementary 1D Bregman/Pinsker bound `(1/2)(x - y)^2 ≤ x ln(x/y) - (x - y)` on `(0, 1]`. -/
theorem half_sq_sub_le_mul_log_div {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) : (1 / 2 : ℝ) * (x - y) ^ 2 ≤ x * Real.log (x / y) - (x - y) := by
  have hdy : HasDerivAt (fun t : ℝ ↦ t * Real.log t - t - (1 / 2 : ℝ) * t ^ 2)
      (Real.log y - y) y := (hasDerivAt_negEntropy1D hy0.ne').sub
    (by simpa using (hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ))
  have htan :=
    convexOn_tangent_le_1d convexOn_negEntropy1D_sub_half_sq ⟨hx0, hx1⟩ ⟨hy0.le, hy1⟩ hdy
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp only [zero_mul, Real.log_zero, sub_zero, zero_pow two_ne_zero, mul_zero,
      zero_sub] at htan ⊢; linarith
  · rw [Real.log_div hxpos.ne' hy0.ne']; linarith

/-- Block-level Pinsker quadratic lower bound `(1 / 2) ‖p - q‖^2 ≤ D_KL(p, q)`. -/
theorem half_norm_sq_le_klDivBlock {i : ι} [Fintype (β i)] {p q : BlockSpace β i}
    (hp : p ∈ simplexBlock β i) (hq : q ∈ simplexBlock β i) (hq_pos : ∀ j, 0 < q.ofLp j) :
    (1 / 2 : ℝ) * ‖p - q‖ ^ 2 ≤ klDivBlock p q := by
  rw [EuclideanSpace.norm_sq_eq, klDivBlock_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_; rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact half_sq_sub_le_mul_log_div ((mem_simplexBlock_iff_of_fintype.mp hp).1 j)
    (coord_le_one_of_simplexBlock hp j) (hq_pos j) (coord_le_one_of_simplexBlock hq j)

/-- Product-level Pinsker quadratic lower bound `(1 / 2) ‖h - h'‖^2 ≤ D̄_KL(h, h')`. -/
theorem half_norm_sq_le_klDivProd [Fintype ι] [∀ i, Fintype (β i)]
    {h h' : LowerSpace ι β} (hh : h ∈ simplexProd ι β) (hh' : h' ∈ posSimplexProd ι β) :
    (1 / 2 : ℝ) * ‖h - h'‖ ^ 2 ≤ klDivProd h h' := by
  have hm := mem_posSimplexProd_iff.mp hh'
  rw [norm_sq_lowerSpace_eq_sum_blockVec, klDivProd_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show blockVec (h - h') i = blockVec h i - blockVec h' i by ext j; simp]
  exact half_norm_sq_le_klDivBlock (blockVec_mem_simplexBlock hh i)
    (blockVec_mem_simplexBlock hm.1 i) fun j ↦ by simpa [blockVec_apply] using hm.2 ⟨i, j⟩

/-- Nonnegativity of the product KL divergence on `ℋ × int(ℋ)`. -/
theorem klDivProd_nonneg [Fintype ι] [∀ i, Fintype (β i)]
    {h h' : LowerSpace ι β} (hh : h ∈ simplexProd ι β) (hh' : h' ∈ posSimplexProd ι β) :
    0 ≤ klDivProd h h' := le_trans (by positivity) (half_norm_sq_le_klDivProd hh hh')

/-- Zero characterization of the product KL divergence on `ℋ × int(ℋ)`. -/
theorem klDivProd_eq_zero_iff [Fintype ι] [∀ i, Fintype (β i)]
    {h h' : LowerSpace ι β} (hh : h ∈ simplexProd ι β) (hh' : h' ∈ posSimplexProd ι β) :
    klDivProd h h' = 0 ↔ h = h' := by
  refine ⟨fun hkl ↦ ?_, fun heq ↦ by
    subst heq; simp [klDivProd_def, klDivBlock_def,
      div_self ((mem_posSimplexProd_iff.mp hh').2 _).ne']⟩
  have hle := half_norm_sq_le_klDivProd hh hh'; rw [hkl] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (h - h')]))

/-- Strong convexity of the single-block negative Shannon entropy on `ℋ_i` with modulus `1`. -/
theorem shannonNegEntropy_strongConvexOn {i : ι} [Fintype (β i)] :
    StrongConvexOn (simplexBlock β i) 1 (shannonNegEntropy (κ := β i)) := by
  rw [strongConvexOn_iff_convex]
  have hconv : Convex ℝ (simplexBlock β i) := fun x hx y hy a b ha hb hab ↦ by
    rw [mem_simplexBlock_iff_of_fintype] at hx hy ⊢
    exact ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]⟩
  refine (convexOn_finset_sum hconv (t := Finset.univ) (f := fun (j : β i) (p : BlockSpace β i) ↦
      p.ofLp j * Real.log (p.ofLp j) - p.ofLp j - (1 / 2 : ℝ) * (p.ofLp j) ^ 2)
    fun j _ ↦ (convexOn_negEntropy1D_sub_half_sq.comp_linearMap
      (EuclideanSpace.projₗ (𝕜 := ℝ) j)).subset (fun p hp ↦
        ⟨(mem_simplexBlock_iff_of_fintype.mp hp).1 j, coord_le_one_of_simplexBlock hp j⟩)
      hconv).congr fun p _ ↦ by
    simp [shannonNegEntropy_def, EuclideanSpace.norm_sq_eq, Finset.sum_sub_distrib,
      Finset.mul_sum]

/-- Strong convexity of the product negative Shannon entropy on `ℋ` with modulus `1`. -/
theorem prodNegEntropy_strongConvexOn [Fintype ι] [∀ i, Fintype (β i)] :
    StrongConvexOn (simplexProd ι β) 1 (prodNegEntropy (ι := ι) (β := β)) := by
  rw [strongConvexOn_iff_convex]
  refine (convexOn_finset_sum convex_simplexProd (t := Finset.univ)
    (f := fun (i : ι) (h : LowerSpace ι β) ↦
      shannonNegEntropy (blockVec h i) - (1 / 2 : ℝ) * ‖blockVec h i‖ ^ 2)
    fun i _ ↦ ?_).congr fun h _ ↦ by
      simp [prodNegEntropy_def, norm_sq_lowerSpace_eq_sum_blockVec, Finset.sum_sub_distrib,
        Finset.mul_sum]
  let L : LowerSpace ι β →ₗ[ℝ] BlockSpace β i :=
    { toFun := fun h ↦ blockVec h i, map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  exact ((strongConvexOn_iff_convex.mp shannonNegEntropy_strongConvexOn).comp_linearMap L).subset
    (fun _ hh ↦ blockVec_mem_simplexBlock hh i) convex_simplexProd

/-- Strong convexity of `g^η(·, y)` on `ℋ` with modulus `η`. -/
theorem gEta_strongConvexOn {α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
    [Fintype α] [Nonempty α] [DecidableEq α]
    (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.Uy) :
    StrongConvexOn (simplexProd ι β) P.η (fun h ↦ gEta P h y) := by
  rw [strongConvexOn_iff_convex]
  refine (((P.hg_convex y hy).subset simplexProd_subset_nonnegOrthant convex_simplexProd).add
    ((strongConvexOn_iff_convex.mp prodNegEntropy_strongConvexOn).smul
      P.hη_pos.le)).congr fun h _ ↦ ?_
  simp only [Pi.add_apply, gEta_def]; ring

/-- Bregman identity expressing `D̄_KL(h, h')` via `prodNegEntropy` and `gradLog`. -/
theorem klDivProd_eq_bregman [Fintype ι] [∀ i, Fintype (β i)]
    {h h' : LowerSpace ι β} (hh : h ∈ simplexProd ι β) (hh' : h' ∈ posSimplexProd ι β) :
    klDivProd h h' = prodNegEntropy h - prodNegEntropy h' - ⟪gradLog h', h - h'⟫_ℝ := by
  have hm := mem_posSimplexProd_iff.mp hh'
  rw [inner_lowerSpace_eq_sum_blockVec, klDivProd_def, prodNegEntropy_def, prodNegEntropy_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [klDivBlock_def, shannonNegEntropy_def, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, blockVec_apply, PiLp.sub_apply, gradLog_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_lt_of_le (((mem_simplexProd_iff.mp hh) i).1 j) with hz | hpos
  · rw [← hz]; simp only [zero_div, Real.log_zero, mul_zero, zero_sub, sub_neg_eq_add]; ring
  · rw [Real.log_div hpos.ne' (hm.2 ⟨i, j⟩).ne']; ring

/-- Bregman three-point identity for `klDivProd`. -/
theorem klDivProd_three_point [Fintype ι] [∀ i, Fintype (β i)] {u v w : LowerSpace ι β}
    (hu : u ∈ simplexProd ι β) (hv : v ∈ posSimplexProd ι β) (hw : w ∈ posSimplexProd ι β) :
    klDivProd u w - klDivProd u v - klDivProd v w = ⟪gradLog v - gradLog w, u - v⟫_ℝ := by
  rw [klDivProd_eq_bregman hu hw, klDivProd_eq_bregman hu hv,
    klDivProd_eq_bregman (mem_posSimplexProd_iff.mp hv).1 hw,
    show u - w = (u - v) + (v - w) by abel, inner_add_right, inner_sub_left]; ring

private lemma tendsto_slope_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x d g : E} (hg : HasGradientAt f g x) :
    Tendsto (fun t : ℝ ↦ (f (x + t • d) - f x) / t) (𝓝[>] 0) (𝓝 ⟪g, d⟫_ℝ) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x)
  have hg0 : HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (x + (0 : ℝ) • d) := by
    simpa using hasGradientAt_iff_hasFDerivAt.mp hg
  have hφ := hg0.comp_hasDerivAt 0 hline; rw [InnerProductSpace.toDual_apply_apply] at hφ
  exact ((hasDerivAt_iff_tendsto_slope.mp hφ).mono_left (nhdsWithin_mono 0 fun _ ht ↦
    (Set.mem_Ioi.mp ht).ne')).congr fun t ↦ by simp [slope_def_field]

private lemma convexOn_tangent_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {s : Set E} {f : E → ℝ} {x y g : E}
    (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hg : HasGradientAt f g x) :
    f x + ⟪g, y - x⟫_ℝ ≤ f y := by
  have hev : ∀ᶠ t in 𝓝[>] 0, (f (x + t • (y - x)) - f x) / t ≤ f y - f x := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    rw [div_le_iff₀ ht.1, show x + t • (y - x) = (1 - t) • x + t • y by
      rw [sub_smul, one_smul, smul_sub]; abel]
    have hc := hf.2 hx hy (sub_nonneg.mpr ht.2) ht.1.le (by ring)
    simp only [smul_eq_mul] at hc; linarith
  linarith [le_of_tendsto (tendsto_slope_line hg) hev]

/-- Bregman lower bound `g^η(h', y) + ⟨∇_h g^η(h', y), h - h'⟩ + η D̄_KL(h, h') ≤ g^η(h, y)`. -/
theorem gEta_klBregman_lower {α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
    [Fintype α] [Nonempty α] [DecidableEq α] (P : ProblemData ι β α) {y : UpperSpace α}
    (hy : y ∈ P.Uy) {h h' : LowerSpace ι β} (hh : h ∈ simplexProd ι β)
    (hh' : h' ∈ posSimplexProd ι β) :
    gEta P h' y + ⟪gradGEta P h' y, h - h'⟫_ℝ + P.η * klDivProd h h' ≤ gEta P h y := by
  have hm := mem_posSimplexProd_iff.mp hh'
  have hg_tan := convexOn_tangent_le
    ((P.hg_convex y hy).subset simplexProd_subset_nonnegOrthant convex_simplexProd) hm.1 hh
    (hasGradientAt_g_slice P (P.hUh_cov hm.1) hy)
  rw [gEta_def, gEta_def, gradGEta_eq_gradH_add_smul_gradLog, inner_add_left, inner_smul_left,
    conj_trivial, klDivProd_eq_bregman hh hh', mul_sub, mul_sub]
  linarith

private lemma single_ofLp_apply {κ : Type*} [DecidableEq κ] (p q : κ) (c : ℝ) :
    (EuclideanSpace.single p c : EuclideanSpace ℝ κ).ofLp q = if q = p then c else 0 := by
  change (Pi.single p c : κ → ℝ) q = _; rw [Pi.single_apply]

private lemma perturb_mem_simplexProd [Finite ι] [DecidableEq ι]
    [∀ i, Finite (β i)] [∀ i, DecidableEq (β i)] {h : LowerSpace ι β}
    (hh : h ∈ simplexProd ι β) {i : ι} (j₁ j₂ : β i) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ h.ofLp ⟨i, j₂⟩) : h + t • (EuclideanSpace.single ⟨i, j₁⟩ (1 : ℝ) -
      EuclideanSpace.single ⟨i, j₂⟩ (1 : ℝ)) ∈ simplexProd ι β := by
  let : Fintype ι := Fintype.ofFinite ι
  let : ∀ k, Fintype (β k) := fun k ↦ Fintype.ofFinite (β k)
  let d : LowerSpace ι β :=
    EuclideanSpace.single ⟨i, j₁⟩ (1 : ℝ) - EuclideanSpace.single ⟨i, j₂⟩ (1 : ℝ)
  change h + t • d ∈ simplexProd ι β; by_cases hj : j₁ = j₂
  · subst hj; simpa [d] using hh
  · rw [mem_simplexProd_iff]; intro i'; have hi' := (mem_simplexProd_iff.mp hh) i'
    by_cases hii : i' = i
    · subst hii
      have hc (j' : β i') : (h + t • d).ofLp ⟨i', j'⟩ =
          h.ofLp ⟨i', j'⟩ + (if j' = j₁ then t else 0) - (if j' = j₂ then t else 0) := by
        simp only [d, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          single_ofLp_apply, Sigma.ext_iff, heq_eq_eq, true_and]; split_ifs <;> ring
      refine ⟨fun j' ↦ ?_, ?_⟩
      · rw [hc j']; by_cases h2 : j' = j₂
        · subst h2; simp only [ite_true]; split_ifs <;> linarith [hi'.1 j']
        · simp only [ite_eq_right_iff.mpr (fun q ↦ (h2 q).elim), sub_zero]
          split_ifs <;> linarith [hi'.1 j']
      · simp_rw [hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, hi'.2]; ring
    · have hc (j' : β i') : (h + t • d).ofLp ⟨i', j'⟩ = h.ofLp ⟨i', j'⟩ := by
        have h1 : (⟨i', j'⟩ : Σ k, β k) ≠ ⟨i, j₁⟩ := fun q ↦ hii (congrArg Sigma.fst q)
        have h2 : (⟨i', j'⟩ : Σ k, β k) ≠ ⟨i, j₂⟩ := fun q ↦ hii (congrArg Sigma.fst q)
        simp [d, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, h1, h2]
      exact ⟨fun j' ↦ by rw [hc j']; exact hi'.1 j', by simp_rw [hc, hi'.2]⟩

private lemma prodNegEntropy_perturb_sub [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {h : LowerSpace ι β} {i : ι}
    {j₁ j₂ : β i} (hj : j₁ ≠ j₂) (t : ℝ) :
    let d : LowerSpace ι β :=
      EuclideanSpace.single ⟨i, j₁⟩ (1 : ℝ) - EuclideanSpace.single ⟨i, j₂⟩ (1 : ℝ)
    let φ : ℝ → ℝ := fun x ↦ x * Real.log x - x
    prodNegEntropy (h + t • d) - prodNegEntropy h =
      (φ (h.ofLp ⟨i, j₁⟩ + t) - φ (h.ofLp ⟨i, j₁⟩)) +
        (φ (h.ofLp ⟨i, j₂⟩ - t) - φ (h.ofLp ⟨i, j₂⟩)) := by
  intro d φ; have hpne : (⟨i, j₁⟩ : Σ k, β k) ≠ ⟨i, j₂⟩ := fun heq ↦ hj (by cases heq; rfl)
  rw [show prodNegEntropy (h + t • d) - prodNegEntropy h =
        ∑ p : Σ k, β k, (φ ((h + t • d).ofLp p) - φ (h.ofLp p)) by
      simp [prodNegEntropy_def, shannonNegEntropy_def, Fintype.sum_sigma,
        ← Finset.sum_sub_distrib, φ],
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, j₁⟩ : Σ k, β k)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpne.symm, Finset.mem_univ _⟩),
    Finset.sum_eq_zero fun p hp ↦ by
      have h2 := (Finset.mem_erase.mp hp).1
      have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      simp [d, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, h1, h2],
    add_zero, show (h + t • d).ofLp ⟨i, j₁⟩ = h.ofLp ⟨i, j₁⟩ + t by
      simp [d, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hpne],
    show (h + t • d).ofLp ⟨i, j₂⟩ = h.ofLp ⟨i, j₂⟩ - t by
      simp [d, PiLp.add_apply, PiLp.smul_apply, hpne.symm, sub_eq_add_neg]]

end ConvexityAndKL

section ProblemDataResults

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

private lemma pmdStep_denom_pos (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    {h : LowerSpace ι β} (hh : h ∈ posSimplexProd ι β) (i : ι) :
    0 < ∑ j' : β i, h.ofLp ⟨i, j'⟩ * Real.exp (-αk * (gradGEta P h y).ofLp ⟨i, j'⟩) :=
  Finset.sum_pos (fun j' _ ↦ mul_pos ((mem_posSimplexProd_iff.mp hh).2 ⟨i, j'⟩)
    (Real.exp_pos _)) Finset.univ_nonempty

/-- The PMD update preserves the relative interior `int(ℋ)` of the product of simplices. -/
theorem pmdStep_mem_posSimplexProd (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    {h : LowerSpace ι β} (hh : h ∈ posSimplexProd ι β) :
    pmdStep P αk y h ∈ posSimplexProd ι β := by
  have hm := mem_posSimplexProd_iff.mp hh
  refine mem_posSimplexProd_iff.mpr
    ⟨mem_simplexProd_iff.mpr fun i ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨i, j⟩ ↦ ?_⟩
  · rw [pmdStep_apply]; exact div_nonneg
      (mul_nonneg (hm.2 ⟨i, j⟩).le (Real.exp_pos _).le) (pmdStep_denom_pos P αk y hh i).le
  · simp only [pmdStep_apply, ← Finset.sum_div]
    exact div_self (pmdStep_denom_pos P αk y hh i).ne'
  · rw [pmdStep_apply]
    exact div_pos (mul_pos (hm.2 ⟨i, j⟩) (Real.exp_pos _)) (pmdStep_denom_pos P αk y hh i)

/-- First-order variational inequality for the closed-form PMD step `h^+ = pmdStep P αk y h'`. -/
theorem pmdStep_variational (P : ProblemData ι β α) {αk : ℝ} (hα : 0 < αk)
    (y : UpperSpace α) {h' h : LowerSpace ι β}
    (hh' : h' ∈ posSimplexProd ι β) (hh : h ∈ simplexProd ι β) :
    0 ≤ ⟪gradLog (pmdStep P αk y h') - gradLog h' + αk • gradGEta P h' y,
      h - pmdStep P αk y h'⟫_ℝ := by
  have _ := hα; have hm' := mem_posSimplexProd_iff.mp hh'
  have hnext := mem_posSimplexProd_iff.mp (pmdStep_mem_posSimplexProd P αk y hh')
  have hcoord (i : ι) (j : β i) :
      (gradLog (pmdStep P αk y h') - gradLog h' + αk • gradGEta P h' y).ofLp ⟨i, j⟩ =
        -Real.log (∑ j' : β i,
          h'.ofLp ⟨i, j'⟩ * Real.exp (-αk * (gradGEta P h' y).ofLp ⟨i, j'⟩)) := by
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gradLog_apply,
      pmdStep_apply]
    have hpos' := hm'.2 ⟨i, j⟩
    rw [Real.log_div (mul_pos hpos' (Real.exp_pos _)).ne' (pmdStep_denom_pos P αk y hh' i).ne',
      Real.log_mul hpos'.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [inner_lowerSpace_eq_sum_blockVec]
  exact (Finset.sum_eq_zero fun i _ ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, blockVec_apply, PiLp.sub_apply,
      hcoord, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      ((mem_simplexProd_iff.mp hh) i).2, ((mem_simplexProd_iff.mp hnext.1) i).2, sub_self,
      zero_mul, neg_zero]).ge

/-- Optimality of the closed-form PMD update as the minimizer of the linearized KL subproblem. -/
theorem pmdStep_isMinOn (P : ProblemData ι β α) {αk : ℝ} (hα : 0 < αk)
    (y : UpperSpace α) {h' : LowerSpace ι β} (hh' : h' ∈ posSimplexProd ι β) :
    IsMinOn (fun h ↦ gEta P h' y + ⟪gradGEta P h' y, h - h'⟫_ℝ + (1 / αk) * klDivProd h h')
      (simplexProd ι β) (pmdStep P αk y h') := by
  intro h hh; dsimp only; set hp := pmdStep P αk y h'
  change gEta P h' y + ⟪gradGEta P h' y, hp - h'⟫_ℝ + (1 / αk) * klDivProd hp h' ≤
    gEta P h' y + ⟪gradGEta P h' y, h - h'⟫_ℝ + (1 / αk) * klDivProd h h'
  have hnext : hp ∈ posSimplexProd ι β := pmdStep_mem_posSimplexProd P αk y hh'
  have h3pt := klDivProd_three_point hh hnext hh'
  have hvar : 0 ≤ ⟪gradLog hp - gradLog h', h - hp⟫_ℝ + αk * ⟪gradGEta P h' y, h - hp⟫_ℝ := by
    simpa only [inner_add_left, inner_smul_left, conj_trivial] using
      pmdStep_variational P hα y hh' hh
  have hmul : 0 ≤ (1 / αk) * ⟪gradLog hp - gradLog h', h - hp⟫_ℝ +
      ⟪gradGEta P h' y, h - hp⟫_ℝ := by
    simpa [mul_add, ← mul_assoc, hα.ne'] using mul_nonneg (one_div_pos.mpr hα).le hvar
  have hinner : ⟪gradGEta P h' y, h - h'⟫_ℝ - ⟪gradGEta P h' y, hp - h'⟫_ℝ =
      ⟪gradGEta P h' y, h - hp⟫_ℝ := by rw [← inner_sub_right]; congr 1; abel
  have hdiff : (1 / αk) * klDivProd h h' - (1 / αk) * klDivProd hp h' =
      (1 / αk) * klDivProd h hp + (1 / αk) * ⟪gradLog hp - gradLog h', h - hp⟫_ℝ := by
    rw [← mul_sub, ← mul_add]; congr 1; linarith [h3pt]
  have hkl := mul_nonneg (one_div_pos.mpr hα).le (klDivProd_nonneg hh hnext)
  linarith

/-- First-order variational characterization of lower-level optimality on `int(ℋ)`. -/
theorem isLowerOpt_iff_variational (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.Uy)
    {h : LowerSpace ι β} (hh : h ∈ posSimplexProd ι β) :
    IsLowerOpt P y h ↔ ∀ h' ∈ simplexProd ι β, 0 ≤ ⟪gradGEta P h y, h' - h⟫_ℝ := by
  have hm := mem_posSimplexProd_iff.mp hh; constructor
  · intro hopt h' hh'; rw [isLowerOpt_def] at hopt
    refine ge_of_tendsto (tendsto_slope_line (hasGradientAt_gEta P (P.hUh_cov hm.1) hm.2 hy)) ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    refine div_nonneg (sub_nonneg.mpr (hopt.2 _ ?_)) ht.1.le
    rw [show h + t • (h' - h) = (1 - t) • h + t • h' by rw [sub_smul, one_smul, smul_sub]; abel]
    exact convex_simplexProd hm.1 hh' (sub_nonneg.mpr ht.2) ht.1.le (by ring)
  · intro hvar; refine (isLowerOpt_def P y h).mpr ⟨hm.1, fun h' hh' ↦ ?_⟩
    linarith [gEta_klBregman_lower P hy hh' hh, hvar h' hh',
      mul_nonneg P.hη_pos.le (klDivProd_nonneg hh' hh)]

/-- Any lower-level minimizer `h` for `y ∈ P.Uy` lies strictly in `int(ℋ)`. -/
theorem isLowerOpt_mem_posSimplexProd (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.Uy)
    {h : LowerSpace ι β} (hh : IsLowerOpt P y h) : h ∈ posSimplexProd ι β := by
  rw [isLowerOpt_def] at hh; refine mem_posSimplexProd_iff.mpr ⟨hh.1, fun ⟨i, j₁⟩ ↦ ?_⟩
  by_contra hnot; have hi := (mem_simplexProd_iff.mp hh.1) i
  have hzero : h.ofLp ⟨i, j₁⟩ = 0 := le_antisymm (le_of_not_gt hnot) (hi.1 j₁)
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : β i, 0 < h.ofLp ⟨i, j₂⟩ := by
    by_contra hall; push Not at hall
    linarith [hi.2, Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) ↦ hall j]
  have hj : j₁ ≠ j₂ := fun heq ↦ by subst heq; linarith
  let d : LowerSpace ι β :=
    EuclideanSpace.single ⟨i, j₁⟩ (1 : ℝ) - EuclideanSpace.single ⟨i, j₂⟩ (1 : ℝ)
  let φ : ℝ → ℝ := fun x ↦ x * Real.log x - x
  have hφ2 := (hasDerivAt_negEntropy1D (x := h.ofLp ⟨i, j₂⟩ - 0) (by simpa using hj₂.ne')).comp
    (0 : ℝ) (by simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (h.ofLp ⟨i, j₂⟩))
  have hslope_φ2 : Tendsto (fun t : ℝ ↦ (φ (h.ofLp ⟨i, j₂⟩ - t) - φ (h.ofLp ⟨i, j₂⟩)) / t)
      (𝓝[>] 0) (𝓝 (-Real.log (h.ofLp ⟨i, j₂⟩))) :=
    (((hasDerivAt_iff_tendsto_slope.mp hφ2).mono_left (nhdsWithin_mono 0 fun _ ht ↦
      (Set.mem_Ioi.mp ht).ne')).congr fun t ↦ by simp [φ, slope_def_field]).trans (by simp)
  have hslope_φ1 :
      Tendsto (fun t : ℝ ↦ (φ (h.ofLp ⟨i, j₁⟩ + t) - φ (h.ofLp ⟨i, j₁⟩)) / t) (𝓝[>] 0) atBot :=
    (Real.tendsto_log_nhdsGT_zero.atBot_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr'
      (by filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [φ, hzero, zero_add, zero_mul, Real.log_zero, sub_zero]
          field_simp [ht.ne']; ring)
  have h_eq (t : ℝ) : (gEta P (h + t • d) y - gEta P h y) / t =
      (P.g (joinZY (h + t • d) y) - P.g (joinZY h y)) / t + P.η *
        ((φ (h.ofLp ⟨i, j₁⟩ + t) - φ (h.ofLp ⟨i, j₁⟩)) / t +
          (φ (h.ofLp ⟨i, j₂⟩ - t) - φ (h.ofLp ⟨i, j₂⟩)) / t) := by
    have hp := prodNegEntropy_perturb_sub (h := h) hj t; dsimp only [d, φ] at hp ⊢
    rw [gEta_def, gEta_def, eq_add_of_sub_eq' hp]; ring
  have hslope_gEta : Tendsto (fun t : ℝ ↦ (gEta P (h + t • d) y - gEta P h y) / t)
      (𝓝[>] 0) atBot :=
    ((tendsto_slope_line (d := d) (hasGradientAt_g_slice P (P.hUh_cov hh.1) hy)).add_atBot
      ((hslope_φ1.atBot_add hslope_φ2).const_mul_atBot P.hη_pos)).congr (fun t ↦ (h_eq t).symm)
  obtain ⟨t, hneg, ht0, ht1⟩ :=
    ((tendsto_atBot.mp hslope_gEta (-1)).and (Ioc_mem_nhdsGT hj₂)).exists
  have hge : 0 ≤ (gEta P (h + t • d) y - gEta P h y) / t :=
    div_nonneg (sub_nonneg.mpr (hh.2 _ (perturb_mem_simplexProd hh.1 j₁ j₂ ht0.le ht1))) ht0.le
  linarith

/-- The optimal lower-level map `h*(y)` lies in `int(ℋ)` for every `y ∈ P.Uy`. -/
theorem hStar_mem_posSimplexProd (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.Uy) :
    hStar P y ∈ posSimplexProd ι β := isLowerOpt_mem_posSimplexProd P hy (hStar_isMin P hy)

/-- Equal-gradient KKT condition across coordinates within each population block. -/
theorem gradGEta_const_on_block_of_isLowerOpt (P : ProblemData ι β α) {y : UpperSpace α}
    (hy : y ∈ P.Uy) {h : LowerSpace ι β} (hh : IsLowerOpt P y h) (i : ι) (j₁ j₂ : β i) :
    (gradGEta P h y).ofLp ⟨i, j₁⟩ = (gradGEta P h y).ofLp ⟨i, j₂⟩ := by
  have hpos := isLowerOpt_mem_posSimplexProd P hy hh; have hm := mem_posSimplexProd_iff.mp hpos
  have hvar := (isLowerOpt_iff_variational P hy hpos).mp hh
  have hstep (a b : β i) : (gradGEta P h y).ofLp ⟨i, b⟩ ≤ (gradGEta P h y).ofLp ⟨i, a⟩ := by
    let ε := h.ofLp ⟨i, b⟩; have hε : 0 < ε := hm.2 ⟨i, b⟩
    have hineq := hvar _ (perturb_mem_simplexProd hm.1 a b hε.le (le_refl ε))
    rw [add_sub_cancel_left, inner_smul_right, inner_sub_right, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right] at hineq
    simp only [starRingEnd_apply, star_trivial, one_mul] at hineq
    linarith [nonneg_of_mul_nonneg_right hineq hε]
  exact le_antisymm (hstep j₂ j₁) (hstep j₁ j₂)

/-- The optimal lower-level map `h*(y)` lies in `ℋ̃` when `‖∇_h g(·, y)‖ ≤ Ω_g` on `ℋ`. -/
theorem hStar_mem_interiorSimplexProd_of_bound (P : ProblemData ι β α) {y : UpperSpace α}
    (hy : y ∈ P.Uy) (hb : ∀ h ∈ simplexProd ι β, ‖gradH P.g h y‖ ≤ P.Ωg) :
    hStar P y ∈ interiorSimplexProd ι β P.Ωg P.η := by
  have hmin := hStar_isMin P hy
  have hpos := mem_posSimplexProd_iff.mp (hStar_mem_posSimplexProd P hy)
  rw [interiorSimplexProd_def, mem_nuMinSimplexProd_iff]; refine ⟨hpos.1, fun ⟨i, j⟩ ↦ ?_⟩
  have hbnd (p : Σ k, β k) : |(gradH P.g (hStar P y) y).ofLp p| ≤ P.Ωg :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (gradH P.g (hStar P y) y) p).trans
      (hb (hStar P y) hpos.1)
  have hratio (j' : β i) :
      (hStar P y).ofLp ⟨i, j'⟩ ≤ Real.exp (2 * P.Ωg / P.η) * (hStar P y).ofLp ⟨i, j⟩ := by
    have hkkt := gradGEta_const_on_block_of_isLowerOpt P hy hmin i j' j
    simp only [gradGEta_apply] at hkkt
    have h1 := (abs_le.mp (hbnd ⟨i, j⟩)).2; have h2 := (abs_le.mp (hbnd ⟨i, j'⟩)).1
    have hld : Real.log ((hStar P y).ofLp ⟨i, j'⟩ / (hStar P y).ofLp ⟨i, j⟩) ≤
        2 * P.Ωg / P.η := by
      rw [Real.log_div (hpos.2 ⟨i, j'⟩).ne' (hpos.2 ⟨i, j⟩).ne', le_div_iff₀ P.hη_pos]; linarith
    exact (div_le_iff₀ (hpos.2 ⟨i, j⟩)).mp <| (Real.exp_le_exp.mpr hld).trans_eq'
      (Real.exp_log (div_pos (hpos.2 ⟨i, j'⟩) (hpos.2 ⟨i, j⟩)))
  have h1 : (1 : ℝ) ≤ ∑ _j' : β i, Real.exp (2 * P.Ωg / P.η) * (hStar P y).ofLp ⟨i, j⟩ :=
    ((mem_simplexProd_iff.mp hpos.1) i).2.symm.trans_le (Finset.sum_le_sum fun j' _ ↦ hratio j')
  simp only [Finset.sum_const, nsmul_eq_mul] at h1
  have hcard : (Fintype.card (β i) : ℝ) ≤ qMax ι β := by exact_mod_cast card_le_qMax ι β i
  have hsum_le : (1 : ℝ) ≤
      (qMax ι β : ℝ) * Real.exp (2 * P.Ωg / P.η) * (hStar P y).ofLp ⟨i, j⟩ :=
    h1.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le) (hpos.2 ⟨i, j⟩).le)
  rw [nuMin_def, div_le_iff₀ (qMax_pos ι β), show -2 * P.Ωg / P.η = -(2 * P.Ωg / P.η) by ring,
    Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- The optimal lower-level map `h*(y)` lies in `ℋ̃` for every `y ∈ P.C`. -/
theorem hStar_mem_interiorSimplexProd (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.C) :
    hStar P y ∈ interiorSimplexProd ι β P.Ωg P.η :=
  hStar_mem_interiorSimplexProd_of_bound P (P.hUy_cov hy) fun h hh ↦ P.hL2 h hh y hy

/-- Uniqueness of the lower-level minimizer `h*(y)` for `y ∈ P.Uy`. -/
theorem hStar_isMin_unique (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.Uy)
    {h : LowerSpace ι β} (hh : IsLowerOpt P y h) : h = hStar P y := by
  have hstar_pos := hStar_mem_posSimplexProd P hy; have hh_m := (isLowerOpt_def P y h).mp hh
  have hvar := (isLowerOpt_iff_variational P hy hstar_pos).mp (hStar_isMin P hy) h hh_m.1
  have hbreg := gEta_klBregman_lower P hy hh_m.1 hstar_pos
  have hle : gEta P h y ≤ gEta P (hStar P y) y := hh_m.2 _ (mem_posSimplexProd_iff.mp hstar_pos).1
  exact (klDivProd_eq_zero_iff hh_m.1 hstar_pos).mp
    (le_antisymm (nonpos_of_mul_nonpos_right (by linarith) P.hη_pos)
      (klDivProd_nonneg hh_m.1 hstar_pos))

/-- `h*(y)` is a fixed point of the PMD step for every `y ∈ P.Uy` and step size `α_k`. -/
theorem hStar_isFixedPoint_pmdStep_of_mem_Uy (P : ProblemData ι β α) (αk : ℝ)
    {y : UpperSpace α} (hy : y ∈ P.Uy) : pmdStep P αk y (hStar P y) = hStar P y := by
  have hmin := hStar_isMin P hy
  have hpos := mem_posSimplexProd_iff.mp (hStar_mem_posSimplexProd P hy)
  ext ⟨i, j⟩; rw [pmdStep_apply]
  have hconst (j' : β i) : Real.exp (-αk * (gradGEta P (hStar P y) y).ofLp ⟨i, j'⟩) =
      Real.exp (-αk * (gradGEta P (hStar P y) y).ofLp ⟨i, j⟩) := by
    rw [gradGEta_const_on_block_of_isLowerOpt P hy hmin i j' j]
  simp_rw [hconst, ← Finset.sum_mul, ((mem_simplexProd_iff.mp hpos.1) i).2, one_mul]
  exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'

/-- `h*(y)` is a fixed point of the PMD step for every `y ∈ P.C` and step size `α_k`. -/
theorem hStar_isFixedPoint_pmdStep (P : ProblemData ι β α) (αk : ℝ)
    {y : UpperSpace α} (hy : y ∈ P.C) : pmdStep P αk y (hStar P y) = hStar P y :=
  hStar_isFixedPoint_pmdStep_of_mem_Uy P αk (P.hUy_cov hy)

/-- Every fixed point of the PMD step in `int(ℋ)` (for nonzero `α_k`) equals `h*(y)`. -/
theorem eq_hStar_of_fixedPoint_posSimplexProd (P : ProblemData ι β α) {αk : ℝ} (hα : αk ≠ 0)
    {y : UpperSpace α} (hy : y ∈ P.Uy) {h : LowerSpace ι β}
    (hh : h ∈ posSimplexProd ι β) (hfp : pmdStep P αk y h = h) : h = hStar P y := by
  have hm := mem_posSimplexProd_iff.mp hh
  let Z : ι → ℝ := fun i ↦
    ∑ j' : β i, h.ofLp ⟨i, j'⟩ * Real.exp (-αk * (gradGEta P h y).ofLp ⟨i, j'⟩)
  have hgrad (i : ι) (j : β i) : (gradGEta P h y).ofLp ⟨i, j⟩ = -Real.log (Z i) / αk := by
    have hcoord := congrArg (fun v : LowerSpace ι β ↦ v.ofLp ⟨i, j⟩) hfp
    rw [pmdStep_apply, div_eq_iff (pmdStep_denom_pos P αk y hh i).ne'] at hcoord
    have hlog := congrArg Real.log (mul_left_cancel₀ (hm.2 ⟨i, j⟩).ne' hcoord)
    rw [Real.log_exp] at hlog; rw [eq_div_iff hα]; linarith
  refine hStar_isMin_unique P hy ((isLowerOpt_iff_variational P hy hh).mpr fun h' hh' ↦ ?_)
  rw [inner_lowerSpace_eq_sum_blockVec]
  exact (Finset.sum_eq_zero fun i _ ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, blockVec_apply, PiLp.sub_apply,
      hgrad, ← Finset.sum_mul, Finset.sum_sub_distrib, ((mem_simplexProd_iff.mp hh') i).2,
      ((mem_simplexProd_iff.mp hm.1) i).2, sub_self, zero_mul]).ge

/-- Invariance of `ℋ̃` under a single PMD update when `0 ≤ α_k` and `η α_k ≤ 1`. -/
theorem pmdStep_mem_interiorSimplexProd (P : ProblemData ι β α) {αk : ℝ}
    (hα0 : 0 ≤ αk) (hα1 : P.η * αk ≤ 1) {y : UpperSpace α} (hy : y ∈ P.C)
    {h : LowerSpace ι β} (hh : h ∈ interiorSimplexProd ι β P.Ωg P.η) :
    pmdStep P αk y h ∈ interiorSimplexProd ι β P.Ωg P.η := by
  have hνpos : 0 < nuMin ι β P.Ωg P.η := nuMin_pos ι β
  rw [interiorSimplexProd_def, mem_nuMinSimplexProd_iff] at hh ⊢
  have hpos := nuMinSimplexProd_subset_posSimplexProd hνpos (mem_nuMinSimplexProd_iff.mpr hh)
  have hm := mem_posSimplexProd_iff.mp hpos
  refine ⟨(mem_posSimplexProd_iff.mp (pmdStep_mem_posSimplexProd P αk y hpos)).1, fun ⟨i, j⟩ ↦ ?_⟩
  let q : ℝ := 1 - P.η * αk; have hq0 : 0 ≤ q := sub_nonneg.mpr hα1
  have hbnd (j' : β i) : |(gradH P.g h y).ofLp ⟨i, j'⟩| ≤ P.Ωg :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (gradH P.g h y) ⟨i, j'⟩).trans (P.hL2 h hh.1 y hy)
  have hterm (j' : β i) : h.ofLp ⟨i, j'⟩ * Real.exp (-αk * (gradGEta P h y).ofLp ⟨i, j'⟩) =
      (h.ofLp ⟨i, j'⟩) ^ q * Real.exp (-αk * (gradH P.g h y).ofLp ⟨i, j'⟩) := by
    have hpos' := hm.2 ⟨i, j'⟩
    rw [gradGEta_apply, Real.rpow_def_of_pos hpos']; nth_rw 1 [← Real.exp_log hpos']
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [q]; ring
  have hnum : Real.exp (-αk * P.Ωg) * (nuMin ι β P.Ωg P.η) ^ q ≤
      h.ofLp ⟨i, j⟩ * Real.exp (-αk * (gradGEta P h y).ofLp ⟨i, j⟩) := by
    rw [hterm j, mul_comm (Real.exp (-αk * P.Ωg))]
    exact mul_le_mul (Real.rpow_le_rpow hνpos.le (hh.2 ⟨i, j⟩) hq0)
      (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hbnd j)).2]))
      (Real.exp_pos _).le (Real.rpow_nonneg (hm.2 ⟨i, j⟩).le q)
  have hsum_rpow : ∑ j' : β i, (h.ofLp ⟨i, j'⟩) ^ q ≤ (qMax ι β : ℝ) ^ (P.η * αk) := by
    let d : ℝ := Fintype.card (β i); have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    have hconc :=
      (Real.concaveOn_rpow hq0 (sub_le_self 1 (mul_nonneg P.hη_pos.le hα0))).le_map_sum
        (t := (Finset.univ : Finset (β i))) (w := fun _ ↦ (1 / d : ℝ))
        (p := fun j' ↦ h.ofLp ⟨i, j'⟩) (fun _ _ ↦ div_nonneg one_pos.le hd.le)
        (by simp [d, hd.ne']) (fun j' _ ↦ (hm.2 ⟨i, j'⟩).le)
    simp only [smul_eq_mul, ← Finset.mul_sum,
      ((mem_simplexProd_iff.mp hh.1) i).2, mul_one] at hconc
    have hmul := (mul_le_mul_of_nonneg_left hconc hd.le).trans_eq'
      (by rw [← mul_assoc, mul_one_div_cancel hd.ne', one_mul])
    have hd_eq : d * (1 / d) ^ q = d ^ (P.η * αk) := by
      rw [one_div, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le q]
      nth_rw 1 [← Real.rpow_one d]; rw [← Real.rpow_add hd]; congr 1; simp only [q]; ring
    have hcard : d ≤ (qMax ι β : ℝ) := by dsimp [d]; exact_mod_cast card_le_qMax ι β i
    have hd_le := Real.rpow_le_rpow hd.le hcard (mul_nonneg P.hη_pos.le hα0)
    linarith
  have hden : ∑ j' : β i, h.ofLp ⟨i, j'⟩ * Real.exp (-αk * (gradGEta P h y).ofLp ⟨i, j'⟩) ≤
      Real.exp (αk * P.Ωg) * (qMax ι β : ℝ) ^ (P.η * αk) := by
    simp_rw [hterm]
    have h1 : ∑ j' : β i, (h.ofLp ⟨i, j'⟩) ^ q * Real.exp (-αk * (gradH P.g h y).ofLp ⟨i, j'⟩) ≤
        ∑ j' : β i, (h.ofLp ⟨i, j'⟩) ^ q * Real.exp (αk * P.Ωg) :=
      Finset.sum_le_sum fun j' _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [(abs_le.mp (hbnd j')).1])) (Real.rpow_nonneg (hm.2 ⟨i, j'⟩).le q)
    refine h1.trans ?_
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hsum_rpow (Real.exp_pos _).le
  have hnu_pow : (Real.exp (-αk * P.Ωg) * (nuMin ι β P.Ωg P.η) ^ q) /
      (Real.exp (αk * P.Ωg) * (qMax ι β : ℝ) ^ (P.η * αk)) = nuMin ι β P.Ωg P.η := by
    have hexp : Real.exp (-αk * P.Ωg) / Real.exp (αk * P.Ωg) =
        (Real.exp (-2 * P.Ωg / P.η)) ^ (P.η * αk) := by
      rw [← Real.exp_sub, ← Real.exp_mul]; congr 1; field_simp [P.hη_pos.ne']; ring
    rw [show (Real.exp (-αk * P.Ωg) * (nuMin ι β P.Ωg P.η) ^ q) /
          (Real.exp (αk * P.Ωg) * (qMax ι β : ℝ) ^ (P.η * αk)) =
        ((Real.exp (-αk * P.Ωg) / Real.exp (αk * P.Ωg)) / (qMax ι β : ℝ) ^ (P.η * αk)) *
          (nuMin ι β P.Ωg P.η) ^ q by ring,
      hexp, ← Real.div_rpow (Real.exp_pos _).le (qMax_pos ι β).le, ← nuMin_def,
      ← Real.rpow_add hνpos, show P.η * αk + q = 1 by simp only [q]; ring, Real.rpow_one]
  rw [pmdStep_apply, ← hnu_pow]
  exact (div_le_div_of_nonneg_right hnum (mul_pos (Real.exp_pos _)
    (Real.rpow_pos_of_pos (qMax_pos ι β) _)).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (hm.2 ⟨i, j⟩).le (Real.exp_pos _).le)
      (pmdStep_denom_pos P αk y hpos i) hden)

/-- All inner PMD iterates stay in `ℋ̃` when initialized in `ℋ̃` with `0 ≤ α_k` and
`η α_k ≤ 1`. -/
theorem innerH_mem_interiorSimplexProd (P : ProblemData ι β α) {αk : ℝ}
    (hα0 : 0 ≤ αk) (hα1 : P.η * αk ≤ 1) {y : UpperSpace α} (hy : y ∈ P.C)
    {hk0 : LowerSpace ι β} (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) (t : ℕ) :
    innerH P αk y hk0 t ∈ interiorSimplexProd ι β P.Ωg P.η := by
  induction t with
  | zero => rw [innerH_zero]; exact hhk0
  | succ t ih => rw [innerH_succ]; exact pmdStep_mem_interiorSimplexProd P hα0 hα1 hy ih

end ProblemDataResults

section BoundsAndLipschitz

private lemma gradLog_lipschitzOn_nuMinSimplexProd {ι : Type*} {β : ι → Type*}
    [Fintype ι] [∀ i, Fintype (β i)] {ν : ℝ} (hν : 0 < ν) {h₁ h₂ : LowerSpace ι β}
    (hh₁ : h₁ ∈ nuMinSimplexProd ι β ν) (hh₂ : h₂ ∈ nuMinSimplexProd ι β ν) :
    ‖gradLog h₁ - gradLog h₂‖ ≤ (1 / ν) * ‖h₁ - h₂‖ := by
  have hm₁ := mem_nuMinSimplexProd_iff.mp hh₁; have hm₂ := mem_nuMinSimplexProd_iff.mp hh₂
  have hside (a b : LowerSpace ι β) (hb : ∀ p, ν ≤ b.ofLp p) (ha : ∀ p, ν ≤ a.ofLp p)
      (p : Σ i, β i) :
      Real.log (a.ofLp p) - Real.log (b.ofLp p) ≤ (1 / ν) * |a.ofLp p - b.ofLp p| := by
    have ha0 := lt_of_lt_of_le hν (ha p); have hb0 := lt_of_lt_of_le hν (hb p)
    have hlog := (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans_eq (div_sub_one hb0.ne')
    rw [Real.log_div ha0.ne' hb0.ne'] at hlog
    exact hlog.trans (by
      rw [one_div, inv_mul_eq_div]; exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hν (hb p))
  have hsq : ‖gradLog h₁ - gradLog h₂‖ ^ 2 ≤ ((1 / ν) * ‖h₁ - h₂‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [PiLp.sub_apply, gradLog_apply, gradLog_apply, Real.norm_eq_abs, PiLp.sub_apply,
      Real.norm_eq_abs, ← mul_pow]
    have hup := hside h₁ h₂ hm₂.2 hm₁.2 p; have hdn := hside h₂ h₁ hm₁.2 hm₂.2 p
    rw [abs_sub_comm] at hdn
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, hup⟩) 2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (one_div_pos.mpr hν).le (norm_nonneg _))).mp hsq

variable {ι : Type*} {β : ι → Type*}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]

/-- Global upper bound `D̄_KL(h, h') ≤ D̄_KL^{max}` for all `h, h' ∈ ℋ̃`. -/
theorem klDivProd_le_klMaxBound {Ωg η : ℝ} {h h' : LowerSpace ι β}
    (hh : h ∈ interiorSimplexProd ι β Ωg η) (hh' : h' ∈ interiorSimplexProd ι β Ωg η) :
    klDivProd h h' ≤ klMaxBound ι β Ωg η := by
  have hνpos : 0 < nuMin ι β Ωg η := nuMin_pos ι β
  rw [interiorSimplexProd_def, mem_nuMinSimplexProd_iff] at hh hh'
  have hpos (p : Σ i, β i) : 0 < h.ofLp p := lt_of_lt_of_le hνpos (hh.2 p)
  have hpos' (p : Σ i, β i) : 0 < h'.ofLp p := lt_of_lt_of_le hνpos (hh'.2 p)
  have hkl_rw : klDivProd h h' = ∑ i : ι,
      ((∑ j : β i, h.ofLp ⟨i, j⟩ * Real.log (h.ofLp ⟨i, j⟩)) +
        ∑ j : β i, -(h.ofLp ⟨i, j⟩ * Real.log (h'.ofLp ⟨i, j⟩))) := by
    rw [klDivProd_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [klDivBlock_def, blockVec_apply, Finset.sum_sub_distrib,
      ((mem_simplexProd_iff.mp hh.1) i).2, ((mem_simplexProd_iff.mp hh'.1) i).2, sub_self,
      sub_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_div (hpos ⟨i, j⟩).ne' (hpos' ⟨i, j⟩).ne']; ring
  have hterm1 (i : ι) : ∑ j : β i, h.ofLp ⟨i, j⟩ * Real.log (h.ofLp ⟨i, j⟩) ≤
      nuMin ι β Ωg η * ((Fintype.card (β i) : ℝ) * Real.log (1 / (Fintype.card (β i) : ℝ))) := by
    have hsum1 : ∑ j : β i, h.ofLp ⟨i, j⟩ * Real.log (h.ofLp ⟨i, j⟩) ≤
        nuMin ι β Ωg η * ∑ j : β i, Real.log (h.ofLp ⟨i, j⟩) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hle : h.ofLp ⟨i, j⟩ ≤ 1 := by
        rw [← blockVec_apply]
        exact coord_le_one_of_simplexBlock (blockVec_mem_simplexBlock hh.1 i) j
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hh.2 ⟨i, j⟩))
        (Real.log_nonpos (hpos ⟨i, j⟩).le hle)]
    have hd_pos : (0 : ℝ) < Fintype.card (β i) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_log : ∑ j : β i, Real.log (h.ofLp ⟨i, j⟩) ≤
        (Fintype.card (β i) : ℝ) * Real.log (1 / (Fintype.card (β i) : ℝ)) := by
      have hpt := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        Real.log_le_sub_one_of_pos (mul_pos hd_pos (hpos ⟨i, j⟩))
      simp_rw [fun j : β i ↦ show Real.log ((Fintype.card (β i) : ℝ) * h.ofLp ⟨i, j⟩) =
          Real.log (h.ofLp ⟨i, j⟩) - Real.log (1 / (Fintype.card (β i) : ℝ)) by
            rw [Real.log_mul hd_pos.ne' (hpos ⟨i, j⟩).ne', one_div, Real.log_inv]; ring,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        ← Finset.mul_sum, ((mem_simplexProd_iff.mp hh.1) i).2, mul_one, sub_self] at hpt
      linarith
    exact hsum1.trans (mul_le_mul_of_nonneg_left hsum_log hνpos.le)
  have hterm2 (i : ι) : ∑ j : β i, -(h.ofLp ⟨i, j⟩ * Real.log (h'.ofLp ⟨i, j⟩)) ≤
      Real.log (1 / nuMin ι β Ωg η) := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, ((mem_simplexProd_iff.mp hh.1) i).2, one_mul])
    rw [← mul_neg]; exact (mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hνpos
      (hh'.2 ⟨i, j⟩))) (hpos ⟨i, j⟩).le).trans_eq (by rw [one_div, Real.log_inv])
  rw [hkl_rw, klMaxBound_def]
  exact (Finset.sum_le_sum fun i _ ↦ add_le_add (hterm1 i) (hterm2 i)).trans_eq (by
    simp [Finset.sum_add_distrib, Finset.mul_sum, add_comm])

/-- Lipschitz continuity of `gradLog` on `ℋ̃` with constant `1 / ν^{min}`. -/
theorem gradLog_lipschitzOn_interiorSimplexProd {Ωg η : ℝ} {h₁ h₂ : LowerSpace ι β}
    (hh₁ : h₁ ∈ interiorSimplexProd ι β Ωg η) (hh₂ : h₂ ∈ interiorSimplexProd ι β Ωg η) :
    ‖gradLog h₁ - gradLog h₂‖ ≤ (1 / nuMin ι β Ωg η) * ‖h₁ - h₂‖ := by
  rw [interiorSimplexProd_def] at hh₁ hh₂
  exact gradLog_lipschitzOn_nuMinSimplexProd (nuMin_pos ι β) hh₁ hh₂

/-- Lipschitz continuity of `∇_h g^η(·, y)` on `ℋ̃` with constant `L_g^η = L_g + η / ν^{min}`
for `y ∈ P.C`. -/
theorem gradGEta_lipschitzOn_interiorSimplexProd {α : Type*}
    [DecidableEq ι] [∀ i, DecidableEq (β i)] [Fintype α] [Nonempty α] [DecidableEq α]
    (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.C) {h₁ h₂ : LowerSpace ι β}
    (hh₁ : h₁ ∈ interiorSimplexProd ι β P.Ωg P.η)
    (hh₂ : h₂ ∈ interiorSimplexProd ι β P.Ωg P.η) :
    ‖gradGEta P h₁ y - gradGEta P h₂ y‖ ≤ P.LgEta * ‖h₁ - h₂‖ := by
  have hlog := gradLog_lipschitzOn_interiorSimplexProd hh₁ hh₂
  rw [interiorSimplexProd_def, mem_nuMinSimplexProd_iff] at hh₁ hh₂
  rw [show gradGEta P h₁ y - gradGEta P h₂ y =
      (gradH P.g h₁ y - gradH P.g h₂ y) + P.η • (gradLog h₁ - gradLog h₂) by
    simp only [gradGEta_eq_gradH_add_smul_gradLog, smul_sub]; abel, ProblemData.LgEta_def]
  have h1 := P.hL1 h₁ hh₁.1 h₂ hh₂.1 y hy
  have hnorm := (norm_add_le (gradH P.g h₁ y - gradH P.g h₂ y)
    (P.η • (gradLog h₁ - gradLog h₂))).trans_eq
    (by rw [norm_smul, Real.norm_of_nonneg P.hη_pos.le])
  have hmul : P.η * ‖gradLog h₁ - gradLog h₂‖ ≤ (P.η / nuMin ι β P.Ωg P.η) * ‖h₁ - h₂‖ :=
    (mul_le_mul_of_nonneg_left hlog P.hη_pos.le).trans_eq (by ring)
  linarith

end BoundsAndLipschitz

end Papers.arxiv_2306_14235
