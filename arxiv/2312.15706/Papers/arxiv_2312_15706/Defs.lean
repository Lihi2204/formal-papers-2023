module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Felix Weiß, "An Exact
   Penalty Approach for General $ \ell_0 $-Sparse Optimization Problems", arXiv:2312.15706,
   https://arxiv.org/abs/2312.15706. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv

/-!
# Foundations for Exact Penalty Reformulations of $\ell_0$-Sparse Optimization

Core definitions, univariate convex penalty calculus, Example 3.1 penalty instances,
structured sparse programs, and canonical bridges to `Optimization.NonlinearProgram` for
Christian Kanzow and Felix Weiß, *An Exact Penalty Approach for General $\ell_0$-Sparse
Optimization Problems* (`arXiv:2312.15706`, `main_penalty.tex`).

## Main declarations

- **Zero index set & $\ell_0$-objective**: `zeroIndices`, `l0Norm_eq_card_compl_zeroIndices`,
  `spoObj`, `eventually_zeroIndices_subset`, `eventually_l0Norm_ge`.
- **Penalty class (P.1)--(P.3)**: `IsSparsePenaltyComponent`, `IsSparsePenaltyFamily`,
  `penaltyFun`, `totalMinVal`, `canonicalY`, derivative lemmas (`deriv_eq_zero_iff`,
  `deriv_neg_of_lt`, `deriv_pos_of_gt`, `deriv_zero_neg`, `monotone_deriv`, `deriv_nonneg_iff`,
  `second_deriv_nonneg`), and `penaltyFun` Fréchet/gradient/smoothness rules.
- **Concrete penalties**: `quadPenaltyA`, `quadPenaltyB`, `absPenaltyC`, `huberPenaltyWith`,
  `huberPenalty`.
- **Reformulations & sparse programs**: `spoRefFeasible`, `spoCpFeasible`, `biactiveSet`,
  `SparseProgram`, `IsFeasible`, `feasibleSet`, `activeIneq`, `spLagrangian`, `tightenedNLP`,
  `spRefNLP`, `spCpNLP`, `spCpScalarNLP`, `penalizedNLP`, and `exists_nontrivial_sparseProgram`.

## Source correspondence

- Sec. 1 & 3: `zeroIndices`, `spoObj`, `IsSparsePenaltyComponent`,
  `IsSparsePenaltyFamily`, `penaltyFun`, `totalMinVal`, `canonicalY`, `quadPenaltyA`,
  `quadPenaltyB`, `absPenaltyC`, `huberPenalty`, `spoRefFeasible`.
- Sec. 4 & 6: `spoCpFeasible`, `biactiveSet`, `SparseProgram`,
  `spLagrangian`, `tightenedNLP`, `spRefNLP`, `spCpNLP`, `spCpScalarNLP`, `penalizedNLP`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2312_15706

/-! ### 1. Zero Index Set and $\ell_0$-Sparse Objective -/

section ZeroIndexAndObjective

variable {n : ℕ}

/-- The zero index set $I_0(x) = \{i \in \mathrm{Fin}\, n \mid x_i = 0\}$ of `x`. -/
def zeroIndices (x : EuclideanSpace ℝ (Fin n)) : Set (Fin n) := {i | x i = 0}
lemma zeroIndices_def (x : EuclideanSpace ℝ (Fin n)) : zeroIndices x = {i | x i = 0} := rfl
@[simp, grind =] lemma mem_zeroIndices_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ zeroIndices x ↔ x i = 0 := Iff.rfl

/-- Support cardinality $\|x\|_0$ equals the cardinality of the complement $I_0(x)^c$. -/
theorem l0Norm_eq_card_compl_zeroIndices (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l0Norm x = Nat.card ↥(zeroIndices x)ᶜ := by
  classical
  rw [EuclideanSpace.l0Norm_def]
  exact (Nat.subtype_card (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0))
    (fun i ↦ by simp [mem_zeroIndices_iff])).symm

/-- Support cardinality $\|x\|_0$ expressed as `Set.ncard (zeroIndices x)ᶜ`. -/
theorem l0Norm_eq_ncard_compl_zeroIndices (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l0Norm x = (zeroIndices x)ᶜ.ncard :=
  l0Norm_eq_card_compl_zeroIndices x

/-- Support cardinality $\|x\|_0$ expressed as a filtered `Finset.card` outside `zeroIndices x`. -/
theorem l0Norm_eq_card_filter_compl_zeroIndices (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred (fun i : Fin n ↦ i ∉ zeroIndices x)] :
    EuclideanSpace.l0Norm x = (Finset.univ.filter (fun i : Fin n ↦ i ∉ zeroIndices x)).card := by
  classical
  rw [EuclideanSpace.l0Norm_def]; congr 1; ext i; simp [mem_zeroIndices_iff]

/-- Decomposition of $\rho \|x\|_0$ as a coordinate sum over $I_0(x)^c$. -/
theorem mul_l0Norm_eq_sum_ite (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred (fun i : Fin n ↦ i ∈ zeroIndices x)] :
    ρ * (EuclideanSpace.l0Norm x : ℝ) = ∑ i : Fin n, if i ∈ zeroIndices x then 0 else ρ := by
  classical
  rw [l0Norm_eq_card_filter_compl_zeroIndices, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The $\ell_0$-sparse objective $f(x) + \rho \|x\|_0$. -/
noncomputable def spoObj (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ρ * (EuclideanSpace.l0Norm x : ℝ)
lemma spoObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) :
    spoObj f ρ = fun x ↦ f x + ρ * (EuclideanSpace.l0Norm x : ℝ) := rfl
@[simp, grind =] lemma spoObj_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : spoObj f ρ x = f x + ρ * (EuclideanSpace.l0Norm x : ℝ) := rfl

/-- Local persistence of nonzero coordinates: near `x`, zero indices can only shrink. -/
theorem eventually_zeroIndices_subset (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ z in 𝓝 x, zeroIndices z ⊆ zeroIndices x := by
  have hcoord : ∀ᶠ z in 𝓝 x, ∀ i : Fin n, z i = 0 → x i = 0 :=
    Filter.eventually_all.2 fun i ↦ by
      by_cases hi : x i = 0
      · exact Eventually.of_forall fun _ _ ↦ hi
      · have hcont : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt
        filter_upwards [hcont.eventually (isOpen_ne.mem_nhds hi)] with z hz hzi
        exact absurd hzi hz
  filter_upwards [hcoord] with z hz i hi using hz i hi

/-- Lower semicontinuity helper for `EuclideanSpace.l0Norm`: $\|x\|_0 \le \|z\|_0$ near `x`. -/
theorem eventually_l0Norm_ge (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ z in 𝓝 x, EuclideanSpace.l0Norm x ≤ EuclideanSpace.l0Norm z := by
  classical
  filter_upwards [eventually_zeroIndices_subset x] with z hsub
  rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, fun hzi ↦ hi.2 (hsub hzi)⟩

end ZeroIndexAndObjective

/-! ### 2. Separable Penalty Functions (P.1)--(P.3) and Univariate Calculus -/

section PenaltyComponents

/-- A univariate penalty component $p : \mathbb{R} \to \mathbb{R}$ satisfying (P.1)--(P.2):
convex on $\mathbb{R}$, attaining its strict global minimum at $s > 0$ with $p(0) - p(s) = \rho$. -/
def IsSparsePenaltyComponent (ρ : ℝ) (p : ℝ → ℝ) (s : ℝ) : Prop :=
  ConvexOn ℝ Set.univ p ∧ 0 < s ∧ (∀ t : ℝ, t ≠ s → p s < p t) ∧ p 0 - p s = ρ
lemma isSparsePenaltyComponent_def (ρ : ℝ) (p : ℝ → ℝ) (s : ℝ) :
    IsSparsePenaltyComponent ρ p s =
      (ConvexOn ℝ Set.univ p ∧ 0 < s ∧ (∀ t : ℝ, t ≠ s → p s < p t) ∧ p 0 - p s = ρ) := rfl
@[simp, grind =] lemma isSparsePenaltyComponent_iff (ρ : ℝ) (p : ℝ → ℝ) (s : ℝ) :
    IsSparsePenaltyComponent ρ p s ↔
      ConvexOn ℝ Set.univ p ∧ 0 < s ∧ (∀ t : ℝ, t ≠ s → p s < p t) ∧ p 0 - p s = ρ := Iff.rfl

namespace IsSparsePenaltyComponent

variable {ρ : ℝ} {p : ℝ → ℝ} {s : ℝ}

/-- Convexity of `p` on `Set.univ`. -/
theorem convexOn (hp : IsSparsePenaltyComponent ρ p s) : ConvexOn ℝ Set.univ p := hp.1
/-- Strict positivity of the unique minimizer `s`. -/
theorem s_pos (hp : IsSparsePenaltyComponent ρ p s) : 0 < s := hp.2.1
/-- Strict minimality of `p` at `s`. -/
theorem lt_of_ne (hp : IsSparsePenaltyComponent ρ p s) {t : ℝ} (ht : t ≠ s) : p s < p t :=
  hp.2.2.1 t ht
/-- Scaling condition $p(0) - p(s) = \rho$. -/
theorem zero_sub_min_eq (hp : IsSparsePenaltyComponent ρ p s) : p 0 - p s = ρ := hp.2.2.2
/-- Any valid sparse penalty component forces $0 < \rho$. -/
theorem rho_pos (hp : IsSparsePenaltyComponent ρ p s) : 0 < ρ := by
  have hlt : p s < p 0 := hp.lt_of_ne hp.s_pos.ne; linarith [hp.zero_sub_min_eq]
/-- Continuity of `p`, following automatically from convexity on `ℝ`. -/
theorem continuous (hp : IsSparsePenaltyComponent ρ p s) : Continuous p :=
  hp.convexOn.locallyLipschitz.continuous
/-- Global minimality $p(s) \le p(t)$ for all $t \in \mathbb{R}$. -/
theorem le_apply (hp : IsSparsePenaltyComponent ρ p s) (t : ℝ) : p s ≤ p t := by
  by_cases h : t = s
  · subst h; exact le_rfl
  · exact (hp.lt_of_ne h).le
/-- Exact characterization of attaining the global minimum value `p s`. -/
theorem eq_min_iff (hp : IsSparsePenaltyComponent ρ p s) (t : ℝ) : p t = p s ↔ t = s :=
  ⟨fun h ↦ by_contra fun hne ↦ (hp.lt_of_ne hne).ne' h, fun h ↦ h ▸ rfl⟩
/-- When `p` is differentiable and `t < s`, `deriv p t < 0`. -/
theorem deriv_neg_of_lt (hp : IsSparsePenaltyComponent ρ p s) (hdiff : Differentiable ℝ p)
    {t : ℝ} (ht : t < s) : deriv p t < 0 := by
  have hslope := hp.convexOn.deriv_le_slope (Set.mem_univ t) (Set.mem_univ s) ht (hdiff t)
  rw [slope_def_field] at hslope
  exact lt_of_le_of_lt hslope (div_neg_of_neg_of_pos (sub_neg.mpr (hp.lt_of_ne ht.ne))
    (sub_pos.mpr ht))
/-- When `p` is differentiable and `s < t`, `0 < deriv p t`. -/
theorem deriv_pos_of_gt (hp : IsSparsePenaltyComponent ρ p s) (hdiff : Differentiable ℝ p)
    {t : ℝ} (ht : s < t) : 0 < deriv p t := by
  have hslope := hp.convexOn.slope_le_deriv (Set.mem_univ s) (Set.mem_univ t) ht (hdiff t)
  rw [slope_def_field] at hslope
  exact lt_of_lt_of_le (div_pos (sub_pos.mpr (hp.lt_of_ne ht.ne')) (sub_pos.mpr ht)) hslope
/-- When `p` is differentiable, `deriv p 0 < 0`. -/
theorem deriv_zero_neg (hp : IsSparsePenaltyComponent ρ p s) (hdiff : Differentiable ℝ p) :
    deriv p 0 < 0 := hp.deriv_neg_of_lt hdiff hp.s_pos
/-- Exact characterization of critical points: `deriv p t = 0 ↔ t = s`. -/
theorem deriv_eq_zero_iff (hp : IsSparsePenaltyComponent ρ p s) (hdiff : Differentiable ℝ p)
    (t : ℝ) : deriv p t = 0 ↔ t = s := by
  refine ⟨fun h0 ↦ ?_, fun hts ↦ ?_⟩
  · rcases lt_trichotomy t s with hlt | rfl | hgt
    · exact absurd h0 (hp.deriv_neg_of_lt hdiff hlt).ne
    · rfl
    · exact absurd h0 (hp.deriv_pos_of_gt hdiff hgt).ne'
  · rw [hts]; exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun u ↦ hp.le_apply u)
/-- Monotonicity of `deriv p` for a differentiable convex penalty component. -/
theorem monotone_deriv (hp : IsSparsePenaltyComponent ρ p s) (hdiff : Differentiable ℝ p) :
    Monotone (deriv p) :=
  monotoneOn_univ.mp (hp.convexOn.monotoneOn_deriv fun x _ ↦ hdiff x)
/-- Nonnegativity of `deriv p t` iff `s ≤ t`. -/
theorem deriv_nonneg_iff (hp : IsSparsePenaltyComponent ρ p s) (hdiff : Differentiable ℝ p)
    (t : ℝ) : 0 ≤ deriv p t ↔ s ≤ t := by
  refine ⟨fun hnonneg ↦ ?_, fun hst ↦ ?_⟩
  · by_contra hlt; rw [not_le] at hlt; exact (hp.deriv_neg_of_lt hdiff hlt).not_ge hnonneg
  · have hzero : deriv p s = 0 := (hp.deriv_eq_zero_iff hdiff s).mpr rfl
    exact hzero ▸ hp.monotone_deriv hdiff hst
/-- Nonnegativity of the second derivative when `p` is $C^2$. -/
theorem second_deriv_nonneg (hp : IsSparsePenaltyComponent ρ p s) (h2 : ContDiff ℝ 2 p)
    (t : ℝ) : 0 ≤ deriv (deriv p) t :=
  (hp.monotone_deriv (h2.differentiable (by decide))).deriv_nonneg

end IsSparsePenaltyComponent

/-- A coordinatewise family $p_i^\rho$ ($i \in \mathrm{Fin}\, n$) satisfying (P.1)--(P.2) with
respective positive minimizers $s_i^\rho$. -/
def IsSparsePenaltyFamily {n : ℕ} (ρ : ℝ) (p : Fin n → ℝ → ℝ) (s : Fin n → ℝ) : Prop :=
  ∀ i, IsSparsePenaltyComponent ρ (p i) (s i)
lemma isSparsePenaltyFamily_def {n : ℕ} (ρ : ℝ) (p : Fin n → ℝ → ℝ) (s : Fin n → ℝ) :
    IsSparsePenaltyFamily ρ p s = ∀ i, IsSparsePenaltyComponent ρ (p i) (s i) := rfl
@[simp, grind =] lemma isSparsePenaltyFamily_iff {n : ℕ} (ρ : ℝ) (p : Fin n → ℝ → ℝ)
    (s : Fin n → ℝ) :
    IsSparsePenaltyFamily ρ p s ↔ ∀ i, IsSparsePenaltyComponent ρ (p i) (s i) := Iff.rfl

/-- Component projection from `IsSparsePenaltyFamily`. -/
theorem IsSparsePenaltyFamily.component {n : ℕ} {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hp : IsSparsePenaltyFamily ρ p s) (i : Fin n) : IsSparsePenaltyComponent ρ (p i) (s i) :=
  hp i

/-- Separable penalty function $p^\rho(y) = \sum_{i=1}^n p_i^\rho(y_i)$ on
`EuclideanSpace ℝ (Fin n)`. -/
def penaltyFun {n : ℕ} (p : Fin n → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, p i (y i)
lemma penaltyFun_def {n : ℕ} (p : Fin n → ℝ → ℝ) :
    penaltyFun p = fun y ↦ ∑ i : Fin n, p i (y i) := rfl
@[simp, grind =] lemma penaltyFun_apply {n : ℕ} (p : Fin n → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : penaltyFun p y = ∑ i : Fin n, p i (y i) := rfl

/-- Total minimal penalty value $M^\rho = \sum_{i=1}^n p_i^\rho(s_i^\rho)$. -/
def totalMinVal {n : ℕ} (p : Fin n → ℝ → ℝ) (s : Fin n → ℝ) : ℝ := ∑ i : Fin n, p i (s i)
lemma totalMinVal_def {n : ℕ} (p : Fin n → ℝ → ℝ) (s : Fin n → ℝ) :
    totalMinVal p s = ∑ i : Fin n, p i (s i) := rfl

/-- Canonical auxiliary vector $y^*(x)$ with $y^*_i = s_i$ when $x_i = 0$ and $0$ otherwise. -/
noncomputable def canonicalY {n : ℕ} (s : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical exact WithLp.toLp 2 (fun i : Fin n ↦ if x i = 0 then s i else 0)
lemma canonicalY_def {n : ℕ} (s : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred (fun i : Fin n ↦ x i = 0)] :
    canonicalY s x = WithLp.toLp 2 (fun i : Fin n ↦ if x i = 0 then s i else 0) := by
  classical
  ext i; simp [canonicalY]
@[simp, grind =] lemma canonicalY_apply_of_eq_zero {n : ℕ} (s : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hx : x i = 0) :
    canonicalY s x i = s i := by classical simp [canonicalY, hx]
@[simp, grind =] lemma canonicalY_apply_of_ne_zero {n : ℕ} (s : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hx : x i ≠ 0) :
    canonicalY s x i = 0 := by classical simp [canonicalY, hx]
@[simp] lemma canonicalY_nonneg {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : 0 ≤ canonicalY s x i := by
  by_cases hx : x i = 0 <;> simp [hx, hs i]
@[simp, grind =] lemma mul_canonicalY_eq_zero {n : ℕ} (s : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : x i * canonicalY s x i = 0 := by
  by_cases hx : x i = 0 <;> simp [hx]
@[simp, grind =] lemma zeroIndices_canonicalY {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) : zeroIndices (canonicalY s x) = (zeroIndices x)ᶜ := by
  ext i; simp only [mem_zeroIndices_iff, Set.mem_compl_iff]
  by_cases hx : x i = 0 <;> simp [hx, hs i]

/-- Inner-product complementarity $\langle x, y^*(x) \rangle = 0$ for the canonical vector. -/
theorem inner_canonicalY_eq_zero {n : ℕ} (s : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, canonicalY s x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]; rw [mul_comm, mul_canonicalY_eq_zero]

private lemma toDual_toLp_eq_sum_proj {n : ℕ} (v : Fin n → ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 v) =
      ∑ i : Fin n, v i • EuclideanSpace.proj (𝕜 := ℝ) i := by
  ext w
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply, mul_comm]; rfl

/-- Fréchet derivative of `penaltyFun p` at `y`. -/
theorem hasFDerivAt_penaltyFun {n : ℕ} {p : Fin n → ℝ → ℝ} {p' : Fin n → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hp : ∀ i, HasDerivAt (p i) (p' i) (y i)) :
    HasFDerivAt (penaltyFun p) (∑ i : Fin n, p' i • EuclideanSpace.proj (𝕜 := ℝ) i) y := by
  rw [show penaltyFun p = fun z ↦ ∑ i : Fin n, p i (z i) from funext (penaltyFun_apply p)]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  convert (hp i).comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt using 1
  ext v; simp

/-- Gradient formula (`HasGradientAt`) for `penaltyFun p` at `y`. -/
theorem hasGradientAt_penaltyFun {n : ℕ} {p : Fin n → ℝ → ℝ} {p' : Fin n → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hp : ∀ i, HasDerivAt (p i) (p' i) (y i)) :
    HasGradientAt (penaltyFun p) (WithLp.toLp 2 p') y := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_toLp_eq_sum_proj]; exact hasFDerivAt_penaltyFun hp

/-- Coordinate formula $(\nabla p(y))_i = p_i'(y_i)$ when every component is differentiable. -/
theorem gradient_penaltyFun_apply {n : ℕ} (p : Fin n → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (hp : ∀ j, DifferentiableAt ℝ (p j) (y j)) (i : Fin n) :
    (∇ (penaltyFun p) y) i = deriv (p i) (y i) := by
  have hg := (hasGradientAt_penaltyFun fun j ↦ (hp j).hasDerivAt).gradient
  simpa using congr_fun (congr_arg WithLp.ofLp hg) i

/-- Higher regularity of `penaltyFun p` inherited from component regularity. -/
theorem contDiff_penaltyFun {n : ℕ} {k : WithTop ℕ∞} {p : Fin n → ℝ → ℝ}
    (hp : ∀ i, ContDiff ℝ k (p i)) : ContDiff ℝ k (penaltyFun p) := by
  rw [show penaltyFun p = fun z ↦ ∑ i : Fin n, p i (z i) from funext (penaltyFun_apply p)]
  exact ContDiff.sum fun i _ ↦ (hp i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Continuity of `penaltyFun p` inherited from component continuity. -/
theorem continuous_penaltyFun {n : ℕ} {p : Fin n → ℝ → ℝ}
    (hp : ∀ i, Continuous (p i)) : Continuous (penaltyFun p) := by
  rw [show penaltyFun p = fun z ↦ ∑ i : Fin n, p i (z i) from funext (penaltyFun_apply p)]
  fun_prop

end PenaltyComponents

/-! ### 3. Concrete Penalty Functions (Example 3.1) -/

section ConcretePenalties

/-- Quadratic penalty from Example 3.1(a):
$p_i^\rho(y) = \rho y (y - 2)$ with minimum at $s = 1$. -/
def quadPenaltyA (ρ y : ℝ) : ℝ := ρ * y * (y - 2)
lemma quadPenaltyA_def (ρ : ℝ) : quadPenaltyA ρ = fun y ↦ ρ * y * (y - 2) := rfl
@[simp, grind =] lemma quadPenaltyA_apply (ρ y : ℝ) : quadPenaltyA ρ y = ρ * y * (y - 2) := rfl

/-- First derivative of `quadPenaltyA ρ`. -/
theorem hasDerivAt_quadPenaltyA (ρ y : ℝ) : HasDerivAt (quadPenaltyA ρ) (2 * ρ * (y - 1)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ρ * t) ρ y := by simpa using (hasDerivAt_id' y).const_mul ρ
  exact (h1.fun_mul ((hasDerivAt_id' y).sub_const 2)).congr_deriv (by ring)
@[simp, grind =] theorem deriv_quadPenaltyA (ρ y : ℝ) :
    deriv (quadPenaltyA ρ) y = 2 * ρ * (y - 1) := (hasDerivAt_quadPenaltyA ρ y).deriv
/-- `quadPenaltyA ρ` is $C^\omega$ (analytic, hence $C^\infty$). -/
theorem contDiff_quadPenaltyA (ρ : ℝ) : ContDiff ℝ ⊤ (quadPenaltyA ρ) := by
  rw [quadPenaltyA_def]; fun_prop
@[simp, grind =] theorem second_deriv_quadPenaltyA (ρ y : ℝ) :
    deriv (deriv (quadPenaltyA ρ)) y = 2 * ρ := by
  rw [show deriv (quadPenaltyA ρ) = fun t ↦ 2 * ρ * (t - 1) from funext (deriv_quadPenaltyA ρ)]
  have h : HasDerivAt (fun t : ℝ ↦ 2 * ρ * (t - 1)) (2 * ρ * 1) y :=
    ((hasDerivAt_id' y).sub_const 1).const_mul (2 * ρ)
  simp [h.deriv]

/-- Verification of (P.1)--(P.2) for `quadPenaltyA ρ` at $s = 1$ when $0 < \rho$. -/
theorem isSparsePenaltyComponent_quadPenaltyA {ρ : ℝ} (hρ : 0 < ρ) :
    IsSparsePenaltyComponent ρ (quadPenaltyA ρ) 1 := by
  have hdiff : Differentiable ℝ (quadPenaltyA ρ) :=
    fun t ↦ (hasDerivAt_quadPenaltyA ρ t).differentiableAt
  have hmono : Monotone (deriv (quadPenaltyA ρ)) := fun a b hab ↦ by
    rw [deriv_quadPenaltyA, deriv_quadPenaltyA]; nlinarith
  refine ⟨hmono.convexOn_univ_of_deriv hdiff, zero_lt_one, fun t ht ↦ ?_, ?_⟩
  · have hsq : 0 < (t - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
    have hid : quadPenaltyA ρ t - quadPenaltyA ρ 1 = ρ * (t - 1) ^ 2 := by
      simp only [quadPenaltyA_apply]; ring
    linarith [mul_pos hρ hsq]
  · simp only [quadPenaltyA_apply]; ring

/-- Shifted quadratic penalty from Example 3.1(b):
$p_i^\rho(y) = \frac{1}{2}(y - \sqrt{2\rho})^2$ with minimum at $s = \sqrt{2\rho}$. -/
noncomputable def quadPenaltyB (ρ y : ℝ) : ℝ := (1 / 2 : ℝ) * (y - Real.sqrt (2 * ρ)) ^ 2
lemma quadPenaltyB_def (ρ : ℝ) :
    quadPenaltyB ρ = fun y ↦ (1 / 2 : ℝ) * (y - Real.sqrt (2 * ρ)) ^ 2 := rfl
@[simp, grind =] lemma quadPenaltyB_apply (ρ y : ℝ) :
    quadPenaltyB ρ y = (1 / 2 : ℝ) * (y - Real.sqrt (2 * ρ)) ^ 2 := rfl

/-- First derivative of `quadPenaltyB ρ`. -/
theorem hasDerivAt_quadPenaltyB (ρ y : ℝ) :
    HasDerivAt (quadPenaltyB ρ) (y - Real.sqrt (2 * ρ)) y :=
  ((((hasDerivAt_id' y).sub_const (Real.sqrt (2 * ρ))).fun_pow 2).const_mul
    (1 / 2 : ℝ)).congr_deriv (by ring)
@[simp, grind =] theorem deriv_quadPenaltyB (ρ y : ℝ) :
    deriv (quadPenaltyB ρ) y = y - Real.sqrt (2 * ρ) := (hasDerivAt_quadPenaltyB ρ y).deriv
/-- `quadPenaltyB ρ` is $C^\omega$ (analytic, hence $C^\infty$). -/
theorem contDiff_quadPenaltyB (ρ : ℝ) : ContDiff ℝ ⊤ (quadPenaltyB ρ) := by
  rw [quadPenaltyB_def]; fun_prop
@[simp, grind =] theorem second_deriv_quadPenaltyB (ρ y : ℝ) :
    deriv (deriv (quadPenaltyB ρ)) y = 1 := by
  rw [show deriv (quadPenaltyB ρ) = fun t ↦ t - Real.sqrt (2 * ρ) from
    funext (deriv_quadPenaltyB ρ)]
  exact ((hasDerivAt_id' y).sub_const (Real.sqrt (2 * ρ))).deriv

/-- Verification of (P.1)--(P.2) for `quadPenaltyB ρ` at $s = \sqrt{2\rho}$ when $0 < \rho$. -/
theorem isSparsePenaltyComponent_quadPenaltyB {ρ : ℝ} (hρ : 0 < ρ) :
    IsSparsePenaltyComponent ρ (quadPenaltyB ρ) (Real.sqrt (2 * ρ)) := by
  have hdiff : Differentiable ℝ (quadPenaltyB ρ) :=
    fun t ↦ (hasDerivAt_quadPenaltyB ρ t).differentiableAt
  have hmono : Monotone (deriv (quadPenaltyB ρ)) := fun a b hab ↦ by
    rw [deriv_quadPenaltyB, deriv_quadPenaltyB]; linarith
  refine ⟨hmono.convexOn_univ_of_deriv hdiff, Real.sqrt_pos.mpr (by linarith), fun t ht ↦ ?_, ?_⟩
  · have hsq : 0 < (t - Real.sqrt (2 * ρ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
    simp only [quadPenaltyB_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]; nlinarith
  · simp only [quadPenaltyB_apply, zero_sub, even_two, Even.neg_pow, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      Real.sq_sqrt (by linarith : 0 ≤ 2 * ρ)]; ring

/-- Shifted absolute-value penalty from Example 3.1(c): $p_i^\rho(y) = \rho |y - 1|$. -/
def absPenaltyC (ρ y : ℝ) : ℝ := ρ * |y - 1|
lemma absPenaltyC_def (ρ : ℝ) : absPenaltyC ρ = fun y ↦ ρ * |y - 1| := rfl
@[simp, grind =] lemma absPenaltyC_apply (ρ y : ℝ) : absPenaltyC ρ y = ρ * |y - 1| := rfl

/-- Continuity of `absPenaltyC ρ`. -/
theorem continuous_absPenaltyC (ρ : ℝ) : Continuous (absPenaltyC ρ) := by
  rw [absPenaltyC_def]; fun_prop

/-- Verification of (P.1)--(P.2) for `absPenaltyC ρ` at $s = 1$ when $0 < \rho$. -/
theorem isSparsePenaltyComponent_absPenaltyC {ρ : ℝ} (hρ : 0 < ρ) :
    IsSparsePenaltyComponent ρ (absPenaltyC ρ) 1 := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, zero_lt_one, fun t ht ↦ ?_, ?_⟩
  · simp only [smul_eq_mul, absPenaltyC_apply]
    have hlin : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
      calc a * x + b * y - 1 = a * x + b * y - (a + b) * 1 := by rw [hab, one_mul]
        _ = a * (x - 1) + b * (y - 1) := by ring
    rw [hlin]
    calc ρ * |a * (x - 1) + b * (y - 1)|
        ≤ ρ * (|a * (x - 1)| + |b * (y - 1)|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hρ.le
      _ = a * (ρ * |x - 1|) + b * (ρ * |y - 1|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
  · simp only [absPenaltyC_apply, sub_self, abs_zero, mul_zero]
    exact mul_pos hρ (abs_pos.mpr (sub_ne_zero.mpr ht))
  · simp [absPenaltyC_apply]

private noncomputable def huberBase (ε u : ℝ) : ℝ :=
  if |u| ≤ ε then (1 / 2 : ℝ) * u ^ 2 else ε * (|u| - ε / 2)

private lemma huberBase_neg (ε u : ℝ) : huberBase ε (-u) = huberBase ε u := by simp [huberBase]

private lemma hasDerivAt_huberBase_at_eps {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (huberBase ε) ε ε := by
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  have hval : huberBase ε ε = (1 / 2 : ℝ) * ε ^ 2 := by simp [huberBase, abs_of_pos hε]
  refine squeeze_zero_norm' ?_ (by simpa only [abs_zero] using
    (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hε),
    self_mem_nhdsWithin] with h hball (hh : h ≠ 0)
  have hlt_eps : |h| < ε := by simpa [Real.norm_eq_abs] using hball
  have hpos : 0 < ε + h := by linarith [(abs_lt.mp hlt_eps).1]
  have hdiff : |huberBase ε (ε + h) - huberBase ε ε - ε * h| ≤ |h| ^ 2 := by
    rw [hval]
    by_cases habs : |ε + h| ≤ ε
    · simp only [huberBase, habs, ↓reduceIte]
      have heq : (1 / 2 : ℝ) * (ε + h) ^ 2 - (1 / 2 : ℝ) * ε ^ 2 - ε * h =
          (1 / 2 : ℝ) * h ^ 2 := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
      nlinarith [sq_nonneg (|h|)]
    · rw [huberBase, ite_eq_right habs, abs_of_pos hpos]
      have heq : ε * (ε + h - ε / 2) - (1 / 2 : ℝ) * ε ^ 2 - ε * h = 0 := by ring
      rw [heq, abs_zero]; exact sq_nonneg _
  rw [Real.norm_eq_abs, smul_eq_mul,
    show h⁻¹ * (huberBase ε (ε + h) - huberBase ε ε) - ε =
      h⁻¹ * (huberBase ε (ε + h) - huberBase ε ε - ε * h) by field_simp [hh],
    abs_mul, abs_inv]
  calc |h|⁻¹ * |huberBase ε (ε + h) - huberBase ε ε - ε * h|
      ≤ |h|⁻¹ * |h| ^ 2 := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (abs_nonneg h))
    _ = |h| := by field_simp [abs_ne_zero.mpr hh]

private lemma hasDerivAt_huberBase_nonneg {ε : ℝ} (hε : 0 < ε) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (huberBase ε) (min u ε) u := by
  rcases lt_trichotomy u ε with hlt | rfl | hgt
  · have hev : huberBase ε =ᶠ[𝓝 u] fun v ↦ (1 / 2 : ℝ) * v ^ 2 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (abs_lt.mpr ⟨by linarith, hlt⟩)] with v hv
      simp [huberBase, le_of_lt hv]
    rw [min_eq_left hlt.le]
    exact ((((hasDerivAt_id' u).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)).congr_of_eventuallyEq hev
  · simpa [min_self] using hasDerivAt_huberBase_at_eps hε
  · have hev : huberBase ε =ᶠ[𝓝 u] fun v ↦ ε * (v - ε / 2) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hgt] with v hv
      have hv' : ε < v := hv
      have habs : ¬ |v| ≤ ε := by rw [abs_of_pos (by linarith)]; linarith
      rw [huberBase, ite_eq_right habs, abs_of_pos (by linarith)]
    rw [min_eq_right hgt.le]
    exact (by simpa using ((hasDerivAt_id' u).sub_const (ε / 2)).const_mul ε :
      HasDerivAt (fun v : ℝ ↦ ε * (v - ε / 2)) ε u).congr_of_eventuallyEq hev

private lemma hasDerivAt_huberBase {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (huberBase ε) (max (-ε) (min u ε)) u := by
  rcases le_or_gt 0 u with hu | hu
  · rw [max_eq_right (le_trans (by linarith) (le_min hu hε.le))]
    exact hasDerivAt_huberBase_nonneg hε hu
  · have hcomp := (hasDerivAt_huberBase_nonneg hε (by linarith : 0 ≤ -u)).comp_of_eq
      u (hasDerivAt_id' u).fun_neg rfl
    have hev : huberBase ε =ᶠ[𝓝 u] fun v ↦ huberBase ε (-v) :=
      Eventually.of_forall fun v ↦ (huberBase_neg ε v).symm
    have hd_eq : min (-u) ε * -1 = max (-ε) (min u ε) := by
      rcases le_or_gt (-u) ε with hle | hgt
      · rw [min_eq_left hle, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_right hgt.le, min_eq_left (by linarith), max_eq_left (by linarith)]; ring
    simpa [hd_eq] using hcomp.congr_of_eventuallyEq hev

/-- Parameterized $C^1$ Huber smoothing of `absPenaltyC` with quadratic threshold `ε ∈ (0, 1)`,
scaled so that `p 0 - p 1 = ρ`. -/
noncomputable def huberPenaltyWith (ε ρ y : ℝ) : ℝ :=
  (ρ / (ε * (1 - ε / 2))) *
    if |y - 1| ≤ ε then (1 / 2 : ℝ) * (y - 1) ^ 2 else ε * (|y - 1| - ε / 2)
lemma huberPenaltyWith_def (ε ρ : ℝ) :
    huberPenaltyWith ε ρ = fun y ↦ (ρ / (ε * (1 - ε / 2))) *
      if |y - 1| ≤ ε then (1 / 2 : ℝ) * (y - 1) ^ 2 else ε * (|y - 1| - ε / 2) := rfl
@[simp, grind =] lemma huberPenaltyWith_apply (ε ρ y : ℝ) :
    huberPenaltyWith ε ρ y = (ρ / (ε * (1 - ε / 2))) *
      if |y - 1| ≤ ε then (1 / 2 : ℝ) * (y - 1) ^ 2 else ε * (|y - 1| - ε / 2) := rfl

/-- First derivative of `huberPenaltyWith ε ρ` when $0 < \varepsilon$. -/
theorem hasDerivAt_huberPenaltyWith {ε : ℝ} (hε : 0 < ε) (ρ y : ℝ) :
    HasDerivAt (huberPenaltyWith ε ρ)
      ((ρ / (ε * (1 - ε / 2))) * max (-ε) (min (y - 1) ε)) y := by
  have hcomp := (hasDerivAt_huberBase hε (y - 1)).comp y ((hasDerivAt_id' y).sub_const 1)
  simpa [huberPenaltyWith_def, huberBase] using hcomp.const_mul (ρ / (ε * (1 - ε / 2)))
/-- `deriv` formula for `huberPenaltyWith ε ρ` when $0 < \varepsilon$. -/
theorem deriv_huberPenaltyWith {ε : ℝ} (hε : 0 < ε) (ρ y : ℝ) :
    deriv (huberPenaltyWith ε ρ) y =
      (ρ / (ε * (1 - ε / 2))) * max (-ε) (min (y - 1) ε) :=
  (hasDerivAt_huberPenaltyWith hε ρ y).deriv
/-- Continuous differentiability (`ContDiff ℝ 1`) of `huberPenaltyWith ε ρ`
for $0 < \varepsilon$. -/
theorem contDiff_huberPenaltyWith {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) :
    ContDiff ℝ 1 (huberPenaltyWith ε ρ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_huberPenaltyWith hε ρ y).differentiableAt, ?_⟩
  rw [show deriv (huberPenaltyWith ε ρ) = fun y ↦ (ρ / (ε * (1 - ε / 2))) *
    max (-ε) (min (y - 1) ε) from funext (deriv_huberPenaltyWith hε ρ)]
  fun_prop
/-- Verification of (P.1)--(P.2) for `huberPenaltyWith ε ρ` at $s = 1$ when
$0 < \varepsilon < 1$ and $0 < \rho$. -/
theorem isSparsePenaltyComponent_huberPenaltyWith {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hρ : 0 < ρ) : IsSparsePenaltyComponent ρ (huberPenaltyWith ε ρ) 1 := by
  have hdenom : 0 < ε * (1 - ε / 2) := mul_pos hε0 (by linarith)
  have hc_pos : 0 < ρ / (ε * (1 - ε / 2)) := div_pos hρ hdenom
  have hdiff : Differentiable ℝ (huberPenaltyWith ε ρ) :=
    fun y ↦ (hasDerivAt_huberPenaltyWith hε0 ρ y).differentiableAt
  have hmono : Monotone (deriv (huberPenaltyWith ε ρ)) := fun a b hab ↦ by
    rw [deriv_huberPenaltyWith hε0, deriv_huberPenaltyWith hε0]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min (by linarith) le_rfl))
      hc_pos.le
  have hval1 : huberPenaltyWith ε ρ 1 = 0 := by simp [huberPenaltyWith_apply, hε0.le]
  refine ⟨hmono.convexOn_univ_of_deriv hdiff, zero_lt_one, fun t ht ↦ ?_, ?_⟩
  · rw [hval1, huberPenaltyWith_apply]; refine mul_pos hc_pos ?_
    split_ifs with hle
    · exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
    · have hgt : ε < |t - 1| := lt_of_not_ge hle; exact mul_pos hε0 (by linarith)
  · have hnot : ¬ |(0 : ℝ) - 1| ≤ ε := by rw [zero_sub, abs_neg, abs_one]; exact not_le.mpr hε1
    rw [hval1, sub_zero, huberPenaltyWith_apply, ite_eq_right hnot, zero_sub, abs_neg, abs_one,
      div_mul_cancel₀ _ hdenom.ne']

/-- Canonical $C^1$ Huber smoothing of `absPenaltyC` with threshold $\varepsilon = 1 / 2$
from Example 3.1(c). -/
noncomputable def huberPenalty (ρ y : ℝ) : ℝ := huberPenaltyWith (1 / 2) ρ y
lemma huberPenalty_def (ρ : ℝ) : huberPenalty ρ = huberPenaltyWith (1 / 2) ρ := rfl
@[simp, grind =] lemma huberPenalty_apply (ρ y : ℝ) :
    huberPenalty ρ y = huberPenaltyWith (1 / 2) ρ y := rfl
/-- Continuous differentiability (`ContDiff ℝ 1`) of `huberPenalty ρ`. -/
theorem contDiff_huberPenalty (ρ : ℝ) : ContDiff ℝ 1 (huberPenalty ρ) :=
  contDiff_huberPenaltyWith (by norm_num) ρ
/-- Verification of (P.1)--(P.2) for `huberPenalty ρ` at $s = 1$ when $0 < \rho$. -/
theorem isSparsePenaltyComponent_huberPenalty {ρ : ℝ} (hρ : 0 < ρ) :
    IsSparsePenaltyComponent ρ (huberPenalty ρ) 1 :=
  isSparsePenaltyComponent_huberPenaltyWith (by norm_num) (by norm_num) hρ

end ConcretePenalties

/-! ### 4. Reformulated Feasible Sets, Structured Sparse Programs, and NLP Bridges -/

section FeasibleSetsAndBiactive

variable {n : ℕ}

/-- Feasible set $\{(x, y) \mid x \in X,\ x \circ y = 0\}$ of the smooth reformulation (SPOref). -/
def spoRefFeasible (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {z | z.1 ∈ X ∧ ∀ i, z.1 i * z.2 i = 0}
lemma spoRefFeasible_def (X : Set (EuclideanSpace ℝ (Fin n))) :
    spoRefFeasible X = {z | z.1 ∈ X ∧ ∀ i, z.1 i * z.2 i = 0} := rfl
@[simp, grind =] lemma mem_spoRefFeasible_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    z ∈ spoRefFeasible X ↔ z.1 ∈ X ∧ ∀ i, z.1 i * z.2 i = 0 := Iff.rfl

/-- Feasible set $\{(x, y) \mid x \in X,\ x \ge 0,\ y \ge 0,\ x \circ y = 0\}$ of (SPOcp). -/
def spoCpFeasible (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {z | z.1 ∈ X ∧ (∀ i, 0 ≤ z.1 i) ∧ (∀ i, 0 ≤ z.2 i) ∧ ∀ i, z.1 i * z.2 i = 0}
lemma spoCpFeasible_def (X : Set (EuclideanSpace ℝ (Fin n))) :
    spoCpFeasible X =
      {z | z.1 ∈ X ∧ (∀ i, 0 ≤ z.1 i) ∧ (∀ i, 0 ≤ z.2 i) ∧ ∀ i, z.1 i * z.2 i = 0} := rfl
@[simp, grind =] lemma mem_spoCpFeasible_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    z ∈ spoCpFeasible X ↔
      z.1 ∈ X ∧ (∀ i, 0 ≤ z.1 i) ∧ (∀ i, 0 ≤ z.2 i) ∧ ∀ i, z.1 i * z.2 i = 0 := Iff.rfl

/-- Inclusion `spoCpFeasible X ⊆ spoRefFeasible X`. -/
theorem spoCpFeasible_subset_spoRefFeasible (X : Set (EuclideanSpace ℝ (Fin n))) :
    spoCpFeasible X ⊆ spoRefFeasible X := fun _ hz ↦ ⟨hz.1, hz.2.2.2⟩
/-- Bi-active complementarity index set $\mathcal{B}(x, y) = \{i \mid x_i = 0 \land y_i = 0\}$. -/
def biactiveSet (x y : EuclideanSpace ℝ (Fin n)) : Set (Fin n) := {i | x i = 0 ∧ y i = 0}
lemma biactiveSet_def (x y : EuclideanSpace ℝ (Fin n)) :
    biactiveSet x y = {i | x i = 0 ∧ y i = 0} := rfl
@[simp, grind =] lemma mem_biactiveSet_iff {x y : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ biactiveSet x y ↔ x i = 0 ∧ y i = 0 := Iff.rfl
/-- Characterization of `biactiveSet x y` as `zeroIndices x ∩ zeroIndices y`. -/
theorem biactiveSet_eq_inter (x y : EuclideanSpace ℝ (Fin n)) :
    biactiveSet x y = zeroIndices x ∩ zeroIndices y := rfl
end FeasibleSetsAndBiactive

/-- Structured $\ell_0$-sparse optimization program with feasible set
$X = \{x \in \mathbb{R}^n \mid g_i(x) \le 0,\ h_j(x) = 0,\ x \ge 0\}$. -/
@[ext]
structure SparseProgram (n m p : ℕ) where
  /-- Smooth objective term $f : \mathbb{R}^n \to \mathbb{R}$ (excluding $\rho \|x\|_0$). -/
  obj : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Inequality constraint functions $g_i(x) \le 0$ for $i : \mathrm{Fin}\, m$. -/
  ineqCon : Fin m → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality constraint functions $h_j(x) = 0$ for $j : \mathrm{Fin}\, p$. -/
  eqCon : Fin p → EuclideanSpace ℝ (Fin n) → ℝ

namespace SparseProgram

section Basic

variable {n m p : ℕ}

/-- Feasibility predicate for `SparseProgram`: $g_i(x) \le 0$, $h_j(x) = 0$, and $x_k \ge 0$. -/
def IsFeasible (P : SparseProgram n m p) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) ∧ (∀ k, 0 ≤ x k)
lemma isFeasible_def (P : SparseProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x =
      ((∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) ∧ (∀ k, 0 ≤ x k)) := rfl
@[simp, grind =] lemma isFeasible_iff (P : SparseProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x ↔
      (∀ i, P.ineqCon i x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) ∧ (∀ k, 0 ≤ x k) := Iff.rfl

/-- Inequality feasibility projection from `SparseProgram.IsFeasible`. -/
theorem IsFeasible.ineqCon_nonpos {P : SparseProgram n m p} {x : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible x) (i : Fin m) : P.ineqCon i x ≤ 0 := hx.1 i
/-- Equality feasibility projection from `SparseProgram.IsFeasible`. -/
theorem IsFeasible.eqCon_eq_zero {P : SparseProgram n m p} {x : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible x) (j : Fin p) : P.eqCon j x = 0 := hx.2.1 j
/-- Coordinate nonnegativity projection from `SparseProgram.IsFeasible`. -/
theorem IsFeasible.coord_nonneg {P : SparseProgram n m p} {x : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible x) (k : Fin n) : 0 ≤ x k := hx.2.2 k

/-- Feasible set $\{x \mid P.\mathrm{IsFeasible}\, x\}$. -/
def feasibleSet (P : SparseProgram n m p) : Set (EuclideanSpace ℝ (Fin n)) := {x | P.IsFeasible x}
lemma feasibleSet_def (P : SparseProgram n m p) : P.feasibleSet = {x | P.IsFeasible x} := rfl
@[simp, grind =] lemma mem_feasibleSet_iff (P : SparseProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- Active inequality constraint index set $I_g(x) = \{i \in \mathrm{Fin}\, m \mid g_i(x) = 0\}$. -/
def activeIneq (P : SparseProgram n m p) (x : EuclideanSpace ℝ (Fin n)) : Set (Fin m) :=
  {i | P.ineqCon i x = 0}
lemma activeIneq_def (P : SparseProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.activeIneq x = {i | P.ineqCon i x = 0} := rfl
@[simp, grind =] lemma mem_activeIneq_iff (P : SparseProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ P.activeIneq x ↔ P.ineqCon i x = 0 := Iff.rfl

/-- The SP-Lagrangian $L^{SP}(x, \lambda, \mu) = f(x) + \lambda^T g(x) + \mu^T h(x)$. -/
def spLagrangian (P : SparseProgram n m p) (x : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) : ℝ :=
  P.obj x + ∑ i, lam i * P.ineqCon i x + ∑ j, μ j * P.eqCon j x
lemma spLagrangian_def (P : SparseProgram n m p) :
    P.spLagrangian = fun x lam μ ↦
      P.obj x + ∑ i, lam i * P.ineqCon i x + ∑ j, μ j * P.eqCon j x := rfl
@[simp, grind =] lemma spLagrangian_apply (P : SparseProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ) :
    P.spLagrangian x lam μ =
      P.obj x + ∑ i, lam i * P.ineqCon i x + ∑ j, μ j * P.eqCon j x := rfl

/-- Fréchet derivative rule for `SparseProgram.spLagrangian` with respect to `x`. -/
theorem hasFDerivAt_spLagrangian (P : SparseProgram n m p) {x : EuclideanSpace ℝ (Fin n)}
    {lam : Fin m → ℝ} {μ : Fin p → ℝ} {f' : StrongDual ℝ (EuclideanSpace ℝ (Fin n))}
    {g' : Fin m → StrongDual ℝ (EuclideanSpace ℝ (Fin n))}
    {h' : Fin p → StrongDual ℝ (EuclideanSpace ℝ (Fin n))}
    (hf : HasFDerivAt P.obj f' x) (hIneq : ∀ i, HasFDerivAt (P.ineqCon i) (g' i) x)
    (hEq : ∀ j, HasFDerivAt (P.eqCon j) (h' j) x) :
    HasFDerivAt (fun y ↦ P.spLagrangian y lam μ)
      (f' + (∑ i, lam i • g' i) + (∑ j, μ j • h' j)) x :=
  (hf.fun_add (HasFDerivAt.fun_sum fun i _ ↦ (hIneq i).const_mul (lam i))).fun_add
    (HasFDerivAt.fun_sum fun j _ ↦ (hEq j).const_mul (μ j))

/-- Formula for `fderiv ℝ (fun y ↦ P.spLagrangian y lam μ) x`. -/
theorem fderiv_spLagrangian (P : SparseProgram n m p) {x : EuclideanSpace ℝ (Fin n)}
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hIneq : ∀ i, DifferentiableAt ℝ (P.ineqCon i) x)
    (hEq : ∀ j, DifferentiableAt ℝ (P.eqCon j) x) :
    fderiv ℝ (fun y ↦ P.spLagrangian y lam μ) x =
      fderiv ℝ P.obj x + (∑ i, lam i • fderiv ℝ (P.ineqCon i) x) +
        (∑ j, μ j • fderiv ℝ (P.eqCon j) x) :=
  (P.hasFDerivAt_spLagrangian hf.hasFDerivAt (fun i ↦ (hIneq i).hasFDerivAt)
    (fun j ↦ (hEq j).hasFDerivAt)).fderiv

/-- Gradient formula (`HasGradientAt`) for `SparseProgram.spLagrangian`. -/
theorem hasGradientAt_spLagrangian (P : SparseProgram n m p) {x : EuclideanSpace ℝ (Fin n)}
    {lam : Fin m → ℝ} {μ : Fin p → ℝ} {f' : EuclideanSpace ℝ (Fin n)}
    {g' : Fin m → EuclideanSpace ℝ (Fin n)} {h' : Fin p → EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt P.obj f' x) (hIneq : ∀ i, HasGradientAt (P.ineqCon i) (g' i) x)
    (hEq : ∀ j, HasGradientAt (P.eqCon j) (h' j) x) :
    HasGradientAt (fun y ↦ P.spLagrangian y lam μ)
      (f' + (∑ i, lam i • g' i) + (∑ j, μ j • h' j)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_sum, map_sum]
  simpa only [map_smul] using P.hasFDerivAt_spLagrangian (hasGradientAt_iff_hasFDerivAt.1 hf)
    (fun i ↦ hasGradientAt_iff_hasFDerivAt.1 (hIneq i))
    (fun j ↦ hasGradientAt_iff_hasFDerivAt.1 (hEq j))

/-- Formula for `∇ (fun y ↦ P.spLagrangian y lam μ) x`. -/
theorem gradient_spLagrangian (P : SparseProgram n m p) {x : EuclideanSpace ℝ (Fin n)}
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hIneq : ∀ i, DifferentiableAt ℝ (P.ineqCon i) x)
    (hEq : ∀ j, DifferentiableAt ℝ (P.eqCon j) x) :
    ∇ (fun y ↦ P.spLagrangian y lam μ) x =
      ∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) + (∑ j, μ j • ∇ (P.eqCon j) x) :=
  (P.hasGradientAt_spLagrangian hf.hasGradientAt (fun i ↦ (hIneq i).hasGradientAt)
    (fun j ↦ (hEq j).hasGradientAt)).gradient

/-- $C^k$ regularity of `SparseProgram.spLagrangian` at `x`. -/
theorem contDiffAt_spLagrangian {k : WithTop ℕ∞} (P : SparseProgram n m p)
    {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (μ : Fin p → ℝ)
    (hf : ContDiffAt ℝ k P.obj x) (hIneq : ∀ i, ContDiffAt ℝ k (P.ineqCon i) x)
    (hEq : ∀ j, ContDiffAt ℝ k (P.eqCon j) x) :
    ContDiffAt ℝ k (fun y ↦ P.spLagrangian y lam μ) x :=
  (hf.add (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hIneq i))).add
    (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hEq j))

end Basic

section NLPBridges

variable {n m p : ℕ}

/-- Tightened nonlinear program $\mathrm{TNLP}(x^*)$ associated to `P` at `xStar`:
minimizing `P.obj x` subject to $h_j(x) = 0$, $x_i = 0$ ($i \in I_0(x^*)$),
and $g_i(x) \le 0$. -/
def tightenedNLP (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n))
      (Fin p ⊕ {i : Fin n // xStar i = 0}) (Fin m) where
  obj := P.obj
  eqCon := Sum.elim P.eqCon (fun i x ↦ x i.1)
  ineqCon := fun j x ↦ -P.ineqCon j x
@[simp, grind =] lemma tightenedNLP_obj (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) : (P.tightenedNLP xStar).obj = P.obj := rfl
@[simp, grind =] lemma tightenedNLP_eqCon_inl (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    (P.tightenedNLP xStar).eqCon (Sum.inl j) = P.eqCon j := rfl
@[simp, grind =] lemma tightenedNLP_eqCon_inr (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) (i : {i : Fin n // xStar i = 0}) :
    (P.tightenedNLP xStar).eqCon (Sum.inr i) = fun x ↦ x i.1 := rfl
@[simp, grind =] lemma tightenedNLP_ineqCon (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    (P.tightenedNLP xStar).ineqCon j = fun x ↦ -P.ineqCon j x := rfl

/-- Feasibility characterization for `tightenedNLP`. -/
theorem isFeasible_tightenedNLP_iff (P : SparseProgram n m p)
    (xStar x : EuclideanSpace ℝ (Fin n)) :
    (P.tightenedNLP xStar).IsFeasible x ↔
      (∀ j, P.eqCon j x = 0) ∧ (∀ i ∈ zeroIndices xStar, x i = 0) ∧
        (∀ j, P.ineqCon j x ≤ 0) := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, Sum.forall, tightenedNLP_eqCon_inl,
    tightenedNLP_eqCon_inr, tightenedNLP_ineqCon, neg_nonneg, Subtype.forall, mem_zeroIndices_iff]
  tauto
/-- Any point feasible for `P` is feasible for `P.tightenedNLP x`. -/
theorem IsFeasible.tightenedNLP_isFeasible {P : SparseProgram n m p}
    {x : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible x) : (P.tightenedNLP x).IsFeasible x :=
  (P.isFeasible_tightenedNLP_iff x x).mpr ⟨hx.eqCon_eq_zero, fun _ hi ↦ hi, hx.ineqCon_nonpos⟩
/-- Active inequality constraints of `P.tightenedNLP xStar` coincide with `P.activeIneq`. -/
@[simp, grind =] theorem activeSet_tightenedNLP (P : SparseProgram n m p)
    (xStar x : EuclideanSpace ℝ (Fin n)) :
    (P.tightenedNLP xStar).activeSet x = P.activeIneq x := by
  ext j; simp [Optimization.NonlinearProgram.mem_activeSet_iff, mem_activeIneq_iff]
section PairNLPs
variable (P : SparseProgram n m p) (pen : Fin n → ℝ → ℝ)
variable {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}

/-- Smooth reformulation `(SPOref)` as an `Optimization.NonlinearProgram` over `(x, y)`. -/
def spRefNLP :
    Optimization.NonlinearProgram
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (Fin p ⊕ Fin n) (Fin m ⊕ Fin n) where
  obj := fun z ↦ P.obj z.1 + penaltyFun pen z.2
  eqCon := Sum.elim (fun j z ↦ P.eqCon j z.1) (fun i z ↦ z.1 i * z.2 i)
  ineqCon := Sum.elim (fun i z ↦ -P.ineqCon i z.1) (fun k z ↦ z.1 k)
@[simp, grind =] lemma spRefNLP_obj :
    (P.spRefNLP pen).obj z = P.obj z.1 + penaltyFun pen z.2 := rfl
@[simp, grind =] lemma spRefNLP_eqCon_inl (j : Fin p) :
    (P.spRefNLP pen).eqCon (Sum.inl j) z = P.eqCon j z.1 := rfl
@[simp, grind =] lemma spRefNLP_eqCon_inr (i : Fin n) :
    (P.spRefNLP pen).eqCon (Sum.inr i) z = z.1 i * z.2 i := rfl
@[simp, grind =] lemma spRefNLP_ineqCon_inl (i : Fin m) :
    (P.spRefNLP pen).ineqCon (Sum.inl i) z = -P.ineqCon i z.1 := rfl
@[simp, grind =] lemma spRefNLP_ineqCon_inr (k : Fin n) :
    (P.spRefNLP pen).ineqCon (Sum.inr k) z = z.1 k := rfl

/-- Feasibility equivalence for `spRefNLP`. -/
theorem isFeasible_spRefNLP_iff (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (P.spRefNLP pen).IsFeasible z ↔ z ∈ spoRefFeasible P.feasibleSet := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, Sum.forall, spRefNLP_eqCon_inl,
    spRefNLP_eqCon_inr, spRefNLP_ineqCon_inl, spRefNLP_ineqCon_inr, neg_nonneg,
    mem_spoRefFeasible_iff, mem_feasibleSet_iff, isFeasible_iff]; tauto
/-- Feasible set bridge: `(P.spRefNLP pen).feasibleSet = spoRefFeasible P.feasibleSet`. -/
@[simp, grind =] theorem feasibleSet_spRefNLP :
    (P.spRefNLP pen).feasibleSet = spoRefFeasible P.feasibleSet := by
  ext z; exact P.isFeasible_spRefNLP_iff pen z

/-- Complementarity reformulation `(SPOcp)` with componentwise constraints $x \circ y = 0$
and $x, y \ge 0$ as an `Optimization.NonlinearProgram`. -/
def spCpNLP :
    Optimization.NonlinearProgram
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (Fin p ⊕ Fin n) (Fin m ⊕ Fin n ⊕ Fin n) where
  obj := fun z ↦ P.obj z.1 + penaltyFun pen z.2
  eqCon := Sum.elim (fun j z ↦ P.eqCon j z.1) (fun i z ↦ z.1 i * z.2 i)
  ineqCon := Sum.elim (fun i z ↦ -P.ineqCon i z.1) (Sum.elim (fun k z ↦ z.1 k) (fun k z ↦ z.2 k))
@[simp, grind =] lemma spCpNLP_obj :
    (P.spCpNLP pen).obj z = P.obj z.1 + penaltyFun pen z.2 := rfl
@[simp, grind =] lemma spCpNLP_eqCon_inl (j : Fin p) :
    (P.spCpNLP pen).eqCon (Sum.inl j) z = P.eqCon j z.1 := rfl
@[simp, grind =] lemma spCpNLP_eqCon_inr (i : Fin n) :
    (P.spCpNLP pen).eqCon (Sum.inr i) z = z.1 i * z.2 i := rfl
@[simp, grind =] lemma spCpNLP_ineqCon_inl (i : Fin m) :
    (P.spCpNLP pen).ineqCon (Sum.inl i) z = -P.ineqCon i z.1 := rfl
@[simp, grind =] lemma spCpNLP_ineqCon_inr_inl (k : Fin n) :
    (P.spCpNLP pen).ineqCon (Sum.inr (Sum.inl k)) z = z.1 k := rfl
@[simp, grind =] lemma spCpNLP_ineqCon_inr_inr (k : Fin n) :
    (P.spCpNLP pen).ineqCon (Sum.inr (Sum.inr k)) z = z.2 k := rfl
/-- Feasibility equivalence for `spCpNLP`. -/
theorem isFeasible_spCpNLP_iff (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (P.spCpNLP pen).IsFeasible z ↔ z ∈ spoCpFeasible P.feasibleSet := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, Sum.forall, spCpNLP_eqCon_inl,
    spCpNLP_eqCon_inr, spCpNLP_ineqCon_inl, spCpNLP_ineqCon_inr_inl, spCpNLP_ineqCon_inr_inr,
    neg_nonneg, mem_spoCpFeasible_iff, mem_feasibleSet_iff, isFeasible_iff]; tauto
/-- Feasible set bridge: `(P.spCpNLP pen).feasibleSet = spoCpFeasible P.feasibleSet`. -/
@[simp, grind =] theorem feasibleSet_spCpNLP :
    (P.spCpNLP pen).feasibleSet = spoCpFeasible P.feasibleSet := by
  ext z; exact P.isFeasible_spCpNLP_iff pen z

/-- Scalar-complementarity reformulation `(SPOcp)` using $\langle x, y \rangle = 0$ and
$x, y \ge 0$ as an `Optimization.NonlinearProgram`. -/
noncomputable def spCpScalarNLP :
    Optimization.NonlinearProgram
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (Fin p ⊕ Unit) (Fin m ⊕ Fin n ⊕ Fin n) where
  obj := fun z ↦ P.obj z.1 + penaltyFun pen z.2
  eqCon := Sum.elim (fun j z ↦ P.eqCon j z.1) (fun _ z ↦ ⟪z.1, z.2⟫_ℝ)
  ineqCon := Sum.elim (fun i z ↦ -P.ineqCon i z.1) (Sum.elim (fun k z ↦ z.1 k) (fun k z ↦ z.2 k))
@[simp, grind =] lemma spCpScalarNLP_obj :
    (P.spCpScalarNLP pen).obj z = P.obj z.1 + penaltyFun pen z.2 := rfl
@[simp, grind =] lemma spCpScalarNLP_eqCon_inl (j : Fin p) :
    (P.spCpScalarNLP pen).eqCon (Sum.inl j) z = P.eqCon j z.1 := rfl
@[simp, grind =] lemma spCpScalarNLP_eqCon_inr (u : Unit) :
    (P.spCpScalarNLP pen).eqCon (Sum.inr u) z = ⟪z.1, z.2⟫_ℝ := rfl
@[simp, grind =] lemma spCpScalarNLP_ineqCon_inl (i : Fin m) :
    (P.spCpScalarNLP pen).ineqCon (Sum.inl i) z = -P.ineqCon i z.1 := rfl
@[simp, grind =] lemma spCpScalarNLP_ineqCon_inr_inl (k : Fin n) :
    (P.spCpScalarNLP pen).ineqCon (Sum.inr (Sum.inl k)) z = z.1 k := rfl
@[simp, grind =] lemma spCpScalarNLP_ineqCon_inr_inr (k : Fin n) :
    (P.spCpScalarNLP pen).ineqCon (Sum.inr (Sum.inr k)) z = z.2 k := rfl
/-- Feasibility equivalence for `spCpScalarNLP`. -/
theorem isFeasible_spCpScalarNLP_iff (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (P.spCpScalarNLP pen).IsFeasible z ↔ z ∈ spoCpFeasible P.feasibleSet := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, Sum.forall, Unique.forall_iff,
    spCpScalarNLP_eqCon_inl, spCpScalarNLP_eqCon_inr, spCpScalarNLP_ineqCon_inl,
    spCpScalarNLP_ineqCon_inr_inl, spCpScalarNLP_ineqCon_inr_inr, neg_nonneg,
    mem_spoCpFeasible_iff, mem_feasibleSet_iff, isFeasible_iff]
  constructor
  · rintro ⟨⟨heq, hinner⟩, hineq, hx0, hy0⟩
    refine ⟨⟨hineq, heq, hx0⟩, hx0, hy0, fun i ↦ ?_⟩
    rw [PiLp.inner_apply] at hinner
    have hterm : z.2 i * z.1 i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; exact mul_nonneg (hy0 k) (hx0 k)).mp
        hinner i (Finset.mem_univ i)
    simpa [mul_comm] using hterm
  · rintro ⟨⟨hineq, heq, hx0⟩, _, hy0, hcomp⟩
    refine ⟨⟨heq, ?_⟩, hineq, hx0, hy0⟩
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; rw [mul_comm, hcomp i]
/-- Feasible set bridge: `(P.spCpScalarNLP pen).feasibleSet = spoCpFeasible P.feasibleSet`. -/
@[simp, grind =] theorem feasibleSet_spCpScalarNLP :
    (P.spCpScalarNLP pen).feasibleSet = spoCpFeasible P.feasibleSet := by
  ext z; exact P.isFeasible_spCpScalarNLP_iff pen z

/-- Penalized subproblem `Pen(α)` minimizing $f(x) + p^\rho(y) + \alpha \langle x, y \rangle$
subject to $g(x) \le 0$, $h(x) = 0$, $x \ge 0$, and $y \ge 0$. -/
noncomputable def penalizedNLP (α : ℝ) :
    Optimization.NonlinearProgram
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (Fin p) (Fin m ⊕ Fin n ⊕ Fin n) where
  obj := fun z ↦ P.obj z.1 + penaltyFun pen z.2 + α * ⟪z.1, z.2⟫_ℝ
  eqCon := fun j z ↦ P.eqCon j z.1
  ineqCon := Sum.elim (fun i z ↦ -P.ineqCon i z.1) (Sum.elim (fun k z ↦ z.1 k) (fun k z ↦ z.2 k))
@[simp, grind =] lemma penalizedNLP_obj (α : ℝ) :
    (P.penalizedNLP pen α).obj z = P.obj z.1 + penaltyFun pen z.2 + α * ⟪z.1, z.2⟫_ℝ := rfl
@[simp, grind =] lemma penalizedNLP_eqCon (α : ℝ) (j : Fin p) :
    (P.penalizedNLP pen α).eqCon j z = P.eqCon j z.1 := rfl
@[simp, grind =] lemma penalizedNLP_ineqCon_inl (α : ℝ) (i : Fin m) :
    (P.penalizedNLP pen α).ineqCon (Sum.inl i) z = -P.ineqCon i z.1 := rfl
@[simp, grind =] lemma penalizedNLP_ineqCon_inr_inl (α : ℝ) (k : Fin n) :
    (P.penalizedNLP pen α).ineqCon (Sum.inr (Sum.inl k)) z = z.1 k := rfl
@[simp, grind =] lemma penalizedNLP_ineqCon_inr_inr (α : ℝ) (k : Fin n) :
    (P.penalizedNLP pen α).ineqCon (Sum.inr (Sum.inr k)) z = z.2 k := rfl
/-- Feasibility equivalence for `penalizedNLP`. -/
theorem isFeasible_penalizedNLP_iff (α : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (P.penalizedNLP pen α).IsFeasible z ↔ z.1 ∈ P.feasibleSet ∧ ∀ k, 0 ≤ z.2 k := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, Sum.forall, penalizedNLP_eqCon,
    penalizedNLP_ineqCon_inl, penalizedNLP_ineqCon_inr_inl, penalizedNLP_ineqCon_inr_inr,
    neg_nonneg, mem_feasibleSet_iff, isFeasible_iff]; tauto
/-- Feasible set bridge for `penalizedNLP`:
`(P.penalizedNLP pen α).feasibleSet = P.feasibleSet ×ˢ {y | ∀ k, 0 ≤ y k}`. -/
@[simp, grind =] theorem feasibleSet_penalizedNLP (α : ℝ) :
    (P.penalizedNLP pen α).feasibleSet =
      P.feasibleSet ×ˢ {y : EuclideanSpace ℝ (Fin n) | ∀ k, 0 ≤ y k} := by
  ext z; simpa [Set.mem_prod] using P.isFeasible_penalizedNLP_iff pen α z

end PairNLPs

end NLPBridges

end SparseProgram

/-! ### 5. Non-Degenerate `Fin 2` Witness -/

section Witness

/-- Non-degenerate `Fin 2` witness for `SparseProgram 2 1 1` (with equality constraint
$x_0 + x_1 = 1$, inequality constraint $x_0 \le 1 / 2$, and quadratic objective $x_0^2 + x_1^2$)
demonstrating feasible sparse and dense points, active and inactive inequalities, infeasibility,
and compatibility with `quadPenaltyA`, `canonicalY`, `spoCpFeasible`, and `biactiveSet`. -/
theorem exists_nontrivial_sparseProgram :
    ∃ (P : SparseProgram 2 1 1) (xStar xAlt xInf : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible xStar ∧ P.IsFeasible xAlt ∧ (0 : Fin 1) ∈ P.activeIneq xAlt ∧
      ¬ P.IsFeasible xInf ∧ EuclideanSpace.l0Norm xStar = 1 ∧
      (0 : Fin 2) ∈ zeroIndices xStar ∧ (1 : Fin 2) ∉ zeroIndices xStar ∧
      IsSparsePenaltyFamily (n := 2) 1 (fun _ ↦ quadPenaltyA 1) (fun _ ↦ 1) ∧
      (xStar, canonicalY (fun _ ↦ 1) xStar) ∈ spoCpFeasible P.feasibleSet ∧
      (xStar, canonicalY (fun _ ↦ 1) xStar) ∈
        (P.spCpScalarNLP (fun _ ↦ quadPenaltyA 1)).feasibleSet ∧
      biactiveSet xStar (canonicalY (fun _ ↦ 1) xStar) = ∅ ∧
      spoObj P.obj 1 xStar < spoObj P.obj 1 xAlt := by
  classical
  let P : SparseProgram 2 1 1 :=
    ⟨fun x ↦ (x 0) ^ 2 + (x 1) ^ 2, fun _ x ↦ x 0 - 1 / 2, fun _ x ↦ x 0 + x 1 - 1⟩
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let xAlt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let xInf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 2]
  have hxStar_feas : P.IsFeasible xStar :=
    ⟨fun i ↦ by fin_cases i; simp [P, xStar], fun j ↦ by fin_cases j; simp [P, xStar],
      fun k ↦ by fin_cases k <;> simp [xStar]⟩
  have hxAlt_feas : P.IsFeasible xAlt :=
    ⟨fun i ↦ by fin_cases i; simp [P, xAlt],
      fun j ↦ by fin_cases j; simp [P, xAlt]; norm_num,
      fun k ↦ by fin_cases k <;> simp [xAlt]⟩
  have hxAlt_act : (0 : Fin 1) ∈ P.activeIneq xAlt := by change xAlt 0 - 1 / 2 = 0; simp [xAlt]
  have hxInf_not : ¬ P.IsFeasible xInf := fun h ↦ by
    have h0 := h.coord_nonneg 0; change (-1 : ℝ) ≥ 0 at h0; norm_num at h0
  have hl0_star : EuclideanSpace.l0Norm xStar = 1 := by
    rw [EuclideanSpace.l0Norm_def, show Finset.univ.filter (fun i : Fin 2 ↦ xStar i ≠ 0) = {1} by
      ext i; fin_cases i <;> simp [xStar], Finset.card_singleton]
  have hl0_alt : EuclideanSpace.l0Norm xAlt = 2 := by
    rw [EuclideanSpace.l0Norm_def, show Finset.univ.filter (fun i : Fin 2 ↦ xAlt i ≠ 0) =
      Finset.univ by ext i; fin_cases i <;> simp [xAlt], Finset.card_univ, Fintype.card_fin]
  have hpen : IsSparsePenaltyFamily (n := 2) 1 (fun _ ↦ quadPenaltyA 1) (fun _ ↦ 1) :=
    fun _ ↦ isSparsePenaltyComponent_quadPenaltyA zero_lt_one
  have hcp : (xStar, canonicalY (fun _ ↦ 1) xStar) ∈ spoCpFeasible P.feasibleSet :=
    ⟨hxStar_feas, hxStar_feas.coord_nonneg, canonicalY_nonneg (fun _ ↦ zero_le_one) xStar,
      mul_canonicalY_eq_zero _ xStar⟩
  have hbi : biactiveSet xStar (canonicalY (fun _ ↦ 1) xStar) = ∅ := by
    rw [biactiveSet_eq_inter, zeroIndices_canonicalY (fun _ ↦ one_ne_zero) xStar,
      Set.inter_compl_self]
  have hobj_lt : spoObj P.obj 1 xStar < spoObj P.obj 1 xAlt := by
    simp only [spoObj_apply, hl0_star, hl0_alt, Nat.cast_one, Nat.cast_ofNat, mul_one]
    change (xStar 0) ^ 2 + (xStar 1) ^ 2 + 1 < (xAlt 0) ^ 2 + (xAlt 1) ^ 2 + 1 * 2
    simp only [xStar, xAlt, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  exact ⟨P, xStar, xAlt, xInf, hxStar_feas, hxAlt_feas, hxAlt_act, hxInf_not, hl0_star,
    by simp [xStar], by simp [xStar], hpen, hcp,
    (P.feasibleSet_spCpScalarNLP (fun _ ↦ quadPenaltyA 1)).symm ▸ hcp, hbi, hobj_lt⟩

end Witness

end Papers.arxiv_2312_15706
