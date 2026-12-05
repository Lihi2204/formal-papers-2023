module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Andreas Bärmann,
   Kristin Braun, Frauke Liers, Sebastian Pokutta, Oskar Schneider, Kartikey Sharma, Sebastian
   Tschuppik, "Data-driven Distributionally Robust Optimization over Time", arXiv:2304.05377v1,
   https://arxiv.org/abs/2304.05377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.Basic
public import PaperLib.Optimization.Conic.SimplexLinearProgramming
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Foundations for Data-Driven Distributionally Robust Optimization over Time

This module formalizes the foundational objects and first-stage guarantees of Aigner et al.
(*Data-driven Distributionally Robust Optimization over Time*, `arXiv:2304.05377v1`, Sections 1 and
2.1 and Appendix A.1 (`\label{lem:bclemma}`)):

1. **Finite-scenario probability simplex**: `probSimplex` on `S → ℝ` and its Euclidean counterpart
   `probSimplexEucl` in `EuclideanSpace ℝ S` (identified with `BoxProjection.boxSimplexSet`), with
   compactness, convexity, closedness, completeness, $\ell_2$/$\ell_1$ norm bounds, and diameter
   bounds.
2. **Stochastic and Distributionally Robust Optimization problems**: `expectedObj`, `soOptVal`
   (\eqref{Eq:Stoch_nominal}), `droInnerVal`, `droOptVal` (\eqref{Eq:DRON}), full-simplex minimax
   reduction (\eqref{Eq:DRO_full}), attainment on compact ambiguity sets, and ordering bounds.
3. **Adaptive confidence sequence & union bound**: `deltaSeq` ($\delta_t = 6\delta / (\pi^2 t^2)$),
   Basel sum, finite- and infinite-horizon uniform inclusion guarantees
   (`lemma_union_bound_finite`, `lemma_union_bound_infinite`, corresponding to
   `\label{Lemma:Union_bound}`), and the Borel–Cantelli almost-sure finiteness lemma
   (`lemma_borel_cantelli`, `\label{lem:bclemma}`).

## Main declarations

- `Papers.«arxiv-2304.05377».probSimplex`, `Papers.«arxiv-2304.05377».probSimplexEucl`
- `Papers.«arxiv-2304.05377».l1Norm`, `Papers.«arxiv-2304.05377».l2Norm`
- `Papers.«arxiv-2304.05377».expectedObj`, `Papers.«arxiv-2304.05377».soOptVal`,
  `Papers.«arxiv-2304.05377».droInnerVal`, `Papers.«arxiv-2304.05377».droOptVal`
- `Papers.«arxiv-2304.05377».droInnerVal_probSimplex_eq_sup'`,
  `Papers.«arxiv-2304.05377».droOptVal_probSimplex_eq_sInf_sup'`
- `Papers.«arxiv-2304.05377».deltaSeq`, `Papers.«arxiv-2304.05377».tsum_deltaSeq_pnat`,
  `Papers.«arxiv-2304.05377».lemma_union_bound_finite`,
  `Papers.«arxiv-2304.05377».lemma_union_bound_infinite`,
  `Papers.«arxiv-2304.05377».lemma_borel_cantelli`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2304_05377

/-! ### 1. Finite-scenario probability simplex and norm bounds -/

section Simplex

/-- The standard probability simplex over a finite scenario set `S` in `S → ℝ`. -/
@[expose]
def probSimplex (S : Type*) [Fintype S] : Set (S → ℝ) :=
  {p | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1}

/-- Definitional equation for `probSimplex`. -/
theorem probSimplex_def (S : Type*) [Fintype S] :
    probSimplex S = {p | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1} := by rfl

@[simp, grind =]
theorem mem_probSimplex_iff {S : Type*} [Fintype S] {p : S → ℝ} :
    p ∈ probSimplex S ↔ (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 := by rfl

/-- The standard probability simplex in `EuclideanSpace ℝ S`. -/
@[expose]
def probSimplexEucl (S : Type*) [Fintype S] : Set (EuclideanSpace ℝ S) :=
  {p | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1}

/-- Definitional equation for `probSimplexEucl`. -/
theorem probSimplexEucl_def (S : Type*) [Fintype S] :
    probSimplexEucl S = {p | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1} := by rfl

@[simp, grind =]
theorem mem_probSimplexEucl_iff {S : Type*} [Fintype S] {p : EuclideanSpace ℝ S} :
    p ∈ probSimplexEucl S ↔ (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 := by rfl

/-- Every coordinate of `p ∈ probSimplex S` is at most `1`. -/
theorem probSimplex_le_one {S : Type*} [Fintype S] {p : S → ℝ}
    (hp : p ∈ probSimplex S) (s : S) : p s ≤ 1 := by
  have hle : p s ≤ ∑ t, p t := Finset.single_le_sum (fun t _ ↦ hp.1 t) (Finset.mem_univ s)
  linarith [hp.2]

/-- Every coordinate of `p ∈ probSimplexEucl S` is at most `1`. -/
theorem probSimplexEucl_le_one {S : Type*} [Fintype S] {p : EuclideanSpace ℝ S}
    (hp : p ∈ probSimplexEucl S) (s : S) : p s ≤ 1 :=
  probSimplex_le_one (p := WithLp.ofLp p) hp s

/-- Identification of `probSimplexEucl S` with `BoxProjection.boxSimplexSet 0 1 1`. -/
theorem probSimplexEucl_eq_boxSimplexSet (S : Type*) [Fintype S] :
    probSimplexEucl S =
      BoxProjection.boxSimplexSet (fun _ : S ↦ (0 : ℝ)) (fun _ : S ↦ (1 : ℝ)) 1 := by
  ext p
  simp only [mem_probSimplexEucl_iff, BoxProjection.mem_boxSimplexSet_iff,
    BoxProjection.isBoxSimplexFeasible_iff]
  exact ⟨fun ⟨h0, hs⟩ ↦ ⟨fun s ↦ ⟨h0 s, probSimplexEucl_le_one ⟨h0, hs⟩ s⟩, hs⟩,
    fun ⟨h01, hs⟩ ↦ ⟨fun s ↦ (h01 s).1, hs⟩⟩

/-- `probSimplexEucl S` is convex. -/
theorem convex_probSimplexEucl (S : Type*) [Fintype S] : Convex ℝ (probSimplexEucl S) := by
  rw [probSimplexEucl_eq_boxSimplexSet]
  exact BoxProjection.convex_boxSimplexSet _ _ _

/-- `probSimplexEucl S` is closed. -/
theorem isClosed_probSimplexEucl (S : Type*) [Fintype S] : IsClosed (probSimplexEucl S) := by
  rw [probSimplexEucl_eq_boxSimplexSet]
  exact BoxProjection.isClosed_boxSimplexSet _ _ _

/-- `probSimplexEucl S` is compact. -/
theorem isCompact_probSimplexEucl (S : Type*) [Fintype S] : IsCompact (probSimplexEucl S) := by
  rw [probSimplexEucl_eq_boxSimplexSet]
  exact BoxProjection.isCompact_boxSimplexSet _ _ _

/-- `probSimplexEucl S` is complete. -/
theorem isComplete_probSimplexEucl (S : Type*) [Fintype S] : IsComplete (probSimplexEucl S) :=
  (isCompact_probSimplexEucl S).isComplete

/-- `probSimplex S` is convex. -/
theorem convex_probSimplex (S : Type*) [Fintype S] : Convex ℝ (probSimplex S) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun s ↦ add_nonneg (mul_nonneg ha (hp.1 s)) (mul_nonneg hb (hq.1 s)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

/-- `probSimplex S` is closed. -/
theorem isClosed_probSimplex (S : Type*) [Fintype S] : IsClosed (probSimplex S) := by
  have h1 : IsClosed {p : S → ℝ | ∀ s, 0 ≤ p s} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)
  have h2 : IsClosed {p : S → ℝ | ∑ s, p s = 1} :=
    isClosed_eq (continuous_finsetSum _ fun s _ ↦ continuous_apply s) continuous_const
  exact h1.inter h2

/-- `probSimplex S` is compact. -/
theorem isCompact_probSimplex (S : Type*) [Fintype S] : IsCompact (probSimplex S) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_probSimplex S)
    fun _ hp ↦ ⟨hp.1, fun s ↦ probSimplex_le_one hp s⟩

variable {S : Type*} [Fintype S]

/-- A point-mass indicator vector belongs to `probSimplex S`. -/
theorem single_mem_probSimplex [DecidableEq S] (s₀ : S) :
    (fun s : S ↦ if s = s₀ then (1 : ℝ) else 0) ∈ probSimplex S := by
  refine ⟨fun s ↦ ?_, by simp⟩
  by_cases hs : s = s₀ <;> simp [hs]

/-- A point-mass indicator vector belongs to `probSimplexEucl S`. -/
theorem single_mem_probSimplexEucl [DecidableEq S] (s₀ : S) :
    WithLp.toLp 2 (fun s : S ↦ if s = s₀ then (1 : ℝ) else 0) ∈ probSimplexEucl S := by
  classical
  have h := single_mem_probSimplex s₀
  simpa [mem_probSimplexEucl_iff, mem_probSimplex_iff] using h

/-- `probSimplex S` is nonempty whenever `S` is nonempty. -/
theorem probSimplex_nonempty [Nonempty S] : (probSimplex S).Nonempty := by
  classical
  exact ⟨_, single_mem_probSimplex (Classical.arbitrary S)⟩

/-- `probSimplexEucl S` is nonempty whenever `S` is nonempty. -/
theorem probSimplexEucl_nonempty [Nonempty S] : (probSimplexEucl S).Nonempty := by
  classical
  exact ⟨_, single_mem_probSimplexEucl (Classical.arbitrary S)⟩

/-- Any element of `probSimplex S` forces `S` to be nonempty. -/
theorem nonempty_of_mem_probSimplex {p : S → ℝ} (hp : p ∈ probSimplex S) : Nonempty S := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 := hp.2
  simp [Finset.univ_eq_empty] at h0

/-- The $\ell_1$ norm `∑ s, |q s|` on `S → ℝ`. -/
def l1Norm (q : S → ℝ) : ℝ := ∑ s, |q s|

/-- Definitional equation for `l1Norm`. -/
theorem l1Norm_def (q : S → ℝ) : l1Norm q = ∑ s, |q s| := by rfl

/-- The $\ell_2$ norm `√(∑ s, (q s)^2)` on `S → ℝ`. -/
def l2Norm (q : S → ℝ) : ℝ := Real.sqrt (∑ s, (q s) ^ 2)

/-- Definitional equation for `l2Norm`. -/
theorem l2Norm_def (q : S → ℝ) : l2Norm q = Real.sqrt (∑ s, (q s) ^ 2) := by rfl

@[simp]
theorem l2Norm_nonneg (q : S → ℝ) : 0 ≤ l2Norm q := Real.sqrt_nonneg _

@[simp]
theorem l2Norm_zero : l2Norm (0 : S → ℝ) = 0 := by simp [l2Norm_def]

@[simp]
theorem l2Norm_neg (q : S → ℝ) : l2Norm (-q) = l2Norm q := by simp [l2Norm_def]

theorem l2Norm_sub_comm (p q : S → ℝ) : l2Norm (p - q) = l2Norm (q - p) := by
  rw [← neg_sub q p, l2Norm_neg]

theorem l2Norm_sq (q : S → ℝ) : (l2Norm q) ^ 2 = ∑ s, (q s) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On `EuclideanSpace ℝ S`, the Hilbert norm equals `l2Norm`. -/
theorem norm_eq_l2Norm (p : EuclideanSpace ℝ S) : ‖p‖ = l2Norm (WithLp.ofLp p) := by
  rw [EuclideanSpace.norm_eq, l2Norm_def]
  simp [Real.norm_eq_abs, sq_abs]

/-- `l2Norm` of a `WithLp.toLp 2` vector equals the Hilbert norm. -/
theorem l2Norm_eq_norm_toLp (q : S → ℝ) : l2Norm q = ‖WithLp.toLp 2 q‖ :=
  (norm_eq_l2Norm (WithLp.toLp 2 q)).symm

/-- Triangle inequality for `l2Norm`. -/
theorem l2Norm_add_le (p q : S → ℝ) : l2Norm (p + q) ≤ l2Norm p + l2Norm q := by
  have h : WithLp.toLp 2 (p + q) = WithLp.toLp 2 p + WithLp.toLp 2 q := by ext s; simp
  rw [l2Norm_eq_norm_toLp, h, l2Norm_eq_norm_toLp, l2Norm_eq_norm_toLp]
  exact norm_add_le _ _

/-- Triangle inequality in difference form for `l2Norm`. -/
theorem l2Norm_sub_le (p q r : S → ℝ) : l2Norm (p - r) ≤ l2Norm (p - q) + l2Norm (q - r) := by
  have h := l2Norm_add_le (p - q) (q - r)
  simpa [sub_add_sub_cancel] using h

/-- Reverse triangle inequality for `l2Norm`. -/
theorem abs_l2Norm_sub_le (p q : S → ℝ) : |l2Norm p - l2Norm q| ≤ l2Norm (p - q) := by
  have h : WithLp.toLp 2 (p - q) = WithLp.toLp 2 p - WithLp.toLp 2 q := by ext s; simp
  rw [l2Norm_eq_norm_toLp, l2Norm_eq_norm_toLp, l2Norm_eq_norm_toLp, h]
  exact abs_norm_sub_norm_le _ _

/-- `l2Norm` is continuous on `S → ℝ`. -/
@[fun_prop]
theorem continuous_l2Norm : Continuous (l2Norm (S := S)) := by
  unfold l2Norm
  fun_prop

/-- $\ell_2$-norm is bounded by $\ell_1$-norm: `‖q‖₂ ≤ ‖q‖₁`. -/
theorem l2Norm_le_l1Norm (q : S → ℝ) : l2Norm q ≤ l1Norm q := by
  rw [l2Norm_def, l1Norm_def]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have hsq : ∑ s : S, (q s) ^ 2 ≤ (∑ s : S, |q s|) ^ 2 := by
    have hnonneg : ∀ s : S, 0 ≤ |q s| := fun _ ↦ abs_nonneg _
    simpa [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun s ↦ |q s|) (fun s _ ↦ hnonneg s)
  exact hsq

/-- Euclidean norm of any point in `probSimplexEucl S` is at most `1`. -/
theorem norm_le_one_of_mem_probSimplexEucl {p : EuclideanSpace ℝ S} (hp : p ∈ probSimplexEucl S) :
    ‖p‖ ≤ 1 := by
  rw [norm_eq_l2Norm]
  refine (l2Norm_le_l1Norm _).trans ?_
  rw [l1Norm_def]
  have heq : ∑ s : S, |WithLp.ofLp p s| = ∑ s : S, p s :=
    Finset.sum_congr rfl fun s _ ↦ abs_of_nonneg (hp.1 s)
  linarith [hp.2]

/-- Inner product of two probability vectors in `probSimplexEucl S` lies in `[0, 1]`. -/
theorem inner_mem_Icc_of_mem_probSimplexEucl {p q : EuclideanSpace ℝ S}
    (hp : p ∈ probSimplexEucl S) (hq : q ∈ probSimplexEucl S) :
    inner ℝ p q ∈ Set.Icc (0 : ℝ) 1 := by
  have hinner : inner ℝ p q = ∑ s : S, p s * q s := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  rw [hinner]
  refine ⟨Finset.sum_nonneg fun s _ ↦ mul_nonneg (hp.1 s) (hq.1 s), ?_⟩
  calc ∑ s : S, p s * q s
      ≤ ∑ s : S, p s * 1 :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (probSimplexEucl_le_one hq s) (hp.1 s)
    _ = 1 := by simp [hp.2]

/-- The $\ell_2$-diameter of the probability simplex is at most $\sqrt{2}$. -/
theorem l2Norm_sub_le_sqrt_two {p q : S → ℝ} (hp : p ∈ probSimplex S) (hq : q ∈ probSimplex S) :
    l2Norm (p - q) ≤ Real.sqrt 2 := by
  rw [l2Norm_def]
  refine Real.sqrt_le_sqrt ?_
  have hterm : ∀ s : S, (p s - q s) ^ 2 ≤ (p s) ^ 2 + (q s) ^ 2 := fun s ↦ by
    have hpq : 0 ≤ p s * q s := mul_nonneg (hp.1 s) (hq.1 s)
    nlinarith
  have hp_sq : ∑ s : S, (p s) ^ 2 ≤ 1 := by
    calc ∑ s : S, (p s) ^ 2 ≤ ∑ s : S, p s * 1 :=
          Finset.sum_le_sum fun s _ ↦ by
            nlinarith [hp.1 s, probSimplex_le_one hp s]
      _ = 1 := by simp [hp.2]
  have hq_sq : ∑ s : S, (q s) ^ 2 ≤ 1 := by
    calc ∑ s : S, (q s) ^ 2 ≤ ∑ s : S, q s * 1 :=
          Finset.sum_le_sum fun s _ ↦ by
            nlinarith [hq.1 s, probSimplex_le_one hq s]
      _ = 1 := by simp [hq.2]
  calc ∑ s : S, (p s - q s) ^ 2
      ≤ ∑ s : S, ((p s) ^ 2 + (q s) ^ 2) := Finset.sum_le_sum fun s _ ↦ hterm s
    _ = ∑ s : S, (p s) ^ 2 + ∑ s : S, (q s) ^ 2 := Finset.sum_add_distrib
    _ ≤ 1 + 1 := add_le_add hp_sq hq_sq
    _ = 2 := by norm_num

/-- In `EuclideanSpace ℝ S`, any two points in `probSimplexEucl S` are within distance `√2`. -/
theorem norm_sub_le_sqrt_two {p q : EuclideanSpace ℝ S}
    (hp : p ∈ probSimplexEucl S) (hq : q ∈ probSimplexEucl S) :
    ‖p - q‖ ≤ Real.sqrt 2 := by
  rw [norm_eq_l2Norm]
  exact l2Norm_sub_le_sqrt_two hp hq

end Simplex

/-! ### 2. Stochastic Optimization and DRO Problem Values -/

section OptimizationDefs

variable {χ S : Type*} [Fintype S]

/-- Expected objective `E_{s ~ p}[f(x, s)] = ∑ s, f x s * p s`. -/
def expectedObj (f : χ → S → ℝ) (x : χ) (p : S → ℝ) : ℝ :=
  ∑ s, f x s * p s

/-- Definitional equation for `expectedObj`. -/
theorem expectedObj_def (f : χ → S → ℝ) (x : χ) (p : S → ℝ) :
    expectedObj f x p = ∑ s, f x s * p s := by rfl

/-- Expected objective expressed as an inner product in `EuclideanSpace ℝ S`. -/
theorem expectedObj_eq_inner (f : χ → S → ℝ) (x : χ) (p : EuclideanSpace ℝ S) :
    expectedObj f x (WithLp.ofLp p) = inner ℝ (WithLp.toLp 2 (f x)) p := by
  simp only [expectedObj_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Optimal value `J*` of the nominal stochastic optimization problem `\eqref{Eq:Stoch_nominal}`. -/
def soOptVal (f : χ → S → ℝ) (X : Set χ) (pStar : S → ℝ) : ℝ :=
  sInf ((fun x ↦ expectedObj f x pStar) '' X)

/-- Definitional equation for `soOptVal`. -/
theorem soOptVal_def (f : χ → S → ℝ) (X : Set χ) (pStar : S → ℝ) :
    soOptVal f X pStar = sInf ((fun x ↦ expectedObj f x pStar) '' X) := by rfl

/-- Worst-case inner expectation `sup_{p ∈ P} E_{s ~ p}[f(x, s)]`. -/
def droInnerVal (f : χ → S → ℝ) (P : Set (S → ℝ)) (x : χ) : ℝ :=
  sSup ((fun p ↦ expectedObj f x p) '' P)

/-- Definitional equation for `droInnerVal`. -/
theorem droInnerVal_def (f : χ → S → ℝ) (P : Set (S → ℝ)) (x : χ) :
    droInnerVal f P x = sSup ((fun p ↦ expectedObj f x p) '' P) := by rfl

/-- Optimal value `\widehat{J}` of the DRO problem `\eqref{Eq:DRON}`. -/
def droOptVal (f : χ → S → ℝ) (X : Set χ) (P : Set (S → ℝ)) : ℝ :=
  sInf ((fun x ↦ droInnerVal f P x) '' X)

/-- Definitional equation for `droOptVal`. -/
theorem droOptVal_def (f : χ → S → ℝ) (X : Set χ) (P : Set (S → ℝ)) :
    droOptVal f X P = sInf ((fun x ↦ droInnerVal f P x) '' X) := by rfl

/-- Uniform bound on `|expectedObj f x p|` for `p ∈ probSimplex S`. -/
theorem abs_expectedObj_le {f : χ → S → ℝ} {x : χ} {p : S → ℝ} {G : ℝ}
    (hf : ∀ s, |f x s| ≤ G) (hp : p ∈ probSimplex S) :
    |expectedObj f x p| ≤ G := by
  rw [expectedObj_def]
  calc |∑ s, f x s * p s|
      ≤ ∑ s, |f x s * p s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, |f x s| * p s :=
        Finset.sum_congr rfl fun s _ ↦ by rw [abs_mul, abs_of_nonneg (hp.1 s)]
    _ ≤ ∑ s, G * p s := Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hf s) (hp.1 s)
    _ = G := by rw [← Finset.mul_sum, hp.2, mul_one]

/-- Boundedness above of the inner DRO objective image over any subset of `probSimplex S`. -/
theorem bddAbove_expectedObj_of_subset {f : χ → S → ℝ} (x : χ) {P : Set (S → ℝ)}
    (hP : P ⊆ probSimplex S) : BddAbove ((fun p ↦ expectedObj f x p) '' P) := by
  by_cases hS : Nonempty S
  · let G : ℝ := Finset.univ.sup' Finset.univ_nonempty fun s ↦ |f x s|
    refine ⟨G, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact abs_le.mp (abs_expectedObj_le (x := x)
      (fun s ↦ Finset.le_sup' (fun t ↦ |f x t|) (Finset.mem_univ s)) (hP hp)) |>.2
  · rw [not_nonempty_iff] at hS
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have h0 := (hP hp).2
    simp [Finset.univ_eq_empty] at h0

/-- If `P` is compact and nonempty, `expectedObj f x` attains its maximum on `P`. -/
theorem exists_isMaxOn_expectedObj {f : χ → S → ℝ} (x : χ) {P : Set (S → ℝ)}
    (hP_comp : IsCompact P) (hP_ne : P.Nonempty) :
    ∃ p ∈ P, IsMaxOn (fun q ↦ expectedObj f x q) P p := by
  have hcont : Continuous fun q : S → ℝ ↦ expectedObj f x q :=
    continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_apply s)
  exact hP_comp.exists_isMaxOn hP_ne hcont.continuousOn

/-- At any maximizer `p ∈ P`, `droInnerVal f P x = expectedObj f x p`. -/
theorem droInnerVal_eq_of_isMaxOn {f : χ → S → ℝ} {x : χ} {P : Set (S → ℝ)}
    (hP : P ⊆ probSimplex S) {p : S → ℝ} (hp : p ∈ P)
    (hmax : IsMaxOn (fun q ↦ expectedObj f x q) P p) :
    droInnerVal f P x = expectedObj f x p := by
  rw [droInnerVal_def]
  exact le_antisymm
    (csSup_le ⟨_, ⟨p, hp, rfl⟩⟩ fun _ ⟨q, hq, hqe⟩ ↦ hqe ▸ hmax hq)
    (le_csSup (bddAbove_expectedObj_of_subset x hP) ⟨p, hp, rfl⟩)

/-- For `p ∈ P ⊆ probSimplex S`, `expectedObj f x p ≤ droInnerVal f P x`. -/
theorem expectedObj_le_droInnerVal {f : χ → S → ℝ} {x : χ} {P : Set (S → ℝ)}
    (hP : P ⊆ probSimplex S) {p : S → ℝ} (hp : p ∈ P) :
    expectedObj f x p ≤ droInnerVal f P x :=
  le_csSup (bddAbove_expectedObj_of_subset x hP) ⟨p, hp, rfl⟩

/-- Monotonicity of `droInnerVal` with respect to ambiguity-set inclusion. -/
theorem droInnerVal_mono {f : χ → S → ℝ} (x : χ) {P₁ P₂ : Set (S → ℝ)}
    (hsub : P₁ ⊆ P₂) (hP₁ : P₁.Nonempty) (hP₂ : P₂ ⊆ probSimplex S) :
    droInnerVal f P₁ x ≤ droInnerVal f P₂ x :=
  csSup_le_csSup (bddAbove_expectedObj_of_subset x hP₂) (hP₁.image _) (Set.image_mono hsub)

/-- Uniform bound on `|droInnerVal f P x|` when `P` is nonempty and `|f x s| ≤ G`. -/
theorem abs_droInnerVal_le {f : χ → S → ℝ} {x : χ} {P : Set (S → ℝ)} {G : ℝ}
    (hP_ne : P.Nonempty) (hP : P ⊆ probSimplex S) (hf : ∀ s, |f x s| ≤ G) :
    |droInnerVal f P x| ≤ G := by
  obtain ⟨p₀, hp₀⟩ := hP_ne
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hlb := (abs_le.mp (abs_expectedObj_le hf (hP hp₀))).1
    exact hlb.trans (expectedObj_le_droInnerVal hP hp₀)
  · exact csSup_le ⟨_, ⟨p₀, hp₀, rfl⟩⟩ fun _ ⟨p, hp, hpe⟩ ↦
      hpe ▸ (abs_le.mp (abs_expectedObj_le hf (hP hp))).2

/-- Uniform bound on `|droOptVal f X P|` when `X` and `P` are nonempty and `|f x s| ≤ G` on `X`. -/
theorem abs_droOptVal_le {f : χ → S → ℝ} {X : Set χ} {P : Set (S → ℝ)} {G : ℝ}
    (hX_ne : X.Nonempty) (hP_ne : P.Nonempty) (hP : P ⊆ probSimplex S)
    (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G) :
    |droOptVal f X P| ≤ G := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  rw [droOptVal_def, abs_le]
  refine ⟨?_, ?_⟩
  · refine le_csInf ⟨_, ⟨x₀, hx₀, rfl⟩⟩ fun _ ⟨x, hx, hxe⟩ ↦ ?_
    rw [← hxe]
    exact (abs_le.mp (abs_droInnerVal_le hP_ne hP (hf x hx))).1
  · have hub := (abs_le.mp (abs_droInnerVal_le hP_ne hP (hf x₀ hx₀))).2
    have hbdd : BddBelow ((fun x ↦ droInnerVal f P x) '' X) :=
      ⟨-G, fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ (abs_le.mp (abs_droInnerVal_le hP_ne hP (hf x hx))).1⟩
    exact (csInf_le hbdd ⟨x₀, hx₀, rfl⟩).trans hub

/-- Boundedness below of `droInnerVal f P '' X` under uniform boundedness of `f` on `X`. -/
theorem bddBelow_droInnerVal_image {f : χ → S → ℝ} {X : Set χ} {P : Set (S → ℝ)} {G : ℝ}
    (hP_ne : P.Nonempty) (hP : P ⊆ probSimplex S) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G) :
    BddBelow ((fun x ↦ droInnerVal f P x) '' X) :=
  ⟨-G, fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ (abs_le.mp (abs_droInnerVal_le hP_ne hP (hf x hx))).1⟩

/-- Boundedness below of `expectedObj f · p '' X` under uniform boundedness of `f` on `X`. -/
theorem bddBelow_expectedObj_image {f : χ → S → ℝ} {X : Set χ} {p : S → ℝ} {G : ℝ}
    (hp : p ∈ probSimplex S) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G) :
    BddBelow ((fun x ↦ expectedObj f x p) '' X) :=
  ⟨-G, fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ (abs_le.mp (abs_expectedObj_le (hf x hx) hp)).1⟩

/-- `soOptVal f X p ≤ droOptVal f X P` whenever `p ∈ P ⊆ probSimplex S` and `f` is bounded on `X`.
-/
theorem soOptVal_le_droOptVal {f : χ → S → ℝ} {X : Set χ} {P : Set (S → ℝ)} {p : S → ℝ} {G : ℝ}
    (hX_ne : X.Nonempty) (hp : p ∈ P) (hP : P ⊆ probSimplex S)
    (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G) :
    soOptVal f X p ≤ droOptVal f X P := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  rw [soOptVal_def, droOptVal_def]
  refine le_csInf ⟨_, ⟨x₀, hx₀, rfl⟩⟩ fun _ ⟨x, hx, hxe⟩ ↦ ?_
  rw [← hxe]
  exact (csInf_le (bddBelow_expectedObj_image (hP hp) hf) ⟨x, hx, rfl⟩).trans
    (expectedObj_le_droInnerVal hP hp)

/-- Full-simplex DRO reduction (`\eqref{Eq:DRO_full}`): maximizing expectation over `probSimplex S`
equals the worst-case scenario value `sup' s, f x s`. -/
theorem droInnerVal_probSimplex_eq_sup' [Nonempty S] (f : χ → S → ℝ) (x : χ) :
    droInnerVal f (probSimplex S) x = Finset.univ.sup' Finset.univ_nonempty (fun s ↦ f x s) := by
  classical
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ f x s)
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ f x s)
  rw [droInnerVal_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (probSimplex_nonempty.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    dsimp only
    rw [expectedObj_def]
    calc ∑ s, f x s * p s
        ≤ ∑ s, M * p s :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun t ↦ f x t) (Finset.mem_univ s)) (hp.1 s)
      _ = M := by rw [← Finset.mul_sum, hp.2, mul_one]
  · refine le_csSup (bddAbove_expectedObj_of_subset x Subset.rfl) ?_
    refine ⟨fun s ↦ if s = s₀ then 1 else 0, single_mem_probSimplex s₀, ?_⟩
    dsimp only
    rw [expectedObj_def, hs₀]
    simp

/-- Outer full-simplex DRO equivalence (`\eqref{Eq:DRO_full}`):
`droOptVal f X (probSimplex S) = sInf ((fun x ↦ sup' s, f x s) '' X)`. -/
theorem droOptVal_probSimplex_eq_sInf_sup' [Nonempty S] (f : χ → S → ℝ) (X : Set χ) :
    droOptVal f X (probSimplex S) =
      sInf ((fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun s ↦ f x s)) '' X) := by
  simp only [droOptVal_def, droInnerVal_probSimplex_eq_sup']

end OptimizationDefs

/-! ### 3. Confidence sequence $\delta_t = 6\delta / (\pi^2 t^2)$ and union bound -/

section UnionBound

/-- Adaptive confidence parameter `\delta_t := 6\delta / (\pi^2 t^2)` (`\label{Lemma:Union_bound}`).
-/
def deltaSeq (δ : ℝ) (t : ℕ) : ℝ :=
  6 * δ / (Real.pi ^ 2 * (t : ℝ) ^ 2)

/-- Definitional equation for `deltaSeq`. -/
theorem deltaSeq_def (δ : ℝ) (t : ℕ) :
    deltaSeq δ t = 6 * δ / (Real.pi ^ 2 * (t : ℝ) ^ 2) := by rfl

/-- Positivity of `deltaSeq δ t` for `0 < δ` and `1 ≤ t`. -/
theorem deltaSeq_pos {δ : ℝ} (hδ : 0 < δ) {t : ℕ} (ht : 1 ≤ t) : 0 < deltaSeq δ t := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  rw [deltaSeq_def]
  positivity

/-- Upper bound `deltaSeq δ t < 1` for `δ < 1` and `1 ≤ t`. -/
theorem deltaSeq_lt_one {δ : ℝ} (hδ1 : δ < 1) {t : ℕ} (ht : 1 ≤ t) : deltaSeq δ t < 1 := by
  have ht_ge : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hden : 9 < Real.pi ^ 2 * (t : ℝ) ^ 2 := by nlinarith
  rw [deltaSeq_def, div_lt_one (by positivity)]
  linarith

/-- `deltaSeq δ t` is decreasing in `t ≥ 1` for `0 ≤ δ`. -/
theorem deltaSeq_anti {δ : ℝ} (hδ : 0 ≤ δ) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    deltaSeq δ t ≤ deltaSeq δ s := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hst_r : (s : ℝ) ≤ t := by exact_mod_cast hst
  rw [deltaSeq_def, deltaSeq_def]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hst_r 2) (by positivity))

/-- Basel summation of `deltaSeq δ` over `ℕ+`: `∑' t : ℕ+, deltaSeq δ t = δ`. -/
theorem tsum_deltaSeq_pnat (δ : ℝ) :
    (∑' t : ℕ+, deltaSeq δ (t : ℕ)) = δ := by
  have hbasel : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) (Real.pi ^ 2 / 6) :=
    hasSum_zeta_two
  have hsucc : HasSum (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
    have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) 1).mpr hbasel
    simpa [h0] using h
  have hbasel_pnat : HasSum (fun t : ℕ+ ↦ (1 : ℝ) / ((t : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    refine (Equiv.pnatEquivNat.symm.hasSum_iff
      (f := fun t : ℕ+ ↦ (1 : ℝ) / ((t : ℕ) : ℝ) ^ 2)).mp ?_
    convert hsucc using 1
    ext n
    simp [Nat.succPNat]
  have hscale := hbasel_pnat.mul_left (6 * δ / Real.pi ^ 2)
  have hfun : (fun t : ℕ+ ↦ 6 * δ / Real.pi ^ 2 * (1 / ((t : ℕ) : ℝ) ^ 2)) =
      fun t : ℕ+ ↦ deltaSeq δ (t : ℕ) := by
    ext t
    rw [deltaSeq_def]
    ring
  rw [hfun] at hscale
  have hrhs : 6 * δ / Real.pi ^ 2 * (Real.pi ^ 2 / 6) = δ := by
    field_simp [Real.pi_ne_zero]
  exact hscale.tsum_eq.trans hrhs

/-- Summability of `fun t : ℕ ↦ if t = 0 then 0 else deltaSeq δ t`. -/
theorem summable_deltaSeq_nat (δ : ℝ) :
    Summable (fun t : ℕ ↦ if t = 0 then 0 else deltaSeq δ t) := by
  have hbasel : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) := hasSum_zeta_two.summable
  have hmul := hbasel.mul_left (6 * δ / Real.pi ^ 2)
  refine hmul.congr_cofinite ?_
  have hfin : {t : ℕ | ¬ (6 * δ / Real.pi ^ 2 * (1 / (t : ℝ) ^ 2) =
      if t = 0 then 0 else deltaSeq δ t)}.Finite := by
    refine (Set.finite_singleton (0 : ℕ)).subset fun t ht ↦ ?_
    by_contra h0
    simp only [Set.mem_singleton_iff] at h0
    simp only [Set.mem_ofPred_eq, h0, ↓reduceIte, deltaSeq_def] at ht
    exact ht (by ring)
  exact Filter.eventually_cofinite.mpr hfin

/-- Basel summation over `ℕ` (with `0` at `t = 0`): `∑' t, (if t = 0 then 0 else deltaSeq δ t) = δ`.
-/
theorem tsum_deltaSeq_nat (δ : ℝ) :
    (∑' t : ℕ, if t = 0 then 0 else deltaSeq δ t) = δ := by
  have hsum := (summable_deltaSeq_nat δ).tsum_eq_zero_add
  simp only [↓reduceIte, zero_add] at hsum
  rw [hsum]
  calc ∑' b : ℕ, (if b + 1 = 0 then 0 else deltaSeq δ (b + 1))
      = ∑' b : ℕ, deltaSeq δ (b + 1) := by simp
    _ = ∑' t : ℕ+, deltaSeq δ (t : ℕ) :=
        (tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ deltaSeq δ n)).symm
    _ = δ := tsum_deltaSeq_pnat δ

/-- Finite partial sum bound: `∑ t ∈ Finset.Icc 1 T, deltaSeq δ t ≤ δ` for `0 ≤ δ`. -/
theorem sum_deltaSeq_Icc_le {δ : ℝ} (hδ : 0 ≤ δ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, deltaSeq δ t ≤ δ := by
  have hnn : ∀ t : ℕ, 0 ≤ (if t = 0 then 0 else deltaSeq δ t) := fun t ↦ by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (by positivity) (by positivity)
  have hle : ∑ t ∈ Finset.Icc 1 T, deltaSeq δ t =
      ∑ t ∈ Finset.Icc 1 T, (if t = 0 then 0 else deltaSeq δ t) :=
    Finset.sum_congr rfl fun t ht ↦ by
      have ht0 : t ≠ 0 := by linarith [(Finset.mem_Icc.mp ht).1]
      simp [ht0]
  rw [hle]
  exact ((summable_deltaSeq_nat δ).sum_le_tsum (Finset.Icc 1 T) fun t _ ↦ hnn t).trans_eq
    (tsum_deltaSeq_nat δ)

/-- **Finite-horizon uniform inclusion guarantee (`\label{Lemma:Union_bound}`)** for any sequence
of ambiguity sets `P t ω ⊆ S → ℝ` initialized at `probSimplex S` with individual measurable
containment probabilities at least `1 - deltaSeq δ t`: `pStar ∈ ⋂ t ≤ T, P t ω` holds with
probability at least `1 - δ`. -/
theorem lemma_union_bound_finite {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ℕ → Ω → Set (S → ℝ)} {pStar : S → ℝ}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (T : ℕ)
    (hP0 : ∀ ω, P 0 ω = probSimplex S) (hp0 : pStar ∈ probSimplex S)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, NullMeasurableSet {ω | pStar ∈ P t ω} μ)
    (hPt : ∀ t ∈ Finset.Icc 1 T, 1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ P t ω}) :
    1 - δ ≤ μ.real {ω | ∀ t ≤ T, pStar ∈ P t ω} := by
  let G : Set Ω := {ω | ∀ t ≤ T, pStar ∈ P t ω}
  let B : Set Ω := ⋃ t ∈ Finset.Icc 1 T, {ω | pStar ∈ P t ω}ᶜ
  have hsub : Gᶜ ⊆ B := fun ω hω ↦ by
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨t, htT, hnot⟩ := hω
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hnot (hP0 ω ▸ hp0)
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ht0, htT⟩) hnot
  have hcompl_le : ∀ t ∈ Finset.Icc 1 T, μ.real {ω | pStar ∈ P t ω}ᶜ ≤ deltaSeq δ t := by
    intro t ht
    rw [measureReal_compl₀ (hmeas t ht), probReal_univ]
    linarith [hPt t ht]
  have hB : μ.real B ≤ δ := by
    calc μ.real B
        ≤ ∑ t ∈ Finset.Icc 1 T, μ.real {ω | pStar ∈ P t ω}ᶜ :=
          measureReal_biUnion_finset_le (Finset.Icc 1 T) _
      _ ≤ ∑ t ∈ Finset.Icc 1 T, deltaSeq δ t :=
          Finset.sum_le_sum fun t ht ↦ hcompl_le t ht
      _ ≤ δ := sum_deltaSeq_Icc_le hδ0 T
  have huniv : (1 : ℝ) ≤ μ.real G + μ.real Gᶜ := by
    rw [← probReal_univ (μ := μ), ← Set.union_compl_self G]
    exact measureReal_union_le G Gᶜ
  linarith [(measureReal_mono hsub (measure_ne_top μ B)).trans hB]

/-- **Infinite-horizon uniform inclusion guarantee (`\label{Lemma:Union_bound}` as `T → ∞`)**:
if `P 0 ω = probSimplex S`, `pStar ∈ probSimplex S`, and for every `t ≥ 1` the event
`{ω | pStar ∈ P t ω}` is null-measurable with probability at least `1 - deltaSeq δ t`, then
`pStar ∈ ⋂ t : ℕ, P t ω` holds with probability at least `1 - δ`. -/
theorem lemma_union_bound_infinite {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ℕ → Ω → Set (S → ℝ)} {pStar : S → ℝ}
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hP0 : ∀ ω, P 0 ω = probSimplex S) (hp0 : pStar ∈ probSimplex S)
    (hmeas : ∀ t : ℕ, 1 ≤ t → NullMeasurableSet {ω | pStar ∈ P t ω} μ)
    (hPt : ∀ t : ℕ, 1 ≤ t → 1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ P t ω}) :
    1 - δ ≤ μ.real {ω | ∀ t : ℕ, pStar ∈ P t ω} := by
  let G : Set Ω := {ω | ∀ t : ℕ, pStar ∈ P t ω}
  let C : ℕ → Set Ω := fun t ↦ if t = 0 then ∅ else {ω | pStar ∈ P t ω}ᶜ
  let B : Set Ω := ⋃ t : ℕ, C t
  have hsub : Gᶜ ⊆ B := fun ω hω ↦ by
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨t, hnot⟩ := hω
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hnot (hP0 ω ▸ hp0)
    exact Set.mem_iUnion.mpr ⟨t, by simpa [C, ht0] using hnot⟩
  have hC_le : ∀ t : ℕ, μ (C t) ≤ ENNReal.ofReal (if t = 0 then 0 else deltaSeq δ t) := by
    intro t
    by_cases ht0 : t = 0
    · simp [C, ht0]
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      simp only [C, ht0, ↓reduceIte]
      have hcr : μ.real {ω | pStar ∈ P t ω}ᶜ ≤ deltaSeq δ t := by
        rw [measureReal_compl₀ (hmeas t ht1), probReal_univ]
        linarith [hPt t ht1]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | pStar ∈ P t ω}ᶜ)]
      exact ENNReal.ofReal_le_ofReal hcr
  have hB_enn : μ B ≤ ENNReal.ofReal δ := by
    calc μ B
        ≤ ∑' t : ℕ, μ (C t) := measure_iUnion_le C
      _ ≤ ∑' t : ℕ, ENNReal.ofReal (if t = 0 then 0 else deltaSeq δ t) :=
          tsum_le_tsum hC_le
      _ = ENNReal.ofReal (∑' t : ℕ, if t = 0 then 0 else deltaSeq δ t) := by
          refine (ENNReal.ofReal_tsum_of_nonneg (fun t ↦ ?_) (summable_deltaSeq_nat δ)).symm
          split_ifs
          · exact le_rfl
          · exact div_nonneg (mul_nonneg (by norm_num) hδ0) (by positivity)
      _ = ENNReal.ofReal δ := by rw [tsum_deltaSeq_nat δ]
  have hB : μ.real B ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ0 hB_enn
  have huniv : (1 : ℝ) ≤ μ.real G + μ.real Gᶜ := by
    rw [← probReal_univ (μ := μ), ← Set.union_compl_self G]
    exact measureReal_union_le G Gᶜ
  linarith [(measureReal_mono hsub (measure_ne_top μ B)).trans hB]

/-- **Borel–Cantelli Lemma (`\label{lem:bclemma}`)**: if `∑' t, μ (E t) ≠ ⊤`, then almost surely
only finitely many events `E t` occur. -/
theorem lemma_borel_cantelli {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} (hsum : ∑' t, μ (E t) ≠ ⊤) :
    μ (limsup E atTop) = 0 ∧ ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, ω ∉ E t :=
  ⟨measure_limsup_atTop_eq_zero hsum, ae_eventually_notMem hsum⟩

end UnionBound

end Papers.arxiv_2304_05377

end
