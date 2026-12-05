module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long He, Ho-Yin Mak, "Prescriptive PCA:
   Dimensionality Reduction for Two-stage Stochastic Optimization", arXiv:2306.02223 (v1),
   https://arxiv.org/abs/2306.02223, DOI: https://doi.org/10.1145/3580305.3599474. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Two-Stage Recourse Linear Programming, Projections, and Subadditive Error Bounds

Formalization of the two-stage stochastic linear programming recourse framework, subspace
projections, and mean-invariant subadditive approximation bounds from Sections 2.1–2.2 of He and
Mak (`arXiv:2306.02223v1`):

1. Two-stage recourse LP (`recoursePrimalObj`, `recoursePrimalFeasible`, `IsCompleteRecourse`,
   `dualPolyhedron`, `recourseDualObj`, `recourseValue`, `firstStageObj`) and strong LP duality.
2. Compactness of the dual polyhedron (`isClosed_dualPolyhedron`, `isBounded_dualPolyhedron`,
   `isCompact_dualPolyhedron`) and triviality of its nonnegative recession cone under complete
   recourse (`eq_zero_of_transpose_mulVec_eq_zero_of_nonneg`).
3. Global Lipschitz continuity (`exists_lipschitzWith_recourseValue`), continuity, measurability,
   and Bochner integrability (`integrable_recourseValue`, `integrable_recourseValue_of_memLp`).
4. Subspace-projected recourse (`projVec`, `projectedDualPolyhedron`,
   `recourseValue_projVec_eq_sSup`) and orthogonality collapse
   (`recourseValue_projVec_eq_zero_of_orth`, `recourseValue_projVec_eq_zero_of_orth_projected`).
5. Subadditivity (`recourseValue_add_le`, `recourseValue_subadditive`), mean-invariant expected
   error bound (`abs_integral_recourseValue_sub_le`), and invariance under first-stage shifts
   (`abs_firstStageObj_sub_le`).

## Main declarations

- `recoursePrimalObj`, `recoursePrimalFeasible`, `IsCompleteRecourse`, `dualPolyhedron`,
  `recourseDualObj`, `recourseValue`, `firstStageObj`, `bddAbove_recourseDualObj_image`,
  `bddBelow_recoursePrimalObj_image`, `recourseDualObj_le_recourseValue`,
  `recourseValue_le_recoursePrimalObj`, `recourseValue_eq_sInf_primal`,
  `exists_primal_dual_optimal_recourse`, `recourseValue_zero`.
- `eq_zero_of_transpose_mulVec_eq_zero_of_nonneg`, `convex_dualPolyhedron`,
  `isClosed_dualPolyhedron`, `exists_norm_le_of_mem_dualPolyhedron`,
  `isBounded_dualPolyhedron`, `isCompact_dualPolyhedron`.
- `exists_lipschitzWith_recourseValue`, `continuous_recourseValue`, `measurable_recourseValue`,
  `integrable_recourseValue`, `integrable_recourseValue_of_memLp`.
- `projVec`, `projectedDualPolyhedron`, `recourseValue_projVec_eq_sSup`,
  `forall_mem_dualPolyhedron_transpose_mulVec_eq_zero_iff`, `recourseValue_projVec_eq_zero_of_orth`,
  `recourseValue_projVec_eq_zero_of_orth_projected`.
- `recourseValue_add_le`, `recourseValue_subadditive`, `abs_integral_recourseValue_sub_le`,
  `abs_firstStageObj_sub_le`.

## Source correspondence

Formalizes Sections 2.1–2.2 of `main.tex` (`arXiv:2306.02223v1`):
- `\eqref{eq:1st_stage}`, `\eqref{eq:2nd_stage}`, `\eqref{eq:2nd_stage_dual}`: `firstStageObj`,
  `recoursePrimalObj`, `recoursePrimalFeasible`, `IsCompleteRecourse`, `dualPolyhedron`,
  `recourseDualObj`, `recourseValue`, `recourseValue_eq_sInf_primal`,
  `exists_primal_dual_optimal_recourse`.
- Section 2.1 & `\eqref{eq:2nd_stage_proj}`: `projVec`, `projectedDualPolyhedron`,
  `recourseValue_projVec_eq_sSup`, `recourseValue_projVec_eq_zero_of_orth`,
  `recourseValue_projVec_eq_zero_of_orth_projected`.
- Section 2.2, `\label{prop:subadditive}`: `recourseValue_add_le`, `recourseValue_subadditive`.
- Section 2.2, `\label{prop:bound_error}`, `\eqref{eq:bound_error}`:
  `abs_integral_recourseValue_sub_le`, `abs_firstStageObj_sub_le`.
-/

@[expose] public section

open scoped Matrix NNReal
open MeasureTheory

namespace Papers.arxiv_2306_02223

/-! ### 1. Two-stage recourse linear program and strong duality -/

section RecourseLP

/-- Second-stage primal recourse objective `b ⬝ᵥ y`. -/
def recoursePrimalObj {m : Type*} [Fintype m] (b : m → ℝ) (y : m → ℝ) : ℝ := b ⬝ᵥ y

lemma recoursePrimalObj_def {m : Type*} [Fintype m] (b : m → ℝ) (y : m → ℝ) :
    recoursePrimalObj b y = b ⬝ᵥ y := rfl

@[simp, grind =] lemma recoursePrimalObj_apply {m : Type*} [Fintype m] (b : m → ℝ) (y : m → ℝ) :
    recoursePrimalObj b y = b ⬝ᵥ y := rfl

/-- Second-stage primal recourse feasible set `{y | A *ᵥ y ≥ z}`. -/
def recoursePrimalFeasible {m n : Type*} [Fintype m] (A : Matrix n m ℝ)
    (z : EuclideanSpace ℝ n) : Set (m → ℝ) :=
  {y | LinearProgramming.IsUnrestrictedIneqPrimalFeasible A z.ofLp y}

lemma recoursePrimalFeasible_def {m n : Type*} [Fintype m] (A : Matrix n m ℝ)
    (z : EuclideanSpace ℝ n) :
    recoursePrimalFeasible A z =
      {y | LinearProgramming.IsUnrestrictedIneqPrimalFeasible A z.ofLp y} := rfl

@[simp, grind =] lemma mem_recoursePrimalFeasible_iff {m n : Type*} [Fintype m]
    {A : Matrix n m ℝ} {z : EuclideanSpace ℝ n} {y : m → ℝ} :
    y ∈ recoursePrimalFeasible A z ↔
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible A z.ofLp y := .rfl

/-- Complete recourse property: the second-stage primal LP is feasible for every `z`. -/
def IsCompleteRecourse {m n : Type*} [Fintype m] (A : Matrix n m ℝ) : Prop :=
  ∀ z : EuclideanSpace ℝ n, (recoursePrimalFeasible A z).Nonempty

lemma isCompleteRecourse_def {m n : Type*} [Fintype m] (A : Matrix n m ℝ) :
    IsCompleteRecourse A = ∀ z : EuclideanSpace ℝ n, (recoursePrimalFeasible A z).Nonempty := rfl

@[simp, grind =] lemma isCompleteRecourse_iff {m n : Type*} [Fintype m] {A : Matrix n m ℝ} :
    IsCompleteRecourse A ↔ ∀ z : EuclideanSpace ℝ n, (recoursePrimalFeasible A z).Nonempty := .rfl

/-- Second-stage dual feasible polyhedron `{w ≥ 0 | Aᵀ *ᵥ w = b}`. -/
def dualPolyhedron {m n : Type*} [Fintype n] (A : Matrix n m ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {w | LinearProgramming.IsUnrestrictedIneqDualFeasible A b w}

lemma dualPolyhedron_def {m n : Type*} [Fintype n] (A : Matrix n m ℝ) (b : m → ℝ) :
    dualPolyhedron A b = {w | LinearProgramming.IsUnrestrictedIneqDualFeasible A b w} := rfl

@[simp, grind =] lemma mem_dualPolyhedron_iff {m n : Type*} [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {w : n → ℝ} :
    w ∈ dualPolyhedron A b ↔ LinearProgramming.IsUnrestrictedIneqDualFeasible A b w := .rfl

/-- Second-stage dual recourse objective `w ⬝ᵥ z`. -/
def recourseDualObj {n : Type*} [Fintype n] (z : EuclideanSpace ℝ n) (w : n → ℝ) : ℝ :=
  w ⬝ᵥ z.ofLp

lemma recourseDualObj_def {n : Type*} [Fintype n] (z : EuclideanSpace ℝ n) (w : n → ℝ) :
    recourseDualObj z w = w ⬝ᵥ z.ofLp := rfl

@[simp, grind =] lemma recourseDualObj_apply {n : Type*} [Fintype n]
    (z : EuclideanSpace ℝ n) (w : n → ℝ) :
    recourseDualObj z w = w ⬝ᵥ z.ofLp := rfl

/-- Optimal second-stage recourse value function `h(z) = sup_{w ∈ P} w ⬝ᵥ z`. -/
noncomputable def recourseValue {m n : Type*} [Fintype n] (A : Matrix n m ℝ) (b : m → ℝ)
    (z : EuclideanSpace ℝ n) : ℝ :=
  sSup ((recourseDualObj z) '' dualPolyhedron A b)

lemma recourseValue_def {m n : Type*} [Fintype n] (A : Matrix n m ℝ) (b : m → ℝ)
    (z : EuclideanSpace ℝ n) :
    recourseValue A b z = sSup ((recourseDualObj z) '' dualPolyhedron A b) := rfl

@[simp, grind =] lemma recourseValue_apply {m n : Type*} [Fintype n] (A : Matrix n m ℝ)
    (b : m → ℝ) (z : EuclideanSpace ℝ n) :
    recourseValue A b z = sSup ((recourseDualObj z) '' dualPolyhedron A b) := rfl

/-- Primal feasibility at `z` implies the dual objective image is bounded above. -/
theorem bddAbove_recourseDualObj_image {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {z : EuclideanSpace ℝ n}
    (hp : (recoursePrimalFeasible A z).Nonempty) :
    BddAbove ((recourseDualObj z) '' dualPolyhedron A b) := by
  obtain ⟨y, hy⟩ := hp
  refine ⟨recoursePrimalObj b y, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [recourseDualObj_apply, dotProduct_comm, recoursePrimalObj_apply]
  exact LinearProgramming.unrestrictedIneq_weak_duality hy hw

/-- Dual feasibility implies the primal objective image is bounded below. -/
theorem bddBelow_recoursePrimalObj_image {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {z : EuclideanSpace ℝ n}
    (hd : (dualPolyhedron A b).Nonempty) :
    BddBelow ((recoursePrimalObj b) '' recoursePrimalFeasible A z) := by
  obtain ⟨w, hw⟩ := hd
  refine ⟨recourseDualObj z w, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [recourseDualObj_apply, dotProduct_comm, recoursePrimalObj_apply]
  exact LinearProgramming.unrestrictedIneq_weak_duality hy hw

/-- Every dual feasible vector lower-bounds `recourseValue A b z` under complete recourse. -/
theorem recourseDualObj_le_recourseValue {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {z : EuclideanSpace ℝ n} {w : n → ℝ}
    (hcr : IsCompleteRecourse A) (hw : w ∈ dualPolyhedron A b) :
    recourseDualObj z w ≤ recourseValue A b z :=
  le_csSup (bddAbove_recourseDualObj_image (hcr z)) ⟨w, hw, rfl⟩

/-- Weak duality upper bound on `recourseValue A b z` from any primal feasible solution. -/
theorem recourseValue_le_recoursePrimalObj {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {z : EuclideanSpace ℝ n} {y : m → ℝ}
    (hd : (dualPolyhedron A b).Nonempty) (hy : y ∈ recoursePrimalFeasible A z) :
    recourseValue A b z ≤ recoursePrimalObj b y := by
  refine csSup_le (hd.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [recourseDualObj_apply, dotProduct_comm, recoursePrimalObj_apply]
  exact LinearProgramming.unrestrictedIneq_weak_duality hy hw

/-- Strong duality for the second-stage recourse LP under complete recourse and dual
feasibility. -/
theorem recourseValue_eq_sInf_primal {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (z : EuclideanSpace ℝ n) :
    recourseValue A b z = sInf ((recoursePrimalObj b) '' recoursePrimalFeasible A z) := by
  have hsd :=
    LinearProgramming.sInf_unrestrictedIneqPrimalObj_eq_sSup_unrestrictedIneqDualObj_of_feasible
      (hcr z) hd
  have himg : (z.ofLp ⬝ᵥ ·) '' dualPolyhedron A b = (recourseDualObj z) '' dualPolyhedron A b :=
    Set.image_congr fun w _ ↦ dotProduct_comm z.ofLp w
  rw [recourseValue_apply, ← himg]
  exact hsd.symm

/-- Simultaneous primal and dual attainment for the second-stage recourse LP. -/
theorem exists_primal_dual_optimal_recourse {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (z : EuclideanSpace ℝ n) :
    ∃ y w, y ∈ recoursePrimalFeasible A z ∧ w ∈ dualPolyhedron A b ∧
      recoursePrimalObj b y = recourseValue A b z ∧
      recourseDualObj z w = recourseValue A b z := by
  obtain ⟨y, w, hy, hw, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
      (hcr z) hd
  have hw_sup : z.ofLp ⬝ᵥ w = recourseValue A b z := by
    have himg : (z.ofLp ⬝ᵥ ·) '' dualPolyhedron A b =
        (recourseDualObj z) '' dualPolyhedron A b :=
      Set.image_congr fun w' _ ↦ dotProduct_comm z.ofLp w'
    rw [recourseValue_apply, ← himg]
    exact hw.dotProduct_eq_sSup
  refine ⟨y, w, hy.isUnrestrictedIneqPrimalFeasible, hw.isUnrestrictedIneqDualFeasible, ?_, ?_⟩
  · rw [recoursePrimalObj_apply, hEq, hw_sup]
  · rw [recourseDualObj_apply, dotProduct_comm, hw_sup]

/-- When `dualPolyhedron A b` is nonempty, `recourseValue A b 0 = 0`. -/
theorem recourseValue_zero {m n : Type*} [Fintype n] {A : Matrix n m ℝ} {b : m → ℝ}
    (hd : (dualPolyhedron A b).Nonempty) :
    recourseValue A b 0 = 0 := by
  have himg : (recourseDualObj (0 : EuclideanSpace ℝ n)) '' dualPolyhedron A b = {0} := by
    ext r
    simp only [Set.mem_image, recourseDualObj_apply, WithLp.ofLp_zero, dotProduct_zero,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ let ⟨w, hw⟩ := hd; ⟨w, hw, hr.symm⟩⟩
  rw [recourseValue_apply, himg, csSup_singleton]

/-- Two-stage stochastic programming objective `c ⬝ᵥ x + E[h(z - Dᵀ x)]`. -/
noncomputable def firstStageObj {d m n : Type*} [Fintype d] [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (c : d → ℝ) (D : Matrix d n ℝ)
    (μ : Measure (EuclideanSpace ℝ n)) (x : d → ℝ) : ℝ :=
  c ⬝ᵥ x + ∫ z, recourseValue A b (z - WithLp.toLp 2 (Dᵀ *ᵥ x)) ∂μ

lemma firstStageObj_def {d m n : Type*} [Fintype d] [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (c : d → ℝ) (D : Matrix d n ℝ)
    (μ : Measure (EuclideanSpace ℝ n)) (x : d → ℝ) :
    firstStageObj A b c D μ x =
      c ⬝ᵥ x + ∫ z, recourseValue A b (z - WithLp.toLp 2 (Dᵀ *ᵥ x)) ∂μ := rfl

@[simp, grind =] lemma firstStageObj_apply {d m n : Type*} [Fintype d] [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (c : d → ℝ) (D : Matrix d n ℝ)
    (μ : Measure (EuclideanSpace ℝ n)) (x : d → ℝ) :
    firstStageObj A b c D μ x =
      c ⬝ᵥ x + ∫ z, recourseValue A b (z - WithLp.toLp 2 (Dᵀ *ᵥ x)) ∂μ := rfl

end RecourseLP

/-! ### 2. Compactness of the dual polyhedron and recession kernel -/

section DualCompactness

/-- Under complete recourse, the nonnegative recession cone `{u ≥ 0 | Aᵀ *ᵥ u = 0}` is trivial. -/
theorem eq_zero_of_transpose_mulVec_eq_zero_of_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} (hcr : IsCompleteRecourse A) {u : n → ℝ}
    (hu : Aᵀ *ᵥ u = 0) (hu0 : ∀ i, 0 ≤ u i) : u = 0 := by
  classical
  ext i
  obtain ⟨y, hy⟩ := hcr (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  have hle : (Pi.single i (1 : ℝ) : n → ℝ) ⬝ᵥ u ≤ (A *ᵥ y) ⬝ᵥ u :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hy.le_mulVec k) (hu0 k)
  have h1 : (Pi.single i (1 : ℝ) : n → ℝ) ⬝ᵥ u = u i := by simp [dotProduct, Pi.single_apply]
  have h2 : (A *ᵥ y) ⬝ᵥ u = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu, zero_dotProduct]
  rw [h1, h2] at hle
  exact le_antisymm hle (hu0 i)

/-- The dual feasible polyhedron `dualPolyhedron A b` is convex. -/
theorem convex_dualPolyhedron {m n : Type*} [Fintype n] (A : Matrix n m ℝ) (b : m → ℝ) :
    Convex ℝ (dualPolyhedron A b) := by
  intro w₁ hw₁ w₂ hw₂ a b_c ha hb hab
  rw [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff] at hw₁ hw₂ ⊢
  refine ⟨?_, fun i ↦ add_nonneg (mul_nonneg ha (hw₁.2 i)) (mul_nonneg hb (hw₂.2 i))⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hw₁.1, hw₂.1,
    ← add_smul, hab, one_smul]

/-- The dual feasible polyhedron `dualPolyhedron A b` is closed in `n → ℝ`. -/
theorem isClosed_dualPolyhedron {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) : IsClosed (dualPolyhedron A b) := by
  have heq : dualPolyhedron A b =
      {w : n → ℝ | Aᵀ *ᵥ w = b} ∩ ⋂ i : n, {w : n → ℝ | 0 ≤ w i} := by
    ext w
    simp [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff]
  rw [heq]
  have hcont : Continuous (fun w : n → ℝ ↦ Aᵀ *ᵥ w) := by
    refine continuous_pi fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact (isClosed_eq hcont continuous_const).inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))

/-- Under complete recourse, `dualPolyhedron A b` is uniformly norm-bounded in `n → ℝ`. -/
theorem exists_norm_le_of_mem_dualPolyhedron {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} (hcr : IsCompleteRecourse A) (b : m → ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ dualPolyhedron A b, ‖w‖ ≤ R := by
  classical
  choose y hy using fun i : n ↦ hcr (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  refine ⟨∑ i : n, |b ⬝ᵥ y i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _, fun w hw ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)]
  intro i
  have hle : (Pi.single i (1 : ℝ) : n → ℝ) ⬝ᵥ w ≤ (A *ᵥ y i) ⬝ᵥ w :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ((hy i).le_mulVec k) (hw.nonneg k)
  have h1 : (Pi.single i (1 : ℝ) : n → ℝ) ⬝ᵥ w = w i := by simp [dotProduct, Pi.single_apply]
  have h2 : (A *ᵥ y i) ⬝ᵥ w = b ⬝ᵥ y i := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hw.transpose_mulVec_eq]
  rw [h1, h2] at hle
  rw [Real.norm_eq_abs, abs_of_nonneg (hw.nonneg i)]
  exact hle.trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (b ⬝ᵥ y k)) (Finset.mem_univ i)))

/-- Under complete recourse, `dualPolyhedron A b` is bounded in `n → ℝ`. -/
theorem isBounded_dualPolyhedron {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} (hcr : IsCompleteRecourse A) (b : m → ℝ) :
    Bornology.IsBounded (dualPolyhedron A b) := by
  obtain ⟨R, _, hR⟩ := exists_norm_le_of_mem_dualPolyhedron hcr b
  exact isBounded_iff_forall_norm_le.mpr ⟨R, hR⟩

/-- Under complete recourse, `dualPolyhedron A b` is compact in `n → ℝ`. -/
theorem isCompact_dualPolyhedron {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} (hcr : IsCompleteRecourse A) (b : m → ℝ) :
    IsCompact (dualPolyhedron A b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_dualPolyhedron A b)
    (isBounded_dualPolyhedron hcr b)

end DualCompactness

/-! ### 3. Lipschitz continuity, measurability, and integrability -/

section Regularity

/-- Under complete recourse and dual feasibility, `recourseValue A b` is globally Lipschitz. -/
theorem exists_lipschitzWith_recourseValue {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty) :
    ∃ K : ℝ≥0, LipschitzWith K (recourseValue A b) := by
  obtain ⟨R, hR0, hR⟩ := exists_norm_le_of_mem_dualPolyhedron hcr b
  let K : ℝ≥0 := ⟨(Fintype.card n : ℝ) * R, by positivity⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  have hstep : ∀ u v : EuclideanSpace ℝ n,
      recourseValue A b u - recourseValue A b v ≤ (K : ℝ) * dist u v := by
    intro u v
    rw [sub_le_iff_le_add']
    refine csSup_le (hd.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw_norm : ∀ i : n, |w i| ≤ R := fun i ↦ by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm w i).trans (hR w hw)
    have hdiff_bound : w ⬝ᵥ (u - v).ofLp ≤ (K : ℝ) * dist u v := by
      calc
        w ⬝ᵥ (u - v).ofLp = ∑ i : n, w i * (u - v).ofLp i := rfl
        _ ≤ ∑ i : n, |w i * (u - v).ofLp i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
        _ = ∑ i : n, |w i| * |(u - v).ofLp i| := by simp_rw [abs_mul]
        _ ≤ ∑ _i : n, R * ‖u - v‖ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hw_norm i) (PiLp.norm_apply_le (u - v) i) (abs_nonneg _) hR0
        _ = (Fintype.card n : ℝ) * (R * ‖u - v‖) := by simp
        _ = (K : ℝ) * dist u v := by
          change (Fintype.card n : ℝ) * (R * ‖u - v‖) = ((Fintype.card n : ℝ) * R) * dist u v
          rw [dist_eq_norm, mul_assoc]
    have hsplit : recourseDualObj u w = recourseDualObj v w + w ⬝ᵥ (u - v).ofLp := by
      simp [recourseDualObj_apply, dotProduct, mul_sub, Finset.sum_sub_distrib]
    linarith [recourseDualObj_le_recourseValue (z := v) hcr hw]
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, hstep z₁ z₂⟩
  have hsym := hstep z₂ z₁
  rw [dist_comm] at hsym
  linarith

/-- Under complete recourse and dual feasibility, `recourseValue A b` is continuous. -/
theorem continuous_recourseValue {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty) :
    Continuous (recourseValue A b) :=
  let ⟨_, hLip⟩ := exists_lipschitzWith_recourseValue hcr hd
  hLip.continuous

/-- Under complete recourse and dual feasibility, `recourseValue A b` is Borel measurable. -/
theorem measurable_recourseValue {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty) :
    Measurable (recourseValue A b) :=
  (continuous_recourseValue hcr hd).measurable

/-- Under complete recourse and dual feasibility, `recourseValue A b ∘ Z` is Bochner integrable
whenever `Z` is Bochner integrable. -/
theorem integrable_recourseValue {m n Ω : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    {Z : Ω → EuclideanSpace ℝ n} (hZ : Integrable Z μ) :
    Integrable (fun ω ↦ recourseValue A b (Z ω)) μ := by
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_recourseValue hcr hd
  refine Integrable.mono' (hZ.norm.const_mul (K : ℝ))
    ((continuous_recourseValue hcr hd).comp_aestronglyMeasurable hZ.aestronglyMeasurable) ?_
  filter_upwards with ω
  have hdist := hLip.dist_le_mul (Z ω) 0
  rw [recourseValue_zero hd, Real.dist_eq, sub_zero, dist_zero_right] at hdist
  simpa [Real.norm_eq_abs] using hdist

/-- Under complete recourse and dual feasibility, `recourseValue A b ∘ Z` is Bochner integrable
whenever `Z` belongs to `L¹(μ)`. -/
theorem integrable_recourseValue_of_memLp {m n Ω : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    {Z : Ω → EuclideanSpace ℝ n} (hZ : MemLp Z 1 μ) :
    Integrable (fun ω ↦ recourseValue A b (Z ω)) μ :=
  integrable_recourseValue hcr hd (memLp_one_iff_integrable.mp hZ)

end Regularity

/-! ### 4. Projected recourse and orthogonality collapse -/

section ProjectedRecourse

/-- Subspace projection `(V * Vᵀ).toEuclideanLin z` on `EuclideanSpace ℝ n`. -/
noncomputable def projVec {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (V : Matrix n k ℝ) (z : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  (V * Vᵀ).toEuclideanLin z

lemma projVec_def {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (V : Matrix n k ℝ) (z : EuclideanSpace ℝ n) :
    projVec V z = (V * Vᵀ).toEuclideanLin z := rfl

@[simp, grind =] lemma ofLp_projVec {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (V : Matrix n k ℝ) (z : EuclideanSpace ℝ n) :
    (projVec V z).ofLp = (V * Vᵀ) *ᵥ z.ofLp := rfl

/-- Projected dual polyhedron `{(V * Vᵀ) *ᵥ w | w ∈ dualPolyhedron A b}`. -/
def projectedDualPolyhedron {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n m ℝ) (b : m → ℝ) (V : Matrix n k ℝ) : Set (n → ℝ) :=
  (fun w ↦ (V * Vᵀ) *ᵥ w) '' dualPolyhedron A b

lemma projectedDualPolyhedron_def {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n m ℝ) (b : m → ℝ) (V : Matrix n k ℝ) :
    projectedDualPolyhedron A b V = (fun w ↦ (V * Vᵀ) *ᵥ w) '' dualPolyhedron A b := rfl

@[simp, grind =] lemma mem_projectedDualPolyhedron_iff {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n m ℝ} {b : m → ℝ} {V : Matrix n k ℝ} {w_hat : n → ℝ} :
    w_hat ∈ projectedDualPolyhedron A b V ↔
      ∃ w ∈ dualPolyhedron A b, (V * Vᵀ) *ᵥ w = w_hat := .rfl

/-- Evaluating `recourseValue A b` at `projVec V z` equals the supremum of `recourseDualObj z`
over `projectedDualPolyhedron A b V`. -/
theorem recourseValue_projVec_eq_sSup {m n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n m ℝ) (b : m → ℝ) (V : Matrix n k ℝ) (z : EuclideanSpace ℝ n) :
    recourseValue A b (projVec V z) =
      sSup ((recourseDualObj z) '' projectedDualPolyhedron A b V) := by
  rw [recourseValue_apply, projectedDualPolyhedron_def, Set.image_image]
  congr 1
  refine Set.image_congr fun w _ ↦ ?_
  rw [recourseDualObj_apply, recourseDualObj_apply, ofLp_projVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- When `Vᵀ * V = 1`, orthogonality of `V` to `dualPolyhedron A b` is equivalent to
orthogonality of `V` to `projectedDualPolyhedron A b V`. -/
theorem forall_mem_dualPolyhedron_transpose_mulVec_eq_zero_iff {m n k : Type*}
    [Fintype n] [DecidableEq k] [Fintype k] {A : Matrix n m ℝ} {b : m → ℝ} {V : Matrix n k ℝ}
    (hV : Vᵀ * V = 1) :
    (∀ w ∈ dualPolyhedron A b, Vᵀ *ᵥ w = 0) ↔
      (∀ w_hat ∈ projectedDualPolyhedron A b V, Vᵀ *ᵥ w_hat = 0) := by
  refine ⟨?_, ?_⟩
  · rintro horth _ ⟨w, hw, rfl⟩
    dsimp only
    rw [← Matrix.mulVec_mulVec, horth w hw, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · intro horth w hw
    have h0 := horth _ ⟨w, hw, rfl⟩
    dsimp only at h0
    rwa [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec] at h0

/-- If `dualPolyhedron A b` is nonempty and orthogonal to `V`, then `projectedDualPolyhedron A b V`
collapses to `{0}` and `recourseValue A b (projVec V z) = 0` for all `z`. -/
theorem recourseValue_projVec_eq_zero_of_orth {m n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k]
    {A : Matrix n m ℝ} {b : m → ℝ} {V : Matrix n k ℝ}
    (hd : (dualPolyhedron A b).Nonempty)
    (horth : ∀ w ∈ dualPolyhedron A b, Vᵀ *ᵥ w = 0) :
    projectedDualPolyhedron A b V = {0} ∧
      ∀ z : EuclideanSpace ℝ n, recourseValue A b (projVec V z) = 0 := by
  have hP : projectedDualPolyhedron A b V = {0} := by
    ext w_hat
    simp only [mem_projectedDualPolyhedron_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h0 ↦ ?_⟩
    · rintro ⟨w, hw, rfl⟩
      rw [← Matrix.mulVec_mulVec, horth w hw, Matrix.mulVec_zero]
    · obtain ⟨w₀, hw₀⟩ := hd
      refine ⟨w₀, hw₀, ?_⟩
      rw [← Matrix.mulVec_mulVec, horth w₀ hw₀, Matrix.mulVec_zero, h0]
  refine ⟨hP, fun z ↦ ?_⟩
  rw [recourseValue_projVec_eq_sSup, hP]
  simp [recourseDualObj_apply]

/-- When `dualPolyhedron A b` is nonempty, orthogonality of `projectedDualPolyhedron A b V` to
the columns of `V` implies `projectedDualPolyhedron A b V = {0}` and
`recourseValue A b (projVec V z) = 0` for all `z`. -/
theorem recourseValue_projVec_eq_zero_of_orth_projected {m n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k]
    {A : Matrix n m ℝ} {b : m → ℝ} {V : Matrix n k ℝ}
    (hd : (dualPolyhedron A b).Nonempty)
    (horth : ∀ w_hat ∈ projectedDualPolyhedron A b V, Vᵀ *ᵥ w_hat = 0) :
    projectedDualPolyhedron A b V = {0} ∧
      ∀ z : EuclideanSpace ℝ n, recourseValue A b (projVec V z) = 0 := by
  have hzero : ∀ w_hat ∈ projectedDualPolyhedron A b V, w_hat = 0 := by
    rintro _ ⟨w, hw, rfl⟩
    have h0 : Vᵀ *ᵥ ((V * Vᵀ) *ᵥ w) = 0 := horth _ ⟨w, hw, rfl⟩
    have hsq : ((V * Vᵀ) *ᵥ w) ⬝ᵥ ((V * Vᵀ) *ᵥ w) = 0 := by
      calc
        ((V * Vᵀ) *ᵥ w) ⬝ᵥ ((V * Vᵀ) *ᵥ w)
            = ((V * Vᵀ) *ᵥ w) ⬝ᵥ (V *ᵥ (Vᵀ *ᵥ w)) := by rw [← Matrix.mulVec_mulVec]
        _ = ((((V * Vᵀ) *ᵥ w)) ᵥ* V) ⬝ᵥ (Vᵀ *ᵥ w) := by rw [Matrix.dotProduct_mulVec]
        _ = (Vᵀ *ᵥ ((V * Vᵀ) *ᵥ w)) ⬝ᵥ (Vᵀ *ᵥ w) := by rw [← Matrix.mulVec_transpose]
        _ = 0 := by rw [h0, zero_dotProduct]
    ext i
    have hi_sq : ((V * Vᵀ) *ᵥ w) i ^ 2 = 0 := by
      have hsum : ∑ j : n, ((V * Vᵀ) *ᵥ w) j ^ 2 = 0 := by
        simpa only [dotProduct, sq] using hsq
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sq_nonneg (((V * Vᵀ) *ᵥ w) j))).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi_sq
  have hP : projectedDualPolyhedron A b V = {0} := by
    ext w_hat
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hw_hat ↦ hzero w_hat hw_hat, fun h0 ↦ ?_⟩
    subst h0
    obtain ⟨w₀, hw₀⟩ := hd
    exact ⟨w₀, hw₀, hzero _ ⟨w₀, hw₀, rfl⟩⟩
  refine ⟨hP, fun z ↦ ?_⟩
  rw [recourseValue_projVec_eq_sSup, hP]
  simp [recourseDualObj_apply]

end ProjectedRecourse

/-! ### 5. Subadditivity and expected approximation error bound -/

section SubadditivityAndErrorBound

/-- Subadditivity of `recourseValue A b`: `recourseValue A b (u + v) ≤ recourseValue A b u +
recourseValue A b v`. -/
theorem recourseValue_add_le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (u v : EuclideanSpace ℝ n) :
    recourseValue A b (u + v) ≤ recourseValue A b u + recourseValue A b v := by
  rw [recourseValue_apply]
  refine csSup_le (hd.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  have hlin : recourseDualObj (u + v) w = recourseDualObj u w + recourseDualObj v w := by
    simp [recourseDualObj_apply, dotProduct, mul_add, Finset.sum_add_distrib]
  rw [hlin]
  exact add_le_add (recourseDualObj_le_recourseValue hcr hw)
    (recourseDualObj_le_recourseValue hcr hw)

/-- Mean-shifted subadditivity of the recourse value function: for `z₁ + zₑ = z₀`,
`recourseValue A b (μ + z₀) ≤ recourseValue A b (μ + z₁) + recourseValue A b zₑ` and
`recourseValue A b (μ + z₁) ≤ recourseValue A b (μ + z₀) + recourseValue A b (-zₑ)`. -/
theorem recourseValue_subadditive {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (μ z₀ z₁ zₑ : EuclideanSpace ℝ n) (hz : z₁ + zₑ = z₀) :
    recourseValue A b (μ + z₀) ≤ recourseValue A b (μ + z₁) + recourseValue A b zₑ ∧
      recourseValue A b (μ + z₁) ≤ recourseValue A b (μ + z₀) + recourseValue A b (-zₑ) := by
  refine ⟨?_, ?_⟩
  · have hsum : μ + z₀ = (μ + z₁) + zₑ := by rw [← hz, add_assoc]
    rw [hsum]
    exact recourseValue_add_le hcr hd (μ + z₁) zₑ
  · have hsum : μ + z₁ = (μ + z₀) + (-zₑ) := by rw [← hz, add_assoc, add_neg_cancel_right]
    rw [hsum]
    exact recourseValue_add_le hcr hd (μ + z₀) (-zₑ)

/-- Distribution-free mean-invariant upper bound on the expected recourse approximation error:
when `Zₑ =ᵐ[ℙ] Z₀ - Z₁` on a probability space `(Ω, ℙ)`,
`|E[h(μ + Z₁)] - E[h(μ + Z₀)]| ≤ max (E[h(Zₑ)]) (E[h(-Zₑ)])`. -/
theorem abs_integral_recourseValue_sub_le {m n Ω : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (μ : EuclideanSpace ℝ n) {Z₀ Z₁ Zₑ : Ω → EuclideanSpace ℝ n}
    (hZ₀ : Integrable Z₀ ℙ) (hZ₁ : Integrable Z₁ ℙ) (hZe : Zₑ =ᵐ[ℙ] Z₀ - Z₁) :
    |∫ ω, recourseValue A b (μ + Z₁ ω) ∂ℙ - ∫ ω, recourseValue A b (μ + Z₀ ω) ∂ℙ| ≤
      max (∫ ω, recourseValue A b (Zₑ ω) ∂ℙ) (∫ ω, recourseValue A b (-Zₑ ω) ∂ℙ) := by
  have hint₀ : Integrable (fun ω ↦ recourseValue A b (μ + Z₀ ω)) ℙ :=
    integrable_recourseValue hcr hd ((integrable_const μ).add hZ₀)
  have hint₁ : Integrable (fun ω ↦ recourseValue A b (μ + Z₁ ω)) ℙ :=
    integrable_recourseValue hcr hd ((integrable_const μ).add hZ₁)
  have hZe_int : Integrable Zₑ ℙ := (hZ₀.sub hZ₁).congr hZe.symm
  have hint_e : Integrable (fun ω ↦ recourseValue A b (Zₑ ω)) ℙ :=
    integrable_recourseValue hcr hd hZe_int
  have hint_ne : Integrable (fun ω ↦ recourseValue A b (-Zₑ ω)) ℙ :=
    integrable_recourseValue hcr hd hZe_int.neg
  have hae₁ : (fun ω ↦ recourseValue A b (μ + Z₀ ω) - recourseValue A b (μ + Z₁ ω)) ≤ᵐ[ℙ]
      fun ω ↦ recourseValue A b (Zₑ ω) := by
    filter_upwards [hZe] with ω hω
    have hsub := (recourseValue_subadditive hcr hd μ (Z₀ ω) (Z₁ ω) (Zₑ ω) (by simp [hω])).1
    linarith
  have hae₂ : (fun ω ↦ recourseValue A b (μ + Z₁ ω) - recourseValue A b (μ + Z₀ ω)) ≤ᵐ[ℙ]
      fun ω ↦ recourseValue A b (-Zₑ ω) := by
    filter_upwards [hZe] with ω hω
    have hsub := (recourseValue_subadditive hcr hd μ (Z₀ ω) (Z₁ ω) (Zₑ ω) (by simp [hω])).2
    linarith
  have hle₁ : (∫ ω, recourseValue A b (μ + Z₀ ω) ∂ℙ) -
      (∫ ω, recourseValue A b (μ + Z₁ ω) ∂ℙ) ≤ ∫ ω, recourseValue A b (Zₑ ω) ∂ℙ := by
    rw [← integral_sub hint₀ hint₁]
    exact integral_mono_ae (hint₀.sub hint₁) hint_e hae₁
  have hle₂ : (∫ ω, recourseValue A b (μ + Z₁ ω) ∂ℙ) -
      (∫ ω, recourseValue A b (μ + Z₀ ω) ∂ℙ) ≤ ∫ ω, recourseValue A b (-Zₑ ω) ∂ℙ := by
    rw [← integral_sub hint₁ hint₀]
    exact integral_mono_ae (hint₁.sub hint₀) hint_ne hae₂
  have hmax1 : ∫ ω, recourseValue A b (Zₑ ω) ∂ℙ ≤
      max (∫ ω, recourseValue A b (Zₑ ω) ∂ℙ) (∫ ω, recourseValue A b (-Zₑ ω) ∂ℙ) :=
    le_max_left _ _
  have hmax2 : ∫ ω, recourseValue A b (-Zₑ ω) ∂ℙ ≤
      max (∫ ω, recourseValue A b (Zₑ ω) ∂ℙ) (∫ ω, recourseValue A b (-Zₑ ω) ∂ℙ) :=
    le_max_right _ _
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- First-stage decision shift invariance of the mean-free error bound: for any first-stage
decision `x` and `Zₑ =ᵐ[ℙ] Z₀ - Z₁`, evaluating `firstStageObj` under `μ + Z₁` versus `μ + Z₀`
satisfies the same `μ`- and `x`-independent bound `max (E[h(Zₑ)]) (E[h(-Zₑ)])`. -/
theorem abs_firstStageObj_sub_le {d m n Ω : Type*} [Fintype d] [Fintype m] [Fintype n]
    [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {A : Matrix n m ℝ} {b : m → ℝ} (c : d → ℝ) (D : Matrix d n ℝ)
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (μ : EuclideanSpace ℝ n) {Z₀ Z₁ Zₑ : Ω → EuclideanSpace ℝ n}
    (hZ₀ : Integrable Z₀ ℙ) (hZ₁ : Integrable Z₁ ℙ) (hZe : Zₑ =ᵐ[ℙ] Z₀ - Z₁)
    (x : d → ℝ) :
    |firstStageObj A b c D (ℙ.map (fun ω ↦ μ + Z₁ ω)) x -
        firstStageObj A b c D (ℙ.map (fun ω ↦ μ + Z₀ ω)) x| ≤
      max (∫ ω, recourseValue A b (Zₑ ω) ∂ℙ) (∫ ω, recourseValue A b (-Zₑ ω) ∂ℙ) := by
  let shift : EuclideanSpace ℝ n := μ - WithLp.toLp 2 (Dᵀ *ᵥ x)
  have hcont : Continuous (recourseValue A b) := continuous_recourseValue hcr hd
  have hmap₀ : AEStronglyMeasurable (fun z ↦ recourseValue A b (z - WithLp.toLp 2 (Dᵀ *ᵥ x)))
      (ℙ.map (fun ω ↦ μ + Z₀ ω)) :=
    (hcont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hmap₁ : AEStronglyMeasurable (fun z ↦ recourseValue A b (z - WithLp.toLp 2 (Dᵀ *ᵥ x)))
      (ℙ.map (fun ω ↦ μ + Z₁ ω)) :=
    (hcont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hadd₀ : AEMeasurable (fun ω ↦ μ + Z₀ ω) ℙ := aemeasurable_const.add hZ₀.aemeasurable
  have hadd₁ : AEMeasurable (fun ω ↦ μ + Z₁ ω) ℙ := aemeasurable_const.add hZ₁.aemeasurable
  have hint₀ : ∫ z, recourseValue A b (z - WithLp.toLp 2 (Dᵀ *ᵥ x)) ∂(ℙ.map (fun ω ↦ μ + Z₀ ω)) =
      ∫ ω, recourseValue A b (shift + Z₀ ω) ∂ℙ := by
    rw [integral_map hadd₀ hmap₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    congr 2
    dsimp only [shift]
    abel
  have hint₁ : ∫ z, recourseValue A b (z - WithLp.toLp 2 (Dᵀ *ᵥ x)) ∂(ℙ.map (fun ω ↦ μ + Z₁ ω)) =
      ∫ ω, recourseValue A b (shift + Z₁ ω) ∂ℙ := by
    rw [integral_map hadd₁ hmap₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    congr 2
    dsimp only [shift]
    abel
  simp only [firstStageObj_apply, hint₀, hint₁]
  have hdiff : (c ⬝ᵥ x + ∫ ω, recourseValue A b (shift + Z₁ ω) ∂ℙ) -
      (c ⬝ᵥ x + ∫ ω, recourseValue A b (shift + Z₀ ω) ∂ℙ) =
      (∫ ω, recourseValue A b (shift + Z₁ ω) ∂ℙ) -
        (∫ ω, recourseValue A b (shift + Z₀ ω) ∂ℙ) := by ring
  rw [hdiff]
  exact abs_integral_recourseValue_sub_le hcr hd shift hZ₀ hZ₁ hZe

end SubadditivityAndErrorBound

end Papers.arxiv_2306_02223
