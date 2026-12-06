module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Oles, "Computing the
   Gromov--Hausdorff distance using gradient methods", arXiv:2307.13660 (v1),
   https://arxiv.org/abs/2307.13660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13660.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stationary Points and Almost-Sure Uniqueness of the Linear Minimizer

This module formalizes the stationary-point analysis and almost-sure uniqueness of the
Frank--Wolfe linear minimization subproblem for the quadratic relaxation $\sigma_c$ on the
bi-mapping polytope $\mathcal{S}$ from Section 3.2 and Appendix A of Vladyslav Oles,
*Computing the Gromov--Hausdorff distance using gradient methods* (`arXiv:2307.13660v1`), using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_13660.ActiveCol`,
  `Papers.arxiv_2307_13660.subsingleton_linearMinimizers_of_strictRowMin_matrix`,
  `Papers.arxiv_2307_13660.subsingleton_linearMinimizers_of_strictRowMin`,
  `Papers.arxiv_2307_13660.NonDegenerateGradDiff`,
  `Papers.arxiv_2307_13660.finite_zeros_expPoly`,
  `Papers.arxiv_2307_13660.almostSurely_unique_linearMinimizer_of_nondegenerate`,
  `Papers.arxiv_2307_13660.secondOrderSet_empty_of_subsingleton`,
  `Papers.arxiv_2307_13660.nonDegenerateGradDiff_bool_witness`: strict row-minimum uniqueness,
  the non-degeneracy condition on pairwise distance perturbations, finiteness of real zeros of
  exponential polynomials, almost-sure uniqueness of the first-order linear minimizer under
  continuous pairwise distance distributions, vacuous second-order optimality, and a concrete
  non-vacuity witness on `Bool`.

## Source correspondence

In `sections/3_minimization.tex` and `sections/A_proofs.tex`:
- Section 3.2 and Appendix A: `ActiveCol`,
  `subsingleton_linearMinimizers_of_strictRowMin_matrix`,
  `subsingleton_linearMinimizers_of_strictRowMin`, `gradRelaxObjOfDist`, `symmHollowOfUpper`,
  `NonDegenerateGradDiff`, `finite_zeros_expPoly`,
  `almostSurely_unique_linearMinimizer_of_nondegenerate`, `secondOrderSet_empty_of_subsingleton`,
  `nonDegenerateGradDiff_bool_witness`.

## Formalization Notes

Theorem 3 in `sections/3_minimization.tex` omits the
non-degeneracy hypothesis `NonDegenerateGradDiff`; see `Papers/arxiv_2307_13660/Errata.lean` and
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Matrix Topology ENNReal NNReal

namespace Papers.arxiv_2307_13660

/-! ### Stationary Points and Almost-Sure Uniqueness of the Linear Minimizer -/

section StationaryPoints

variable {X : Type*} {Y : Type*}

/-- Predicate identifying the non-zero block columns `j : Y ⊕ X` available in row `h : X ⊕ Y`
for matrices in the bi-mapping polytope $\mathcal{S}$: $(x, y)$ in the upper-left $X \times Y$
block and $(y, x)$ in the lower-right $Y \times X$ block. -/
@[nolint defsWithUnderscore, expose]
def ActiveCol {X Y : Type*} (h : X ⊕ Y) (j : Y ⊕ X) : Prop :=
  (∃ x, h = Sum.inl x ∧ ∃ y, j = Sum.inl y) ∨
    (∃ y, h = Sum.inr y ∧ ∃ x, j = Sum.inr x)

/-- Definitional formula for `ActiveCol`. -/
theorem activeCol_def {X Y : Type*} (h : X ⊕ Y) (j : Y ⊕ X) :
    ActiveCol h j =
      ((∃ x, h = Sum.inl x ∧ ∃ y, j = Sum.inl y) ∨
        (∃ y, h = Sum.inr y ∧ ∃ x, j = Sum.inr x)) :=
  rfl

@[simp]
theorem activeCol_inl_inl {X Y : Type*} (x : X) (y : Y) :
    ActiveCol (Sum.inl x : X ⊕ Y) (Sum.inl y : Y ⊕ X) :=
  Or.inl ⟨x, rfl, y, rfl⟩

@[simp]
theorem not_activeCol_inl_inr {X Y : Type*} (x x' : X) :
    ¬ ActiveCol (Sum.inl x : X ⊕ Y) (Sum.inr x' : Y ⊕ X) := by
  simp [activeCol_def]

@[simp]
theorem not_activeCol_inr_inl {X Y : Type*} (y y' : Y) :
    ¬ ActiveCol (Sum.inr y : X ⊕ Y) (Sum.inl y' : Y ⊕ X) := by
  simp [activeCol_def]

@[simp]
theorem activeCol_inr_inr {X Y : Type*} (y : Y) (x : X) :
    ActiveCol (Sum.inr y : X ⊕ Y) (Sum.inr x : Y ⊕ X) :=
  Or.inr ⟨y, rfl, x, rfl⟩

private theorem eq_zero_of_not_activeCol [Fintype X] [Fintype Y]
    {D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hD : D ∈ biMappingPolytope X Y)
    {h : X ⊕ Y} {j : Y ⊕ X} (hj : ¬ ActiveCol h j) :
    D h j = 0 := by
  rcases h with x | y <;> rcases j with y' | x'
  · exact absurd (activeCol_inl_inl x y') hj
  · exact hD.2.1 x x'
  · exact hD.2.2.1 y y'
  · exact absurd (activeCol_inr_inr y x') hj

/-- Matrix-level strict row-minimum criterion: if every row $h$ of $\mathbf{G}$ has a unique
strict minimum among its active columns, then the linear minimization problem
$\min_{\mathbf{D} \in \mathcal{S}} \langle \mathbf{D}, \mathbf{G} \rangle$ has at most one
solution. -/
theorem subsingleton_linearMinimizers_of_strictRowMin_matrix [Fintype X] [Fintype Y]
    (G : Matrix (X ⊕ Y) (Y ⊕ X) ℝ)
    (hstrict : ∀ h : X ⊕ Y, ∃ j₀ : Y ⊕ X, ActiveCol h j₀ ∧
      ∀ j : Y ⊕ X, ActiveCol h j → j ≠ j₀ → G h j₀ < G h j) :
    {D ∈ biMappingPolytope X Y |
      IsMinOn (fun M ↦ frobInner M G) (biMappingPolytope X Y) D}.Subsingleton := by
  classical
  let j₀ : X ⊕ Y → Y ⊕ X := fun h ↦ (hstrict h).choose
  have hj₀_act : ∀ h, ActiveCol h (j₀ h) := fun h ↦ (hstrict h).choose_spec.1
  have hj₀_min : ∀ h j, ActiveCol h j → j ≠ j₀ h → G h (j₀ h) < G h j :=
    fun h ↦ (hstrict h).choose_spec.2
  let D₀ : Matrix (X ⊕ Y) (Y ⊕ X) ℝ := Matrix.of fun h j ↦ if j = j₀ h then 1 else 0
  have hD₀_mem : D₀ ∈ biMappingPolytope X Y := by
    refine ⟨fun h j ↦ by dsimp [D₀]; split_ifs <;> norm_num,
      fun x x' ↦ ?_, fun y y' ↦ ?_, fun h ↦ ?_⟩
    · dsimp [D₀]
      split_ifs with h1
      · exfalso
        have ha := hj₀_act (Sum.inl x)
        rw [← h1] at ha
        exact not_activeCol_inl_inr x x' ha
      · rfl
    · dsimp [D₀]
      split_ifs with h1
      · exfalso
        have ha := hj₀_act (Sum.inr y)
        rw [← h1] at ha
        exact not_activeCol_inr_inl y y' ha
      · rfl
    · simp [D₀]
  have hD₀_val : frobInner D₀ G = ∑ h : X ⊕ Y, G h (j₀ h) := by
    simp [frobInner_def, D₀]
  have hunique : ∀ D ∈ biMappingPolytope X Y,
      IsMinOn (fun M ↦ frobInner M G) (biMappingPolytope X Y) D → D = D₀ := by
    intro D hD hminD
    have hleD₀ : frobInner D G ≤ frobInner D₀ G := hminD hD₀_mem
    have hrow_ge : ∀ h : X ⊕ Y, G h (j₀ h) ≤ ∑ j : Y ⊕ X, D h j * G h j := by
      intro h
      calc G h (j₀ h) = (∑ j : Y ⊕ X, D h j) * G h (j₀ h) := by rw [hD.2.2.2 h, one_mul]
        _ = ∑ j : Y ⊕ X, D h j * G h (j₀ h) := Finset.sum_mul _ _ _
        _ ≤ ∑ j : Y ⊕ X, D h j * G h j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hact : ActiveCol h j
            · by_cases heq : j = j₀ h
              · subst heq; exact le_rfl
              · exact mul_le_mul_of_nonneg_left (hj₀_min h j hact heq).le (hD.1 h j)
            · simp [eq_zero_of_not_activeCol hD hact]
    have hsum_eq : ∑ h : X ⊕ Y, G h (j₀ h) = ∑ h : X ⊕ Y, ∑ j : Y ⊕ X, D h j * G h j := by
      refine le_antisymm (Finset.sum_le_sum fun h _ ↦ hrow_ge h) ?_
      rw [← hD₀_val]
      simpa [frobInner_def] using hleD₀
    have hrow_eq : ∀ h : X ⊕ Y, ∑ j : Y ⊕ X, D h j * (G h j - G h (j₀ h)) = 0 := by
      intro h
      have h1 : G h (j₀ h) = ∑ j : Y ⊕ X, D h j * G h j :=
        (Finset.sum_eq_sum_iff_of_le (fun h' _ ↦ hrow_ge h')).mp hsum_eq h (Finset.mem_univ h)
      calc ∑ j : Y ⊕ X, D h j * (G h j - G h (j₀ h))
          = ∑ j : Y ⊕ X, (D h j * G h j - D h j * G h (j₀ h)) :=
            Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _
        _ = (∑ j : Y ⊕ X, D h j * G h j) - (∑ j : Y ⊕ X, D h j) * G h (j₀ h) := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = 0 := by rw [hD.2.2.2 h, one_mul, h1, sub_self]
    ext h j
    dsimp [D₀]
    split_ifs with heq
    · subst heq
      have hother : ∀ j' ∈ Finset.univ.erase (j₀ h), D h j' = 0 := by
        intro j' hj'
        have hne : j' ≠ j₀ h := (Finset.mem_erase.mp hj').1
        by_cases hact : ActiveCol h j'
        · have hterm : D h j' * (G h j' - G h (j₀ h)) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j'' _ ↦ by
              by_cases ha : ActiveCol h j''
              · by_cases he : j'' = j₀ h
                · subst he; simp
                · exact mul_nonneg (hD.1 h j'') (sub_nonneg.mpr (hj₀_min h j'' ha he).le)
              · simp [eq_zero_of_not_activeCol hD ha]).mp (hrow_eq h) j' (Finset.mem_univ j')
          exact (mul_eq_zero.mp hterm).resolve_right
            (sub_ne_zero.mpr (hj₀_min h j' hact hne).ne')
        · exact eq_zero_of_not_activeCol hD hact
      have hsum1 := hD.2.2.2 h
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j₀ h)),
        Finset.sum_eq_zero hother, add_zero] at hsum1
      exact hsum1
    · by_cases hact : ActiveCol h j
      · have hterm : D h j * (G h j - G h (j₀ h)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j'' _ ↦ by
            by_cases ha : ActiveCol h j''
            · by_cases he : j'' = j₀ h
              · subst he; simp
              · exact mul_nonneg (hD.1 h j'') (sub_nonneg.mpr (hj₀_min h j'' ha he).le)
            · simp [eq_zero_of_not_activeCol hD ha]).mp (hrow_eq h) j (Finset.mem_univ j)
        exact (mul_eq_zero.mp hterm).resolve_right (sub_ne_zero.mpr (hj₀_min h j hact heq).ne')
      · exact eq_zero_of_not_activeCol hD hact
  intro D₁ hD₁ D₂ hD₂
  rw [hunique D₁ hD₁.1 hD₁.2, hunique D₂ hD₂.1 hD₂.2]

/-- If every row $h$ of $\nabla\sigma_c(\mathbf{S}^*)$ has a unique strict minimum among its
active columns, then the linear minimization problem
$\min_{\mathbf{D} \in \mathcal{S}} \langle \mathbf{D}, \nabla\sigma_c(\mathbf{S}^*) \rangle$
has at most one solution. -/
theorem subsingleton_linearMinimizers_of_strictRowMin [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ)
    (hstrict : ∀ h : X ⊕ Y, ∃ j₀ : Y ⊕ X, ActiveCol h j₀ ∧
      ∀ j : Y ⊕ X, ActiveCol h j → j ≠ j₀ →
        gradRelaxObj X Y c S h j₀ < gradRelaxObj X Y c S h j) :
    {D ∈ biMappingPolytope X Y |
      IsMinOn (fun M ↦ frobInner M (gradRelaxObj X Y c S))
        (biMappingPolytope X Y) D}.Subsingleton :=
  subsingleton_linearMinimizers_of_strictRowMin_matrix (gradRelaxObj X Y c S) hstrict

/-- Block distance matrix $\mathbf{V}(d_X) = \mathrm{diag}(d_X, \mathbf{Y})$ parameterized by an
explicit pairwise distance matrix $d_X \in \mathbb{R}^{X \times X}$. -/
@[nolint defsWithUnderscore, expose]
def blockVOfDist (dX : Matrix X X ℝ) (Y : Type*) [PseudoMetricSpace Y] :
    Matrix (X ⊕ Y) (X ⊕ Y) ℝ :=
  Matrix.fromBlocks dX 0 0 (distMatrix Y)

/-- Definitional formula for `blockVOfDist`. -/
theorem blockVOfDist_def (dX : Matrix X X ℝ) (Y : Type*) [PseudoMetricSpace Y] :
    blockVOfDist dX Y = Matrix.fromBlocks dX 0 0 (distMatrix Y) :=
  rfl

/-- Block distance matrix $\mathbf{U}(d_X) = \mathrm{diag}(\mathbf{Y}, d_X)$ parameterized by an
explicit pairwise distance matrix $d_X \in \mathbb{R}^{X \times X}$. -/
@[nolint defsWithUnderscore, expose]
def blockUOfDist (dX : Matrix X X ℝ) (Y : Type*) [PseudoMetricSpace Y] :
    Matrix (Y ⊕ X) (Y ⊕ X) ℝ :=
  Matrix.fromBlocks (distMatrix Y) 0 0 dX

/-- Definitional formula for `blockUOfDist`. -/
theorem blockUOfDist_def (dX : Matrix X X ℝ) (Y : Type*) [PseudoMetricSpace Y] :
    blockUOfDist dX Y = Matrix.fromBlocks (distMatrix Y) 0 0 dX :=
  rfl

/-- Off-diagonal block distance matrix $\mathbf{W}(d_X)$ parameterized by an explicit pairwise
distance matrix $d_X \in \mathbb{R}^{X \times X}$. -/
@[nolint defsWithUnderscore, expose]
def blockWOfDist (dX : Matrix X X ℝ) (Y : Type*) [PseudoMetricSpace Y] :
    Matrix (Y ⊕ X) (X ⊕ Y) ℝ :=
  Matrix.fromBlocks 0 (distMatrix Y) dX 0

/-- Definitional formula for `blockWOfDist`. -/
theorem blockWOfDist_def (dX : Matrix X X ℝ) (Y : Type*) [PseudoMetricSpace Y] :
    blockWOfDist dX Y = Matrix.fromBlocks 0 (distMatrix Y) dX 0 :=
  rfl

/-- Gradient $\nabla\sigma_c(\mathbf{S})$ evaluated with an arbitrary pairwise distance matrix
$d_X \in \mathbb{R}^{X \times X}$ on $X$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def gradRelaxObjOfDist (dX : Matrix X X ℝ) (Y : Type*)
    [Fintype X] [Fintype Y] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) : Matrix (X ⊕ Y) (Y ⊕ X) ℝ :=
  (2 : ℝ) •
    (entrywisePow c (blockVOfDist dX Y) * S * entrywisePow c (-blockUOfDist dX Y) +
     entrywisePow c (-blockVOfDist dX Y) * S * entrywisePow c (blockUOfDist dX Y) +
     (entrywisePow c (blockWOfDist dX Y) * S * entrywisePow c (-blockWOfDist dX Y) +
      entrywisePow c (-blockWOfDist dX Y) * S * entrywisePow c (blockWOfDist dX Y))ᵀ)

/-- Definitional formula for `gradRelaxObjOfDist`. -/
theorem gradRelaxObjOfDist_def (dX : Matrix X X ℝ) (Y : Type*)
    [Fintype X] [Fintype Y] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    gradRelaxObjOfDist dX Y c S =
      (2 : ℝ) •
        (entrywisePow c (blockVOfDist dX Y) * S * entrywisePow c (-blockUOfDist dX Y) +
         entrywisePow c (-blockVOfDist dX Y) * S * entrywisePow c (blockUOfDist dX Y) +
         (entrywisePow c (blockWOfDist dX Y) * S * entrywisePow c (-blockWOfDist dX Y) +
          entrywisePow c (-blockWOfDist dX Y) * S * entrywisePow c (blockWOfDist dX Y))ᵀ) :=
  rfl

/-- When $d_X = \mathrm{distMatrix}\ X$, `gradRelaxObjOfDist` coincides with `gradRelaxObj`. -/
theorem gradRelaxObjOfDist_distMatrix [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    gradRelaxObjOfDist (distMatrix X) Y c S = gradRelaxObj X Y c S :=
  rfl

/-- Symmetric hollow matrix reconstructed from upper-triangular entries indexed by
$\{(x_1, x_2) \in X \times X : x_1 < x_2\}$. -/
@[nolint defsWithUnderscore, expose]
def symmHollowOfUpper {X : Type*} [LinearOrder X]
    (v : {p : X × X // p.1 < p.2} → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x₁ x₂ ↦
    if h₁ : x₁ < x₂ then v ⟨(x₁, x₂), h₁⟩
    else if h₂ : x₂ < x₁ then v ⟨(x₂, x₁), h₂⟩
    else 0

/-- Definitional formula for `symmHollowOfUpper`. -/
theorem symmHollowOfUpper_def {X : Type*} [LinearOrder X]
    (v : {p : X × X // p.1 < p.2} → ℝ) :
    symmHollowOfUpper v =
      Matrix.of fun x₁ x₂ ↦
        if h₁ : x₁ < x₂ then v ⟨(x₁, x₂), h₁⟩
        else if h₂ : x₂ < x₁ then v ⟨(x₂, x₁), h₂⟩
        else 0 :=
  rfl

/-- Symmetry of `symmHollowOfUpper`. -/
theorem symmHollowOfUpper_transpose {X : Type*} [LinearOrder X]
    (v : {p : X × X // p.1 < p.2} → ℝ) :
    (symmHollowOfUpper v)ᵀ = symmHollowOfUpper v := by
  ext x₁ x₂
  by_cases h1 : x₁ < x₂
  · have h2 : ¬ x₂ < x₁ := lt_asymm h1
    simp [Matrix.transpose_apply, symmHollowOfUpper_def, h1, h2]
  · by_cases h2 : x₂ < x₁
    · simp [Matrix.transpose_apply, symmHollowOfUpper_def, h1, h2]
    · simp [Matrix.transpose_apply, symmHollowOfUpper_def, h1, h2]

/-- Zero diagonal of `symmHollowOfUpper`. -/
@[simp]
theorem symmHollowOfUpper_diag {X : Type*} [LinearOrder X]
    (v : {p : X × X // p.1 < p.2} → ℝ) (x : X) :
    symmHollowOfUpper v x x = 0 := by
  simp [symmHollowOfUpper_def]

private theorem eq_symmHollowOfUpper {X : Type*} [LinearOrder X]
    {dX : Matrix X X ℝ} (hsymm : dXᵀ = dX) (hdiag : ∀ x, dX x x = 0) :
    dX = symmHollowOfUpper fun p : {p : X × X // p.1 < p.2} ↦ dX p.1.1 p.1.2 := by
  ext x₁ x₂
  simp only [symmHollowOfUpper_def, Matrix.of_apply]
  rcases lt_trichotomy x₁ x₂ with h1 | rfl | h2
  · simp [h1]
  · simp [hdiag x₁]
  · have hnot : ¬ x₁ < x₂ := lt_asymm h2
    simp only [hnot, ↓reduceDIte, h2]
    have ht : dXᵀ x₁ x₂ = dX x₁ x₂ := congrFun (congrFun hsymm x₁) x₂
    simpa [Matrix.transpose_apply] using ht.symm

/-- Non-degeneracy predicate required for the linear minimization subproblem at $\mathbf{S}$
to have a unique solution for almost every generic distance matrix $d_X$: for every row $h$ and
every pair of distinct active columns $k \neq l$, the gradient difference
$\nabla\sigma_c(\mathbf{S})_{hk} - \nabla\sigma_c(\mathbf{S})_{hl}$ does not vanish identically
across all symmetric hollow matrices $d_X$. -/
@[nolint defsWithUnderscore, expose]
def NonDegenerateGradDiff (X Y : Type*) [Fintype X] [Fintype Y] [PseudoMetricSpace Y]
    (c : ℝ) (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) : Prop :=
  ∀ (h : X ⊕ Y) (k l : Y ⊕ X), ActiveCol h k → ActiveCol h l → k ≠ l →
    ∃ dX : Matrix X X ℝ, dXᵀ = dX ∧ (∀ x, dX x x = 0) ∧
      gradRelaxObjOfDist dX Y c S h k ≠ gradRelaxObjOfDist dX Y c S h l

/-- Definitional formula for `NonDegenerateGradDiff`. -/
theorem nonDegenerateGradDiff_def (X Y : Type*) [Fintype X] [Fintype Y] [PseudoMetricSpace Y]
    (c : ℝ) (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    NonDegenerateGradDiff X Y c S =
      (∀ (h : X ⊕ Y) (k l : Y ⊕ X), ActiveCol h k → ActiveCol h l → k ≠ l →
        ∃ dX : Matrix X X ℝ, dXᵀ = dX ∧ (∀ x, dX x x = 0) ∧
          gradRelaxObjOfDist dX Y c S h k ≠ gradRelaxObjOfDist dX Y c S h l) :=
  rfl

/-- Finiteness of real zeros of non-trivial exponential polynomials: for $c > 1$, any finite
sum $t \mapsto \sum_{i \in s} a_i c^{b_i t}$ with distinct exponents $b_i$ and at least one
nonzero coefficient $a_i \neq 0$ has finitely many real roots. -/
theorem finite_zeros_expPoly {ι : Type*} {c : ℝ} (hc : 1 < c)
    (s : Finset ι) (a b : ι → ℝ) (hb : Set.InjOn b s)
    (ha : ∃ i ∈ s, a i ≠ 0) :
    {t : ℝ | ∑ i ∈ s, a i * c ^ (b i * t) = 0}.Finite := by
  classical
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hlog_ne : Real.log c ≠ 0 := (Real.log_pos hc).ne'
  suffices hgen : ∀ n : ℕ, ∀ (s : Finset ι), s.card = n →
      ∀ (a b : ι → ℝ), Set.InjOn b s → (∃ i ∈ s, a i ≠ 0) →
      {t : ℝ | ∑ i ∈ s, a i * c ^ (b i * t) = 0}.Finite from
    hgen s.card s rfl a b hb ha
  intro n
  induction n with
  | zero =>
    intro s hcard _ _ _ ⟨i, hi, _⟩
    have hne : s.Nonempty := ⟨i, hi⟩
    exact absurd hcard hne.card_ne_zero
  | succ n ih =>
    intro s hcard a b hb ⟨i₀, hi₀, hai₀⟩
    let s' := s.erase i₀
    let a' : ι → ℝ := fun i ↦ a i * (b i - b i₀) * Real.log c
    let b' : ι → ℝ := fun i ↦ b i - b i₀
    let g : ℝ → ℝ := fun t ↦ ∑ i ∈ s, a i * c ^ (b' i * t)
    let g' : ℝ → ℝ := fun t ↦ ∑ i ∈ s', a' i * c ^ (b' i * t)
    have hzeros_eq : {t : ℝ | ∑ i ∈ s, a i * c ^ (b i * t) = 0} = {t : ℝ | g t = 0} := by
      ext t
      simp only [mem_ofPred_eq, g, b']
      have hfac : (∑ i ∈ s, a i * c ^ (b i * t)) =
          c ^ (b i₀ * t) * ∑ i ∈ s, a i * c ^ ((b i - b i₀) * t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hexp : b i * t = b i₀ * t + (b i - b i₀) * t := by ring
        rw [hexp, Real.rpow_add hc_pos]
        ring
      have hpow_ne : c ^ (b i₀ * t) ≠ 0 := (Real.rpow_pos_of_pos hc_pos (b i₀ * t)).ne'
      rw [hfac, mul_eq_zero, or_iff_right hpow_ne]
    rw [hzeros_eq]
    by_cases hall_zero : ∀ i ∈ s', a' i = 0
    · have hg_const : ∀ t : ℝ, g t = a i₀ := by
        intro t
        dsimp [g]
        rw [← Finset.add_sum_erase s _ hi₀]
        have hrest : ∑ i ∈ s', a i * c ^ (b' i * t) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hmem : i ∈ s := Finset.mem_of_mem_erase hi
          have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          have hb_ne : b i - b i₀ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (hb hmem hi₀ h))
          have hai : a i = 0 := by
            have h0 := hall_zero i hi
            dsimp [a'] at h0
            exact ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hlog_ne)).resolve_right hb_ne)
          simp [hai]
        change a i₀ * c ^ (b' i₀ * t) + ∑ i ∈ s', a i * c ^ (b' i * t) = a i₀
        rw [hrest, add_zero]
        simp [b']
      have hemp : {t : ℝ | g t = 0} = ∅ := by
        ext t
        simp [hg_const t, hai₀]
      rw [hemp]
      exact finite_empty
    · push Not at hall_zero
      have hcard' : s'.card = n := by
        rw [Finset.card_erase_of_mem hi₀, hcard, Nat.add_sub_cancel]
      have hb' : Set.InjOn b' s' := by
        intro i hi j hj hij
        exact hb (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj) (sub_left_inj.mp hij)
      have hZ'_fin : {t : ℝ | g' t = 0}.Finite := ih s' hcard' a' b' hb' hall_zero
      have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
        intro t
        have hsum : HasDerivAt (fun x ↦ ∑ i ∈ s, a i * c ^ (b' i * x))
            (∑ i ∈ s, a' i * c ^ (b' i * t)) t := by
          refine HasDerivAt.fun_sum fun i _ ↦ ?_
          have h1 : HasDerivAt (fun x : ℝ ↦ b' i * x) (b' i) t := by
            simpa using (hasDerivAt_id t).const_mul (b' i)
          have h2 : HasDerivAt (fun x : ℝ ↦ c ^ (b' i * x))
              (Real.log c * b' i * c ^ (b' i * t)) t :=
            HasDerivAt.const_rpow hc_pos h1
          convert h2.const_mul (a i) using 1
          dsimp [a']
          ring
        have hterm0 : a' i₀ * c ^ (b' i₀ * t) = 0 := by simp [a', b']
        have hsum_eq : (∑ i ∈ s, a' i * c ^ (b' i * t)) = g' t := by
          dsimp [g', s']
          rw [← Finset.add_sum_erase s _ hi₀, hterm0, zero_add]
        rwa [hsum_eq] at hsum
      by_contra hinf
      rw [Set.not_finite] at hinf
      let k := hZ'_fin.toFinset.card
      obtain ⟨T, hTZ, hTcard⟩ := hinf.exists_subset_card_eq (k + 2)
      let emb := T.orderEmbOfFin hTcard
      have hex : ∀ r : Fin (k + 1), ∃ ξ : ℝ,
          emb r.castSucc < ξ ∧ ξ < emb r.succ ∧ g' ξ = 0 := by
        intro r
        have hlt : emb r.castSucc < emb r.succ := emb.strictMono (Fin.castSucc_lt_succ (i := r))
        have hg0 : g (emb r.castSucc) = 0 :=
          hTZ (Finset.orderEmbOfFin_mem T hTcard r.castSucc)
        have hg1 : g (emb r.succ) = 0 :=
          hTZ (Finset.orderEmbOfFin_mem T hTcard r.succ)
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_zero hlt
          (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) (hg0.trans hg1.symm)
          (fun x _ ↦ hderiv x)
        exact ⟨ξ, hξ_mem.1, hξ_mem.2, hξ_eq⟩
      let ξ : Fin (k + 1) → hZ'_fin.toFinset := fun r ↦
        ⟨(hex r).choose, hZ'_fin.mem_toFinset.mpr (hex r).choose_spec.2.2⟩
      have hξ_inj : Function.Injective ξ := by
        intro r₁ r₂ heq
        have hval : (hex r₁).choose = (hex r₂).choose := congrArg Subtype.val heq
        rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
        · have h1 := (hex r₁).choose_spec.2.1
          have h2 := (hex r₂).choose_spec.1
          have hle : emb r₁.succ ≤ emb r₂.castSucc :=
            emb.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt))
          linarith
        · rfl
        · have h1 := (hex r₂).choose_spec.2.1
          have h2 := (hex r₁).choose_spec.1
          have hle : emb r₂.succ ≤ emb r₁.castSucc :=
            emb.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hgt))
          linarith
      have hcard_le := Fintype.card_le_of_injective ξ hξ_inj
      simp [k] at hcard_le

private def IsExpPolyIn (c : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (s : Finset ℤ) (a : ℤ → ℝ), ∀ t : ℝ, f t = ∑ m ∈ s, a m * c ^ ((m : ℝ) * t)

private theorem isExpPolyIn_zero (c : ℝ) : IsExpPolyIn c (fun _ ↦ 0) :=
  ⟨∅, fun _ ↦ 0, fun _ ↦ by simp⟩

private theorem isExpPolyIn_add {c : ℝ} {f g : ℝ → ℝ}
    (hf : IsExpPolyIn c f) (hg : IsExpPolyIn c g) :
    IsExpPolyIn c (fun t ↦ f t + g t) := by
  classical
  obtain ⟨s₁, a₁, hf₁⟩ := hf
  obtain ⟨s₂, a₂, hg₂⟩ := hg
  refine ⟨s₁ ∪ s₂, fun m ↦ (if m ∈ s₁ then a₁ m else 0) + (if m ∈ s₂ then a₂ m else 0), fun t ↦ ?_⟩
  dsimp only
  rw [hf₁ t, hg₂ t]
  have h1 : (∑ m ∈ s₁, a₁ m * c ^ ((m : ℝ) * t)) =
      ∑ m ∈ s₁ ∪ s₂, (if m ∈ s₁ then a₁ m else 0) * c ^ ((m : ℝ) * t) := by
    rw [← Finset.sum_subset Finset.subset_union_left]
    · refine Finset.sum_congr rfl fun m hm ↦ by simp [hm]
    · intro m _ hm; simp [hm]
  have h2 : (∑ m ∈ s₂, a₂ m * c ^ ((m : ℝ) * t)) =
      ∑ m ∈ s₁ ∪ s₂, (if m ∈ s₂ then a₂ m else 0) * c ^ ((m : ℝ) * t) := by
    rw [← Finset.sum_subset Finset.subset_union_right]
    · refine Finset.sum_congr rfl fun m hm ↦ by simp [hm]
    · intro m _ hm; simp [hm]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private theorem isExpPolyIn_smul {c : ℝ} (r : ℝ) {f : ℝ → ℝ}
    (hf : IsExpPolyIn c f) :
    IsExpPolyIn c (fun t ↦ r * f t) := by
  obtain ⟨s, a, hf₁⟩ := hf
  refine ⟨s, fun m ↦ r * a m, fun t ↦ ?_⟩
  dsimp only
  rw [hf₁ t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private theorem isExpPolyIn_sub {c : ℝ} {f g : ℝ → ℝ}
    (hf : IsExpPolyIn c f) (hg : IsExpPolyIn c g) :
    IsExpPolyIn c (fun t ↦ f t - g t) := by
  have h := isExpPolyIn_add hf (isExpPolyIn_smul (-1) hg)
  simpa [sub_eq_add_neg] using h

private theorem isExpPolyIn_sum {ι : Type*} {c : ℝ} (u : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ u, IsExpPolyIn c (F i)) :
    IsExpPolyIn c (fun t ↦ ∑ i ∈ u, F i t) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using isExpPolyIn_zero c
  | @insert a s ha ih =>
    have h1 := isExpPolyIn_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1

private theorem isExpPolyIn_rpow_affine {c : ℝ} (hc : 0 < c) (r₀ : ℝ) (m : ℤ) :
    IsExpPolyIn c (fun t ↦ c ^ (r₀ + (m : ℝ) * t)) := by
  refine ⟨{m}, fun _ ↦ c ^ r₀, fun t ↦ ?_⟩
  simp [Real.rpow_add hc]

private theorem symmHollowOfUpper_update_affine {X : Type*} [LinearOrder X]
    (v : {p : X × X // p.1 < p.2} → ℝ) (p₀ : {p : X × X // p.1 < p.2}) (x₁ x₂ : X) :
    ∃ (r₀ : ℝ) (m : ℤ), ∀ t : ℝ,
      symmHollowOfUpper (Function.update v p₀ t) x₁ x₂ = r₀ + (m : ℝ) * t := by
  classical
  simp only [symmHollowOfUpper_def, Matrix.of_apply]
  split_ifs with h1 h2
  · by_cases hp : (⟨(x₁, x₂), h1⟩ : {p : X × X // p.1 < p.2}) = p₀
    · subst hp
      exact ⟨0, 1, fun t ↦ by simp⟩
    · exact ⟨v ⟨(x₁, x₂), h1⟩, 0, fun t ↦ by simp [hp]⟩
  · by_cases hp : (⟨(x₂, x₁), h2⟩ : {p : X × X // p.1 < p.2}) = p₀
    · subst hp
      exact ⟨0, 1, fun t ↦ by simp⟩
    · exact ⟨v ⟨(x₂, x₁), h2⟩, 0, fun t ↦ by simp [hp]⟩
  · exact ⟨0, 0, fun _ ↦ by simp⟩

private theorem blockVOfDist_update_affine {X Y : Type*} [LinearOrder X] [PseudoMetricSpace Y]
    (v : {p : X × X // p.1 < p.2} → ℝ) (p₀ : {p : X × X // p.1 < p.2}) (i j : X ⊕ Y) :
    ∃ (r₀ : ℝ) (m : ℤ), ∀ t : ℝ,
      blockVOfDist (symmHollowOfUpper (Function.update v p₀ t)) Y i j = r₀ + (m : ℝ) * t := by
  rcases i with x₁ | y₁ <;> rcases j with x₂ | y₂
  · exact symmHollowOfUpper_update_affine v p₀ x₁ x₂
  · exact ⟨0, 0, fun _ ↦ by simp [blockVOfDist_def]⟩
  · exact ⟨0, 0, fun _ ↦ by simp [blockVOfDist_def]⟩
  · exact ⟨dist y₁ y₂, 0, fun _ ↦ by simp [blockVOfDist_def]⟩

private theorem blockUOfDist_update_affine {X Y : Type*} [LinearOrder X] [PseudoMetricSpace Y]
    (v : {p : X × X // p.1 < p.2} → ℝ) (p₀ : {p : X × X // p.1 < p.2}) (i j : Y ⊕ X) :
    ∃ (r₀ : ℝ) (m : ℤ), ∀ t : ℝ,
      blockUOfDist (symmHollowOfUpper (Function.update v p₀ t)) Y i j = r₀ + (m : ℝ) * t := by
  rcases i with y₁ | x₁ <;> rcases j with y₂ | x₂
  · exact ⟨dist y₁ y₂, 0, fun _ ↦ by simp [blockUOfDist_def]⟩
  · exact ⟨0, 0, fun _ ↦ by simp [blockUOfDist_def]⟩
  · exact ⟨0, 0, fun _ ↦ by simp [blockUOfDist_def]⟩
  · exact symmHollowOfUpper_update_affine v p₀ x₁ x₂

private theorem blockWOfDist_update_affine {X Y : Type*} [LinearOrder X] [PseudoMetricSpace Y]
    (v : {p : X × X // p.1 < p.2} → ℝ) (p₀ : {p : X × X // p.1 < p.2})
    (i : Y ⊕ X) (j : X ⊕ Y) :
    ∃ (r₀ : ℝ) (m : ℤ), ∀ t : ℝ,
      blockWOfDist (symmHollowOfUpper (Function.update v p₀ t)) Y i j = r₀ + (m : ℝ) * t := by
  rcases i with y₁ | x₁ <;> rcases j with x₂ | y₂
  · exact ⟨0, 0, fun _ ↦ by simp [blockWOfDist_def]⟩
  · exact ⟨dist y₁ y₂, 0, fun _ ↦ by simp [blockWOfDist_def]⟩
  · exact symmHollowOfUpper_update_affine v p₀ x₁ x₂
  · exact ⟨0, 0, fun _ ↦ by simp [blockWOfDist_def]⟩

private theorem isExpPolyIn_gradRelaxObjOfDist_entry {X Y : Type*} [Fintype X] [LinearOrder X]
    [Fintype Y] [PseudoMetricSpace Y] {c : ℝ} (hc : 0 < c)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) (v : {p : X × X // p.1 < p.2} → ℝ)
    (p₀ : {p : X × X // p.1 < p.2}) (h : X ⊕ Y) (k : Y ⊕ X) :
    IsExpPolyIn c fun t ↦
      gradRelaxObjOfDist (symmHollowOfUpper (Function.update v p₀ t)) Y c S h k := by
  have hprod : ∀ (f g : ℝ → ℝ) (s : ℝ),
      (∃ (r₁ : ℝ) (m₁ : ℤ), ∀ t, f t = r₁ + (m₁ : ℝ) * t) →
      (∃ (r₂ : ℝ) (m₂ : ℤ), ∀ t, g t = r₂ + (m₂ : ℝ) * t) →
      IsExpPolyIn c fun t ↦ c ^ f t * s * c ^ g t := by
    rintro f g s ⟨r₁, m₁, hf⟩ ⟨r₂, m₂, hg⟩
    have heq : (fun t ↦ c ^ f t * s * c ^ g t) =
        (fun t ↦ s * c ^ ((r₁ + r₂) + ((m₁ + m₂ : ℤ) : ℝ) * t)) := by
      ext t
      rw [hf t, hg t, mul_right_comm (c ^ _) s (c ^ _), ← Real.rpow_add hc]
      have hexp : r₁ + (m₁ : ℝ) * t + (r₂ + (m₂ : ℝ) * t) =
          r₁ + r₂ + ((m₁ + m₂ : ℤ) : ℝ) * t := by push_cast; ring
      rw [hexp]
      ring
    rw [heq]
    exact isExpPolyIn_smul s (isExpPolyIn_rpow_affine hc (r₁ + r₂) (m₁ + m₂))
  have hneg_aff : ∀ (f : ℝ → ℝ),
      (∃ (r₀ : ℝ) (m : ℤ), ∀ t, f t = r₀ + (m : ℝ) * t) →
      (∃ (r₀ : ℝ) (m : ℤ), ∀ t, -f t = r₀ + (m : ℝ) * t) := by
    rintro f ⟨r₀, m, hf⟩
    exact ⟨-r₀, -m, fun t ↦ by rw [hf t]; push_cast; ring⟩
  simp only [gradRelaxObjOfDist_def, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.mul_apply, entrywisePow_apply, Matrix.neg_apply]
  refine isExpPolyIn_smul 2 (isExpPolyIn_add (isExpPolyIn_add ?_ ?_) (isExpPolyIn_add ?_ ?_))
  · refine isExpPolyIn_sum Finset.univ _ fun j _ ↦ ?_
    simp_rw [Finset.sum_mul]
    refine isExpPolyIn_sum Finset.univ _ fun i _ ↦ ?_
    exact hprod _ _ (S i j) (blockVOfDist_update_affine v p₀ h i)
      (hneg_aff _ (blockUOfDist_update_affine v p₀ j k))
  · refine isExpPolyIn_sum Finset.univ _ fun j _ ↦ ?_
    simp_rw [Finset.sum_mul]
    refine isExpPolyIn_sum Finset.univ _ fun i _ ↦ ?_
    exact hprod _ _ (S i j) (hneg_aff _ (blockVOfDist_update_affine v p₀ h i))
      (blockUOfDist_update_affine v p₀ j k)
  · refine isExpPolyIn_sum Finset.univ _ fun j _ ↦ ?_
    simp_rw [Finset.sum_mul]
    refine isExpPolyIn_sum Finset.univ _ fun i _ ↦ ?_
    exact hprod _ _ (S i j) (blockWOfDist_update_affine v p₀ k i)
      (hneg_aff _ (blockWOfDist_update_affine v p₀ j h))
  · refine isExpPolyIn_sum Finset.univ _ fun j _ ↦ ?_
    simp_rw [Finset.sum_mul]
    refine isExpPolyIn_sum Finset.univ _ fun i _ ↦ ?_
    exact hprod _ _ (S i j) (hneg_aff _ (blockWOfDist_update_affine v p₀ k i))
      (blockWOfDist_update_affine v p₀ j h)

private theorem volume_zero_set_eq_zero_of_expPolySlice {c : ℝ} (hc : 1 < c) :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ),
      Continuous f →
      (∀ (w : Fin n → ℝ) (i : Fin n), IsExpPolyIn c fun t ↦ f (Function.update w i t)) →
      (∃ w₀ : Fin n → ℝ, f w₀ ≠ 0) →
      volume {w : Fin n → ℝ | f w = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro f _ _ ⟨w₀, hw₀⟩
    have hemp : {w : Fin 0 → ℝ | f w = 0} = ∅ := by
      ext w
      rw [Subsingleton.elim w w₀]
      simp [hw₀]
    rw [hemp, measure_empty]
  | succ n ih =>
    intro f hf_cont hf_slice ⟨w₀, hw₀⟩
    let g : (Fin n → ℝ) → ℝ := fun u ↦ f (Fin.cons (w₀ 0) u)
    have hg_cont : Continuous g :=
      hf_cont.comp (continuous_pi fun i ↦
        Fin.cases continuous_const (fun j ↦ continuous_apply j) i)
    have hg_slice : ∀ (u : Fin n → ℝ) (j : Fin n),
        IsExpPolyIn c fun t ↦ g (Function.update u j t) := by
      intro u j
      have hupd : ∀ t : ℝ, (Fin.cons (w₀ 0) (Function.update u j t) : Fin (n + 1) → ℝ) =
          Function.update (Fin.cons (w₀ 0) u : Fin (n + 1) → ℝ) j.succ t := by
        intro t
        ext i
        refine Fin.cases ?_ ?_ i
        · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          rfl
        · intro k
          by_cases hkj : k = j
          · subst hkj
            rw [Function.update_self, Fin.cons_succ, Function.update_self]
          · rw [Function.update_of_ne (Fin.succ_inj.ne.mpr hkj), Fin.cons_succ,
              Function.update_of_ne hkj, Fin.cons_succ]
      have hg_fun : (fun t : ℝ ↦ g (Function.update u j t)) =
          (fun t : ℝ ↦ f (Function.update (Fin.cons (w₀ 0) u : Fin (n + 1) → ℝ) j.succ t)) :=
        funext fun t ↦ congrArg f (hupd t)
      rw [hg_fun]
      exact hf_slice (Fin.cons (w₀ 0) u) j.succ
    have hg_ne : ∃ u₀ : Fin n → ℝ, g u₀ ≠ 0 := by
      refine ⟨Fin.tail w₀, ?_⟩
      dsimp [g]
      rw [Fin.cons_self_tail]
      exact hw₀
    have hg_ae : ∀ᵐ u ∂(volume : Measure (Fin n → ℝ)), g u ≠ 0 := by
      rw [ae_iff]
      simpa [g] using ih g hg_cont hg_slice hg_ne
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let E : Set (ℝ × (Fin n → ℝ)) := {p | f (Fin.cons p.1 p.2) = 0}
    have hE_meas : MeasurableSet E :=
      (isClosed_singleton.preimage (hf_cont.comp (continuous_pi fun i ↦
        Fin.cases continuous_fst
          (fun j ↦ (continuous_apply j).comp continuous_snd) i))).measurableSet
    have hpre : e ⁻¹' E = {w : Fin (n + 1) → ℝ | f w = 0} := by
      ext w
      simp only [mem_preimage, E, mem_ofPred_eq, e]
      have hcons : Fin.cons (w 0) (fun j : Fin n ↦ w j.succ) = w := by
        ext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      change f (Fin.cons (w 0) (fun j : Fin n ↦ w j.succ)) = 0 ↔ f w = 0
      rw [hcons]
    have hprod_zero : (volume.prod (volume : Measure (Fin n → ℝ))) E = 0 := by
      rw [← Measure.prod_swap, Measure.map_apply measurable_swap hE_meas,
        Measure.prod_apply (measurable_swap hE_meas), lintegral_eq_zero_iff
          (measurable_measure_prodMk_left (measurable_swap hE_meas))]
      filter_upwards [hg_ae] with u hu
      have hslice_ep : IsExpPolyIn c fun t : ℝ ↦ f (Fin.cons t u) := by
        have hupd : ∀ t : ℝ, (Fin.cons t u : Fin (n + 1) → ℝ) =
            Function.update (Fin.cons (w₀ 0) u : Fin (n + 1) → ℝ) 0 t := by
          intro t
          ext i
          refine Fin.cases ?_ ?_ i
          · rw [Function.update_self, Fin.cons_zero]
          · intro j
            rw [Function.update_of_ne (Fin.succ_ne_zero j), Fin.cons_succ, Fin.cons_succ]
        have hfun : (fun t : ℝ ↦ f (Fin.cons t u)) =
            (fun t : ℝ ↦ f (Function.update (Fin.cons (w₀ 0) u : Fin (n + 1) → ℝ) 0 t)) :=
          funext fun t ↦ congrArg f (hupd t)
        rw [hfun]
        exact hf_slice (Fin.cons (w₀ 0) u) 0
      obtain ⟨s, a, ha_eq⟩ := hslice_ep
      have ha_ne : ∃ m ∈ s, a m ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hu
        have h0 := ha_eq (w₀ 0)
        dsimp only at h0
        change f (Fin.cons (w₀ 0) u) = 0
        rw [h0]
        exact Finset.sum_eq_zero fun m hm ↦ by simp [hall m hm]
      have hfin : {t : ℝ | f (Fin.cons t u) = 0}.Finite := by
        simp_rw [ha_eq]
        exact finite_zeros_expPoly hc s a (fun m : ℤ ↦ (m : ℝ))
          Int.cast_injective.injOn ha_ne
      have hset : Prod.mk u ⁻¹' (Prod.swap ⁻¹' E) = {t : ℝ | f (Fin.cons t u) = 0} := rfl
      rw [hset]
      exact hfin.measure_zero volume
    rw [← hpre, hmp.measure_preimage hE_meas.nullMeasurableSet]
    exact hprod_zero

private theorem continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    convert h1 using 1
    ext x
    simp [Finset.sum_insert ha]

private theorem continuous_gradRelaxObjOfDist_entry {X Y : Type*} [Fintype X] [LinearOrder X]
    [Fintype Y] [PseudoMetricSpace Y] {c : ℝ} (hc : 0 < c)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) (h : X ⊕ Y) (k : Y ⊕ X) :
    Continuous fun v : {p : X × X // p.1 < p.2} → ℝ ↦
      gradRelaxObjOfDist (symmHollowOfUpper v) Y c S h k := by
  have hsymm : ∀ x₁ x₂ : X,
      Continuous fun v : {p : X × X // p.1 < p.2} → ℝ ↦ symmHollowOfUpper v x₁ x₂ := by
    intro x₁ x₂
    simp only [symmHollowOfUpper_def, Matrix.of_apply]
    split_ifs with h1 h2
    · exact continuous_apply _
    · exact continuous_apply _
    · exact continuous_const
  have hV : ∀ i j, Continuous fun v : {p : X × X // p.1 < p.2} → ℝ ↦
      blockVOfDist (symmHollowOfUpper v) Y i j := by
    rintro (x₁ | y₁) (x₂ | y₂)
    · exact hsymm x₁ x₂
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hU : ∀ i j, Continuous fun v : {p : X × X // p.1 < p.2} → ℝ ↦
      blockUOfDist (symmHollowOfUpper v) Y i j := by
    rintro (y₁ | x₁) (y₂ | x₂)
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact hsymm x₁ x₂
  have hW : ∀ i j, Continuous fun v : {p : X × X // p.1 < p.2} → ℝ ↦
      blockWOfDist (symmHollowOfUpper v) Y i j := by
    rintro (y₁ | x₁) (x₂ | y₂)
    · exact continuous_const
    · exact continuous_const
    · exact hsymm x₁ x₂
    · exact continuous_const
  simp only [gradRelaxObjOfDist_def, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.mul_apply, entrywisePow_apply, Matrix.neg_apply]
  refine continuous_const.mul ((Continuous.add ?_ ?_).add (Continuous.add ?_ ?_))
  · refine continuous_sum_finset Finset.univ _ fun j _ ↦
      (continuous_sum_finset Finset.univ _ fun i _ ↦ ?_).mul
        (continuous_const.rpow (hU j k).neg (fun _ ↦ Or.inl hc.ne'))
    exact (continuous_const.rpow (hV h i) (fun _ ↦ Or.inl hc.ne')).mul continuous_const
  · refine continuous_sum_finset Finset.univ _ fun j _ ↦
      (continuous_sum_finset Finset.univ _ fun i _ ↦ ?_).mul
        (continuous_const.rpow (hU j k) (fun _ ↦ Or.inl hc.ne'))
    exact (continuous_const.rpow (hV h i).neg (fun _ ↦ Or.inl hc.ne')).mul continuous_const
  · refine continuous_sum_finset Finset.univ _ fun j _ ↦
      (continuous_sum_finset Finset.univ _ fun i _ ↦ ?_).mul
        (continuous_const.rpow (hW j h).neg (fun _ ↦ Or.inl hc.ne'))
    exact (continuous_const.rpow (hW k i) (fun _ ↦ Or.inl hc.ne')).mul continuous_const
  · refine continuous_sum_finset Finset.univ _ fun j _ ↦
      (continuous_sum_finset Finset.univ _ fun i _ ↦ ?_).mul
        (continuous_const.rpow (hW j h) (fun _ ↦ Or.inl hc.ne'))
    exact (continuous_const.rpow (hW k i).neg (fun _ ↦ Or.inl hc.ne')).mul continuous_const

/-- Repaired Theorem 3 (`thm:one_minimizer`): when $c > 1$, $\mathbf{S}^* \in \mathcal{S}$
satisfies the row-wise non-degeneracy condition `NonDegenerateGradDiff X Y c S*`, and the
upper-triangular pairwise distances of $X$ are distributed according to a measure $\mu$
absolutely continuous with respect to Lebesgue measure (`volume`), the linear minimization
problem $\min_{\mathbf{D} \in \mathcal{S}} \langle \mathbf{D}, \nabla\sigma_c(\mathbf{S}^*)
\rangle$ has a unique solution almost surely. -/
theorem almostSurely_unique_linearMinimizer_of_nondegenerate
    {X Y : Type*} [Fintype X] [LinearOrder X] [Fintype Y] [PseudoMetricSpace Y]
    {c : ℝ} (hc : 1 < c) {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hS : S ∈ biMappingPolytope X Y) (hnd : NonDegenerateGradDiff X Y c S)
    (μ : Measure ({p : X × X // p.1 < p.2} → ℝ))
    (hμ : μ ≪ volume) :
    μ {v : {p : X × X // p.1 < p.2} → ℝ |
      ¬ {D ∈ biMappingPolytope X Y |
          IsMinOn (fun M ↦ frobInner M (gradRelaxObjOfDist (symmHollowOfUpper v) Y c S))
            (biMappingPolytope X Y) D}.Subsingleton} = 0 := by
  classical
  have hc_pos : 0 < c := zero_lt_one.trans hc
  let P := {p : X × X // p.1 < p.2}
  let eP : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let eqv := MeasurableEquiv.piCongrLeft (fun _ : P ↦ ℝ) eP
  have hmp : MeasurePreserving eqv volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : P ↦ ℝ) eP
  let badPair : (X ⊕ Y) × (Y ⊕ X) × (Y ⊕ X) → Set (P → ℝ) := fun q ↦
    {v | gradRelaxObjOfDist (symmHollowOfUpper v) Y c S q.1 q.2.1 =
      gradRelaxObjOfDist (symmHollowOfUpper v) Y c S q.1 q.2.2}
  let idx : Finset ((X ⊕ Y) × (Y ⊕ X) × (Y ⊕ X)) :=
    Finset.univ.filter fun q ↦ ActiveCol q.1 q.2.1 ∧ ActiveCol q.1 q.2.2 ∧ q.2.1 ≠ q.2.2
  have hbad_pair_zero : ∀ q ∈ idx, volume (badPair q) = 0 := by
    intro ⟨h, k, l⟩ hq
    simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨hk, hl, hne⟩
    obtain ⟨dX₀, hsymm₀, hdiag₀, hdiff₀⟩ := hnd h k l hk hl hne
    let v₀ : P → ℝ := fun p ↦ dX₀ p.1.1 p.1.2
    have hv₀_eq : symmHollowOfUpper v₀ = dX₀ := (eq_symmHollowOfUpper hsymm₀ hdiag₀).symm
    let diffFn : (P → ℝ) → ℝ := fun v ↦
      gradRelaxObjOfDist (symmHollowOfUpper v) Y c S h k -
        gradRelaxObjOfDist (symmHollowOfUpper v) Y c S h l
    have hdiff_cont : Continuous diffFn :=
      (continuous_gradRelaxObjOfDist_entry hc_pos S h k).sub
        (continuous_gradRelaxObjOfDist_entry hc_pos S h l)
    let fFin : (Fin (Fintype.card P) → ℝ) → ℝ := fun w ↦ diffFn (eqv w)
    have heqv_eq : (eqv : (Fin (Fintype.card P) → ℝ) → (P → ℝ)) = fun w p ↦ w (eP.symm p) := by
      ext w p
      simp [eqv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hfFin_cont : Continuous fFin := by
      change Continuous (diffFn ∘ (eqv : (Fin (Fintype.card P) → ℝ) → (P → ℝ)))
      rw [heqv_eq]
      exact hdiff_cont.comp (continuous_pi fun p ↦ continuous_apply (eP.symm p))
    have hfFin_slice : ∀ (w : Fin (Fintype.card P) → ℝ) (i : Fin (Fintype.card P)),
        IsExpPolyIn c fun t ↦ fFin (Function.update w i t) := by
      intro w i
      have hupd : ∀ t : ℝ, eqv (Function.update w i t) =
          Function.update (eqv w) (eP i) t := by
        intro t
        ext p
        rw [heqv_eq]
        dsimp only
        by_cases hp : p = eP i
        · subst hp; simp
        · have hne' : eP.symm p ≠ i := fun h1 ↦ hp (eP.symm_apply_eq.mp h1)
          simp [hp, hne']
      have hfun : (fun t : ℝ ↦ fFin (Function.update w i t)) =
          (fun t : ℝ ↦ diffFn (Function.update (eqv w) (eP i) t)) :=
        funext fun t ↦ congrArg diffFn (hupd t)
      rw [hfun]
      exact isExpPolyIn_sub
        (isExpPolyIn_gradRelaxObjOfDist_entry hc_pos S (eqv w) (eP i) h k)
        (isExpPolyIn_gradRelaxObjOfDist_entry hc_pos S (eqv w) (eP i) h l)
    have hfFin_ne : ∃ w₀ : Fin (Fintype.card P) → ℝ, fFin w₀ ≠ 0 := by
      refine ⟨eqv.symm v₀, ?_⟩
      dsimp [fFin, diffFn]
      rw [eqv.apply_symm_apply, hv₀_eq]
      exact sub_ne_zero.mpr hdiff₀
    have hbad_meas : MeasurableSet (badPair (h, k, l)) :=
      (isClosed_eq (continuous_gradRelaxObjOfDist_entry hc_pos S h k)
        (continuous_gradRelaxObjOfDist_entry hc_pos S h l)).measurableSet
    have hpre : eqv ⁻¹' badPair (h, k, l) = {w : Fin (Fintype.card P) → ℝ | fFin w = 0} := by
      ext w
      simp [badPair, fFin, diffFn, sub_eq_zero]
    rw [← hmp.measure_preimage hbad_meas.nullMeasurableSet, hpre]
    exact volume_zero_set_eq_zero_of_expPolySlice hc (Fintype.card P) fFin hfFin_cont
      hfFin_slice hfFin_ne
  have hsub : {v : P → ℝ |
      ¬ {D ∈ biMappingPolytope X Y |
          IsMinOn (fun M ↦ frobInner M (gradRelaxObjOfDist (symmHollowOfUpper v) Y c S))
            (biMappingPolytope X Y) D}.Subsingleton} ⊆ ⋃ q ∈ idx, badPair q := by
    intro v hv
    rw [mem_ofPred_eq] at hv
    by_contra hnot_mem
    simp only [mem_iUnion, exists_prop, not_exists, not_and] at hnot_mem
    apply hv
    refine subsingleton_linearMinimizers_of_strictRowMin_matrix
      (gradRelaxObjOfDist (symmHollowOfUpper v) Y c S) fun h ↦ ?_
    let actCols : Finset (Y ⊕ X) := Finset.univ.filter fun j ↦ ActiveCol h j
    have hact_ne : actCols.Nonempty := by
      rcases h with x | y
      · have hsum : ∑ y : Y, S (Sum.inl x) (Sum.inl y) = 1 :=
          sum_inl_inl_eq_one_of_mem_biMappingPolytope hS x
        have hY : Nonempty Y := by
          by_contra hempty
          rw [not_nonempty_iff] at hempty
          simp at hsum
        obtain ⟨y₀⟩ := hY
        exact ⟨Sum.inl y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, activeCol_inl_inl x y₀⟩⟩
      · have hsum : ∑ x : X, S (Sum.inr y) (Sum.inr x) = 1 :=
          sum_inr_inr_eq_one_of_mem_biMappingPolytope hS y
        have hX : Nonempty X := by
          by_contra hempty
          rw [not_nonempty_iff] at hempty
          simp at hsum
        obtain ⟨x₀⟩ := hX
        exact ⟨Sum.inr x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, activeCol_inr_inr y x₀⟩⟩
    obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image actCols
      (fun j ↦ gradRelaxObjOfDist (symmHollowOfUpper v) Y c S h j) hact_ne
    have hj₀_act : ActiveCol h j₀ := (Finset.mem_filter.mp hj₀_mem).2
    refine ⟨j₀, hj₀_act, fun j hj_act hj_ne ↦ ?_⟩
    have hle := hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_act⟩)
    have hq_mem : (h, j₀, j) ∈ idx :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_act, hj_act, hj_ne.symm⟩
    have hne_val : gradRelaxObjOfDist (symmHollowOfUpper v) Y c S h j₀ ≠
        gradRelaxObjOfDist (symmHollowOfUpper v) Y c S h j :=
      hnot_mem (h, j₀, j) hq_mem
    exact lt_of_le_of_ne hle hne_val
  exact hμ (le_zero_iff.mp ((measure_mono hsub).trans
    ((measure_biUnion_null_iff idx.countable_toSet).mpr hbad_pair_zero).le))

/-- Second-order optimality set triviality: when $\mathbf{S}^* \in \mathcal{S}$ belongs to
$\argmin_{\mathbf{S} \in \mathcal{S}} \langle \mathbf{S}, \nabla\sigma_c(\mathbf{S}^*) \rangle$
and that linear minimizer set is a subsingleton, the reduced constraint set
$\argmin_{\mathbf{S} \in \mathcal{S}} \langle \mathbf{S}, \nabla\sigma_c(\mathbf{S}^*) \rangle
\setminus \{\mathbf{S}^*\}$ is empty, so the second-order optimality condition holds vacuously. -/
theorem secondOrderSet_empty_of_subsingleton [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S ∈ biMappingPolytope X Y)
    (hstat : IsMinOn (fun D ↦ frobInner D (gradRelaxObj X Y c S)) (biMappingPolytope X Y) S)
    (hsub : {D ∈ biMappingPolytope X Y |
      IsMinOn (fun D ↦ frobInner D (gradRelaxObj X Y c S))
        (biMappingPolytope X Y) D}.Subsingleton) :
    {D ∈ biMappingPolytope X Y |
      IsMinOn (fun D ↦ frobInner D (gradRelaxObj X Y c S))
        (biMappingPolytope X Y) D} \ {S} = ∅ := by
  ext D
  rw [Set.mem_sdiff, Set.mem_singleton_iff]
  simp only [mem_empty_iff_false, iff_false, not_and, not_not]
  intro hD
  exact hsub hD ⟨hS, hstat⟩

/-- Non-vacuity witness for `NonDegenerateGradDiff` and
`almostSurely_unique_linearMinimizer_of_nondegenerate`: on $X = \mathrm{Bool}, Y = \mathrm{Bool}$
at $c = 2$, the asymmetric interior matrix with diagonal entries $3/4$ and off-diagonal entries
$1/4$ lies in $\mathcal{S}$ and satisfies `NonDegenerateGradDiff`. -/
theorem nonDegenerateGradDiff_bool_witness :
    let _ : MetricSpace Bool :=
      { dist := fun a b ↦ if a = b then 0 else 1
        dist_self := fun _ ↦ by simp
        dist_comm := fun _ _ ↦ by simp [eq_comm]
        dist_triangle := fun a b c ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num
        eq_of_dist_eq_zero := fun {a b} h ↦ by by_contra hne; simp [hne] at h }
    let F : Matrix Bool Bool ℝ :=
      Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else 1 / 4
    let S : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) ℝ := blockMatrixOfPair F F
    S ∈ biMappingPolytope Bool Bool ∧
      NonDegenerateGradDiff Bool Bool 2 S := by
  intro instM F S
  refine ⟨(blockMatrixOfPair_mem_biMappingPolytope_iff F F).mpr ?_, ?_⟩
  · refine ⟨fun i j ↦ by dsimp [F]; split_ifs <;> norm_num,
      fun i j ↦ by dsimp [F]; split_ifs <;> norm_num,
      fun i ↦ by fin_cases i <;> simp [F] <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [F] <;> norm_num⟩
  · rw [nonDegenerateGradDiff_def]
    intro h k l hk hl hkl
    refine ⟨distMatrix Bool, distMatrix_transpose Bool, fun x ↦ by simp [distMatrix_apply], ?_⟩
    rw [gradRelaxObjOfDist_distMatrix]
    have hpow0 : (2 : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero 2
    have hpow1 : (2 : ℝ) ^ (1 : ℝ) = 2 := Real.rpow_one 2
    have hpow_neg1 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_one]; norm_num
    have hinl : ∀ a b : Bool,
        gradRelaxObj Bool Bool 2 S (Sum.inl a) (Sum.inl b) = if a = b then 33 else 35 := by
      intro a b
      simp only [gradRelaxObj_def, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
        Matrix.transpose_apply, Matrix.mul_apply, entrywisePow_apply, Matrix.neg_apply,
        Fintype.sum_sum_type, Fintype.sum_bool, S, F, blockMatrixOfPair_inl_inl,
        blockMatrixOfPair_inl_inr, blockMatrixOfPair_inr_inl, blockMatrixOfPair_inr_inr,
        blockV_inl_inl, blockV_inl_inr, blockU_inl_inl, blockU_inr_inl,
        blockW_inl_inl, blockW_inl_inr, blockW_inr_inl, Matrix.of_apply, dist, instM]
      fin_cases a <;> fin_cases b <;> simp [hpow0, hpow1, hpow_neg1] <;> norm_num
    have hinr : ∀ a b : Bool,
        gradRelaxObj Bool Bool 2 S (Sum.inr a) (Sum.inr b) = if a = b then 33 else 35 := by
      intro a b
      simp only [gradRelaxObj_def, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
        Matrix.transpose_apply, Matrix.mul_apply, entrywisePow_apply, Matrix.neg_apply,
        Fintype.sum_sum_type, Fintype.sum_bool, S, F, blockMatrixOfPair_inl_inl,
        blockMatrixOfPair_inl_inr, blockMatrixOfPair_inr_inl, blockMatrixOfPair_inr_inr,
        blockV_inr_inl, blockV_inr_inr, blockU_inl_inr, blockU_inr_inr,
        blockW_inl_inr, blockW_inr_inl, blockW_inr_inr, Matrix.of_apply, dist, instM]
      fin_cases a <;> fin_cases b <;> simp [hpow0, hpow1, hpow_neg1] <;> norm_num
    rcases h with a | a <;> rcases k with b | b <;> rcases l with c' | c'
    · simp only [Sum.inl.injEq, ne_eq] at hkl
      rw [hinl a b, hinl a c']
      fin_cases a <;> fin_cases b <;> fin_cases c' <;> simp at hkl ⊢
    · simp at hl
    · simp at hk
    · simp at hk
    · simp at hk
    · simp at hk
    · simp at hl
    · simp only [Sum.inr.injEq, ne_eq] at hkl
      rw [hinr a b, hinr a c']
      fin_cases a <;> fin_cases b <;> fin_cases c' <;> simp at hkl ⊢

end StationaryPoints

end Papers.arxiv_2307_13660

end
