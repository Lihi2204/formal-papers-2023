module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Chlumsky-Harttmann, Marie Schmidt,
   and Anita Schöbel, "Approaches for Biobjective Integer Linear Robust Optimization",
   arXiv:2311.01883 (v1), https://arxiv.org/abs/2311.01883. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2311_01883.DichotomicMinmax
public import Papers.arxiv_2311_01883.MOA

/-!
# Multiobjective Optimizer's Approach with Dualization (DA)

This module formalizes Section 5.3 and the mathematical remarks of
Section 6 of Chlumsky-Harttmann, Schmidt, and Schöbel,
*Approaches for Biobjective Integer Linear Robust Optimization* (`arXiv:2311.01883v1`), covering:

1. **Bilinear objectives over polyhedral uncertainty sets and LP dual reformulation
   (`\label{lem:Duality2}`, `\eqref{eq:DualityIdentity-VAR2+}`)**:
   `IsBilinearObj`, `isBROPolytopeObj_of_bilinear`, `IsDualMultiplierFeasible`,
   `dualWeightedObj`, `dualProjectedObj`, `IsDualizedScalarizedOptimal`, single-coordinate LP
   strong duality `lem_duality2_coord`, objective identity
   `dualProjectedObj_eq_weightedRobustObj`, and the complete `p`-objective equivalence
   `lem_duality2` between `P(U, lam)` and `D(U, lam)`.
2. **Multiobjective optimizer's approach with dualization**:
   `IsDualizationInit`, `IsDualizationStep`, `IsDualizationRun` (with the repaired
   `x^R`-consistent initialization), reduction to `IsDichotomicRun`, correctness theorem
   `lem_correctnessDualityAlgorithm`, existence theorem `exists_dualizationRun_of_bilinear`, and
   a concrete worked witness `exists_nontrivial_dualization_witness`.
3. **Section 6 instance-structure properties**:
   `zero_trivial_minimizer_of_bilinear` (explaining why `0 ∈ X` and `0 ∈ U` makes `x = 0` a
   trivial minimizer for bilinear objectives) and `closedBall_subset_matrixPolyhedron_of_norm_rhs`
   (the Euclidean ball containment guarantee `d_j = C_j^t xi_0 + d̃_j ‖C_j‖_2` with `d̃_j ≥ 50`).

## Main declarations

- **Dualization reformulation**:
  `Papers.arxiv_2311_01883.IsBilinearObj`,
  `Papers.arxiv_2311_01883.isBROPolytopeObj_of_bilinear`,
  `Papers.arxiv_2311_01883.IsDualMultiplierFeasible`,
  `Papers.arxiv_2311_01883.dualWeightedObj`,
  `Papers.arxiv_2311_01883.dualProjectedObj`,
  `Papers.arxiv_2311_01883.IsDualizedScalarizedOptimal`,
  `Papers.arxiv_2311_01883.lem_duality2_coord`,
  `Papers.arxiv_2311_01883.dualProjectedObj_eq_weightedRobustObj`,
  `Papers.arxiv_2311_01883.lem_duality2`.
- **Dualization dichotomic algorithm**:
  `Papers.arxiv_2311_01883.IsDualizationInit`,
  `Papers.arxiv_2311_01883.IsDualizationStep`,
  `Papers.arxiv_2311_01883.IsDualizationRun`,
  `Papers.arxiv_2311_01883.IsDualizationRun.isDichotomicRun`,
  `Papers.arxiv_2311_01883.lem_correctnessDualityAlgorithm`,
  `Papers.arxiv_2311_01883.exists_dualizationRun_of_bilinear`,
  `Papers.arxiv_2311_01883.exists_nontrivial_dualization_witness`.
- **Section 6 instance-construction propositions**:
  `Papers.arxiv_2311_01883.zero_trivial_minimizer_of_bilinear`,
  `Papers.arxiv_2311_01883.closedBall_subset_matrixPolyhedron_of_norm_rhs`.

## Source correspondence

Anchored to `arXiv:2311.01883` file
`ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Sections `\label{sec:dualize}` and
`\label{sec:NumericalResults}`:

- `\label{lem:Duality2}` and `\eqref{eq:DualityIdentity-VAR2+}`:
  `Papers.arxiv_2311_01883.lem_duality2_coord`,
  `Papers.arxiv_2311_01883.dualProjectedObj_eq_weightedRobustObj`,
  `Papers.arxiv_2311_01883.lem_duality2`.
- `\label{algo:dichotomic_with_dual}` and `\label{lem:CorrectnessDualityAlgorithm}`:
  `Papers.arxiv_2311_01883.IsDualizationInit`,
  `Papers.arxiv_2311_01883.IsDualizationStep`,
  `Papers.arxiv_2311_01883.IsDualizationRun`,
  `Papers.arxiv_2311_01883.lem_correctnessDualityAlgorithm`,
  `Papers.arxiv_2311_01883.exists_dualizationRun_of_bilinear`.
- Section `\label{sec:NumericalResults}` (`L2747–2749` and `L2773–2784`):
  `Papers.arxiv_2311_01883.zero_trivial_minimizer_of_bilinear`,
  `Papers.arxiv_2311_01883.closedBall_subset_matrixPolyhedron_of_norm_rhs`.

## Formalization Notes

In `arXiv:2311.01883v1`, Algorithm `\label{algo:dichotomic_with_dual}` line 7 (`L2642`) writes
`y^R := (g_{(1,0)}(x^L), eps_2)^t`, reusing `x^L` in place of the right lexicographic solution
`x^R` computed on line 6 (`L2641`). If `x^L` is used when `g_{(1,0)}(x^L) < g_{(1,0)}(x^R)`, `y^R`
need not even belong to `f^U(X)` (see `Papers/arxiv_2311_01883/ErrataCounterexamples.lean`).
`IsDualizationInit` uses the consistent right-endpoint image `y^R := (g_{(1,0)}(x^R), eps_2)^t`,
preserving Lemma `\label{lem:CorrectnessDualityAlgorithm}`.
-/

public section

namespace Papers.arxiv_2311_01883

open Multiobjective Set
open scoped Matrix

/-! ### Bilinear objectives over polyhedral uncertainty sets (`lem:Duality2`) -/

section DualityReformulation

private lemma continuous_dotProduct_const {m : ℕ} (b : Fin m → ℝ) :
    Continuous (fun xi : Fin m → ℝ ↦ b ⬝ᵥ xi) := by
  have hlin : IsLinearMap ℝ (fun xi : Fin m → ℝ ↦ b ⬝ᵥ xi) :=
    { map_add := dotProduct_add b
      map_smul := fun c x ↦ by rw [dotProduct_smul, smul_eq_mul] }
  exact hlin.mk'.continuous_of_finiteDimensional

/-- Objective family `f(x, xi)_i = chat_i(x)^t xi` linear in `xi` for each `x`. -/
@[expose] def IsBilinearObj {p n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ)
    (chat : (Fin n → ℝ) → Fin p → Fin m → ℝ) : Prop :=
  ∀ (x : Fin n → ℝ) (xi : Fin m → ℝ) (i : Fin p), f x xi i = chat x i ⬝ᵥ xi

/-- Definitional equality for `Papers.arxiv_2311_01883.IsBilinearObj`. -/
theorem isBilinearObj_def {p n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ)
    (chat : (Fin n → ℝ) → Fin p → Fin m → ℝ) :
    IsBilinearObj f chat = ∀ x xi i, f x xi i = chat x i ⬝ᵥ xi := rfl

/-- Characterization of `Papers.arxiv_2311_01883.IsBilinearObj`. -/
@[simp, grind =]
theorem isBilinearObj_iff {p n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ)
    (chat : (Fin n → ℝ) → Fin p → Fin m → ℝ) :
    IsBilinearObj f chat ↔ ∀ x xi i, f x xi i = chat x i ⬝ᵥ xi := .rfl

/-- Any bilinear objective `f_i(x, xi) = (M_i *ᵥ x) ⬝ᵥ xi` satisfies `IsBROPolytopeObj` on any
feasible set `X` and
uncertainty set `U`. -/
theorem isBROPolytopeObj_of_bilinear {n m : ℕ} {X : Set (Fin n → ℝ)} {U : Set (Fin m → ℝ)}
    (M : Fin 2 → Matrix (Fin m) (Fin n) ℝ) :
    IsBROPolytopeObj X U (fun x xi i ↦ (M i *ᵥ x) ⬝ᵥ xi) := by
  rw [isBROPolytopeObj_iff]
  refine ⟨fun xi _ i ↦ ?_, fun x _ i ↦ ⟨?_, ?_⟩⟩
  · exact
      { map_add := fun x y ↦ by rw [Matrix.mulVec_add, add_dotProduct]
        map_smul := fun c x ↦ by rw [Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul] }
  · have hconv : ConvexOn ℝ (convexHull ℝ U) (fun xi : Fin m → ℝ ↦ (M i *ᵥ x) ⬝ᵥ xi) :=
      ⟨convex_convexHull ℝ U, fun xi _ eta _ a b _ _ _ ↦ by
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        exact le_rfl⟩
    exact hconv.quasiconvexOn
  · exact (continuous_dotProduct_const (M i *ᵥ x)).continuousOn

/-- Dual-multiplier feasibility `C^t *ᵥ pi^(i) = chat_i(x)` and `pi^(i) ≥ 0` for `i = 1, ..., p`
in `D(U, lam)`. -/
@[expose] def IsDualMultiplierFeasible {p m' m n : ℕ} (C : Matrix (Fin m') (Fin m) ℝ)
    (chat : (Fin n → ℝ) → Fin p → Fin m → ℝ) (x : Fin n → ℝ)
    (pi : Fin p → Fin m' → ℝ) : Prop :=
  ∀ i : Fin p, LinearProgramming.IsPrimalFeasible Cᵀ (chat x i) (pi i)

/-- Definitional equality for `Papers.arxiv_2311_01883.IsDualMultiplierFeasible`. -/
theorem isDualMultiplierFeasible_def {p m' m n : ℕ} (C : Matrix (Fin m') (Fin m) ℝ)
    (chat : (Fin n → ℝ) → Fin p → Fin m → ℝ) (x : Fin n → ℝ)
    (pi : Fin p → Fin m' → ℝ) :
    IsDualMultiplierFeasible C chat x pi =
      ∀ i : Fin p, LinearProgramming.IsPrimalFeasible Cᵀ (chat x i) (pi i) := rfl

/-- Coordinatewise characterization of `Papers.arxiv_2311_01883.IsDualMultiplierFeasible`. -/
@[simp, grind =]
theorem isDualMultiplierFeasible_iff {p m' m n : ℕ} (C : Matrix (Fin m') (Fin m) ℝ)
    (chat : (Fin n → ℝ) → Fin p → Fin m → ℝ) (x : Fin n → ℝ)
    (pi : Fin p → Fin m' → ℝ) :
    IsDualMultiplierFeasible C chat x pi ↔
      ∀ i : Fin p, Cᵀ *ᵥ pi i = chat x i ∧ 0 ≤ pi i :=
  forall_congr' fun _ ↦ LinearProgramming.isPrimalFeasible_iff

/-- Dualized weighted objective `d^t * ∑ i, lam_i • pi^(i)` in `D(U, lam)`.
-/
@[expose] def dualWeightedObj {p m' : ℕ} (d : Fin m' → ℝ) (lam : Fin p → ℝ)
    (pi : Fin p → Fin m' → ℝ) : ℝ :=
  d ⬝ᵥ ∑ i : Fin p, lam i • pi i

/-- Definitional equality for `Papers.arxiv_2311_01883.dualWeightedObj`. -/
theorem dualWeightedObj_def {p m' : ℕ} (d : Fin m' → ℝ) (lam : Fin p → ℝ)
    (pi : Fin p → Fin m' → ℝ) :
    dualWeightedObj d lam pi = d ⬝ᵥ ∑ i : Fin p, lam i • pi i := rfl

/-- Expansion of `dualWeightedObj` as a weighted sum `∑ i, lam i * (d ⬝ᵥ pi i)`. -/
@[simp, grind =]
theorem dualWeightedObj_eq_sum {p m' : ℕ} (d : Fin m' → ℝ) (lam : Fin p → ℝ)
    (pi : Fin p → Fin m' → ℝ) :
    dualWeightedObj d lam pi = ∑ i : Fin p, lam i * (d ⬝ᵥ pi i) := by
  simp [dualWeightedObj, dotProduct_sum, dotProduct_smul, smul_eq_mul]

/-- Projected dual objective `g_lam(x)` of `\bar{D}(U, lam)`. -/
@[expose] noncomputable def dualProjectedObj {p m' m n : ℕ} (C : Matrix (Fin m') (Fin m) ℝ)
    (d : Fin m' → ℝ) (chat : (Fin n → ℝ) → Fin p → Fin m → ℝ) (lam : Fin p → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ pi : Fin p → Fin m' → ℝ,
    IsDualMultiplierFeasible C chat x pi ∧ v = dualWeightedObj d lam pi}

/-- Definitional equality for `Papers.arxiv_2311_01883.dualProjectedObj`. -/
theorem dualProjectedObj_def {p m' m n : ℕ} (C : Matrix (Fin m') (Fin m) ℝ)
    (d : Fin m' → ℝ) (chat : (Fin n → ℝ) → Fin p → Fin m → ℝ) (lam : Fin p → ℝ)
    (x : Fin n → ℝ) :
    dualProjectedObj C d chat lam x =
      sInf {v : ℝ | ∃ pi : Fin p → Fin m' → ℝ,
        IsDualMultiplierFeasible C chat x pi ∧ v = dualWeightedObj d lam pi} := rfl

/-- Joint optimality of `(xStar, piStar)` for the dualized scalarized problem `D(U, lam)`. -/
@[expose] def IsDualizedScalarizedOptimal {p m' m n : ℕ} (X : Set (Fin n → ℝ))
    (C : Matrix (Fin m') (Fin m) ℝ) (d : Fin m' → ℝ)
    (chat : (Fin n → ℝ) → Fin p → Fin m → ℝ) (lam : Fin p → ℝ)
    (xStar : Fin n → ℝ) (piStar : Fin p → Fin m' → ℝ) : Prop :=
  xStar ∈ X ∧ IsDualMultiplierFeasible C chat xStar piStar ∧
  ∀ x ∈ X, ∀ pi : Fin p → Fin m' → ℝ,
    IsDualMultiplierFeasible C chat x pi →
    dualWeightedObj d lam piStar ≤ dualWeightedObj d lam pi

/-- Definitional equality for `Papers.arxiv_2311_01883.IsDualizedScalarizedOptimal`. -/
theorem isDualizedScalarizedOptimal_def {p m' m n : ℕ} (X : Set (Fin n → ℝ))
    (C : Matrix (Fin m') (Fin m) ℝ) (d : Fin m' → ℝ)
    (chat : (Fin n → ℝ) → Fin p → Fin m → ℝ) (lam : Fin p → ℝ)
    (xStar : Fin n → ℝ) (piStar : Fin p → Fin m' → ℝ) :
    IsDualizedScalarizedOptimal X C d chat lam xStar piStar =
      (xStar ∈ X ∧ IsDualMultiplierFeasible C chat xStar piStar ∧
        ∀ x ∈ X, ∀ pi : Fin p → Fin m' → ℝ,
          IsDualMultiplierFeasible C chat x pi →
          dualWeightedObj d lam piStar ≤ dualWeightedObj d lam pi) := rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsDualizedScalarizedOptimal`. -/
@[simp, grind =]
theorem isDualizedScalarizedOptimal_iff {p m' m n : ℕ} {X : Set (Fin n → ℝ)}
    {C : Matrix (Fin m') (Fin m) ℝ} {d : Fin m' → ℝ}
    {chat : (Fin n → ℝ) → Fin p → Fin m → ℝ} {lam : Fin p → ℝ}
    {xStar : Fin n → ℝ} {piStar : Fin p → Fin m' → ℝ} :
    IsDualizedScalarizedOptimal X C d chat lam xStar piStar ↔
      xStar ∈ X ∧ IsDualMultiplierFeasible C chat xStar piStar ∧
        ∀ x ∈ X, ∀ pi : Fin p → Fin m' → ℝ,
          IsDualMultiplierFeasible C chat x pi →
          dualWeightedObj d lam piStar ≤ dualWeightedObj d lam pi := .rfl

/-- Single-coordinate LP strong duality (`\eqref{eq:DualityMinIsMax+}`,
`\eqref{eq:DualityIdentity-VAR2+}`): over a nonempty compact polyhedron
`U = Matrix.matrixPolyhedron C d`, `min {d^t pi | C^t pi = b, pi ≥ 0}` attains optimality with
value `max_{xi ∈ U} b^t xi`, and every optimal multiplier `piStar` satisfies
`d^t piStar = max_{xi ∈ U} b^t xi`. -/
theorem lem_duality2_coord {m' m : ℕ} {C : Matrix (Fin m') (Fin m) ℝ} {d : Fin m' → ℝ}
    (hU_ne : (Matrix.matrixPolyhedron C d).Nonempty)
    (hU_comp : IsCompact (Matrix.matrixPolyhedron C d)) (b : Fin m → ℝ) :
    (∃ piStar : Fin m' → ℝ,
      LinearProgramming.IsPrimalOptimal Cᵀ b d piStar ∧
      d ⬝ᵥ piStar = sSup ((fun xi ↦ b ⬝ᵥ xi) '' Matrix.matrixPolyhedron C d)) ∧
    (∀ {piStar : Fin m' → ℝ},
      LinearProgramming.IsPrimalOptimal Cᵀ b d piStar →
      d ⬝ᵥ piStar = sSup ((fun xi ↦ b ⬝ᵥ xi) '' Matrix.matrixPolyhedron C d)) := by
  let U := Matrix.matrixPolyhedron C d
  have hcont_b : Continuous (fun xi : Fin m → ℝ ↦ b ⬝ᵥ xi) := continuous_dotProduct_const b
  have himg_comp : IsCompact ((fun xi ↦ b ⬝ᵥ xi) '' U) := hU_comp.image hcont_b
  have himg_ne : ((fun xi ↦ b ⬝ᵥ xi) '' U).Nonempty := hU_ne.image _
  let M := sSup ((fun xi ↦ b ⬝ᵥ xi) '' U)
  have hM_mem : M ∈ (fun xi ↦ b ⬝ᵥ xi) '' U :=
    himg_comp.isClosed.csSup_mem himg_ne himg_comp.bddAbove
  obtain ⟨xiMax, hxiMax_U, hxiMax_eq⟩ := hM_mem
  have hDual_iff : ∀ xi : Fin m → ℝ, LinearProgramming.IsDualFeasible Cᵀ d xi ↔ xi ∈ U :=
    fun xi ↦ by rw [LinearProgramming.isDualFeasible_iff, Matrix.transpose_transpose]; rfl
  have hbound : ∀ xi ∈ U, b ⬝ᵥ xi ≤ M := fun xi hxi ↦
    le_csSup himg_comp.bddAbove ⟨xi, hxi, rfl⟩
  obtain ⟨pi0, hpi0_nonneg, hpi0_eq, _⟩ :=
    (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hU_ne b M).mp hbound
  have hP_feas : ∃ pi, LinearProgramming.IsPrimalFeasible Cᵀ b pi := ⟨pi0, hpi0_eq, hpi0_nonneg⟩
  have hD_feas : ∃ xi, LinearProgramming.IsDualFeasible Cᵀ d xi :=
    ⟨xiMax, (hDual_iff xiMax).mpr hxiMax_U⟩
  obtain ⟨piOpt, xiOpt, hpiOpt, hxiOpt, hgap⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP_feas hD_feas
  have hxiOpt_U : xiOpt ∈ U := (hDual_iff xiOpt).mp hxiOpt.isDualFeasible
  have hM_eq : b ⬝ᵥ xiOpt = M := le_antisymm (hbound xiOpt hxiOpt_U)
    (hxiMax_eq ▸ hxiOpt.dotProduct_le ((hDual_iff xiMax).mpr hxiMax_U))
  refine ⟨⟨piOpt, hpiOpt, hgap.trans hM_eq⟩, fun {piStar} hpiStar ↦ ?_⟩
  have h1 := hpiStar.le_dotProduct hpiOpt.isPrimalFeasible
  have h2 := hpiOpt.le_dotProduct hpiStar.isPrimalFeasible
  linarith [hgap.trans hM_eq]

/-- Objective coincidence `g_lam(x) = lam^t f^U(x)` for every `x` and `lam ≥ 0`
(`\label{lem:Duality2}`, equation `g_lam(x) = lam^t f^U(x)`). -/
theorem dualProjectedObj_eq_weightedRobustObj {p m' m n : ℕ}
    {C : Matrix (Fin m') (Fin m) ℝ} {d : Fin m' → ℝ}
    (hU_ne : (Matrix.matrixPolyhedron C d).Nonempty)
    (hU_comp : IsCompact (Matrix.matrixPolyhedron C d))
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ}
    {chat : (Fin n → ℝ) → Fin p → Fin m → ℝ}
    (hf : IsBilinearObj f chat) {lam : Fin p → ℝ} (hlam : 0 ≤ lam) (x : Fin n → ℝ) :
    dualProjectedObj C d chat lam x =
      ∑ i : Fin p, lam i * robustObj f (Matrix.matrixPolyhedron C d) x i := by
  let U := Matrix.matrixPolyhedron C d
  have hex : ∀ i : Fin p, ∃ pi_i : Fin m' → ℝ,
      LinearProgramming.IsPrimalOptimal Cᵀ (chat x i) d pi_i ∧
      d ⬝ᵥ pi_i = robustObj f U x i := fun i ↦ by
    obtain ⟨⟨pi_i, hpi_opt, hpi_val⟩, -⟩ := lem_duality2_coord hU_ne hU_comp (chat x i)
    refine ⟨pi_i, hpi_opt, ?_⟩
    rw [hpi_val, robustObj_apply]
    congr 1; ext v
    simp only [Set.mem_image]
    exact exists_congr fun xi ↦ and_congr_right fun _ ↦ by rw [hf x xi i]
  choose piOpt hpiOpt_opt hpiOpt_val using hex
  let S := {v : ℝ | ∃ pi : Fin p → Fin m' → ℝ,
    IsDualMultiplierFeasible C chat x pi ∧ v = dualWeightedObj d lam pi}
  have hleast : IsLeast S (∑ i : Fin p, lam i * robustObj f U x i) := by
    refine ⟨⟨piOpt, fun i ↦ (hpiOpt_opt i).isPrimalFeasible, ?_⟩, ?_⟩
    · rw [dualWeightedObj_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hpiOpt_val i]
    · rintro v ⟨pi, hpi, rfl⟩
      rw [dualWeightedObj_eq_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam i)
      rw [← hpiOpt_val i]
      exact (hpiOpt_opt i).le_dotProduct (hpi i)
  exact hleast.csInf_eq

/-- **Dualization reformulation (`\label{lem:Duality2}`, `\eqref{eq:DualityIdentity-VAR2+}`)**:
for a nonempty compact polyhedron `U = Matrix.matrixPolyhedron C d` and bilinear objectives
`f_i(x, xi) = chat_i(x)^t xi` (`i = 1, ..., p`) with `lam ≥ 0`:

1. `xStar ∈ X` is optimal for `P(U, lam)` (`min_{x ∈ X} lam^t f^U(x)`) if and only if there exist
   multipliers `piStar : Fin p → Fin m' → ℝ` such that `(xStar, piStar)` is optimal for
   `D(U, lam)`.
2. For any fixed `x` and any optimal multiplier tuple `piStar` of the inner dualized problem
   `min {d^t ∑ i, lam_i pi^(i) | C^t pi^(i) = chat_i(x), pi^(i) ≥ 0}`, the optimal value equals
   `lam^t f^U(x)` and for every `i` with `0 < lam i`,
   `d^t piStar^(i) = max_{xi ∈ U} chat_i(x)^t xi` (`\eqref{eq:DualityIdentity-VAR2+}`). -/
theorem lem_duality2 {p m' m n : ℕ} {X : Set (Fin n → ℝ)}
    {C : Matrix (Fin m') (Fin m) ℝ} {d : Fin m' → ℝ}
    (hU_ne : (Matrix.matrixPolyhedron C d).Nonempty)
    (hU_comp : IsCompact (Matrix.matrixPolyhedron C d))
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ}
    {chat : (Fin n → ℝ) → Fin p → Fin m → ℝ}
    (hf : IsBilinearObj f chat) {lam : Fin p → ℝ} (hlam : 0 ≤ lam) :
    (∀ xStar : Fin n → ℝ,
      (xStar ∈ X ∧
        IsMinOn (fun x ↦ ∑ i : Fin p, lam i * robustObj f (Matrix.matrixPolyhedron C d) x i)
          X xStar) ↔
      ∃ piStar : Fin p → Fin m' → ℝ,
        IsDualizedScalarizedOptimal X C d chat lam xStar piStar) ∧
    (∀ (x : Fin n → ℝ) (piStar : Fin p → Fin m' → ℝ),
      IsDualMultiplierFeasible C chat x piStar →
      (∀ pi : Fin p → Fin m' → ℝ,
        IsDualMultiplierFeasible C chat x pi →
        dualWeightedObj d lam piStar ≤ dualWeightedObj d lam pi) →
      dualWeightedObj d lam piStar =
        ∑ i : Fin p, lam i * robustObj f (Matrix.matrixPolyhedron C d) x i ∧
      ∀ i : Fin p, 0 < lam i →
        d ⬝ᵥ piStar i = robustObj f (Matrix.matrixPolyhedron C d) x i) := by
  let U := Matrix.matrixPolyhedron C d
  have hex_coord : ∀ (x : Fin n → ℝ) (i : Fin p), ∃ pi_i : Fin m' → ℝ,
      LinearProgramming.IsPrimalOptimal Cᵀ (chat x i) d pi_i ∧
      d ⬝ᵥ pi_i = robustObj f U x i := fun x i ↦ by
    obtain ⟨⟨pi_i, hpi_opt, hpi_val⟩, -⟩ := lem_duality2_coord hU_ne hU_comp (chat x i)
    refine ⟨pi_i, hpi_opt, ?_⟩
    rw [hpi_val, robustObj_apply]
    congr 1; ext v
    simp only [Set.mem_image]
    exact exists_congr fun xi ↦ and_congr_right fun _ ↦ by rw [hf x xi i]
  have hinner : ∀ (x : Fin n → ℝ) (piStar : Fin p → Fin m' → ℝ),
      IsDualMultiplierFeasible C chat x piStar →
      (∀ pi : Fin p → Fin m' → ℝ,
        IsDualMultiplierFeasible C chat x pi →
        dualWeightedObj d lam piStar ≤ dualWeightedObj d lam pi) →
      dualWeightedObj d lam piStar = ∑ i : Fin p, lam i * robustObj f U x i ∧
      ∀ i : Fin p, 0 < lam i → d ⬝ᵥ piStar i = robustObj f U x i := by
    intro x piStar hfeas hopt
    choose piOpt hpiOpt_opt hpiOpt_val using hex_coord x
    have hge_coord : ∀ i : Fin p, robustObj f U x i ≤ d ⬝ᵥ piStar i := fun i ↦ by
      rw [← hpiOpt_val i]
      exact (hpiOpt_opt i).le_dotProduct (hfeas i)
    have hge_sum : ∑ i : Fin p, lam i * robustObj f U x i ≤ dualWeightedObj d lam piStar := by
      rw [dualWeightedObj_eq_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hge_coord i) (hlam i)
    have hle_sum : dualWeightedObj d lam piStar ≤ ∑ i : Fin p, lam i * robustObj f U x i := by
      calc dualWeightedObj d lam piStar
          ≤ dualWeightedObj d lam piOpt := hopt piOpt fun i ↦ (hpiOpt_opt i).isPrimalFeasible
        _ = ∑ i : Fin p, lam i * (d ⬝ᵥ piOpt i) := dualWeightedObj_eq_sum d lam piOpt
        _ = ∑ i : Fin p, lam i * robustObj f U x i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hpiOpt_val i]
    have heq_sum : dualWeightedObj d lam piStar = ∑ i : Fin p, lam i * robustObj f U x i :=
      le_antisymm hle_sum hge_sum
    refine ⟨heq_sum, fun i hlam_i ↦ ?_⟩
    have hdiff_sum : ∑ j ∈ Finset.univ, lam j * (d ⬝ᵥ piStar j - robustObj f U x j) = 0 := by
      have hsub : ∑ j ∈ Finset.univ, lam j * (d ⬝ᵥ piStar j - robustObj f U x j) =
          (∑ j : Fin p, lam j * (d ⬝ᵥ piStar j)) - ∑ j : Fin p, lam j * robustObj f U x j := by
        simp [mul_sub, Finset.sum_sub_distrib]
      rw [hsub, ← dualWeightedObj_eq_sum, heq_sum, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hlam j) (sub_nonneg.mpr (hge_coord j))).mp hdiff_sum i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt hlam_i))
  refine ⟨fun xStar ↦ ⟨?_, ?_⟩, hinner⟩
  · rintro ⟨hxStar_X, hmin⟩
    choose piStar hpiStar_opt hpiStar_val using hex_coord xStar
    refine ⟨piStar, hxStar_X, fun i ↦ (hpiStar_opt i).isPrimalFeasible, fun x hx pi hpi ↦ ?_⟩
    have hval_star : dualWeightedObj d lam piStar =
        ∑ i : Fin p, lam i * robustObj f U xStar i := by
      rw [dualWeightedObj_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hpiStar_val i]
    choose piOpt_x hpiOpt_x_opt hpiOpt_x_val using hex_coord x
    have hle_x : ∑ i : Fin p, lam i * robustObj f U x i ≤ dualWeightedObj d lam pi := by
      rw [dualWeightedObj_eq_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam i)
      rw [← hpiOpt_x_val i]
      exact (hpiOpt_x_opt i).le_dotProduct (hpi i)
    exact hval_star.trans_le ((hmin hx).trans hle_x)
  · rintro ⟨piStar, hxStar_X, hpiStar_feas, hopt_all⟩
    have hinner_star :=
      hinner xStar piStar hpiStar_feas fun pi hpi ↦ hopt_all xStar hxStar_X pi hpi
    refine ⟨hxStar_X, fun x hx ↦ ?_⟩
    choose piOpt_x hpiOpt_x_opt hpiOpt_x_val using hex_coord x
    have hle_opt := hopt_all x hx piOpt_x fun i ↦ (hpiOpt_x_opt i).isPrimalFeasible
    have hval_x : dualWeightedObj d lam piOpt_x = ∑ i : Fin p, lam i * robustObj f U x i := by
      rw [dualWeightedObj_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hpiOpt_x_val i]
    change (∑ i, lam i * robustObj f U xStar i) ≤ ∑ i, lam i * robustObj f U x i
    linarith [hinner_star.1]

end DualityReformulation

/-! ### Multiobjective optimizer's approach with dualization (`algo:dichotomic_with_dual`) -/

section DualizationAlgorithm

/-- Valid initialization of Algorithm `\label{algo:dichotomic_with_dual}` (lines 1–6) via two
lexicographic dualized solves `D(U, (1, 0))` / `D(U, (0, 1))`, with the consistent right-endpoint
image `y^R := (g_{(1,0)}(x^R), eps_2)^t`. -/
@[expose] def IsDualizationInit {m' m n : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ)
    (C : Matrix (Fin m') (Fin m) ℝ) (d : Fin m' → ℝ)
    (chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ)
    (xL : Fin n → ℝ) (piL1 piL2 : Fin 2 → Fin m' → ℝ)
    (xR : Fin n → ℝ) (piR1 piR2 : Fin 2 → Fin m' → ℝ)
    (L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Y₀ : Finset (Fin 2 → ℝ)) (X₀ : Finset (Fin n → ℝ)) : Prop :=
  let X := broFeasibleSet P k_int
  let eps1 := dualWeightedObj d ![1, 0] piL1
  let eps2 := dualWeightedObj d ![0, 1] piR1
  let yL : Fin 2 → ℝ := ![eps1, dualWeightedObj d ![0, 1] piL2]
  let yR : Fin 2 → ℝ := ![dualWeightedObj d ![1, 0] piR2, eps2]
  IsDualizedScalarizedOptimal X C d chat ![1, 0] xL piL1 ∧
  IsDualizedScalarizedOptimal {x ∈ X | dualProjectedObj C d chat ![1, 0] x ≤ eps1}
    C d chat ![0, 1] xL piL2 ∧
  IsDualizedScalarizedOptimal X C d chat ![0, 1] xR piR1 ∧
  IsDualizedScalarizedOptimal {x ∈ X | dualProjectedObj C d chat ![0, 1] x ≤ eps2}
    C d chat ![1, 0] xR piR2 ∧
  (yL = yR → L₀ = [] ∧ X₀ = {xL}) ∧
  (yL ≠ yR → L₀ = [(yL, yR)] ∧ X₀ = {xL, xR}) ∧
  Y₀ = {yL, yR}

/-- Definitional equality for `Papers.arxiv_2311_01883.IsDualizationInit`. -/
theorem isDualizationInit_def {m' m n : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ)
    (C : Matrix (Fin m') (Fin m) ℝ) (d : Fin m' → ℝ)
    (chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ)
    (xL : Fin n → ℝ) (piL1 piL2 : Fin 2 → Fin m' → ℝ)
    (xR : Fin n → ℝ) (piR1 piR2 : Fin 2 → Fin m' → ℝ)
    (L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Y₀ : Finset (Fin 2 → ℝ)) (X₀ : Finset (Fin n → ℝ)) :
    IsDualizationInit P k_int C d chat xL piL1 piL2 xR piR1 piR2 L₀ Y₀ X₀ = (
      let X := broFeasibleSet P k_int
      let eps1 := dualWeightedObj d ![1, 0] piL1
      let eps2 := dualWeightedObj d ![0, 1] piR1
      let yL : Fin 2 → ℝ := ![eps1, dualWeightedObj d ![0, 1] piL2]
      let yR : Fin 2 → ℝ := ![dualWeightedObj d ![1, 0] piR2, eps2]
      IsDualizedScalarizedOptimal X C d chat ![1, 0] xL piL1 ∧
      IsDualizedScalarizedOptimal {x ∈ X | dualProjectedObj C d chat ![1, 0] x ≤ eps1}
        C d chat ![0, 1] xL piL2 ∧
      IsDualizedScalarizedOptimal X C d chat ![0, 1] xR piR1 ∧
      IsDualizedScalarizedOptimal {x ∈ X | dualProjectedObj C d chat ![0, 1] x ≤ eps2}
        C d chat ![1, 0] xR piR2 ∧
      (yL = yR → L₀ = [] ∧ X₀ = {xL}) ∧
      (yL ≠ yR → L₀ = [(yL, yR)] ∧ X₀ = {xL, xR}) ∧
      Y₀ = {yL, yR}) := rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsDualizationInit`. -/
@[simp, grind =]
theorem isDualizationInit_iff {m' m n : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {C : Matrix (Fin m') (Fin m) ℝ} {d : Fin m' → ℝ}
    {chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ}
    {xL : Fin n → ℝ} {piL1 piL2 : Fin 2 → Fin m' → ℝ}
    {xR : Fin n → ℝ} {piR1 piR2 : Fin 2 → Fin m' → ℝ}
    {L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Y₀ : Finset (Fin 2 → ℝ)} {X₀ : Finset (Fin n → ℝ)} :
    IsDualizationInit P k_int C d chat xL piL1 piL2 xR piR1 piR2 L₀ Y₀ X₀ ↔
      let X := broFeasibleSet P k_int
      let eps1 := dualWeightedObj d ![1, 0] piL1
      let eps2 := dualWeightedObj d ![0, 1] piR1
      let yL : Fin 2 → ℝ := ![eps1, dualWeightedObj d ![0, 1] piL2]
      let yR : Fin 2 → ℝ := ![dualWeightedObj d ![1, 0] piR2, eps2]
      IsDualizedScalarizedOptimal X C d chat ![1, 0] xL piL1 ∧
      IsDualizedScalarizedOptimal {x ∈ X | dualProjectedObj C d chat ![1, 0] x ≤ eps1}
        C d chat ![0, 1] xL piL2 ∧
      IsDualizedScalarizedOptimal X C d chat ![0, 1] xR piR1 ∧
      IsDualizedScalarizedOptimal {x ∈ X | dualProjectedObj C d chat ![0, 1] x ≤ eps2}
        C d chat ![1, 0] xR piR2 ∧
      (yL = yR → L₀ = [] ∧ X₀ = {xL}) ∧
      (yL ≠ yR → L₀ = [(yL, yR)] ∧ X₀ = {xL, xR}) ∧
      Y₀ = {yL, yR} := .rfl

/-- Single outer dichotomic iteration of Algorithm `\label{algo:dichotomic_with_dual}`
(lines 12–21), solving `D(U, lam)` for `lam = chordNormal yl yr` and forming
`y^*_i = d^t pi^{(i)*}`. -/
@[expose] def IsDualizationStep {m' m n : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ)
    (C : Matrix (Fin m') (Fin m) ℝ) (d : Fin m' → ℝ)
    (chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ)
    (L : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Y : Finset (Fin 2 → ℝ)) (X : Finset (Fin n → ℝ))
    (L' : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Y' : Finset (Fin 2 → ℝ)) (X' : Finset (Fin n → ℝ)) : Prop :=
  ∃ (yl yr : Fin 2 → ℝ) (rest : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (xStar : Fin n → ℝ) (piStar : Fin 2 → Fin m' → ℝ),
    L = (yl, yr) :: rest ∧
    yl 0 < yr 0 ∧ yr 1 < yl 1 ∧
    IsDualizedScalarizedOptimal (broFeasibleSet P k_int) C d chat (chordNormal yl yr) xStar piStar ∧
    let yStar : Fin 2 → ℝ := fun i ↦ d ⬝ᵥ piStar i
    (∑ i, chordNormal yl yr i * yStar i < ∑ i, chordNormal yl yr i * yl i →
      L' = rest ++ [(yl, yStar), (yStar, yr)] ∧
      Y' = insert yStar Y ∧
      X' = insert xStar X) ∧
    (¬ ∑ i, chordNormal yl yr i * yStar i < ∑ i, chordNormal yl yr i * yl i →
      L' = rest ∧ Y' = Y ∧ X' = X)

/-- Definitional equality for `Papers.arxiv_2311_01883.IsDualizationStep`. -/
theorem isDualizationStep_def {m' m n : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ)
    (C : Matrix (Fin m') (Fin m) ℝ) (d : Fin m' → ℝ)
    (chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ)
    (L : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Y : Finset (Fin 2 → ℝ)) (X : Finset (Fin n → ℝ))
    (L' : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Y' : Finset (Fin 2 → ℝ)) (X' : Finset (Fin n → ℝ)) :
    IsDualizationStep P k_int C d chat L Y X L' Y' X' =
      ∃ (yl yr : Fin 2 → ℝ) (rest : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        (xStar : Fin n → ℝ) (piStar : Fin 2 → Fin m' → ℝ),
        L = (yl, yr) :: rest ∧
        yl 0 < yr 0 ∧ yr 1 < yl 1 ∧
        IsDualizedScalarizedOptimal (broFeasibleSet P k_int) C d chat
          (chordNormal yl yr) xStar piStar ∧
        let yStar : Fin 2 → ℝ := fun i ↦ d ⬝ᵥ piStar i
        (∑ i, chordNormal yl yr i * yStar i < ∑ i, chordNormal yl yr i * yl i →
          L' = rest ++ [(yl, yStar), (yStar, yr)] ∧
          Y' = insert yStar Y ∧
          X' = insert xStar X) ∧
        (¬ ∑ i, chordNormal yl yr i * yStar i < ∑ i, chordNormal yl yr i * yl i →
          L' = rest ∧ Y' = Y ∧ X' = X) := rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsDualizationStep`. -/
@[simp, grind =]
theorem isDualizationStep_iff {m' m n : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {C : Matrix (Fin m') (Fin m) ℝ} {d : Fin m' → ℝ}
    {chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ}
    {L : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Y : Finset (Fin 2 → ℝ)} {X : Finset (Fin n → ℝ)}
    {L' : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Y' : Finset (Fin 2 → ℝ)} {X' : Finset (Fin n → ℝ)} :
    IsDualizationStep P k_int C d chat L Y X L' Y' X' ↔
      ∃ (yl yr : Fin 2 → ℝ) (rest : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        (xStar : Fin n → ℝ) (piStar : Fin 2 → Fin m' → ℝ),
        L = (yl, yr) :: rest ∧
        yl 0 < yr 0 ∧ yr 1 < yl 1 ∧
        IsDualizedScalarizedOptimal (broFeasibleSet P k_int) C d chat
          (chordNormal yl yr) xStar piStar ∧
        let yStar : Fin 2 → ℝ := fun i ↦ d ⬝ᵥ piStar i
        (∑ i, chordNormal yl yr i * yStar i < ∑ i, chordNormal yl yr i * yl i →
          L' = rest ++ [(yl, yStar), (yStar, yr)] ∧
          Y' = insert yStar Y ∧
          X' = insert xStar X) ∧
        (¬ ∑ i, chordNormal yl yr i * yStar i < ∑ i, chordNormal yl yr i * yl i →
          L' = rest ∧ Y' = Y ∧ X' = X) := .rfl

/-- Complete terminating run of Algorithm `\label{algo:dichotomic_with_dual}` over `T` steps. -/
@[expose] def IsDualizationRun {m' m n : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ)
    (C : Matrix (Fin m') (Fin m) ℝ) (d : Fin m' → ℝ)
    (chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ)
    (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)) (T : ℕ) : Prop :=
  (∃ (xL xR : Fin n → ℝ) (piL1 piL2 piR1 piR2 : Fin 2 → Fin m' → ℝ),
    IsDualizationInit P k_int C d chat xL piL1 piL2 xR piR1 piR2 (Lseq 0) (Yseq 0) (Xseq 0)) ∧
  (∀ t < T, IsDualizationStep P k_int C d chat
    (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1))) ∧
  Lseq T = []

/-- Definitional equality for `Papers.arxiv_2311_01883.IsDualizationRun`. -/
theorem isDualizationRun_def {m' m n : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ)
    (C : Matrix (Fin m') (Fin m) ℝ) (d : Fin m' → ℝ)
    (chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ)
    (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)) (T : ℕ) :
    IsDualizationRun P k_int C d chat Lseq Yseq Xseq T =
      ((∃ (xL xR : Fin n → ℝ) (piL1 piL2 piR1 piR2 : Fin 2 → Fin m' → ℝ),
        IsDualizationInit P k_int C d chat xL piL1 piL2 xR piR1 piR2 (Lseq 0) (Yseq 0) (Xseq 0)) ∧
      (∀ t < T, IsDualizationStep P k_int C d chat
        (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1))) ∧
      Lseq T = []) := rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsDualizationRun`. -/
@[simp, grind =]
theorem isDualizationRun_iff {m' m n : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {C : Matrix (Fin m') (Fin m) ℝ} {d : Fin m' → ℝ}
    {chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Yseq : ℕ → Finset (Fin 2 → ℝ)} {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ} :
    IsDualizationRun P k_int C d chat Lseq Yseq Xseq T ↔
      (∃ (xL xR : Fin n → ℝ) (piL1 piL2 piR1 piR2 : Fin 2 → Fin m' → ℝ),
        IsDualizationInit P k_int C d chat xL piL1 piL2 xR piR1 piR2 (Lseq 0) (Yseq 0) (Xseq 0)) ∧
      (∀ t < T, IsDualizationStep P k_int C d chat
        (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1))) ∧
      Lseq T = [] := .rfl

/-- Every valid initialization of Algorithm `\label{algo:dichotomic_with_dual}` produces a valid
`IsDichotomicInit` state for `robustObj f (Matrix.matrixPolyhedron C d)`. -/
theorem IsDualizationInit.isDichotomicInit {m' m n : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {C : Matrix (Fin m') (Fin m) ℝ} {d : Fin m' → ℝ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ}
    (hU_ne : (Matrix.matrixPolyhedron C d).Nonempty)
    (hU_comp : IsCompact (Matrix.matrixPolyhedron C d))
    (hf : IsBilinearObj f chat)
    {xL xR : Fin n → ℝ} {piL1 piL2 piR1 piR2 : Fin 2 → Fin m' → ℝ}
    {L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Y₀ : Finset (Fin 2 → ℝ)} {X₀ : Finset (Fin n → ℝ)}
    (hinit : IsDualizationInit P k_int C d chat xL piL1 piL2 xR piR1 piR2 L₀ Y₀ X₀) :
    IsDichotomicInit (broFeasibleSet P k_int) (robustObj f (Matrix.matrixPolyhedron C d))
      xL xR L₀ Y₀ X₀ := by
  let U := Matrix.matrixPolyhedron C d
  let X := broFeasibleSet P k_int
  have h10_nonneg : (0 : Fin 2 → ℝ) ≤ ![1, 0] := fun i ↦ by fin_cases i <;> norm_num
  have h01_nonneg : (0 : Fin 2 → ℝ) ≤ ![0, 1] := fun i ↦ by fin_cases i <;> norm_num
  have hd10 := lem_duality2 (X := X) hU_ne hU_comp hf h10_nonneg
  have hd01 := lem_duality2 (X := X) hU_ne hU_comp hf h01_nonneg
  obtain ⟨hoptL1, hoptL2, hoptR1, hoptR2, hL0_eq, hL0_ne, hY0⟩ := hinit
  obtain ⟨hxL_X, hminL1⟩ := (hd10.1 xL).mpr ⟨piL1, hoptL1⟩
  have heps1_eq : dualWeightedObj d ![1, 0] piL1 = robustObj f U xL 0 := by
    have h := (hd10.2 xL piL1 hoptL1.2.1 fun pi hpi ↦ hoptL1.2.2 xL hoptL1.1 pi hpi).1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero] at h
    exact h
  have hproj10 : ∀ x, dualProjectedObj C d chat ![1, 0] x = robustObj f U x 0 := fun x ↦ by
    have h := dualProjectedObj_eq_weightedRobustObj hU_ne hU_comp hf h10_nonneg x
    simpa [Fin.sum_univ_two] using h
  have hsetL2 : {x ∈ X | dualProjectedObj C d chat ![1, 0] x ≤ dualWeightedObj d ![1, 0] piL1} =
      {x ∈ X | robustObj f U x 0 ≤ robustObj f U xL 0} := by
    ext x
    exact and_congr_right fun _ ↦ by rw [hproj10 x, heps1_eq]
  have hoptL2' : IsDualizedScalarizedOptimal
      {x ∈ X | robustObj f U x 0 ≤ robustObj f U xL 0} C d chat ![0, 1] xL piL2 :=
    hsetL2 ▸ hoptL2
  have hd01_slice := lem_duality2 (X := {x ∈ X | robustObj f U x 0 ≤ robustObj f U xL 0})
    hU_ne hU_comp hf h01_nonneg
  obtain ⟨_, hminL2⟩ := (hd01_slice.1 xL).mpr ⟨piL2, hoptL2'⟩
  have hvalL2 : dualWeightedObj d ![0, 1] piL2 = robustObj f U xL 1 := by
    have h := (hd01.2 xL piL2 hoptL2.2.1 fun pi hpi ↦ hoptL2.2.2 xL hoptL2.1 pi hpi).1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add] at h
    exact h
  obtain ⟨hxR_X, hminR1⟩ := (hd01.1 xR).mpr ⟨piR1, hoptR1⟩
  have heps2_eq : dualWeightedObj d ![0, 1] piR1 = robustObj f U xR 1 := by
    have h := (hd01.2 xR piR1 hoptR1.2.1 fun pi hpi ↦ hoptR1.2.2 xR hoptR1.1 pi hpi).1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add] at h
    exact h
  have hproj01 : ∀ x, dualProjectedObj C d chat ![0, 1] x = robustObj f U x 1 := fun x ↦ by
    have h := dualProjectedObj_eq_weightedRobustObj hU_ne hU_comp hf h01_nonneg x
    simpa [Fin.sum_univ_two] using h
  have hsetR2 : {x ∈ X | dualProjectedObj C d chat ![0, 1] x ≤ dualWeightedObj d ![0, 1] piR1} =
      {x ∈ X | robustObj f U x 1 ≤ robustObj f U xR 1} := by
    ext x
    exact and_congr_right fun _ ↦ by rw [hproj01 x, heps2_eq]
  have hoptR2' : IsDualizedScalarizedOptimal
      {x ∈ X | robustObj f U x 1 ≤ robustObj f U xR 1} C d chat ![1, 0] xR piR2 :=
    hsetR2 ▸ hoptR2
  have hd10_slice := lem_duality2 (X := {x ∈ X | robustObj f U x 1 ≤ robustObj f U xR 1})
    hU_ne hU_comp hf h10_nonneg
  obtain ⟨_, hminR2⟩ := (hd10_slice.1 xR).mpr ⟨piR2, hoptR2'⟩
  have hvalR2 : dualWeightedObj d ![1, 0] piR2 = robustObj f U xR 0 := by
    have h := (hd10.2 xR piR2 hoptR2.2.1 fun pi hpi ↦ hoptR2.2.2 xR hoptR2.1 pi hpi).1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero] at h
    exact h
  have hyL_eq : (![dualWeightedObj d ![1, 0] piL1, dualWeightedObj d ![0, 1] piL2] : Fin 2 → ℝ) =
      robustObj f U xL := by
    ext i; fin_cases i
    · simpa using heps1_eq
    · simpa using hvalL2
  have hyR_eq : (![dualWeightedObj d ![1, 0] piR2, dualWeightedObj d ![0, 1] piR1] : Fin 2 → ℝ) =
      robustObj f U xR := by
    ext i; fin_cases i
    · simpa using hvalR2
    · simpa using heps2_eq
  have hlexL : IsLexMinLeft (robustObj f U '' X) (robustObj f U xL) := by
    rw [isLexMinLeft_iff]
    refine ⟨⟨xL, hxL_X, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have h := hminL1 hx
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero] at h
      exact h
    · rintro _ ⟨x, hx, rfl⟩ hx0
      have h := hminL2 ⟨hx, hx0⟩
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add] at h
      exact h
  have hlexR : IsLexMinRight (robustObj f U '' X) (robustObj f U xR) := by
    rw [isLexMinRight_iff]
    refine ⟨⟨xR, hxR_X, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have h := hminR1 hx
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add] at h
      exact h
    · rintro _ ⟨x, hx, rfl⟩ hx1
      have h := hminR2 ⟨hx, hx1⟩
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero] at h
      exact h
  rw [isDichotomicInit_iff]
  refine ⟨hxL_X, hxR_X, hlexL, hlexR, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨hL, hX⟩ := hL0_eq (by rw [hyL_eq, hyR_eq]; exact h)
    exact ⟨hL, by simp [hX]⟩
  · intro h
    obtain ⟨hL, hX⟩ := hL0_ne (by rw [hyL_eq, hyR_eq]; exact h)
    rw [hyL_eq, hyR_eq] at hL
    exact ⟨hL, by simp [hX]⟩
  · rw [hY0, hyL_eq, hyR_eq]
    simp only [U, Finset.coe_insert, Finset.coe_singleton]

/-- Every step of Algorithm `\label{algo:dichotomic_with_dual}` is a valid `IsDichotomicStep`
for `robustObj f (Matrix.matrixPolyhedron C d)`. -/
theorem IsDualizationStep.isDichotomicStep {m' m n : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {C : Matrix (Fin m') (Fin m) ℝ} {d : Fin m' → ℝ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ}
    (hU_ne : (Matrix.matrixPolyhedron C d).Nonempty)
    (hU_comp : IsCompact (Matrix.matrixPolyhedron C d))
    (hf : IsBilinearObj f chat)
    {L : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Y : Finset (Fin 2 → ℝ)} {X : Finset (Fin n → ℝ)}
    {L' : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Y' : Finset (Fin 2 → ℝ)}
    {X' : Finset (Fin n → ℝ)}
    (hstep : IsDualizationStep P k_int C d chat L Y X L' Y' X') :
    IsDichotomicStep (broFeasibleSet P k_int) (robustObj f (Matrix.matrixPolyhedron C d))
      L Y X L' Y' X' := by
  let U := Matrix.matrixPolyhedron C d
  obtain ⟨yl, yr, rest, xStar, piStar, hL, hlt0, hlt1, hopt, hpos, hneg⟩ := hstep
  have hlam_pos : ∀ i : Fin 2, 0 < chordNormal yl yr i := chordNormal_pos hlt0 hlt1
  have hlam_nonneg : (0 : Fin 2 → ℝ) ≤ chordNormal yl yr := fun i ↦ (hlam_pos i).le
  have hd := lem_duality2 (X := broFeasibleSet P k_int) hU_ne hU_comp hf hlam_nonneg
  obtain ⟨hxStar_X, hmin⟩ := (hd.1 xStar).mpr ⟨piStar, hopt⟩
  have hinner := (hd.2 xStar piStar hopt.2.1 fun pi hpi ↦ hopt.2.2 xStar hopt.1 pi hpi).2
  have hyStar_eq : (fun i : Fin 2 ↦ d ⬝ᵥ piStar i) = robustObj f U xStar :=
    funext fun i ↦ hinner i (hlam_pos i)
  rw [isDichotomicStep_iff]
  refine ⟨yl, yr, rest, xStar, hL, hxStar_X, hmin, ?_, ?_⟩
  · intro himp
    have himp' : ∑ i, chordNormal yl yr i * (fun i ↦ d ⬝ᵥ piStar i) i <
        ∑ i, chordNormal yl yr i * yl i := by
      rwa [hyStar_eq]
    obtain ⟨hL', hY', hX'⟩ := hpos himp'
    rw [hyStar_eq] at hL' hY'
    have hY'' : (Y' : Set (Fin 2 → ℝ)) = insert (robustObj f U xStar) (Y : Set (Fin 2 → ℝ)) := by
      simp [hY']
    exact ⟨hL', hY'', by simp [hX']⟩
  · intro himp
    have himp' : ¬ ∑ i, chordNormal yl yr i * (fun i ↦ d ⬝ᵥ piStar i) i <
        ∑ i, chordNormal yl yr i * yl i := by
      rwa [hyStar_eq]
    exact hneg himp'

/-- Every terminating run of Algorithm `\label{algo:dichotomic_with_dual}` is a valid
`IsDichotomicRun` on `robustObj f (Matrix.matrixPolyhedron C d)`. -/
theorem IsDualizationRun.isDichotomicRun {m' m n : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {C : Matrix (Fin m') (Fin m) ℝ} {d : Fin m' → ℝ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ}
    (hU_ne : (Matrix.matrixPolyhedron C d).Nonempty)
    (hU_comp : IsCompact (Matrix.matrixPolyhedron C d))
    (hf : IsBilinearObj f chat)
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Yseq : ℕ → Finset (Fin 2 → ℝ)} {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ}
    (hrun : IsDualizationRun P k_int C d chat Lseq Yseq Xseq T) :
    IsDichotomicRun (broFeasibleSet P k_int) (robustObj f (Matrix.matrixPolyhedron C d))
      Lseq Yseq Xseq T := by
  obtain ⟨⟨xL, xR, piL1, piL2, piR1, piR2, hinit⟩, hsteps, hterm⟩ := hrun
  rw [isDichotomicRun_iff]
  exact ⟨⟨xL, xR, hinit.isDichotomicInit hU_ne hU_comp hf⟩,
    fun t ht ↦ (hsteps t ht).isDichotomicStep hU_ne hU_comp hf, hterm⟩

/-- **Correctness of the dualization approach**:
for a biobjective mixed-integer linear robust optimization problem with nonempty compact polyhedral
uncertainty set `U = Matrix.matrixPolyhedron C d` and bilinear objectives
`f_i(x, xi) = chat_i(x)^t xi`, any terminating run of Algorithm `\label{algo:dichotomic_with_dual}`
computes all extreme supported nondominated points (after `dichotomicCornerFilter`) and an
extreme supported representative set of `BRO(U)` in finitely many outer dichotomic steps. -/
theorem lem_correctnessDualityAlgorithm {m' m n : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {C : Matrix (Fin m') (Fin m) ℝ} {d : Fin m' → ℝ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Yseq : ℕ → Finset (Fin 2 → ℝ)} {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ}
    (hP : Convex.IsCompactPolyhedron P) (hk : k_int ≤ n)
    (hX_ne : (broFeasibleSet P k_int).Nonempty)
    (hU_poly : Convex.IsCompactPolyhedron (Matrix.matrixPolyhedron C d))
    (hf_poly : IsBROPolytopeObj (broFeasibleSet P k_int) (Matrix.matrixPolyhedron C d) f)
    (hf_bilin : IsBilinearObj f chat)
    (hrun : IsDualizationRun P k_int C d chat Lseq Yseq Xseq T) :
    let X := broFeasibleSet P k_int
    let U := Matrix.matrixPolyhedron C d
    let Y := robustObj f U '' X
    ((Xseq T : Set (Fin n → ℝ)) ⊆ X ∧
      robustObj f U '' (Xseq T : Set (Fin n → ℝ)) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) = extremeSupportedNondominatedSet Y) ∧
    IsExtremeSupportedRepresentativeSet X (robustObj f U)
      {x ∈ (Xseq T : Set (Fin n → ℝ)) | robustObj f U x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) := by
  have hU_ne : (Matrix.matrixPolyhedron C d).Nonempty :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hU_poly).1
  have hU_comp : IsCompact (Matrix.matrixPolyhedron C d) := hU_poly.isCompact
  have hcorr := lem_dichotomicSearch_bro_polytopeU hP hk hX_ne hU_poly hf_poly
    (hrun.isDichotomicRun hU_ne hU_comp hf_bilin)
  exact ⟨hcorr.1, hcorr.2.2.1, hcorr.2.2.2.1, hcorr.2.2.2.2.1⟩

/-- Existence and finite termination of Algorithm `\label{algo:dichotomic_with_dual}` on every
bilinear `(BRO)` instance over a compact polyhedral uncertainty set `Matrix.matrixPolyhedron C d`.
-/
theorem exists_dualizationRun_of_bilinear {m' m n : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {C : Matrix (Fin m') (Fin m) ℝ} {d : Fin m' → ℝ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {chat : (Fin n → ℝ) → Fin 2 → Fin m → ℝ}
    (hP : Convex.IsCompactPolyhedron P) (hk : k_int ≤ n)
    (hX_ne : (broFeasibleSet P k_int).Nonempty)
    (hU_poly : Convex.IsCompactPolyhedron (Matrix.matrixPolyhedron C d))
    (hf_poly : IsBROPolytopeObj (broFeasibleSet P k_int) (Matrix.matrixPolyhedron C d) f)
    (hf_bilin : IsBilinearObj f chat) :
    ∃ (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)) (T : ℕ),
      IsDualizationRun P k_int C d chat Lseq Yseq Xseq T := by
  let U := Matrix.matrixPolyhedron C d
  let X := broFeasibleSet P k_int
  have hbro : IsBRO P k_int U f := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inr ⟨hU_poly, hf_poly⟩⟩
  have hU_ne : U.Nonempty := (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hU_poly).1
  have hU_comp : IsCompact U := hU_poly.isCompact
  have hjoint : ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2) (X ×ˢ U) :=
    continuousOn_prod_of_isLinearMap_continuousOn hbro.isBROFiniteObj.1 hbro.isBROFiniteObj.2
  have hcont_rob_vec : ContinuousOn (robustObj f U) X :=
    continuousOn_robustObj_of_isCompact hU_ne hU_comp hjoint
  have hY_ne : (robustObj f U '' X).Nonempty := hX_ne.image _
  have hY_comp : IsCompact (robustObj f U '' X) :=
    hbro.isCompact_feasible.image_of_continuousOn hcont_rob_vec
  have hESN_fin : (extremeSupportedNondominatedSet (robustObj f U '' X)).Finite :=
    finite_extremeSupportedNondominatedSet_bro hbro
  have h10_nonneg : (0 : Fin 2 → ℝ) ≤ ![1, 0] := fun i ↦ by fin_cases i <;> norm_num
  have h01_nonneg : (0 : Fin 2 → ℝ) ≤ ![0, 1] := fun i ↦ by fin_cases i <;> norm_num
  have hd10 := lem_duality2 (X := X) hU_ne hU_comp hf_bilin h10_nonneg
  have hd01 := lem_duality2 (X := X) hU_ne hU_comp hf_bilin h01_nonneg
  have hcont_rob : ∀ i : Fin 2, ContinuousOn (fun x ↦ robustObj f U x i) X := fun i ↦
    (continuous_apply i).comp_continuousOn hcont_rob_vec
  have hslice_comp : ∀ (i : Fin 2) (c : ℝ), IsCompact {x ∈ X | robustObj f U x i ≤ c} := by
    intro i c
    have heq : {x ∈ X | robustObj f U x i ≤ c} = X ∩ ⋂ xi ∈ U, {x | f x xi i ≤ c} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_congr_right_iff]
      intro hx
      rw [robustObj_apply, csSup_le_iff
        (hU_comp.bddAbove_image (hbro.isBROFiniteObj.2 x hx i)) (hU_ne.image _)]
      simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rw [heq]
    refine hbro.isCompact_feasible.inter_right (isClosed_biInter fun xi hxi ↦ isClosed_le ?_ ?_)
    · exact (hbro.isBROFiniteObj.1 xi hxi i).mk'.continuous_of_finiteDimensional
    · exact continuous_const
  obtain ⟨xL, hxL_X, hminL0⟩ := hbro.isCompact_feasible.exists_isMinOn hX_ne (hcont_rob 0)
  have hminL0_w : IsMinOn (fun x ↦ ∑ i, (![1, 0] : Fin 2 → ℝ) i * robustObj f U x i) X xL :=
    fun x hx ↦ by simpa [Fin.sum_univ_two] using hminL0 hx
  obtain ⟨piL1, hoptL1⟩ := (hd10.1 xL).mp ⟨hxL_X, hminL0_w⟩
  have heps1_eq : dualWeightedObj d ![1, 0] piL1 = robustObj f U xL 0 := by
    have h := (hd10.2 xL piL1 hoptL1.2.1 fun pi hpi ↦ hoptL1.2.2 xL hxL_X pi hpi).1
    simpa [Fin.sum_univ_two] using h
  have hproj10 : ∀ x, dualProjectedObj C d chat ![1, 0] x = robustObj f U x 0 := fun x ↦ by
    have h := dualProjectedObj_eq_weightedRobustObj hU_ne hU_comp hf_bilin h10_nonneg x
    simpa [Fin.sum_univ_two] using h
  let S₂ := {x ∈ X | robustObj f U x 0 ≤ robustObj f U xL 0}
  obtain ⟨xL', hxL'_S₂, hminL1⟩ := (hslice_comp 0 (robustObj f U xL 0)).exists_isMinOn
    ⟨xL, hxL_X, le_rfl⟩ ((hcont_rob 1).mono fun _ h ↦ h.1)
  have hxL'_eq0 : robustObj f U xL' 0 = robustObj f U xL 0 :=
    le_antisymm hxL'_S₂.2 (hminL0 hxL'_S₂.1)
  have hminL1_w : IsMinOn (fun x ↦ ∑ i, (![0, 1] : Fin 2 → ℝ) i * robustObj f U x i) S₂ xL' :=
    fun x hx ↦ by simpa [Fin.sum_univ_two] using hminL1 hx
  obtain ⟨piL2, hoptL2_S₂⟩ :=
    (lem_duality2 (X := S₂) hU_ne hU_comp hf_bilin h01_nonneg).1 xL' |>.mp ⟨hxL'_S₂, hminL1_w⟩
  have hsetL2 : {x ∈ X | dualProjectedObj C d chat ![1, 0] x ≤ dualWeightedObj d ![1, 0] piL1} =
      S₂ := by
    ext x
    exact and_congr_right fun _ ↦ by rw [hproj10 x, heps1_eq]
  have hoptL2 : IsDualizedScalarizedOptimal
      {x ∈ X | dualProjectedObj C d chat ![1, 0] x ≤ dualWeightedObj d ![1, 0] piL1}
      C d chat ![0, 1] xL' piL2 :=
    hsetL2.symm ▸ hoptL2_S₂
  have hvalL2 : dualWeightedObj d ![0, 1] piL2 = robustObj f U xL' 1 := by
    have h := (hd01.2 xL' piL2 hoptL2_S₂.2.1 fun pi hpi ↦ hoptL2_S₂.2.2 xL' hxL'_S₂ pi hpi).1
    simpa [Fin.sum_univ_two] using h
  obtain ⟨xR, hxR_X, hminR1⟩ := hbro.isCompact_feasible.exists_isMinOn hX_ne (hcont_rob 1)
  have hminR1_w : IsMinOn (fun x ↦ ∑ i, (![0, 1] : Fin 2 → ℝ) i * robustObj f U x i) X xR :=
    fun x hx ↦ by simpa [Fin.sum_univ_two] using hminR1 hx
  obtain ⟨piR1, hoptR1⟩ := (hd01.1 xR).mp ⟨hxR_X, hminR1_w⟩
  have heps2_eq : dualWeightedObj d ![0, 1] piR1 = robustObj f U xR 1 := by
    have h := (hd01.2 xR piR1 hoptR1.2.1 fun pi hpi ↦ hoptR1.2.2 xR hxR_X pi hpi).1
    simpa [Fin.sum_univ_two] using h
  have hproj01 : ∀ x, dualProjectedObj C d chat ![0, 1] x = robustObj f U x 1 := fun x ↦ by
    have h := dualProjectedObj_eq_weightedRobustObj hU_ne hU_comp hf_bilin h01_nonneg x
    simpa [Fin.sum_univ_two] using h
  let S₄ := {x ∈ X | robustObj f U x 1 ≤ robustObj f U xR 1}
  obtain ⟨xR', hxR'_S₄, hminR0⟩ := (hslice_comp 1 (robustObj f U xR 1)).exists_isMinOn
    ⟨xR, hxR_X, le_rfl⟩ ((hcont_rob 0).mono fun _ h ↦ h.1)
  have hxR'_eq1 : robustObj f U xR' 1 = robustObj f U xR 1 :=
    le_antisymm hxR'_S₄.2 (hminR1 hxR'_S₄.1)
  have hminR0_w : IsMinOn (fun x ↦ ∑ i, (![1, 0] : Fin 2 → ℝ) i * robustObj f U x i) S₄ xR' :=
    fun x hx ↦ by simpa [Fin.sum_univ_two] using hminR0 hx
  obtain ⟨piR2, hoptR2_S₄⟩ :=
    (lem_duality2 (X := S₄) hU_ne hU_comp hf_bilin h10_nonneg).1 xR' |>.mp ⟨hxR'_S₄, hminR0_w⟩
  have hsetR2 : {x ∈ X | dualProjectedObj C d chat ![0, 1] x ≤ dualWeightedObj d ![0, 1] piR1} =
      S₄ := by
    ext x
    exact and_congr_right fun _ ↦ by rw [hproj01 x, heps2_eq]
  have hoptR2 : IsDualizedScalarizedOptimal
      {x ∈ X | dualProjectedObj C d chat ![0, 1] x ≤ dualWeightedObj d ![0, 1] piR1}
      C d chat ![1, 0] xR' piR2 :=
    hsetR2.symm ▸ hoptR2_S₄
  have hvalR2 : dualWeightedObj d ![1, 0] piR2 = robustObj f U xR' 0 := by
    have h := (hd10.2 xR' piR2 hoptR2_S₄.2.1 fun pi hpi ↦ hoptR2_S₄.2.2 xR' hxR'_S₄ pi hpi).1
    simpa [Fin.sum_univ_two] using h
  have hxL'_min0 : IsMinOn (fun x ↦ ∑ i, (![1, 0] : Fin 2 → ℝ) i * robustObj f U x i) X xL' := by
    intro x hx
    have h0 : robustObj f U xL' 0 ≤ robustObj f U x 0 := hxL'_eq0 ▸ hminL0 hx
    simpa [Fin.sum_univ_two] using h0
  obtain ⟨piL1', hoptL1'⟩ := (hd10.1 xL').mp ⟨hxL'_S₂.1, hxL'_min0⟩
  have hxR'_min1 : IsMinOn (fun x ↦ ∑ i, (![0, 1] : Fin 2 → ℝ) i * robustObj f U x i) X xR' := by
    intro x hx
    have h1 : robustObj f U xR' 1 ≤ robustObj f U x 1 := hxR'_eq1 ▸ hminR1 hx
    simpa [Fin.sum_univ_two] using h1
  obtain ⟨piR1', hoptR1'⟩ := (hd01.1 xR').mp ⟨hxR'_S₄.1, hxR'_min1⟩
  have heps1'_eq : dualWeightedObj d ![1, 0] piL1' = robustObj f U xL' 0 := by
    have h := (hd10.2 xL' piL1' hoptL1'.2.1 fun pi hpi ↦ hoptL1'.2.2 xL' hxL'_S₂.1 pi hpi).1
    simpa [Fin.sum_univ_two] using h
  have heps2'_eq : dualWeightedObj d ![0, 1] piR1' = robustObj f U xR' 1 := by
    have h := (hd01.2 xR' piR1' hoptR1'.2.1 fun pi hpi ↦ hoptR1'.2.2 xR' hxR'_S₄.1 pi hpi).1
    simpa [Fin.sum_univ_two] using h
  have hsetL2' : {x ∈ X | dualProjectedObj C d chat ![1, 0] x ≤ dualWeightedObj d ![1, 0] piL1'} =
      S₂ := by
    ext x
    exact and_congr_right fun _ ↦ by rw [hproj10 x, heps1'_eq, hxL'_eq0]
  have hoptL2' : IsDualizedScalarizedOptimal
      {x ∈ X | dualProjectedObj C d chat ![1, 0] x ≤ dualWeightedObj d ![1, 0] piL1'}
      C d chat ![0, 1] xL' piL2 :=
    hsetL2'.symm ▸ hoptL2_S₂
  have hsetR2' : {x ∈ X | dualProjectedObj C d chat ![0, 1] x ≤ dualWeightedObj d ![0, 1] piR1'} =
      S₄ := by
    ext x
    exact and_congr_right fun _ ↦ by rw [hproj01 x, heps2'_eq, hxR'_eq1]
  have hoptR2' : IsDualizedScalarizedOptimal
      {x ∈ X | dualProjectedObj C d chat ![0, 1] x ≤ dualWeightedObj d ![0, 1] piR1'}
      C d chat ![1, 0] xR' piR2 :=
    hsetR2'.symm ▸ hoptR2_S₄
  let yL := robustObj f U xL'
  let yR := robustObj f U xR'
  let L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := if yL = yR then [] else [(yL, yR)]
  let Y₀ : Finset (Fin 2 → ℝ) := {yL, yR}
  let X₀ : Finset (Fin n → ℝ) := if yL = yR then {xL'} else {xL', xR'}
  have hyL_vec : (![dualWeightedObj d ![1, 0] piL1', dualWeightedObj d ![0, 1] piL2] : Fin 2 → ℝ) =
      yL := by
    ext i; fin_cases i
    · simpa [yL] using heps1'_eq
    · simpa [yL] using hvalL2
  have hyR_vec : (![dualWeightedObj d ![1, 0] piR2, dualWeightedObj d ![0, 1] piR1'] : Fin 2 → ℝ) =
      yR := by
    ext i; fin_cases i
    · simpa [yR] using hvalR2
    · simpa [yR] using heps2'_eq
  have hinit : IsDualizationInit P k_int C d chat xL' piL1' piL2 xR' piR1' piR2 L₀ Y₀ X₀ :=
    ⟨hoptL1', hoptL2', hoptR1', hoptR2',
      fun h ↦ by
        have h' : yL = yR := by rw [← hyL_vec, ← hyR_vec]; exact h
        exact ⟨ite_eq_left_iff.mpr fun hne ↦ absurd h' hne,
          ite_eq_left_iff.mpr fun hne ↦ absurd h' hne⟩,
      fun h ↦ by
        have h' : yL ≠ yR := by rw [← hyL_vec, ← hyR_vec]; exact h
        exact ⟨by dsimp [L₀]; rw [hyL_vec, hyR_vec]
                  exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h',
          ite_eq_right_iff.mpr fun heq ↦ absurd heq h'⟩,
      by simp only [Y₀, hyL_vec, hyR_vec]⟩
  have hdich0 := hinit.isDichotomicInit hU_ne hU_comp hf_bilin
  let stepChoice : ∀ (_ : Unit) (yl yr : Fin 2 → ℝ), yl 0 < yr 0 → yr 1 < yl 1 →
      ∃ (xStar : Fin n → ℝ) (_ : Unit),
        xStar ∈ X ∧ IsMinOn (fun x ↦ ∑ i, chordNormal yl yr i * robustObj f U x i) X xStar :=
    fun _ yl yr _ _ ↦ by
      have hcont_w : ContinuousOn (fun x ↦
          chordNormal yl yr 0 * robustObj f U x 0 +
            chordNormal yl yr 1 * robustObj f U x 1) X :=
        (continuousOn_const.mul (hcont_rob 0)).add (continuousOn_const.mul (hcont_rob 1))
      have hcont_w' : ContinuousOn (fun x ↦ ∑ i, chordNormal yl yr i * robustObj f U x i) X := by
        simpa only [Fin.sum_univ_two] using hcont_w
      obtain ⟨xStar, hxStar, hmin⟩ :=
        hbro.isCompact_feasible.exists_isMinOn hX_ne hcont_w'
      exact ⟨xStar, (), hxStar, hmin⟩
  obtain ⟨T, Lseq, Yseq, Xseq, _, hL0, hY0, hX0, _, hsteps_raw, hLT⟩ :=
    exists_dichotomicRun_from_init hY_ne hY_comp hESN_fin hdich0 () stepChoice
  refine ⟨Lseq, Yseq, Xseq, T, ⟨xL', xR', piL1', piL2, piR1', piR2, ?_⟩, fun t ht ↦ ?_, hLT⟩
  · rwa [hL0, hY0, hX0]
  · obtain ⟨yl, yr, rest, hlt0, hlt1, hLt, -, hpos, hneg⟩ := hsteps_raw t ht
    let xStar := (stepChoice () yl yr hlt0 hlt1).choose
    have hxStar_spec := (stepChoice () yl yr hlt0 hlt1).choose_spec.choose_spec
    have hlam_pos := chordNormal_pos hlt0 hlt1
    have hlam_nonneg : (0 : Fin 2 → ℝ) ≤ chordNormal yl yr := fun i ↦ (hlam_pos i).le
    obtain ⟨piStar, hoptStar⟩ :=
      (lem_duality2 (X := X) hU_ne hU_comp hf_bilin hlam_nonneg).1 xStar |>.mp hxStar_spec
    have hinner := ((lem_duality2 (X := X) hU_ne hU_comp hf_bilin hlam_nonneg).2
      xStar piStar hoptStar.2.1 fun pi hpi ↦ hoptStar.2.2 xStar hxStar_spec.1 pi hpi).2
    have hyStar_eq : (fun i : Fin 2 ↦ d ⬝ᵥ piStar i) = robustObj f U xStar :=
      funext fun i ↦ hinner i (hlam_pos i)
    refine ⟨yl, yr, rest, xStar, piStar, hLt, hlt0, hlt1, hoptStar, ?_, ?_⟩
    · intro himp
      have himp' : ∑ i, chordNormal yl yr i * robustObj f U xStar i <
          ∑ i, chordNormal yl yr i * yl i := by
        rwa [← hyStar_eq]
      obtain ⟨hL', hY', hX'⟩ := hpos himp'
      refine ⟨?_, ?_, hX'⟩
      · rw [hyStar_eq]; exact hL'
      · rw [hyStar_eq]; exact hY'
    · intro himp
      have himp' : ¬ ∑ i, chordNormal yl yr i * robustObj f U xStar i <
          ∑ i, chordNormal yl yr i * yl i := by
        rwa [← hyStar_eq]
      exact hneg himp'

/-- Non-degenerate mixed-integer bilinear witness for the dualization approach:
on `P = [1, 2] × [0, 1]` with `k_int = 1` (mixed-integer `x_0 ∈ ℤ, x_1 ∈ ℝ`), polyhedral
uncertainty set `U = [-1, 1]^2 = Matrix.matrixPolyhedron C d`, and linearly independent matrices
`M 0, M 1`, Algorithm `algo:dichotomic_with_dual` admits a terminating run computing the exact
extreme supported nondominated set and an extreme supported representative set. -/
theorem exists_nontrivial_dualization_witness :
    ∃ (P : Set (Fin 2 → ℝ)) (C : Matrix (Fin 4) (Fin 2) ℝ) (d : Fin 4 → ℝ)
      (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin 2 → ℝ)) (T : ℕ),
      let chat : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun x i ↦ M i *ᵥ x
      let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ := fun x xi i ↦ chat x i ⬝ᵥ xi
      let X := broFeasibleSet P 1
      let U := Matrix.matrixPolyhedron C d
      Convex.IsCompactPolyhedron P ∧
      Convex.IsCompactPolyhedron U ∧
      LinearIndependent ℝ M ∧
      (![(1 : ℝ), 1 / 2] ∈ X) ∧
      (![(3 / 2 : ℝ), 1 / 2] ∈ P \ X) ∧
      IsBROPolytopeObj X U f ∧
      IsBilinearObj f chat ∧
      IsDualizationRun P 1 C d chat Lseq Yseq Xseq T ∧
      ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) =
        extremeSupportedNondominatedSet (robustObj f U '' X)) ∧
      IsExtremeSupportedRepresentativeSet X (robustObj f U)
        {x ∈ (Xseq T : Set (Fin 2 → ℝ)) | robustObj f U x ∈ dichotomicCornerFilter (Yseq T)} := by
  let C : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
  let d : Fin 4 → ℝ := ![1, 1, 1, 1]
  let bP : Fin 4 → ℝ := ![2, -1, 1, 0]
  let P : Set (Fin 2 → ℝ) := Matrix.matrixPolyhedron C bP
  let U : Set (Fin 2 → ℝ) := Matrix.matrixPolyhedron C d
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
    if i = 0 then Matrix.of ![![1, 0], ![0, 1]] else Matrix.of ![![0, 1], ![-1, 0]]
  let chat : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun x i ↦ M i *ᵥ x
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ := fun x xi i ↦ chat x i ⬝ᵥ xi
  have hP_eq : P = Set.Icc (![1, 0] : Fin 2 → ℝ) ![2, 1] := by
    ext x
    simp only [P, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Fin.forall_fin_two, Set.mem_Icc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · intro h
      have h0 : x 0 ≤ 2 := by simpa [C, bP, Matrix.mulVec, dotProduct] using h 0
      have h1 : 1 ≤ x 0 := by
        have := h 1; simp [C, bP, Matrix.mulVec, dotProduct] at this; linarith
      have h2 : x 1 ≤ 1 := by simpa [C, bP, Matrix.mulVec, dotProduct] using h 2
      have h3 : 0 ≤ x 1 := by
        have := h 3; simp [C, bP, Matrix.mulVec, dotProduct] at this; linarith
      exact ⟨⟨h1, h3⟩, ⟨h0, h2⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h0, h2⟩⟩ r
      fin_cases r <;>
        simp [C, bP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  have hU_eq : U = Set.Icc (![-1, -1] : Fin 2 → ℝ) ![1, 1] := by
    ext xi
    simp only [U, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Fin.forall_fin_two, Set.mem_Icc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · intro h
      have h0 : xi 0 ≤ 1 := by simpa [C, d, Matrix.mulVec, dotProduct] using h 0
      have h1 : -1 ≤ xi 0 := by
        have := h 1; simp [C, d, Matrix.mulVec, dotProduct] at this; linarith
      have h2 : xi 1 ≤ 1 := by simpa [C, d, Matrix.mulVec, dotProduct] using h 2
      have h3 : -1 ≤ xi 1 := by
        have := h 3; simp [C, d, Matrix.mulVec, dotProduct] at this; linarith
      exact ⟨⟨h1, h3⟩, ⟨h0, h2⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h0, h2⟩⟩ r
      fin_cases r <;>
        simp [C, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  have hP_comp : IsCompact P := by
    rw [hP_eq, ← Set.pi_univ_Icc]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hU_comp : IsCompact U := by
    rw [hU_eq, ← Set.pi_univ_Icc]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hP_ne : P.Nonempty := ⟨![1, 0], by rw [hP_eq]; exact ⟨fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num⟩⟩
  have hU_ne : U.Nonempty := ⟨![0, 0], by rw [hU_eq]; exact ⟨fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num⟩⟩
  have hP_poly : Convex.IsCompactPolyhedron P :=
    isCompactPolyhedron_iff_exists_matrixPolyhedron.mpr ⟨hP_ne, hP_comp.isBounded, 4, C, bP, rfl⟩
  have hU_poly : Convex.IsCompactPolyhedron U :=
    isCompactPolyhedron_iff_exists_matrixPolyhedron.mpr ⟨hU_ne, hU_comp.isBounded, 4, C, d, rfl⟩
  have hli : LinearIndependent ℝ M := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h00 := congrFun (congrFun hc 0) 0
    have h01 := congrFun (congrFun hc 0) 1
    have hc0 : c 0 = 0 := by simpa [M] using h00
    have hc1 : c 1 = 0 := by simpa [M] using h01
    fin_cases i
    · exact hc0
    · exact hc1
  have hmem_X : (![(1 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ broFeasibleSet P 1 := by
    rw [mem_broFeasibleSet_iff, hP_eq]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
      fun i hi ↦ ?_⟩
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    exact ⟨1, by norm_num⟩
  have hnot_X : (![(3 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ P \ broFeasibleSet P 1 := by
    refine ⟨by rw [hP_eq]; exact ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num⟩, fun h ↦ ?_⟩
    rw [mem_broFeasibleSet_iff] at h
    obtain ⟨z, hz⟩ := h.2 0 (by decide)
    have hz' : (z : ℝ) = 3 / 2 := by simpa using hz
    have h2z : ((2 * z : ℤ) : ℝ) = ((3 : ℤ) : ℝ) := by push_cast; linarith
    have hz2 : 2 * z = 3 := Int.cast_injective h2z
    omega
  have hf_poly : IsBROPolytopeObj (broFeasibleSet P 1) U f := isBROPolytopeObj_of_bilinear M
  have hf_bilin : IsBilinearObj f chat := fun _ _ _ ↦ rfl
  obtain ⟨Lseq, Yseq, Xseq, T, hrun⟩ :=
    exists_dualizationRun_of_bilinear hP_poly (by decide) ⟨_, hmem_X⟩ hU_poly hf_poly hf_bilin
  have hcorr :=
    lem_correctnessDualityAlgorithm hP_poly (by decide) ⟨_, hmem_X⟩ hU_poly hf_poly hf_bilin hrun
  exact ⟨P, C, d, M, Lseq, Yseq, Xseq, T, hP_poly, hU_poly, hli, hmem_X, hnot_X,
    hf_poly, hf_bilin, hrun, hcorr.2.1, hcorr.2.2.1⟩

end DualizationAlgorithm

/-! ### Section 6 instance-structure properties (`sec:NumericalResults`) -/

section NumericalResultsStructure

/-- **Zero-triviality property (`\label{sec:NumericalResults}`, `L2747–2749`)**: for bilinear
objectives `f_i(x, xi) = (M_i *ᵥ x) ⬝ᵥ xi` over a compact uncertainty set `U`, if `0 ∈ X` and
`0 ∈ U`, then `f^U(0) = 0`, `0 ≤ f_i^U(x)` for every `x ∈ X` and every objective `i`, `0` is
Pareto efficient with `IsLeast ((fun x ↦ f_i^U(x)) '' X) 0` for each `i`, and
`paretoFront X (robustObj f U) = {0}`. -/
theorem zero_trivial_minimizer_of_bilinear {p n m : ℕ} {X : Set (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U)
    (M : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (h0X : (0 : Fin n → ℝ) ∈ X) (h0U : (0 : Fin m → ℝ) ∈ U) :
    let f : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ := fun x xi i ↦ (M i *ᵥ x) ⬝ᵥ xi
    robustObj f U 0 = 0 ∧
    (∀ i : Fin p, IsLeast ((fun x ↦ robustObj f U x i) '' X) 0) ∧
    paretoFront X (robustObj f U) = {0} := by
  intro f
  have hrob0 : robustObj f U 0 = 0 := funext fun i ↦ by
    have himg : (fun xi ↦ f 0 xi i) '' U = {0} := by
      ext v
      simp only [f, Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ ⟨0, h0U, by simp [h]⟩⟩
      rintro ⟨xi, _, rfl⟩
      simp
    rw [robustObj_apply, himg, csSup_singleton, Pi.zero_apply]
  have hnonneg : ∀ x ∈ X, ∀ i : Fin p, 0 ≤ robustObj f U x i := fun x _ i ↦ by
    have hcont : Continuous (fun xi : Fin m → ℝ ↦ f x xi i) :=
      continuous_dotProduct_const (M i *ᵥ x)
    have hle :=
      le_robustObj_of_mem (hU_comp.bddAbove_image hcont.continuousOn) (x := x) (i := i) h0U
    simpa [f] using hle
  refine ⟨hrob0, fun i ↦ ⟨⟨0, h0X, congrFun hrob0 i⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hnonneg x hx i
  · ext y
    simp only [mem_paretoFront_iff, isEfficient_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, ⟨hx, hno⟩, rfl⟩
      by_contra hne
      have hlt : robustObj f U 0 < robustObj f U x :=
        lt_of_le_of_ne (fun i ↦ by rw [hrob0]; exact hnonneg x hx i)
          (by rw [hrob0]; exact Ne.symm hne)
      exact hno 0 h0X hlt
    · rintro rfl
      refine ⟨0, ⟨h0X, fun x hx hlt ↦ ?_⟩, hrob0⟩
      exact hlt.not_ge fun i ↦ by rw [hrob0]; exact hnonneg x hx i

/-- **Euclidean ball containment in matrix polyhedra (`\label{sec:NumericalResults}`,
`L2773–2784`)**: setting `d_j := (C_j) ⬝ᵥ xi_0 + dtilde_j * Real.sqrt (∑ k, (C j k) ^ 2)` with
`r ≤ dtilde_j` and `0 ≤ r` guarantees that `xi_0` belongs to the Euclidean ball
`{xi | Real.sqrt (∑ k, (xi k - xi_0 k) ^ 2) ≤ r}` and that this ball is contained in
`Matrix.matrixPolyhedron C d`. -/
theorem closedBall_subset_matrixPolyhedron_of_norm_rhs {m' m : ℕ}
    (C : Matrix (Fin m') (Fin m) ℝ) (xi0 : Fin m → ℝ) (dtilde : Fin m' → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hd : ∀ j : Fin m', r ≤ dtilde j) :
    let d : Fin m' → ℝ := fun j ↦
      (C j) ⬝ᵥ xi0 + dtilde j * Real.sqrt (∑ k : Fin m, (C j k) ^ 2)
    let B : Set (Fin m → ℝ) :=
      {xi : Fin m → ℝ | Real.sqrt (∑ k : Fin m, (xi k - xi0 k) ^ 2) ≤ r}
    xi0 ∈ B ∧ B ⊆ Matrix.matrixPolyhedron C d := by
  intro d B
  refine ⟨by simpa [B] using hr, fun xi hball j ↦ ?_⟩
  change Real.sqrt (∑ k : Fin m, (xi k - xi0 k) ^ 2) ≤ r at hball
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m)) (C j) (xi - xi0)
  have hnorm_C : 0 ≤ Real.sqrt (∑ k : Fin m, (C j k) ^ 2) := Real.sqrt_nonneg _
  have hdot_split : (C *ᵥ xi) j = (C j) ⬝ᵥ xi0 + ∑ k : Fin m, C j k * (xi k - xi0 k) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdot_bound : ∑ k : Fin m, C j k * (xi k - xi0 k) ≤
      Real.sqrt (∑ k : Fin m, (C j k) ^ 2) * Real.sqrt (∑ k : Fin m, (xi k - xi0 k) ^ 2) := by
    simpa [Pi.sub_apply] using hcs
  calc (C *ᵥ xi) j
      = (C j) ⬝ᵥ xi0 + ∑ k : Fin m, C j k * (xi k - xi0 k) := hdot_split
    _ ≤ (C j) ⬝ᵥ xi0 +
          Real.sqrt (∑ k : Fin m, (C j k) ^ 2) * Real.sqrt (∑ k : Fin m, (xi k - xi0 k) ^ 2) :=
        add_le_add_right hdot_bound _
    _ ≤ (C j) ⬝ᵥ xi0 + Real.sqrt (∑ k : Fin m, (C j k) ^ 2) * r :=
        add_le_add_right (mul_le_mul_of_nonneg_left hball hnorm_C) _
    _ ≤ (C j) ⬝ᵥ xi0 + Real.sqrt (∑ k : Fin m, (C j k) ^ 2) * dtilde j :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hd j) hnorm_C) _
    _ = d j := by simp [d, mul_comm]

end NumericalResultsStructure

end Papers.arxiv_2311_01883
