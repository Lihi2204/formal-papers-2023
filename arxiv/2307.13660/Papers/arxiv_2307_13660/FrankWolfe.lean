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
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.Optimization.FirstOrder.ConditionalGradient

/-!
# Conditional Gradient (Frank--Wolfe) Calculus and Trajectories

This module formalizes the Frank--Wolfe calculus, exact Fréchet derivative, duality gap
characterization, and conditional-gradient trajectory existence for the quadratic relaxation
$\sigma_c$ on the bi-mapping polytope $\mathcal{S}$ from Section 3.1 of Vladyslav Oles,
*Computing the Gromov--Hausdorff distance using gradient methods* (`arXiv:2307.13660v1`), using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_13660.frobInner_gradRelaxObj_symm`,
  `Papers.arxiv_2307_13660.gradRelaxObj_add`,
  `Papers.arxiv_2307_13660.gradRelaxObj_smul`,
  `Papers.arxiv_2307_13660.relaxObj_add`,
  `Papers.arxiv_2307_13660.relaxObj_smul`,
  `Papers.arxiv_2307_13660.relaxObj_lineSegment`: bilinear symmetry, exact quadratic expansion,
  and line-segment restriction of $\sigma_c$.
- `Papers.arxiv_2307_13660.gradFrobCLM`,
  `Papers.arxiv_2307_13660.hasFDerivAt_relaxObj`: continuous linear gradient functional and
  exact Fréchet differentiability of $\sigma_c$.
- `Papers.arxiv_2307_13660.exists_vertex_isMinOn_frobInner_grad`,
  `Papers.arxiv_2307_13660.fwGap_nonneg`,
  `Papers.arxiv_2307_13660.fwGap_eq_frankWolfeGap`,
  `Papers.arxiv_2307_13660.fwGap_eq_zero_iff_stationary`,
  `Papers.arxiv_2307_13660.exists_isFrankWolfeSeqOn_relaxObj`: vertex attainment of the linear
  subproblem, bridge to `TauCeti.frankWolfeGap`, stationarity characterization, and existence of
  exact conditional-gradient trajectories on $\mathcal{S}$.

## Source correspondence

In `sections/3_minimization.tex`:
- Section 3.1 (Conditional gradient descent): `frobInner_gradRelaxObj_symm`, `gradRelaxObj_add`,
  `gradRelaxObj_smul`, `relaxObj_add`, `relaxObj_smul`, `relaxObj_lineSegment`, `gradFrobCLM`,
  `hasFDerivAt_relaxObj`, `exists_vertex_isMinOn_frobInner_grad`, `fwGap_nonneg`,
  `fwGap_eq_frankWolfeGap`, `fwGap_eq_zero_iff_stationary`, `exists_isFrankWolfeSeqOn_relaxObj`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Metric Set
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2307_13660

/-! ### Frank--Wolfe Calculus, Gap Characterization, and Trajectories -/

section FrankWolfeCalculus

variable {X : Type*} {Y : Type*}

private theorem entrywisePow_transpose {ι κ : Type*} (c : ℝ) (A : Matrix ι κ ℝ) :
    (entrywisePow c A)ᵀ = entrywisePow c Aᵀ := by
  ext i j
  rfl

private theorem frobInner_mul_symm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) {L : Matrix m m ℝ} {R : Matrix n n ℝ}
    (hL : Lᵀ = L) (hR : Rᵀ = R) :
    frobInner A (L * B * R) = frobInner B (L * A * R) := by
  rw [Matrix.mul_assoc L B R, frobInner_mul_right, hL, frobInner_mul_left, hR, frobInner_comm]

private theorem frobInner_transpose_mul_swap {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) (P : Matrix n m ℝ) (Q : Matrix n m ℝ) :
    frobInner A ((P * B * Q)ᵀ) = frobInner B ((Q * A * P)ᵀ) := by
  have h1 : (P * B * Q)ᵀ = Qᵀ * (Bᵀ * Pᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
  rw [h1, frobInner_mul_right, Matrix.transpose_transpose, frobInner_mul_left,
    Matrix.transpose_transpose, ← frobInner_transpose (Q * A * P) Bᵀ,
    Matrix.transpose_transpose, frobInner_comm]

/-- Self-adjointness of the linear gradient operator $\nabla\sigma_c$ with respect to the
Frobenius inner product: $\langle \mathbf{A}, \nabla\sigma_c(\mathbf{B}) \rangle =
\langle \mathbf{B}, \nabla\sigma_c(\mathbf{A}) \rangle$. -/
theorem frobInner_gradRelaxObj_symm [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (A B : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    frobInner A (gradRelaxObj X Y c B) = frobInner B (gradRelaxObj X Y c A) := by
  have hV : (entrywisePow c (blockV X Y))ᵀ = entrywisePow c (blockV X Y) := by
    rw [entrywisePow_transpose, blockV_transpose]
  have hVn : (entrywisePow c (-blockV X Y))ᵀ = entrywisePow c (-blockV X Y) := by
    rw [entrywisePow_transpose, Matrix.transpose_neg, blockV_transpose]
  have hU : (entrywisePow c (blockU X Y))ᵀ = entrywisePow c (blockU X Y) := by
    rw [entrywisePow_transpose, blockU_transpose]
  have hUn : (entrywisePow c (-blockU X Y))ᵀ = entrywisePow c (-blockU X Y) := by
    rw [entrywisePow_transpose, Matrix.transpose_neg, blockU_transpose]
  simp only [gradRelaxObj_def, frobInner_smul_right, Matrix.transpose_add, frobInner_add_right]
  congr 1
  rw [frobInner_mul_symm A B hV hUn, frobInner_mul_symm A B hVn hU,
    frobInner_transpose_mul_swap A B (entrywisePow c (blockW X Y)) (entrywisePow c (-blockW X Y)),
    frobInner_transpose_mul_swap A B (entrywisePow c (-blockW X Y)) (entrywisePow c (blockW X Y))]
  ring

/-- Additivity of $\nabla\sigma_c$. -/
theorem gradRelaxObj_add [Fintype X] [Fintype Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (c : ℝ) (S T : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    gradRelaxObj X Y c (S + T) = gradRelaxObj X Y c S + gradRelaxObj X Y c T := by
  simp only [gradRelaxObj_def, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add, smul_add]
  abel

/-- Homogeneity of $\nabla\sigma_c$. -/
theorem gradRelaxObj_smul [Fintype X] [Fintype Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (c : ℝ) (r : ℝ) (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    gradRelaxObj X Y c (r • S) = r • gradRelaxObj X Y c S := by
  simp only [gradRelaxObj_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    Matrix.transpose_smul, smul_comm (2 : ℝ) r]

/-- Exact quadratic expansion of $\sigma_c$:
$\sigma_c(\mathbf{S} + \mathbf{D}) = \sigma_c(\mathbf{S}) +
\langle \mathbf{D}, \nabla\sigma_c(\mathbf{S}) \rangle + \sigma_c(\mathbf{D})$. -/
theorem relaxObj_add [Fintype X] [Fintype Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (c : ℝ) (S D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    relaxObj X Y c (S + D) =
      relaxObj X Y c S + frobInner D (gradRelaxObj X Y c S) + relaxObj X Y c D := by
  rw [relaxObj_eq_half_frobInner_grad, gradRelaxObj_add, frobInner_add_left,
    frobInner_add_right, frobInner_add_right, frobInner_gradRelaxObj_symm c S D,
    relaxObj_eq_half_frobInner_grad X Y c S, relaxObj_eq_half_frobInner_grad X Y c D]
  ring

/-- Quadratic scaling of $\sigma_c$: $\sigma_c(r\mathbf{S}) = r^2 \sigma_c(\mathbf{S})$. -/
theorem relaxObj_smul [Fintype X] [Fintype Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (c : ℝ) (r : ℝ) (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    relaxObj X Y c (r • S) = r ^ 2 * relaxObj X Y c S := by
  rw [relaxObj_eq_half_frobInner_grad, gradRelaxObj_smul, frobInner_smul_left,
    frobInner_smul_right, relaxObj_eq_half_frobInner_grad]
  ring

/-- Quadratic restriction of $\sigma_c$ along a line segment $\gamma\mathbf{S} +
(1 - \gamma)\mathbf{D}$. -/
theorem relaxObj_lineSegment [Fintype X] [Fintype Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (c : ℝ) (γ : ℝ) (S D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    relaxObj X Y c (γ • S + (1 - γ) • D) =
      γ ^ 2 * relaxObj X Y c S +
        γ * (1 - γ) * frobInner D (gradRelaxObj X Y c S) +
        (1 - γ) ^ 2 * relaxObj X Y c D := by
  simp only [relaxObj_add, relaxObj_smul, frobInner_smul_left, frobInner_smul_right,
    gradRelaxObj_smul]
  ring

attribute [-instance] instTopologicalSpaceMatrix in
/-- Continuous linear functional $\mathbf{D} \mapsto \langle \mathbf{D},
\nabla\sigma_c(\mathbf{S}) \rangle$ representing the Fréchet derivative of $\sigma_c$ at
$\mathbf{S}$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def gradFrobCLM (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    Matrix (X ⊕ Y) (Y ⊕ X) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun D ↦ frobInner D (gradRelaxObj X Y c S)
      map_add' := fun D₁ D₂ ↦ frobInner_add_left D₁ D₂ _
      map_smul' := fun r D ↦ frobInner_smul_left r D _ }

attribute [-instance] instTopologicalSpaceMatrix in
/-- Definitional formula for `gradFrobCLM`. -/
theorem gradFrobCLM_def (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    gradFrobCLM X Y c S =
      LinearMap.toContinuousLinearMap
        { toFun := fun D ↦ frobInner D (gradRelaxObj X Y c S)
          map_add' := fun D₁ D₂ ↦ frobInner_add_left D₁ D₂ _
          map_smul' := fun r D ↦ frobInner_smul_left r D _ } :=
  rfl

attribute [-instance] instTopologicalSpaceMatrix in
/-- Application lemma for `gradFrobCLM`. -/
@[simp]
theorem gradFrobCLM_apply (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    gradFrobCLM X Y c S D = frobInner D (gradRelaxObj X Y c S) :=
  rfl

attribute [-instance] instTopologicalSpaceMatrix in
private noncomputable def gradRelaxObjCLM (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) :
    Matrix (X ⊕ Y) (Y ⊕ X) ℝ →L[ℝ] Matrix (X ⊕ Y) (Y ⊕ X) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := gradRelaxObj X Y c
      map_add' := gradRelaxObj_add c
      map_smul' := gradRelaxObj_smul c }

private theorem norm_frobInner_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) :
    ‖frobInner A B‖ ≤ (Fintype.card ι * Fintype.card κ : ℝ) * ‖A‖ * ‖B‖ := by
  rw [Real.norm_eq_abs, frobInner_def]
  calc |∑ i : ι, ∑ j : κ, A i j * B i j|
      ≤ ∑ i : ι, |∑ j : κ, A i j * B i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : κ, |A i j * B i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ∑ _j : κ, ‖A‖ * ‖B‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (Matrix.norm_apply_le_norm A)
          (Matrix.norm_apply_le_norm B) (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι * Fintype.card κ : ℝ) * ‖A‖ * ‖B‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

attribute [-instance] instTopologicalSpaceMatrix in
/-- Exact Fréchet differentiability of $\sigma_c$ with derivative `gradFrobCLM X Y c S`. -/
theorem hasFDerivAt_relaxObj [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    HasFDerivAt (relaxObj X Y c) (gradFrobCLM X Y c S) S := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have hsub : ∀ D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ,
      relaxObj X Y c (S + D) - relaxObj X Y c S - gradFrobCLM X Y c S D =
        relaxObj X Y c D := by
    intro D
    rw [relaxObj_add, gradFrobCLM_apply]
    ring
  simp_rw [hsub]
  let L := gradRelaxObjCLM X Y c
  let C : ℝ := (1 / 2) * (Fintype.card (X ⊕ Y) * Fintype.card (Y ⊕ X) : ℝ) * ‖L‖
  have hbound : ∀ D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ, ‖relaxObj X Y c D‖ ≤ C * ‖D‖ ^ 2 := by
    intro D
    rw [relaxObj_eq_half_frobInner_grad, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hL : ‖gradRelaxObj X Y c D‖ ≤ ‖L‖ * ‖D‖ := L.le_opNorm D
    have h1 := norm_frobInner_le D (gradRelaxObj X Y c D)
    rw [Real.norm_eq_abs] at h1
    calc (1 / 2) * |frobInner D (gradRelaxObj X Y c D)|
        ≤ (1 / 2) * ((Fintype.card (X ⊕ Y) * Fintype.card (Y ⊕ X) : ℝ) * ‖D‖ *
            ‖gradRelaxObj X Y c D‖) := by gcongr
      _ ≤ (1 / 2) * ((Fintype.card (X ⊕ Y) * Fintype.card (Y ⊕ X) : ℝ) * ‖D‖ *
            (‖L‖ * ‖D‖)) := by gcongr
      _ = C * ‖D‖ ^ 2 := by dsimp [C]; ring
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hδ : 0 < ε / (C + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) hδ] with D hD
  rw [Metric.mem_ball, dist_zero_right] at hD
  have hCD : C * ‖D‖ ≤ ε := by
    calc C * ‖D‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hD.le hC
      _ ≤ (C + 1) * (ε / (C + 1)) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ ε (by linarith)
  calc ‖relaxObj X Y c D‖
      ≤ C * ‖D‖ ^ 2 := hbound D
    _ = (C * ‖D‖) * ‖D‖ := by ring
    _ ≤ ε * ‖D‖ := mul_le_mul_of_nonneg_right hCD (norm_nonneg D)

/-- Existence of a binary vertex $\mathbf{R} \in \mathcal{R}$ attaining the minimum of the
Frank--Wolfe linear subproblem $\min_{\mathbf{D} \in \mathcal{S}} \langle \mathbf{D},
\nabla\sigma_c(\mathbf{S}) \rangle$. -/
theorem exists_vertex_isMinOn_frobInner_grad [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    ∃ R ∈ biMappingVertices X Y,
      IsMinOn (fun D ↦ frobInner D (gradRelaxObj X Y c S)) (biMappingPolytope X Y) R := by
  have hfin := finite_biMappingVertices X Y
  have hne := nonempty_biMappingVertices X Y
  let fs := hfin.toFinset
  have hfs_ne : fs.Nonempty := hfin.toFinset_nonempty.mpr hne
  obtain ⟨R, hRfs, hmin⟩ := Finset.exists_min_image fs
    (fun D ↦ frobInner D (gradRelaxObj X Y c S)) hfs_ne
  refine ⟨R, hfin.mem_toFinset.mp hRfs, ?_⟩
  have hconv : Convex ℝ {D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ |
      frobInner R (gradRelaxObj X Y c S) ≤ frobInner D (gradRelaxObj X Y c S)} := by
    intro D₁ hD₁ D₂ hD₂ a b ha hb hab
    simp only [mem_ofPred_eq, frobInner_add_left, frobInner_smul_left] at hD₁ hD₂ ⊢
    calc frobInner R (gradRelaxObj X Y c S)
        = (a + b) * frobInner R (gradRelaxObj X Y c S) := by rw [hab, one_mul]
      _ = a * frobInner R (gradRelaxObj X Y c S) + b * frobInner R (gradRelaxObj X Y c S) :=
          add_mul _ _ _
      _ ≤ a * frobInner D₁ (gradRelaxObj X Y c S) + b * frobInner D₂ (gradRelaxObj X Y c S) :=
          add_le_add (mul_le_mul_of_nonneg_left hD₁ ha) (mul_le_mul_of_nonneg_left hD₂ hb)
  intro D hD
  rw [← convexHull_biMappingVertices_eq] at hD
  exact convexHull_min (fun R' hR' ↦ hmin R' (hfin.mem_toFinset.mpr hR')) hconv hD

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

private theorem continuous_frobInner_sub_left [Fintype X] [Fintype Y]
    (S G : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    Continuous fun D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ ↦ frobInner (S - D) G := by
  simp only [frobInner_def, Matrix.sub_apply]
  refine continuous_sum_finset Finset.univ _ fun i _ ↦
    continuous_sum_finset Finset.univ _ fun j _ ↦ ?_
  exact (continuous_const.sub (continuous_apply_apply i j)).mul continuous_const

private theorem bddAbove_fwGap_image [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    BddAbove ((fun D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ ↦ frobInner (S - D) (gradRelaxObj X Y c S)) ''
      biMappingPolytope X Y) :=
  ((isCompact_biMappingPolytope X Y).image
    (continuous_frobInner_sub_left S (gradRelaxObj X Y c S))).bddAbove

/-- Nonnegativity of the Frank--Wolfe gap at any point $\mathbf{S} \in \mathcal{S}$. -/
theorem fwGap_nonneg [Fintype X] [Fintype Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (c : ℝ) {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S ∈ biMappingPolytope X Y) :
    0 ≤ fwGap X Y c S := by
  rw [fwGap_def]
  have h0 : (0 : ℝ) ∈
      (fun D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ ↦ frobInner (S - D) (gradRelaxObj X Y c S)) ''
        biMappingPolytope X Y :=
    ⟨S, hS, by simp [frobInner_def]⟩
  exact le_csSup (bddAbove_fwGap_image c S) h0

attribute [-instance] instTopologicalSpaceMatrix in
/-- Definitional coincidence of `fwGap` with `TauCeti.frankWolfeGap` driven by `gradFrobCLM`. -/
theorem fwGap_eq_frankWolfeGap [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    fwGap X Y c S =
      TauCeti.frankWolfeGap (biMappingPolytope X Y)
        (fun M ↦ (gradFrobCLM X Y c M).toLinearMap) S := by
  rw [fwGap_def, TauCeti.frankWolfeGap_def]
  rfl

/-- Characterization of stationarity via vanishing of the Frank--Wolfe gap: for
$\mathbf{S} \in \mathcal{S}$, the Frank--Wolfe gap is zero if and only if
$\langle \mathbf{D} - \mathbf{S}, \nabla\sigma_c(\mathbf{S}) \rangle \ge 0$ for all
$\mathbf{D} \in \mathcal{S}$. -/
theorem fwGap_eq_zero_iff_stationary [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S ∈ biMappingPolytope X Y) :
    fwGap X Y c S = 0 ↔
      ∀ D ∈ biMappingPolytope X Y, 0 ≤ frobInner (D - S) (gradRelaxObj X Y c S) := by
  have hne : ((fun D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ ↦ frobInner (S - D) (gradRelaxObj X Y c S)) ''
      biMappingPolytope X Y).Nonempty := ⟨_, ⟨S, hS, rfl⟩⟩
  rw [le_antisymm_iff, and_iff_left (fwGap_nonneg c hS), fwGap_def,
    csSup_le_iff (bddAbove_fwGap_image c S) hne]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h D hD ↦ ?_, fun h D hD ↦ ?_⟩
  · have h1 := h D hD
    have hneg : frobInner (S - D) (gradRelaxObj X Y c S) =
        -frobInner (D - S) (gradRelaxObj X Y c S) := by
      have : S - D = (-1 : ℝ) • (D - S) := by ext i j; simp
      rw [this, frobInner_smul_left]; ring
    linarith
  · have h1 := h D hD
    have hneg : frobInner (S - D) (gradRelaxObj X Y c S) =
        -frobInner (D - S) (gradRelaxObj X Y c S) := by
      have : S - D = (-1 : ℝ) • (D - S) := by ext i j; simp
      rw [this, frobInner_smul_left]; ring
    linarith

attribute [-instance] instTopologicalSpaceMatrix in
private theorem isCompact_biMappingPolytope_elementwise (X Y : Type*) [Fintype X] [Fintype Y] :
    IsCompact (biMappingPolytope X Y) := by
  classical
  have hclosed : IsClosed (biMappingPolytope X Y) := by
    have hentry : ∀ i j, Continuous fun M : Matrix (X ⊕ Y) (Y ⊕ X) ℝ ↦ M i j := fun i j ↦
      (continuous_apply j).comp (continuous_apply i)
    have h1 : IsClosed {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ | ∀ i j, 0 ≤ S i j} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (hentry i j)
    have h2 : IsClosed {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ |
        ∀ x x', S (Sum.inl x) (Sum.inr x') = 0} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun x' ↦
        isClosed_eq (hentry _ _) continuous_const
    have h3 : IsClosed {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ |
        ∀ y y', S (Sum.inr y) (Sum.inl y') = 0} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun y ↦ isClosed_iInter fun y' ↦
        isClosed_eq (hentry _ _) continuous_const
    have h4 : IsClosed {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ | ∀ i, ∑ j, S i j = 1} := by
      simp only [ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
      induction (Finset.univ : Finset (Y ⊕ X)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hentry i a).add ih
    exact h1.inter (h2.inter (h3.inter h4))
  refine (isCompact_closedBall (0 : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) 1).of_isClosed_subset
    hclosed fun S hS ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
  intro i j
  have hcc := mem_Icc_of_mem_biMappingPolytope hS i j
  exact abs_le.mpr ⟨by linarith [hcc.1], hcc.2⟩

attribute [-instance] instTopologicalSpaceMatrix in
/-- Existence of an exact Frank--Wolfe conditional-gradient trajectory on $\mathcal{S}$ starting
from any $\mathbf{S}_0 \in \mathcal{S}$. -/
theorem exists_isFrankWolfeSeqOn_relaxObj [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) (Ccurv : ℝ)
    {S₀ : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS₀ : S₀ ∈ biMappingPolytope X Y) :
    ∃ S : ℕ → Matrix (X ⊕ Y) (Y ⊕ X) ℝ,
      S 0 = S₀ ∧
        TauCeti.IsFrankWolfeSeqOn (biMappingPolytope X Y) Ccurv 0
          (fun M ↦ (gradFrobCLM X Y c M).toLinearMap) S :=
  TauCeti.exists_isFrankWolfeSeqOn_of_isCompact (convex_biMappingPolytope X Y)
    (isCompact_biMappingPolytope_elementwise X Y) (gradFrobCLM X Y c) Ccurv hS₀

end FrankWolfeCalculus

end Papers.arxiv_2307_13660

end
