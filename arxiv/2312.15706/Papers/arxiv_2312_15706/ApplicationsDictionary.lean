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

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2312_15706.ApplicationsLearning

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dictionary Learning Application and Section 7 Intended-Domain Witnesses

Formalization of the Dictionary Learning model and stationarity analysis in Section 7.5
(`\label{Sec:Numerics}`, L3070--3089) of Christian Kanzow and Felix Weiß, *An Exact Penalty Approach
for General $\ell_0$-Sparse Optimization Problems* (`arXiv:2312.15706`,
`main_penalty.tex`), together with non-degenerate `Fin 2`
intended-domain witnesses covering Sections 7.2--7.5:

1. **Dictionary Learning (Section 7.5, L3070--3089)**:
   Frobenius-norm objective `dictF`, closed/convex/compact row-ball `dictFeasibleX`, Hilbert
   metric projection `dictProj`, exact partial gradients `dictGradC` and `dictGradD`,
   variational-inequality stationarity of accumulation points from projection residual decay, and
   `IsSStationary` at $(0, 0, 0)$.
2. **Non-degenerate `Fin 2` witnesses**: `exists_nontrivial_sec7_witness` across SCBP, logistic
   regression and variable splitting, SVM, and dictionary learning.

## Main declarations

- `dictFeasibleX`, `matrixEquivEuclidean`, `frobInnerDual`, `dictFeasibleXE`,
  `nonempty_dictFeasibleX`, `convex_dictFeasibleX`, `isClosed_dictFeasibleX`,
  `isCompact_dictFeasibleX`, `dictProj`, `dictProj_mem`, `continuous_dictProj`, `dictF`,
  `dictGradC`, `dictGradD`, `continuous_dictGradD`, `contDiff_dictF`, `hasFDerivAt_dictF_joint`,
  `hasFDerivAt_dictF_Cpos`, `hasFDerivAt_dictF_Cneg`, `hasFDerivAt_dictF_D`,
  `dict_isVariationalInequalitySol_of_tendsto_projRes`, `dictObjEReal`, `dictFeasibleDomain`,
  `isSStationary_dict_zero`.
- `exists_nontrivial_sec7_witness`.

## Source correspondence

Anchored to `main_penalty.tex` (`\label{Sec:Numerics}`, Sec. 7.5,
L3070--3089).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_15706

/-! ### 1. Dictionary Learning (Section 7.5, L3070--3089) -/

section DictionaryLearning

private lemma continuous_finset_sum_local {X ι M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Dictionary feasible row-norm unit-ball set
$X = \{D \in \mathbb{R}^{l \times n} \mid \forall j,\, \|D_j\|_2^2 \le 1\}$ (L3076--3077). -/
def dictFeasibleX (l n : ℕ) : Set (Matrix (Fin l) (Fin n) ℝ) :=
  {D | ∀ j : Fin l, ∑ k : Fin n, (D j k) ^ 2 ≤ 1}

lemma dictFeasibleX_def (l n : ℕ) :
    dictFeasibleX l n = {D | ∀ j : Fin l, ∑ k : Fin n, (D j k) ^ 2 ≤ 1} := rfl

@[simp, grind =] lemma mem_dictFeasibleX_iff {l n : ℕ} {D : Matrix (Fin l) (Fin n) ℝ} :
    D ∈ dictFeasibleX l n ↔ ∀ j : Fin l, ∑ k : Fin n, (D j k) ^ 2 ≤ 1 := Iff.rfl

/-- Linear isometric equivalence between Frobenius-normed matrices `Matrix (Fin r) (Fin c) ℝ`
and `EuclideanSpace ℝ (Fin r × Fin c)`. -/
noncomputable def matrixEquivEuclidean (r c : ℕ) :
    Matrix (Fin r) (Fin c) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r × Fin c) where
  toFun M := WithLp.toLp 2 (fun p : Fin r × Fin c ↦ M p.1 p.2)
  invFun v := Matrix.of (fun i j ↦ v (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext ⟨i, j⟩; rfl
  norm_map' M := by
    rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow,
      Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖M i j‖ ^ 2 = ‖M i j‖ ^ (2 : ℝ)
    rw [Real.rpow_two]

@[simp] lemma matrixEquivEuclidean_apply {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (i : Fin r) (j : Fin c) : matrixEquivEuclidean r c M (i, j) = M i j := rfl

@[simp] lemma matrixEquivEuclidean_symm_apply {r c : ℕ}
    (v : EuclideanSpace ℝ (Fin r × Fin c)) (i : Fin r) (j : Fin c) :
    (matrixEquivEuclidean r c).symm v i j = v (i, j) := rfl

lemma inner_matrixEquivEuclidean {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℝ) :
    ⟪matrixEquivEuclidean r c A, matrixEquivEuclidean r c B⟫_ℝ = Matrix.frobInner A B := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    matrixEquivEuclidean_apply, Matrix.frobInner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Continuous dual functional `d ↦ Matrix.frobInner M d` on `Matrix (Fin r) (Fin c) ℝ`. -/
noncomputable def frobInnerDual {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    StrongDual ℝ (Matrix (Fin r) (Fin c) ℝ) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin r × Fin c))
    (matrixEquivEuclidean r c M)).comp (matrixEquivEuclidean r c).toContinuousLinearMap

@[simp] lemma frobInnerDual_apply {r c : ℕ} (M d : Matrix (Fin r) (Fin c) ℝ) :
    frobInnerDual M d = Matrix.frobInner M d := by
  simp only [frobInnerDual, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  exact inner_matrixEquivEuclidean M d

/-- `dictFeasibleX l n` is nonempty (`0 ∈ dictFeasibleX l n`). -/
theorem nonempty_dictFeasibleX (l n : ℕ) : (dictFeasibleX l n).Nonempty :=
  ⟨0, fun _ ↦ by simp⟩

/-- `dictFeasibleX l n` is convex. -/
theorem convex_dictFeasibleX (l n : ℕ) : Convex ℝ (dictFeasibleX l n) := by
  intro D₁ hD₁ D₂ hD₂ a b ha hb hab j
  let v₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (D₁ j)
  let v₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (D₂ j)
  have h1 : ‖v₁‖ ≤ 1 := by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_le_one]
    simpa [v₁, Real.norm_eq_abs, sq_abs] using hD₁ j
  have h2 : ‖v₂‖ ≤ 1 := by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_le_one]
    simpa [v₂, Real.norm_eq_abs, sq_abs] using hD₂ j
  have hcomb : ‖a • v₁ + b • v₂‖ ≤ 1 := by
    calc ‖a • v₁ + b • v₂‖ ≤ ‖a • v₁‖ + ‖b • v₂‖ := norm_add_le _ _
      _ = |a| * ‖v₁‖ + |b| * ‖v₂‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ = a * ‖v₁‖ + b * ‖v₂‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
          (mul_le_mul_of_nonneg_left h2 hb)
      _ = 1 := by linarith
  have hsq : ‖a • v₁ + b • v₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (a • v₁ + b • v₂)]
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  simpa [v₁, v₂, Real.norm_eq_abs, sq_abs] using hsq

/-- `dictFeasibleX l n` is closed in the Frobenius metric topology. -/
theorem isClosed_dictFeasibleX (l n : ℕ) : IsClosed (dictFeasibleX l n) := by
  rw [show dictFeasibleX l n = ⋂ j : Fin l, {D : Matrix (Fin l) (Fin n) ℝ |
      ∑ k : Fin n, (D j k) ^ 2 ≤ 1} from by ext; simp [mem_dictFeasibleX_iff]]
  refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
  refine continuous_finset_sum_local Finset.univ (fun k (D : Matrix (Fin l) (Fin n) ℝ) ↦
    (D j k) ^ 2) fun k _ ↦ ?_
  have hcoord : Continuous (fun D : Matrix (Fin l) (Fin n) ℝ ↦ D j k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (j, k)).continuous.comp (matrixEquivEuclidean l n).continuous
  exact hcoord.pow 2

/-- `dictFeasibleX l n` is compact. -/
theorem isCompact_dictFeasibleX (l n : ℕ) : IsCompact (dictFeasibleX l n) := by
  refine (isCompact_closedBall (0 : Matrix (Fin l) (Fin n) ℝ) (Real.sqrt l)).of_isClosed_subset
    (isClosed_dictFeasibleX l n) fun D hD ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg D)]
  refine Real.sqrt_le_sqrt ?_
  rw [← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_eq_sum]
  calc ∑ j : Fin l, ∑ k : Fin n, D j k * D j k
      = ∑ j : Fin l, ∑ k : Fin n, (D j k) ^ 2 := by simp_rw [sq]
    _ ≤ ∑ _j : Fin l, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hD j
    _ = (l : ℝ) := by simp

/-- Image of `dictFeasibleX l n` under `matrixEquivEuclidean l n`. -/
noncomputable def dictFeasibleXE (l n : ℕ) : Set (EuclideanSpace ℝ (Fin l × Fin n)) :=
  matrixEquivEuclidean l n '' dictFeasibleX l n

lemma nonempty_dictFeasibleXE (l n : ℕ) : (dictFeasibleXE l n).Nonempty :=
  (nonempty_dictFeasibleX l n).image _

lemma isClosed_dictFeasibleXE (l n : ℕ) : IsClosed (dictFeasibleXE l n) :=
  (isCompact_dictFeasibleX l n).image (matrixEquivEuclidean l n).continuous |>.isClosed

lemma isComplete_dictFeasibleXE (l n : ℕ) : IsComplete (dictFeasibleXE l n) :=
  (isClosed_dictFeasibleXE l n).isComplete

lemma convex_dictFeasibleXE (l n : ℕ) : Convex ℝ (dictFeasibleXE l n) :=
  (convex_dictFeasibleX l n).linear_image (matrixEquivEuclidean l n).toLinearMap

/-- Unique metric projection $P_X$ onto `dictFeasibleX l n` under the Frobenius norm (L3081--3084),
defined via `GameTheory.hilbertProjection` transported along `matrixEquivEuclidean l n`. -/
noncomputable def dictProj (l n : ℕ) (D : Matrix (Fin l) (Fin n) ℝ) :
    Matrix (Fin l) (Fin n) ℝ :=
  (matrixEquivEuclidean l n).symm
    (GameTheory.hilbertProjection (dictFeasibleXE l n) (nonempty_dictFeasibleXE l n)
      (isComplete_dictFeasibleXE l n) (convex_dictFeasibleXE l n) (matrixEquivEuclidean l n D))

/-- `dictProj l n D` always lies in `dictFeasibleX l n`. -/
theorem dictProj_mem (l n : ℕ) (D : Matrix (Fin l) (Fin n) ℝ) :
    dictProj l n D ∈ dictFeasibleX l n := by
  have hm := GameTheory.hilbertProjection_mem (dictFeasibleXE l n) (nonempty_dictFeasibleXE l n)
    (isComplete_dictFeasibleXE l n) (convex_dictFeasibleXE l n) (matrixEquivEuclidean l n D)
  rcases hm with ⟨P, hPX, hP⟩
  have hEq : dictProj l n D = P := by
    dsimp only [dictProj]
    rw [← hP, (matrixEquivEuclidean l n).symm_apply_apply]
  rwa [hEq]

/-- Continuity of `dictProj l n` with respect to the Frobenius norm. -/
theorem continuous_dictProj (l n : ℕ) : Continuous (dictProj l n) :=
  (matrixEquivEuclidean l n).symm.continuous.comp
    ((GameTheory.continuous_hilbertProjection (dictFeasibleXE l n) (nonempty_dictFeasibleXE l n)
      (isComplete_dictFeasibleXE l n) (convex_dictFeasibleXE l n)).comp
        (matrixEquivEuclidean l n).continuous)

/-- Dictionary learning smooth objective
$F(C_+, C_-, D) = \frac{1}{2} \|Z - D^\top (C_+ - C_-)\|_F^2$ from Section 7.5 (L3082). -/
noncomputable def dictF {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (Cp Cm : Matrix (Fin l) (Fin m) ℝ) (D : Matrix (Fin l) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖Z - Dᵀ * (Cp - Cm)‖ ^ 2

lemma dictF_def {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (Cp Cm : Matrix (Fin l) (Fin m) ℝ) (D : Matrix (Fin l) (Fin n) ℝ) :
    dictF Z Cp Cm D = (1 / 2 : ℝ) * ‖Z - Dᵀ * (Cp - Cm)‖ ^ 2 := rfl

lemma dictF_eq_half_frobInner {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (Cp Cm : Matrix (Fin l) (Fin m) ℝ) (D : Matrix (Fin l) (Fin n) ℝ) :
    dictF Z Cp Cm D =
      (1 / 2 : ℝ) * Matrix.frobInner (Z - Dᵀ * (Cp - Cm)) (Z - Dᵀ * (Cp - Cm)) := by
  rw [dictF_def, ← Matrix.frobInner_self_eq_norm_sq]

/-- Gradient $\nabla_{C_+} F(C_+, C_-, D) = D D^\top (C_+ - C_-) - D Z$ (L3087). -/
def dictGradC {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (Cp Cm : Matrix (Fin l) (Fin m) ℝ) (D : Matrix (Fin l) (Fin n) ℝ) :
    Matrix (Fin l) (Fin m) ℝ :=
  D * Dᵀ * (Cp - Cm) - D * Z

/-- Gradient $\nabla_D F(C_+, C_-, D) = (C_+ - C_-)(C_+ - C_-)^\top D - (C_+ - C_-) Z^\top$
(L3087). -/
def dictGradD {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (Cp Cm : Matrix (Fin l) (Fin m) ℝ) (D : Matrix (Fin l) (Fin n) ℝ) :
    Matrix (Fin l) (Fin n) ℝ :=
  (Cp - Cm) * (Cp - Cm)ᵀ * D - (Cp - Cm) * Zᵀ

@[simp] lemma dictGradC_zero {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
    dictGradC Z (0 : Matrix (Fin l) (Fin m) ℝ) 0 (0 : Matrix (Fin l) (Fin n) ℝ) = 0 := by
  simp [dictGradC]

@[simp] lemma dictGradD_zero {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
    dictGradD Z (0 : Matrix (Fin l) (Fin m) ℝ) 0 (0 : Matrix (Fin l) (Fin n) ℝ) = 0 := by
  simp [dictGradD]

/-- Continuity of `dictGradD Z` in `(Cp, Cm, D)`. -/
theorem continuous_dictGradD {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
    Continuous (fun w :
        Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ ↦
      dictGradD Z w.1 w.2.1 w.2.2) := by
  let E := Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ
  have h_entry : ∀ i j, Continuous (fun w : E ↦ dictGradD Z w.1 w.2.1 w.2.2 i j) := fun i j ↦ by
    have hc1 : ∀ a b, Continuous (fun w : E ↦ w.1 a b) := fun a b ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (a, b)).continuous.comp
        (matrixEquivEuclidean l m).continuous).comp continuous_fst
    have hc2 : ∀ a b, Continuous (fun w : E ↦ w.2.1 a b) := fun a b ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (a, b)).continuous.comp
        (matrixEquivEuclidean l m).continuous).comp (continuous_fst.comp continuous_snd)
    have hD : ∀ a b, Continuous (fun w : E ↦ w.2.2 a b) := fun a b ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (a, b)).continuous.comp
        (matrixEquivEuclidean l n).continuous).comp (continuous_snd.comp continuous_snd)
    simp only [dictGradD, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine (continuous_finset_sum_local Finset.univ (fun r (w : E) ↦
        (∑ s : Fin m, (w.1 i s - w.2.1 i s) * (w.1 r s - w.2.1 r s)) * w.2.2 r j) fun r _ ↦
      (continuous_finset_sum_local Finset.univ (fun s (w : E) ↦
          (w.1 i s - w.2.1 i s) * (w.1 r s - w.2.1 r s)) fun s _ ↦
        ((hc1 i s).sub (hc2 i s)).mul ((hc1 r s).sub (hc2 r s))).mul (hD r j)).sub
      (continuous_finset_sum_local Finset.univ (fun s (w : E) ↦
          (w.1 i s - w.2.1 i s) * Z j s) fun s _ ↦
        ((hc1 i s).sub (hc2 i s)).mul continuous_const)
  have hfun : (fun w : E ↦ dictGradD Z w.1 w.2.1 w.2.2) =
      fun w ↦ (matrixEquivEuclidean l n).symm
        (WithLp.toLp 2 (fun p : Fin l × Fin n ↦ dictGradD Z w.1 w.2.1 w.2.2 p.1 p.2)) :=
    funext fun w ↦ by ext i j; rfl
  rw [hfun]
  exact (matrixEquivEuclidean l n).symm.continuous.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin l × Fin n ↦ ℝ)).comp
      (continuous_pi fun p : Fin l × Fin n ↦ h_entry p.1 p.2))

private lemma frobInner_neg_transpose_mul_left {l m n : ℕ}
    (R : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin l) (Fin n) ℝ)
    (dC : Matrix (Fin l) (Fin m) ℝ) :
    Matrix.frobInner R (-(Dᵀ * dC)) = Matrix.frobInner (-(D * R)) dC := by
  simp only [Matrix.frobInner_eq_sum, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
    mul_neg, Finset.sum_neg_distrib, neg_mul]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin l)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin l)))]
  symm
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma frobInner_neg_transpose_mul_right {l m n : ℕ}
    (R : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin l) (Fin m) ℝ)
    (dD : Matrix (Fin l) (Fin n) ℝ) :
    Matrix.frobInner R (-(dDᵀ * C)) = Matrix.frobInner (-(C * Rᵀ)) dD := by
  simp only [Matrix.frobInner_eq_sum, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
    mul_neg, Finset.sum_neg_distrib, neg_mul]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin l)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin l)))]
  symm
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin m)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma frobInner_bilinear_bound_aux {l m n : ℕ}
    (A : Matrix (Fin l) (Fin n) ℝ) (B : Matrix (Fin l) (Fin m) ℝ) :
    ‖Aᵀ * B‖ ≤ ‖A‖ * ‖B‖ := by
  calc ‖Aᵀ * B‖ ≤ ‖Aᵀ‖ * ‖B‖ := Matrix.frobenius_norm_mul Aᵀ B
    _ = ‖A‖ * ‖B‖ := by rw [Matrix.frobenius_norm_transpose]

private lemma dict_mul_bilinear {l m n : ℕ} :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin l) (Fin n) ℝ × Matrix (Fin l) (Fin m) ℝ ↦ p.1ᵀ * p.2) where
  add_left := fun A₁ A₂ B ↦ by rw [Matrix.transpose_add, Matrix.add_mul]
  smul_left := fun c A B ↦ by rw [Matrix.transpose_smul, Matrix.smul_mul]
  add_right := fun A B₁ B₂ ↦ Matrix.mul_add Aᵀ B₁ B₂
  smul_right := fun c A B ↦ Matrix.mul_smul Aᵀ c B
  bound := ⟨1, zero_lt_one, fun A B ↦ by simpa using frobInner_bilinear_bound_aux A B⟩

/-- `dictF Z` is jointly $C^\infty$ in `(Cp, Cm, D)`. -/
theorem contDiff_dictF {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
    ContDiff ℝ ⊤ (fun w :
        Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ ↦
      dictF Z w.1 w.2.1 w.2.2) := by
  have hres : ContDiff ℝ ⊤ (fun w :
      Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ ↦
      matrixEquivEuclidean n m (Z - w.2.2ᵀ * (w.1 - w.2.1))) := by
    have hD : ContDiff ℝ ⊤ (fun w :
        Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ ↦
        w.2.2) := contDiff_snd.comp contDiff_snd
    have hC : ContDiff ℝ ⊤ (fun w :
        Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ ↦
        w.1 - w.2.1) := contDiff_fst.sub (contDiff_fst.comp contDiff_snd)
    have hDC := dict_mul_bilinear.contDiff.comp (hD.prodMk hC)
    exact (matrixEquivEuclidean n m).toContinuousLinearMap.contDiff.comp (contDiff_const.sub hDC)
  have heq : (fun w :
      Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ ↦
      dictF Z w.1 w.2.1 w.2.2) =
      fun w ↦ (1 / 2 : ℝ) * ⟪matrixEquivEuclidean n m (Z - w.2.2ᵀ * (w.1 - w.2.1)),
        matrixEquivEuclidean n m (Z - w.2.2ᵀ * (w.1 - w.2.1))⟫_ℝ := funext fun w ↦ by
    rw [dictF_def, real_inner_self_eq_norm_sq, (matrixEquivEuclidean n m).norm_map]
  rw [heq]
  exact contDiff_const.mul
    ((isBoundedBilinearMap_inner (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin n × Fin m))).contDiff.comp (hres.prodMk hres))

/-- Joint Fréchet derivative of `dictF Z` at `(Cp, Cm, D)` in terms of `dictGradC` and `dictGradD`
(L3087). -/
theorem hasFDerivAt_dictF_joint {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (Cp Cm : Matrix (Fin l) (Fin m) ℝ) (D : Matrix (Fin l) (Fin n) ℝ) :
    HasFDerivAt (fun w :
        Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ ↦
      dictF Z w.1 w.2.1 w.2.2)
      ((frobInnerDual (dictGradC Z Cp Cm D)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (frobInnerDual (-dictGradC Z Cp Cm D)).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        (frobInnerDual (dictGradD Z Cp Cm D)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      (Cp, Cm, D) := by
  let R : Matrix (Fin n) (Fin m) ℝ := Z - Dᵀ * (Cp - Cm)
  have hD : HasFDerivAt (fun w :
      Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ ↦ w.2.2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) (Cp, Cm, D) :=
    hasFDerivAt_snd.snd
  have hC : HasFDerivAt (fun w :
      Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ ↦
      w.1 - w.2.1)
      (ContinuousLinearMap.fst ℝ _ _ -
        (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) (Cp, Cm, D) :=
    hasFDerivAt_fst.sub hasFDerivAt_snd.fst
  have hmul := (dict_mul_bilinear.hasFDerivAt (D, Cp - Cm)).comp (Cp, Cm, D) (hD.prodMk hC)
  have hg := (matrixEquivEuclidean n m).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp
    (Cp, Cm, D) (hmul.const_sub Z)
  have hnorm : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n × Fin m) ↦ (1 / 2 : ℝ) * ⟪v, v⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin m))
        (matrixEquivEuclidean n m (Z - Dᵀ * (Cp - Cm))))
      (matrixEquivEuclidean n m (Z - Dᵀ * (Cp - Cm))) := by
    have h0 := (HasFDerivAt.inner ℝ (hasFDerivAt_id (𝕜 := ℝ) (matrixEquivEuclidean n m R))
      (hasFDerivAt_id (𝕜 := ℝ) (matrixEquivEuclidean n m R))).const_mul (1 / 2 : ℝ)
    refine h0.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, id_eq]
    rw [real_inner_comm v (matrixEquivEuclidean n m R)]; ring
  have hcomp := hnorm.comp (Cp, Cm, D) hg
  have heq : (fun w :
      Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ ↦
      dictF Z w.1 w.2.1 w.2.2) =
      fun w ↦ (1 / 2 : ℝ) * ⟪matrixEquivEuclidean n m (Z - w.2.2ᵀ * (w.1 - w.2.1)),
        matrixEquivEuclidean n m (Z - w.2.2ᵀ * (w.1 - w.2.1))⟫_ℝ := funext fun w ↦ by
    rw [dictF_def, real_inner_self_eq_norm_sq, (matrixEquivEuclidean n m).norm_map]
  rw [heq]
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dCp, dCm, dD⟩
  change ⟪matrixEquivEuclidean n m R,
      -(matrixEquivEuclidean n m (Dᵀ * (dCp - dCm) + dDᵀ * (Cp - Cm)))⟫_ℝ =
    frobInnerDual (dictGradC Z Cp Cm D) dCp + frobInnerDual (-dictGradC Z Cp Cm D) dCm +
      frobInnerDual (dictGradD Z Cp Cm D) dD
  simp only [frobInnerDual_apply]
  rw [inner_neg_right, inner_matrixEquivEuclidean]
  have hsplit : -Matrix.frobInner R (Dᵀ * (dCp - dCm) + dDᵀ * (Cp - Cm)) =
      Matrix.frobInner R (-(Dᵀ * dCp)) + (-Matrix.frobInner R (-(Dᵀ * dCm))) +
        Matrix.frobInner R (-(dDᵀ * (Cp - Cm))) := by
    rw [Matrix.frobInner_add_right, Matrix.mul_sub, Matrix.frobInner_sub_right,
      Matrix.frobInner_neg_right, Matrix.frobInner_neg_right, Matrix.frobInner_neg_right]
    ring
  rw [hsplit, frobInner_neg_transpose_mul_left,
    frobInner_neg_transpose_mul_left, frobInner_neg_transpose_mul_right]
  have hC_eq : -(D * R) = dictGradC Z Cp Cm D := by
    dsimp only [R, dictGradC]; rw [Matrix.mul_sub, Matrix.mul_assoc, neg_sub]
  have hD_eq : -((Cp - Cm) * Rᵀ) = dictGradD Z Cp Cm D := by
    dsimp only [R, dictGradD]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_sub, Matrix.mul_assoc, neg_sub]
  rw [hC_eq, hD_eq, ← Matrix.frobInner_neg_left]

/-- Exact partial Fréchet derivative $\nabla_{C_+} F = D D^\top (C_+ - C_-) - D Z$ (L3087). -/
theorem hasFDerivAt_dictF_Cpos {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (Cp Cm : Matrix (Fin l) (Fin m) ℝ) (D : Matrix (Fin l) (Fin n) ℝ) :
    HasFDerivAt (fun Cp' ↦ dictF Z Cp' Cm D) (frobInnerDual (dictGradC Z Cp Cm D)) Cp := by
  have hemb : HasFDerivAt (fun Cp' : Matrix (Fin l) (Fin m) ℝ ↦ (Cp', Cm, D))
      ((ContinuousLinearMap.id ℝ _).prod 0) Cp :=
    (hasFDerivAt_id Cp).prodMk (hasFDerivAt_const (Cm, D) Cp)
  have hc := (hasFDerivAt_dictF_joint Z Cp Cm D).comp Cp hemb
  refine hc.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro dCp
  change frobInnerDual (dictGradC Z Cp Cm D) dCp + frobInnerDual (-dictGradC Z Cp Cm D) 0 +
      frobInnerDual (dictGradD Z Cp Cm D) 0 = frobInnerDual (dictGradC Z Cp Cm D) dCp
  simp only [map_zero, add_zero]

/-- Exact partial Fréchet derivative $\nabla_{C_-} F = -(D D^\top (C_+ - C_-) - D Z)$ (L3087). -/
theorem hasFDerivAt_dictF_Cneg {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (Cp Cm : Matrix (Fin l) (Fin m) ℝ) (D : Matrix (Fin l) (Fin n) ℝ) :
    HasFDerivAt (fun Cm' ↦ dictF Z Cp Cm' D) (frobInnerDual (-dictGradC Z Cp Cm D)) Cm := by
  have hemb : HasFDerivAt (fun Cm' : Matrix (Fin l) (Fin m) ℝ ↦ (Cp, Cm', D))
      ((0 : Matrix (Fin l) (Fin m) ℝ →L[ℝ] Matrix (Fin l) (Fin m) ℝ).prod
        ((ContinuousLinearMap.id ℝ _).prod 0)) Cm :=
    (hasFDerivAt_const Cp Cm).prodMk ((hasFDerivAt_id Cm).prodMk (hasFDerivAt_const D Cm))
  have hc := (hasFDerivAt_dictF_joint Z Cp Cm D).comp Cm hemb
  refine hc.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro dCm
  change frobInnerDual (dictGradC Z Cp Cm D) 0 + frobInnerDual (-dictGradC Z Cp Cm D) dCm +
      frobInnerDual (dictGradD Z Cp Cm D) 0 = frobInnerDual (-dictGradC Z Cp Cm D) dCm
  simp only [map_zero, zero_add, add_zero]

/-- Exact partial Fréchet derivative
$\nabla_D F = (C_+ - C_-)(C_+ - C_-)^\top D - (C_+ - C_-) Z^\top$ (L3087). -/
theorem hasFDerivAt_dictF_D {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (Cp Cm : Matrix (Fin l) (Fin m) ℝ) (D : Matrix (Fin l) (Fin n) ℝ) :
    HasFDerivAt (fun D' ↦ dictF Z Cp Cm D') (frobInnerDual (dictGradD Z Cp Cm D)) D := by
  have hemb : HasFDerivAt (fun D' : Matrix (Fin l) (Fin n) ℝ ↦ (Cp, Cm, D'))
      ((0 : Matrix (Fin l) (Fin n) ℝ →L[ℝ] Matrix (Fin l) (Fin m) ℝ).prod
        ((0 : Matrix (Fin l) (Fin n) ℝ →L[ℝ] Matrix (Fin l) (Fin m) ℝ).prod
          (ContinuousLinearMap.id ℝ _))) D :=
    (hasFDerivAt_const Cp D).prodMk ((hasFDerivAt_const Cm D).prodMk (hasFDerivAt_id D))
  have hc := (hasFDerivAt_dictF_joint Z Cp Cm D).comp D hemb
  refine hc.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro dD
  change frobInnerDual (dictGradC Z Cp Cm D) 0 + frobInnerDual (-dictGradC Z Cp Cm D) 0 +
      frobInnerDual (dictGradD Z Cp Cm D) dD = frobInnerDual (dictGradD Z Cp Cm D) dD
  simp only [map_zero, zero_add]

private lemma matrix_fix_of_tendsto_res {l m n : ℕ}
    (P : Matrix (Fin l) (Fin n) ℝ → Matrix (Fin l) (Fin n) ℝ)
    (hP : Continuous P)
    (G : Matrix (Fin l) (Fin m) ℝ → Matrix (Fin l) (Fin m) ℝ →
      Matrix (Fin l) (Fin n) ℝ → Matrix (Fin l) (Fin n) ℝ)
    (hG : Continuous (fun w :
        Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ ↦
      G w.1 w.2.1 w.2.2))
    {CpSeq CmSeq : ℕ → Matrix (Fin l) (Fin m) ℝ} {DSeq : ℕ → Matrix (Fin l) (Fin n) ℝ}
    {εSeq : ℕ → ℝ} {φ : ℕ → ℕ}
    {CpStar CmStar : Matrix (Fin l) (Fin m) ℝ} {DStar : Matrix (Fin l) (Fin n) ℝ}
    (hCp : Tendsto (fun k ↦ CpSeq (φ k)) atTop (𝓝 CpStar))
    (hCm : Tendsto (fun k ↦ CmSeq (φ k)) atTop (𝓝 CmStar))
    (hD : Tendsto (fun k ↦ DSeq (φ k)) atTop (𝓝 DStar))
    (hε : Tendsto (fun k ↦ εSeq (φ k)) atTop (𝓝 0))
    (hres : ∀ k, ‖P (DSeq (φ k) -
      G (CpSeq (φ k)) (CmSeq (φ k)) (DSeq (φ k))) - DSeq (φ k)‖ ≤ εSeq (φ k)) :
    P (DStar - G CpStar CmStar DStar) = DStar := by
  have htrip : Tendsto (fun k ↦ (CpSeq (φ k), CmSeq (φ k), DSeq (φ k))) atTop
      (𝓝 (CpStar, CmStar, DStar)) := hCp.prodMk_nhds (hCm.prodMk_nhds hD)
  have hgrad : Tendsto (fun k ↦ G (CpSeq (φ k)) (CmSeq (φ k)) (DSeq (φ k))) atTop
      (𝓝 (G CpStar CmStar DStar)) := (hG.tendsto _).comp htrip
  have hcont_equiv : Continuous (matrixEquivEuclidean l n) := by
    have heq : (matrixEquivEuclidean l n : Matrix (Fin l) (Fin n) ℝ →
        EuclideanSpace ℝ (Fin l × Fin n)) =
        fun M ↦ WithLp.toLp 2 (fun p : Fin l × Fin n ↦ M p.1 p.2) := rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin l × Fin n ↦ ℝ)).comp
      (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))
  have hsub := hD.sub hgrad
  have hproj_mat := ((hP.tendsto _).comp hsub).sub hD
  have hproj_lim := (hcont_equiv.tendsto _).comp hproj_mat
  have hzero : Tendsto (fun k ↦ matrixEquivEuclidean l n
      (P (DSeq (φ k) - G (CpSeq (φ k)) (CmSeq (φ k)) (DSeq (φ k))) - DSeq (φ k))) atTop
      (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ by
      simpa only [(matrixEquivEuclidean l n).norm_map] using hres k) hε
  exact sub_eq_zero.mp ((matrixEquivEuclidean l n).injective (by
    simpa only [map_zero] using tendsto_nhds_unique hproj_lim hzero))

/-- **Asymptotic $D$-stationarity for dictionary learning (L3083--3085)**:
if a subsequence `(CpSeq (φ k), CmSeq (φ k), DSeq (φ k))` converges to `(CpStar, CmStar, DStar)`
while the projection residual `‖dictProj l n (D_k - ∇_D F_k) - D_k‖ ≤ ε_k` with `ε_k → 0`, then
`DStar ∈ dictFeasibleX l n`, `DStar = dictProj l n (DStar - ∇_D F(CpStar, CmStar, DStar))`, and
`DStar` solves the variational inequality on `dictFeasibleX l n`. -/
theorem dict_isVariationalInequalitySol_of_tendsto_projRes {l m n : ℕ}
    (Z : Matrix (Fin n) (Fin m) ℝ)
    {CpSeq CmSeq : ℕ → Matrix (Fin l) (Fin m) ℝ} {DSeq : ℕ → Matrix (Fin l) (Fin n) ℝ}
    {εSeq : ℕ → ℝ} {φ : ℕ → ℕ}
    {CpStar CmStar : Matrix (Fin l) (Fin m) ℝ} {DStar : Matrix (Fin l) (Fin n) ℝ}
    (hCp : Tendsto (fun k ↦ CpSeq (φ k)) atTop (𝓝 CpStar))
    (hCm : Tendsto (fun k ↦ CmSeq (φ k)) atTop (𝓝 CmStar))
    (hD : Tendsto (fun k ↦ DSeq (φ k)) atTop (𝓝 DStar))
    (hε : Tendsto (fun k ↦ εSeq (φ k)) atTop (𝓝 0))
    (hres : ∀ k, ‖dictProj l n (DSeq (φ k) -
      dictGradD Z (CpSeq (φ k)) (CmSeq (φ k)) (DSeq (φ k))) - DSeq (φ k)‖ ≤ εSeq (φ k)) :
    DStar ∈ dictFeasibleX l n ∧
      dictProj l n (DStar - dictGradD Z CpStar CmStar DStar) = DStar ∧
      (∀ Y ∈ dictFeasibleX l n,
        0 ≤ Matrix.frobInner (dictGradD Z CpStar CmStar DStar) (Y - DStar)) ∧
      GameTheory.IsVariationalInequalitySol (dictFeasibleXE l n)
        (fun V ↦ matrixEquivEuclidean l n
          (dictGradD Z CpStar CmStar ((matrixEquivEuclidean l n).symm V)))
        (matrixEquivEuclidean l n DStar) := by
  have hfix : dictProj l n (DStar - dictGradD Z CpStar CmStar DStar) = DStar :=
    matrix_fix_of_tendsto_res (dictProj l n) (continuous_dictProj l n)
      (dictGradD Z) (continuous_dictGradD Z) hCp hCm hD hε hres
  have hmem : DStar ∈ dictFeasibleX l n := by
    rw [← hfix]; exact dictProj_mem l n _
  have hproj_eq : GameTheory.hilbertProjection (dictFeasibleXE l n)
      (nonempty_dictFeasibleXE l n) (isComplete_dictFeasibleXE l n) (convex_dictFeasibleXE l n)
      (matrixEquivEuclidean l n DStar -
        matrixEquivEuclidean l n (dictGradD Z CpStar CmStar DStar)) =
      matrixEquivEuclidean l n DStar := by
    have h0 := congrArg (matrixEquivEuclidean l n) hfix
    dsimp only [dictProj] at h0
    rw [(matrixEquivEuclidean l n).apply_symm_apply] at h0
    rw [← (matrixEquivEuclidean l n).map_sub, h0]
  have hvi : GameTheory.IsVariationalInequalitySol (dictFeasibleXE l n)
      (fun V ↦ matrixEquivEuclidean l n
        (dictGradD Z CpStar CmStar ((matrixEquivEuclidean l n).symm V)))
      (matrixEquivEuclidean l n DStar) := by
    refine ⟨⟨DStar, hmem, rfl⟩, fun W hW ↦ ?_⟩
    have hle := GameTheory.inner_hilbertProjection_le_zero (nonempty_dictFeasibleXE l n)
      (isComplete_dictFeasibleXE l n) (convex_dictFeasibleXE l n)
      (matrixEquivEuclidean l n DStar -
        matrixEquivEuclidean l n (dictGradD Z CpStar CmStar DStar)) hW
    rw [hproj_eq] at hle
    have hsub_eq :
        (matrixEquivEuclidean l n DStar -
          matrixEquivEuclidean l n (dictGradD Z CpStar CmStar DStar)) -
          matrixEquivEuclidean l n DStar =
          -matrixEquivEuclidean l n (dictGradD Z CpStar CmStar DStar) := by abel
    rw [hsub_eq, inner_neg_left, neg_nonpos] at hle
    dsimp only
    rw [(matrixEquivEuclidean l n).symm_apply_apply]
    exact hle
  refine ⟨hmem, hfix, fun Y hY ↦ ?_, hvi⟩
  have hinner := hvi.2 (matrixEquivEuclidean l n Y) ⟨Y, hY, rfl⟩
  dsimp only at hinner
  rw [(matrixEquivEuclidean l n).symm_apply_apply] at hinner
  rw [← (matrixEquivEuclidean l n).map_sub, inner_matrixEquivEuclidean] at hinner
  exact hinner

/-- Extended-real objective `dictF Z Cp Cm D + ρ (‖Cp‖₀ + ‖Cm‖₀)` of split dictionary learning. -/
noncomputable def dictObjEReal {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) (ρ : ℝ)
    (w : Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ) :
    EReal :=
  ((dictF Z w.1 w.2.1 w.2.2 +
    ρ * ((EuclideanSpace.l0Norm (matrixEquivEuclidean l m w.1) : ℝ) +
      (EuclideanSpace.l0Norm (matrixEquivEuclidean l m w.2.1) : ℝ)) : ℝ) : EReal)

/-- Feasible set `{(Cp, Cm, D) | Cp ≥ 0, Cm ≥ 0, D ∈ dictFeasibleX l n}` of split dictionary
learning. -/
def dictFeasibleDomain (l m n : ℕ) :
    Set (Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ) :=
  {w | (∀ i j, 0 ≤ w.1 i j) ∧ (∀ i j, 0 ≤ w.2.1 i j) ∧ w.2.2 ∈ dictFeasibleX l n}

/-- **S-stationarity of `(0, 0, 0)` for split dictionary learning (L3088)**: for `0 ≤ ρ`,
`(0, 0, 0)` is S-stationary (`IsSStationary`) for `dictObjEReal Z ρ` over `dictFeasibleDomain`. -/
theorem isSStationary_dict_zero {l m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsSStationary (dictObjEReal (l := l) (m := m) (n := n) Z ρ) (dictFeasibleDomain l m n)
      (0, 0, 0) := by
  have h0_mem : ((0 : Matrix (Fin l) (Fin m) ℝ), (0 : Matrix (Fin l) (Fin m) ℝ),
      (0 : Matrix (Fin l) (Fin n) ℝ)) ∈ dictFeasibleDomain l m n :=
    ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ by simp⟩
  have hnorm0 : 0 ∈ VariationalAnalysis.frechetNormalCone (dictFeasibleDomain l m n)
      ((0 : Matrix (Fin l) (Fin m) ℝ), (0 : Matrix (Fin l) (Fin m) ℝ),
        (0 : Matrix (Fin l) (Fin n) ℝ)) :=
    VariationalAnalysis.zero_mem_frechetNormalCone_iff.mpr h0_mem
  have hf_zero : HasFDerivAt (fun w :
      Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ ↦
      dictF Z w.1 w.2.1 w.2.2)
      (0 : Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ × Matrix (Fin l) (Fin n) ℝ →L[ℝ]
        ℝ)
      (0, 0, 0) := by
    have h0 := hasFDerivAt_dictF_joint (l := l) (m := m) (n := n) Z 0 0 0
    refine h0.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dCp, dCm, dD⟩
    change frobInnerDual (dictGradC Z 0 0 0) dCp + frobInnerDual (-dictGradC Z 0 0 0) dCm +
        frobInnerDual (dictGradD Z 0 0 0) dD = 0
    simp [frobInnerDual_apply, Matrix.frobInner_eq_sum]
  have hsub0 : 0 ∈ VariationalAnalysis.frechetSubdiff
      (dictObjEReal (l := l) (m := m) (n := n) Z ρ)
      ((0 : Matrix (Fin l) (Fin m) ℝ), (0 : Matrix (Fin l) (Fin m) ℝ),
        (0 : Matrix (Fin l) (Fin n) ℝ)) := by
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    filter_upwards [hf_zero.isLittleO.bound hε] with w hw
    have hw' : |dictF (l := l) Z w.1 w.2.1 w.2.2 - dictF (l := l) Z 0 0 0| ≤
        ε * ‖w - (0, 0, 0)‖ := by
      have hw0 : ‖dictF (l := l) Z w.1 w.2.1 w.2.2 - dictF (l := l) Z 0 0 0 - 0‖ ≤
          ε * ‖w - (0, 0, 0)‖ := hw
      simpa only [sub_zero, Real.norm_eq_abs] using hw0
    have hl0_nn : 0 ≤ ρ * ((EuclideanSpace.l0Norm (matrixEquivEuclidean l m w.1) : ℝ) +
        (EuclideanSpace.l0Norm (matrixEquivEuclidean l m w.2.1) : ℝ)) :=
      mul_nonneg hρ (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hval0 : (dictObjEReal (l := l) (m := m) (n := n) Z ρ (0, 0, 0)).toReal =
        dictF (l := l) Z 0 0 0 := by
      simp [dictObjEReal]
    rw [hval0]
    change ((dictF (l := l) Z 0 0 0 + 0 - ε * ‖w - (0, 0, 0)‖ : ℝ) : EReal) ≤
      ((dictF (l := l) Z w.1 w.2.1 w.2.2 +
        ρ * ((EuclideanSpace.l0Norm (matrixEquivEuclidean l m w.1) : ℝ) +
          (EuclideanSpace.l0Norm (matrixEquivEuclidean l m w.2.1) : ℝ)) : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    linarith [(abs_le.mp hw').1]
  exact ⟨h0_mem, 0, hsub0, by rw [neg_zero]; exact hnorm0⟩

end DictionaryLearning

/-! ### 2. Non-Degenerate Intended-Domain Witnesses (Sections 7.2--7.5) -/

section Sec7Witnesses

/-- Joint non-vacuity and non-degeneracy witness covering Sections 7.2--7.5:
1. **SCBP (Sec. 7.2)**: $2 \times 2$ problem with sparse $x^0 = (0, 1)$, residual $r = (1, 0)$,
   $\delta = 1$, boundary point $x^*$ with $I_0(x^*) = I_0(x^0)$, strict interior point of
   `penalizedNLP`, `HasSPMFCQ`, `HasMFCQ`, and `IsSPSStationary`.
2. **Logistic regression & variable splitting (Sec. 7.3)**: $2$-sample $2$-feature logistic
   regression with nonzero gradient, `HasSPRCPLD`/`HasASRegularity` of `logisticSplitProgram`, and
   separation between global minimum `0` and spurious local minimum `(1, 1)` of
   `splitExampleProgram`.
3. **SVM (Sec. 7.4)**: $2 \times 2$ SVM with hinge reformulation, universal `HasMFCQ` for
   `svmPenalizedNLP`, and nonzero hinge vector.
4. **Dictionary learning (Sec. 7.5)**: $2 \times 2 \times 2$ dictionary with nonzero target `Z`,
   feasible `D_in ∈ dictFeasibleX 2 2`, infeasible `D_out ∉ dictFeasibleX 2 2` projecting into
   `dictFeasibleX 2 2`, nonvanishing partial gradients at nonzero `(Cp, Cm, D)`, and
   `IsSStationary` at `(0, 0, 0)`. -/
theorem exists_nontrivial_sec7_witness :
    let A_scbp : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    let x0_scbp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let r_scbp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b_scbp : EuclideanSpace ℝ (Fin 2) := (Matrix.toEuclideanLin A_scbp) x0_scbp + r_scbp
    let ε_scbp : ℝ := ‖r_scbp‖ ^ 2 * (1 + (1 : ℝ))
    let P_scbp := scbpProgram A_scbp b_scbp ε_scbp
    let z_log : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let t_log : Fin 2 → ℝ := ![1, -1]
    let A_svm : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    let z_svm : Fin 2 → ℝ := ![1, -1]
    let Z_dict : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
    let Cp_dict : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    let D_in : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    let D_out : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 2]]
    (P_scbp.IsFeasible x0_scbp ∧
      P_scbp.HasSPMFCQ x0_scbp ∧
      P_scbp.IsSPSStationary x0_scbp ∧
      (P_scbp.penalizedNLP (fun _ ↦ quadPenaltyB 1) 1).HasMFCQ (x0_scbp, 0) ∧
      (∃ xInt, (∀ j, 0 < xInt j) ∧
        (xInt, allOnesVec 2) ∈
          interior ((P_scbp.penalizedNLP (fun _ ↦ quadPenaltyB 1) 1).feasibleSet))) ∧
    ((∀ wStar, (logisticSplitProgram (logisticLoss z_log t_log) 10).HasASRegularity wStar) ∧
      ∇ (logisticLoss z_log t_log) 0 ≠ 0 ∧
      splitExampleProgram.IsFeasible (WithLp.toLp 2 ![1, 1]) ∧
      IsLocalMinOn (spoObj splitExampleProgram.obj 1) splitExampleProgram.feasibleSet
        (WithLp.toLp 2 ![1, 1]) ∧
      ¬ IsMinOn (spoObj splitExampleProgram.obj 1) splitExampleProgram.feasibleSet
        (WithLp.toLp 2 ![1, 1])) ∧
    (svmHinge A_svm z_svm 0 0 ≠ 0 ∧
      (svmPenalizedNLP A_svm z_svm (fun _ ↦ quadPenaltyB 1) 1).IsFeasible
        (0, 0, allOnesVec 2, 0) ∧
      (svmPenalizedNLP A_svm z_svm (fun _ ↦ quadPenaltyB 1) 1).HasMFCQ
        (0, 0, allOnesVec 2, 0)) ∧
    (D_in ∈ dictFeasibleX 2 2 ∧
      D_out ∉ dictFeasibleX 2 2 ∧
      dictProj 2 2 D_out ∈ dictFeasibleX 2 2 ∧
      dictGradC Z_dict Cp_dict 0 D_in ≠ 0 ∧
      dictGradD Z_dict Cp_dict 0 D_in ≠ 0 ∧
      IsSStationary (dictObjEReal (l := 2) (m := 2) (n := 2) Z_dict 1)
        (dictFeasibleDomain 2 2 2) (0, 0, 0)) := by
  let A_scbp : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
  let x0_scbp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let r_scbp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b_scbp : EuclideanSpace ℝ (Fin 2) := (Matrix.toEuclideanLin A_scbp) x0_scbp + r_scbp
  let ε_scbp : ℝ := ‖r_scbp‖ ^ 2 * (1 + (1 : ℝ))
  let P_scbp := scbpProgram A_scbp b_scbp ε_scbp
  have hx0_nn : ∀ j : Fin 2, 0 ≤ x0_scbp j := by
    intro j; fin_cases j <;> simp [x0_scbp]
  have hr_ne : r_scbp ≠ 0 := fun h0 ↦ by
    have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [r_scbp] at hval
  have hx0_feas : P_scbp.IsFeasible x0_scbp := by
    rw [isFeasible_scbpProgram_iff]
    refine ⟨?_, hx0_nn⟩
    have hdiff : (Matrix.toEuclideanLin A_scbp) x0_scbp - b_scbp = -r_scbp := by
      simp [b_scbp]
    rw [hdiff, norm_neg]
    dsimp only [ε_scbp]
    nlinarith [sq_nonneg ‖r_scbp‖]
  have hscbp_sp : P_scbp.HasSPMFCQ x0_scbp :=
    hasSPMFCQ_scbpProgram_of_slater A_scbp hr_ne zero_lt_one rfl
  have hscbp_s : P_scbp.IsSPSStationary x0_scbp :=
    isSPSStationary_scbpProgram_of_slater A_scbp hr_ne zero_lt_one hx0_feas rfl
  have hscbp_mfcq :
      (P_scbp.penalizedNLP (fun _ ↦ quadPenaltyB 1) 1).HasMFCQ (x0_scbp, 0) :=
    hasMFCQ_penalizedNLP_scbpProgram_of_slater A_scbp hx0_nn hr_ne zero_lt_one _ 1
  obtain ⟨xInt, hxInt_pos, _, hxInt_int⟩ :=
    exists_strict_interior_scbpProgram A_scbp hx0_nn hr_ne zero_lt_one (fun _ ↦ quadPenaltyB 1) 1
  let z_log : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let t_log : Fin 2 → ℝ := ![1, -1]
  have hlog_grad : ∇ (logisticLoss z_log t_log) 0 ≠ 0 := by
    rw [(hasGradientAt_logisticLoss z_log t_log 0).gradient]
    intro h0
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
      inner_zero_right, mul_zero, Real.sigmoid_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, PiLp.add_apply, PiLp.zero_apply, z_log, t_log] at hcoord
    norm_num at hcoord
  have hsplit_loc := (splitExampleProgram_isLocalMinOn_iff (WithLp.toLp 2 ![1, 1])).mpr
    ⟨1, zero_le_one, rfl⟩
  have hsplit_not_min : ¬ IsMinOn (spoObj splitExampleProgram.obj 1)
      splitExampleProgram.feasibleSet (WithLp.toLp 2 ![1, 1]) := by
    intro hmin
    have h0 := (splitExampleProgram_isMinOn_iff (WithLp.toLp 2 ![1, 1])).mp
      ⟨hsplit_loc.1, hmin⟩
    have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp at hval
  let A_svm : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
  let z_svm : Fin 2 → ℝ := ![1, -1]
  have hsvm_hinge : svmHinge A_svm z_svm 0 0 ≠ 0 := by
    intro h0
    have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [A_svm, z_svm] at hval
  have hsvm_feas :
      (svmPenalizedNLP A_svm z_svm (fun _ ↦ quadPenaltyB 1) 1).IsFeasible
        (0, 0, allOnesVec 2, 0) := by
    rw [isFeasible_svmPenalizedNLP_iff]
    refine ⟨⟨fun i ↦ by simp, fun i ↦ ?_⟩, fun _ ↦ le_rfl⟩
    simp
  let Z_dict : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
  let Cp_dict : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
  let D_in : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
  let D_out : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 2]]
  have hDin_mem : D_in ∈ dictFeasibleX 2 2 := fun j ↦ by
    fin_cases j <;> simp [D_in, Fin.sum_univ_two]
  have hDout_not : D_out ∉ dictFeasibleX 2 2 := fun h ↦ by
    have h0 := h 0
    simp [D_out, Fin.sum_univ_two] at h0
  have hgradC_ne : dictGradC Z_dict Cp_dict 0 D_in ≠ 0 := by
    intro h0
    have h01 := congr_fun (congr_fun h0 0) 1
    simp only [dictGradC, sub_zero, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.isValue, Z_dict, Cp_dict, D_in, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] at h01
    norm_num at h01
  have hgradD_ne : dictGradD Z_dict Cp_dict 0 D_in ≠ 0 := by
    intro h0
    have h10 := congr_fun (congr_fun h0 1) 0
    simp only [dictGradD, sub_zero, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.isValue, Z_dict, Cp_dict, D_in, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] at h10
    norm_num at h10
  exact ⟨⟨hx0_feas, hscbp_sp, hscbp_s, hscbp_mfcq, ⟨xInt, hxInt_pos, hxInt_int⟩⟩,
    ⟨hasASRegularity_logisticSplitProgram z_log t_log 10, hlog_grad, hsplit_loc.1,
      hsplit_loc.2, hsplit_not_min⟩,
    ⟨hsvm_hinge, hsvm_feas, hasMFCQ_svmPenalizedNLP A_svm z_svm _ 1 _⟩,
    ⟨hDin_mem, hDout_not, dictProj_mem 2 2 D_out, hgradC_ne, hgradD_ne,
      isSStationary_dict_zero Z_dict zero_le_one⟩⟩

end Sec7Witnesses

end Papers.arxiv_2312_15706
