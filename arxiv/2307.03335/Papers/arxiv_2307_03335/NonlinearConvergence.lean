module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Nozawa, Pierre-Louis Poirion, Akiko
   Takeda, "Randomized subspace gradient method for constrained optimization", arXiv:2307.03335,
   https://arxiv.org/abs/2307.03335, DOI: https://doi.org/10.1287/moor.2024.0664. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03335.LinearConvergence
public import Papers.arxiv_2307_03335.NonlinearConstraints

/-!
# Global Convergence of RSG-NC (Algorithm 2 and Theorem 10)

Joint measurability of the nonlinear-constraint sketching operators, stationarity lift from the
oblique projection direction, theoretical and backtracking versions of Algorithm 2 (RSG-NC), global
convergence with high probability on the product Gaussian space, the large-dimension simplification,
and compactness/convexity corollaries for Section 4.4 of Nozawa, Poirion, and Takeda
(`arXiv:2307.03335`).

## Main declarations

* Measurability: `Papers.arxiv_2307_03335.measurable_muParam`, `measurable_barDir`,
  `measurable_dirNC1`, `measurable_dirNC2`, `measurable_ncStepExact`, `measurable_ncStepBacktrack`.
* Stationarity lift:
  `Papers.arxiv_2307_03335.norm_kkt_stationarity_nc_le_of_not_mem_badAugColSet`.
* Algorithm 2 and step sizes: `Papers.arxiv_2307_03335.ncStopCond`, `ncDelta1FeasBound`,
  `ncDelta2FeasBound`, `ncDelta1Step`, `ncDelta2Step`, `ncDelta`, `ncDeltaBacktrack`,
  `ncStepExact`, `ncStepBacktrack`, `ncSingleStepFailProb`, `ncFirstStopKKTEvent`.
* Global convergence and corollaries: `Papers.arxiv_2307_03335.theorem_global_convergence_nc`,
  `theorem_global_convergence_nc_backtrack`, `ncDelta_large_n_eq`,
  `theorem_global_convergence_nc_of_compact`, `theorem_global_convergence_nc_of_convex`.

## Source correspondence

Read against `main.tex` (`arXiv:2307.03335`), Section 4.1 and 4.4:
* Algorithm 2: `ncStopCond`, `ncStepExact`, `ncStepBacktrack`.
* Theorem 10:
  `norm_kkt_stationarity_nc_le_of_not_mem_badAugColSet`, `ncDelta1FeasBound`, `ncDelta2FeasBound`,
  `ncDelta1Step`, `ncDelta2Step`, `ncDelta`, `ncSingleStepFailProb`,
  `theorem_global_convergence_nc`, `theorem_global_convergence_nc_backtrack`,
  `theorem_global_convergence_nc_of_compact`, `theorem_global_convergence_nc_of_convex`.
* Remark 4 (Section 4.4, large-`n` regime): `ncDelta_large_n_eq`.

## Formalization Notes

In `arXiv:2307.03335`, the Theorem 10 probability bound relies on fixed-vector Lemma 1 applied to
random-projection-dependent vectors and omits the initial step-size upper bound and shrinkage
factor `β` from the backtracking statement. Here `theorem_global_convergence_nc` and
`theorem_global_convergence_nc_backtrack` establish the rigorous product-space bounds using
Gaussian subspace embeddings (`ncSingleStepFailProb`, rate `johnsonConst / 4`) and explicit
theoretical or capped-backtracking step sizes. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2307_03335

private abbrev NCStateSample (d n : ℕ) := EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ

/-! ### 1. Joint Measurability of RSG-NC Operators -/

section NCMeasurability

variable {d n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

private lemma measurable_matrix_mulVec_nc {X ι κ : Type*} [MeasurableSpace X] [Fintype κ]
    {A : X → Matrix ι κ ℝ} {v : X → κ → ℝ} (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun x ↦ A x *ᵥ v x) :=
  measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).mul
      ((measurable_pi_apply j).comp hv)

private lemma measurable_matrix_mul_nc {X ι κ ν : Type*} [MeasurableSpace X] [Fintype κ]
    {A : X → Matrix ι κ ℝ} {B : X → Matrix κ ν ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x * B x) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hA)).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hB))

private lemma measurable_matrix_transpose_nc {X ι κ : Type*} [MeasurableSpace X]
    {A : X → Matrix ι κ ℝ} (hA : Measurable A) : Measurable (fun x ↦ (A x)ᵀ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hA)

private lemma measurable_dotProduct_nc {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    {u v : X → κ → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x ↦ u x ⬝ᵥ v x) :=
  Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply k).comp hu).mul ((measurable_pi_apply k).comp hv)

private lemma continuous_sketchMatrix_nc :
    Continuous (sketchMatrix : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin n) (Fin d) ℝ) := by
  rw [show (sketchMatrix : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin n) (Fin d) ℝ) =
    fun P ↦ ((1 : ℝ) / (n : ℝ)) • Pᵀ from funext fun P ↦ sketchMatrix_def P]
  exact (continuous_const : Continuous (fun _ : Matrix (Fin d) (Fin n) ℝ ↦
    ((1 : ℝ) / (n : ℝ)))).smul
    (continuous_id : Continuous (fun P : Matrix (Fin d) (Fin n) ℝ ↦ P)).matrix_transpose

private lemma continuous_sketchMatrix_snd_nc :
    Continuous (fun p : NCStateSample d n ↦ sketchMatrix p.2) :=
  (continuous_sketchMatrix_nc (d := d) (n := n)).comp continuous_snd

private def activeGradMatrixNC (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (A : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) {i : Fin m // i ∈ A} ℝ :=
  Matrix.of fun r c ↦ gradient (g c.1) x r

private def projectedGramNC (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (A : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    Matrix {i : Fin m // i ∈ A} {i : Fin m // i ∈ A} ℝ :=
  (activeGradMatrixNC g A x)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ * activeGradMatrixNC g A x

private def lagrangeMultiplierNC (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (A : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : {i : Fin m // i ∈ A} → ℝ :=
  -((projectedGramNC g A x P)⁻¹ *ᵥ
    (((activeGradMatrixNC g A x)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ) *ᵥ (gradient f x).ofLp))

private def projGradNormVecNC (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (A : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : {i : Fin m // i ∈ A} → ℝ :=
  fun c ↦ ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient (g c.1) x).ofLp)‖

private def muParamNC (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (A : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  1 / (2 * Real.sqrt
    (projGradNormVecNC g A x P ⬝ᵥ ((projectedGramNC g A x P)⁻¹ *ᵥ projGradNormVecNC g A x P)))

private def nuVecNC (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    {i : Fin m // i ∈ A} → ℝ :=
  (muParamNC g A x P / ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖) •
    projGradNormVecNC g A x P

private def perturbedGradMatrixNC (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (A : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin n) {i : Fin m // i ∈ A} ℝ :=
  activeGradMatrixNC g A x - Matrix.of fun r c ↦ gradient f x r * nuVecNC f g A x P c

private def obliqueGramNC (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (A : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    Matrix {i : Fin m // i ∈ A} {i : Fin m // i ∈ A} ℝ :=
  (perturbedGradMatrixNC f g A x P)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ * activeGradMatrixNC g A x

private def barLambdaNC (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (A : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : {i : Fin m // i ∈ A} → ℝ :=
  -((obliqueGramNC f g A x P)⁻¹ *ᵥ
    (((perturbedGradMatrixNC f g A x P)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ) *ᵥ
      (gradient f x).ofLp))

private def yParamNC (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Finset (Fin m)) (ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    {i : Fin m // i ∈ A} → ℝ :=
  (ε₂ * (d : ℝ) / (n : ℝ)) •
    ((projectedGramNC g A x P)⁻¹ *ᵥ barDir ε₂ (lagrangeMultiplierNC f g A x P))

private lemma continuous_activeGradMatrixNC
    (hg_grad : ∀ i : Fin m, Continuous (gradient (g i))) (A : Finset (Fin m)) :
    Continuous (fun p : NCStateSample d n ↦ activeGradMatrixNC g A p.1) :=
  (continuous_matrix fun r (c : {i : Fin m // i ∈ A}) ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).comp (hg_grad c.1)).comp continuous_fst

private lemma continuous_projectedGramNC
    (hg_grad : ∀ i : Fin m, Continuous (gradient (g i))) (A : Finset (Fin m)) :
    Continuous (fun p : NCStateSample d n ↦ projectedGramNC g A p.1 p.2) :=
  (((continuous_activeGradMatrixNC (d := d) hg_grad A).matrix_transpose.matrix_mul
    continuous_sketchMatrix_snd_nc).matrix_mul
    continuous_sketchMatrix_snd_nc.matrix_transpose).matrix_mul
    (continuous_activeGradMatrixNC hg_grad A)

private lemma continuous_projGradNormVecNC
    (hg_grad : ∀ i : Fin m, Continuous (gradient (g i))) (A : Finset (Fin m)) :
    Continuous (fun p : NCStateSample d n ↦ projGradNormVecNC g A p.1 p.2) :=
  continuous_pi fun c ↦
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_sketchMatrix_snd_nc.matrix_transpose.matrix_mulVec
        ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp
          ((hg_grad c.1).comp continuous_fst)))).norm

private lemma measurable_muParamNC
    (hg_grad : ∀ i : Fin m, Continuous (gradient (g i))) (A : Finset (Fin m)) :
    Measurable (fun p : NCStateSample d n ↦ muParamNC g A p.1 p.2) := by
  have hs := (continuous_projGradNormVecNC (d := d) hg_grad A).measurable
  have hGinv := measurable_matrix_inv.comp
    (continuous_projectedGramNC (d := d) hg_grad A).measurable
  have hq := measurable_dotProduct_nc hs (measurable_matrix_mulVec_nc hGinv hs)
  exact measurable_const.div (measurable_const.mul (Real.continuous_sqrt.measurable.comp hq))

private lemma measurable_nuVecNC (hf_grad : Continuous (gradient f))
    (hg_grad : ∀ i : Fin m, Continuous (gradient (g i))) (A : Finset (Fin m)) :
    Measurable (fun p : NCStateSample d n ↦ nuVecNC f g A p.1 p.2) := by
  have hnorm : Measurable (fun p : NCStateSample d n ↦
      ‖WithLp.toLp 2 ((sketchMatrix p.2)ᵀ *ᵥ (gradient f p.1).ofLp)‖) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_sketchMatrix_snd_nc.matrix_transpose.matrix_mulVec
        ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp
          (hf_grad.comp continuous_fst)))).norm.measurable
  exact ((measurable_muParamNC hg_grad A).div hnorm).smul
    (continuous_projGradNormVecNC hg_grad A).measurable

private lemma measurable_perturbedGradMatrixNC (hf_grad : Continuous (gradient f))
    (hg_grad : ∀ i : Fin m, Continuous (gradient (g i))) (A : Finset (Fin m)) :
    Measurable (fun p : NCStateSample d n ↦ perturbedGradMatrixNC f g A p.1 p.2) := by
  have hnu := measurable_nuVecNC (d := d) hf_grad hg_grad A
  refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
  have h1 : Measurable (fun p : NCStateSample d n ↦ gradient (g c.1) p.1 r) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).comp
      ((hg_grad c.1).comp continuous_fst)).measurable
  have h2 : Measurable (fun p : NCStateSample d n ↦
      gradient f p.1 r * nuVecNC f g A p.1 p.2 c) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).comp
      (hf_grad.comp continuous_fst)).measurable).mul ((measurable_pi_apply c).comp hnu)
  exact h1.sub h2

private lemma measurable_obliqueGramNC (hf_grad : Continuous (gradient f))
    (hg_grad : ∀ i : Fin m, Continuous (gradient (g i))) (A : Finset (Fin m)) :
    Measurable (fun p : NCStateSample d n ↦ obliqueGramNC f g A p.1 p.2) := by
  have hP := measurable_matrix_transpose_nc
    (measurable_perturbedGradMatrixNC (d := d) hf_grad hg_grad A)
  have hM := (continuous_sketchMatrix_snd_nc (d := d) (n := n)).measurable
  exact measurable_matrix_mul_nc
    (measurable_matrix_mul_nc (measurable_matrix_mul_nc hP hM) (measurable_matrix_transpose_nc hM))
    (continuous_activeGradMatrixNC hg_grad A).measurable

private lemma measurable_barLambdaNC (hf_grad : Continuous (gradient f))
    (hg_grad : ∀ i : Fin m, Continuous (gradient (g i))) (A : Finset (Fin m)) :
    Measurable (fun p : NCStateSample d n ↦ barLambdaNC f g A p.1 p.2) := by
  have hP := measurable_matrix_transpose_nc
    (measurable_perturbedGradMatrixNC (d := d) hf_grad hg_grad A)
  have hM := (continuous_sketchMatrix_snd_nc (d := d) (n := n)).measurable
  have hOinv := measurable_matrix_inv.comp (measurable_obliqueGramNC (d := d) hf_grad hg_grad A)
  have hOp := measurable_matrix_mul_nc (measurable_matrix_mul_nc hP hM)
    (measurable_matrix_transpose_nc hM)
  have hgrad : Measurable (fun p : NCStateSample d n ↦ (gradient f p.1).ofLp) :=
    ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp
      (hf_grad.comp continuous_fst)).measurable
  exact (measurable_matrix_mulVec_nc hOinv (measurable_matrix_mulVec_nc hOp hgrad)).neg

private lemma measurable_lagrangeMultiplierNC (hf_grad : Continuous (gradient f))
    (hg_grad : ∀ i : Fin m, Continuous (gradient (g i))) (A : Finset (Fin m)) :
    Measurable (fun p : NCStateSample d n ↦ lagrangeMultiplierNC f g A p.1 p.2) := by
  have hG := continuous_activeGradMatrixNC (d := d) hg_grad A
  have hM := continuous_sketchMatrix_snd_nc (d := d) (n := n)
  exact (measurable_matrix_mulVec_nc
    (measurable_matrix_inv.comp (continuous_projectedGramNC hg_grad A).measurable)
    (((hG.matrix_transpose.matrix_mul hM).matrix_mul hM.matrix_transpose).matrix_mulVec
      ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (hf_grad.comp continuous_fst))).measurable).neg

private lemma measurable_stepNonpos : Measurable stepNonpos := by
  rw [show stepNonpos = fun x ↦ if x ≤ 0 then (1 : ℝ) else 0 from funext stepNonpos_def]
  exact Measurable.ite (measurableSet_Iic (a := (0 : ℝ))) measurable_const measurable_const

private lemma measurable_stepPos : Measurable stepPos := by
  rw [show stepPos = fun x ↦ if 0 < x then (1 : ℝ) else 0 from funext stepPos_def]
  exact Measurable.ite (measurableSet_Ioi (a := (0 : ℝ))) measurable_const measurable_const

/-- Joint measurability of the perturbation parameter `(x, P) ↦ muParam g ε₀ x P`. -/
theorem measurable_muParam {Lg : ℝ}
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i))) (ε₀ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ ↦
      muParam g ε₀ p.1 p.2) :=
  measurable_of_activeSet_piecewise ε₀ (fun i ↦ (hg i).continuous) (fun i ↦ (hg i).continuous_grad)
    (fun A p ↦ muParamNC g A p.1 p.2)
    (fun A ↦ measurable_muParamNC (d := d) (fun i ↦ (hg i).continuous_grad) A)
    (fun A p hA ↦ by
      subst hA
      rw [muParam_def, projGradNormVec_def, projectedGram_def, activeGradMatrix_def]
      rfl)

/-- Borel measurability of the auxiliary second-direction map `barDir ε₂ : (κ → ℝ) → (κ → ℝ)`. -/
theorem measurable_barDir {κ : Type*} [Fintype κ] (ε₂ : ℝ) :
    Measurable (barDir (κ := κ) ε₂) := by
  rw [show barDir (κ := κ) ε₂ = fun lam ↦
      if ε₂ / 2 ≤ -(∑ j : κ, lam j) then fun _ ↦ 1
      else fun i ↦ stepNonpos (lam i) +
        ((∑ j : κ, if lam j ≤ 0 then -lam j else 0) /
          (2 * ∑ j : κ, if 0 < lam j then lam j else 0)) * stepPos (lam i) from
    funext fun lam ↦ barDir_def ε₂ lam]
  refine Measurable.ite
    (((Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j).neg)
      (measurableSet_Ici (a := ε₂ / 2)))
    measurable_const (measurable_pi_iff.mpr fun i ↦ ?_)
  have hneg : Measurable (fun lam : κ → ℝ ↦ ∑ j : κ, if lam j ≤ 0 then -lam j else 0) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
        (measurable_pi_apply j).neg measurable_const
  have hpos : Measurable (fun lam : κ → ℝ ↦ ∑ j : κ, if 0 < lam j then lam j else 0) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j))
        (measurable_pi_apply j) measurable_const
  exact (measurable_stepNonpos.comp (measurable_pi_apply i)).add
    ((hneg.div (measurable_const.mul hpos)).mul (measurable_stepPos.comp (measurable_pi_apply i)))

/-- Joint measurability of the first RSG-NC search direction `(x, P) ↦ dirNC1 f g ε₀ x P`. -/
theorem measurable_dirNC1 {L Lg : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i))) (ε₀ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ ↦
      dirNC1 f g ε₀ p.1 p.2) :=
  measurable_of_activeSet_piecewise ε₀ (fun i ↦ (hg i).continuous) (fun i ↦ (hg i).continuous_grad)
    (fun A p ↦ -((sketchMatrix p.2)ᵀ *ᵥ
      ((gradient f p.1).ofLp + activeGradMatrixNC g A p.1 *ᵥ barLambdaNC f g A p.1 p.2)))
    (fun A ↦ (measurable_matrix_mulVec_nc
      (continuous_sketchMatrix_snd_nc (d := d) (n := n)).matrix_transpose.measurable
      (((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (hf.continuous_grad.comp continuous_fst)).measurable.add (measurable_matrix_mulVec_nc
        (continuous_activeGradMatrixNC (fun i ↦ (hg i).continuous_grad) A).measurable
        (measurable_barLambdaNC (d := d) hf.continuous_grad
          (fun i ↦ (hg i).continuous_grad) A)))).neg)
    (fun A p hA ↦ by
      subst hA
      rw [dirNC1_def, barLambda_def, obliqueGram_def, perturbedGradMatrix_def, nuVec_def,
        muParam_def, projGradNormVec_def, projectedGram_def, activeGradMatrix_def]
      rfl)

/-- Joint measurability of the second RSG-NC search direction `(x, P) ↦ dirNC2 f g ε₀ ε₂ x P`. -/
theorem measurable_dirNC2 {L Lg : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i))) (ε₀ ε₂ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ ↦
      dirNC2 f g ε₀ ε₂ p.1 p.2) := by
  refine measurable_of_activeSet_piecewise ε₀ (fun i ↦ (hg i).continuous)
    (fun i ↦ (hg i).continuous_grad)
    (fun A p ↦ -(((sketchMatrix p.2)ᵀ * activeGradMatrixNC g A p.1) *ᵥ
      yParamNC f g A ε₂ p.1 p.2))
    (fun A ↦ ?_)
    (fun A p hA ↦ by
      subst hA
      rw [dirNC2_def, yParam_def, lagrangeMultiplier_def, projectedGram_def, activeGradMatrix_def]
      rfl)
  have hMG := ((continuous_sketchMatrix_snd_nc (d := d) (n := n)).matrix_transpose.matrix_mul
    (continuous_activeGradMatrixNC (d := d) (fun i ↦ (hg i).continuous_grad) A)).measurable
  have hGinv := measurable_matrix_inv.comp
    (continuous_projectedGramNC (d := d) (fun i ↦ (hg i).continuous_grad) A).measurable
  have hbd := (measurable_barDir ε₂).comp
    (measurable_lagrangeMultiplierNC (d := d) hf.continuous_grad
      (fun i ↦ (hg i).continuous_grad) A)
  have hy : Measurable (fun p : NCStateSample d n ↦ yParamNC f g A ε₂ p.1 p.2) := by
    dsimp only [yParamNC]
    exact (measurable_matrix_mulVec_nc hGinv hbd).const_smul (ε₂ * (d : ℝ) / (n : ℝ))
  exact (measurable_matrix_mulVec_nc hMG hy).neg

end NCMeasurability

/-! ### 2. Stationarity Lift from `dirNC1` -/

section NCStationarity

variable {d n m : ℕ}

/-- Outside `badAugColSet`, bounding the oblique-projection direction
`‖dirNC1 f g ε₀ x P‖₂ ≤ √(d (1 - ε) / n²) * ε₁` implies the full-space KKT stationarity bound
`‖∇ f(x) + ∑ i, η_i ∇ g_i(x)‖ ≤ ε₁` via `‖Z_k M_kᵀ ∇ f(x)‖ ≤ ‖R_k M_kᵀ ∇ f(x)‖`. -/
theorem norm_kkt_stationarity_nc_le_of_not_mem_badAugColSet (hd : 0 < d) (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε₀ ε ε₁ : ℝ} (hε1 : ε < 1) (hε₁ : 0 ≤ ε₁) {x : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin d) (Fin n) ℝ} (hlicq : HasActiveLICQ g ε₀ d x)
    (hbad : P ∉ badAugColSet d f g ε₀ ε x)
    (hstop : ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ≤
      Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁) :
    ‖gradient f x + ∑ i : Fin m,
      liftMultiplier g ε₀ x (lagrangeMultiplier f g ε₀ x P) i • gradient (g i) x‖ ≤ ε₁ := by
  have hG : (projectedGram g ε₀ x P).PosDef :=
    (projectedGram_good_of_not_mem_badAugColSet hd hn hε1 hlicq (lamStar := 0)
      (fun [Nonempty _] ↦ (activeGram_posDef_of_licq hlicq).minEigenvalue_pos.le) hbad).1
  have hz_le :
      ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ≤
        ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [dirNC1_eq_neg_projR, WithLp.toLp_neg, norm_neg] using
        (lemma_relationship_Z_R (f := f) hG).2.2.2.1)
  exact norm_kkt_stationarity_le_of_not_mem_badAugColSet hd hn hε1 hε₁ hbad (hz_le.trans hstop)

end NCStationarity

/-! ### 3. Algorithm 2 (RSG-NC) Stopping Rule, Step Sizes, and Failure Probability -/

section NCDefinitions

variable {d n m : ℕ}

/-- Termination condition of Algorithm 2 (RSG-NC): `‖dirNC1‖₂ ≤ δ₁` and `λ^(k)_c ≥ -ε₂` for every
active constraint `c`. Note that the non-strict bound `≤ δ₁` matches the termination analysis
(Eq. `\label{eq:first norm}`), so the active Case 1 branch has strict lower bound `δ₁ < ‖dirNC1‖₂`
and Case 2 has `‖dirNC1‖₂ ≤ δ₁` together with some `λ^(k)_c < -ε₂`. -/
def ncStopCond (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ δ₁ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ≤ δ₁ ∧
    ∀ c : {i : Fin m // i ∈ activeSet g ε₀ x}, -ε₂ ≤ lagrangeMultiplier f g ε₀ x P c

/-- Definitional unfolding of `ncStopCond`. -/
theorem ncStopCond_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ δ₁ ε₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    ncStopCond f g ε₀ δ₁ ε₂ x P = (‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ≤ δ₁ ∧
      ∀ c : {i : Fin m // i ∈ activeSet g ε₀ x}, -ε₂ ≤ lagrangeMultiplier f g ε₀ x P c) := by rfl

@[simp]
theorem ncStopCond_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ δ₁ ε₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    ncStopCond f g ε₀ δ₁ ε₂ x P ↔ ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ≤ δ₁ ∧
      ∀ c : {i : Fin m // i ∈ activeSet g ε₀ x}, -ε₂ ≤ lagrangeMultiplier f g ε₀ x P c := by rfl

/-- Nonlinear-constraint feasibility step-size upper bound for the first RSG-NC direction
`dirNC1`. -/
def ncDelta1FeasBound (Lg ε Uf Ug lg ug gStar lamStar : ℝ) (d n : ℕ) : ℝ :=
  min
    ((Real.sqrt lamStar * lg * (1 - ε)) / (3 * Uf * Ug * Lg * (1 + ε) ^ 2) *
      ((n : ℝ) / Real.sqrt (d : ℝ)))
    ((1 / Uf) * Real.sqrt ((n : ℝ) ^ 3 / (2 * (d : ℝ) * (1 + ε) ^ 2)) *
      ((-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar))))

/-- Definitional unfolding of `ncDelta1FeasBound`. -/
theorem ncDelta1FeasBound_def (Lg ε Uf Ug lg ug gStar lamStar : ℝ) (d n : ℕ) :
    ncDelta1FeasBound Lg ε Uf Ug lg ug gStar lamStar d n =
      min
        ((Real.sqrt lamStar * lg * (1 - ε)) / (3 * Uf * Ug * Lg * (1 + ε) ^ 2) *
          ((n : ℝ) / Real.sqrt (d : ℝ)))
        ((1 / Uf) * Real.sqrt ((n : ℝ) ^ 3 / (2 * (d : ℝ) * (1 + ε) ^ 2)) *
          ((-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar)))) := by rfl

/-- Nonlinear-constraint feasibility step-size upper bound for the second RSG-NC direction
`dirNC2`. -/
def ncDelta2FeasBound (Lg ε ε₂ Uf Ug ug gStar lamStar : ℝ) (d n : ℕ) : ℝ :=
  min
    ((2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg * (d : ℝ)))
    (min
      ((1 / (Uf * Lg)) *
        Real.sqrt (lamStar ^ 3 * (1 - ε) ^ 3 / ((d : ℝ) ^ 3 * (1 + ε) ^ 3)))
      (Real.sqrt ((1 - ε) * lamStar / (1 + ε)) * (Real.sqrt (n : ℝ) / ((d : ℝ) * ε₂)) *
        ((-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar)))))

/-- Definitional unfolding of `ncDelta2FeasBound`. -/
theorem ncDelta2FeasBound_def (Lg ε ε₂ Uf Ug ug gStar lamStar : ℝ) (d n : ℕ) :
    ncDelta2FeasBound Lg ε ε₂ Uf Ug ug gStar lamStar d n =
      min
        ((2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg * (d : ℝ)))
        (min
          ((1 / (Uf * Lg)) *
            Real.sqrt (lamStar ^ 3 * (1 - ε) ^ 3 / ((d : ℝ) ^ 3 * (1 + ε) ^ 3)))
          (Real.sqrt ((1 - ε) * lamStar / (1 + ε)) * (Real.sqrt (n : ℝ) / ((d : ℝ) * ε₂)) *
            ((-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar))))) := by rfl

/-- Theoretical step size `α₁` for `dirNC1` in the global convergence proof of RSG-NC. -/
def ncDelta1Step (L Lg ε Uf Ug lg ug gStar lamStar : ℝ) (d n : ℕ) : ℝ :=
  min ((n : ℝ) / (3 * L * (1 + ε))) (ncDelta1FeasBound Lg ε Uf Ug lg ug gStar lamStar d n)

/-- Definitional unfolding of `ncDelta1Step`. -/
theorem ncDelta1Step_def (L Lg ε Uf Ug lg ug gStar lamStar : ℝ) (d n : ℕ) :
    ncDelta1Step L Lg ε Uf Ug lg ug gStar lamStar d n =
      min ((n : ℝ) / (3 * L * (1 + ε)))
        (ncDelta1FeasBound Lg ε Uf Ug lg ug gStar lamStar d n) := by rfl

/-- Theoretical step size `α₂` for `dirNC2` in the global convergence proof of RSG-NC. -/
def ncDelta2Step (L Lg ε ε₂ Uf Ug ug gStar lamStar : ℝ) (d n : ℕ) : ℝ :=
  min (((1 - ε) * lamStar) / (2 * (1 + ε) * L * (d : ℝ)))
    (ncDelta2FeasBound Lg ε ε₂ Uf Ug ug gStar lamStar d n)

/-- Definitional unfolding of `ncDelta2Step`. -/
theorem ncDelta2Step_def (L Lg ε ε₂ Uf Ug ug gStar lamStar : ℝ) (d n : ℕ) :
    ncDelta2Step L Lg ε ε₂ Uf Ug ug gStar lamStar d n =
      min (((1 - ε) * lamStar) / (2 * (1 + ε) * L * (d : ℝ)))
        (ncDelta2FeasBound Lg ε ε₂ Uf Ug ug gStar lamStar d n) := by rfl

/-- Per-iteration objective-decrease constant `δ(ε, ε₀, ε₁, ε₂)` for RSG-NC. -/
def ncDelta (L Lg ε ε₁ ε₂ Uf Ug lg ug gStar lamStar : ℝ) (d n : ℕ) : ℝ :=
  min
    (ncDelta1Step L Lg ε Uf Ug lg ug gStar lamStar d n *
      (((d : ℝ) * (1 - ε)) / (6 * (n : ℝ) ^ 2)) * ε₁ ^ 2)
    (ncDelta2Step L Lg ε ε₂ Uf Ug ug gStar lamStar d n *
      ((d : ℝ) / (4 * (n : ℝ))) * ε₂ ^ 2)

/-- Definitional unfolding of `ncDelta`. -/
theorem ncDelta_def (L Lg ε ε₁ ε₂ Uf Ug lg ug gStar lamStar : ℝ) (d n : ℕ) :
    ncDelta L Lg ε ε₁ ε₂ Uf Ug lg ug gStar lamStar d n =
      min
        (ncDelta1Step L Lg ε Uf Ug lg ug gStar lamStar d n *
          (((d : ℝ) * (1 - ε)) / (6 * (n : ℝ) ^ 2)) * ε₁ ^ 2)
        (ncDelta2Step L Lg ε ε₂ Uf Ug ug gStar lamStar d n *
          ((d : ℝ) / (4 * (n : ℝ))) * ε₂ ^ 2) := by rfl

/-- Per-iteration objective-decrease constant `δ_bt` for backtracking Algorithm 2 (RSG-NC). -/
def ncDeltaBacktrack (Lg ε ε₁ ε₂ Uf Ug lg ug gStar lamStar h β : ℝ) (d n : ℕ) : ℝ :=
  min
    (min h (β * ncDelta1FeasBound Lg ε Uf Ug lg ug gStar lamStar d n) *
      (((d : ℝ) * (1 - ε)) / (6 * (n : ℝ) ^ 2)) * ε₁ ^ 2)
    (min h (β * ncDelta2FeasBound Lg ε ε₂ Uf Ug ug gStar lamStar d n) *
      ((d : ℝ) / (4 * (n : ℝ))) * ε₂ ^ 2)

/-- Definitional unfolding of `ncDeltaBacktrack`. -/
theorem ncDeltaBacktrack_def (Lg ε ε₁ ε₂ Uf Ug lg ug gStar lamStar h β : ℝ) (d n : ℕ) :
    ncDeltaBacktrack Lg ε ε₁ ε₂ Uf Ug lg ug gStar lamStar h β d n =
      min
        (min h (β * ncDelta1FeasBound Lg ε Uf Ug lg ug gStar lamStar d n) *
          (((d : ℝ) * (1 - ε)) / (6 * (n : ℝ) ^ 2)) * ε₁ ^ 2)
        (min h (β * ncDelta2FeasBound Lg ε ε₂ Uf Ug ug gStar lamStar d n) *
          ((d : ℝ) / (4 * (n : ℝ))) * ε₂ ^ 2) := by rfl

/-- Single-step transition of Algorithm 2 (RSG-NC) with theoretical step sizes `ncDelta1Step` and
`ncDelta2Step`, freezing `x` once `ncStopCond` holds. -/
def ncStepExact (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Lg ε₀ ε δ₁ ε₂ Uf Ug lg ug gStar lamStar : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if ncStopCond f g ε₀ δ₁ ε₂ x P then x
    else if δ₁ < ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ then
      x + ncDelta1Step L Lg ε Uf Ug lg ug gStar lamStar d n •
        WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)
    else
      x + ncDelta2Step L Lg ε ε₂ Uf Ug ug gStar lamStar d n •
        WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P)

/-- Definitional unfolding of `ncStepExact`. -/
theorem ncStepExact_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (L Lg ε₀ ε δ₁ ε₂ Uf Ug lg ug gStar lamStar : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    ncStepExact f g L Lg ε₀ ε δ₁ ε₂ Uf Ug lg ug gStar lamStar x P = by
  classical
  exact if ncStopCond f g ε₀ δ₁ ε₂ x P then x
    else if δ₁ < ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ then
      x + ncDelta1Step L Lg ε Uf Ug lg ug gStar lamStar d n •
        WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)
    else
      x + ncDelta2Step L Lg ε ε₂ Uf Ug ug gStar lamStar d n •
        WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P) := by rfl

/-- Literal single-step transition of Algorithm 2 (RSG-NC) using backtracking line search
`backtrackStep g h β`, freezing `x` once `ncStopCond` holds. -/
def ncStepBacktrack (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h β ε₀ δ₁ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if ncStopCond f g ε₀ δ₁ ε₂ x P then x else
    let dir := if δ₁ < ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ then
      WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)
    else WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P)
    x + backtrackStep g h β x dir • dir

/-- Definitional unfolding of `ncStepBacktrack`. -/
theorem ncStepBacktrack_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (h β ε₀ δ₁ ε₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    ncStepBacktrack f g h β ε₀ δ₁ ε₂ x P = by
  classical
  exact if ncStopCond f g ε₀ δ₁ ε₂ x P then x else
    let dir := if δ₁ < ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ then
      WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)
    else WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P)
    x + backtrackStep g h β x dir • dir := by rfl

/-- Per-iteration failure probability upper bound for RSG-NC under Gaussian subspace embeddings on
the row space (`9 ^ d`) and the augmented active-gradient column space (`9 ^ min (m + 1) d`). -/
def ncSingleStepFailProb (d n m : ℕ) (ε : ℝ) : ℝ :=
  2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) +
    2 * (9 : ℝ) ^ min (m + 1) d *
      Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ))

/-- Definitional unfolding of `ncSingleStepFailProb`. -/
theorem ncSingleStepFailProb_def (d n m : ℕ) (ε : ℝ) : ncSingleStepFailProb d n m ε =
    2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) +
      2 * (9 : ℝ) ^ min (m + 1) d *
        Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) := by rfl

/-- Event on `Fin (K + 1) → Matrix (Fin d) (Fin n) ℝ` that iterating `step` from `x₀` first
satisfies `ncStopCond` at some iteration `k ≤ K` and outputs an `(ε₁, ε₂, ε₃)`-KKT pair. -/
def ncFirstStopKKTEvent (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (step : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin n) ℝ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ε₀ δ₁ ε₁ ε₂ ε₃ : ℝ) (K : ℕ) :
    Set (Fin (K + 1) → Matrix (Fin d) (Fin n) ℝ) :=
  {Ps | ∃ k : Fin (K + 1),
    (∀ j : Fin (K + 1), j < k → ¬ ncStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps j.1) (Ps j)) ∧
    ncStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps k.1) (Ps k) ∧
    IsApproxKKT f g ε₁ ε₂ ε₃ (runIter step x₀ Ps k.1)
      (liftMultiplier g ε₀ (runIter step x₀ Ps k.1)
        (lagrangeMultiplier f g ε₀ (runIter step x₀ Ps k.1) (Ps k)))}

/-- Definitional unfolding of `ncFirstStopKKTEvent`. -/
theorem ncFirstStopKKTEvent_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (step : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin n) ℝ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ε₀ δ₁ ε₁ ε₂ ε₃ : ℝ) (K : ℕ) :
    ncFirstStopKKTEvent f g step x₀ ε₀ δ₁ ε₁ ε₂ ε₃ K =
      {Ps | ∃ k : Fin (K + 1),
        (∀ j : Fin (K + 1), j < k → ¬ ncStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps j.1) (Ps j)) ∧
        ncStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps k.1) (Ps k) ∧
        IsApproxKKT f g ε₁ ε₂ ε₃ (runIter step x₀ Ps k.1)
          (liftMultiplier g ε₀ (runIter step x₀ Ps k.1)
            (lagrangeMultiplier f g ε₀ (runIter step x₀ Ps k.1) (Ps k)))} := by rfl

@[simp]
theorem mem_ncFirstStopKKTEvent_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (step : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin n) ℝ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ε₀ δ₁ ε₁ ε₂ ε₃ : ℝ) {K : ℕ}
    {Ps : Fin (K + 1) → Matrix (Fin d) (Fin n) ℝ} :
    Ps ∈ ncFirstStopKKTEvent f g step x₀ ε₀ δ₁ ε₁ ε₂ ε₃ K ↔
      ∃ k : Fin (K + 1),
        (∀ j : Fin (K + 1), j < k → ¬ ncStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps j.1) (Ps j)) ∧
        ncStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps k.1) (Ps k) ∧
        IsApproxKKT f g ε₁ ε₂ ε₃ (runIter step x₀ Ps k.1)
          (liftMultiplier g ε₀ (runIter step x₀ Ps k.1)
            (lagrangeMultiplier f g ε₀ (runIter step x₀ Ps k.1) (Ps k))) := by rfl

private lemma measurable_nc_lifted_dirs {L Lg : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (d : ℕ) (ε₀ ε₂ : ℝ) :
    Measurable (fun p : NCStateSample d n ↦ ‖WithLp.toLp 2 (dirNC1 f g ε₀ p.1 p.2)‖) ∧
      Measurable (fun p : NCStateSample d n ↦
        WithLp.toLp 2 (sketchMatrix p.2 *ᵥ dirNC1 f g ε₀ p.1 p.2)) ∧
      Measurable (fun p : NCStateSample d n ↦
        WithLp.toLp 2 (sketchMatrix p.2 *ᵥ dirNC2 f g ε₀ ε₂ p.1 p.2)) := by
  have hM := (continuous_sketchMatrix_snd_nc (d := d) (n := n)).measurable
  exact ⟨((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable).comp
      (measurable_dirNC1 (d := d) hf hg ε₀),
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      (measurable_matrix_mulVec_nc hM (measurable_dirNC1 (d := d) hf hg ε₀)),
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      (measurable_matrix_mulVec_nc hM (measurable_dirNC2 (d := d) hf hg ε₀ ε₂))⟩

/-- Joint measurability of the theoretical-step RSG-NC transition `ncStepExact`. -/
theorem measurable_ncStepExact {L Lg : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (ε₀ ε δ₁ ε₂ Uf Ug lg ug gStar lamStar : ℝ) :
    Measurable (Function.uncurry
      (ncStepExact (d := d) f g L Lg ε₀ ε δ₁ ε₂ Uf Ug lg ug gStar lamStar)) := by
  classical
  obtain ⟨hnorm_m, hv1_m, hv2_m⟩ := measurable_nc_lifted_dirs hf hg d ε₀ ε₂
  exact Measurable.ite
    ((hnorm_m (measurableSet_Iic (a := δ₁))).inter
      (measurableSet_forall_lagrangeMultiplier_ge hf hg ε₀ ε₂))
    continuous_fst.measurable
    (Measurable.ite (hnorm_m (measurableSet_Ioi (a := δ₁)))
      (continuous_fst.measurable.add
        (hv1_m.const_smul (ncDelta1Step L Lg ε Uf Ug lg ug gStar lamStar d n)))
      (continuous_fst.measurable.add
        (hv2_m.const_smul (ncDelta2Step L Lg ε ε₂ Uf Ug ug gStar lamStar d n))))

/-- Joint measurability of the backtracking RSG-NC transition `ncStepBacktrack`. -/
theorem measurable_ncStepBacktrack {L Lg : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (h β ε₀ δ₁ ε₂ : ℝ) :
    Measurable (Function.uncurry (ncStepBacktrack (d := d) f g h β ε₀ δ₁ ε₂)) := by
  classical
  obtain ⟨hnorm_m, hv1_m, hv2_m⟩ := measurable_nc_lifted_dirs hf hg d ε₀ ε₂
  have hdir_m : Measurable (fun p : NCStateSample d n ↦
      if δ₁ < ‖WithLp.toLp 2 (dirNC1 f g ε₀ p.1 p.2)‖ then
        WithLp.toLp 2 (sketchMatrix p.2 *ᵥ dirNC1 f g ε₀ p.1 p.2)
      else WithLp.toLp 2 (sketchMatrix p.2 *ᵥ dirNC2 f g ε₀ ε₂ p.1 p.2)) :=
    Measurable.ite (hnorm_m (measurableSet_Ioi (a := δ₁))) hv1_m hv2_m
  exact Measurable.ite
    ((hnorm_m (measurableSet_Iic (a := δ₁))).inter
      (measurableSet_forall_lagrangeMultiplier_ge hf hg ε₀ ε₂))
    continuous_fst.measurable
    (continuous_fst.measurable.add
      ((measurable_backtrackStep (fun i ↦ (hg i).continuous) h β
        continuous_fst.measurable hdir_m).smul hdir_m))

end NCDefinitions

/-! ### 4. Global Convergence of RSG-NC (Theorem 10, Remark 4, and Corollaries) -/

section NonlinearConvergenceTheorem

variable {d n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

private def ncGoodSet (d : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (Matrix (Fin d) (Fin n) ℝ) :=
  (badRowSet d n ε ∪ badAugColSet d f g ε₀ ε x)ᶜ

private lemma ncDelta1FeasBound_pos (hd : 1 ≤ d) (hn : 1 ≤ n)
    {Lg ε Uf Ug lg ug lamStar : ℝ} (gStar : ℝ)
    (hLg : 0 < Lg) (hε0 : 0 < ε) (hε1 : ε < 1) (hUf_pos : 0 < Uf) (hUg_pos : 0 < Ug)
    (hlg_pos : 0 < lg) (hug_neg : ug < 0) (hlam_pos : 0 < lamStar) :
    0 < ncDelta1FeasBound Lg ε Uf Ug lg ug gStar lamStar d n := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  have h1pe : 0 < 1 + ε := by linarith
  have hden : 0 < Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar) := by
    linarith [Real.sqrt_nonneg (Ug ^ 2 - 2 * Lg * gStar)]
  rw [ncDelta1FeasBound_def]
  exact lt_min (by positivity)
    (mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity)))
      (div_pos (by linarith) hden))

private lemma ncDelta2FeasBound_pos (hd : 1 ≤ d) (hn : 1 ≤ n)
    {Lg ε ε₂ Uf Ug ug lamStar : ℝ} (gStar : ℝ)
    (hLg : 0 < Lg) (hε0 : 0 < ε) (hε1 : ε < 1) (hε₂ : 0 < ε₂) (hUf_pos : 0 < Uf)
    (hUg_pos : 0 < Ug) (hug_neg : ug < 0) (hlam_pos : 0 < lamStar) :
    0 < ncDelta2FeasBound Lg ε ε₂ Uf Ug ug gStar lamStar d n := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  have h1pe : 0 < 1 + ε := by linarith
  have hden : 0 < Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar) := by
    linarith [Real.sqrt_nonneg (Ug ^ 2 - 2 * Lg * gStar)]
  rw [ncDelta2FeasBound_def]
  exact lt_min (by positivity)
    (lt_min (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity)))
      (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity))
        (div_pos (by linarith) hden)))

private lemma nc_convergence_of_branch_steps (hd : 1 ≤ d) (hn : 1 ≤ n)
    {L Lg ε₀ ε ε₁ ε₂ Uf Ug lg ug gStar lamStar fStar α₁_lb α₂_lb : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (hLg : 0 < Lg) (hε₀ : 0 < ε₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hUf_pos : 0 < Uf) (hUg_pos : 0 < Ug) (hlg_pos : 0 < lg)
    (hug_neg : ug < 0) (hgStar : gStar ≤ ug) (hlam_pos : 0 < lamStar)
    (hα₁_lb : 0 < α₁_lb) (hα₂_lb : 0 < α₂_lb)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hx₀ : x₀ ∈ feasibleSet g) (hfStar : ∀ x ∈ feasibleSet g, fStar ≤ f x)
    (hUf : ∀ x ∈ levelSet f g x₀, ‖gradient f x‖ ≤ Uf)
    (hUg : ∀ i : Fin m, ∀ x ∈ levelSet f g x₀, ‖gradient (g i) x‖ ≤ Ug)
    (hlg : ∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
      max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖ → lg ≤ ‖gradient (g i) x‖)
    (hug : ∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
      ε₀ * ‖gradient (g i) x‖ ≤ max 0 (-g i x) → g i x ≤ ug)
    (hlicq : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g ε₀ d x)
    (hlam : ∀ x ∈ levelSet f g x₀, ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue)
    {α₁ α₂ : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin n) ℝ → ℝ}
    {step : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin n) ℝ → EuclideanSpace ℝ (Fin n)}
    (hstep_meas : Measurable (Function.uncurry step))
    (hstep_eq : ∀ x P, step x P = by
      classical
      exact if ncStopCond f g ε₀ (Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁) ε₂ x P then x
        else if Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁ <
            ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ then
          x + α₁ x P • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)
        else x + α₂ x P • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P))
    (hα₁_bounds : ∀ x ∈ levelSet f g x₀, ∀ P ∈ ncGoodSet d f g ε₀ ε x,
      (∀ α : ℝ, 0 ≤ α → α ≤ ncDelta1FeasBound Lg ε Uf Ug lg ug gStar lamStar d n →
        x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P) ∈ feasibleSet g) →
      x + α₁ x P • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P) ∈ feasibleSet g ∧
        α₁_lb ≤ α₁ x P ∧ α₁ x P ≤ (n : ℝ) / (3 * L * (1 + ε)))
    (hα₂_bounds : ∀ x ∈ levelSet f g x₀, ∀ P ∈ ncGoodSet d f g ε₀ ε x,
      (∀ α : ℝ, 0 ≤ α → α ≤ ncDelta2FeasBound Lg ε ε₂ Uf Ug ug gStar lamStar d n →
        x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P) ∈ feasibleSet g) →
      x + α₂ x P • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P) ∈ feasibleSet g ∧
        α₂_lb ≤ α₂ x P ∧ α₂ x P ≤ ((1 - ε) * lamStar) / (2 * (1 + ε) * L * (d : ℝ))) :
    let δ := min (α₁_lb * (((d : ℝ) * (1 - ε)) / (6 * (n : ℝ) ^ 2)) * ε₁ ^ 2)
      (α₂_lb * ((d : ℝ) / (4 * (n : ℝ))) * ε₂ ^ 2)
    let K := Nat.ceil ((f x₀ - fStar) / δ)
    let δ₁ := Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁
    0 < δ ∧ 1 - ((K + 1 : ℕ) : ℝ) * ncSingleStepFailProb d n m ε ≤
      (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n).real
        {Ps | ∃ k : Fin (K + 1),
          (∀ j : Fin (K + 1), j < k → ¬ ncStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps j.1) (Ps j)) ∧
          ncStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps k.1) (Ps k) ∧
          IsApproxKKT f g ε₁ ε₂ (lcComplementarityBound ε₀ ε Uf Ug lamStar)
            (runIter step x₀ Ps k.1) (liftMultiplier g ε₀ (runIter step x₀ Ps k.1)
              (lagrangeMultiplier f g ε₀ (runIter step x₀ Ps k.1) (Ps k)))} := by
  classical
  intro δ K δ₁
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  have h1pe : 0 < 1 + ε := by linarith
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hstep_spec : ∀ x ∈ levelSet f g x₀, ∀ P ∈ ncGoodSet d f g ε₀ ε x,
      ¬ ncStopCond f g ε₀ δ₁ ε₂ x P → step x P ∈ feasibleSet g ∧ f (step x P) ≤ f x - δ := by
    intro x hx P hP hnostop; rw [hstep_eq]; simp only [δ₁] at hnostop ⊢
    simp only [hnostop, ↓reduceIte]
    have hnot_row : P ∉ badRowSet d n ε := fun h ↦ hP (Or.inl h)
    have hnot_col : P ∉ badAugColSet d f g ε₀ ε x := fun h ↦ hP (Or.inr h)
    obtain ⟨hG, hminP⟩ := projectedGram_good_of_not_mem_badAugColSet (by omega) (by omega) hε1
      (hlicq x hx) (hlam x hx) hnot_col
    have hfx : x ∈ feasibleSet g :=
      (mem_feasibleSet_iff g).mpr ((mem_levelSet_iff f g x₀ x).mp hx).1
    have hgrad := (jl_grad_of_not_mem_badAugColSet (by omega) hnot_col).2
    have hact_jl : ∀ i : Fin m, i ∈ activeSet g ε₀ x →
        (1 - ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 ≤
            ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ∧
          ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ≤
            (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 :=
      fun _ hi ↦ jl_active_grad_of_not_mem_badAugColSet (by omega) hnot_col hi
    have hlg_x : ∀ i : Fin m, i ∈ activeSet g ε₀ x → lg ≤ ‖gradient (g i) x‖ :=
      fun i hi ↦ hlg i x hx ((mem_activeSet_iff g ε₀ x i).mp hi)
    have hug_x : ∀ i : Fin m, i ∉ activeSet g ε₀ x → g i x ≤ ug := fun i hi ↦
      hug i x hx (le_of_lt (not_le.mp ((mem_activeSet_iff g ε₀ x i).not.mp hi)))
    by_cases hdir1 : Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁ <
        ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖
    · simp only [hdir1, ↓reduceIte]
      obtain ⟨hfeas', hlow, hupp⟩ := hα₁_bounds x hx P hP (fun α h0 h1 ↦ by
        rw [ncDelta1FeasBound_def] at h1
        exact feasibility_nc1_of_good (by omega) (by omega) hLg hε0 hε1 hUf_pos hUg_pos hlg_pos
          hug_neg hgStar hlam_pos (hUf x hx) hg (fun i ↦ hUg i x hx) hlg_x hug_x hfx (hlicq x hx)
          hG hminP (row_bound_of_not_mem_badRowSet (by omega) hnot_row _) hgrad hact_jl h0 h1)
      have hα1_nn : 0 ≤ α₁ x P := hα₁_lb.le.trans hlow
      have hdec := dec_obj_nc1_of_good (by omega) hα1_nn hf hG
        (row_bound_of_not_mem_badRowSet (by omega) hnot_row _)
      have hquad : (1 / 3 : ℝ) * α₁ x P ≤
          (2 / 3 : ℝ) * α₁ x P - (α₁ x P) ^ 2 * L * (1 + ε) / (n : ℝ) := by
        have hmul : 3 * (α₁ x P) ^ 2 * L * (1 + ε) ≤ α₁ x P * (n : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hupp) hα1_nn
          linarith
        have hdiv : (α₁ x P) ^ 2 * L * (1 + ε) / (n : ℝ) ≤ (1 / 3 : ℝ) * α₁ x P := by
          rw [div_le_iff₀ hn_real]; linarith
        linarith
      have hproj_sq : ((d : ℝ) * (1 - ε) / (2 * (n : ℝ) ^ 2)) * ε₁ ^ 2 ≤
          ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 := by
        have hsq : ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁ ^ 2 ≤
            ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ^ 2 :=
          (by rw [mul_pow, Real.sq_sqrt (by positivity)] :
            ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁ ^ 2 =
              (Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁) ^ 2).trans_le
            (pow_le_pow_left₀ (by positivity) hdir1.le 2)
        have hr_le := (lemma_relationship_Z_R (f := f) hG).2.2.2.2.1
        rw [dirNC1_eq_neg_projR, WithLp.toLp_neg, norm_neg] at hsq
        linarith [show ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁ ^ 2 =
          2 * (((d : ℝ) * (1 - ε) / (2 * (n : ℝ) ^ 2)) * ε₁ ^ 2) by ring]
      have hprod := mul_le_mul hquad hproj_sq (by positivity)
        ((by positivity : (0 : ℝ) ≤ (1 / 3 : ℝ) * α₁ x P).trans hquad)
      have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow
        (by positivity : 0 ≤ ((d : ℝ) * (1 - ε)) / (6 * (n : ℝ) ^ 2))) (sq_nonneg ε₁)
      exact ⟨hfeas', by
        linarith [show (1 / 3 : ℝ) * α₁ x P * (((d : ℝ) * (1 - ε) / (2 * (n : ℝ) ^ 2)) * ε₁ ^ 2) =
          α₁ x P * (((d : ℝ) * (1 - ε)) / (6 * (n : ℝ) ^ 2)) * ε₁ ^ 2 by ring,
          (min_le_left _ _ : δ ≤ _).trans hle]⟩
    · simp only [hdir1, ↓reduceIte]
      have hneg : ∃ c : {i : Fin m // i ∈ activeSet g ε₀ x},
          lagrangeMultiplier f g ε₀ x P c < -ε₂ := by
        by_contra hall; push Not at hall
        exact hnostop ((ncStopCond_iff ..).mpr ⟨not_lt.mp hdir1, hall⟩)
      obtain ⟨hfeas', hlow, hupp⟩ := hα₂_bounds x hx P hP (fun α h0 h1 ↦ by
        rw [ncDelta2FeasBound_def] at h1
        exact feasibility_nc2_of_good (by omega) (by omega) hLg hε0 hε1 hε₂ hUf_pos hUg_pos
          hug_neg hgStar hlam_pos (hUf x hx) hg (fun i ↦ hUg i x hx) hug_x hfx (hlicq x hx) hG
          hminP (row_bound_of_not_mem_badRowSet (by omega) hnot_row _) hgrad hneg h0 h1)
      have hα2_nn : 0 ≤ α₂ x P := hα₂_lb.le.trans hlow
      have hdec := dec_obj_nc2_of_good (by omega) (by omega) hε1 hε₂ hlam_pos hα2_nn hf hG hminP
        (row_bound_of_not_mem_badRowSet (by omega) hnot_row _) hneg
      have hcard_le : ((activeSet g ε₀ x).card : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast le_of_lt ((hasActiveLICQ_iff ..).mp (hlicq x hx)).2
      have hcoeff : (1 / 2 : ℝ) ≤
          1 - ((1 + ε) * L * α₂ x P * ((activeSet g ε₀ x).card : ℝ)) / ((1 - ε) * lamStar) := by
        have hfrac : ((1 + ε) * L * α₂ x P * ((activeSet g ε₀ x).card : ℝ)) /
              ((1 - ε) * lamStar) ≤ 1 / 2 := by
          calc ((1 + ε) * L * α₂ x P * ((activeSet g ε₀ x).card : ℝ)) / ((1 - ε) * lamStar)
              ≤ ((1 + ε) * L * (((1 - ε) * lamStar) / (2 * (1 + ε) * L * (d : ℝ))) * (d : ℝ)) /
                  ((1 - ε) * lamStar) := by gcongr
            _ = 1 / 2 := by field_simp [h1pe.ne', hL.ne', hd_real.ne', h1me.ne', hlam_pos.ne']
        linarith
      have hstep_dec : α₂ x P * ((d : ℝ) / (4 * (n : ℝ))) * ε₂ ^ 2 ≤
          α₂ x P *
            (1 - ((1 + ε) * L * α₂ x P * ((activeSet g ε₀ x).card : ℝ)) / ((1 - ε) * lamStar)) *
            (ε₂ ^ 2 * (d : ℝ) / (2 * (n : ℝ))) := by
        calc α₂ x P * ((d : ℝ) / (4 * (n : ℝ))) * ε₂ ^ 2
            = α₂ x P * (1 / 2 : ℝ) * (ε₂ ^ 2 * (d : ℝ) / (2 * (n : ℝ))) := by ring
          _ ≤ α₂ x P *
                (1 - ((1 + ε) * L * α₂ x P * ((activeSet g ε₀ x).card : ℝ)) / ((1 - ε) * lamStar)) *
                (ε₂ ^ 2 * (d : ℝ) / (2 * (n : ℝ))) := by gcongr
      have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow
        (by positivity : 0 ≤ (d : ℝ) / (4 * (n : ℝ)))) (sq_nonneg ε₂)
      exact ⟨hfeas', by linarith [(min_le_right _ _ : δ ≤ _).trans hle]⟩
  refine ⟨hδ, measureReal_exists_first_stop_ge (stdGaussianMatrix d n)
    (Good := ncGoodSet d f g ε₀ ε) (Stop := ncStopCond f g ε₀ δ₁ ε₂)
    (Out := fun x P ↦ IsApproxKKT f g ε₁ ε₂ (lcComplementarityBound ε₀ ε Uf Ug lamStar) x
      (liftMultiplier g ε₀ x (lagrangeMultiplier f g ε₀ x P)))
    (p := ncSingleStepFailProb d n m ε) hδ hstep_meas
    (((measurableSet_badRowSet_prod d n ε).union
      (measurableSet_badAugColSet_prod hf hg d ε₀ ε)).compl)
    ((mem_levelSet_iff f g x₀ x₀).mpr ⟨(mem_feasibleSet_iff g).mp hx₀, le_rfl⟩)
    (fun x hx ↦ hfStar x ((mem_feasibleSet_iff g).mpr ((mem_levelSet_iff f g x₀ x).mp hx).1))
    (fun x hx P hP ↦ ?_) (fun x hx P hP hstop ↦ ?_)
    (fun x hx P hP hno ↦ (hstep_spec x hx P hP hno).2) (fun x hx ↦ ?_)⟩
  · by_cases hstop : ncStopCond f g ε₀ δ₁ ε₂ x P
    · rw [hstep_eq]; simp only [δ₁] at hstop ⊢; simp only [hstop, ↓reduceIte]; exact hx
    · obtain ⟨hfeas', hdec'⟩ := hstep_spec x hx P hP hstop
      rw [mem_levelSet_iff] at hx ⊢
      exact ⟨(mem_feasibleSet_iff g).mp hfeas', by linarith [hx.2]⟩
  · have hnot_col : P ∉ badAugColSet d f g ε₀ ε x := fun h ↦ hP (Or.inr h)
    rw [ncStopCond_iff] at hstop; rw [isApproxKKT_iff, lcComplementarityBound_def]
    refine ⟨norm_kkt_stationarity_nc_le_of_not_mem_badAugColSet (by omega) (by omega) hε1 hε₁.le
        (hlicq x hx) hnot_col hstop.1,
      ((mem_levelSet_iff f g _ x).mp hx).1, fun i ↦ ?_, fun i ↦
      (kkt_complementarity_of_not_mem_badAugColSet (by omega) (by omega) hε₀.le hε0 hε1 hUf_pos.le
        hUg_pos.le hlam_pos ((mem_feasibleSet_iff g).mpr ((mem_levelSet_iff f g _ x).mp hx).1)
        (hUf x hx) (fun j ↦ hUg j x hx) (hlicq x hx) (hlam x hx) hnot_col).2 i⟩
    by_cases hi : i ∈ activeSet g ε₀ x
    · rw [liftMultiplier_of_mem _ _ _ _ hi]; exact hstop.2 ⟨i, hi⟩
    · rw [liftMultiplier_of_not_mem _ _ _ _ hi]; linarith
  · rw [ncGoodSet, compl_compl, ncSingleStepFailProb_def]
    have hcard_le : (activeSet g ε₀ x).card + 1 ≤ min (m + 1) d :=
      le_min (Nat.succ_le_succ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)))
        ((hasActiveLICQ_iff ..).mp (hlicq x hx)).2
    have hcard : (9 : ℝ) ^ ((activeSet g ε₀ x).card + 1) ≤ (9 : ℝ) ^ min (m + 1) d :=
      pow_le_pow_right₀ (by norm_num) hcard_le
    have hcol := (measureReal_badAugColSet_le (f := f) hd hε0 hε1 x).trans
      (by gcongr : 2 * (9 : ℝ) ^ ((activeSet g ε₀ x).card + 1) *
          Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) ≤
        2 * (9 : ℝ) ^ min (m + 1) d *
          Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)))
    have hu := measureReal_union_le (μ := stdGaussianMatrix d n)
      (badRowSet d n ε) (badAugColSet d f g ε₀ ε x)
    linarith [measureReal_badRowSet_le (d := d) hn hε0 hε1, hcol]

/-- **Global convergence of RSG-NC with theoretical step sizes**: Algorithm 2 with step sizes
`ncDelta1Step` and
`ncDelta2Step` terminates within `K = ⌈(f x₀ - fStar) / δ⌉` iterations at an
`(ε₁, ε₂, lcComplementarityBound)`-KKT pair with probability at least
`1 - (K + 1) * ncSingleStepFailProb d n m ε`. -/
theorem theorem_global_convergence_nc (hd : 1 ≤ d) (hn : 1 ≤ n)
    {L Lg ε₀ ε ε₁ ε₂ Uf Ug lg ug gStar lamStar fStar : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (hLg : 0 < Lg) (hε₀ : 0 < ε₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hUf_pos : 0 < Uf) (hUg_pos : 0 < Ug) (hlg_pos : 0 < lg)
    (hug_neg : ug < 0) (hgStar : gStar ≤ ug) (hlam_pos : 0 < lamStar)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hx₀ : x₀ ∈ feasibleSet g) (hfStar : ∀ x ∈ feasibleSet g, fStar ≤ f x)
    (hUf : ∀ x ∈ levelSet f g x₀, ‖gradient f x‖ ≤ Uf)
    (hUg : ∀ i : Fin m, ∀ x ∈ levelSet f g x₀, ‖gradient (g i) x‖ ≤ Ug)
    (hlg : ∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
      max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖ → lg ≤ ‖gradient (g i) x‖)
    (hug : ∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
      ε₀ * ‖gradient (g i) x‖ ≤ max 0 (-g i x) → g i x ≤ ug)
    (hlicq : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g ε₀ d x)
    (hlam : ∀ x ∈ levelSet f g x₀, ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue) :
    let δ := ncDelta L Lg ε ε₁ ε₂ Uf Ug lg ug gStar lamStar d n
    let K := Nat.ceil ((f x₀ - fStar) / δ)
    let δ₁ := Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁
    let step := ncStepExact f g L Lg ε₀ ε δ₁ ε₂ Uf Ug lg ug gStar lamStar
    0 < δ ∧ 1 - ((K + 1 : ℕ) : ℝ) * ncSingleStepFailProb d n m ε ≤
      (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n).real
        {Ps | ∃ k : Fin (K + 1),
          (∀ j : Fin (K + 1), j < k → ¬ ncStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps j.1) (Ps j)) ∧
          ncStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps k.1) (Ps k) ∧
          IsApproxKKT f g ε₁ ε₂ (lcComplementarityBound ε₀ ε Uf Ug lamStar)
            (runIter step x₀ Ps k.1) (liftMultiplier g ε₀ (runIter step x₀ Ps k.1)
              (lagrangeMultiplier f g ε₀ (runIter step x₀ Ps k.1) (Ps k)))} := by
  classical
  intro δ K δ₁ step
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  have hα1_pos : 0 < ncDelta1Step L Lg ε Uf Ug lg ug gStar lamStar d n :=
    lt_min (by positivity)
      (ncDelta1FeasBound_pos hd hn gStar hLg hε0 hε1 hUf_pos hUg_pos hlg_pos hug_neg hlam_pos)
  have hα2_pos : 0 < ncDelta2Step L Lg ε ε₂ Uf Ug ug gStar lamStar d n :=
    lt_min (by positivity)
      (ncDelta2FeasBound_pos hd hn gStar hLg hε0 hε1 hε₂ hUf_pos hUg_pos hug_neg hlam_pos)
  exact nc_convergence_of_branch_steps hd hn hL hLg hε₀ hε0 hε1 hε₁ hε₂ hUf_pos hUg_pos hlg_pos
    hug_neg hgStar hlam_pos hα1_pos hα2_pos hf hg hx₀ hfStar hUf hUg hlg hug hlicq hlam
    (measurable_ncStepExact hf hg ε₀ ε δ₁ ε₂ Uf Ug lg ug gStar lamStar)
    (fun x P ↦ ncStepExact_def f g L Lg ε₀ ε δ₁ ε₂ Uf Ug lg ug gStar lamStar x P)
    (fun _ _ _ _ hf1 ↦ ⟨hf1 _ hα1_pos.le (by rw [ncDelta1Step_def]; exact min_le_right _ _),
      le_rfl, by rw [ncDelta1Step_def]; exact min_le_left _ _⟩)
    (fun _ _ _ _ hf2 ↦ ⟨hf2 _ hα2_pos.le (by rw [ncDelta2Step_def]; exact min_le_right _ _),
      le_rfl, by rw [ncDelta2Step_def]; exact min_le_left _ _⟩)

/-- **Global convergence of RSG-NC with backtracking line search**
(`\label{theorem:global convergence of RSG-NC}`, literal Algorithm 2): under initial step size
`0 < h ≤ min (n / (3 L (1 + ε))) (((1 - ε) lamStar) / (2 (1 + ε) L d))` and `β ∈ (0, 1)`,
`ncStepBacktrack` terminates within `K_bt = ⌈(f x₀ - fStar) / δ_bt⌉` iterations at an
`(ε₁, ε₂, lcComplementarityBound)`-KKT pair with probability at least
`1 - (K_bt + 1) * ncSingleStepFailProb d n m ε`. -/
theorem theorem_global_convergence_nc_backtrack (hd : 1 ≤ d) (hn : 1 ≤ n)
    {L Lg ε₀ ε ε₁ ε₂ Uf Ug lg ug gStar lamStar fStar h β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (hLg : 0 < Lg) (hε₀ : 0 < ε₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hUf_pos : 0 < Uf) (hUg_pos : 0 < Ug) (hlg_pos : 0 < lg)
    (hug_neg : ug < 0) (hgStar : gStar ≤ ug) (hlam_pos : 0 < lamStar)
    (hh0 : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hh_cap : h ≤ min ((n : ℝ) / (3 * L * (1 + ε)))
      (((1 - ε) * lamStar) / (2 * (1 + ε) * L * (d : ℝ))))
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hx₀ : x₀ ∈ feasibleSet g) (hfStar : ∀ x ∈ feasibleSet g, fStar ≤ f x)
    (hUf : ∀ x ∈ levelSet f g x₀, ‖gradient f x‖ ≤ Uf)
    (hUg : ∀ i : Fin m, ∀ x ∈ levelSet f g x₀, ‖gradient (g i) x‖ ≤ Ug)
    (hlg : ∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
      max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖ → lg ≤ ‖gradient (g i) x‖)
    (hug : ∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
      ε₀ * ‖gradient (g i) x‖ ≤ max 0 (-g i x) → g i x ≤ ug)
    (hlicq : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g ε₀ d x)
    (hlam : ∀ x ∈ levelSet f g x₀, ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue) :
    let δ_bt := min
      (min h (β * ncDelta1FeasBound Lg ε Uf Ug lg ug gStar lamStar d n) *
        (((d : ℝ) * (1 - ε)) / (6 * (n : ℝ) ^ 2)) * ε₁ ^ 2)
      (min h (β * ncDelta2FeasBound Lg ε ε₂ Uf Ug ug gStar lamStar d n) *
        ((d : ℝ) / (4 * (n : ℝ))) * ε₂ ^ 2)
    let K_bt := Nat.ceil ((f x₀ - fStar) / δ_bt)
    let δ₁ := Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁
    let step := ncStepBacktrack f g h β ε₀ δ₁ ε₂
    0 < δ_bt ∧ 1 - ((K_bt + 1 : ℕ) : ℝ) * ncSingleStepFailProb d n m ε ≤
      (Measure.pi fun _ : Fin (K_bt + 1) ↦ stdGaussianMatrix d n).real
        {Ps | ∃ k : Fin (K_bt + 1),
          (∀ j : Fin (K_bt + 1), j < k →
            ¬ ncStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps j.1) (Ps j)) ∧
          ncStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps k.1) (Ps k) ∧
          IsApproxKKT f g ε₁ ε₂ (lcComplementarityBound ε₀ ε Uf Ug lamStar)
            (runIter step x₀ Ps k.1) (liftMultiplier g ε₀ (runIter step x₀ Ps k.1)
              (lagrangeMultiplier f g ε₀ (runIter step x₀ Ps k.1) (Ps k)))} := by
  classical
  intro δ_bt K_bt δ₁ step
  have hf1_pos :=
    ncDelta1FeasBound_pos hd hn gStar hLg hε0 hε1 hUf_pos hUg_pos hlg_pos hug_neg hlam_pos
  have hf2_pos :=
    ncDelta2FeasBound_pos hd hn gStar hLg hε0 hε1 hε₂ hUf_pos hUg_pos hug_neg hlam_pos
  exact nc_convergence_of_branch_steps hd hn hL hLg hε₀ hε0 hε1 hε₁ hε₂ hUf_pos hUg_pos hlg_pos
    hug_neg hgStar hlam_pos (lt_min hh0 (mul_pos hβ0 hf1_pos)) (lt_min hh0 (mul_pos hβ0 hf2_pos))
    hf hg hx₀ hfStar hUf hUg hlg hug hlicq hlam
    (measurable_ncStepBacktrack hf hg h β ε₀ δ₁ ε₂)
    (fun x P ↦ by dsimp only [step, δ₁]; rw [ncStepBacktrack_def]; split_ifs <;> rfl)
    (fun _ _ _ _ hf1 ↦ by
      obtain ⟨hfeas_bt, hl, hu, _⟩ := backtrackStep_feasible_and_bounds (g := g) hh0 hβ0 hβ1
        hf1_pos hf1
      exact ⟨hfeas_bt, hl, hu.trans (hh_cap.trans (min_le_left _ _))⟩)
    (fun _ _ _ _ hf2 ↦ by
      obtain ⟨hfeas_bt, hl, hu, _⟩ := backtrackStep_feasible_and_bounds (g := g) hh0 hβ0 hβ1
        hf2_pos hf2
      exact ⟨hfeas_bt, hl, hu.trans (hh_cap.trans (min_le_right _ _))⟩)

/-- **Large-dimension simplification for RSG-NC** (Section 4.4, Remark 4): when the ambient
dimension `n` exceeds the two explicit thresholds where the nonactive `|u_g^{ε₀}|`-dependent terms
in `ncDelta1Step` and `ncDelta2Step` dominate the active-constraint bounds, `ncDelta` simplifies
to the `u_g^{ε₀}`-independent expression. -/
theorem ncDelta_large_n_eq (hd : 1 ≤ d) (hn : 1 ≤ n)
    {L Lg ε ε₁ ε₂ Uf Ug lg ug gStar lamStar : ℝ}
    (hLg : 0 < Lg) (hε0 : 0 < ε) (hε1 : ε < 1) (hε₂ : 0 < ε₂)
    (hUf_pos : 0 < Uf) (hUg_pos : 0 < Ug) (hlg_pos : 0 < lg) (hug_neg : ug < 0)
    (hlam_pos : 0 < lamStar)
    (hn₁ : (2 * lamStar * lg ^ 2 * (1 - ε) ^ 2) /
        (9 * Ug ^ 2 * Lg ^ 2 * (1 + ε) ^ 2 *
          ((-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar))) ^ 2) ≤ (n : ℝ))
    (hn₂ : (ε₂ ^ 2 * lamStar ^ 2 * (1 - ε) ^ 2) /
        (Uf ^ 2 * Lg ^ 2 * (d : ℝ) * (1 + ε) ^ 2 *
          ((-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar))) ^ 2) ≤ (n : ℝ)) :
    ncDelta L Lg ε ε₁ ε₂ Uf Ug lg ug gStar lamStar d n =
      min
        (min ((n : ℝ) / (3 * L * (1 + ε)))
            ((Real.sqrt lamStar * lg * (1 - ε)) / (3 * Uf * Ug * Lg * (1 + ε) ^ 2) *
              ((n : ℝ) / Real.sqrt (d : ℝ))) *
          (((d : ℝ) * (1 - ε)) / (6 * (n : ℝ) ^ 2)) * ε₁ ^ 2)
        (min (((1 - ε) * lamStar) / (2 * (1 + ε) * L * (d : ℝ)))
            (min ((2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg * (d : ℝ)))
              ((1 / (Uf * Lg)) *
                Real.sqrt (lamStar ^ 3 * (1 - ε) ^ 3 / ((d : ℝ) ^ 3 * (1 + ε) ^ 3)))) *
          ((d : ℝ) / (4 * (n : ℝ))) * ε₂ ^ 2) := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  have h1pe : 0 < 1 + ε := by linarith
  set q := (-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar))
  have hq_pos : 0 < q := div_pos (by linarith)
    (by linarith [Real.sqrt_nonneg (Ug ^ 2 - 2 * Lg * gStar)])
  have hfeas1 : ncDelta1FeasBound Lg ε Uf Ug lg ug gStar lamStar d n =
      (Real.sqrt lamStar * lg * (1 - ε)) / (3 * Uf * Ug * Lg * (1 + ε) ^ 2) *
        ((n : ℝ) / Real.sqrt (d : ℝ)) := by
    rw [ncDelta1FeasBound_def, min_eq_left_iff]
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have hL_sq : ((Real.sqrt lamStar * lg * (1 - ε)) / (3 * Uf * Ug * Lg * (1 + ε) ^ 2) *
          ((n : ℝ) / Real.sqrt (d : ℝ))) ^ 2 =
        (2 * lamStar * lg ^ 2 * (1 - ε) ^ 2 * (n : ℝ) ^ 2) /
          (2 * (3 * Uf * Ug * Lg * (1 + ε) ^ 2) ^ 2 * (d : ℝ)) := by
      simp only [mul_pow, div_pow, Real.sq_sqrt hlam_pos.le, Real.sq_sqrt hd_real.le]
      field_simp [hUf_pos.ne', hUg_pos.ne', hLg.ne', h1pe.ne', hd_real.ne']
    have hR_sq : ((1 / Uf) * Real.sqrt ((n : ℝ) ^ 3 / (2 * (d : ℝ) * (1 + ε) ^ 2)) * q) ^ 2 =
        ((n : ℝ) ^ 3 * (9 * Ug ^ 2 * Lg ^ 2 * (1 + ε) ^ 2 * q ^ 2)) /
          (2 * (3 * Uf * Ug * Lg * (1 + ε) ^ 2) ^ 2 * (d : ℝ)) := by
      have harg : 0 ≤ (n : ℝ) ^ 3 / (2 * (d : ℝ) * (1 + ε) ^ 2) := by positivity
      rw [mul_pow, mul_pow, Real.sq_sqrt harg]
      field_simp [hUf_pos.ne', hUg_pos.ne', hLg.ne', h1pe.ne', hd_real.ne']; ring
    rw [hL_sq, hR_sq]
    have hmul := (div_le_iff₀ (by positivity)).mp hn₁
    have hscaled : 2 * lamStar * lg ^ 2 * (1 - ε) ^ 2 * (n : ℝ) ^ 2 ≤
        (n : ℝ) ^ 3 * (9 * Ug ^ 2 * Lg ^ 2 * (1 + ε) ^ 2 * q ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hmul (sq_nonneg (n : ℝ))
      linarith [show (n : ℝ) * (9 * Ug ^ 2 * Lg ^ 2 * (1 + ε) ^ 2 * q ^ 2) * (n : ℝ) ^ 2 =
        (n : ℝ) ^ 3 * (9 * Ug ^ 2 * Lg ^ 2 * (1 + ε) ^ 2 * q ^ 2) by ring]
    exact div_le_div_of_nonneg_right hscaled (by positivity)
  have hfeas2 : ncDelta2FeasBound Lg ε ε₂ Uf Ug ug gStar lamStar d n =
      min ((2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg * (d : ℝ)))
        ((1 / (Uf * Lg)) *
          Real.sqrt (lamStar ^ 3 * (1 - ε) ^ 3 / ((d : ℝ) ^ 3 * (1 + ε) ^ 3))) := by
    rw [ncDelta2FeasBound_def]
    congr 1
    rw [min_eq_left_iff]
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have hL_sq : ((1 / (Uf * Lg)) *
          Real.sqrt (lamStar ^ 3 * (1 - ε) ^ 3 / ((d : ℝ) ^ 3 * (1 + ε) ^ 3))) ^ 2 =
        (ε₂ ^ 2 * lamStar ^ 3 * (1 - ε) ^ 3) /
          (Uf ^ 2 * Lg ^ 2 * (d : ℝ) ^ 3 * (1 + ε) ^ 3 * ε₂ ^ 2) := by
      have harg : 0 ≤ lamStar ^ 3 * (1 - ε) ^ 3 / ((d : ℝ) ^ 3 * (1 + ε) ^ 3) := by positivity
      rw [mul_pow, Real.sq_sqrt harg]
      field_simp [hUf_pos.ne', hLg.ne', hd_real.ne', h1pe.ne', hε₂.ne']
    have hR_sq : (Real.sqrt ((1 - ε) * lamStar / (1 + ε)) *
          (Real.sqrt (n : ℝ) / ((d : ℝ) * ε₂)) * q) ^ 2 =
        ((n : ℝ) * (Uf ^ 2 * Lg ^ 2 * (d : ℝ) * (1 + ε) ^ 2 * q ^ 2 * ((1 - ε) * lamStar))) /
          (Uf ^ 2 * Lg ^ 2 * (d : ℝ) ^ 3 * (1 + ε) ^ 3 * ε₂ ^ 2) := by
      have harg : 0 ≤ (1 - ε) * lamStar / (1 + ε) := by positivity
      rw [mul_pow, mul_pow, Real.sq_sqrt harg, div_pow, Real.sq_sqrt hn_real.le]
      field_simp [hUf_pos.ne', hLg.ne', hd_real.ne', h1pe.ne', hε₂.ne']
    rw [hL_sq, hR_sq]
    have hmul := (div_le_iff₀ (by positivity)).mp hn₂
    have hscaled : ε₂ ^ 2 * lamStar ^ 3 * (1 - ε) ^ 3 ≤
        (n : ℝ) * (Uf ^ 2 * Lg ^ 2 * (d : ℝ) * (1 + ε) ^ 2 * q ^ 2 * ((1 - ε) * lamStar)) := by
      have h := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (1 - ε) * lamStar)
      linarith [show ε₂ ^ 2 * lamStar ^ 2 * (1 - ε) ^ 2 * ((1 - ε) * lamStar) =
        ε₂ ^ 2 * lamStar ^ 3 * (1 - ε) ^ 3 by ring]
    exact div_le_div_of_nonneg_right hscaled (by positivity)
  rw [ncDelta_def, ncDelta1Step_def, ncDelta2Step_def, hfeas1, hfeas2]

/-- **Compactness corollary for backtracking RSG-NC**: under compactness of `levelSet f g x₀` and
`HasNonzeroBoundaryExtrema f g x₀ ε₀` (Assumptions 1–4), uniform gradient and boundary constants
`Uf, Ug, lg, ug, gStar` exist automatically and satisfy the backtracking convergence guarantee of
`theorem_global_convergence_nc_backtrack`. -/
theorem theorem_global_convergence_nc_of_compact (hd : 1 ≤ d) (hn : 1 ≤ n)
    {L Lg ε₀ ε ε₁ ε₂ lamStar fStar h β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (hLg : 0 < Lg) (hε₀ : 0 < ε₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam_pos : 0 < lamStar)
    (hh0 : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hh_cap : h ≤ min ((n : ℝ) / (3 * L * (1 + ε)))
      (((1 - ε) * lamStar) / (2 * (1 + ε) * L * (d : ℝ))))
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hx₀ : x₀ ∈ feasibleSet g) (hfStar : ∀ x ∈ feasibleSet g, fStar ≤ f x)
    (hcomp : IsCompact (levelSet f g x₀))
    (hbdy : HasNonzeroBoundaryExtrema f g x₀ ε₀)
    (hlicq : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g ε₀ d x)
    (hlam : ∀ x ∈ levelSet f g x₀, ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue) :
    ∃ Uf Ug lg ug gStar : ℝ, 0 < Uf ∧ 0 < Ug ∧ 0 < lg ∧ ug < 0 ∧ gStar ≤ ug ∧
      let δ_bt := ncDeltaBacktrack Lg ε ε₁ ε₂ Uf Ug lg ug gStar lamStar h β d n
      let K_bt := Nat.ceil ((f x₀ - fStar) / δ_bt)
      let δ₁ := Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁
      0 < δ_bt ∧ 1 - ((K_bt + 1 : ℕ) : ℝ) * ncSingleStepFailProb d n m ε ≤
        (Measure.pi fun _ : Fin (K_bt + 1) ↦ stdGaussianMatrix d n).real
          (ncFirstStopKKTEvent f g (ncStepBacktrack f g h β ε₀ δ₁ ε₂) x₀ ε₀ δ₁ ε₁ ε₂
            (lcComplementarityBound ε₀ ε Uf Ug lamStar) K_bt) :=
  let ⟨Uf, hUf_pos, hUf⟩ := exists_grad_bound_of_compact_levelSet hf hcomp
  let ⟨Ug, hUg_pos, hUg⟩ := exists_constraint_grad_bound_of_compact_levelSet hg hcomp
  let ⟨lg, ug, gStar, hlg_pos, hug_neg, hgStar, hlg, hug, _⟩ :=
    exists_boundary_constants hg hcomp hbdy
  ⟨Uf, Ug, lg, ug, gStar, hUf_pos, hUg_pos, hlg_pos, hug_neg, hgStar,
    theorem_global_convergence_nc_backtrack hd hn hL hLg hε₀ hε0 hε1 hε₁ hε₂ hUf_pos hUg_pos
      hlg_pos hug_neg hgStar hlam_pos hh0 hβ0 hβ1 hh_cap hf hg hx₀ hfStar hUf hUg hlg hug
      hlicq hlam⟩

/-- **Convex-constraint corollary for backtracking RSG-NC**: combining compactness of
`levelSet f g x₀`, convex `L_g`-smooth constraints, and a strictly feasible interior point
(`HasInteriorPoint g`) discharges `HasNonzeroBoundaryExtrema` via Lemma 2 and yields the full
backtracking global convergence guarantee. -/
theorem theorem_global_convergence_nc_of_convex (hd : 1 ≤ d) (hn : 1 ≤ n)
    {L Lg ε₀ ε ε₁ ε₂ lamStar fStar h β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (hLg : 0 < Lg) (hε₀ : 0 < ε₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hlam_pos : 0 < lamStar)
    (hh0 : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hh_cap : h ≤ min ((n : ℝ) / (3 * L * (1 + ε)))
      (((1 - ε) * lamStar) / (2 * (1 + ε) * L * (d : ℝ))))
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hconv : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (hint : HasInteriorPoint g)
    (hx₀ : x₀ ∈ feasibleSet g) (hfStar : ∀ x ∈ feasibleSet g, fStar ≤ f x)
    (hcomp : IsCompact (levelSet f g x₀))
    (hlicq : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g ε₀ d x)
    (hlam : ∀ x ∈ levelSet f g x₀, ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue) :
    ∃ Uf Ug lg ug gStar : ℝ, 0 < Uf ∧ 0 < Ug ∧ 0 < lg ∧ ug < 0 ∧ gStar ≤ ug ∧
      let δ_bt := ncDeltaBacktrack Lg ε ε₁ ε₂ Uf Ug lg ug gStar lamStar h β d n
      let K_bt := Nat.ceil ((f x₀ - fStar) / δ_bt)
      let δ₁ := Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁
      0 < δ_bt ∧ 1 - ((K_bt + 1 : ℕ) : ℝ) * ncSingleStepFailProb d n m ε ≤
        (Measure.pi fun _ : Fin (K_bt + 1) ↦ stdGaussianMatrix d n).real
          (ncFirstStopKKTEvent f g (ncStepBacktrack f g h β ε₀ δ₁ ε₂) x₀ ε₀ δ₁ ε₁ ε₂
            (lcComplementarityBound ε₀ ε Uf Ug lamStar) K_bt) :=
  theorem_global_convergence_nc_of_compact hd hn hL hLg hε₀ hε0 hε1 hε₁ hε₂ hlam_pos hh0 hβ0 hβ1
    hh_cap hf hg hx₀ hfStar hcomp (lemma_upper_bound_out_boundary hg hconv hint hε₀) hlicq hlam

end NonlinearConvergenceTheorem

end Papers.arxiv_2307_03335
