module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meiyu Zhong, Ravi Tandon, "Learning Fair
   Classifiers via Min-Max F-divergence Regularization", arXiv:2306.16552 (v1),
   https://arxiv.org/abs/2306.16552v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16552.VariationalFormulation

/-!
# Min-Max $F$-Divergence Regularized Fair Training and Estimators

This module formalizes the regularized fair classification problem **OPT**, empirical variational
min-max formulation **MIN-MAX-OPT**, alternating optimization Algorithm 1 ( and
Figure 1 ), and the implementation components from Section III and Appendix A
(`main.tex:371–449`) of Meiyu Zhong and Ravi Tandon,
*Learning Fair Classifiers via Min-Max F-divergence Regularization* (`arXiv:2306.16552v1`):

1. **Regularized fair training objective OPT (Equation (4), )**: we define
   `fairRegObj` ($\frac{1}{N} \sum_{n=1}^N L_w(\hat{y}_n; y_n) +
   \lambda \sum_{i \ne j} D_f^{(w)}(\pi_i \parallel \pi_j)$), specialize it directly to the
   group-conditional distributions `condPredMeasure` (DP) and `condLabelPredMeasure` (EO)
   (`fairRegObjDP`, `fairRegObjEO`), and establish reduction at $\lambda = 0$
   (`fairRegObj_zero_lam`) and loss lower bounds (`empLoss_le_fairRegObj`).
2. **Empirical variational estimator and MIN-MAX-OPT (Equations (7)–(8), Algorithm 1, Figure 1)**:
   we define the $M$-sample variational estimator `empVarDivEst`, prove algebraic
   equivalence with the single-sum form (`empVarDivEst_eq_sum_sub`) and unbiased expectation under
   i.i.d. group sampling (`integral_prod_sub_fenchelConjNonneg_eq_varDivObj`,
   `integral_empVarDivEst_eq_varDivObj`), define `minMaxSurrogateObj` and `popMinMaxObj`, prove
   `popMinMaxObj_le_fairRegObj`, and establish step monotonicity and saddle sandwich bounds for
   Algorithm 1 (`minMaxSurrogateObj_le_of_step1`, `minMaxSurrogateObj_step2_le_of_le`).
3. **Activation functions (Appendix A-B) and alternative estimators CON & DRE (Appendix A-C)**:
   we define `selu` (and the paper's constants `seluScale = 1.0507`, `seluAlpha = 1.6732`) and
   `sigmoid`, proving continuity, strict monotonicity, and `(0, 1)` range bounds; we define the
   conventional binary plug-in estimator `conDivEst` (Equation (9)) and density-ratio estimator
   `dreDivEst` (Equation (10)), proving nonnegativity (`conDivEst_nonneg`), exact Bernoulli
   equivalence (`conDivEst_eq_fDiv_bernoulliMeasure`), and unbiased Radon–Nikodym expectation
   (`integral_rnDeriv_eq_toReal_fDiv`, `integral_dreDivEst_eq_toReal_fDiv`).

## Main declarations

* `Papers.arxiv_2306_16552.fairRegObj`, `Papers.arxiv_2306_16552.fairRegObjDP`,
  `Papers.arxiv_2306_16552.fairRegObjEO`, `Papers.arxiv_2306_16552.fairRegObj_zero_lam`,
  `Papers.arxiv_2306_16552.empLoss_le_fairRegObj`
* `Papers.arxiv_2306_16552.empVarDivEst`, `Papers.arxiv_2306_16552.empVarDivEst_eq_sum_sub`,
  `Papers.arxiv_2306_16552.integral_prod_sub_fenchelConjNonneg_eq_varDivObj`,
  `Papers.arxiv_2306_16552.integral_empVarDivEst_eq_varDivObj`
* `Papers.arxiv_2306_16552.minMaxSurrogateObj`, `Papers.arxiv_2306_16552.popMinMaxObj`,
  `Papers.arxiv_2306_16552.popMinMaxObj_le_fairRegObj`,
  `Papers.arxiv_2306_16552.minMaxSurrogateObj_le_of_step1`,
  `Papers.arxiv_2306_16552.minMaxSurrogateObj_step2_le_of_le`
* `Papers.arxiv_2306_16552.selu`, `Papers.arxiv_2306_16552.continuous_selu`,
  `Papers.arxiv_2306_16552.strictMono_selu`, `Papers.arxiv_2306_16552.sigmoid`,
  `Papers.arxiv_2306_16552.continuous_sigmoid`, `Papers.arxiv_2306_16552.strictMono_sigmoid`
* `Papers.arxiv_2306_16552.conDivEst`, `Papers.arxiv_2306_16552.conDivEst_nonneg`,
  `Papers.arxiv_2306_16552.conDivEst_eq_fDiv_bernoulliMeasure`
* `Papers.arxiv_2306_16552.dreDivEst`,
  `Papers.arxiv_2306_16552.integral_rnDeriv_eq_toReal_fDiv`,
  `Papers.arxiv_2306_16552.integral_dreDivEst_eq_toReal_fDiv`

## Source correspondence

* `main.tex`:
  - Section III (, lines 147–215): Equation (4) (,
    line 151), Equation (7) (, line 173), **MIN-MAX-OPT** (lines 177–178),
    Algorithm 1 (, lines 183–215), and Figure 1 (,
    lines 122–127).
  - Appendix A-B (line 381): `selu` and `sigmoid`.
  - Appendix A-C (lines 433–449): Equation (9) (**CON**, line 439) and Equation (10) (**DRE**,
    line 446).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16552

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Regularized Fair Training Objective OPT & Empirical Variational Estimator -/

section MinMaxFairTraining

/-- Empirical $M$-sample variational $F$-divergence estimator
$\hat{D}_f^{(w,\theta)}(\pi_i, \pi_j) = \frac{1}{M} (\sum_{m=1}^M T(x_i^{(m)}) -
\sum_{m=1}^M f^*(T(x_j^{(m)})))$ (Equation (7)  and lines 177–178). -/
@[nolint defsWithUnderscore]
noncomputable def empVarDivEst {α ι_M : Type*} [Fintype ι_M]
    (f : ℝ → ℝ) (T : α → ℝ) (x_i x_j : ι_M → α) : ℝ :=
  ((∑ m : ι_M, T (x_i m)) - (∑ m : ι_M, fenchelConjNonneg f (T (x_j m)))) /
    (Fintype.card ι_M : ℝ)

/-- Definitional unfolding of `empVarDivEst`. -/
theorem empVarDivEst_def {α ι_M : Type*} [Fintype ι_M]
    (f : ℝ → ℝ) (T : α → ℝ) (x_i x_j : ι_M → α) :
    empVarDivEst f T x_i x_j =
      ((∑ m : ι_M, T (x_i m)) - (∑ m : ι_M, fenchelConjNonneg f (T (x_j m)))) /
        (Fintype.card ι_M : ℝ) := by rfl

/-- Algebraic equivalence between the difference-of-sums form (Equation (7), `main.tex:173`) and
the single-sum form (`main.tex:178`) of the empirical variational estimator. -/
theorem empVarDivEst_eq_sum_sub {α ι_M : Type*} [Fintype ι_M]
    (f : ℝ → ℝ) (T : α → ℝ) (x_i x_j : ι_M → α) :
    empVarDivEst f T x_i x_j =
      (1 / (Fintype.card ι_M : ℝ)) *
        ∑ m : ι_M, (T (x_i m) - fenchelConjNonneg f (T (x_j m))) := by
  rw [empVarDivEst_def, Finset.sum_sub_distrib, div_eq_inv_mul, one_div]

/-- **Product-measure expectation bridge for a sample pair**: when `(x_i, x_j) ~ P × Q` for
probability measures `P` and `Q`, the expectation of `T x_i - fenchelConjNonneg f (T x_j)` equals
`varDivObj f P Q T`. -/
theorem integral_prod_sub_fenchelConjNonneg_eq_varDivObj
    {α : Type*} [MeasurableSpace α] (f : ℝ → ℝ) (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : α → ℝ}
    (hTP : Integrable T P) (hTQ : Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q) :
    ∫ z : α × α, (T z.1 - fenchelConjNonneg f (T z.2)) ∂(P.prod Q) = varDivObj f P Q T := by
  have hfst : Measure.map Prod.fst (P.prod Q) = P := Measure.fst_prod
  have hsnd : Measure.map Prod.snd (P.prod Q) = Q := Measure.snd_prod
  have hTP' : Integrable T (Measure.map Prod.fst (P.prod Q)) := by rwa [hfst]
  have hTQ' : Integrable (fun x ↦ fenchelConjNonneg f (T x))
      (Measure.map Prod.snd (P.prod Q)) := by rwa [hsnd]
  have h1 : Integrable (fun z : α × α ↦ T z.1) (P.prod Q) :=
    hTP'.comp_aemeasurable measurable_fst.aemeasurable
  have h2 : Integrable (fun z : α × α ↦ fenchelConjNonneg f (T z.2)) (P.prod Q) :=
    hTQ'.comp_aemeasurable measurable_snd.aemeasurable
  rw [integral_sub h1 h2, varDivObj_def]
  have hi1 : ∫ z : α × α, T z.1 ∂(P.prod Q) = ∫ x, T x ∂P := by
    have h := (integral_map measurable_fst.aemeasurable hTP'.aestronglyMeasurable).symm
    rwa [hfst] at h
  have hi2 : ∫ z : α × α, fenchelConjNonneg f (T z.2) ∂(P.prod Q) =
      ∫ x, fenchelConjNonneg f (T x) ∂Q := by
    have h := (integral_map measurable_snd.aemeasurable hTQ'.aestronglyMeasurable).symm
    rwa [hsnd] at h
  rw [hi1, hi2]

/-- **Unbiased sample-mean expectation bridge for `empVarDivEst`**: on any probability space
`(Ω, μ)`, if `X_i m` has marginal law `P` and `X_j m` has marginal law `Q` for each sample index
`m : ι_M` (`[Nonempty ι_M]`), then the expectation of `empVarDivEst` equals `varDivObj f P Q T`. -/
theorem integral_empVarDivEst_eq_varDivObj
    {Ω α ι_M : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι_M] [Nonempty ι_M]
    {μ : Measure Ω} (f : ℝ → ℝ) (P Q : Measure α) {T : α → ℝ}
    (hTP : Integrable T P) (hTQ : Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q)
    {X_i X_j : ι_M → Ω → α}
    (hXi_meas : ∀ m, AEMeasurable (X_i m) μ) (hXj_meas : ∀ m, AEMeasurable (X_j m) μ)
    (hXi_map : ∀ m, Measure.map (X_i m) μ = P) (hXj_map : ∀ m, Measure.map (X_j m) μ = Q) :
    ∫ ω, empVarDivEst f T (fun m ↦ X_i m ω) (fun m ↦ X_j m ω) ∂μ = varDivObj f P Q T := by
  have hTi_int : ∀ m, Integrable (fun ω ↦ T (X_i m ω)) μ := fun m ↦ by
    have h : Integrable T (Measure.map (X_i m) μ) := by rwa [hXi_map m]
    exact h.comp_aemeasurable (hXi_meas m)
  have hTj_int : ∀ m, Integrable (fun ω ↦ fenchelConjNonneg f (T (X_j m ω))) μ := fun m ↦ by
    have h : Integrable (fun x ↦ fenchelConjNonneg f (T x)) (Measure.map (X_j m) μ) := by
      rwa [hXj_map m]
    exact h.comp_aemeasurable (hXj_meas m)
  have hTi_eq : ∀ m, ∫ ω, T (X_i m ω) ∂μ = ∫ x, T x ∂P := fun m ↦ by
    have h : Integrable T (Measure.map (X_i m) μ) := by rwa [hXi_map m]
    have hm := (integral_map (hXi_meas m) h.aestronglyMeasurable).symm
    rwa [hXi_map m] at hm
  have hTj_eq : ∀ m, ∫ ω, fenchelConjNonneg f (T (X_j m ω)) ∂μ =
      ∫ x, fenchelConjNonneg f (T x) ∂Q := fun m ↦ by
    have h : Integrable (fun x ↦ fenchelConjNonneg f (T x)) (Measure.map (X_j m) μ) := by
      rwa [hXj_map m]
    have hm := (integral_map (hXj_meas m) h.aestronglyMeasurable).symm
    rwa [hXj_map m] at hm
  simp_rw [empVarDivEst_eq_sum_sub]
  rw [integral_const_mul,
    integral_finsetSum (f := fun m a ↦ T (X_i m a) - fenchelConjNonneg f (T (X_j m a))) _
      (fun m _ ↦ (hTi_int m).sub (hTj_int m))]
  have hsub_eq : ∀ m, ∫ ω, (T (X_i m ω) - fenchelConjNonneg f (T (X_j m ω))) ∂μ =
      (∫ x, T x ∂P) - ∫ x, fenchelConjNonneg f (T x) ∂Q := fun m ↦ by
    rw [integral_sub (hTi_int m) (hTj_int m), hTi_eq m, hTj_eq m]
  simp_rw [hsub_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card ι_M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [varDivObj_def]
  field_simp [hcard]

/-- Regularized fair training objective **OPT** (Equation (4), ,
`main.tex:151`):
$\frac{1}{N} \sum_{n=1}^N L_w(\hat{y}_n; y_n) +
\lambda \sum_{i \ne j} D_f^{(w)}(\pi_i \parallel \pi_j)$. -/
@[nolint defsWithUnderscore]
noncomputable def fairRegObj {α W G : Type*} [MeasurableSpace α] [Fintype G]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (law : W → G → Measure α) (lam : ℝ) (w : W) : ℝ :=
  empLoss w + lam * ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
    (fDiv f (law w i) (law w j)).toReal

/-- Definitional unfolding of `fairRegObj`. -/
theorem fairRegObj_def {α W G : Type*} [MeasurableSpace α] [Fintype G]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (law : W → G → Measure α) (lam : ℝ) (w : W) :
    fairRegObj f empLoss law lam w =
      empLoss w + lam * ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
        (fDiv f (law w i) (law w j)).toReal := by rfl

/-- Regularized fair training objective **OPT** instantiated on the Demographic Parity
group-conditional prediction distributions $\pi_i \sim \pi(\hat{Y} \mid Z = i)$
(`condPredMeasure`, Figure 1 and `main.tex:171`). -/
@[nolint defsWithUnderscore]
noncomputable def fairRegObjDP {Ω α W G : Type*} [MeasurableSpace Ω] [Fintype G]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (μ : Measure Ω) (X : Ω → α) (Z : Ω → G)
    (c : W → α → ℝ) (hc : ∀ w, IsProbClassifier (c w)) (lam : ℝ) (w : W) : ℝ :=
  fairRegObj f empLoss (fun w' i ↦ condPredMeasure μ X Z (hc w') i) lam w

/-- Definitional unfolding of `fairRegObjDP`. -/
theorem fairRegObjDP_def {Ω α W G : Type*} [MeasurableSpace Ω] [Fintype G]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (μ : Measure Ω) (X : Ω → α) (Z : Ω → G)
    (c : W → α → ℝ) (hc : ∀ w, IsProbClassifier (c w)) (lam : ℝ) (w : W) :
    fairRegObjDP f empLoss μ X Z c hc lam w =
      fairRegObj f empLoss (fun w' i ↦ condPredMeasure μ X Z (hc w') i) lam w := by rfl

/-- Regularized fair training objective **OPT** instantiated on the Equalized Odds
group-and-label-conditional prediction distributions $\pi_i \sim \pi(\hat{Y} \mid Z = i, Y = 1)$
(`condLabelPredMeasure`, Figure 1 and `main.tex:171`). -/
@[nolint defsWithUnderscore]
noncomputable def fairRegObjEO {Ω α W G : Type*} [MeasurableSpace Ω] [Fintype G]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : W → α → ℝ) (hc : ∀ w, IsProbClassifier (c w)) (lam : ℝ) (w : W) : ℝ :=
  fairRegObj f empLoss (fun w' i ↦ condLabelPredMeasure μ X Y Z (hc w') i true) lam w

/-- Definitional unfolding of `fairRegObjEO`. -/
theorem fairRegObjEO_def {Ω α W G : Type*} [MeasurableSpace Ω] [Fintype G]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (μ : Measure Ω) (X : Ω → α) (Y : Ω → Bool) (Z : Ω → G)
    (c : W → α → ℝ) (hc : ∀ w, IsProbClassifier (c w)) (lam : ℝ) (w : W) :
    fairRegObjEO f empLoss μ X Y Z c hc lam w =
      fairRegObj f empLoss (fun w' i ↦ condLabelPredMeasure μ X Y Z (hc w') i true) lam w := by rfl

/-- At `λ = 0` (unconstrained training), `fairRegObj` reduces to the classification loss
`empLoss w`. -/
@[simp, grind =]
theorem fairRegObj_zero_lam {α W G : Type*} [MeasurableSpace α] [Fintype G]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (law : W → G → Measure α) (w : W) :
    fairRegObj f empLoss law 0 w = empLoss w := by
  simp [fairRegObj_def]

/-- For `λ ≥ 0`, the $F$-divergence regularized objective `fairRegObj` upper-bounds the
unconstrained empirical loss `empLoss w`. -/
theorem empLoss_le_fairRegObj {α W G : Type*} [MeasurableSpace α] [Fintype G]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (law : W → G → Measure α) {lam : ℝ} (hlam : 0 ≤ lam) (w : W) :
    empLoss w ≤ fairRegObj f empLoss law lam w := by
  rw [fairRegObj_def, le_add_iff_nonneg_right]
  exact mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- Empirical min-max variational surrogate objective **MIN-MAX-OPT** (`main.tex:177–178`):
$\frac{1}{N} \sum_{n=1}^N \mathcal{L}_w(\hat{y}_n; y_n) +
\lambda \sum_{i \ne j} \hat{D}_f^{(w, \theta_{i,j})}(\pi_i, \pi_j)$. -/
@[nolint defsWithUnderscore]
noncomputable def minMaxSurrogateObj {α W G Θ ι_M : Type*} [Fintype G] [Fintype ι_M]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (T : Θ → α → ℝ) (samples : W → G → ι_M → α)
    (lam : ℝ) (w : W) (θ : G → G → Θ) : ℝ :=
  empLoss w + lam * ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
    empVarDivEst f (T (θ i j)) (samples w i) (samples w j)

/-- Definitional unfolding of `minMaxSurrogateObj`. -/
theorem minMaxSurrogateObj_def {α W G Θ ι_M : Type*} [Fintype G] [Fintype ι_M]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (T : Θ → α → ℝ) (samples : W → G → ι_M → α)
    (lam : ℝ) (w : W) (θ : G → G → Θ) :
    minMaxSurrogateObj f empLoss T samples lam w θ =
      empLoss w + lam * ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
        empVarDivEst f (T (θ i j)) (samples w i) (samples w j) := by rfl

/-- At `λ = 0`, `minMaxSurrogateObj` reduces to the unconstrained classification loss
`empLoss w`. -/
@[simp, grind =]
theorem minMaxSurrogateObj_zero_lam {α W G Θ ι_M : Type*} [Fintype G] [Fintype ι_M]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (T : Θ → α → ℝ) (samples : W → G → ι_M → α)
    (w : W) (θ : G → G → Θ) :
    minMaxSurrogateObj f empLoss T samples 0 w θ = empLoss w := by
  simp [minMaxSurrogateObj_def]

/-- Population min-max variational objective replacing each pairwise $F$-divergence in **OPT** by
its parametric variational lower-bound objective `varDivObj f (π w i) (π w j) (T (θ i j))`. -/
@[nolint defsWithUnderscore]
noncomputable def popMinMaxObj {α W G Θ : Type*} [MeasurableSpace α] [Fintype G]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (law : W → G → Measure α) (T : Θ → α → ℝ)
    (lam : ℝ) (w : W) (θ : G → G → Θ) : ℝ :=
  empLoss w + lam * ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
    varDivObj f (law w i) (law w j) (T (θ i j))

/-- Definitional unfolding of `popMinMaxObj`. -/
theorem popMinMaxObj_def {α W G Θ : Type*} [MeasurableSpace α] [Fintype G]
    (f : ℝ → ℝ) (empLoss : W → ℝ) (law : W → G → Measure α) (T : Θ → α → ℝ)
    (lam : ℝ) (w : W) (θ : G → G → Θ) :
    popMinMaxObj f empLoss law T lam w θ =
      empLoss w + lam * ∑ i : G, ∑ j ∈ @Finset.filter G (· ≠ i) (Classical.decPred _) Finset.univ,
        varDivObj f (law w i) (law w j) (T (θ i j)) := by rfl

/-- **Population variational lower bound on OPT**: for `λ ≥ 0`, whenever each pairwise variational
objective `varDivObj f (π w i) (π w j) (T (θ i j))` is bounded above by
`(fDiv f (π w i) (π w j)).toReal` (as guaranteed by `varDivObj_le_toReal_fDiv`), the population
min-max objective is a lower bound on `fairRegObj`. -/
theorem popMinMaxObj_le_fairRegObj {α W G Θ : Type*} [MeasurableSpace α] [Fintype G]
    {f : ℝ → ℝ} (empLoss : W → ℝ) (law : W → G → Measure α) (T : Θ → α → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (w : W) (θ : G → G → Θ)
    (hvar : ∀ i j : G, j ≠ i →
      varDivObj f (law w i) (law w j) (T (θ i j)) ≤ (fDiv f (law w i) (law w j)).toReal) :
    popMinMaxObj f empLoss law T lam w θ ≤ fairRegObj f empLoss law lam w := by
  rw [popMinMaxObj_def, fairRegObj_def]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hlam) _
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hij : j ≠ i := (@Finset.mem_filter G (· ≠ i) (Classical.decPred _) Finset.univ j).mp hj |>.2
  exact hvar i j hij

/-- **Algorithm 1, Step 1 (Divergence estimator maximization for fixed classifier `w_t`,
`main.tex:193–199` and Figure 1 )**: for `λ ≥ 0`, updating the estimator
parameters `θ = {θ_{i,j}}_{i ≠ j}` to `θ'` so as to increase `empVarDivEst` for each pair `(i, j)`
with `j ≠ i` monotonically increases `minMaxSurrogateObj`. -/
theorem minMaxSurrogateObj_le_of_step1 {α W G Θ ι_M : Type*} [Fintype G] [Fintype ι_M]
    {f : ℝ → ℝ} (empLoss : W → ℝ) (T : Θ → α → ℝ) (samples : W → G → ι_M → α)
    {lam : ℝ} (hlam : 0 ≤ lam) (w : W) {θ θ' : G → G → Θ}
    (hstep1 : ∀ i j : G, j ≠ i →
      empVarDivEst f (T (θ i j)) (samples w i) (samples w j) ≤
        empVarDivEst f (T (θ' i j)) (samples w i) (samples w j)) :
    minMaxSurrogateObj f empLoss T samples lam w θ ≤
      minMaxSurrogateObj f empLoss T samples lam w θ' := by
  rw [minMaxSurrogateObj_def, minMaxSurrogateObj_def]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hlam) _
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hij : j ≠ i := (@Finset.mem_filter G (· ≠ i) (Classical.decPred _) Finset.univ j).mp hj |>.2
  exact hstep1 i j hij

/-- **Algorithm 1, Step 2 (Classifier minimization for fixed divergence estimator `θ_t`,
`main.tex:201–209` and Figure 1 )**: updating `w_{t+1}` to decrease the
regularized empirical loss against `θ_t` yields the alternating saddle sandwich
`minMaxSurrogateObj ... w_t θ_t ≤ minMaxSurrogateObj ... w_t θ_{t+1}` and
`minMaxSurrogateObj ... w_{t+1} θ_{t+1} ≤ minMaxSurrogateObj ... w_t θ_{t+1}`. -/
theorem minMaxSurrogateObj_step2_le_of_le {α W G Θ ι_M : Type*} [Fintype G] [Fintype ι_M]
    {f : ℝ → ℝ} (empLoss : W → ℝ) (T : Θ → α → ℝ) (samples : W → G → ι_M → α)
    {lam : ℝ} (hlam : 0 ≤ lam) {w w' : W} {θ θ' : G → G → Θ}
    (hstep1 : ∀ i j : G, j ≠ i →
      empVarDivEst f (T (θ i j)) (samples w i) (samples w j) ≤
        empVarDivEst f (T (θ' i j)) (samples w i) (samples w j))
    (hstep2 : minMaxSurrogateObj f empLoss T samples lam w' θ' ≤
      minMaxSurrogateObj f empLoss T samples lam w θ') :
    minMaxSurrogateObj f empLoss T samples lam w θ ≤
      minMaxSurrogateObj f empLoss T samples lam w θ' ∧
    minMaxSurrogateObj f empLoss T samples lam w' θ' ≤
      minMaxSurrogateObj f empLoss T samples lam w θ' :=
  ⟨minMaxSurrogateObj_le_of_step1 empLoss T samples hlam w hstep1, hstep2⟩

end MinMaxFairTraining

/-! ### 2. Appendix A-B: SeLU and Sigmoid Activation Functions (`main.tex:381`) -/

section Activations

/-- Scaled Exponential Linear Unit (SeLU) activation function
$\mathrm{SeLU}(x) = \text{scale} \times \max(0, x) + \min(0, \alpha (e^x - 1))$
(`main.tex:381`). -/
@[nolint defsWithUnderscore]
noncomputable def selu (scale α x : ℝ) : ℝ :=
  scale * max 0 x + min 0 (α * (Real.exp x - 1))

/-- Definitional unfolding of `selu`. -/
theorem selu_def (scale α x : ℝ) :
    selu scale α x = scale * max 0 x + min 0 (α * (Real.exp x - 1)) := by rfl

/-- `selu` vanishes at `0`. -/
@[simp, grind =]
theorem selu_zero (scale α : ℝ) : selu scale α 0 = 0 := by
  simp [selu_def]

/-- For `x ≥ 0` and `α ≥ 0`, `selu scale α x = scale * x`. -/
theorem selu_of_nonneg {scale α x : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) :
    selu scale α x = scale * x := by
  have hexp : 0 ≤ α * (Real.exp x - 1) :=
    mul_nonneg hα (sub_nonneg.mpr (Real.one_le_exp hx))
  rw [selu_def, max_eq_right hx, min_eq_left hexp, add_zero]

/-- For `x < 0` and `α ≥ 0`, `selu scale α x = α * (Real.exp x - 1)`. -/
theorem selu_of_neg {scale α x : ℝ} (hα : 0 ≤ α) (hx : x < 0) :
    selu scale α x = α * (Real.exp x - 1) := by
  have hexp : α * (Real.exp x - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hα (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx.le))
  rw [selu_def, max_eq_left hx.le, mul_zero, zero_add, min_eq_right hexp]

/-- `selu scale α` is continuous on `ℝ` for all `scale, α : ℝ`. -/
@[fun_prop]
theorem continuous_selu (scale α : ℝ) : Continuous (selu scale α) := by
  rw [funext (selu_def scale α)]
  fun_prop

/-- For `scale > 0` and `α > 0`, `selu scale α` is strictly monotone on `ℝ`. -/
theorem strictMono_selu {scale α : ℝ} (hscale : 0 < scale) (hα : 0 < α) :
    StrictMono (selu scale α) := by
  intro x y hxy
  rcases lt_or_ge x 0 with hx_neg | hx_nn
  · rcases lt_or_ge y 0 with hy_neg | hy_nn
    · rw [selu_of_neg hα.le hx_neg, selu_of_neg hα.le hy_neg]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.mpr hxy) 1) hα
    · rw [selu_of_neg hα.le hx_neg, selu_of_nonneg hα.le hy_nn]
      have h1 : α * (Real.exp x - 1) < 0 :=
        mul_neg_of_pos_of_neg hα (sub_neg.mpr (Real.exp_lt_one_iff.mpr hx_neg))
      have h2 : 0 ≤ scale * y := mul_nonneg hscale.le hy_nn
      exact h1.trans_le h2
  · have hy_nn : 0 ≤ y := hx_nn.trans hxy.le
    rw [selu_of_nonneg hα.le hx_nn, selu_of_nonneg hα.le hy_nn]
    exact mul_lt_mul_of_pos_left hxy hscale

/-- Standard logistic sigmoid activation $\sigma(x) = (1 + e^{-x})^{-1}$ used for classifier
probability outputs and divergence estimator layers (`main.tex:343, 381, 416`). -/
@[nolint defsWithUnderscore]
noncomputable def sigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- Definitional unfolding of `sigmoid`. -/
theorem sigmoid_def (x : ℝ) : sigmoid x = (1 + Real.exp (-x))⁻¹ := by rfl

/-- `sigmoid x` is strictly positive for all `x : ℝ`. -/
theorem sigmoid_pos (x : ℝ) : 0 < sigmoid x :=
  inv_pos.mpr (by positivity)

/-- `sigmoid x` is strictly less than `1` for all `x : ℝ`. -/
theorem sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  rw [sigmoid_def, inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-x)]

/-- `sigmoid x` takes values in the open unit interval `(0, 1)`. -/
theorem sigmoid_mem_Ioo (x : ℝ) : sigmoid x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨sigmoid_pos x, sigmoid_lt_one x⟩

/-- `sigmoid` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_sigmoid : Continuous sigmoid := by
  rw [funext sigmoid_def]
  exact Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity

/-- `sigmoid` is strictly monotone on `ℝ`. -/
theorem strictMono_sigmoid : StrictMono sigmoid := by
  intro x y hxy
  rw [sigmoid_def, sigmoid_def]
  have hpos_x : (0 : ℝ) < 1 + Real.exp (-x) := by positivity
  have hpos_y : (0 : ℝ) < 1 + Real.exp (-y) := by positivity
  exact (inv_lt_inv₀ hpos_x hpos_y).mpr (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)])

/-- Composing any real-valued score `g : α → ℝ` with `sigmoid` yields a valid `IsProbClassifier`. -/
theorem isProbClassifier_comp_sigmoid {α : Type*} (g : α → ℝ) :
    IsProbClassifier (fun x ↦ sigmoid (g x)) :=
  isProbClassifier_iff.mpr fun x ↦ ⟨(sigmoid_pos (g x)).le, (sigmoid_lt_one (g x)).le⟩

end Activations

/-! ### 3. Appendix A-C: Conventional (CON) and Density Ratio Estimation (DRE) $F$-divergence
Estimators (`main.tex:433–449`) -/

section AlternativeEstimators

/-- Conventional binary plug-in $F$-divergence estimator **CON** (Equation (9), `main.tex:439`):
$\sum_{u \in \{0, 1\}} \hat{\pi}_j(u) f(\hat{\pi}_i(u) / \hat{\pi}_j(u))$. -/
@[nolint defsWithUnderscore]
noncomputable def conDivEst (f : ℝ → ℝ) (p q : Bool → ℝ) : ℝ :=
  ∑ u : Bool, q u * f (p u / q u)

/-- Definitional unfolding of `conDivEst`. -/
theorem conDivEst_def (f : ℝ → ℝ) (p q : Bool → ℝ) :
    conDivEst f p q = ∑ u : Bool, q u * f (p u / q u) := by rfl

/-- When `f 1 = 0` and `q u ≠ 0` for all `u : Bool`, the conventional estimator `conDivEst f q q`
vanishes. -/
@[simp, grind =]
theorem conDivEst_self {f : ℝ → ℝ} (hf1 : f 1 = 0) {q : Bool → ℝ} (hq : ∀ u, q u ≠ 0) :
    conDivEst f q q = 0 := by
  rw [conDivEst_def, Fintype.sum_bool, div_self (hq true), div_self (hq false), hf1]
  ring

/-- **Nonnegativity of the conventional $F$-divergence estimator CON**: for any `f` convex on
`(0, ∞)` with `f 1 = 0` and strictly positive binary probability mass functions `p, q : Bool → ℝ`
with `∑ u, p u = 1` and `∑ u, q u = 1`, one has `0 ≤ conDivEst f p q`. -/
theorem conDivEst_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {p q : Bool → ℝ} (hp : ∀ u, 0 < p u) (hq : ∀ u, 0 < q u)
    (hp1 : ∑ u : Bool, p u = 1) (hq1 : ∑ u : Bool, q u = 1) :
    0 ≤ conDivEst f p q := by
  have hpt (u : Bool) : fDivSubgrad f * (p u - q u) ≤ q u * f (p u / q u) := by
    have hsub := fDivSubgrad_spec hf hf1 (div_pos (hp u) (hq u))
    have hmul := mul_le_mul_of_nonneg_left hsub (hq u).le
    have hlin : q u * (fDivSubgrad f * (p u / q u - 1)) = fDivSubgrad f * (p u - q u) := by
      have hqu : q u ≠ 0 := (hq u).ne'
      field_simp [hqu]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun u _ ↦ hpt u
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp1, hq1, sub_self, mul_zero] at hsum
  exact hsum

/-- **Exact bridge from CON (`conDivEst`) to `InformationTheory.fDiv` on `bernoulliMeasure`**:
for interior Bernoulli parameters `p, q ∈ (0, 1)` and any convex generator `f` on `(0, ∞)` with
`f 1 = 0`, the conventional binary estimator `conDivEst` evaluated on the Bernoulli probability
mass functions equals
`(fDiv f (bernoulliMeasure true false p) (bernoulliMeasure true false q)).toReal`. -/
theorem conDivEst_eq_fDiv_bernoulliMeasure {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    conDivEst f (fun b ↦ (bernoulliMeasure true false p).real {b})
        (fun b ↦ (bernoulliMeasure true false q).real {b}) =
      (fDiv f (bernoulliMeasure true false p) (bernoulliMeasure true false q)).toReal := by
  let P : Measure Bool := bernoulliMeasure true false p
  let Q : Measure Bool := bernoulliMeasure true false q
  have hP_true : P.real {true} = (p : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
  have hP_false : P.real {false} = 1 - (p : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl
  have hQ_true : Q.real {true} = (q : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
  have hQ_false : Q.real {false} = 1 - (q : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl
  have hP_pos : ∀ b : Bool, 0 < P.real {b} := by
    rintro (_ | _)
    · rw [hP_false]; linarith
    · rw [hP_true]; exact hp0
  have hQ_pos : ∀ b : Bool, 0 < Q.real {b} := by
    rintro (_ | _)
    · rw [hQ_false]; linarith
    · rw [hQ_true]; exact hq0
  have hQ_ne : ∀ b : Bool, Q {b} ≠ 0 := fun b ↦ by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_ne_zero_iff.mpr (hQ_pos b)
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_ne
  have hrn (b : Bool) : (P.rnDeriv Q b).toReal = P.real {b} / Q.real {b} := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hQ_ne b) (measure_ne_top Q {b}),
      ENNReal.toReal_div]; rfl
  have hrn_pos (b : Bool) : 0 < (P.rnDeriv Q b).toReal := by
    rw [hrn b]; exact div_pos (hP_pos b) (hQ_pos b)
  set a := fDivSubgrad f
  have ha : ∀ b : Bool, 0 ≤ f (P.real {b} / Q.real {b}) - a * (P.real {b} / Q.real {b} - 1) :=
    fun b ↦ sub_nonneg.mpr (fDivSubgrad_spec hf hf1 (div_pos (hP_pos b) (hQ_pos b)))
  have hterm (b : Bool) :
      fDivIntegrand f (P.rnDeriv Q b).toReal * Q {b} =
        ENNReal.ofReal
          ((f (P.real {b} / Q.real {b}) - a * (P.real {b} / Q.real {b} - 1)) * Q.real {b}) := by
    rw [fDivIntegrand_def, fDivShifted_of_pos f a (hrn_pos b), hrn b,
      ← ofReal_measureReal (μ := Q) (s := {b}),
      ← ENNReal.ofReal_mul (ha b)]
  rw [fDiv_of_ac f hPQ, lintegral_fintype, Fintype.sum_bool, hterm true, hterm false,
    ← ENNReal.ofReal_add (mul_nonneg (ha true) (hQ_pos true).le)
      (mul_nonneg (ha false) (hQ_pos false).le)]
  have hsum_nn :
      0 ≤ (f (P.real {true} / Q.real {true}) - a * (P.real {true} / Q.real {true} - 1)) *
            Q.real {true} +
          (f (P.real {false} / Q.real {false}) - a * (P.real {false} / Q.real {false} - 1)) *
            Q.real {false} :=
    add_nonneg (mul_nonneg (ha true) (hQ_pos true).le) (mul_nonneg (ha false) (hQ_pos false).le)
  rw [ENNReal.toReal_ofReal hsum_nn, conDivEst_def, Fintype.sum_bool]
  have hQt : Q.real {true} ≠ 0 := (hQ_pos true).ne'
  have hQf : Q.real {false} ≠ 0 := (hQ_pos false).ne'
  have hsum_PQ : (P.real {true} + P.real {false}) - (Q.real {true} + Q.real {false}) = 0 := by
    rw [hP_true, hP_false, hQ_true, hQ_false]; ring
  have hcancel :
      (f (P.real {true} / Q.real {true}) - a * (P.real {true} / Q.real {true} - 1)) *
          Q.real {true} +
        (f (P.real {false} / Q.real {false}) - a * (P.real {false} / Q.real {false} - 1)) *
          Q.real {false} =
      Q.real {true} * f (P.real {true} / Q.real {true}) +
        Q.real {false} * f (P.real {false} / Q.real {false}) -
        a * ((P.real {true} + P.real {false}) - (Q.real {true} + Q.real {false})) := by
    field_simp [hQt, hQf]
    ring
  rw [hcancel, hsum_PQ, mul_zero, sub_zero]

/-- Density ratio estimation $F$-divergence estimator **DRE** (Equation (10), `main.tex:446`):
$\frac{1}{M} \sum_{m=1}^M f(\hat{r}(x_j^{(m)}))$. -/
@[nolint defsWithUnderscore]
noncomputable def dreDivEst {α ι_M : Type*} [Fintype ι_M]
    (f : ℝ → ℝ) (rHat : α → ℝ) (x_j : ι_M → α) : ℝ :=
  (∑ m : ι_M, f (rHat (x_j m))) / (Fintype.card ι_M : ℝ)

/-- Definitional unfolding of `dreDivEst`. -/
theorem dreDivEst_def {α ι_M : Type*} [Fintype ι_M]
    (f : ℝ → ℝ) (rHat : α → ℝ) (x_j : ι_M → α) :
    dreDivEst f rHat x_j = (∑ m : ι_M, f (rHat (x_j m))) / (Fintype.card ι_M : ℝ) := by rfl

/-- When `f 1 = 0` and the estimated density ratio is identically `1`, `dreDivEst` vanishes. -/
@[simp, grind =]
theorem dreDivEst_const_one {α ι_M : Type*} [Fintype ι_M]
    {f : ℝ → ℝ} (hf1 : f 1 = 0) (x_j : ι_M → α) :
    dreDivEst f (fun _ ↦ 1) x_j = 0 := by
  simp [dreDivEst_def, hf1]

/-- **Population DRE identity (Equation (10), `main.tex:446`)**: when $r(x) = \frac{dP}{dQ}(x)$ is
the true Radon–Nikodym density ratio for probability measures `P ≪ Q` and `f` is a right-continuous
convex generator on `(0, ∞)` with `f 1 = 0`, the population expectation
$\mathbb{E}_{X \sim Q}[f(r(X))]$ equals `(fDiv f P Q).toReal`. -/
theorem integral_rnDeriv_eq_toReal_fDiv {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hfQ : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q) :
    ∫ x, f (P.rnDeriv Q x).toReal ∂Q = (fDiv f P Q).toReal :=
  (fDiv_toReal_eq_integral hf hf1 hcont0 hPQ hfQ).symm

/-- **Unbiased sample-mean expectation bridge for `dreDivEst` with the true Radon–Nikodym ratio**:
when `X_j m` has marginal law `Q` for each `m : ι_M` (`[Nonempty ι_M]`), the expectation of
`dreDivEst f (fun x ↦ (P.rnDeriv Q x).toReal) (fun m ↦ X_j m ω)` equals `(fDiv f P Q).toReal`. -/
theorem integral_dreDivEst_eq_toReal_fDiv
    {Ω α ι_M : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι_M] [Nonempty ι_M]
    {μ : Measure Ω} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hfQ : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q)
    {X_j : ι_M → Ω → α} (hXj_meas : ∀ m, AEMeasurable (X_j m) μ)
    (hXj_map : ∀ m, Measure.map (X_j m) μ = Q) :
    ∫ ω, dreDivEst f (fun x ↦ (P.rnDeriv Q x).toReal) (fun m ↦ X_j m ω) ∂μ =
      (fDiv f P Q).toReal := by
  have hfj_int : ∀ m, Integrable (fun ω ↦ f (P.rnDeriv Q (X_j m ω)).toReal) μ := fun m ↦ by
    have h : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) (Measure.map (X_j m) μ) := by
      rwa [hXj_map m]
    exact h.comp_aemeasurable (hXj_meas m)
  have hfj_eq : ∀ m, ∫ ω, f (P.rnDeriv Q (X_j m ω)).toReal ∂μ =
      ∫ x, f (P.rnDeriv Q x).toReal ∂Q := fun m ↦ by
    have h : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) (Measure.map (X_j m) μ) := by
      rwa [hXj_map m]
    have hm := (integral_map (hXj_meas m) h.aestronglyMeasurable).symm
    rwa [hXj_map m] at hm
  simp_rw [dreDivEst_def]
  rw [integral_div, integral_finsetSum _ (fun m _ ↦ hfj_int m)]
  simp_rw [hfj_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card ι_M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_cancel_left₀ _ hcard,
    integral_rnDeriv_eq_toReal_fDiv hf hf1 hcont0 hPQ hfQ]

end AlternativeEstimators

end Papers.arxiv_2306_16552
