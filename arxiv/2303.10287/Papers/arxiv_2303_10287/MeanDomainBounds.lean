module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Levine, Donald Richards, Jianxi Su,
   "Non-Steepness and Maximum Likelihood Estimation Properties of the Truncated Multivariate
   Normal Distributions", arXiv:2303.10287 (v3), https://arxiv.org/abs/2303.10287. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2303_10287.MeanCovariance

/-!
# Mean-Domain Upper Loewner Bounds for Truncated Multivariate Normal Distributions

Formalization of Proposition 4.7 from Section 4 and Section 7.3 of Levine, Richards, and Su
(`arXiv:2303.10287v3`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2303_10287.truncNormSecondMoment`,
  `Papers.arxiv_2303_10287.truncNormSecondMoment_def`,
  `Papers.arxiv_2303_10287.truncNormSecondMoment_apply`,
  `Papers.arxiv_2303_10287.truncNormSecondMoment_isSymm`,
  `Papers.arxiv_2303_10287.truncNormSecondMoment_eq`,
  `Papers.arxiv_2303_10287.trace_truncNormSecondMoment_eq`:
  second-moment matrix $\mathbb{E}(\mathbf{X}\mathbf{X}')$, symmetry, covariance decomposition,
  and trace identity $\mathrm{tr}\,\mathbb{E}(\mathbf{X}\mathbf{X}') =
  \mathbb{E}(\|\mathbf{X}\|^2)$.
- `Papers.arxiv_2303_10287.meanDomainUpperSet`,
  `Papers.arxiv_2303_10287.mem_meanDomainUpperSet_iff`,
  `Papers.arxiv_2303_10287.prop_domain_means_upper`:
  upper-bound superset and Proposition 4.7.
- `Papers.arxiv_2303_10287.exists_meanDomainUpper_witness_d1`:
  concrete non-vacuity witness at $d = 1$.

## Source correspondence

- `truncated_multivariate_normal_TEST_v6.tex:619-649,1133-1155`
  (`arXiv:2303.10287v3`):
  `truncNormSecondMoment`, `truncNormSecondMoment_eq`, `trace_truncNormSecondMoment_eq`,
  `meanDomainUpperSet`, `prop_domain_means_upper`.
-/

public section

namespace Papers.arxiv_2303_10287

open MeasureTheory Set
open scoped RealInnerProductSpace Matrix MatrixOrder

/-! ### Local Helper Lemmas -/

private lemma finsupp_quadForm_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d →₀ ℝ) :
    (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * A i j * xj) =
      star (v : Fin d → ℝ) ⬝ᵥ A.mulVec (v : Fin d → ℝ) := by
  rw [Finsupp.sum_fintype v _ (fun _ ↦ by simp)]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype v _ (fun _ ↦ by simp)]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (ae_of_all _ fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_local s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_truncNormPDF_local {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    Integrable (truncNormPDF d μ S) volume := by
  rw [truncNormPDF_def, integrable_indicator_iff (measurableSet_posOrthant d)]
  change Integrable _ (volume.restrict (posOrthant d))
  rw [← orthantLebesgue_def]
  exact ((integrable_poly_mul_gaussKernel μ hS.inv (f := fun _ ↦ 1) continuous_const
    (a₂ := 0) (a₁ := 0) (a₀ := 1) fun _ ↦ by norm_num).congr
    (ae_of_all _ fun _ ↦ one_mul _)).const_mul _

private lemma integrable_coord_mul_truncNormPDF {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : SymMat d} (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (i j : Fin d) :
    Integrable (fun x ↦ x i * x j * truncNormPDF d μ S x) volume := by
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * truncNormPDF d μ S x) =
      (posOrthant d).indicator (fun w ↦ (truncNormNormConst d μ S)⁻¹ *
        ((w i - (0 : EuclideanSpace ℝ (Fin d)) i) *
          (w j - (0 : EuclideanSpace ℝ (Fin d)) j) *
          Real.exp (-(1 / 2 : ℝ) *
            ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫))) from
      funext fun w ↦ by
        by_cases hw : w ∈ posOrthant d
        · simp only [truncNormPDF_of_mem _ _ hw, indicator_of_mem hw, WithLp.ofLp_zero,
            Pi.zero_apply, sub_zero]; ring
        · simp [hw],
    integrable_indicator_iff (measurableSet_posOrthant d)]
  change Integrable _ (volume.restrict (posOrthant d))
  rw [← orthantLebesgue_def]
  exact (integrable_sub_coord_mul_gaussKernel μ 0 hS.inv i j).const_mul _

/-! ### Proposition 4.7: Upper Loewner Bound on the Domain of Means -/

/-- Second moment matrix $\mathbb{E}(\mathbf{X}\mathbf{X}')$ of the truncated multivariate normal
distribution $N_d(\boldsymbol{\mu}, \boldsymbol{\Sigma}; \mathbf{0})$. -/
noncomputable def truncNormSecondMoment (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ x, x i * x j * truncNormPDF d μ S x

theorem truncNormSecondMoment_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    truncNormSecondMoment d μ S =
      Matrix.of fun i j ↦ ∫ x, x i * x j * truncNormPDF d μ S x := by
  rw [truncNormSecondMoment]

@[simp]
theorem truncNormSecondMoment_apply (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d)
    (i j : Fin d) :
    truncNormSecondMoment d μ S i j = ∫ x, x i * x j * truncNormPDF d μ S x := by
  rw [truncNormSecondMoment, Matrix.of_apply]

/-- `truncNormSecondMoment d μ S` is symmetric. -/
theorem truncNormSecondMoment_isSymm (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    (truncNormSecondMoment d μ S).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, truncNormSecondMoment_apply]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Second-moment decomposition $\mathbb{E}(\mathbf{X}\mathbf{X}') =
\mathrm{Cov}(\mathbf{X}) + \mathbb{E}(\mathbf{X})\mathbb{E}(\mathbf{X})'$. -/
theorem truncNormSecondMoment_eq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    truncNormSecondMoment d μ S =
      truncNormCov d μ S + outerProd (truncNormMean d μ S) (truncNormMean d μ S) := by
  ext i j
  rw [truncNormSecondMoment_apply, Matrix.add_apply, outerProd_apply]
  simpa using integral_sub_coord_mul_truncNormPDF μ hS 0 i j

/-- Trace identity $\mathrm{tr}\,\mathbb{E}(\mathbf{X}\mathbf{X}') = \mathbb{E}(\|\mathbf{X}\|^2)$
(`arXiv:2303.10287v3`, line 1154). -/
theorem trace_truncNormSecondMoment_eq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    Matrix.trace (truncNormSecondMoment d μ S) =
      ∫ x, ‖x‖ ^ 2 * truncNormPDF d μ S x := by
  rw [Matrix.trace]
  simp only [Matrix.diag, truncNormSecondMoment_apply]
  rw [← integral_finset_sum_local Finset.univ fun i _ ↦
    integrable_coord_mul_truncNormPDF μ hS i i]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Real.norm_eq_abs, sq_abs]; ring

/-- Upper-bound superset for the domain of means:
$\{(\boldsymbol{\theta}, \boldsymbol{\Theta}) : \boldsymbol{\theta}\boldsymbol{\theta}' \preccurlyeq
\boldsymbol{\Theta} \preccurlyeq \boldsymbol{\theta}\boldsymbol{\theta}' +
(\mathrm{tr}\,\boldsymbol{\Theta} + \|\boldsymbol{\theta}\|^2)\mathbf{I}_d\}$. -/
def meanDomainUpperSet (d : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
  {p | outerProd p.1 p.1 ≤ p.2 ∧
    p.2 ≤ outerProd p.1 p.1 + (Matrix.trace p.2 + ‖p.1‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)}

@[simp]
theorem mem_meanDomainUpperSet_iff {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ} :
    p ∈ meanDomainUpperSet d ↔
      outerProd p.1 p.1 ≤ p.2 ∧
      p.2 ≤ outerProd p.1 p.1 +
        (Matrix.trace p.2 + ‖p.1‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := Iff.rfl

/-- **Proposition 4.7**: for
$\mathbf{X} \sim N_d(\boldsymbol{\mu}, \boldsymbol{\Sigma}; \mathbf{0})$ with
$\boldsymbol{\Sigma} > 0$,
$\mathbb{E}(\mathbf{X}\mathbf{X}') \preccurlyeq \mathbb{E}(\mathbf{X})\mathbb{E}(\mathbf{X})' +
(\mathbb{E}(\|\mathbf{X}\|^2) + \|\mathbb{E}(\mathbf{X})\|^2)\mathbf{I}_d$ and
$(\mathbb{E}(\mathbf{X}), \mathbb{E}(\mathbf{X}\mathbf{X}'))$ belongs to `meanDomainUpperSet d`. -/
theorem prop_domain_means_upper {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    truncNormSecondMoment d μ S ≤
      outerProd (truncNormMean d μ S) (truncNormMean d μ S) +
        ((∫ x, ‖x‖ ^ 2 * truncNormPDF d μ S x) + ‖truncNormMean d μ S‖ ^ 2) •
          (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    (truncNormMean d μ S, truncNormSecondMoment d μ S) ∈ meanDomainUpperSet d := by
  let ν := truncNormMean d μ S
  let c : ℝ := (∫ x, ‖x‖ ^ 2 * truncNormPDF d μ S x) + ‖ν‖ ^ 2
  have hupper : truncNormSecondMoment d μ S ≤
      outerProd ν ν + c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.le_iff, truncNormSecondMoment_eq μ hS,
      show outerProd ν ν + c • (1 : Matrix (Fin d) (Fin d) ℝ) -
          (truncNormCov d μ S + outerProd ν ν) =
        c • (1 : Matrix (Fin d) (Fin d) ℝ) - truncNormCov d μ S by abel]
    refine ⟨(Matrix.isSymm_one.smul c).sub (truncNormCov_isSymm d μ S), fun v ↦ ?_⟩
    rw [finsupp_quadForm_eq_dotProduct]
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (v : Fin d → ℝ)
    have hnorm_sq :
        star (v : Fin d → ℝ) ⬝ᵥ (c • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (v : Fin d → ℝ) =
          c * ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Real.norm_eq_abs, sq_abs, u]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [↓reduceIte, mul_one]; ring
    have hint_term : ∀ i j : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        v i * (x i * x j * truncNormPDF d μ S x * v j)) volume := fun i j ↦
      ((integrable_coord_mul_truncNormPDF μ hS i j).mul_const (v j)).const_mul (v i)
    have hsq_expand : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫ ^ 2 * truncNormPDF d μ S x) =
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
          v i * (x i * x j * truncNormPDF d μ S x * v j) := funext fun x ↦ by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum, u]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪u, x⟫ ^ 2 * truncNormPDF d μ S x) volume := by
      rw [hsq_expand]
      exact integrable_finset_sum_local Finset.univ fun i _ ↦
        integrable_finset_sum_local Finset.univ fun j _ ↦ hint_term i j
    have hcov_quad : star (v : Fin d → ℝ) ⬝ᵥ (truncNormCov d μ S).mulVec (v : Fin d → ℝ) =
        ∫ x, (⟪u, x⟫ ^ 2 - ⟪u, ν⟫ ^ 2) * truncNormPDF d μ S x := by
      have hsec_quad :
          star (v : Fin d → ℝ) ⬝ᵥ (truncNormSecondMoment d μ S).mulVec (v : Fin d → ℝ) =
            ∫ x, ⟪u, x⟫ ^ 2 * truncNormPDF d μ S x := by
        rw [hsq_expand, integral_finset_sum_local Finset.univ fun i _ ↦
          integrable_finset_sum_local Finset.univ fun j _ ↦ hint_term i j]
        simp only [star_trivial, dotProduct, Matrix.mulVec, truncNormSecondMoment_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finset_sum_local Finset.univ fun j _ ↦ hint_term i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, integral_mul_const]
      have hout_quad :
          star (v : Fin d → ℝ) ⬝ᵥ (outerProd ν ν).mulVec (v : Fin d → ℝ) = ⟪u, ν⟫ ^ 2 := by
        rw [PiLp.inner_apply]
        simp only [star_trivial, dotProduct, Matrix.mulVec, outerProd_apply, RCLike.inner_apply,
          conj_trivial, sq, Finset.sum_mul, Finset.mul_sum, u]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hsub_mat : truncNormCov d μ S = truncNormSecondMoment d μ S - outerProd ν ν := by
        rw [truncNormSecondMoment_eq μ hS, add_sub_cancel_right]
      rw [hsub_mat, Matrix.sub_mulVec, dotProduct_sub, hsec_quad, hout_quad]
      have hconst : ⟪u, ν⟫ ^ 2 = ∫ x, ⟪u, ν⟫ ^ 2 * truncNormPDF d μ S x := by
        rw [integral_const_mul, integral_truncNormPDF μ hS, mul_one]
      conv_lhs => rw [hconst]
      rw [← integral_sub hint_sq ((integrable_truncNormPDF_local μ hS).const_mul (⟪u, ν⟫ ^ 2))]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have hint_norm : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ 2 * truncNormPDF d μ S x) volume := by
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 * truncNormPDF d μ S x) =
          fun x ↦ ∑ i : Fin d, x i * x i * truncNormPDF d μ S x from funext fun x ↦ by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [Real.norm_eq_abs, sq_abs]; ring]
      exact integrable_finset_sum_local Finset.univ fun i _ ↦
        integrable_coord_mul_truncNormPDF μ hS i i
    have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (⟪u, x⟫ ^ 2 - ⟪u, ν⟫ ^ 2) * truncNormPDF d μ S x) volume :=
      (hint_sq.sub ((integrable_truncNormPDF_local μ hS).const_mul (⟪u, ν⟫ ^ 2))).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖u‖ ^ 2 * (‖x‖ ^ 2 + ‖ν‖ ^ 2) * truncNormPDF d μ S x) volume :=
      ((hint_norm.add ((integrable_truncNormPDF_local μ hS).const_mul (‖ν‖ ^ 2))).const_mul
        (‖u‖ ^ 2)).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        (⟪u, x⟫ ^ 2 - ⟪u, ν⟫ ^ 2) * truncNormPDF d μ S x ≤
          ‖u‖ ^ 2 * (‖x‖ ^ 2 + ‖ν‖ ^ 2) * truncNormPDF d μ S x := fun x ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (truncNormPDF_nonneg μ hS x)
      have hcs1 : ⟪u, x⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u x) 2
      nlinarith [sq_nonneg ⟪u, ν⟫, mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖ν‖)]
    have hbound :
        star (v : Fin d → ℝ) ⬝ᵥ (truncNormCov d μ S).mulVec (v : Fin d → ℝ) ≤ c * ‖u‖ ^ 2 := by
      rw [hcov_quad]
      refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
            ‖u‖ ^ 2 * (‖x‖ ^ 2 + ‖ν‖ ^ 2) * truncNormPDF d μ S x) =
          fun x ↦ ‖u‖ ^ 2 * (‖x‖ ^ 2 * truncNormPDF d μ S x +
            ‖ν‖ ^ 2 * truncNormPDF d μ S x) from funext fun _ ↦ by ring,
        integral_const_mul,
        integral_add hint_norm ((integrable_truncNormPDF_local μ hS).const_mul (‖ν‖ ^ 2)),
        integral_const_mul, integral_truncNormPDF μ hS, mul_one]
      dsimp only [c]; ring
    rw [Matrix.sub_mulVec, dotProduct_sub, hnorm_sq]; linarith
  refine ⟨hupper, ?_⟩
  rw [mem_meanDomainUpperSet_iff, trace_truncNormSecondMoment_eq μ hS]
  refine ⟨?_, hupper⟩
  rw [Matrix.le_iff, truncNormSecondMoment_eq μ hS, add_sub_cancel_right]
  exact (truncNormCov_posDef μ hS).posSemidef

/-! ### Non-Vacuity Witness ($d = 1$) -/

/-- Concrete non-vacuity witness for Proposition `\label{prop_domain_means_upper}` at $d = 1$:
$\boldsymbol{\mu} = \mathbf{0}$, $\boldsymbol{\Sigma} = \mathbf{I}_1$ is positive definite, and
$(\mathbb{E}(\mathbf{X}), \mathbb{E}(\mathbf{X}\mathbf{X}')) \in \text{meanDomainUpperSet } 1$. -/
theorem exists_meanDomainUpper_witness_d1 :
    ∃ (μ : EuclideanSpace ℝ (Fin 1)) (S : SymMat 1),
      (S : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      (truncNormMean 1 μ S, truncNormSecondMoment 1 μ S) ∈ meanDomainUpperSet 1 := by
  let S : SymMat 1 := mkSymMat 1 Matrix.isSymm_one
  have hS : (S : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    dsimp only [S]
    rw [coe_mkSymMat]
    exact Matrix.PosDef.one
  exact ⟨0, S, hS, (prop_domain_means_upper 0 hS).2⟩

end Papers.arxiv_2303_10287
