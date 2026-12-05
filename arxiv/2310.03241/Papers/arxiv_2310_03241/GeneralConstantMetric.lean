module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Alon Duvall and Eduardo Sontag, "Global exponential stability
(and contraction of an unforced system) does not imply entrainment to periodic
inputs", arXiv:2310.03241, https://arxiv.org/abs/2310.03241. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.RiemannianContraction.Basic

/-!
# General Sufficient Conditions for Constant Contraction Metrics

This module formalizes Section 5.1 ("A more general sufficient condition forcing a metric to be
constant") and its additive-input corollary (Theorem )
from Alon Duvall and Eduardo Sontag, *Global exponential stability (and contraction of an unforced
system) does not imply entrainment to periodic inputs* (`arXiv:2310.03241`).

1. **Logarithmic-norm directional derivative bound (`namespace Matrix`)**: applying
   `Matrix.lpLogNorm_two_mono_of_le` and `Matrix.lpLogNorm_two_mul_le` from
   `PaperLib.Analysis.RiemannianContraction.Basic` to the Riemannian contraction inequality
   yields `lpLogNorm_two_metricDirDeriv_le_of_riemannianContractOp_nonpos`.
2. **General constant-metric theorem (`namespace ODE`)**: if `k` sequences of constant inputs
   `u i j` satisfy normalized convex-hull ball coverage (`hball`) and vanishing Jacobian-to-field
   ratio (`hlim`), and the metric `M` satisfies the contraction inequality for all `(i, j)`, then
   `M` must be constant (`const_metric_of_asymptotic_contraction` and
   `const_metric_of_asymptotic_isContractionMetric`).
3. **Example 1 (`threeDimFourControlField`)**: a 3-dimensional linear system with 4 nonnegative
   controls (at most one nonzero) admits the Euclidean metric `1` as a uniform contraction metric
   yet forces every contraction metric to be constant.
4. **Example 2 (`const_metric_of_all_const_additive_inputs`)**: any autonomous system
   `x' = f x` whose additive shifts `x' = f x + c` remain contractive wrt `M` for all
   `c ∈ EuclideanSpace ℝ ι` forces `M` to be constant, deduced via `n + 1` sequences on `Option ι`
   together with concrete positive and sharpness witnesses.

## Main declarations

- `lpLogNorm_two_metricDirDeriv_le_of_riemannianContractOp_nonpos`
- `const_metric_of_asymptotic_contraction`, `const_metric_of_asymptotic_isContractionMetric`
- `threeDimFourControlMatrix`, `threeDimFourControlField`, `threeDimFourControlSeq`,
  `threeDimFourControlAdmissible`, `isContractionMetric_threeDimFourControlField_const_one`,
  `isUniformlyContractiveOn_threeDimFourControlField_const_one`,
  `threeDimFourControlField_metric_const`,
  `threeDimFourControlField_admissible_metric_const`
- `additiveDirBasis`, `additiveInputSeq`,
  `tendsto_norm_additiveInputSeq`, `const_metric_of_all_const_additive_inputs`,
  `exists_not_isContractionMetric_add_const_of_nonconst`
- `threeDimFourControlField_nonconst_metric_not_contractive`,
  `isContractionMetric_neg_id_add_const_fin_two`,
  `exists_not_isContractionMetric_neg_id_add_const_nonconst_fin_two`,
  `const_metric_of_asymptotic_contraction_witness_fin_three`

## Source correspondence

- `root.tex`, Section 5.1 (lines 425–561) and Section 4.2
  (lines 363–366):
  - Lemma 1 (lines 440–442): reused via `Matrix.lpLogNorm_two_mono_of_le` and invoked in
    `lpLogNorm_two_metricDirDeriv_le_of_riemannianContractOp_nonpos`.
  - Lemma 2 (lines 454–456): reused via `Matrix.lpLogNorm_two_mul_le` and invoked in
    `lpLogNorm_two_metricDirDeriv_le_of_riemannianContractOp_nonpos`.
  -  (lines 469–485):
    `const_metric_of_asymptotic_contraction` and
    `const_metric_of_asymptotic_isContractionMetric`.
  - Example 1 (lines 520–551): `threeDimFourControlMatrix`, `threeDimFourControlField`,
    `threeDimFourControlSeq`, `threeDimFourControlAdmissible`,
    `isUniformlyContractiveOn_threeDimFourControlField_const_one`,
    `threeDimFourControlField_metric_const`,
    `threeDimFourControlField_admissible_metric_const`.
  - Example 2 (lines 554–561) and  (lines 363–366):
    `additiveDirBasis`, `additiveInputSeq`,
    `const_metric_of_all_const_additive_inputs`,
    `exists_not_isContractionMetric_add_const_of_nonconst`.

## Formalization Notes

- In the proof of  (`root.tex`, line 516), the step
  $\mu_2(G) \le \alpha \sum_j \mu_2(M^{i,j}) \to 0$ overlooks the case $\mu_2(M^{i,j}) < 0$ (where
  $0 \le \alpha_{i,j} \le \alpha$ reverses $\alpha_{i,j} \mu_2(M^{i,j}) \le \alpha \mu_2(M^{i,j})$)
  and treats $\limsup_{i\to\infty} \mu_2(M^{i,j}) \le 0$ as a limit. Replacing $\mu_2(M^{i,j})$ by
  $\max(\mu_2(M^{i,j}), 0)$ makes the bound valid unconditionally and squeezes to $0$.
- In Example 1 (`root.tex`, line 547), $f(x, u_{k,j}) / \|f(x, u_{k,j})\|_2$ is not literally
  constant in $x$ when $x \neq 0$ because $f(x, u) = -x + B u$; rather, for each fixed $x$, it
  converges as $k \to \infty$ to the fixed unit vector $B e_j / \|B e_j\|_2$, so its convex hull
  still contains a fixed open ball around $0$ for all sufficiently large $k$ (depending on $x$).
- In  (line 478) and Example 2 (line 560),
  $f(x, u_{i,j}) \neq 0$ for large $i$ is tacitly assumed so that normalization by
  $\|f(x, u_{i,j})\|_2$ is non-degenerate; this nonvanishing condition is explicit here.
-/

@[expose] public section

namespace Papers.arxiv_2310_03241

open Filter Function Matrix Metric PaperLib PaperLib.Matrix PaperLib.ODE Set

section LogNormDirDerivBound

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Bounding the Euclidean logarithmic norm of the directional derivative `metricDirDeriv M (f x) x`
using Loewner monotonicity (`Matrix.lpLogNorm_two_mono_of_le`) and the operator-norm product bound
(`Matrix.lpLogNorm_two_mul_le`) whenever `riemannianContractOp M f x ≤ 0` and `M` is symmetric. -/
theorem lpLogNorm_two_metricDirDeriv_le_of_riemannianContractOp_nonpos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hM_symm : ∀ y, (M y).IsSymm)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hcon : riemannianContractOp M f x ≤ 0) :
    lpLogNorm 2 (metricDirDeriv M (f x) x) ≤
      2 * ‖deformationMatrix f x‖ * ‖M x‖ := by
  let J : Matrix ι ι ℝ := deformationMatrix f x
  let D : Matrix ι ι ℝ := metricDirDeriv M (f x) x
  let Mx : Matrix ι ι ℝ := M x
  have hle : D ≤ -(Jᵀ * Mx + Mx * J) := by
    rw [riemannianContractOp_def] at hcon
    refine Matrix.le_iff.mpr ?_
    convert Matrix.le_iff.mp hcon using 1
    abel
  have hD_symm : D.IsSymm := isSymm_metricDirDeriv hM_symm (f x) x
  have hR_symm : (-(Jᵀ * Mx + Mx * J)).IsSymm := by
    rw [IsSymm, transpose_neg, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      (hM_symm x).eq, add_comm (Mx * J)]
  have hmono : lpLogNorm 2 D ≤ lpLogNorm 2 (-(Jᵀ * Mx + Mx * J)) :=
    lpLogNorm_two_mono_of_le hD_symm hR_symm hle
  have hrew : -(Jᵀ * Mx + Mx * J) = (-J)ᵀ * Mx + (-Mx) * J := by
    rw [neg_add, transpose_neg, neg_mul, neg_mul]
  have hadd : lpLogNorm 2 ((-J)ᵀ * Mx + (-Mx) * J) ≤
      lpLogNorm 2 ((-J)ᵀ * Mx) + lpLogNorm 2 ((-Mx) * J) :=
    lpLogNorm_add_le 2 ((-J)ᵀ * Mx) ((-Mx) * J)
  have hmul1 : lpLogNorm 2 ((-J)ᵀ * Mx) ≤ ‖(-J)ᵀ‖ * ‖Mx‖ := lpLogNorm_two_mul_le (-J)ᵀ Mx
  have hmul2 : lpLogNorm 2 ((-Mx) * J) ≤ ‖-Mx‖ * ‖J‖ := lpLogNorm_two_mul_le (-Mx) J
  have hn1 : ‖(-J)ᵀ‖ = ‖J‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial, norm_neg] using l2_opNorm_conjTranspose (-J)
  have hn2 : ‖-Mx‖ = ‖Mx‖ := norm_neg Mx
  calc lpLogNorm 2 D
      ≤ lpLogNorm 2 (-(Jᵀ * Mx + Mx * J)) := hmono
    _ = lpLogNorm 2 ((-J)ᵀ * Mx + (-Mx) * J) := by rw [hrew]
    _ ≤ lpLogNorm 2 ((-J)ᵀ * Mx) + lpLogNorm 2 ((-Mx) * J) := hadd
    _ ≤ ‖(-J)ᵀ‖ * ‖Mx‖ + ‖-Mx‖ * ‖J‖ := add_le_add hmul1 hmul2
    _ = 2 * ‖J‖ * ‖Mx‖ := by rw [hn1, hn2]; ring

end LogNormDirDerivBound

section GeneralConstantMetric

open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma lpLogNorm_two_sum_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (A : κ → Matrix ι ι ℝ) :
    Matrix.lpLogNorm 2 (∑ j ∈ s, A j) ≤ ∑ j ∈ s, Matrix.lpLogNorm 2 (A j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.lpLogNorm_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (Matrix.lpLogNorm_add_le 2 (A j) (∑ k ∈ s, A k)).trans (add_le_add le_rfl ih)

private lemma metricDirDeriv_sum_smul {ι κ : Type*}
    (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι)
    (s : Finset κ) (α : κ → ℝ) (w : κ → EuclideanSpace ℝ ι) :
    Matrix.metricDirDeriv M (∑ j ∈ s, α j • w j) x =
      ∑ j ∈ s, α j • Matrix.metricDirDeriv M (w j) x := by
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun v ↦ Matrix.metricDirDeriv M v x
      map_add' := fun v₁ v₂ ↦ Matrix.metricDirDeriv_add_dir M v₁ v₂ x
      map_smul' := fun c v ↦ Matrix.metricDirDeriv_smul_dir M c v x }
  exact (map_sum L (fun j ↦ α j • w j) s).trans
    (Finset.sum_congr rfl fun j _ ↦ L.map_smul (α j) (w j))

/-- **General constant-metric theorem** (`thm:general constant metric`, weak contraction form):
if `M` is `C¹` and pointwise symmetric, the normalized vector fields
`‖f (u i j) x‖⁻¹ • f (u i j) x` contain a fixed open ball around `0` in their convex hull for
large `i`, `‖J_{f (u i j)}(x)‖ / ‖f (u i j) x‖ → 0` as `i → ∞`, and
`riemannianContractOp M (f (u i j)) x ≤ 0` everywhere, then `M` is constant. -/
theorem const_metric_of_asymptotic_contraction
    {ι κ E_in : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    {f : E_in → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {u : ℕ → κ → E_in}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM_c1 : ContDiff ℝ 1 M)
    (hM_symm : ∀ x, (M x).IsSymm)
    (hball : ∀ x : EuclideanSpace ℝ ι, ∃ i₀ : ℕ, ∃ r > 0, ∀ i ≥ i₀,
      (∀ j : κ, f (u i j) x ≠ 0) ∧
      Metric.ball (0 : EuclideanSpace ℝ ι) r ⊆
        convexHull ℝ (Set.range fun j : κ ↦ (‖f (u i j) x‖)⁻¹ • f (u i j) x))
    (hlim : ∀ (j : κ) (x : EuclideanSpace ℝ ι),
      Filter.Tendsto
        (fun i ↦ ‖Matrix.deformationMatrix (f (u i j)) x‖ / ‖f (u i j) x‖)
        Filter.atTop (nhds 0))
    (hcon : ∀ (i : ℕ) (j : κ) (x : EuclideanSpace ℝ ι),
      Matrix.riemannianContractOp M (f (u i j)) x ≤ 0) :
    ∀ x y : EuclideanSpace ℝ ι, M x = M y := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  by_cases hι : IsEmpty ι
  · intro x y
    exact Subsingleton.elim (M x) (M y)
  · have hM_diff : Differentiable ℝ M := hM_c1.differentiable one_ne_zero
    have hdir_zero : ∀ x v : EuclideanSpace ℝ ι, Matrix.metricDirDeriv M v x = 0 := by
      intro x v
      have hnonpos : ∀ z : EuclideanSpace ℝ ι,
          Matrix.lpLogNorm 2 (Matrix.metricDirDeriv M z x) ≤ 0 := by
        intro z
        obtain ⟨i₀, r, hr, hi₀⟩ := hball x
        let C : ℝ := 2 * (‖z‖ + 1) / r
        have hC_pos : 0 < C := by positivity
        have hz_mem : C⁻¹ • z ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_pos.mpr hC_pos).le]
          have h1 : C⁻¹ * ‖z‖ = (r / 2) * (‖z‖ / (‖z‖ + 1)) := by
            simp only [C]; field_simp [hr.ne']
          have h2 : ‖z‖ / (‖z‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one ‖z‖)
          calc C⁻¹ * ‖z‖ = (r / 2) * (‖z‖ / (‖z‖ + 1)) := h1
            _ ≤ (r / 2) * 1 := by gcongr
            _ < r := by linarith
        let w : ℕ → κ → EuclideanSpace ℝ ι :=
          fun i j ↦ (‖f (u i j) x‖)⁻¹ • f (u i j) x
        have hbound_i : ∀ i ≥ i₀,
            Matrix.lpLogNorm 2 (Matrix.metricDirDeriv M z x) ≤
              ∑ j : κ, C * max (Matrix.lpLogNorm 2 (Matrix.metricDirDeriv M (w i j) x)) 0 := by
          intro i hi
          have hmem_conv : C⁻¹ • z ∈ convexHull ℝ (Set.range fun j : κ ↦ w i j) :=
            (hi₀ i hi).2 hz_mem
          rw [convexHull_range_eq_exists_affineCombination] at hmem_conv
          obtain ⟨s, wt, hwt_nn, hwt_sum, hwt_eq⟩ := hmem_conv
          let α : κ → ℝ := fun j ↦ if j ∈ s then C * wt j else 0
          have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ by
            simp only [α]
            split_ifs with hj
            · exact mul_nonneg hC_pos.le (hwt_nn j hj)
            · exact le_rfl
          have hα_le : ∀ j, α j ≤ C := fun j ↦ by
            simp only [α]
            split_ifs with hj
            · have hwt_le1 : wt j ≤ 1 := by
                rw [← hwt_sum]
                exact Finset.single_le_sum hwt_nn hj
              exact mul_le_of_le_one_right hC_pos.le hwt_le1
            · exact hC_pos.le
          have hz_eq : z = ∑ j : κ, α j • w i j := by
            have hlin : C⁻¹ • z = ∑ j ∈ s, wt j • w i j := by
              rw [← hwt_eq]
              exact Finset.affineCombination_eq_linear_combination s (w i) wt hwt_sum
            calc z = C • (C⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hC_pos.ne', one_smul]
              _ = ∑ j ∈ s, (C * wt j) • w i j := by
                  rw [hlin, Finset.smul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [smul_smul]
              _ = ∑ j : κ, α j • w i j := by
                  rw [← Finset.sum_subset (Finset.subset_univ s)]
                  · refine Finset.sum_congr rfl fun j hj ↦ ?_
                    simp only [α]
                    split_ifs
                    rfl
                  · intro j _ hj
                    simp only [α]
                    split_ifs
                    simp
          have hdir_eq : Matrix.metricDirDeriv M z x =
              ∑ j : κ, α j • Matrix.metricDirDeriv M (w i j) x := by
            rw [hz_eq]
            exact metricDirDeriv_sum_smul M x Finset.univ α (w i)
          calc Matrix.lpLogNorm 2 (Matrix.metricDirDeriv M z x)
              = Matrix.lpLogNorm 2 (∑ j : κ, α j • Matrix.metricDirDeriv M (w i j) x) := by
                  rw [hdir_eq]
            _ ≤ ∑ j : κ, Matrix.lpLogNorm 2 (α j • Matrix.metricDirDeriv M (w i j) x) :=
                  lpLogNorm_two_sum_le Finset.univ _
            _ = ∑ j : κ, α j * Matrix.lpLogNorm 2 (Matrix.metricDirDeriv M (w i j) x) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  exact Matrix.lpLogNorm_smul_of_nonneg 2 (hα_nn j) _
            _ ≤ ∑ j : κ, α j * max (Matrix.lpLogNorm 2 (Matrix.metricDirDeriv M (w i j) x)) 0 := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hα_nn j)
            _ ≤ ∑ j : κ, C * max (Matrix.lpLogNorm 2 (Matrix.metricDirDeriv M (w i j) x)) 0 := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  exact mul_le_mul_of_nonneg_right (hα_le j) (le_max_right _ _)
        have hw_lim : ∀ j : κ,
            Filter.Tendsto
              (fun i ↦ max (Matrix.lpLogNorm 2 (Matrix.metricDirDeriv M (w i j) x)) 0)
              Filter.atTop (nhds 0) := by
          intro j
          have hup : ∀ i : ℕ,
              max (Matrix.lpLogNorm 2 (Matrix.metricDirDeriv M (w i j) x)) 0 ≤
                2 * ‖M x‖ * (‖Matrix.deformationMatrix (f (u i j)) x‖ / ‖f (u i j) x‖) := by
            intro i
            refine max_le ?_ (by positivity)
            have hsmul : Matrix.metricDirDeriv M (w i j) x =
                (‖f (u i j) x‖)⁻¹ • Matrix.metricDirDeriv M (f (u i j) x) x :=
              Matrix.metricDirDeriv_smul_dir M _ _ x
            rw [hsmul, Matrix.lpLogNorm_smul_of_nonneg 2 (inv_nonneg.mpr (norm_nonneg _))]
            have hder := lpLogNorm_two_metricDirDeriv_le_of_riemannianContractOp_nonpos
              hM_symm (hcon i j x)
            calc (‖f (u i j) x‖)⁻¹ * Matrix.lpLogNorm 2 (Matrix.metricDirDeriv M (f (u i j) x) x)
                ≤ (‖f (u i j) x‖)⁻¹ * (2 * ‖Matrix.deformationMatrix (f (u i j)) x‖ * ‖M x‖) :=
                  mul_le_mul_of_nonneg_left hder (inv_nonneg.mpr (norm_nonneg _))
              _ = 2 * ‖M x‖ * (‖Matrix.deformationMatrix (f (u i j)) x‖ / ‖f (u i j) x‖) := by
                  ring
          have hrhs_lim :
              Filter.Tendsto
                (fun i ↦ 2 * ‖M x‖ * (‖Matrix.deformationMatrix (f (u i j)) x‖ / ‖f (u i j) x‖))
                Filter.atTop (nhds 0) := by
            simpa only [mul_zero] using (hlim j x).const_mul (2 * ‖M x‖)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
            (fun _ ↦ le_max_right _ _) hup
        have hsum_lim :
            Filter.Tendsto
              (fun i ↦ ∑ j : κ, C * max (Matrix.lpLogNorm 2 (Matrix.metricDirDeriv M (w i j) x)) 0)
              Filter.atTop (nhds 0) := by
          simpa only [mul_zero, Finset.sum_const_zero] using
            tendsto_finsetSum Finset.univ fun j _ ↦ (hw_lim j).const_mul C
        exact ge_of_tendsto hsum_lim (eventually_atTop.mpr ⟨i₀, hbound_i⟩)
      have hpos : Matrix.lpLogNorm 2 (Matrix.metricDirDeriv M v x) ≤ 0 := hnonpos v
      have hneg : Matrix.lpLogNorm 2 (-Matrix.metricDirDeriv M v x) ≤ 0 := by
        rw [← Matrix.metricDirDeriv_neg_dir]
        exact hnonpos (-v)
      exact Matrix.eq_zero_of_isSymm_of_lpLogNorm_two_nonpos
        (Matrix.isSymm_metricDirDeriv hM_symm v x) hpos hneg
    have hfderiv_zero : ∀ x : EuclideanSpace ℝ ι, fderiv ℝ M x = 0 := fun x ↦
      ContinuousLinearMap.ext fun v ↦ by
        rw [← Matrix.metricDirDeriv_def]
        exact hdir_zero x v
    exact is_const_of_fderiv_eq_zero hM_diff hfderiv_zero

/-- **General constant-metric theorem** (`thm:general constant metric`, `ODE.IsContractionMetric`
form): if `M` is a contraction metric for each constant input `u i j` under the hypotheses of
`const_metric_of_asymptotic_contraction`, then `M` must be constant. -/
theorem const_metric_of_asymptotic_isContractionMetric
    {ι κ E_in : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    {f : E_in → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {u : ℕ → κ → E_in}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hball : ∀ x : EuclideanSpace ℝ ι, ∃ i₀ : ℕ, ∃ r > 0, ∀ i ≥ i₀,
      (∀ j : κ, f (u i j) x ≠ 0) ∧
      Metric.ball (0 : EuclideanSpace ℝ ι) r ⊆
        convexHull ℝ (Set.range fun j : κ ↦ (‖f (u i j) x‖)⁻¹ • f (u i j) x))
    (hlim : ∀ (j : κ) (x : EuclideanSpace ℝ ι),
      Filter.Tendsto
        (fun i ↦ ‖Matrix.deformationMatrix (f (u i j)) x‖ / ‖f (u i j) x‖)
        Filter.atTop (nhds 0))
    (hcon : ∀ (i : ℕ) (j : κ), ∃ β : ℝ, IsContractionMetric (f (u i j)) M β) :
    ∀ x y : EuclideanSpace ℝ ι, M x = M y := by
  by_cases hι : IsEmpty ι
  · intro x y
    exact Subsingleton.elim (M x) (M y)
  · have hne_ι : Nonempty ι := not_isEmpty_iff.mp hι
    obtain ⟨i₀, r, hr, hi₀⟩ := hball 0
    have h0_mem : (0 : EuclideanSpace ℝ ι) ∈
        convexHull ℝ (Set.range fun j : κ ↦ (‖f (u i₀ j) 0‖)⁻¹ • f (u i₀ j) 0) :=
      (hi₀ i₀ le_rfl).2 (Metric.mem_ball_self hr)
    have hne_κ : Nonempty κ := by
      by_contra hκ
      have : IsEmpty κ := not_nonempty_iff.mp hκ
      have hempty : (Set.range fun j : κ ↦ (‖f (u i₀ j) 0‖)⁻¹ • f (u i₀ j) 0) = ∅ :=
        Set.range_eq_empty _
      rw [hempty, convexHull_empty] at h0_mem
      exact h0_mem
    obtain ⟨j₀⟩ := hne_κ
    obtain ⟨β₀, hβ₀⟩ := hcon 0 j₀
    rw [isContractionMetric_iff] at hβ₀
    rcases hβ₀ with ⟨_, hM_c1, hM_pd, _, _⟩
    have hcon_nonpos : ∀ i j x, Matrix.riemannianContractOp M (f (u i j)) x ≤ 0 := by
      intro i j x
      obtain ⟨β, hβ⟩ := hcon i j
      rw [isContractionMetric_iff] at hβ
      rcases hβ with ⟨_, _, hpd, hβ_pos, hle⟩
      have hneg_smul : -(β • M x) ≤ 0 := by
        rw [Matrix.le_iff, sub_neg_eq_add, zero_add]
        exact (hpd.posSemidef x).smul hβ_pos.le
      exact (hle x).trans hneg_smul
    exact const_metric_of_asymptotic_contraction hM_c1 hM_pd.isSymm hball hlim hcon_nonpos

end GeneralConstantMetric

section SimplexBallHelper

/-- Canonical `n + 1` spanning directions on `EuclideanSpace ℝ ι`: standard basis vectors
`e_j` (`some j`) and `-∑ j, e_j` (`none`). -/
noncomputable def additiveDirBasis {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Option ι → EuclideanSpace ℝ ι
  | some j => EuclideanSpace.single j (1 : ℝ)
  | none => -∑ j : ι, EuclideanSpace.single j (1 : ℝ)

/-- Definitional unfolding of `additiveDirBasis`. -/
theorem additiveDirBasis_def {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (additiveDirBasis : Option ι → EuclideanSpace ℝ ι) = fun
      | some j => EuclideanSpace.single j (1 : ℝ)
      | none => -∑ j : ι, EuclideanSpace.single j (1 : ℝ) := rfl

@[simp, grind =]
theorem additiveDirBasis_some {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    additiveDirBasis (some j) = EuclideanSpace.single j (1 : ℝ) := rfl

@[simp, grind =]
theorem additiveDirBasis_none {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (additiveDirBasis none : EuclideanSpace ℝ ι) = -∑ j : ι, EuclideanSpace.single j (1 : ℝ) :=
  rfl

private lemma norm_additiveDirBasis_some {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    ‖(additiveDirBasis (some j) : EuclideanSpace ℝ ι)‖ = 1 := by
  simp [PiLp.norm_single]

private lemma norm_additiveDirBasis_none {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(additiveDirBasis none : EuclideanSpace ℝ ι)‖ = Real.sqrt (Fintype.card ι) := by
  rw [additiveDirBasis_none, norm_neg, EuclideanSpace.norm_eq]
  have hsq : ∀ i : ι, ‖(∑ j : ι, EuclideanSpace.single j (1 : ℝ)).ofLp i‖ ^ 2 = 1 := fun i ↦ by
    simp [WithLp.ofLp_sum, Finset.sum_apply, PiLp.ofLp_single]
  simp only [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private lemma one_le_norm_additiveDirBasis {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k : Option ι) : 1 ≤ ‖(additiveDirBasis k : EuclideanSpace ℝ ι)‖ := by
  cases k with
  | some j => rw [norm_additiveDirBasis_some]
  | none =>
    rw [norm_additiveDirBasis_none]
    have h1 : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_pos (α := ι)).ne'
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1

private noncomputable def unitAdditiveDir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : Option ι) : EuclideanSpace ℝ ι :=
  ‖(additiveDirBasis k : EuclideanSpace ℝ ι)‖⁻¹ • additiveDirBasis k

private lemma tendsto_normalized_affine_ray {ι : Type*} [Fintype ι]
    (v x : EuclideanSpace ℝ ι) (hv : 1 ≤ ‖v‖) :
    Filter.Tendsto
      (fun i : ℕ ↦ ‖x + ((i + 1 : ℕ) : ℝ) • v‖⁻¹ • (x + ((i + 1 : ℕ) : ℝ) • v))
      Filter.atTop (nhds (‖v‖⁻¹ • v)) := by
  have hv_pos : 0 < ‖v‖ := zero_lt_one.trans_le hv
  have hinv_tend : Filter.Tendsto (fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hbase_tend : Filter.Tendsto
      (fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ))⁻¹ • x + v) Filter.atTop (nhds v) := by
    simpa only [zero_smul, zero_add] using (hinv_tend.smul_const x).add tendsto_const_nhds
  have hquot_tend : Filter.Tendsto
      (fun i : ℕ ↦ ‖(((i + 1 : ℕ) : ℝ))⁻¹ • x + v‖⁻¹ • ((((i + 1 : ℕ) : ℝ))⁻¹ • x + v))
      Filter.atTop (nhds (‖v‖⁻¹ • v)) :=
    (hbase_tend.norm.inv₀ hv_pos.ne').smul hbase_tend
  refine hquot_tend.congr' ?_
  filter_upwards with i
  have ht_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
  have hfac : x + ((i + 1 : ℕ) : ℝ) • v =
      ((i + 1 : ℕ) : ℝ) • ((((i + 1 : ℕ) : ℝ))⁻¹ • x + v) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  rw [hfac, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_inv, smul_smul]
  congr 1
  field_simp [ht_pos.ne']

private lemma eventually_add_smul_ne_zero {ι : Type*} [Fintype ι]
    (v x : EuclideanSpace ℝ ι) (hv : 1 ≤ ‖v‖) :
    ∀ᶠ i : ℕ in Filter.atTop, x + ((i + 1 : ℕ) : ℝ) • v ≠ 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  refine eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
  have hnorm_pos : 0 < ‖x + ((i + 1 : ℕ) : ℝ) • v‖ := by
    have htri := norm_sub_le (x + ((i + 1 : ℕ) : ℝ) • v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)] at htri
    have hi1 : ‖x‖ < ((i + 1 : ℕ) : ℝ) := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hi)
    have hmul : ((i + 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * ‖v‖ :=
      le_mul_of_one_le_right (by positivity) hv
    linarith
  exact norm_pos_iff.mp hnorm_pos

private lemma ball_subset_convexHull_of_tendsto_unitAdditiveDir
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q : ℕ → Option ι → EuclideanSpace ℝ ι}
    (hq : ∀ k : Option ι, Filter.Tendsto (fun i ↦ q i k) Filter.atTop (nhds (unitAdditiveDir k))) :
    ∃ i₀ : ℕ, ∃ r > 0, ∀ i ≥ i₀,
      Metric.ball (0 : EuclideanSpace ℝ ι) r ⊆ convexHull ℝ (Set.range (q i)) := by
  let n : ℝ := Fintype.card ι
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Fintype.card_pos (α := ι))
  have hsqrt_ge1 : 1 ≤ Real.sqrt n := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn_ge1
  have hdenom_pos : 0 < n + Real.sqrt n := by positivity
  let s : ℝ := (Real.sqrt n)⁻¹
  let t : ℝ := (n + Real.sqrt n)⁻¹
  let lam0 : Option ι → ℝ := fun
    | some _ => t
    | none => Real.sqrt n * t
  have hlam0_sum : ∑ k : Option ι, lam0 k = 1 := by
    rw [Fintype.sum_option]
    simp only [lam0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, t, n]
    field_simp [hdenom_pos.ne']
    ring
  have hlam0_bary : ∑ k : Option ι, lam0 k • unitAdditiveDir k = 0 := by
    rw [Fintype.sum_option]
    have hsome : ∀ j : ι, unitAdditiveDir (some j) = EuclideanSpace.single j (1 : ℝ) := fun j ↦ by
      simp [unitAdditiveDir]
    have hnone_norm : ‖∑ j : ι, EuclideanSpace.single j (1 : ℝ)‖ = Real.sqrt (Fintype.card ι) := by
      rw [← norm_neg, ← additiveDirBasis_none, norm_additiveDirBasis_none]
    have hnone : (unitAdditiveDir none : EuclideanSpace ℝ ι) =
        (-s) • ∑ j : ι, EuclideanSpace.single j (1 : ℝ) := by
      rw [unitAdditiveDir, additiveDirBasis_none, norm_neg, hnone_norm]
      simp [s, n, smul_neg, neg_smul]
    simp only [lam0, hsome, hnone]
    rw [← Finset.smul_sum, smul_smul]
    have hcancel : Real.sqrt n * t * (-s) + t = 0 := by
      simp only [s, t]
      field_simp [hdenom_pos.ne', (zero_lt_one.trans_le hsqrt_ge1).ne']
      ring
    rw [← add_smul, hcancel, zero_smul]
  let T : (Option ι → EuclideanSpace ℝ ι) → Matrix ι ι ℝ :=
    fun p ↦ Matrix.of fun i j ↦ (p (some j) - p none).ofLp i
  let J : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let R : Matrix ι ι ℝ := 1 - t • J
  have hTw_eq : T unitAdditiveDir = 1 + s • J := by
    ext i j
    have hsome : (unitAdditiveDir (some j) : EuclideanSpace ℝ ι).ofLp i =
        if i = j then (1 : ℝ) else 0 := by
      simp [unitAdditiveDir, PiLp.single_apply]
    have hnone_norm : ‖∑ j : ι, EuclideanSpace.single j (1 : ℝ)‖ = Real.sqrt (Fintype.card ι) := by
      rw [← norm_neg, ← additiveDirBasis_none, norm_additiveDirBasis_none]
    have hnone : (unitAdditiveDir none : EuclideanSpace ℝ ι).ofLp i = -s := by
      rw [unitAdditiveDir, additiveDirBasis_none, norm_neg, hnone_norm]
      simp [s, n, WithLp.ofLp_sum, Finset.sum_apply, PiLp.ofLp_single]
    simp only [T, Matrix.of_apply, PiLp.sub_apply, hsome, hnone, sub_neg_eq_add, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, J, smul_eq_mul, mul_one]
  have hJJ : J * J = n • J := by
    ext i j
    simp [J, Matrix.mul_apply, n]
  have hTR : T unitAdditiveDir * R = 1 := by
    rw [hTw_eq]
    have hcalc : (1 + s • J) * (1 - t • J) = 1 + (s - t - n * s * t) • J := by
      ext i j
      have hJJij : (J * J) i j = n := by simp [hJJ, J]
      have hmul : ((1 + s • J) * (1 - t • J)) i j =
          (1 : Matrix ι ι ℝ) i j - t * J i j + s * J i j - (s * t) * (J * J) i j := by
        simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hmul, hJJij]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, J,
        Matrix.of_apply]
      ring
    have hcoeff : s - t - n * s * t = 0 := by
      simp only [s, t]
      field_simp [hdenom_pos.ne', (zero_lt_one.trans_le hsqrt_ge1).ne']
      ring
    rw [hcalc, hcoeff, zero_smul, add_zero]
  have hdet_ne : (T unitAdditiveDir).det ≠ 0 :=
    Matrix.det_ne_zero_of_right_inverse hTR
  have hT_tend : Filter.Tendsto (fun i ↦ T (q i)) Filter.atTop (nhds (T unitAdditiveDir)) := by
    have hT_cont : Continuous T := by
      refine continuous_matrix fun a b ↦ ?_
      exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a).comp
        (((continuous_apply (some b) :
            Continuous fun p : Option ι → EuclideanSpace ℝ ι ↦ p (some b)).sub
          (continuous_apply none)))
    exact hT_cont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hq)
  have hinv_cont : ContinuousAt Inv.inv (T unitAdditiveDir) :=
    continuousAt_matrix_inv (T unitAdditiveDir)
      (show ContinuousAt Ring.inverse (T unitAdditiveDir).det from
        (continuousAt_inv₀ hdet_ne).congr (Filter.Eventually.of_forall fun x ↦ by
          rw [Ring.inverse_eq_inv]))
  have hTinv_tend :
      Filter.Tendsto (fun i ↦ (T (q i))⁻¹) Filter.atTop (nhds (T unitAdditiveDir)⁻¹) :=
    hinv_cont.tendsto.comp hT_tend
  have hR_eq : (T unitAdditiveDir)⁻¹ = R := by
    have hmul := congrArg (fun A : Matrix ι ι ℝ ↦ (T unitAdditiveDir)⁻¹ * A) hTR
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_ne.isUnit,
      Matrix.one_mul, Matrix.mul_one] at hmul
    exact hmul.symm
  rw [hR_eq] at hTinv_tend
  have hdet_tend :
      Filter.Tendsto (fun i ↦ (T (q i)).det) Filter.atTop (nhds (T unitAdditiveDir).det) :=
    (continuous_id.matrix_det.tendsto _).comp hT_tend
  let b : ℕ → EuclideanSpace ℝ ι := fun i ↦ ∑ k : Option ι, lam0 k • q i k
  have hb_tend : Filter.Tendsto b Filter.atTop (nhds 0) := by
    rw [← hlam0_bary]
    exact tendsto_finsetSum Finset.univ fun k _ ↦ (hq k).const_smul (lam0 k)
  let r : ℝ := (4 * n * (n + Real.sqrt n) * (‖Matrix.toLpCLM 2 R‖ + 1))⁻¹
  have hr_pos : 0 < r := by positivity
  have hnorm_inv_tend : Filter.Tendsto (fun i ↦ ‖Matrix.toLpCLM 2 (T (q i))⁻¹‖)
      Filter.atTop (nhds ‖Matrix.toLpCLM 2 R‖) :=
    ((Matrix.continuous_toLpCLM 2).norm.tendsto _).comp hTinv_tend
  have hev_det : ∀ᶠ i in Filter.atTop, (T (q i)).det ≠ 0 :=
    hdet_tend.eventually_ne hdet_ne
  have hev_norm : ∀ᶠ i in Filter.atTop,
      ‖Matrix.toLpCLM 2 (T (q i))⁻¹‖ ≤ ‖Matrix.toLpCLM 2 R‖ + 1 :=
    hnorm_inv_tend.eventually (ge_mem_nhds (lt_add_one ‖Matrix.toLpCLM 2 R‖))
  have hev_b : ∀ᶠ i in Filter.atTop, ‖b i‖ < r := by
    have hmem : {y : EuclideanSpace ℝ ι | ‖y‖ < r} ∈ nhds (0 : EuclideanSpace ℝ ι) := by
      simpa only [Metric.ball, dist_zero_right] using
        Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι) hr_pos
    exact hb_tend.eventually hmem
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp (hev_det.and (hev_norm.and hev_b))
  refine ⟨i₀, r, hr_pos, fun i hi y hy ↦ ?_⟩
  obtain ⟨hdet_i, hnorm_i, hb_i⟩ := hi₀ i hi
  have hy_norm : ‖y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hy
  let c : ι → ℝ := Matrix.mulVec (T (q i))⁻¹ (y - b i).ofLp
  have hc_bound : ∀ j : ι, |c j| ≤ (n * (n + Real.sqrt n))⁻¹ := fun j ↦ by
    let v_c : EuclideanSpace ℝ ι := Matrix.toLpCLM 2 (T (q i))⁻¹ (y - b i)
    have hj_le : |c j| ≤ ‖v_c‖ := by
      simpa [v_c, c, Matrix.toLpCLM_apply, Real.norm_eq_abs] using PiLp.norm_apply_le v_c j
    have hv_le : ‖v_c‖ ≤ ‖Matrix.toLpCLM 2 (T (q i))⁻¹‖ * ‖y - b i‖ :=
      (Matrix.toLpCLM 2 (T (q i))⁻¹).le_opNorm (y - b i)
    have hdiff_le : ‖y - b i‖ ≤ 2 * r := by
      calc ‖y - b i‖ ≤ ‖y‖ + ‖b i‖ := norm_sub_le y (b i)
        _ ≤ r + r := add_le_add hy_norm.le hb_i.le
        _ = 2 * r := by ring
    have hmul_le : ‖Matrix.toLpCLM 2 (T (q i))⁻¹‖ * ‖y - b i‖ ≤
        (‖Matrix.toLpCLM 2 R‖ + 1) * (2 * r) :=
      mul_le_mul hnorm_i hdiff_le (norm_nonneg _) (by positivity)
    have hr_calc : (‖Matrix.toLpCLM 2 R‖ + 1) * (2 * r) = (2 * n * (n + Real.sqrt n))⁻¹ := by
      simp only [r]
      field_simp [hn_ge1, hdenom_pos.ne',
        (show (0 : ℝ) < ‖Matrix.toLpCLM 2 R‖ + 1 by positivity).ne']
      ring
    have hhalf_le : (2 * n * (n + Real.sqrt n))⁻¹ ≤ (n * (n + Real.sqrt n))⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      nlinarith [mul_pos (zero_lt_one.trans_le hn_ge1) hdenom_pos]
    exact hj_le.trans (hv_le.trans (hmul_le.trans (hr_calc ▸ hhalf_le)))
  let α : Option ι → ℝ := fun
    | some j => lam0 (some j) + c j
    | none => lam0 none - ∑ j : ι, c j
  have hα_nn : ∀ k : Option ι, 0 ≤ α k := fun k ↦ by
    cases k with
    | some j =>
      simp only [α, lam0]
      have h1 : (n * (n + Real.sqrt n))⁻¹ ≤ t := by
        simp only [t]
        refine inv_anti₀ hdenom_pos ?_
        exact le_mul_of_one_le_left hdenom_pos.le hn_ge1
      linarith [neg_le_of_abs_le (hc_bound j)]
    | none =>
      simp only [α, lam0]
      have hsum_le : ∑ j : ι, c j ≤ t := by
        calc ∑ j : ι, c j ≤ ∑ j : ι, |c j| := Finset.sum_le_sum fun j _ ↦ le_abs_self (c j)
          _ ≤ ∑ _j : ι, (n * (n + Real.sqrt n))⁻¹ := Finset.sum_le_sum fun j _ ↦ hc_bound j
          _ = n * (n * (n + Real.sqrt n))⁻¹ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = t := by
              simp only [t]
              field_simp [(zero_lt_one.trans_le hn_ge1).ne', hdenom_pos.ne']
      have ht_le : t ≤ Real.sqrt n * t := le_mul_of_one_le_left (by positivity) hsqrt_ge1
      linarith
  have hα_sum : ∑ k : Option ι, α k = 1 := by
    rw [Fintype.sum_option]
    simp only [α, Finset.sum_add_distrib]
    have hsum0 : ∑ k : Option ι, lam0 k = 1 := hlam0_sum
    rw [Fintype.sum_option] at hsum0
    linarith
  have hα_eq : ∑ k : Option ι, α k • q i k = y := by
    have hcomb : ∑ k : Option ι, α k • q i k =
        b i + ∑ j : ι, c j • (q i (some j) - q i none) := by
      rw [Fintype.sum_option]
      simp only [α, b, Fintype.sum_option, add_smul, sub_smul, Finset.sum_smul,
        Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib]
      abel
    have hmat : ∑ j : ι, c j • (q i (some j) - q i none) =
        WithLp.toLp 2 (Matrix.mulVec (T (q i)) c) := by
      ext a
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, T, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hmul_inv : Matrix.mulVec (T (q i)) c = (y - b i).ofLp := by
      rw [show c = Matrix.mulVec (T (q i))⁻¹ (y - b i).ofLp from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet_i.isUnit, Matrix.one_mulVec]
    rw [hcomb, hmat, hmul_inv]
    ext a
    simp
  exact mem_convexHull_of_exists_fintype α (q i) hα_nn hα_sum (fun k ↦ Set.mem_range_self k) hα_eq

end SimplexBallHelper

section ExampleOne

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Input coupling matrix `B` for the 3-dimensional, 4-control system in Section 5.1 Example 1. -/
def threeDimFourControlMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
    if (i : ℕ) = (j : ℕ) then 1 else if j = 3 then -1 else 0

/-- Definitional unfolding of `threeDimFourControlMatrix`. -/
theorem threeDimFourControlMatrix_def :
    threeDimFourControlMatrix =
      Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
        if (i : ℕ) = (j : ℕ) then 1 else if j = 3 then -1 else 0 := rfl

@[simp, grind =]
theorem threeDimFourControlMatrix_apply (i : Fin 3) (j : Fin 4) :
    threeDimFourControlMatrix i j =
      if (i : ℕ) = (j : ℕ) then 1 else if j = 3 then -1 else 0 := rfl

/-- The 3-dimensional linear control vector field `f(x, u) = -x + B u` with 4 controls. -/
noncomputable def threeDimFourControlField
    (u : EuclideanSpace ℝ (Fin 4)) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -x + threeDimFourControlMatrix.toEuclideanLin u

/-- Definitional unfolding of `threeDimFourControlField`. -/
theorem threeDimFourControlField_def :
    threeDimFourControlField = fun u x ↦ -x + threeDimFourControlMatrix.toEuclideanLin u := rfl

@[simp, grind =]
theorem threeDimFourControlField_apply
    (u : EuclideanSpace ℝ (Fin 4)) (x : EuclideanSpace ℝ (Fin 3)) :
    threeDimFourControlField u x = -x + threeDimFourControlMatrix.toEuclideanLin u := rfl

/-- Admissible control set for Example 1: nonnegative coordinates with at most one nonzero entry. -/
def threeDimFourControlAdmissible : Set (EuclideanSpace ℝ (Fin 4)) :=
  {u | (∀ i : Fin 4, 0 ≤ u.ofLp i) ∧
    ∀ i₁ i₂ : Fin 4, u.ofLp i₁ ≠ 0 → u.ofLp i₂ ≠ 0 → i₁ = i₂}

/-- Definitional unfolding of `threeDimFourControlAdmissible`. -/
theorem threeDimFourControlAdmissible_def :
    threeDimFourControlAdmissible =
      {u | (∀ i : Fin 4, 0 ≤ u.ofLp i) ∧
        ∀ i₁ i₂ : Fin 4, u.ofLp i₁ ≠ 0 → u.ofLp i₂ ≠ 0 → i₁ = i₂} := rfl

@[simp, grind =]
theorem mem_threeDimFourControlAdmissible_iff {u : EuclideanSpace ℝ (Fin 4)} :
    u ∈ threeDimFourControlAdmissible ↔
      (∀ i : Fin 4, 0 ≤ u.ofLp i) ∧
        ∀ i₁ i₂ : Fin 4, u.ofLp i₁ ≠ 0 → u.ofLp i₂ ≠ 0 → i₁ = i₂ := Iff.rfl

/-- The four sequences of admissible constant controls `u_{i, j} = (i + 1) e_j` (`j : Fin 4`). -/
noncomputable def threeDimFourControlSeq (i : ℕ) (j : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single j ((i + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `threeDimFourControlSeq`. -/
theorem threeDimFourControlSeq_def :
    threeDimFourControlSeq = fun i j ↦ EuclideanSpace.single j ((i + 1 : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem threeDimFourControlSeq_apply (i : ℕ) (j : Fin 4) :
    threeDimFourControlSeq i j = EuclideanSpace.single j ((i + 1 : ℕ) : ℝ) := rfl

/-- Every `threeDimFourControlSeq i j` lies in `threeDimFourControlAdmissible`. -/
theorem threeDimFourControlSeq_mem_admissible (i : ℕ) (j : Fin 4) :
    threeDimFourControlSeq i j ∈ threeDimFourControlAdmissible := by
  rw [mem_threeDimFourControlAdmissible_iff]
  refine ⟨fun k ↦ ?_, fun i₁ i₂ h₁ h₂ ↦ ?_⟩
  · simp only [threeDimFourControlSeq_apply, PiLp.ofLp_single, Pi.single_apply]
    split_ifs <;> positivity
  · simp only [threeDimFourControlSeq_apply, PiLp.ofLp_single, Pi.single_apply] at h₁ h₂
    have hi₁ : i₁ = j := by by_contra hne; simp [hne] at h₁
    have hi₂ : i₂ = j := by by_contra hne; simp [hne] at h₂
    exact hi₁.trans hi₂.symm

private def finFourEquivOptionFinThree : Fin 4 ≃ Option (Fin 3) where
  toFun
    | 0 => some 0
    | 1 => some 1
    | 2 => some 2
    | 3 => none
  invFun
    | some 0 => 0
    | some 1 => 1
    | some 2 => 2
    | none => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv
    | none => rfl
    | some x => by fin_cases x <;> rfl

private lemma threeDimFourControlField_eq_add_smul (i : ℕ) (j : Fin 4)
    (x : EuclideanSpace ℝ (Fin 3)) :
    threeDimFourControlField (threeDimFourControlSeq i j) x =
      -x + ((i + 1 : ℕ) : ℝ) • additiveDirBasis (finFourEquivOptionFinThree j) := by
  rw [threeDimFourControlField_apply, threeDimFourControlSeq_apply]
  have hsingle : EuclideanSpace.single j ((i + 1 : ℕ) : ℝ) =
      ((i + 1 : ℕ) : ℝ) • EuclideanSpace.single j (1 : ℝ) := by
    ext a
    simp [PiLp.single_apply]
  rw [hsingle, map_smul]
  congr 2
  fin_cases j <;> ext a <;> fin_cases a <;>
    simp [finFourEquivOptionFinThree, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Fin.sum_univ_three, PiLp.ofLp_single]

/-- Positive witness for Example 1: for every `u`, `threeDimFourControlField u` is contractive with
respect to the constant Euclidean metric `1` at rate `2`. -/
theorem isContractionMetric_threeDimFourControlField_const_one (u : EuclideanSpace ℝ (Fin 4)) :
    IsContractionMetric (threeDimFourControlField u)
      (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 2 := by
  have hfun : threeDimFourControlField u =
      fun x ↦ (-1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin x +
        threeDimFourControlMatrix.toEuclideanLin u := by
    ext x i
    simp [threeDimFourControlField_apply, Matrix.toEuclideanLin]
  have hcont : ContDiff ℝ 1 (threeDimFourControlField u) := by
    rw [show threeDimFourControlField u = fun x ↦ -x + threeDimFourControlMatrix.toEuclideanLin u
      from funext (threeDimFourControlField_apply u)]
    exact contDiff_id.neg.add contDiff_const
  rw [isContractionMetric_iff]
  refine ⟨hcont, contDiff_const, Matrix.isUniformlyPosDef_const Matrix.PosDef.one,
    by norm_num, fun x ↦ ?_⟩
  have hdef : Matrix.deformationMatrix (threeDimFourControlField u) x = -1 := by
    rw [hfun, Matrix.deformationMatrix_affine]
  rw [Matrix.riemannianContractOp_const_metric, hdef, Matrix.transpose_neg, Matrix.transpose_one,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul]
  rw [← two_smul ℝ (-1 : Matrix (Fin 3) (Fin 3) ℝ), smul_neg]

/-- `threeDimFourControlField` is uniformly contractive on `threeDimFourControlAdmissible`
(in fact on all of `EuclideanSpace ℝ (Fin 4)`) with respect to the constant metric `1`. -/
theorem isUniformlyContractiveOn_threeDimFourControlField_const_one :
    IsUniformlyContractiveOn threeDimFourControlField threeDimFourControlAdmissible
      (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 2 := by
  rw [isUniformlyContractiveOn_iff]
  refine ⟨contDiff_const, Matrix.isUniformlyPosDef_const Matrix.PosDef.one, by norm_num,
    fun u _ ↦ ?_⟩
  have hc := isContractionMetric_threeDimFourControlField_const_one u
  rw [isContractionMetric_iff] at hc
  exact ⟨hc.1, hc.2.2.2.2⟩

private lemma threeDimFourControlField_hball (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ i₀ : ℕ, ∃ r > 0, ∀ i ≥ i₀,
      (∀ j : Fin 4, threeDimFourControlField (threeDimFourControlSeq i j) x ≠ 0) ∧
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r ⊆
        convexHull ℝ (Set.range fun j : Fin 4 ↦
          (‖threeDimFourControlField (threeDimFourControlSeq i j) x‖)⁻¹ •
            threeDimFourControlField (threeDimFourControlSeq i j) x) := by
  let q : ℕ → Option (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun i k ↦
    (‖-x + ((i + 1 : ℕ) : ℝ) • additiveDirBasis k‖)⁻¹ •
      (-x + ((i + 1 : ℕ) : ℝ) • additiveDirBasis k)
  have hq_tend : ∀ k : Option (Fin 3),
      Filter.Tendsto (fun i ↦ q i k) Filter.atTop (nhds (unitAdditiveDir k)) := fun k ↦
    tendsto_normalized_affine_ray (additiveDirBasis k) (-x) (one_le_norm_additiveDirBasis k)
  obtain ⟨i₁, r, hr, hi₁⟩ := ball_subset_convexHull_of_tendsto_unitAdditiveDir hq_tend
  have hev_ne : ∀ᶠ i : ℕ in Filter.atTop, ∀ k : Option (Fin 3),
      -x + ((i + 1 : ℕ) : ℝ) • additiveDirBasis k ≠ 0 :=
    eventually_all.mpr fun k ↦
      eventually_add_smul_ne_zero (additiveDirBasis k) (-x) (one_le_norm_additiveDirBasis k)
  obtain ⟨i₂, hi₂⟩ := eventually_atTop.mp hev_ne
  refine ⟨max i₁ i₂, r, hr, fun i hi ↦ ?_⟩
  have hne_j : ∀ j : Fin 4, threeDimFourControlField (threeDimFourControlSeq i j) x ≠ 0 := by
    intro j
    rw [threeDimFourControlField_eq_add_smul]
    exact hi₂ i (le_trans (le_max_right _ _) hi) (finFourEquivOptionFinThree j)
  refine ⟨hne_j, ?_⟩
  have hrange : Set.range (q i) =
      Set.range (fun j : Fin 4 ↦
        (‖threeDimFourControlField (threeDimFourControlSeq i j) x‖)⁻¹ •
          threeDimFourControlField (threeDimFourControlSeq i j) x) := by
    ext z
    simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨finFourEquivOptionFinThree.symm k, ?_⟩
      rw [threeDimFourControlField_eq_add_smul, finFourEquivOptionFinThree.apply_symm_apply]
    · rintro ⟨j, rfl⟩
      refine ⟨finFourEquivOptionFinThree j, ?_⟩
      rw [threeDimFourControlField_eq_add_smul]
  rw [← hrange]
  exact hi₁ i (le_trans (le_max_left _ _) hi)

private lemma threeDimFourControlField_hlim (j : Fin 4) (x : EuclideanSpace ℝ (Fin 3)) :
    Filter.Tendsto
      (fun i ↦
        ‖Matrix.deformationMatrix (threeDimFourControlField (threeDimFourControlSeq i j)) x‖ /
          ‖threeDimFourControlField (threeDimFourControlSeq i j) x‖)
      Filter.atTop (nhds 0) := by
  have hJ : ∀ i : ℕ,
      ‖Matrix.deformationMatrix (threeDimFourControlField (threeDimFourControlSeq i j)) x‖ = 1 :=
    fun i ↦ by
      have hfun : threeDimFourControlField (threeDimFourControlSeq i j) =
          fun y ↦ (-1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin y +
            threeDimFourControlMatrix.toEuclideanLin (threeDimFourControlSeq i j) := by
        ext y a
        simp [threeDimFourControlField_apply, Matrix.toEuclideanLin]
      rw [hfun, Matrix.deformationMatrix_affine, norm_neg, ← Matrix.diagonal_one,
        Matrix.l2_opNorm_diagonal]
      simp
  have hnorm_tend : Filter.Tendsto
      (fun i : ℕ ↦ ‖threeDimFourControlField (threeDimFourControlSeq i j) x‖)
      Filter.atTop Filter.atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (B + ‖x‖)
    refine ⟨N, fun i hi ↦ ?_⟩
    rw [threeDimFourControlField_eq_add_smul]
    have htri := norm_sub_le (-x + ((i + 1 : ℕ) : ℝ) •
      additiveDirBasis (finFourEquivOptionFinThree j)) (-x)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), norm_neg] at htri
    have h1 : ((i + 1 : ℕ) : ℝ) ≤
        ((i + 1 : ℕ) : ℝ) * ‖additiveDirBasis (finFourEquivOptionFinThree j)‖ :=
      le_mul_of_one_le_right (by positivity) (one_le_norm_additiveDirBasis _)
    have hB : B + ‖x‖ < ((i + 1 : ℕ) : ℝ) :=
      hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hi)
    linarith
  have hinv : Filter.Tendsto
      (fun i : ℕ ↦ (‖threeDimFourControlField (threeDimFourControlSeq i j) x‖)⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hnorm_tend
  refine hinv.congr' ?_
  filter_upwards with i
  rw [hJ i, one_div]

/-- Main conclusion of Example 1: any Riemannian metric field making `threeDimFourControlField`
contractive along the four sequences `threeDimFourControlSeq` must be constant. -/
theorem threeDimFourControlField_metric_const
    {M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hcon : ∀ (i : ℕ) (j : Fin 4),
      ∃ β : ℝ, IsContractionMetric (threeDimFourControlField (threeDimFourControlSeq i j)) M β) :
    ∀ x y : EuclideanSpace ℝ (Fin 3), M x = M y :=
  const_metric_of_asymptotic_isContractionMetric threeDimFourControlField_hball
    threeDimFourControlField_hlim hcon

/-- Admissible-input version of Example 1: any Riemannian metric field making
`threeDimFourControlField u` contractive for all admissible controls `u` (nonnegative with at most
one nonzero coordinate) must be constant. -/
theorem threeDimFourControlField_admissible_metric_const
    {M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hcon : ∀ u ∈ threeDimFourControlAdmissible,
      ∃ β : ℝ, IsContractionMetric (threeDimFourControlField u) M β) :
    ∀ x y : EuclideanSpace ℝ (Fin 3), M x = M y :=
  threeDimFourControlField_metric_const fun i j ↦
    hcon (threeDimFourControlSeq i j) (threeDimFourControlSeq_mem_admissible i j)

/-- Sharpness witness for Example 1: a concrete non-constant uniformly positive definite `C¹`
metric `M(x) = (1 + x₀^2) • 1` cannot be a contraction metric for all admissible controls. -/
theorem threeDimFourControlField_nonconst_metric_not_contractive :
    let M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun x ↦ (1 + (x.ofLp 0) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    ∃ u ∈ threeDimFourControlAdmissible,
      ∀ β : ℝ, ¬ IsContractionMetric (threeDimFourControlField u) M β := by
  intro M
  by_contra! h
  have heq := threeDimFourControlField_admissible_metric_const h 0
    (EuclideanSpace.single 0 (1 : ℝ))
  have h00 := congrFun (congrFun heq 0) 0
  simp [M] at h00

end ExampleOne

section ExampleTwo

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The `n + 1` sequences of constant additive inputs `c_{i, j} = (i + 1) • additiveDirBasis j`
used in Section 5.1 Example 2. -/
noncomputable def additiveInputSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ℕ) (j : Option ι) : EuclideanSpace ℝ ι :=
  ((i + 1 : ℕ) : ℝ) • additiveDirBasis j

/-- Definitional unfolding of `additiveInputSeq`. -/
theorem additiveInputSeq_def {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (additiveInputSeq : ℕ → Option ι → EuclideanSpace ℝ ι) =
      fun i j ↦ ((i + 1 : ℕ) : ℝ) • additiveDirBasis j := rfl

@[simp, grind =]
theorem additiveInputSeq_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ℕ) (j : Option ι) :
    additiveInputSeq i j = ((i + 1 : ℕ) : ℝ) • additiveDirBasis j := rfl

/-- In any nonempty dimension, `‖additiveInputSeq i j‖ → ∞` as `i → ∞`. -/
theorem tendsto_norm_additiveInputSeq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (j : Option ι) :
    Filter.Tendsto (fun i ↦ ‖additiveInputSeq i j‖) Filter.atTop Filter.atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine ⟨N, fun i hi ↦ ?_⟩
  rw [additiveInputSeq_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ((i + 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * ‖additiveDirBasis j‖ :=
    le_mul_of_one_le_right (by positivity) (one_le_norm_additiveDirBasis j)
  have hB : B < ((i + 1 : ℕ) : ℝ) := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hi)
  linarith

/-- **Example 2 / Theorem `thm: all c implies constant M`**: if `x' = f x + c` is contractive
with respect to `M` for every constant additive input `c : EuclideanSpace ℝ ι`, then `M` must be
constant. -/
theorem const_metric_of_all_const_additive_inputs
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hcon : ∀ c : EuclideanSpace ℝ ι, ∃ β : ℝ, IsContractionMetric (fun x ↦ f x + c) M β) :
    ∀ x y : EuclideanSpace ℝ ι, M x = M y := by
  by_cases hι : IsEmpty ι
  · intro x y
    exact Subsingleton.elim (M x) (M y)
  · have hne : Nonempty ι := not_isEmpty_iff.mp hι
    have hball : ∀ x : EuclideanSpace ℝ ι, ∃ i₀ : ℕ, ∃ r > 0, ∀ i ≥ i₀,
        (∀ j : Option ι, f x + additiveInputSeq i j ≠ 0) ∧
        Metric.ball (0 : EuclideanSpace ℝ ι) r ⊆
          convexHull ℝ (Set.range fun j : Option ι ↦
            (‖f x + additiveInputSeq i j‖)⁻¹ • (f x + additiveInputSeq i j)) := by
      intro x
      let q : ℕ → Option ι → EuclideanSpace ℝ ι := fun i j ↦
        (‖f x + additiveInputSeq i j‖)⁻¹ • (f x + additiveInputSeq i j)
      have hq_tend : ∀ j : Option ι,
          Filter.Tendsto (fun i ↦ q i j) Filter.atTop (nhds (unitAdditiveDir j)) := fun j ↦ by
        change Filter.Tendsto
            (fun i ↦ ‖f x + additiveInputSeq i j‖⁻¹ • (f x + additiveInputSeq i j))
            Filter.atTop
            (nhds (‖(additiveDirBasis j : EuclideanSpace ℝ ι)‖⁻¹ • additiveDirBasis j))
        simpa only [additiveInputSeq_apply] using
          tendsto_normalized_affine_ray (additiveDirBasis j) (f x) (one_le_norm_additiveDirBasis j)
      obtain ⟨i₁, r, hr, hi₁⟩ := ball_subset_convexHull_of_tendsto_unitAdditiveDir hq_tend
      have hev_ne : ∀ᶠ i : ℕ in Filter.atTop, ∀ j : Option ι,
          f x + additiveInputSeq i j ≠ 0 :=
        eventually_all.mpr fun j ↦ by
          simpa only [additiveInputSeq_apply] using
            eventually_add_smul_ne_zero (additiveDirBasis j) (f x) (one_le_norm_additiveDirBasis j)
      obtain ⟨i₂, hi₂⟩ := eventually_atTop.mp hev_ne
      refine ⟨max i₁ i₂, r, hr, fun i hi ↦ ?_⟩
      exact ⟨fun j ↦ hi₂ i (le_trans (le_max_right _ _) hi) j,
        hi₁ i (le_trans (le_max_left _ _) hi)⟩
    have hlim : ∀ (j : Option ι) (x : EuclideanSpace ℝ ι),
        Filter.Tendsto
          (fun i ↦ ‖Matrix.deformationMatrix (fun y ↦ f y + additiveInputSeq i j) x‖ /
            ‖f x + additiveInputSeq i j‖)
          Filter.atTop (nhds 0) := by
      intro j x
      have hJ : ∀ i : ℕ,
          Matrix.deformationMatrix (fun y ↦ f y + additiveInputSeq i j) x =
            Matrix.deformationMatrix f x := fun i ↦ by
        rw [Matrix.deformationMatrix_def, Matrix.deformationMatrix_def, fderiv_add_const]
      have hnorm_tend : Filter.Tendsto
          (fun i : ℕ ↦ ‖f x + additiveInputSeq i j‖) Filter.atTop Filter.atTop := by
        refine tendsto_atTop_atTop.mpr fun B ↦ ?_
        obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_norm_additiveInputSeq j)) (B + ‖f x‖)
        refine ⟨N, fun i hi ↦ ?_⟩
        have htri := norm_sub_le (f x + additiveInputSeq i j) (f x)
        rw [add_sub_cancel_left] at htri
        linarith [hN i hi]
      have hdiv_tend : Filter.Tendsto
          (fun i : ℕ ↦ ‖Matrix.deformationMatrix f x‖ / ‖f x + additiveInputSeq i j‖)
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hnorm_tend
      exact hdiv_tend.congr fun i ↦ by rw [hJ i]
    exact const_metric_of_asymptotic_isContractionMetric
      (f := fun (c : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) ↦ f y + c)
      (u := additiveInputSeq) (M := M) hball hlim (fun i j ↦ hcon (additiveInputSeq i j))

/-- Contrapositive formulation (`thm: all c implies constant M`): if `x' = f x` is contractive
with respect to a non-constant metric `M`, then there exists a nonzero constant additive input
`c` such that `x' = f x + c` is not contractive with respect to `M`. -/
theorem exists_not_isContractionMetric_add_const_of_nonconst
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β₀ : ℝ}
    (hf : IsContractionMetric f M β₀)
    (hnonconst : ∃ x y : EuclideanSpace ℝ ι, M x ≠ M y) :
    ∃ c : EuclideanSpace ℝ ι, c ≠ 0 ∧ ∀ β : ℝ, ¬ IsContractionMetric (fun x ↦ f x + c) M β := by
  by_contra! h
  have hall : ∀ c : EuclideanSpace ℝ ι,
      ∃ β : ℝ, IsContractionMetric (fun x ↦ f x + c) M β := by
    intro c
    by_cases hc : c = 0
    · refine ⟨β₀, ?_⟩
      simpa only [hc, add_zero] using hf
    · exact h c hc
  obtain ⟨x, y, hxy⟩ := hnonconst
  exact hxy (const_metric_of_all_const_additive_inputs hall x y)

end ExampleTwo

section Witnesses

open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

/-- Positive witness for Example 2 on `EuclideanSpace ℝ (Fin 2)`: `f(x) = -x` remains
contractive with respect to the constant metric `1` at rate `2` for every additive shift `c`. -/
theorem isContractionMetric_neg_id_add_const_fin_two (c : EuclideanSpace ℝ (Fin 2)) :
    IsContractionMetric (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x + c)
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 2 := by
  rw [isContractionMetric_iff]
  refine ⟨contDiff_id.neg.add contDiff_const, contDiff_const,
    Matrix.isUniformlyPosDef_const Matrix.PosDef.one, by norm_num, fun x ↦ ?_⟩
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y + c) =
      fun y ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y + c := by
    ext y i
    simp [Matrix.toEuclideanLin]
  have hdef : Matrix.deformationMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y + c) x = -1 := by
    rw [hfun, Matrix.deformationMatrix_affine]
  rw [Matrix.riemannianContractOp_const_metric, hdef, Matrix.transpose_neg, Matrix.transpose_one,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul]
  rw [← two_smul ℝ (-1 : Matrix (Fin 2) (Fin 2) ℝ), smul_neg]

/-- Non-vacuity and sharpness witness for `exists_not_isContractionMetric_add_const_of_nonconst`
on `EuclideanSpace ℝ (Fin 2)`: `f(x) = -x` is contractive at rate `1` with respect to the
non-constant metric `M(x) = (1 + (1 / 2) * exp (-‖x‖ ^ 2)) • 1`, and consequently fails to
contract wrt `M` for some nonzero constant input `c`. -/
theorem exists_not_isContractionMetric_neg_id_add_const_nonconst_fin_two :
    let M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ (1 + (1 / 2 : ℝ) * Real.exp (-‖x‖ ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    IsContractionMetric (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) M 1 ∧
      ∃ c : EuclideanSpace ℝ (Fin 2), c ≠ 0 ∧
        ∀ β : ℝ, ¬ IsContractionMetric (fun x ↦ -x + c) M β := by
  intro M
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + (1 / 2 : ℝ) * Real.exp (-‖x‖ ^ 2)
  have hφ_c1 : ContDiff ℝ 1 φ :=
    contDiff_const.add (contDiff_const.mul ((contDiff_norm_sq ℝ).neg.exp))
  have hM_c1 : ContDiff ℝ 1 M := hφ_c1.smul contDiff_const
  have hM_pd : Matrix.IsUniformlyPosDef M := by
    rw [Matrix.isUniformlyPosDef_iff]
    refine ⟨fun x ↦ (Matrix.isSymm_one).smul (φ x), 1, zero_lt_one, fun x v ↦ ?_⟩
    have hφ_ge1 : 1 ≤ φ x := by
      simp only [φ]
      linarith [Real.exp_pos (-‖x‖ ^ 2)]
    rw [one_mul, map_smul, LinearMap.smul_apply, inner_smul_right,
      show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v by
        simp [Matrix.toEuclideanLin],
      real_inner_self_eq_norm_sq]
    exact le_mul_of_one_le_left (sq_nonneg _) hφ_ge1
  have hcon : IsContractionMetric (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) M 1 := by
    rw [isContractionMetric_iff]
    refine ⟨contDiff_id.neg, hM_c1, hM_pd, zero_lt_one, fun x ↦ ?_⟩
    have hdef : Matrix.deformationMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) x = -1 := by
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) =
          fun y ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y + 0 := by
        ext y i
        simp [Matrix.toEuclideanLin]
      rw [hfun, Matrix.deformationMatrix_affine]
    have hderiv_φ : HasFDerivAt φ ((-(Real.exp (-‖x‖ ^ 2))) • (innerSL ℝ x)) x := by
      have hns := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have hadd := (hasFDerivAt_const (1 : ℝ) x).add (hns.neg.exp.const_mul (1 / 2 : ℝ))
      convert hadd using 1
      ext v
      simp only [zero_add, smul_apply, neg_apply, Pi.neg_apply, nsmul_eq_mul, smul_eq_mul]
      ring
    have hderiv_M : HasFDerivAt M
        (ContinuousLinearMap.smulRight (-(Real.exp (-‖x‖ ^ 2)) • innerSL ℝ x)
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) x :=
      hderiv_φ.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hdir : Matrix.metricDirDeriv M (-x) x =
        (‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.metricDirDeriv_def, hderiv_M.fderiv, ContinuousLinearMap.smulRight_apply,
        smul_apply, show (innerSL ℝ x) (-x) = ⟪x, -x⟫_ℝ from rfl, inner_neg_right,
        real_inner_self_eq_norm_sq, smul_eq_mul]
      congr 1
      ring
    rw [Matrix.riemannianContractOp_def, hdef, hdir, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, one_smul]
    have hexp_le : ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) ≤ 1 := by
      have h1 : ‖x‖ ^ 2 + 1 ≤ Real.exp (‖x‖ ^ 2) := Real.add_one_le_exp (‖x‖ ^ 2)
      have h2 : ‖x‖ ^ 2 ≤ Real.exp (‖x‖ ^ 2) := by linarith
      rw [Real.exp_neg]
      exact mul_inv_le_one_of_le₀ h2 (Real.exp_pos _).le
    have hφ_ge1 : 1 ≤ φ x := by simp only [φ]; linarith [Real.exp_pos (-‖x‖ ^ 2)]
    have hbound : ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) ≤ φ x := hexp_le.trans hφ_ge1
    rw [Matrix.le_iff]
    have hmat_eq : -M x - (-(M x) + -(M x) +
        (‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (φ x - ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp only [M, φ]
      ext i j
      by_cases hij : i = j
      · simp [hij]; ring
      · simp [hij]
    rw [hmat_eq]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hbound)
  have hnonconst : ∃ x y : EuclideanSpace ℝ (Fin 2), M x ≠ M y := by
    refine ⟨0, EuclideanSpace.single 0 (1 : ℝ), fun h ↦ ?_⟩
    have h00 := congrFun (congrFun h 0) 0
    have hnorm1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [PiLp.norm_single]
    simp only [M, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      Real.exp_zero, mul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, hnorm1,
      one_pow] at h00
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact ⟨hcon, exists_not_isContractionMetric_add_const_of_nonconst hcon hnonconst⟩

/-- Joint non-vacuity witness for `const_metric_of_asymptotic_contraction` on
`EuclideanSpace ℝ (Fin 3)`: `threeDimFourControlField` with `threeDimFourControlSeq` and `M = 1`
satisfies every hypothesis (`hM_c1`, `hM_symm`, `hball`, `hlim`, `hcon`). -/
theorem const_metric_of_asymptotic_contraction_witness_fin_three :
    let M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    ContDiff ℝ 1 M ∧ (∀ x, (M x).IsSymm) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), ∃ i₀ : ℕ, ∃ r > 0, ∀ i ≥ i₀,
        (∀ j : Fin 4, threeDimFourControlField (threeDimFourControlSeq i j) x ≠ 0) ∧
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r ⊆
          convexHull ℝ (Set.range fun j : Fin 4 ↦
            (‖threeDimFourControlField (threeDimFourControlSeq i j) x‖)⁻¹ •
              threeDimFourControlField (threeDimFourControlSeq i j) x)) ∧
      (∀ (j : Fin 4) (x : EuclideanSpace ℝ (Fin 3)),
        Filter.Tendsto
          (fun i ↦
            ‖Matrix.deformationMatrix
                (threeDimFourControlField (threeDimFourControlSeq i j)) x‖ /
              ‖threeDimFourControlField (threeDimFourControlSeq i j) x‖)
          Filter.atTop (nhds 0)) ∧
      (∀ (i : ℕ) (j : Fin 4) (x : EuclideanSpace ℝ (Fin 3)),
        Matrix.riemannianContractOp M (threeDimFourControlField (threeDimFourControlSeq i j)) x ≤
          0) := by
  refine ⟨contDiff_const, fun _ ↦ Matrix.isSymm_one, threeDimFourControlField_hball,
    threeDimFourControlField_hlim, fun i j x ↦ ?_⟩
  have hc := isContractionMetric_threeDimFourControlField_const_one (threeDimFourControlSeq i j)
  rw [isContractionMetric_iff] at hc
  have hle := hc.2.2.2.2 x
  have hneg : -((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ≤ 0 := by
    rw [Matrix.le_iff, sub_neg_eq_add, zero_add]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  exact hle.trans hneg

end Witnesses

end Papers.arxiv_2310_03241
