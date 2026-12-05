module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yin, Bayu Jayawardhana, Stephan Trenn,
   "Contraction analysis of time-varying DAE systems via auxiliary ODE systems",
   arXiv:2312.06180 (v1), https://arxiv.org/abs/2312.06180. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LogarithmicNorm

/-!
# Matrix Measures and Block $p$-Norm Inequalities

Formalizes the matrix measure (logarithmic norm) formulas of Section II and the block vector and
block matrix induced $\ell^p$-norm inequalities used in
the proofs of Proposition III.1 and Proposition III.3 (including Footnotes 1 and 2) of Yin,
Jayawardhana, and Trenn (*Contraction analysis of time-varying DAE systems via auxiliary ODE
systems*, arXiv:2312.06180v1):

1. **Matrix measure right-hand limit and explicit formulas**:
   the right-hand limit definition $\mu_p(A) = \lim_{h \to 0^+} (\|I + h A\|_p - 1)/h$
   (`tendsto_lpLogNorm_nhdsGT`, `tendsto_norm_one_add_smul_toLpCLM_nhdsGT`), the induced $\ell^1$
   matrix operator norm (`norm_toLpCLM_one_eq_sup'`), the $\ell^1$ matrix measure column-sum
   formula $\mu_1(A) = \max_j (a_{jj} + \sum_{i \ne j} |a_{ij}|)$ (`lpLogNorm_one_eq_sup'`),
   transpose duality $\mu_1(A) = \mu_\infty(A^\top)$ (`lpLogNorm_one_eq_lpLogNorm_top_transpose`),
   and upper-bound and strict upper-bound criteria for $\mu_1$, $\mu_\infty$, and $\mu_2$
   (`lpLogNorm_one_le_iff`, `lpLogNorm_one_lt_iff`, `lpLogNorm_top_le_iff`,
   `lpLogNorm_two_le_iff_inner_le`).
2. **Block vector $\ell^p$ norm identities and inequalities**:
   exact norm preservation under zero padding
   $\|\begin{bmatrix} w \\ 0 \end{bmatrix}\|_p = \|w\|_p$ and
   $\|\begin{bmatrix} 0 \\ z \end{bmatrix}\|_p = \|z\|_p$
   (`norm_toLp_sumElim_zero_right`, `norm_toLp_sumElim_zero_left`), component lower bounds
   $\|w\|_p \le \|\begin{bmatrix} w \\ z \end{bmatrix}\|_p$ and
   $\|z\|_p \le \|\begin{bmatrix} w \\ z \end{bmatrix}\|_p$
   (`norm_toLp_left_le_norm_toLp_sumElim`, `norm_toLp_right_le_norm_toLp_sumElim`), block triangle
   inequality (`norm_toLp_sumElim_le_add`), componentwise domination (`norm_toLp_sumElim_mono`),
   and partial scalar dilation monotonicity
   $\|\begin{bmatrix} w \\ z \end{bmatrix}\|_p \le \|\begin{bmatrix} c w \\ z \end{bmatrix}\|_p$
   for $c \ge 1$ (`norm_toLp_sumElim_le_of_one_le_smul_left`).
3. **Block matrix induced $\ell^p$ norm inequalities (Footnotes 1 and 2)**:
   action of $\begin{bmatrix} M & 0 \\ N & 0 \end{bmatrix}$ on block vectors
   (`fromBlocks_zero_right_mulVec_sumElim`), the stacked column operator bound
   (`norm_toLp_sumElim_mulVec_le_norm_fromBlocks_zero_right`), and the block operator norm
   inequalities $\|M\|_p \le \|\begin{bmatrix} M & 0 \\ N & 0 \end{bmatrix}\|_p$,
   $\|N\|_p \le \|\begin{bmatrix} M & 0 \\ N & 0 \end{bmatrix}\|_p$, and
   $\|\begin{bmatrix} M & 0 \\ 0 & 0 \end{bmatrix}\|_p = \|M\|_p$
   (`norm_toLpCLM_topLeft_le_fromBlocks_zero_right`,
   `norm_toLpCLM_bottomLeft_le_fromBlocks_zero_right`,
   `norm_toLpCLM_fromBlocks_zero_eq`).

## Main declarations

* `Papers.arxiv_2312_06180.tendsto_lpLogNorm_nhdsGT`,
  `Papers.arxiv_2312_06180.tendsto_norm_one_add_smul_toLpCLM_nhdsGT`,
  `Papers.arxiv_2312_06180.norm_toLpCLM_one_eq_sup'`,
  `Papers.arxiv_2312_06180.lpLogNorm_one_eq_sup'`,
  `Papers.arxiv_2312_06180.lpLogNorm_one_eq_lpLogNorm_top_transpose`,
  `Papers.arxiv_2312_06180.lpLogNorm_one_le_iff`,
  `Papers.arxiv_2312_06180.lpLogNorm_one_lt_iff`,
  `Papers.arxiv_2312_06180.lpLogNorm_top_le_iff`,
  `Papers.arxiv_2312_06180.lpLogNorm_two_le_iff_inner_le`.
* `Papers.arxiv_2312_06180.norm_toLp_sumElim_zero_right`,
  `Papers.arxiv_2312_06180.norm_toLp_sumElim_zero_left`,
  `Papers.arxiv_2312_06180.norm_toLp_left_le_norm_toLp_sumElim`,
  `Papers.arxiv_2312_06180.norm_toLp_right_le_norm_toLp_sumElim`,
  `Papers.arxiv_2312_06180.norm_toLp_sumElim_le_add`,
  `Papers.arxiv_2312_06180.norm_toLp_sumElim_mono`,
  `Papers.arxiv_2312_06180.norm_toLp_sumElim_le_of_one_le_smul_left`.
* `Papers.arxiv_2312_06180.fromBlocks_zero_right_mulVec_sumElim`,
  `Papers.arxiv_2312_06180.norm_toLp_sumElim_mulVec_le_norm_fromBlocks_zero_right`,
  `Papers.arxiv_2312_06180.norm_toLpCLM_topLeft_le_fromBlocks_zero_right`,
  `Papers.arxiv_2312_06180.norm_toLpCLM_bottomLeft_le_fromBlocks_zero_right`,
  `Papers.arxiv_2312_06180.norm_toLpCLM_fromBlocks_zero_eq`.

## Source correspondence

* `ieeecolor.tex` (`arXiv:2312.06180v1`):
  - Matrix measure definition `\label{mm}` and explicit formulas `\label{mm1}` for
    $p = 1, 2, \infty$ (lines 207–223) ↔ `tendsto_lpLogNorm_nhdsGT`,
    `tendsto_norm_one_add_smul_toLpCLM_nhdsGT`, `norm_toLpCLM_one_eq_sup'`,
    `lpLogNorm_one_eq_sup'`, `lpLogNorm_one_eq_lpLogNorm_top_transpose`, `lpLogNorm_one_le_iff`,
    `lpLogNorm_one_lt_iff`, `lpLogNorm_top_le_iff`, `lpLogNorm_two_le_iff_inner_le` (together with
    `Matrix.lpLogNorm_two_eq_half_maxEigenvalue` and `Matrix.lpLogNorm_top_eq_sup'` in
    `PaperLib.Analysis.ODE.LogarithmicNorm`).
  - Block vector $\ell^p$-norm properties used in the proof of Proposition III.1 (lines 419–427
    and 537–552) ↔ `norm_toLp_sumElim_zero_right`, `norm_toLp_sumElim_zero_left`,
    `norm_toLp_left_le_norm_toLp_sumElim`, `norm_toLp_right_le_norm_toLp_sumElim`,
    `norm_toLp_sumElim_le_add`, `norm_toLp_sumElim_mono`,
    `norm_toLp_sumElim_le_of_one_le_smul_left`.
  - Block matrix operator-norm bounds in Footnote 1 (`\label{pf14}` → `\label{pf15}`, line 513)
    and Footnote 2 (line 728) ↔ `fromBlocks_zero_right_mulVec_sumElim`,
    `norm_toLp_sumElim_mulVec_le_norm_fromBlocks_zero_right`,
    `norm_toLpCLM_topLeft_le_fromBlocks_zero_right`,
    `norm_toLpCLM_bottomLeft_le_fromBlocks_zero_right`,
    `norm_toLpCLM_fromBlocks_zero_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06180

open Filter Function MeasureTheory Matrix Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Matrix measure right-hand limit and explicit formulas -/

private lemma nontrivial_withLp' {n : Type*} [Nonempty n] (p : ℝ≥0∞) :
    Nontrivial (WithLp p (n → ℝ)) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact ⟨0, WithLp.toLp p (fun _ ↦ 1), fun h ↦
    zero_ne_one (congrArg (fun x : WithLp p (n → ℝ) ↦ x.ofLp i₀) h)⟩

private lemma norm_withLp_one {n : Type*} [Fintype n] (x : WithLp 1 (n → ℝ)) :
    ‖x‖ = ∑ i : n, |x.ofLp i| := by
  simpa [Real.norm_eq_abs] using PiLp.norm_eq_sum (p := 1) (by simp) x

section MatrixMeasure
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Right-hand limit characterization of the matrix measure**: on a nonempty
finite index type, $\mu_p(A) = \lim_{h \to 0^+} \frac{\|I + h A\|_p - 1}{h}$ in operator norm
on `WithLp p (n → ℝ)`. -/
theorem tendsto_lpLogNorm_nhdsGT [Nonempty n] (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix n n ℝ) :
    Tendsto
      (fun h : ℝ ↦
        (‖(1 : WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ)) + h • Matrix.toLpCLM p A‖ - 1) / h)
      (𝓝[>] 0) (𝓝 (Matrix.lpLogNorm p A)) := by
  have : Nontrivial (WithLp p (n → ℝ)) := nontrivial_withLp' p
  rw [lpLogNorm_def]
  exact ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT (toLpCLM p A)

/-- **Matrix-level right-hand limit characterization of the matrix measure**:
$\mu_p(A) = \lim_{h \to 0^+} \frac{\|\mathrm{toLpCLM}_p(1 + h A)\| - 1}{h}$. -/
theorem tendsto_norm_one_add_smul_toLpCLM_nhdsGT [Nonempty n] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Matrix n n ℝ) :
    Tendsto (fun h : ℝ ↦ (‖Matrix.toLpCLM p ((1 : Matrix n n ℝ) + h • A)‖ - 1) / h)
      (𝓝[>] 0) (𝓝 (Matrix.lpLogNorm p A)) :=
  (tendsto_lpLogNorm_nhdsGT p A).congr fun h ↦ by
    rw [toLpCLM_add, toLpCLM_one, toLpCLM_smul]

/-- **Induced $\ell^1$ matrix operator norm column-sum formula**: on a nonempty finite index type,
$\|A\|_1 = \max_j \sum_i |A_{ij}|$. -/
theorem norm_toLpCLM_one_eq_sup' [Nonempty n] (A : Matrix n n ℝ) :
    ‖Matrix.toLpCLM 1 A‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i : n, |A i j|) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i : n, |A i j|)
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hM_nn : 0 ≤ M :=
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg (A i j₀)).trans
      (Finset.le_sup' (fun j ↦ ∑ i : n, |A i j|) (Finset.mem_univ j₀))
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hM_nn fun x ↦ ?_) ?_
  · rw [norm_withLp_one, norm_withLp_one, Finset.mul_sum]
    calc ∑ i : n, |(toLpCLM 1 A x).ofLp i|
      _ = ∑ i : n, |∑ j : n, A i j * x.ofLp j| := by
          simp [toLpCLM_apply, mulVec, dotProduct]
      _ ≤ ∑ i : n, ∑ j : n, |A i j * x.ofLp j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : n, ∑ i : n, |A i j * x.ofLp j| := Finset.sum_comm
      _ = ∑ j : n, (∑ i : n, |A i j|) * |x.ofLp j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ abs_mul (A i j) (x.ofLp j)
      _ ≤ ∑ j : n, M * |x.ofLp j| :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right
              (Finset.le_sup' (fun k ↦ ∑ i : n, |A i k|) (Finset.mem_univ j))
              (abs_nonneg _)
  · obtain ⟨j_max, _, hj_max⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ∑ i : n, |A i j|)
    let e : WithLp 1 (n → ℝ) := PiLp.single 1 j_max 1
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hAe : ∀ i : n, (toLpCLM 1 A e).ofLp i = A i j_max := fun i ↦ by
      simp [e, toLpCLM_apply]
    have hAe_norm : ‖toLpCLM 1 A e‖ = M := by
      rw [norm_withLp_one]
      simp only [hAe]
      exact hj_max.symm
    have hle := (toLpCLM 1 A).le_opNorm e
    rwa [hAe_norm, he_norm, mul_one] at hle

/-- **$\ell^1$ matrix measure column-sum formula** (`\label{mm1}` for $p = 1$): on a nonempty
finite index type,
$\mu_1(A) = \max_j \bigl(A_{jj} + \sum_{i \ne j} |A_{ij}|\bigr)$. -/
theorem lpLogNorm_one_eq_sup' [Nonempty n] (A : Matrix n n ℝ) :
    Matrix.lpLogNorm 1 A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ A j j + ∑ i ∈ Finset.univ.erase j, |A i j|) := by
  set m := Finset.univ.sup' Finset.univ_nonempty
    (fun j ↦ A j j + ∑ i ∈ Finset.univ.erase j, |A i j|)
  set B := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |A j j|)
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hB1_pos : 0 < B + 1 := by
    linarith [(abs_nonneg (A j₀ j₀)).trans
      (Finset.le_sup' (fun j ↦ |A j j|) (Finset.mem_univ j₀))]
  have hev : (fun h : ℝ ↦ (‖Matrix.toLpCLM 1 ((1 : Matrix n n ℝ) + h • A)‖ - 1) / h) =ᶠ[𝓝[>] 0]
      fun _ ↦ m := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hB1_pos)] with h ⟨hh_pos, hh_lt⟩
    have hhB : h * B < 1 := by
      have hm := mul_lt_mul_of_pos_right hh_lt hB1_pos
      rw [inv_mul_cancel₀ hB1_pos.ne'] at hm
      nlinarith
    have hdiag_nn : ∀ j : n, 0 ≤ 1 + h * A j j := fun j ↦ by
      have := neg_le_of_abs_le (Finset.le_sup' (fun k ↦ |A k k|) (Finset.mem_univ j))
      nlinarith
    have hentry : ∀ i j : n,
        ((1 : Matrix n n ℝ) + h • A) i j = (if i = j then 1 else 0) + h * A i j := fun i j ↦ by
      by_cases hij : i = j <;> simp [hij]
    have hcol : ∀ j : n,
        ∑ i : n, |((1 : Matrix n n ℝ) + h • A) i j| =
          1 + h * (A j j + ∑ i ∈ Finset.univ.erase j, |A i j|) := fun j ↦ by
      simp_rw [hentry]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i ↦ |(if i = j then (1 : ℝ) else 0) + h * A i j|) (Finset.mem_univ j)]
      have hjj : |(if j = j then (1 : ℝ) else 0) + h * A j j| = 1 + h * A j j := by
        simp only [↓reduceIte]
        exact abs_of_nonneg (hdiag_nn j)
      have hoff : ∑ i ∈ Finset.univ.erase j, |(if i = j then (1 : ℝ) else 0) + h * A i j| =
          h * ∑ i ∈ Finset.univ.erase j, |A i j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp only [hij, ↓reduceIte, zero_add, abs_mul, abs_of_pos hh_pos]
      rw [hjj, hoff]
      ring
    have hsup :
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ ∑ i : n, |((1 : Matrix n n ℝ) + h • A) i j|) =
          1 + h * m := by
      simp_rw [hcol]
      obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j ↦ A j j + ∑ i ∈ Finset.univ.erase j, |A i j|)
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · have hj := Finset.le_sup'
          (fun k ↦ A k k + ∑ i ∈ Finset.univ.erase k, |A i k|) (Finset.mem_univ j)
        nlinarith
      · have hmax : 1 + h * m =
            1 + h * (A j_max j_max + ∑ i ∈ Finset.univ.erase j_max, |A i j_max|) := by
          dsimp only [m]
          rw [hj_max]
        rw [hmax]
        exact Finset.le_sup'
          (fun k ↦ 1 + h * (A k k + ∑ i ∈ Finset.univ.erase k, |A i k|))
          (Finset.mem_univ j_max)
    rw [norm_toLpCLM_one_eq_sup', hsup]
    field_simp [hh_pos.ne']
    ring
  exact tendsto_nhds_unique (tendsto_norm_one_add_smul_toLpCLM_nhdsGT 1 A)
    ((tendsto_const_nhds (x := m)).congr' hev.symm)

/-- **Transpose duality between $\mu_1$ and $\mu_\infty$**:
$\mu_1(A) = \mu_\infty(A^\top)$ for every square matrix $A \in \mathbb{R}^{n \times n}$. -/
theorem lpLogNorm_one_eq_lpLogNorm_top_transpose (A : Matrix n n ℝ) :
    Matrix.lpLogNorm 1 A = Matrix.lpLogNorm ∞ Aᵀ := by
  rcases isEmpty_or_nonempty n with h_empty | h_nonempty
  · have h1 : toLpCLM 1 A = 0 := Subsingleton.elim _ _
    have h2 : toLpCLM ∞ Aᵀ = 0 := Subsingleton.elim _ _
    simp [lpLogNorm_def, h1, h2]
  · rw [lpLogNorm_one_eq_sup', lpLogNorm_top_eq_sup']
    rfl

/-- Upper-bound criterion for the $\ell^1$ matrix measure:
$\mu_1(A) \le c \iff \forall j,\, A_{jj} + \sum_{i \ne j} |A_{ij}| \le c$. -/
theorem lpLogNorm_one_le_iff [Nonempty n] (A : Matrix n n ℝ) (c : ℝ) :
    Matrix.lpLogNorm 1 A ≤ c ↔
      ∀ j : n, A j j + ∑ i ∈ Finset.univ.erase j, |A i j| ≤ c := by
  rw [lpLogNorm_one_eq_sup', Finset.sup'_le_iff]
  simp

/-- Strict upper-bound criterion for the $\ell^1$ matrix measure:
$\mu_1(A) < c \iff \forall j,\, A_{jj} + \sum_{i \ne j} |A_{ij}| < c$. -/
theorem lpLogNorm_one_lt_iff [Nonempty n] (A : Matrix n n ℝ) (c : ℝ) :
    Matrix.lpLogNorm 1 A < c ↔
      ∀ j : n, A j j + ∑ i ∈ Finset.univ.erase j, |A i j| < c := by
  rw [lpLogNorm_one_eq_sup', Finset.sup'_lt_iff]
  simp

/-- Upper-bound criterion for the $\ell^\infty$ matrix measure:
$\mu_\infty(A) \le c \iff \forall i,\, A_{ii} + \sum_{j \ne i} |A_{ij}| \le c$. -/
theorem lpLogNorm_top_le_iff [Nonempty n] (A : Matrix n n ℝ) (c : ℝ) :
    Matrix.lpLogNorm ∞ A ≤ c ↔
      ∀ i : n, A i i + ∑ j ∈ Finset.univ.erase i, |A i j| ≤ c := by
  rw [lpLogNorm_top_eq_sup', Finset.sup'_le_iff]
  simp

/-- Upper-bound criterion for the Euclidean matrix measure $\mu_2(A)$ via the quadratic form:
$\mu_2(A) \le c \iff \forall x \in \mathbb{R}^n,\, \langle x, A x \rangle \le c \|x\|_2^2$. -/
theorem lpLogNorm_two_le_iff_inner_le [Nonempty n] (A : Matrix n n ℝ) (c : ℝ) :
    Matrix.lpLogNorm 2 A ≤ c ↔
      ∀ x : EuclideanSpace ℝ n, ⟪x, Matrix.toLpCLM 2 A x⟫_ℝ ≤ c * ‖x‖ ^ 2 := by
  constructor
  · intro hc x
    have h1 := ContinuousLinearMap.inner_le_logNorm_mul_norm_sq (toLpCLM 2 A) x
    rw [← lpLogNorm_def 2 A] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖))
  · intro hquad
    have : Nontrivial (EuclideanSpace ℝ n) := nontrivial_withLp' 2
    obtain ⟨i₀⟩ := ‹Nonempty n›
    let u₀ : EuclideanSpace ℝ n := PiLp.single 2 i₀ 1
    have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by simp [u₀]
    rw [lpLogNorm_def, ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
    refine csSup_le ⟨_, u₀, hu₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    simpa [hx1] using hquad x

end MatrixMeasure

/-! ### 2. Block vector $\ell^p$ norm identities and inequalities -/

section BlockVectorNorm
variable {n m : Type*} [Fintype n] [Fintype m] (p : ℝ≥0∞) [Fact (1 ≤ p)]

private lemma norm_toLp_le_of_pointwise {I : Type*} [Fintype I]
    {u v : I → ℝ} (h : ∀ i : I, ‖u i‖ ≤ ‖v i‖) :
    ‖WithLp.toLp p u‖ ≤ ‖WithLp.toLp p v‖ := by
  rcases p.dichotomy with rfl | hp1
  · rcases isEmpty_or_nonempty I with hI | hI
    · have hu : WithLp.toLp ∞ u = 0 := Subsingleton.elim _ _
      rw [hu, norm_zero]
      exact norm_nonneg _
    · rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun i ↦ (h i).trans (PiLp.norm_apply_le (WithLp.toLp ∞ v) i)
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (h i) hp_pos.le)
      (by positivity)

/-- Padding a vector $w \in \mathbb{R}^n$ with $0 \in \mathbb{R}^m$ in the second block preserves
its $\ell^p$ norm: $\|\begin{bmatrix} w \\ 0 \end{bmatrix}\|_p = \|w\|_p$. -/
@[simp, grind =]
theorem norm_toLp_sumElim_zero_right (w : n → ℝ) :
    ‖WithLp.toLp p (Sum.elim w (0 : m → ℝ))‖ = ‖WithLp.toLp p w‖ := by
  rcases p.dichotomy with rfl | hp1
  · refine le_antisymm ?_ ?_
    · rcases isEmpty_or_nonempty (n ⊕ m) with hnm | hnm
      · have hz : WithLp.toLp ∞ (Sum.elim w (0 : m → ℝ)) = 0 := Subsingleton.elim _ _
        rw [hz, norm_zero]
        exact norm_nonneg _
      · rw [PiLp.norm_eq_ciSup]
        refine ciSup_le ?_
        rintro (i | j)
        · exact PiLp.norm_apply_le (WithLp.toLp ∞ w) i
        · simp [norm_nonneg]
    · rcases isEmpty_or_nonempty n with hn | hn
      · have hw : WithLp.toLp ∞ w = 0 := Subsingleton.elim _ _
        rw [hw, norm_zero]
        exact norm_nonneg _
      · rw [PiLp.norm_eq_ciSup]
        exact ciSup_le fun i ↦
          PiLp.norm_apply_le (WithLp.toLp ∞ (Sum.elim w (0 : m → ℝ))) (Sum.inl i)
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos, Fintype.sum_sum_type]
    simp [Real.zero_rpow hp_pos.ne']

/-- Padding a vector $z \in \mathbb{R}^m$ with $0 \in \mathbb{R}^n$ in the first block preserves
its $\ell^p$ norm: $\|\begin{bmatrix} 0 \\ z \end{bmatrix}\|_p = \|z\|_p$. -/
@[simp, grind =]
theorem norm_toLp_sumElim_zero_left (z : m → ℝ) :
    ‖WithLp.toLp p (Sum.elim (0 : n → ℝ) z)‖ = ‖WithLp.toLp p z‖ := by
  rcases p.dichotomy with rfl | hp1
  · refine le_antisymm ?_ ?_
    · rcases isEmpty_or_nonempty (n ⊕ m) with hnm | hnm
      · have hz : WithLp.toLp ∞ (Sum.elim (0 : n → ℝ) z) = 0 := Subsingleton.elim _ _
        rw [hz, norm_zero]
        exact norm_nonneg _
      · rw [PiLp.norm_eq_ciSup]
        refine ciSup_le ?_
        rintro (i | j)
        · simp [norm_nonneg]
        · exact PiLp.norm_apply_le (WithLp.toLp ∞ z) j
    · rcases isEmpty_or_nonempty m with hm | hm
      · have hz : WithLp.toLp ∞ z = 0 := Subsingleton.elim _ _
        rw [hz, norm_zero]
        exact norm_nonneg _
      · rw [PiLp.norm_eq_ciSup]
        exact ciSup_le fun j ↦
          PiLp.norm_apply_le (WithLp.toLp ∞ (Sum.elim (0 : n → ℝ) z)) (Sum.inr j)
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos, Fintype.sum_sum_type]
    simp [Real.zero_rpow hp_pos.ne']

/-- The $\ell^p$ norm of the first block $w$ is bounded above by the $\ell^p$ norm of the full
block vector $\begin{bmatrix} w \\ z \end{bmatrix}$:
$\|w\|_p = \|\begin{bmatrix} w \\ 0 \end{bmatrix}\|_p \le
\|\begin{bmatrix} w \\ z \end{bmatrix}\|_p$. -/
theorem norm_toLp_left_le_norm_toLp_sumElim (w : n → ℝ) (z : m → ℝ) :
    ‖WithLp.toLp p w‖ ≤ ‖WithLp.toLp p (Sum.elim w z)‖ := by
  rw [← norm_toLp_sumElim_zero_right (m := m) p w]
  refine norm_toLp_le_of_pointwise p ?_
  rintro (i | j)
  · exact le_rfl
  · simp

/-- The $\ell^p$ norm of the second block $z$ is bounded above by the $\ell^p$ norm of the full
block vector $\begin{bmatrix} w \\ z \end{bmatrix}$:
$\|z\|_p = \|\begin{bmatrix} 0 \\ z \end{bmatrix}\|_p \le
\|\begin{bmatrix} w \\ z \end{bmatrix}\|_p$. -/
theorem norm_toLp_right_le_norm_toLp_sumElim (w : n → ℝ) (z : m → ℝ) :
    ‖WithLp.toLp p z‖ ≤ ‖WithLp.toLp p (Sum.elim w z)‖ := by
  rw [← norm_toLp_sumElim_zero_left (n := n) p z]
  refine norm_toLp_le_of_pointwise p ?_
  rintro (i | j)
  · simp
  · exact le_rfl

/-- Block triangle inequality for the $\ell^p$ norm:
$\|\begin{bmatrix} w \\ z \end{bmatrix}\|_p \le \|w\|_p + \|z\|_p$. -/
theorem norm_toLp_sumElim_le_add (w : n → ℝ) (z : m → ℝ) :
    ‖WithLp.toLp p (Sum.elim w z)‖ ≤ ‖WithLp.toLp p w‖ + ‖WithLp.toLp p z‖ := by
  have hsplit : WithLp.toLp p (Sum.elim w z) =
      WithLp.toLp p (Sum.elim w (0 : m → ℝ)) + WithLp.toLp p (Sum.elim (0 : n → ℝ) z) := by
    ext (i | j) <;> simp
  rw [hsplit]
  exact (norm_add_le _ _).trans_eq
    (by rw [norm_toLp_sumElim_zero_right, norm_toLp_sumElim_zero_left])

/-- Coordinatewise absolute-value domination on both blocks preserves the $\ell^p$ norm:
if $|w_1(i)| \le |w_2(i)|$ and $|z_1(j)| \le |z_2(j)|$, then
$\|\begin{bmatrix} w_1 \\ z_1 \end{bmatrix}\|_p \le
\|\begin{bmatrix} w_2 \\ z_2 \end{bmatrix}\|_p$. -/
theorem norm_toLp_sumElim_mono {w₁ w₂ : n → ℝ} {z₁ z₂ : m → ℝ}
    (hw : ∀ i : n, |w₁ i| ≤ |w₂ i|) (hz : ∀ j : m, |z₁ j| ≤ |z₂ j|) :
    ‖WithLp.toLp p (Sum.elim w₁ z₁)‖ ≤ ‖WithLp.toLp p (Sum.elim w₂ z₂)‖ := by
  refine norm_toLp_le_of_pointwise p ?_
  rintro (i | j)
  · simpa [Real.norm_eq_abs] using hw i
  · simpa [Real.norm_eq_abs] using hz j

/-- Scaling the first block of $\begin{bmatrix} w \\ z \end{bmatrix}$ by a factor $c \ge 1$
does not decrease its $\ell^p$ norm:
$\|\begin{bmatrix} w \\ z \end{bmatrix}\|_p \le \|\begin{bmatrix} c w \\ z \end{bmatrix}\|_p$. -/
theorem norm_toLp_sumElim_le_of_one_le_smul_left {c : ℝ} (hc : 1 ≤ c) (w : n → ℝ) (z : m → ℝ) :
    ‖WithLp.toLp p (Sum.elim w z)‖ ≤ ‖WithLp.toLp p (Sum.elim (c • w) z)‖ := by
  refine norm_toLp_le_of_pointwise p ?_
  rintro (i | j)
  · simp only [Sum.elim_inl, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans hc)]
    exact le_mul_of_one_le_left (norm_nonneg (w i)) hc
  · exact le_rfl

end BlockVectorNorm

/-! ### 3. Block matrix induced $\ell^p$ norm inequalities (Footnotes 1 and 2) -/

section BlockMatrixNorm
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [DecidableEq n] [DecidableEq m] in
/-- Multiplying a block vector $\begin{bmatrix} w \\ z \end{bmatrix}$ by a block matrix
$\begin{bmatrix} M & 0 \\ N & 0 \end{bmatrix}$ with zero right blocks yields
$\begin{bmatrix} M w \\ N w \end{bmatrix}$. -/
@[simp, grind =]
theorem fromBlocks_zero_right_mulVec_sumElim
    (M : Matrix n n ℝ) (N : Matrix m n ℝ) (w : n → ℝ) (z : m → ℝ) :
    Matrix.fromBlocks M (0 : Matrix n m ℝ) N (0 : Matrix m m ℝ) *ᵥ Sum.elim w z =
      Sum.elim (M *ᵥ w) (N *ᵥ w) := by
  rw [fromBlocks_mulVec]
  simp

/-- For any $w \in \mathbb{R}^n$, the $\ell^p$ norm of the stacked action
$\begin{bmatrix} M w \\ N w \end{bmatrix}$ is bounded by
$\left\|\begin{bmatrix} M & 0 \\ N & 0 \end{bmatrix}\right\|_p \|w\|_p$. -/
theorem norm_toLp_sumElim_mulVec_le_norm_fromBlocks_zero_right
    (M : Matrix n n ℝ) (N : Matrix m n ℝ) (w : n → ℝ) :
    ‖WithLp.toLp p (Sum.elim (M *ᵥ w) (N *ᵥ w))‖ ≤
      ‖Matrix.toLpCLM p (Matrix.fromBlocks M (0 : Matrix n m ℝ) N (0 : Matrix m m ℝ))‖ *
        ‖WithLp.toLp p w‖ := by
  let B := Matrix.fromBlocks M (0 : Matrix n m ℝ) N (0 : Matrix m m ℝ)
  let x : WithLp p (n ⊕ m → ℝ) := WithLp.toLp p (Sum.elim w (0 : m → ℝ))
  have hx : toLpCLM p B x = WithLp.toLp p (Sum.elim (M *ᵥ w) (N *ᵥ w)) := by
    rw [toLpCLM_apply]
    exact congrArg (WithLp.toLp p) (fromBlocks_zero_right_mulVec_sumElim M N w 0)
  have hle := (toLpCLM p B).le_opNorm x
  rwa [hx, norm_toLp_sumElim_zero_right] at hle

/-- **Footnote 1 upper-left block operator norm bound** (`\label{pf14}` → `\label{pf15}`,
line 513): $\|M\|_p \le \left\|\begin{bmatrix} M & 0 \\ N & 0 \end{bmatrix}\right\|_p$. -/
theorem norm_toLpCLM_topLeft_le_fromBlocks_zero_right
    (M : Matrix n n ℝ) (N : Matrix m n ℝ) :
    ‖Matrix.toLpCLM p M‖ ≤
      ‖Matrix.toLpCLM p (Matrix.fromBlocks M (0 : Matrix n m ℝ) N (0 : Matrix m m ℝ))‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  calc ‖toLpCLM p M x‖
    _ = ‖WithLp.toLp p (M *ᵥ x.ofLp)‖ := by rw [toLpCLM_apply]
    _ ≤ ‖WithLp.toLp p (Sum.elim (M *ᵥ x.ofLp) (N *ᵥ x.ofLp))‖ :=
        norm_toLp_left_le_norm_toLp_sumElim p (M *ᵥ x.ofLp) (N *ᵥ x.ofLp)
    _ ≤ ‖toLpCLM p (Matrix.fromBlocks M (0 : Matrix n m ℝ) N (0 : Matrix m m ℝ))‖ * ‖x‖ :=
        norm_toLp_sumElim_mulVec_le_norm_fromBlocks_zero_right p M N x.ofLp

/-- **Footnote 2 lower-left block operator norm bound** (line 728):
$\|N\|_p \le \left\|\begin{bmatrix} M & 0 \\ N & 0 \end{bmatrix}\right\|_p$. -/
theorem norm_toLpCLM_bottomLeft_le_fromBlocks_zero_right
    (M : Matrix n n ℝ) (N : Matrix m n ℝ) :
    ‖(Matrix.toLpLin p p N).toContinuousLinearMap‖ ≤
      ‖Matrix.toLpCLM p (Matrix.fromBlocks M (0 : Matrix n m ℝ) N (0 : Matrix m m ℝ))‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  calc ‖(Matrix.toLpLin p p N).toContinuousLinearMap x‖
    _ = ‖WithLp.toLp p (N *ᵥ x.ofLp)‖ := rfl
    _ ≤ ‖WithLp.toLp p (Sum.elim (M *ᵥ x.ofLp) (N *ᵥ x.ofLp))‖ :=
        norm_toLp_right_le_norm_toLp_sumElim p (M *ᵥ x.ofLp) (N *ᵥ x.ofLp)
    _ ≤ ‖toLpCLM p (Matrix.fromBlocks M (0 : Matrix n m ℝ) N (0 : Matrix m m ℝ))‖ * ‖x‖ :=
        norm_toLp_sumElim_mulVec_le_norm_fromBlocks_zero_right p M N x.ofLp

/-- **Footnote 1 exact operator norm equality** when the lower block is zero:
$\left\|\begin{bmatrix} M & 0 \\ 0 & 0 \end{bmatrix}\right\|_p = \|M\|_p$. -/
theorem norm_toLpCLM_fromBlocks_zero_eq (M : Matrix n n ℝ) :
    ‖Matrix.toLpCLM p
      (Matrix.fromBlocks M (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) (0 : Matrix m m ℝ))‖ =
      ‖Matrix.toLpCLM p M‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
    (norm_toLpCLM_topLeft_le_fromBlocks_zero_right p M (0 : Matrix m n ℝ))
  let w : n → ℝ := fun i ↦ x.ofLp (Sum.inl i)
  let z : m → ℝ := fun j ↦ x.ofLp (Sum.inr j)
  have hx_eq : x.ofLp = Sum.elim w z := by
    ext (i | j) <;> rfl
  have hmul :
      Matrix.fromBlocks M (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) (0 : Matrix m m ℝ) *ᵥ x.ofLp =
        Sum.elim (M *ᵥ w) (0 : m → ℝ) := by
    rw [hx_eq, fromBlocks_zero_right_mulVec_sumElim, zero_mulVec]
  calc ‖toLpCLM p
        (Matrix.fromBlocks M (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) (0 : Matrix m m ℝ)) x‖
    _ = ‖WithLp.toLp p (Sum.elim (M *ᵥ w) (0 : m → ℝ))‖ := by
        rw [toLpCLM_apply, hmul]
    _ = ‖toLpCLM p M (WithLp.toLp p w)‖ := by
        rw [norm_toLp_sumElim_zero_right, toLpCLM_apply]
    _ ≤ ‖toLpCLM p M‖ * ‖WithLp.toLp p w‖ :=
        (toLpCLM p M).le_opNorm (WithLp.toLp p w)
    _ ≤ ‖toLpCLM p M‖ * ‖x‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hle := norm_toLp_left_le_norm_toLp_sumElim p w z
        rwa [← hx_eq] at hle

end BlockMatrixNorm

end Papers.arxiv_2312_06180
