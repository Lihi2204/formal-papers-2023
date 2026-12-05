module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11646.IteratedIntegralBounds
public import Papers.arxiv_2304_11646.RoughPathGeometric

/-!
# Matrix Weierstrass Iterated-Integral Processes, Algebraic Identities, and Tail Bounds

Formalization of the $d \times d$ matrix-valued truncated and limiting Weierstrass iterated-integral
processes $\mathbb{A}_N, \mathbb{A}$ (along with their $(a, b)$-parameterized and sine
counterparts), identification with smooth iterated integrals, pointwise matrix convergence, Chen's
multiplicative relation, step-two geometric shuffle symmetry, uniform $2\beta$-Hölder bounds, and
geometric-rate matrix supremum tail bounds from Section 1 (line 77) and Section 3 (lines 392–432) of
`arXiv:2304.11646` (`main.tex`).

## Main declarations

- **Matrix iterated-integral processes and smooth identifications**:
  `weierstrassIteratedMatrixTrunc`, `weierstrassIteratedMatrix`,
  `weierstrassIteratedMatrixABTrunc`, `weierstrassIteratedMatrixAB`,
  `weierstrassSinIteratedMatrixTrunc`, `weierstrassSinIteratedMatrix`,
  `weierstrassIteratedMatrixTrunc_eq_smoothIteratedIntegral`,
  `weierstrassIteratedMatrixABTrunc_eq_smoothIteratedIntegral`,
  `weierstrassSinIteratedMatrixTrunc_eq_smoothIteratedIntegral`.
- **Pointwise convergence, Chen's relation, and shuffle symmetry**:
  `tendsto_weierstrassIteratedMatrixTrunc`, `tendsto_weierstrassIteratedMatrixABTrunc`,
  `tendsto_weierstrassSinIteratedMatrixTrunc`, `weierstrassIteratedMatrix_chen`,
  `weierstrassIteratedMatrix_shuffle`, `weierstrassSinIteratedMatrix_chen`,
  `weierstrassSinIteratedMatrix_shuffle`, `weierstrassIteratedMatrixAB_chen`,
  `weierstrassIteratedMatrixAB_shuffle`.
- **Uniform matrix Hölder bounds and geometric supremum tail bound**:
  `exists_twoParamHolderWith_weierstrassIteratedMatrixTrunc`,
  `exists_twoParamHolderWith_weierstrassIteratedMatrix`,
  `exists_twoParamHolderWith_weierstrassIteratedMatrix_sub_trunc`,
  `exists_twoParamHolderWith_weierstrassSinIteratedMatrixTrunc`,
  `exists_twoParamHolderWith_weierstrassSinIteratedMatrix`,
  `exists_nnTwoParamHolderNorm_weierstrassIteratedMatrixTrunc_le`,
  `exists_nnTwoParamHolderNorm_weierstrassSinIteratedMatrixTrunc_le`,
  `weierstrassIteratedMatrixABTrunc_neg_log_div_log`,
  `weierstrassIteratedMatrixAB_neg_log_div_log`,
  `exists_norm_weierstrassIteratedMatrix_sub_trunc_le`.

## Source correspondence

- Thm. 1.1 (`\label{theorem:main}`, line 77):
  `weierstrassIteratedMatrixABTrunc`, `weierstrassIteratedMatrixAB`,
  `tendsto_weierstrassIteratedMatrixABTrunc`, `weierstrassIteratedMatrixAB_chen`,
  `weierstrassIteratedMatrixAB_shuffle`.
- Thm. 3.5 setup (`\label{theorem:main-full}`, lines 392–425):
  `weierstrassIteratedMatrixTrunc`, `weierstrassIteratedMatrix`,
  `tendsto_weierstrassIteratedMatrixTrunc`, `weierstrassIteratedMatrix_chen`,
  `weierstrassIteratedMatrix_shuffle`,
  `exists_twoParamHolderWith_weierstrassIteratedMatrixTrunc`,
  `exists_twoParamHolderWith_weierstrassIteratedMatrix`,
  `exists_norm_weierstrassIteratedMatrix_sub_trunc_le`.
- Rem. 3.6 (`\label{remark:sin-cos}`, line 426):
  `weierstrassSinIteratedMatrixTrunc`, `weierstrassSinIteratedMatrix`,
  `weierstrassSinIteratedMatrix_chen`, `weierstrassSinIteratedMatrix_shuffle`,
  `exists_twoParamHolderWith_weierstrassSinIteratedMatrixTrunc`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2304_11646

open RoughPath

/-! ### 1. Matrix iterated-integral processes $\mathbb{A}_N, \mathbb{A}$ on $[0, 1]$ -/

/-- Truncated $d \times d$ matrix iterated-integral process $\mathbb{A}_N$ over $[0, 1]$, with
$(i, j)$-entry `weierstrassIteratedIntegralTrunc (b i) (α i) (b j) (α j) N st.1 st.2`. -/
noncomputable def weierstrassIteratedMatrixTrunc (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ)
    (N : ℕ) (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ weierstrassIteratedIntegralTrunc (b i) (α i) (b j) (α j) N st.1 st.2

theorem weierstrassIteratedMatrixTrunc_def (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (N : ℕ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    weierstrassIteratedMatrixTrunc d b α N st =
      Matrix.of fun i j ↦
        weierstrassIteratedIntegralTrunc (b i) (α i) (b j) (α j) N st.1 st.2 := rfl

@[simp, grind =]
theorem weierstrassIteratedMatrixTrunc_apply (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (N : ℕ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) (i j : Fin d) :
    weierstrassIteratedMatrixTrunc d b α N st i j =
      weierstrassIteratedIntegralTrunc (b i) (α i) (b j) (α j) N st.1 st.2 := rfl

/-- Limiting $d \times d$ matrix iterated-integral process $\mathbb{A}$ over $[0, 1]$, with
$(i, j)$-entry `weierstrassIteratedIntegral (b i) (α i) (b j) (α j) st.1 st.2`. -/
noncomputable def weierstrassIteratedMatrix (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ weierstrassIteratedIntegral (b i) (α i) (b j) (α j) st.1 st.2

theorem weierstrassIteratedMatrix_def (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    weierstrassIteratedMatrix d b α st =
      Matrix.of fun i j ↦
        weierstrassIteratedIntegral (b i) (α i) (b j) (α j) st.1 st.2 := rfl

@[simp, grind =]
theorem weierstrassIteratedMatrix_apply (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) (i j : Fin d) :
    weierstrassIteratedMatrix d b α st i j =
      weierstrassIteratedIntegral (b i) (α i) (b j) (α j) st.1 st.2 := rfl

/-- Truncated $(a, b)$-parameterized $d \times d$ matrix iterated-integral process over $[0, 1]$. -/
noncomputable def weierstrassIteratedMatrixABTrunc (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ)
    (N : ℕ) (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ weierstrassIteratedIntegralABTrunc (a i) (b i) (a j) (b j) N st.1 st.2

theorem weierstrassIteratedMatrixABTrunc_def (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ) (N : ℕ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    weierstrassIteratedMatrixABTrunc d a b N st =
      Matrix.of fun i j ↦
        weierstrassIteratedIntegralABTrunc (a i) (b i) (a j) (b j) N st.1 st.2 := rfl

@[simp, grind =]
theorem weierstrassIteratedMatrixABTrunc_apply (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ) (N : ℕ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) (i j : Fin d) :
    weierstrassIteratedMatrixABTrunc d a b N st i j =
      weierstrassIteratedIntegralABTrunc (a i) (b i) (a j) (b j) N st.1 st.2 := rfl

/-- Limiting $(a, b)$-parameterized $d \times d$ matrix iterated-integral process over $[0, 1]$. -/
noncomputable def weierstrassIteratedMatrixAB (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ weierstrassIteratedIntegralAB (a i) (b i) (a j) (b j) st.1 st.2

theorem weierstrassIteratedMatrixAB_def (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    weierstrassIteratedMatrixAB d a b st =
      Matrix.of fun i j ↦
        weierstrassIteratedIntegralAB (a i) (b i) (a j) (b j) st.1 st.2 := rfl

@[simp, grind =]
theorem weierstrassIteratedMatrixAB_apply (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) (i j : Fin d) :
    weierstrassIteratedMatrixAB d a b st i j =
      weierstrassIteratedIntegralAB (a i) (b i) (a j) (b j) st.1 st.2 := rfl

/-- Truncated sine $d \times d$ matrix iterated-integral process over $[0, 1]$. -/
noncomputable def weierstrassSinIteratedMatrixTrunc (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ)
    (N : ℕ) (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ weierstrassSinIteratedIntegralTrunc (b i) (α i) (b j) (α j) N st.1 st.2

theorem weierstrassSinIteratedMatrixTrunc_def (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (N : ℕ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    weierstrassSinIteratedMatrixTrunc d b α N st =
      Matrix.of fun i j ↦
        weierstrassSinIteratedIntegralTrunc (b i) (α i) (b j) (α j) N st.1 st.2 := rfl

@[simp, grind =]
theorem weierstrassSinIteratedMatrixTrunc_apply (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (N : ℕ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) (i j : Fin d) :
    weierstrassSinIteratedMatrixTrunc d b α N st i j =
      weierstrassSinIteratedIntegralTrunc (b i) (α i) (b j) (α j) N st.1 st.2 := rfl

/-- Limiting sine $d \times d$ matrix iterated-integral process over $[0, 1]$. -/
noncomputable def weierstrassSinIteratedMatrix (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ weierstrassSinIteratedIntegral (b i) (α i) (b j) (α j) st.1 st.2

theorem weierstrassSinIteratedMatrix_def (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    weierstrassSinIteratedMatrix d b α st =
      Matrix.of fun i j ↦
        weierstrassSinIteratedIntegral (b i) (α i) (b j) (α j) st.1 st.2 := rfl

@[simp, grind =]
theorem weierstrassSinIteratedMatrix_apply (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) (i j : Fin d) :
    weierstrassSinIteratedMatrix d b α st i j =
      weierstrassSinIteratedIntegral (b i) (α i) (b j) (α j) st.1 st.2 := rfl

/-- Identification of `weierstrassIteratedMatrixTrunc` with the smooth iterated integral of
`weierstrassVecTrunc`. -/
theorem weierstrassIteratedMatrixTrunc_eq_smoothIteratedIntegral (d : ℕ) (b : Fin d → ℕ)
    (α : Fin d → ℝ) (N : ℕ) (s t : Set.Icc (0 : ℝ) 1) :
    weierstrassIteratedMatrixTrunc d b α N (s, t) =
      smoothIteratedIntegral d (weierstrassVecTrunc d b α N) s t := by
  ext i j
  rw [weierstrassIteratedMatrixTrunc_apply, weierstrassIteratedIntegralTrunc_def,
    smoothIteratedIntegral_apply]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [PiLp.sub_apply, weierstrassVecTrunc_apply, weierstrassVecTrunc_apply]
  rfl

/-- Identification of `weierstrassIteratedMatrixABTrunc` with the smooth iterated integral of
`weierstrassVecABTrunc`. -/
theorem weierstrassIteratedMatrixABTrunc_eq_smoothIteratedIntegral (d : ℕ) (a : Fin d → ℝ)
    (b : Fin d → ℕ) (N : ℕ) (s t : Set.Icc (0 : ℝ) 1) :
    weierstrassIteratedMatrixABTrunc d a b N (s, t) =
      smoothIteratedIntegral d (weierstrassVecABTrunc d a b N) s t := by
  ext i j
  rw [weierstrassIteratedMatrixABTrunc_apply, weierstrassIteratedIntegralABTrunc_def,
    smoothIteratedIntegral_apply]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [PiLp.sub_apply, weierstrassVecABTrunc_apply, weierstrassVecABTrunc_apply]
  rfl

/-- Identification of `weierstrassSinIteratedMatrixTrunc` with the smooth iterated integral of
`weierstrassSinVecTrunc`. -/
theorem weierstrassSinIteratedMatrixTrunc_eq_smoothIteratedIntegral (d : ℕ) (b : Fin d → ℕ)
    (α : Fin d → ℝ) (N : ℕ) (s t : Set.Icc (0 : ℝ) 1) :
    weierstrassSinIteratedMatrixTrunc d b α N (s, t) =
      smoothIteratedIntegral d (weierstrassSinVecTrunc d b α N) s t := by
  ext i j
  rw [weierstrassSinIteratedMatrixTrunc_apply, weierstrassSinIteratedIntegralTrunc_def,
    smoothIteratedIntegral_apply]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [PiLp.sub_apply, weierstrassSinVecTrunc_apply, weierstrassSinVecTrunc_apply]
  rfl

private lemma tendsto_matrix_of_entries {d : ℕ} {Mseq : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ i j : Fin d, Filter.Tendsto (fun N ↦ Mseq N i j) Filter.atTop (𝓝 (M i j))) :
    Filter.Tendsto Mseq Filter.atTop (𝓝 M) := by
  have hpi : Filter.Tendsto (fun N i j ↦ Mseq N i j) Filter.atTop
      (𝓝 (fun i j ↦ M i j)) :=
    tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ h i j
  exact (continuous_matrix fun i j ↦ continuous_apply_apply i j).tendsto' _ _ rfl |>.comp hpi

/-- Pointwise convergence of `weierstrassIteratedMatrixTrunc` to `weierstrassIteratedMatrix` on
$[0, 1] \times [0, 1]$. -/
theorem tendsto_weierstrassIteratedMatrixTrunc {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun N ↦ weierstrassIteratedMatrixTrunc d b α N st) Filter.atTop
      (𝓝 (weierstrassIteratedMatrix d b α st)) :=
  tendsto_matrix_of_entries fun i j ↦
    tendsto_weierstrassIteratedIntegralTrunc (hb i) (hb j) (hα i) (hα j) st.1 st.2

/-- Pointwise convergence of `weierstrassIteratedMatrixABTrunc` to `weierstrassIteratedMatrixAB` on
$[0, 1] \times [0, 1]$. -/
theorem tendsto_weierstrassIteratedMatrixABTrunc {d : ℕ} {a : Fin d → ℝ} {b : Fin d → ℕ}
    (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1) (hb : ∀ i, 2 ≤ b i)
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun N ↦ weierstrassIteratedMatrixABTrunc d a b N st) Filter.atTop
      (𝓝 (weierstrassIteratedMatrixAB d a b st)) :=
  tendsto_matrix_of_entries fun i j ↦
    tendsto_weierstrassIteratedIntegralABTrunc (ha0 i) (ha1 i) (hb i) (ha0 j) (ha1 j)
      (hb j) st.1 st.2

/-- Pointwise convergence of `weierstrassSinIteratedMatrixTrunc` to `weierstrassSinIteratedMatrix`
on $[0, 1] \times [0, 1]$. -/
theorem tendsto_weierstrassSinIteratedMatrixTrunc {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun N ↦ weierstrassSinIteratedMatrixTrunc d b α N st) Filter.atTop
      (𝓝 (weierstrassSinIteratedMatrix d b α st)) :=
  tendsto_matrix_of_entries fun i j ↦
    tendsto_weierstrassSinIteratedIntegralTrunc (hb i) (hb j) (hα i) (hα j) st.1 st.2

/-- Chen's multiplicative relation for `weierstrassIteratedMatrix` above `weierstrassVec` across
all $s, u, t \in [0, 1]$. -/
theorem weierstrassIteratedMatrix_chen {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) (s u t : Set.Icc (0 : ℝ) 1) :
    weierstrassIteratedMatrix d b α (s, t) - weierstrassIteratedMatrix d b α (s, u) -
        weierstrassIteratedMatrix d b α (u, t) =
      euclidOuterProdCLM d (weierstrassVec d b α u - weierstrassVec d b α s)
        (weierstrassVec d b α t - weierstrassVec d b α u) := by
  have hlimL := ((tendsto_weierstrassIteratedMatrixTrunc hb hα (s, t)).sub
      (tendsto_weierstrassIteratedMatrixTrunc hb hα (s, u))).sub
    (tendsto_weierstrassIteratedMatrixTrunc hb hα (u, t))
  have hlimR : Filter.Tendsto (fun N ↦ euclidOuterProdCLM d
      (weierstrassVecTrunc d b α N u - weierstrassVecTrunc d b α N s)
      (weierstrassVecTrunc d b α N t - weierstrassVecTrunc d b α N u)) Filter.atTop
      (𝓝 (euclidOuterProdCLM d (weierstrassVec d b α u - weierstrassVec d b α s)
        (weierstrassVec d b α t - weierstrassVec d b α u))) :=
    ((euclidOuterProdCLM d).isBoundedBilinearMap.continuous.tendsto _).comp
      (((tendsto_weierstrassVecTrunc hb hα u).sub (tendsto_weierstrassVecTrunc hb hα s)).prodMk_nhds
        ((tendsto_weierstrassVecTrunc hb hα t).sub (tendsto_weierstrassVecTrunc hb hα u)))
  have hN : ∀ N : ℕ,
      weierstrassIteratedMatrixTrunc d b α N (s, t) -
          weierstrassIteratedMatrixTrunc d b α N (s, u) -
          weierstrassIteratedMatrixTrunc d b α N (u, t) =
        euclidOuterProdCLM d (weierstrassVecTrunc d b α N u - weierstrassVecTrunc d b α N s)
          (weierstrassVecTrunc d b α N t - weierstrassVecTrunc d b α N u) := fun N ↦ by
    rw [weierstrassIteratedMatrixTrunc_eq_smoothIteratedIntegral,
      weierstrassIteratedMatrixTrunc_eq_smoothIteratedIntegral,
      weierstrassIteratedMatrixTrunc_eq_smoothIteratedIntegral]
    exact smoothIteratedIntegral_sub_sub_eq ((contDiff_weierstrassVecTrunc d b α N).of_le (by simp))
      s u t
  exact tendsto_nhds_unique hlimL (by simpa only [hN] using hlimR)

/-- Step-two geometric shuffle identity for `weierstrassIteratedMatrix` above `weierstrassVec`
across all $s, t \in [0, 1]$. -/
theorem weierstrassIteratedMatrix_shuffle {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) (s t : Set.Icc (0 : ℝ) 1) :
    weierstrassIteratedMatrix d b α (s, t) +
        euclidTransposeCLM d (weierstrassIteratedMatrix d b α (s, t)) =
      euclidOuterProdCLM d (weierstrassVec d b α t - weierstrassVec d b α s)
        (weierstrassVec d b α t - weierstrassVec d b α s) := by
  have hlimL := (tendsto_weierstrassIteratedMatrixTrunc hb hα (s, t)).add
    ((euclidTransposeCLM d).continuous.continuousAt.tendsto.comp
      (tendsto_weierstrassIteratedMatrixTrunc hb hα (s, t)))
  have hlimR : Filter.Tendsto (fun N ↦ euclidOuterProdCLM d
      (weierstrassVecTrunc d b α N t - weierstrassVecTrunc d b α N s)
      (weierstrassVecTrunc d b α N t - weierstrassVecTrunc d b α N s)) Filter.atTop
      (𝓝 (euclidOuterProdCLM d (weierstrassVec d b α t - weierstrassVec d b α s)
        (weierstrassVec d b α t - weierstrassVec d b α s))) :=
    ((euclidOuterProdCLM d).isBoundedBilinearMap.continuous.tendsto _).comp
      (((tendsto_weierstrassVecTrunc hb hα t).sub (tendsto_weierstrassVecTrunc hb hα s)).prodMk_nhds
        ((tendsto_weierstrassVecTrunc hb hα t).sub (tendsto_weierstrassVecTrunc hb hα s)))
  have hN : ∀ N : ℕ,
      weierstrassIteratedMatrixTrunc d b α N (s, t) +
          euclidTransposeCLM d (weierstrassIteratedMatrixTrunc d b α N (s, t)) =
        euclidOuterProdCLM d (weierstrassVecTrunc d b α N t - weierstrassVecTrunc d b α N s)
          (weierstrassVecTrunc d b α N t - weierstrassVecTrunc d b α N s) := fun N ↦ by
    rw [weierstrassIteratedMatrixTrunc_eq_smoothIteratedIntegral]
    exact smoothIteratedIntegral_add_transpose_eq
      ((contDiff_weierstrassVecTrunc d b α N).of_le (by simp)) s t
  refine tendsto_nhds_unique hlimL ?_
  simpa only [Function.comp_apply, hN] using hlimR

/-- Chen's multiplicative relation for `weierstrassSinIteratedMatrix` above `weierstrassSinVec`
across all $s, u, t \in [0, 1]$. -/
theorem weierstrassSinIteratedMatrix_chen {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) (s u t : Set.Icc (0 : ℝ) 1) :
    weierstrassSinIteratedMatrix d b α (s, t) - weierstrassSinIteratedMatrix d b α (s, u) -
        weierstrassSinIteratedMatrix d b α (u, t) =
      euclidOuterProdCLM d (weierstrassSinVec d b α u - weierstrassSinVec d b α s)
        (weierstrassSinVec d b α t - weierstrassSinVec d b α u) := by
  have hlimL := ((tendsto_weierstrassSinIteratedMatrixTrunc hb hα (s, t)).sub
      (tendsto_weierstrassSinIteratedMatrixTrunc hb hα (s, u))).sub
    (tendsto_weierstrassSinIteratedMatrixTrunc hb hα (u, t))
  have hlimR : Filter.Tendsto (fun N ↦ euclidOuterProdCLM d
      (weierstrassSinVecTrunc d b α N u - weierstrassSinVecTrunc d b α N s)
      (weierstrassSinVecTrunc d b α N t - weierstrassSinVecTrunc d b α N u)) Filter.atTop
      (𝓝 (euclidOuterProdCLM d (weierstrassSinVec d b α u - weierstrassSinVec d b α s)
        (weierstrassSinVec d b α t - weierstrassSinVec d b α u))) :=
    ((euclidOuterProdCLM d).isBoundedBilinearMap.continuous.tendsto _).comp
      (((tendsto_weierstrassSinVecTrunc hb hα u).sub
          (tendsto_weierstrassSinVecTrunc hb hα s)).prodMk_nhds
        ((tendsto_weierstrassSinVecTrunc hb hα t).sub (tendsto_weierstrassSinVecTrunc hb hα u)))
  have hN : ∀ N : ℕ,
      weierstrassSinIteratedMatrixTrunc d b α N (s, t) -
          weierstrassSinIteratedMatrixTrunc d b α N (s, u) -
          weierstrassSinIteratedMatrixTrunc d b α N (u, t) =
        euclidOuterProdCLM d (weierstrassSinVecTrunc d b α N u - weierstrassSinVecTrunc d b α N s)
          (weierstrassSinVecTrunc d b α N t - weierstrassSinVecTrunc d b α N u) := fun N ↦ by
    rw [weierstrassSinIteratedMatrixTrunc_eq_smoothIteratedIntegral,
      weierstrassSinIteratedMatrixTrunc_eq_smoothIteratedIntegral,
      weierstrassSinIteratedMatrixTrunc_eq_smoothIteratedIntegral]
    exact smoothIteratedIntegral_sub_sub_eq
      ((contDiff_weierstrassSinVecTrunc d b α N).of_le (by simp)) s u t
  exact tendsto_nhds_unique hlimL (by simpa only [hN] using hlimR)

/-- Step-two geometric shuffle identity for `weierstrassSinIteratedMatrix` above `weierstrassSinVec`
across all $s, t \in [0, 1]$. -/
theorem weierstrassSinIteratedMatrix_shuffle {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) (s t : Set.Icc (0 : ℝ) 1) :
    weierstrassSinIteratedMatrix d b α (s, t) +
        euclidTransposeCLM d (weierstrassSinIteratedMatrix d b α (s, t)) =
      euclidOuterProdCLM d (weierstrassSinVec d b α t - weierstrassSinVec d b α s)
        (weierstrassSinVec d b α t - weierstrassSinVec d b α s) := by
  have hlimL := (tendsto_weierstrassSinIteratedMatrixTrunc hb hα (s, t)).add
    ((euclidTransposeCLM d).continuous.continuousAt.tendsto.comp
      (tendsto_weierstrassSinIteratedMatrixTrunc hb hα (s, t)))
  have hlimR : Filter.Tendsto (fun N ↦ euclidOuterProdCLM d
      (weierstrassSinVecTrunc d b α N t - weierstrassSinVecTrunc d b α N s)
      (weierstrassSinVecTrunc d b α N t - weierstrassSinVecTrunc d b α N s)) Filter.atTop
      (𝓝 (euclidOuterProdCLM d (weierstrassSinVec d b α t - weierstrassSinVec d b α s)
        (weierstrassSinVec d b α t - weierstrassSinVec d b α s))) :=
    ((euclidOuterProdCLM d).isBoundedBilinearMap.continuous.tendsto _).comp
      (((tendsto_weierstrassSinVecTrunc hb hα t).sub
          (tendsto_weierstrassSinVecTrunc hb hα s)).prodMk_nhds
        ((tendsto_weierstrassSinVecTrunc hb hα t).sub (tendsto_weierstrassSinVecTrunc hb hα s)))
  have hN : ∀ N : ℕ,
      weierstrassSinIteratedMatrixTrunc d b α N (s, t) +
          euclidTransposeCLM d (weierstrassSinIteratedMatrixTrunc d b α N (s, t)) =
        euclidOuterProdCLM d (weierstrassSinVecTrunc d b α N t - weierstrassSinVecTrunc d b α N s)
          (weierstrassSinVecTrunc d b α N t - weierstrassSinVecTrunc d b α N s) := fun N ↦ by
    rw [weierstrassSinIteratedMatrixTrunc_eq_smoothIteratedIntegral]
    exact smoothIteratedIntegral_add_transpose_eq
      ((contDiff_weierstrassSinVecTrunc d b α N).of_le (by simp)) s t
  refine tendsto_nhds_unique hlimL ?_
  simpa only [Function.comp_apply, hN] using hlimR

private lemma dist_Icc_one_le_one (s t : Set.Icc (0 : ℝ) 1) : dist s t ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [s.2.1, s.2.2, t.2.1, t.2.2], by linarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩

private lemma rpow_sub_Icc_le_dist {α₁ α₂ ε : ℝ} {β : ℝ≥0} (hβ₀ : 0 < (β : ℝ))
    (hε₁ : ε ≤ α₁ - (β : ℝ)) (hε₂ : ε ≤ α₂ - (β : ℝ))
    (s t : Set.Icc (0 : ℝ) 1) :
    |(t : ℝ) - (s : ℝ)| ^ (α₁ + α₂ - 2 * ε) ≤ dist s t ^ ((2 * β : ℝ≥0) : ℝ) := by
  have hd_le : |(s : ℝ) - (t : ℝ)| ≤ 1 := by
    simpa only [Subtype.dist_eq, Real.dist_eq] using dist_Icc_one_le_one s t
  have hexp : ((2 * β : ℝ≥0) : ℝ) ≤ α₁ + α₂ - 2 * ε := by push_cast; linarith
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  rcases eq_or_lt_of_le (abs_nonneg ((s : ℝ) - (t : ℝ))) with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by push_cast; linarith)]
  · exact Real.rpow_le_rpow_of_exponent_ge hpos hd_le hexp

private lemma exists_twoParamHolderWith_nat_matrix_of_entries {d : ℕ} {γ : ℝ≥0}
    (M : ℕ → Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Matrix (Fin d) (Fin d) ℝ)
    (hent : ∀ i j : Fin d, ∃ Cij : ℝ, 0 < Cij ∧ ∀ (N : ℕ) (s t : Set.Icc (0 : ℝ) 1),
      |M N (s, t) i j| ≤ Cij * dist s t ^ (γ : ℝ)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ N : ℕ, TwoParamHolderWith C γ (M N) := by
  classical
  choose Cij hCij_pos hCij_le using hent
  let C : ℝ≥0 := ∑ i : Fin d, ∑ j : Fin d, ⟨Cij i j, (hCij_pos i j).le⟩ + 1
  have hC_ge : ∀ i j : Fin d, Cij i j ≤ (C : ℝ) := fun i j ↦ by
    have hle : (⟨Cij i j, (hCij_pos i j).le⟩ : ℝ≥0) ≤ C :=
      (Finset.single_le_sum (f := fun j' ↦ (⟨Cij i j', (hCij_pos i j').le⟩ : ℝ≥0))
        (fun _ _ ↦ bot_le) (Finset.mem_univ j)).trans
        ((Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin d,
          (⟨Cij i' j', (hCij_pos i' j').le⟩ : ℝ≥0)) (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right bot_le))
    exact NNReal.coe_le_coe.mpr hle
  refine ⟨C, by positivity, fun N ↦ twoParamHolderWith_iff.mpr fun s t ↦ ?_⟩
  refine (Matrix.norm_le_iff (mul_nonneg C.coe_nonneg
    (Real.rpow_nonneg dist_nonneg _))).mpr fun i j ↦ ?_
  rw [Real.norm_eq_abs]
  exact (hCij_le i j N s t).trans
    (mul_le_mul_of_nonneg_right (hC_ge i j) (Real.rpow_nonneg dist_nonneg _))

/-- Uniform $N$-independent `RoughPath.TwoParamHolderWith` bound on `weierstrassIteratedMatrixTrunc`
at exponent $2\beta$ whenever $b_i \ge 2$, $0 < \alpha_i < 1$, and $0 < \beta < \min_i \alpha_i$. -/
theorem exists_twoParamHolderWith_weierstrassIteratedMatrixTrunc {d : ℕ} {b : Fin d → ℕ}
    {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {β : ℝ≥0}
    (hβ₀ : 0 < (β : ℝ)) (hβ : ∀ i, (β : ℝ) < α i) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ N : ℕ, TwoParamHolderWith C (2 * β)
      (weierstrassIteratedMatrixTrunc d b α N) := by
  refine exists_twoParamHolderWith_nat_matrix_of_entries (weierstrassIteratedMatrixTrunc d b α)
    fun i j ↦ ?_
  let ε : ℝ := min (α i - (β : ℝ)) (α j - (β : ℝ))
  have hε₀ : 0 < ε := lt_min (sub_pos.mpr (hβ i)) (sub_pos.mpr (hβ j))
  have hε₁ : ε ≤ α i - (β : ℝ) := min_le_left _ _
  have hε₂ : ε ≤ α j - (β : ℝ) := min_le_right _ _
  obtain ⟨Cij, hCij, hbound⟩ := exists_abs_weierstrassIteratedIntegralTrunc_le
    (hb i) (hb j) (hα i).1 (hα i).2 (hα j).1 (hα j).2 hε₀ (lt_min (by linarith) (by linarith))
  refine ⟨Cij, hCij, fun N s t ↦ ?_⟩
  have hd_le : |(t : ℝ) - (s : ℝ)| ≤ 1 := by
    simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using dist_Icc_one_le_one s t
  exact (hbound N hd_le).trans (mul_le_mul_of_nonneg_left
    (rpow_sub_Icc_le_dist hβ₀ hε₁ hε₂ s t) hCij.le)

/-- Uniform `RoughPath.TwoParamHolderWith` bound on `weierstrassIteratedMatrix` at exponent
$2\beta$. -/
theorem exists_twoParamHolderWith_weierstrassIteratedMatrix {d : ℕ} {b : Fin d → ℕ}
    {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {β : ℝ≥0}
    (hβ₀ : 0 < (β : ℝ)) (hβ : ∀ i, (β : ℝ) < α i) :
    ∃ C : ℝ≥0, 0 < C ∧ TwoParamHolderWith C (2 * β) (weierstrassIteratedMatrix d b α) := by
  obtain ⟨C, hC, hN⟩ := exists_twoParamHolderWith_weierstrassIteratedMatrixTrunc hb hα hβ₀ hβ
  refine ⟨C, hC, twoParamHolderWith_iff.mpr fun s t ↦ le_of_tendsto
    (tendsto_weierstrassIteratedMatrixTrunc hb (fun i ↦ (hα i).1) (s, t)).norm
    (Filter.Eventually.of_forall fun N ↦ (twoParamHolderWith_iff.mp (hN N)) s t)⟩

/-- Uniform $N$-independent `RoughPath.TwoParamHolderWith` bound on the difference
`weierstrassIteratedMatrix - weierstrassIteratedMatrixTrunc` at exponent $2\beta$. -/
theorem exists_twoParamHolderWith_weierstrassIteratedMatrix_sub_trunc {d : ℕ} {b : Fin d → ℕ}
    {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {β : ℝ≥0}
    (hβ₀ : 0 < (β : ℝ)) (hβ : ∀ i, (β : ℝ) < α i) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ N : ℕ, TwoParamHolderWith C (2 * β)
      (weierstrassIteratedMatrix d b α - weierstrassIteratedMatrixTrunc d b α N) := by
  obtain ⟨C₁, hC₁, hN⟩ := exists_twoParamHolderWith_weierstrassIteratedMatrixTrunc hb hα hβ₀ hβ
  obtain ⟨C₂, hC₂, hlim⟩ := exists_twoParamHolderWith_weierstrassIteratedMatrix hb hα hβ₀ hβ
  exact ⟨C₂ + C₁, add_pos hC₂ hC₁, fun N ↦ hlim.sub (hN N)⟩

/-- Uniform $N$-independent `RoughPath.TwoParamHolderWith` bound on
`weierstrassSinIteratedMatrixTrunc` at exponent $2\beta$. -/
theorem exists_twoParamHolderWith_weierstrassSinIteratedMatrixTrunc {d : ℕ} {b : Fin d → ℕ}
    {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {β : ℝ≥0}
    (hβ₀ : 0 < (β : ℝ)) (hβ : ∀ i, (β : ℝ) < α i) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ N : ℕ, TwoParamHolderWith C (2 * β)
      (weierstrassSinIteratedMatrixTrunc d b α N) := by
  refine exists_twoParamHolderWith_nat_matrix_of_entries (weierstrassSinIteratedMatrixTrunc d b α)
    fun i j ↦ ?_
  let ε : ℝ := min (α i - (β : ℝ)) (α j - (β : ℝ))
  have hε₀ : 0 < ε := lt_min (sub_pos.mpr (hβ i)) (sub_pos.mpr (hβ j))
  have hε₁ : ε ≤ α i - (β : ℝ) := min_le_left _ _
  have hε₂ : ε ≤ α j - (β : ℝ) := min_le_right _ _
  obtain ⟨Cij, hCij, hbound⟩ := exists_abs_weierstrassSinIteratedIntegralTrunc_le
    (hb i) (hb j) (hα i).1 (hα i).2 (hα j).1 (hα j).2 hε₀ (lt_min (by linarith) (by linarith))
  refine ⟨Cij, hCij, fun N s t ↦ ?_⟩
  have hd_le : |(t : ℝ) - (s : ℝ)| ≤ 1 := by
    simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using dist_Icc_one_le_one s t
  exact (hbound N hd_le).trans (mul_le_mul_of_nonneg_left
    (rpow_sub_Icc_le_dist hβ₀ hε₁ hε₂ s t) hCij.le)

/-- Uniform `RoughPath.TwoParamHolderWith` bound on `weierstrassSinIteratedMatrix` at exponent
$2\beta$. -/
theorem exists_twoParamHolderWith_weierstrassSinIteratedMatrix {d : ℕ} {b : Fin d → ℕ}
    {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {β : ℝ≥0}
    (hβ₀ : 0 < (β : ℝ)) (hβ : ∀ i, (β : ℝ) < α i) :
    ∃ C : ℝ≥0, 0 < C ∧ TwoParamHolderWith C (2 * β) (weierstrassSinIteratedMatrix d b α) := by
  obtain ⟨C, hC, hN⟩ := exists_twoParamHolderWith_weierstrassSinIteratedMatrixTrunc hb hα hβ₀ hβ
  refine ⟨C, hC, twoParamHolderWith_iff.mpr fun s t ↦ le_of_tendsto
    (tendsto_weierstrassSinIteratedMatrixTrunc hb (fun i ↦ (hα i).1) (s, t)).norm
    (Filter.Eventually.of_forall fun N ↦ (twoParamHolderWith_iff.mp (hN N)) s t)⟩

/-- Uniform $N$-independent `RoughPath.nnTwoParamHolderNorm` bound on
`weierstrassIteratedMatrixTrunc` across all $N \in \mathbb{N}$ whenever $b_i \ge 2$,
$0 < \alpha_i < 1$, and $0 < \beta < \min_i \alpha_i$. -/
theorem exists_nnTwoParamHolderNorm_weierstrassIteratedMatrixTrunc_le {d : ℕ} {b : Fin d → ℕ}
    {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {β : ℝ≥0}
    (hβ₀ : 0 < (β : ℝ)) (hβ : ∀ i, (β : ℝ) < α i) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ N : ℕ,
      nnTwoParamHolderNorm (2 * β) (weierstrassIteratedMatrixTrunc d b α N) ≤ C := by
  obtain ⟨C, hC, hN⟩ := exists_twoParamHolderWith_weierstrassIteratedMatrixTrunc hb hα hβ₀ hβ
  exact ⟨C, hC, fun N ↦ (hN N).nnTwoParamHolderNorm_le⟩

/-- Uniform $N$-independent `RoughPath.nnTwoParamHolderNorm` bound on
`weierstrassSinIteratedMatrixTrunc` across all $N \in \mathbb{N}$. -/
theorem exists_nnTwoParamHolderNorm_weierstrassSinIteratedMatrixTrunc_le {d : ℕ} {b : Fin d → ℕ}
    {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {β : ℝ≥0}
    (hβ₀ : 0 < (β : ℝ)) (hβ : ∀ i, (β : ℝ) < α i) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ N : ℕ,
      nnTwoParamHolderNorm (2 * β) (weierstrassSinIteratedMatrixTrunc d b α N) ≤ C := by
  obtain ⟨C, hC, hN⟩ := exists_twoParamHolderWith_weierstrassSinIteratedMatrixTrunc hb hα hβ₀ hβ
  exact ⟨C, hC, fun N ↦ (hN N).nnTwoParamHolderNorm_le⟩

/-- Coordinatewise $(a, b)$ vs. $(b, \alpha)$ equivalence for `weierstrassIteratedMatrixTrunc` and
`weierstrassIteratedMatrixABTrunc`. -/
theorem weierstrassIteratedMatrixABTrunc_neg_log_div_log {d : ℕ} {a : Fin d → ℝ} {b : Fin d → ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 2 ≤ b i) (N : ℕ) :
    weierstrassIteratedMatrixTrunc d b (fun i ↦ -Real.log (a i) / Real.log (b i : ℝ)) N =
      weierstrassIteratedMatrixABTrunc d a b N := by
  ext st i j
  exact weierstrassIteratedIntegralABTrunc_neg_log_div_log (ha i) (hb i) (ha j) (hb j) N
    st.1 st.2

/-- Coordinatewise $(a, b)$ vs. $(b, \alpha)$ equivalence for `weierstrassIteratedMatrix` and
`weierstrassIteratedMatrixAB`. -/
theorem weierstrassIteratedMatrixAB_neg_log_div_log {d : ℕ} {a : Fin d → ℝ} {b : Fin d → ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 2 ≤ b i) :
    weierstrassIteratedMatrix d b (fun i ↦ -Real.log (a i) / Real.log (b i : ℝ)) =
      weierstrassIteratedMatrixAB d a b := by
  ext st i j
  exact weierstrassIteratedIntegralAB_neg_log_div_log (ha i) (hb i) (ha j) (hb j) st.1 st.2

/-- Chen's multiplicative relation for `weierstrassIteratedMatrixAB` above `weierstrassVecAB` across
all $s, u, t \in [0, 1]$ when $0 < a_i < 1$ and $b_i \ge 2$. -/
theorem weierstrassIteratedMatrixAB_chen {d : ℕ} {a : Fin d → ℝ} {b : Fin d → ℕ}
    (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1) (hb : ∀ i, 2 ≤ b i) (s u t : Set.Icc (0 : ℝ) 1) :
    weierstrassIteratedMatrixAB d a b (s, t) - weierstrassIteratedMatrixAB d a b (s, u) -
        weierstrassIteratedMatrixAB d a b (u, t) =
      euclidOuterProdCLM d (weierstrassVecAB d a b u - weierstrassVecAB d a b s)
        (weierstrassVecAB d a b t - weierstrassVecAB d a b u) := by
  have hα : ∀ i, 0 < -Real.log (a i) / Real.log (b i : ℝ) := fun i ↦
    div_pos (neg_pos.mpr (Real.log_neg (ha0 i) (ha1 i)))
      (Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (hb i)))
  have hvec : weierstrassVec d b (fun i ↦ -Real.log (a i) / Real.log (b i : ℝ)) =
      weierstrassVecAB d a b := by
    ext t : 1
    exact PiLp.ext fun i ↦ congrFun (weierstrassCos_neg_log_div_log (ha0 i) (hb i)) t
  rw [← weierstrassIteratedMatrixAB_neg_log_div_log ha0 hb, ← hvec]
  exact weierstrassIteratedMatrix_chen hb hα s u t

/-- Step-two geometric shuffle identity for `weierstrassIteratedMatrixAB` above `weierstrassVecAB`
across all $s, t \in [0, 1]$ when $0 < a_i < 1$ and $b_i \ge 2$. -/
theorem weierstrassIteratedMatrixAB_shuffle {d : ℕ} {a : Fin d → ℝ} {b : Fin d → ℕ}
    (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1) (hb : ∀ i, 2 ≤ b i) (s t : Set.Icc (0 : ℝ) 1) :
    weierstrassIteratedMatrixAB d a b (s, t) +
        euclidTransposeCLM d (weierstrassIteratedMatrixAB d a b (s, t)) =
      euclidOuterProdCLM d (weierstrassVecAB d a b t - weierstrassVecAB d a b s)
        (weierstrassVecAB d a b t - weierstrassVecAB d a b s) := by
  have hα : ∀ i, 0 < -Real.log (a i) / Real.log (b i : ℝ) := fun i ↦
    div_pos (neg_pos.mpr (Real.log_neg (ha0 i) (ha1 i)))
      (Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (hb i)))
  have hvec : weierstrassVec d b (fun i ↦ -Real.log (a i) / Real.log (b i : ℝ)) =
      weierstrassVecAB d a b := by
    ext t : 1
    exact PiLp.ext fun i ↦ congrFun (weierstrassCos_neg_log_div_log (ha0 i) (hb i)) t
  rw [← weierstrassIteratedMatrixAB_neg_log_div_log ha0 hb, ← hvec]
  exact weierstrassIteratedMatrix_shuffle hb hα s t

/-- Matrix supremum tail bound with geometric rate $r^N$: for $d \ge 1$, $b_i \ge 2$,
$\alpha_i > 0$, $0 < \varepsilon' < \min_i \alpha_i$, and
$r = \max_i b_i^{-\alpha_i + \varepsilon'} \in (0, 1)$, there exists $C > 0$ depending only on
$(d, b, \alpha, \varepsilon')$ such that
$\|\mathbb{A}(s, t) - \mathbb{A}_N(s, t)\| \le C r^N$ for all $N \in \mathbb{N}$ and
$s, t \in [0, 1]$. -/
theorem exists_norm_weierstrassIteratedMatrix_sub_trunc_le (d : ℕ) [NeZero d]
    {b : Fin d → ℕ} {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) {ε' : ℝ}
    (hε'₀ : 0 < ε') (hε' : ∀ i, ε' < α i) :
    let r : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (b i : ℝ) ^ (-α i + ε')
    0 < r ∧ r < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (s t : Set.Icc (0 : ℝ) 1),
      ‖weierstrassIteratedMatrix d b α (s, t) -
          weierstrassIteratedMatrixTrunc d b α N (s, t)‖ ≤ C * r ^ N := by
  classical
  intro r
  have hr_entry_pos : ∀ i : Fin d, 0 < (b i : ℝ) ^ (-α i + ε') := fun i ↦
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (hb i)) _
  have hr_entry_lt : ∀ i : Fin d, (b i : ℝ) ^ (-α i + ε') < 1 := fun i ↦
    Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (hb i)) (by linarith [hε' i])
  have hr_pos : 0 < r := (hr_entry_pos 0).trans_le
    (Finset.le_sup' (fun i ↦ (b i : ℝ) ^ (-α i + ε')) (Finset.mem_univ 0))
  have hr_lt : r < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hr_entry_lt i
  have hent : ∀ i j : Fin d, ∃ Cij : ℝ, 0 < Cij ∧ ∀ (N : ℕ) (s t : Set.Icc (0 : ℝ) 1),
      |weierstrassIteratedMatrix d b α (s, t) i j -
          weierstrassIteratedMatrixTrunc d b α N (s, t) i j| ≤
        Cij * r ^ N := fun i j ↦ by
    obtain ⟨Cij, hCij, htail⟩ := exists_abs_weierstrassIteratedIntegral_sub_trunc_le
      (hb i) (hb j) hε'₀ (lt_min (hε' i) (hε' j))
    refine ⟨2 * Cij, by positivity, fun N s t ↦ ?_⟩
    have hb_r : ∀ k : Fin d, (b k : ℝ) ^ ((-α k + ε') * (N : ℝ)) ≤ r ^ N := fun k ↦ by
      have hpow : (b k : ℝ) ^ ((-α k + ε') * (N : ℝ)) =
          ((b k : ℝ) ^ (-α k + ε')) ^ N := by
        rw [← Real.rpow_natCast ((b k : ℝ) ^ (-α k + ε')) N,
          ← Real.rpow_mul (Nat.cast_nonneg (b k))]
      rw [hpow]
      exact pow_le_pow_left₀ (hr_entry_pos k).le
        (Finset.le_sup' (fun m ↦ (b m : ℝ) ^ (-α m + ε')) (Finset.mem_univ k)) N
    have hsum_le : (b i : ℝ) ^ ((-α i + ε') * (N : ℝ)) +
        (b j : ℝ) ^ ((-α j + ε') * (N : ℝ)) ≤ 2 * r ^ N := by
      linarith [hb_r i, hb_r j]
    refine (htail N s t).trans ?_
    exact (mul_le_mul_of_nonneg_left hsum_le hCij.le).trans_eq (by ring)
  choose Cij hCij_pos hCij_le using hent
  let C : ℝ := ∑ i : Fin d, ∑ j : Fin d, Cij i j + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, Cij i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hCij_pos i j).le
    linarith
  refine ⟨hr_pos, hr_lt, C, hC_pos, fun N s t ↦ ?_⟩
  have hC_ge : ∀ i j : Fin d, Cij i j ≤ C := fun i j ↦ by
    have h1 : Cij i j ≤ ∑ j' : Fin d, Cij i j' :=
      Finset.single_le_sum (fun j' _ ↦ (hCij_pos i j').le) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin d, Cij i j' ≤ ∑ i' : Fin d, ∑ j' : Fin d, Cij i' j' :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ (hCij_pos i' j').le)
        (Finset.mem_univ i)
    dsimp [C]; linarith
  refine (Matrix.norm_le_iff (mul_nonneg hC_pos.le (pow_nonneg hr_pos.le N))).mpr fun i j ↦ ?_
  rw [Matrix.sub_apply, Real.norm_eq_abs]
  exact (hCij_le i j N s t).trans
    (mul_le_mul_of_nonneg_right (hC_ge i j) (pow_nonneg hr_pos.le N))

end Papers.arxiv_2304_11646
