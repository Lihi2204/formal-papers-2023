module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Kong, Hongfei Fu, "A fast fractional
   block-centered finite difference method for two-sided space-fractional diffusion equations on
   general nonuniform grids", arXiv:2312.10577, https://arxiv.org/abs/2312.10577. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import PaperLib.NumericalAnalysis.Approximation.SumOfExponentials
public import Papers.arxiv_2312_10577.DirectBCFD

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import PaperLib.Analysis.SpecialFunctions.RieszFlux

/-!
# Fast Sum-of-Exponentials Fractional CN-BCFD Scheme and Matrix-Free Operators

Formalizes the local/history decomposition of Riemann–Liouville fractional integrals, the exact
sum-of-exponentials (SOE) exponential-moment recurrences $\mathcal{S}_{i,s}^{L,n}$ and
$\mathcal{S}_{i,s}^{R,n}$, the fast fractional integral approximations $g_i^{f,L,n}$ and
$g_i^{f,R,n}$, the fast Crank–Nicolson BCFD scheme, the Hadamard-product matrix-free operators
$\bm{B}^{L,n}\bm{v}$, $\bm{B}^{R,n}\bm{v}$, and $\bm{B}^n\bm{v}$, and Algorithm 1 from Section 3
(`\eqref{equ:left-frac-inte}`–`\eqref{equ:AL}` and `\label{alg:mv1}`) of Meijie Kong and Hongfei
Fu, "A fast fractional block-centered finite difference method for two-sided space-fractional
diffusion equations on general nonuniform grids" (`arXiv:2312.10577`).

## Main declarations

* `Papers.arxiv_2312_10577.localFracIntegralL`,
  `Papers.arxiv_2312_10577.historyFracIntegralL`,
  `Papers.arxiv_2312_10577.riemannLiouvilleIntegral_eq_history_add_local`,
  `Papers.arxiv_2312_10577.localFracIntegralR`,
  `Papers.arxiv_2312_10577.historyFracIntegralR`,
  `Papers.arxiv_2312_10577.riemannLiouvilleIntegralRight_eq_local_add_history`: local and
  history decomposition `\eqref{equ:left-frac-inte}`–`\eqref{equ:right-frac-inte}`.
* `Papers.arxiv_2312_10577.muL`, `Papers.arxiv_2312_10577.nuL`,
  `Papers.arxiv_2312_10577.muR`, `Papers.arxiv_2312_10577.nuR`,
  `Papers.arxiv_2312_10577.localFracIntegralL_piecewiseLinearInterp_eq`,
  `Papers.arxiv_2312_10577.localFracIntegralR_piecewiseLinearInterp_eq`: exact local weights
  `\eqref{equ:fast-inte-1}`–`\eqref{equ:fast-inte-2}` and `\eqref{equ:fast-inte-3}`.
* `Papers.arxiv_2312_10577.etaL`, `Papers.arxiv_2312_10577.zetaL`,
  `Papers.arxiv_2312_10577.rhoL`, `Papers.arxiv_2312_10577.sigmaL`,
  `Papers.arxiv_2312_10577.historyMomentL`,
  `Papers.arxiv_2312_10577.historyMomentL_eq_integral`,
  `Papers.arxiv_2312_10577.etaR`, `Papers.arxiv_2312_10577.zetaR`,
  `Papers.arxiv_2312_10577.rhoR`, `Papers.arxiv_2312_10577.sigmaR`,
  `Papers.arxiv_2312_10577.historyMomentR`,
  `Papers.arxiv_2312_10577.historyMomentR_eq_integral`: exact $\mathcal{O}(1)$ exponential
  moment recurrences `\eqref{equ:his:e2}`–`\eqref{equ:recur-rela-r}` and integral equivalence.
* `Papers.arxiv_2312_10577.fastLeftFracApprox`,
  `Papers.arxiv_2312_10577.fastRightFracApprox`,
  `Papers.arxiv_2312_10577.fastLeftFracApprox_eq_integral`,
  `Papers.arxiv_2312_10577.fastRightFracApprox_eq_integral`: fast fractional integral
  approximations `\eqref{equ:fast-inte-appr-l}`–`\eqref{equ:fast-inte-appr-r}` and exact kernel
  integral representations.
* `Papers.arxiv_2312_10577.fastFluxHalf`, `Papers.arxiv_2312_10577.IsFastCNBCFDSolution`,
  `Papers.arxiv_2312_10577.fastStiffnessMulL`, `Papers.arxiv_2312_10577.fastStiffnessMulR`,
  `Papers.arxiv_2312_10577.fastStiffnessMul`,
  `Papers.arxiv_2312_10577.fastStiffnessMul_apply_eq`,
  `Papers.arxiv_2312_10577.isFastCNBCFDSolution_iff_matrixFreeSystem`,
  `Papers.arxiv_2312_10577.fastMatVecAlg`,
  `Papers.arxiv_2312_10577.fastMatVecAlg_eq_fastStiffnessMul`: fast CN-BCFD scheme
  `\eqref{equ:sche-fcn-bcfd}`, matrix-free operators `\eqref{equ:matrix form:f}`–
  `\eqref{equ:mv-BR}`, and Algorithm 1.

## Source correspondence

* `Fast_BCFD.Revision.tex`:
  - Section 3, `\eqref{equ:left-frac-inte}`–`\eqref{equ:right-frac-inte}`:
    `localFracIntegralL`, `historyFracIntegralL`, `riemannLiouvilleIntegral_eq_history_add_local`,
    `localFracIntegralR`, `historyFracIntegralR`,
    `riemannLiouvilleIntegralRight_eq_local_add_history`.
  - Section 3, `\eqref{equ:fast-inte-1}`–`\eqref{equ:fast-inte-2}`, `\eqref{equ:fast-inte-3}`:
    `muL`, `nuL`, `muR`, `nuR`, `localFracIntegralL_piecewiseLinearInterp_eq`,
    `localFracIntegralR_piecewiseLinearInterp_eq`.
  - Section 3, `\eqref{equ:his:e2}`–`\eqref{equ:recur-rela-r}`: `etaL`, `zetaL`, `rhoL`,
    `sigmaL`, `historyMomentL`, `historyMomentL_eq_integral`, `etaR`, `zetaR`, `rhoR`, `sigmaR`,
    `historyMomentR`, `historyMomentR_eq_integral`.
  - Section 3, `\eqref{equ:fast-inte-appr-l}`–`\eqref{equ:fast-inte-appr-r}`:
    `fastLeftFracApprox`, `fastRightFracApprox`, `fastLeftFracApprox_eq_integral`,
    `fastRightFracApprox_eq_integral`.
  - Section 3, `\eqref{equ:sche-fcn-bcfd}`–`\eqref{equ:mv-BR}` & `\label{alg:mv1}`:
    `fastFluxHalf`, `IsFastCNBCFDSolution`, `fastStiffnessMulL`, `fastStiffnessMulR`,
    `fastStiffnessMul`, `fastStiffnessMul_apply_eq`, `isFastCNBCFDSolution_iff_matrixFreeSystem`,
    `fastMatVecAlg`, `fastMatVecAlg_eq_fastStiffnessMul`.

## Formalization Notes

* Equation `\eqref{equ:AL}` (L681) prints $\mathcal{K}_{i+1/2}^{L,n}$ instead of
  $\mathcal{K}_{i+1/2}^{R,n}$ in the $(1 - \gamma) / h_i$ right-flux bracket for
  $(\bm{B}^n \bm{u}^n)_i$ ($2 \le i \le M - 1$).
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2312_10577

/-! ### 1. Local and History Decomposition of Riemann–Liouville Fractional Integrals -/

/-- Local part $\mathcal{J}_{loc,i}^L[u]$ of the left-sided Riemann–Liouville fractional
integral at node $x_i$ (`\eqref{equ:left-frac-inte}`):
$\int_a^{x_1} \frac{(x_1 - \xi)^{1-\alpha}}{\Gamma(2-\alpha)} u(\xi) \, d\xi$ for $i = 0$, and
$\int_{x_{i-1}}^{x_i} \frac{(x_i - \xi)^{1-\alpha}}{\Gamma(2-\alpha)} u(\xi) \, d\xi$ for
$0 < i$. -/
def localFracIntegralL {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (u : ℝ → ℝ) (i : Fin M) : ℝ :=
  let c := if hi : 0 < i.1 then G.staggeredNode ⟨i.1 - 1, by omega⟩ else G.a
  ∫ ξ in c..G.staggeredNode i,
    ((G.staggeredNode i - ξ) ^ (1 - α) / Real.Gamma (2 - α)) * u ξ

/-- History part $\mathcal{J}_{his,i}^L[u]$ of the left-sided Riemann–Liouville fractional
integral at node $x_i$ (`\eqref{equ:left-frac-inte}`): $0$ for $i = 0$ and
$\int_a^{x_{i-1}} \frac{(x_i - \xi)^{1-\alpha}}{\Gamma(2-\alpha)} u(\xi) \, d\xi$ for
$0 < i$. -/
def historyFracIntegralL {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (u : ℝ → ℝ)
    (i : Fin M) : ℝ :=
  if hi : 0 < i.1 then
    ∫ ξ in G.a..G.staggeredNode ⟨i.1 - 1, by omega⟩,
      ((G.staggeredNode i - ξ) ^ (1 - α) / Real.Gamma (2 - α)) * u ξ
  else 0

/-- Definitional unfolding of `historyFracIntegralL`. -/
lemma historyFracIntegralL_def {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (u : ℝ → ℝ)
    (i : Fin M) :
    historyFracIntegralL G α u i =
      if hi : 0 < i.1 then
        ∫ ξ in G.a..G.staggeredNode ⟨i.1 - 1, by omega⟩,
          ((G.staggeredNode i - ξ) ^ (1 - α) / Real.Gamma (2 - α)) * u ξ
      else 0 := rfl

/-- Exact split ${}_a\mathcal{J}_{x_i}^{2-\alpha} u(x_i) =
\mathcal{J}_{his,i}^L[u] + \mathcal{J}_{loc,i}^L[u]$ (`\eqref{equ:left-frac-inte}`). -/
theorem riemannLiouvilleIntegral_eq_history_add_local {M : ℕ} (G : NonuniformGrid M)
    {α : ℝ} (hα2 : α < 2) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc G.a G.b)) (i : Fin M) :
    MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a u (G.staggeredNode i) =
      historyFracIntegralL G α u i + localFracIntegralL G α u i := by
  have hM := G.hM
  have hβ : (0 : ℝ) < 2 - α := sub_pos.mpr hα2
  have hexp : (2 - α - 1 : ℝ) = 1 - α := by ring
  by_cases hi0 : 0 < i.1
  · set ip : Fin M := ⟨i.1 - 1, by omega⟩
    let p : Fin 3 → ℝ := fun
      | ⟨0, _⟩ => G.a
      | ⟨1, _⟩ => G.staggeredNode ip
      | ⟨2, _⟩ => G.staggeredNode i
    have ha_ip : G.a ≤ G.staggeredNode ip := (G.staggeredNode_mem_Ioo ip).1.le
    have hip_i : G.staggeredNode ip ≤ G.staggeredNode i :=
      G.strictMono_staggeredNode.monotone (Fin.mk_le_mk.mpr (by omega))
    have hp_mono : Monotone p := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact le_rfl | exact ha_ip |
          exact hip_i | exact ha_ip.trans hip_i
    have hp0 : p 0 = G.a := rfl
    have hp2 : p (Fin.last 2) = G.staggeredNode i := rfl
    have hint : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) G.a u (G.staggeredNode i) :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ
        (hu.mono (Set.Icc_subset_Icc_right (G.staggeredNode_mem_Ioo i).2.le))
    rw [MeasureTheory.riemannLiouvilleIntegral_eq_finset_sum_intervalIntegral
      hp_mono hp0 hp2 hint, Fin.sum_univ_two]
    simp only [smul_eq_mul, historyFracIntegralL, localFracIntegralL, hi0, ↓reduceDIte, hexp]
    rfl
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    let p : Fin 2 → ℝ := fun
      | ⟨0, _⟩ => G.a
      | ⟨1, _⟩ => G.staggeredNode ⟨0, by have := G.hM; omega⟩
    have ha0 : G.a ≤ G.staggeredNode ⟨0, by have := G.hM; omega⟩ :=
      (G.staggeredNode_mem_Ioo ⟨0, by have := G.hM; omega⟩).1.le
    have hp_mono : Monotone p := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact le_rfl | exact ha0
    have hp0 : p 0 = G.a := rfl
    have hp1 : p (Fin.last 1) = G.staggeredNode i := by rw [hi_eq]; rfl
    have hint : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) G.a u (G.staggeredNode i) :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ
        (hu.mono (Set.Icc_subset_Icc_right (G.staggeredNode_mem_Ioo i).2.le))
    rw [MeasureTheory.riemannLiouvilleIntegral_eq_finset_sum_intervalIntegral
      hp_mono hp0 hp1 hint, Fin.sum_univ_one]
    simp only [smul_eq_mul, historyFracIntegralL, localFracIntegralL, hi0, ↓reduceDIte, zero_add,
      hexp]
    have hp_a : p (Fin.castSucc 0) = G.a := rfl
    have hp_b : p (Fin.succ 0) = G.staggeredNode i := hp1
    rw [hp_a, hp_b]

/-- Local part $\mathcal{J}_{loc,i}^R[u]$ of the right-sided Riemann–Liouville fractional
integral at node $x_i$ (`\eqref{equ:right-frac-inte}`):
$\int_{x_i}^{x_{i+1}} \frac{(\xi - x_i)^{1-\alpha}}{\Gamma(2-\alpha)} u(\xi) \, d\xi$ for
$i + 1 < M$, and
$\int_{x_M}^b \frac{(\xi - x_M)^{1-\alpha}}{\Gamma(2-\alpha)} u(\xi) \, d\xi$ for $i = M - 1$. -/
def localFracIntegralR {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (u : ℝ → ℝ) (i : Fin M) : ℝ :=
  let d := if hi : i.1 + 1 < M then G.staggeredNode ⟨i.1 + 1, hi⟩ else G.b
  ∫ ξ in G.staggeredNode i..d,
    ((ξ - G.staggeredNode i) ^ (1 - α) / Real.Gamma (2 - α)) * u ξ

/-- History part $\mathcal{J}_{his,i}^R[u]$ of the right-sided Riemann–Liouville fractional
integral at node $x_i$ (`\eqref{equ:right-frac-inte}`):
$\int_{x_{i+1}}^b \frac{(\xi - x_i)^{1-\alpha}}{\Gamma(2-\alpha)} u(\xi) \, d\xi$ for
$i + 1 < M$, and $0$ for $i = M - 1$. -/
def historyFracIntegralR {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (u : ℝ → ℝ)
    (i : Fin M) : ℝ :=
  if hi : i.1 + 1 < M then
    ∫ ξ in G.staggeredNode ⟨i.1 + 1, hi⟩..G.b,
      ((ξ - G.staggeredNode i) ^ (1 - α) / Real.Gamma (2 - α)) * u ξ
  else 0

/-- Definitional unfolding of `historyFracIntegralR`. -/
lemma historyFracIntegralR_def {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (u : ℝ → ℝ)
    (i : Fin M) :
    historyFracIntegralR G α u i =
      if hi : i.1 + 1 < M then
        ∫ ξ in G.staggeredNode ⟨i.1 + 1, hi⟩..G.b,
          ((ξ - G.staggeredNode i) ^ (1 - α) / Real.Gamma (2 - α)) * u ξ
      else 0 := rfl

/-- Exact split ${}_{x_i}\mathcal{J}_b^{2-\alpha} u(x_i) =
\mathcal{J}_{loc,i}^R[u] + \mathcal{J}_{his,i}^R[u]$ (`\eqref{equ:right-frac-inte}`). -/
theorem riemannLiouvilleIntegralRight_eq_local_add_history {M : ℕ} (G : NonuniformGrid M)
    {α : ℝ} (hα2 : α < 2) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc G.a G.b)) (i : Fin M) :
    MeasureTheory.riemannLiouvilleIntegralRight (2 - α) G.b u (G.staggeredNode i) =
      localFracIntegralR G α u i + historyFracIntegralR G α u i := by
  have hM := G.hM
  have hβ : (0 : ℝ) < 2 - α := sub_pos.mpr hα2
  have hexp : (2 - α - 1 : ℝ) = 1 - α := by ring
  by_cases hiM : i.1 + 1 < M
  · set inx : Fin M := ⟨i.1 + 1, hiM⟩
    let p : Fin 3 → ℝ := fun
      | ⟨0, _⟩ => G.staggeredNode i
      | ⟨1, _⟩ => G.staggeredNode inx
      | ⟨2, _⟩ => G.b
    have hi_inx : G.staggeredNode i ≤ G.staggeredNode inx :=
      G.strictMono_staggeredNode.monotone (Fin.mk_le_mk.mpr (Nat.le_succ i.1))
    have hinx_b : G.staggeredNode inx ≤ G.b := (G.staggeredNode_mem_Ioo inx).2.le
    have hp_mono : Monotone p := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact le_rfl | exact hi_inx |
          exact hinx_b | exact hi_inx.trans hinx_b
    have hp0 : p 0 = G.staggeredNode i := rfl
    have hp2 : p (Fin.last 2) = G.b := rfl
    have hint : MeasureTheory.RiemannLiouvilleIntegrableRight (2 - α) G.b u
        (G.staggeredNode i) :=
      MeasureTheory.riemannLiouvilleIntegrableRight_of_continuousOn hβ
        (hu.mono (Set.Icc_subset_Icc_left (G.staggeredNode_mem_Ioo i).1.le))
    rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_finset_sum_intervalIntegral
      hp_mono hp0 hp2 hint, Fin.sum_univ_two]
    simp only [smul_eq_mul, localFracIntegralR, historyFracIntegralR, hiM, ↓reduceDIte, hexp]
    rfl
  · have hi_eq : i = ⟨M - 1, by omega⟩ := Fin.ext (show i.1 = M - 1 by omega)
    let p : Fin 2 → ℝ := fun
      | ⟨0, _⟩ => G.staggeredNode ⟨M - 1, by omega⟩
      | ⟨1, _⟩ => G.b
    have hbL : G.staggeredNode ⟨M - 1, by omega⟩ ≤ G.b :=
      (G.staggeredNode_mem_Ioo ⟨M - 1, by omega⟩).2.le
    have hp_mono : Monotone p := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact le_rfl | exact hbL
    have hp0 : p 0 = G.staggeredNode i := by rw [hi_eq]
    have hp1 : p (Fin.last 1) = G.b := rfl
    have hint : MeasureTheory.RiemannLiouvilleIntegrableRight (2 - α) G.b u
        (G.staggeredNode i) :=
      MeasureTheory.riemannLiouvilleIntegrableRight_of_continuousOn hβ
        (hu.mono (Set.Icc_subset_Icc_left (G.staggeredNode_mem_Ioo i).1.le))
    rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_finset_sum_intervalIntegral
      hp_mono hp0 hp1 hint, Fin.sum_univ_one]
    simp only [smul_eq_mul, localFracIntegralR, historyFracIntegralR, hiM, ↓reduceDIte, add_zero,
      hexp]
    have hp_a : p (Fin.castSucc 0) = G.staggeredNode i := hp0
    have hp_b : p (Fin.succ 0) = G.b := rfl
    rw [hp_a, hp_b]

/-! ### 2. Local Quadrature Weights and Exponential Moment Recurrences -/

/-- Left-sided local fractional integral weight $\mu_{i+1}^L$ in `\eqref{equ:fast-inte-1}`–
`\eqref{equ:fast-inte-2}`: $q_{1,1}^L$ at $i = 0$, and
$\bigl(\frac{1}{\Gamma(3-\alpha)} - \frac{1}{\Gamma(4-\alpha)}\bigr) h_{i+1/2}^{2-\alpha}$
for $0 < i$. -/
def muL {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) : ℝ :=
  if hi : 0 < i.1 then
    (1 / Real.Gamma (3 - α) - 1 / Real.Gamma (4 - α)) *
      G.staggeredStepInterior ⟨i.1 - 1, by omega⟩ ^ (2 - α)
  else
    qL G α ⟨0, by have := G.hM; omega⟩ ⟨0, by have := G.hM; omega⟩

/-- Left-sided local fractional integral weight $\nu_{i+1}^L$ in `\eqref{equ:fast-inte-1}`–
`\eqref{equ:fast-inte-2}`: $q_{1,2}^L$ at $i = 0$, and
$\frac{h_{i+1/2}^{2-\alpha}}{\Gamma(4-\alpha)}$ for $0 < i$. -/
def nuL {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) : ℝ :=
  if hi : 0 < i.1 then
    G.staggeredStepInterior ⟨i.1 - 1, by omega⟩ ^ (2 - α) / Real.Gamma (4 - α)
  else
    qL G α ⟨0, by have := G.hM; omega⟩ ⟨1, by have := G.hM; omega⟩

/-- Right-sided local fractional integral weight $\mu_{i+1}^R$ in `\eqref{equ:fast-inte-3}`:
$\bigl(\frac{1}{\Gamma(3-\alpha)} - \frac{1}{\Gamma(4-\alpha)}\bigr) h_{i+3/2}^{2-\alpha}$ for
$i + 1 < M$, and $q_{M,M}^R$ at $i = M - 1$. -/
def muR {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) : ℝ :=
  if hi : i.1 + 1 < M then
    (1 / Real.Gamma (3 - α) - 1 / Real.Gamma (4 - α)) *
      G.staggeredStepInterior ⟨i.1, by omega⟩ ^ (2 - α)
  else
    qR G α ⟨M - 1, by have := G.hM; omega⟩ ⟨M - 1, by have := G.hM; omega⟩

/-- Definitional unfolding of `muR`. -/
lemma muR_def {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) :
    muR G α i =
      if hi : i.1 + 1 < M then
        (1 / Real.Gamma (3 - α) - 1 / Real.Gamma (4 - α)) *
          G.staggeredStepInterior ⟨i.1, by omega⟩ ^ (2 - α)
      else
        qR G α ⟨M - 1, by have := G.hM; omega⟩ ⟨M - 1, by have := G.hM; omega⟩ := rfl

/-- Right-sided local fractional integral weight $\nu_{i+1}^R$ in `\eqref{equ:fast-inte-3}`:
$\frac{h_{i+3/2}^{2-\alpha}}{\Gamma(4-\alpha)}$ for $i + 1 < M$, and $q_{M,M-1}^R$ at
$i = M - 1$. -/
def nuR {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) : ℝ :=
  if hi : i.1 + 1 < M then
    G.staggeredStepInterior ⟨i.1, by omega⟩ ^ (2 - α) / Real.Gamma (4 - α)
  else
    qR G α ⟨M - 1, by have := G.hM; omega⟩ ⟨M - 2, by have := G.hM; omega⟩

/-- Definitional unfolding of `nuR`. -/
lemma nuR_def {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i : Fin M) :
    nuR G α i =
      if hi : i.1 + 1 < M then
        G.staggeredStepInterior ⟨i.1, by omega⟩ ^ (2 - α) / Real.Gamma (4 - α)
      else
        qR G α ⟨M - 1, by have := G.hM; omega⟩ ⟨M - 2, by have := G.hM; omega⟩ := rfl

/-- Exact evaluation of the local left-sided integral $\mathcal{J}_{loc,i}^L[\mathcal{L}_h[v]]$
(`\eqref{equ:fast-inte-1}` and `\eqref{equ:local}`). -/
theorem localFracIntegralL_piecewiseLinearInterp_eq {M : ℕ} (G : NonuniformGrid M)
    {α : ℝ} (hα2 : α < 2) (v : Fin M → ℝ) (i : Fin M) :
    localFracIntegralL G α (G.piecewiseLinearInterp v) i =
      if hi : 0 < i.1 then
        muL G α i * v ⟨i.1 - 1, by omega⟩ + nuL G α i * v i
      else
        muL G α i * v ⟨0, by have := G.hM; omega⟩ + nuL G α i * v ⟨1, by have := G.hM; omega⟩ := by
  have hM := G.hM
  have hβ : (0 : ℝ) < 2 - α := sub_pos.mpr hα2
  by_cases hi0 : 0 < i.1
  · simp only [localFracIntegralL, hi0, ↓reduceDIte, muL, nuL]
    set ip : Fin M := ⟨i.1 - 1, by omega⟩
    set xp := G.staggeredNode ip
    set xi := G.staggeredNode i
    have hxp_lt : xp < xi := G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (by omega))
    have hsub1 : (⟨(⟨i.1 - 1, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ : Fin M) = i :=
      Fin.ext (by simp; omega)
    have hsub0 : (⟨(⟨i.1 - 1, by omega⟩ : Fin (M - 1)).1, by omega⟩ : Fin M) = ip := rfl
    have hcongr : (∫ ξ in xp..xi,
          ((xi - ξ) ^ (1 - α) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v ξ) =
        ∫ ξ in xp..xi, ((xi - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
          ((xi - ξ) / (xi - xp) * v ip + (ξ - xp) / (xi - xp) * v i) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le hxp_lt.le] at hξ
      have hle1 : G.staggeredNode ⟨(⟨i.1 - 1, by omega⟩ : Fin (M - 1)).1, by omega⟩ ≤ ξ := by
        simpa only [hsub0] using hξ.1
      have hle2 : ξ ≤ G.staggeredNode ⟨(⟨i.1 - 1, by omega⟩ : Fin (M - 1)).1 + 1, by
          simp; omega⟩ := by
        simpa only [hsub1] using hξ.2
      have hinter := G.piecewiseLinearInterp_eq_interior v ⟨i.1 - 1, by omega⟩ hle1 hle2
      rw [G.staggeredStepInterior_apply, hsub1, hsub0] at hinter
      change ((xi - ξ) ^ (1 - α) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v ξ = _
      rw [hinter, show (1 - α : ℝ) = 2 - α - 1 by ring]
      change ((xi - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
          (((xi - ξ) * v ip + (ξ - xp) * v i) / (xi - xp)) =
        ((xi - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
          ((xi - ξ) / (xi - xp) * v ip + (ξ - xp) / (xi - xp) * v i)
      ring
    rw [hcongr, MeasureTheory.integral_leftKernel_mul_affine hβ hxp_lt le_rfl,
      G.staggeredStepInterior_apply, hsub1, hsub0]
    change (v ip * (xi - xp) ^ (2 - α) - v i * (xi - xi) ^ (2 - α)) / Real.Gamma (2 - α + 1) +
        (v i - v ip) * ((xi - xp) ^ (2 - α + 1) - (xi - xi) ^ (2 - α + 1)) /
          (Real.Gamma (2 - α + 2) * (xi - xp)) =
      (1 / Real.Gamma (3 - α) - 1 / Real.Gamma (4 - α)) * (xi - xp) ^ (2 - α) * v ip +
        (xi - xp) ^ (2 - α) / Real.Gamma (4 - α) * v i
    rw [sub_self, Real.zero_rpow hβ.ne', Real.zero_rpow (by linarith : (2 - α : ℝ) + 1 ≠ 0),
      mul_zero, sub_zero, sub_zero, show (2 - α : ℝ) + 1 = 3 - α by ring,
      show (2 - α : ℝ) + 2 = 4 - α by ring]
    have hstep_ne : xi - xp ≠ 0 := (sub_pos.mpr hxp_lt).ne'
    have hpow : (xi - xp) ^ (3 - α) = (xi - xp) ^ (2 - α) * (xi - xp) := by
      rw [show (3 - α : ℝ) = (2 - α) + 1 by ring, Real.rpow_add_one hstep_ne]
    rw [hpow]
    field [hstep_ne]
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq]
    simp only [lt_irrefl, ↓reduceDIte]
    have hrl := riemannLiouvilleIntegral_eq_history_add_local G hα2
      (G.continuous_piecewiseLinearInterp v).continuousOn ⟨0, by omega⟩
    have hdir := riemannLiouvilleIntegral_piecewiseLinearInterp_eq G hα2 v ⟨0, by omega⟩
    rw [hrl, directLeftFracApprox_zero] at hdir
    have hhis0 : historyFracIntegralL G α (G.piecewiseLinearInterp v) ⟨0, by omega⟩ = 0 := by
      simp [historyFracIntegralL]
    rw [hhis0, zero_add] at hdir
    rw [hdir, muL, nuL]
    simp only [lt_irrefl, ↓reduceDIte]

/-- Exact evaluation of the local right-sided integral $\mathcal{J}_{loc,i}^R[\mathcal{L}_h[v]]$
(`\eqref{equ:fast-inte-3}`). -/
theorem localFracIntegralR_piecewiseLinearInterp_eq {M : ℕ} (G : NonuniformGrid M)
    {α : ℝ} (hα2 : α < 2) (v : Fin M → ℝ) (i : Fin M) :
    localFracIntegralR G α (G.piecewiseLinearInterp v) i =
      if hi : i.1 + 1 < M then
        nuR G α i * v i + muR G α i * v ⟨i.1 + 1, hi⟩
      else
        nuR G α i * v ⟨M - 2, by have := G.hM; omega⟩ +
          muR G α i * v ⟨M - 1, by have := G.hM; omega⟩ := by
  have hM := G.hM
  have hβ : (0 : ℝ) < 2 - α := sub_pos.mpr hα2
  by_cases hiM : i.1 + 1 < M
  · simp only [localFracIntegralR, hiM, ↓reduceDIte, nuR, muR]
    set xi := G.staggeredNode i
    set xnx := G.staggeredNode ⟨i.1 + 1, hiM⟩
    have hxi_lt : xi < xnx := G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    have hsub0 : (⟨(⟨i.1, by omega⟩ : Fin (M - 1)).1, by omega⟩ : Fin M) = i := rfl
    have hsub1 : (⟨(⟨i.1, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ : Fin M) =
        ⟨i.1 + 1, hiM⟩ := rfl
    have hcongr : (∫ ξ in xi..xnx,
          ((ξ - xi) ^ (1 - α) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v ξ) =
        ∫ ξ in xi..xnx, ((ξ - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
          ((xnx - ξ) / (xnx - xi) * v i + (ξ - xi) / (xnx - xi) * v ⟨i.1 + 1, hiM⟩) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le hxi_lt.le] at hξ
      have hle1 : G.staggeredNode ⟨(⟨i.1, by omega⟩ : Fin (M - 1)).1, by omega⟩ ≤ ξ := hξ.1
      have hle2 : ξ ≤ G.staggeredNode ⟨(⟨i.1, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ := hξ.2
      have hinter := G.piecewiseLinearInterp_eq_interior v ⟨i.1, by omega⟩ hle1 hle2
      rw [G.staggeredStepInterior_apply, hsub0, hsub1] at hinter
      change ((ξ - xi) ^ (1 - α) / Real.Gamma (2 - α)) * G.piecewiseLinearInterp v ξ = _
      rw [hinter, show (1 - α : ℝ) = 2 - α - 1 by ring]
      change ((ξ - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
          (((xnx - ξ) * v i + (ξ - xi) * v ⟨i.1 + 1, hiM⟩) / (xnx - xi)) =
        ((ξ - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
          ((xnx - ξ) / (xnx - xi) * v i + (ξ - xi) / (xnx - xi) * v ⟨i.1 + 1, hiM⟩)
      ring
    rw [hcongr, MeasureTheory.integral_rightKernel_mul_affine hβ le_rfl hxi_lt,
      G.staggeredStepInterior_apply, hsub0, hsub1]
    change (v ⟨i.1 + 1, hiM⟩ * (xnx - xi) ^ (2 - α) - v i * (xi - xi) ^ (2 - α)) /
          Real.Gamma (2 - α + 1) +
        (v i - v ⟨i.1 + 1, hiM⟩) * ((xnx - xi) ^ (2 - α + 1) - (xi - xi) ^ (2 - α + 1)) /
          (Real.Gamma (2 - α + 2) * (xnx - xi)) =
      (xnx - xi) ^ (2 - α) / Real.Gamma (4 - α) * v i +
        (1 / Real.Gamma (3 - α) - 1 / Real.Gamma (4 - α)) * (xnx - xi) ^ (2 - α) *
          v ⟨i.1 + 1, hiM⟩
    rw [sub_self, Real.zero_rpow hβ.ne', Real.zero_rpow (by linarith : (2 - α : ℝ) + 1 ≠ 0),
      mul_zero, sub_zero, sub_zero, show (2 - α : ℝ) + 1 = 3 - α by ring,
      show (2 - α : ℝ) + 2 = 4 - α by ring]
    have hstep_ne : xnx - xi ≠ 0 := (sub_pos.mpr hxi_lt).ne'
    have hpow : (xnx - xi) ^ (3 - α) = (xnx - xi) ^ (2 - α) * (xnx - xi) := by
      rw [show (3 - α : ℝ) = (2 - α) + 1 by ring, Real.rpow_add_one hstep_ne]
    rw [hpow]
    field [hstep_ne]
  · have hi_eq : i = ⟨M - 1, by omega⟩ := Fin.ext (show i.1 = M - 1 by omega)
    rw [hi_eq]
    have hnot : ¬ ((M - 1) + 1 < M) := by omega
    simp only [hnot, ↓reduceDIte]
    have hrl := riemannLiouvilleIntegralRight_eq_local_add_history G hα2
      (G.continuous_piecewiseLinearInterp v).continuousOn ⟨M - 1, by omega⟩
    have hdir :=
      riemannLiouvilleIntegralRight_piecewiseLinearInterp_eq G hα2 v ⟨M - 1, by omega⟩
    rw [hrl, directRightFracApprox_last] at hdir
    have hhis0 : historyFracIntegralR G α (G.piecewiseLinearInterp v) ⟨M - 1, by omega⟩ = 0 := by
      simp [historyFracIntegralR, hnot]
    rw [hhis0, add_zero] at hdir
    rw [hdir, nuR, muR]
    simp only [hnot, ↓reduceDIte]

/-- Exponential-moment quadrature weight $\eta_{i+1,s}^L$ in `\eqref{equ:recur-rela}` for
$0 < i < M$. -/
def etaL {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (i : Fin M) : ℝ :=
  if hi : 0 < i.1 then
    let hCurr := G.staggeredStep ⟨i.1, by omega⟩
    let hPrev := G.staggeredStep ⟨i.1 - 1, by omega⟩
    (Real.exp (-lam * hCurr) / lam) *
      (-Real.exp (-lam * hPrev) + (1 - Real.exp (-lam * hPrev)) / (lam * hPrev))
  else 0

/-- Exponential-moment quadrature weight $\zeta_{i+1,s}^L$ in `\eqref{equ:recur-rela}` for
$0 < i < M$. -/
def zetaL {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (i : Fin M) : ℝ :=
  if hi : 0 < i.1 then
    let hCurr := G.staggeredStep ⟨i.1, by omega⟩
    let hPrev := G.staggeredStep ⟨i.1 - 1, by omega⟩
    (Real.exp (-lam * hCurr) / lam) *
      (1 - (1 - Real.exp (-lam * hPrev)) / (lam * hPrev))
  else 0

/-- Left-sided exponential-moment recurrence weight $\rho_{i+1,s}^L$ in `\eqref{equ:recur-rela}`
for $0 < i < M$. -/
def rhoL {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (i : Fin M) : ℝ :=
  have hM := G.hM
  if i.1 = 1 then
    let h0 := G.cellSize ⟨0, by omega⟩
    let h1 := G.cellSize ⟨1, by omega⟩
    (2 * h0 + h1) / (h0 + h1) * etaL G lam i + zetaL G lam i
  else etaL G lam i

/-- Left-sided exponential-moment recurrence weight $\sigma_{i+1,s}^L$ in `\eqref{equ:recur-rela}`
for $0 < i < M$. -/
def sigmaL {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (i : Fin M) : ℝ :=
  have hM := G.hM
  if i.1 = 1 then
    let h0 := G.cellSize ⟨0, by omega⟩
    let h1 := G.cellSize ⟨1, by omega⟩
    (-(h0 / (h0 + h1))) * etaL G lam i
  else zetaL G lam i

/-- Left-sided exponential history moment $\mathcal{S}_{i+1,s}^{L,n}$ computed by the
$\mathcal{O}(1)$-per-step recurrence `\eqref{equ:recur-rela-l2}`–`\eqref{equ:recur-rela}` for
$i \in \mathrm{Fin}\ M$ (returning $0$ at $i = 0$). -/
def historyMomentL {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (v : Fin M → ℝ) : Fin M → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, hi1⟩ =>
      rhoL G lam ⟨1, hi1⟩ * v ⟨0, by omega⟩ + sigmaL G lam ⟨1, hi1⟩ * v ⟨1, hi1⟩
  | ⟨k + 2, hk2⟩ =>
      Real.exp (-lam * G.staggeredStepInterior ⟨k + 1, by omega⟩) *
          historyMomentL G lam v ⟨k + 1, by omega⟩ +
        rhoL G lam ⟨k + 2, hk2⟩ * v ⟨k, by omega⟩ +
        sigmaL G lam ⟨k + 2, hk2⟩ * v ⟨k + 1, by omega⟩

/-- Equation lemma for `historyMomentL` at index `0`. -/
lemma historyMomentL_at_zero {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (v : Fin M → ℝ)
    (h0 : 0 < M) : historyMomentL G lam v ⟨0, h0⟩ = 0 := by
  rw [historyMomentL]

/-- Equation lemma for `historyMomentL` at index `1`. -/
lemma historyMomentL_at_one {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (v : Fin M → ℝ)
    (h1 : 1 < M) :
    historyMomentL G lam v ⟨1, h1⟩ =
      rhoL G lam ⟨1, h1⟩ * v ⟨0, by omega⟩ + sigmaL G lam ⟨1, h1⟩ * v ⟨1, h1⟩ := by
  rw [historyMomentL]

/-- Equation lemma for `historyMomentL` at index `k + 2`. -/
lemma historyMomentL_at_add_two {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (v : Fin M → ℝ)
    (k : ℕ) (hk2 : k + 2 < M) :
    historyMomentL G lam v ⟨k + 2, hk2⟩ =
      Real.exp (-lam * G.staggeredStepInterior ⟨k + 1, by omega⟩) *
          historyMomentL G lam v ⟨k + 1, by omega⟩ +
        rhoL G lam ⟨k + 2, hk2⟩ * v ⟨k, by omega⟩ +
        sigmaL G lam ⟨k + 2, hk2⟩ * v ⟨k + 1, by omega⟩ := by
  rw [historyMomentL]

private lemma historyMomentL_eq_integral_nat {M : ℕ} (G : NonuniformGrid M) {lam : ℝ}
    (hlam : 0 < lam) (v : Fin M → ℝ) :
    ∀ (k : ℕ) (hk : k + 1 < M),
      historyMomentL G lam v ⟨k + 1, hk⟩ =
        ∫ ξ in G.a..G.staggeredNode ⟨k, by omega⟩,
          G.piecewiseLinearInterp v ξ * Real.exp (-lam * (G.staggeredNode ⟨k + 1, hk⟩ - ξ))
  | 0, hk => by
    have hM := G.hM
    rw [historyMomentL]
    set i0 : Fin M := ⟨0, by omega⟩
    set i1 : Fin M := ⟨1, hk⟩
    set x0 := G.staggeredNode i0
    set x1 := G.staggeredNode i1
    have hcongr : (∫ ξ in G.a..x0,
          G.piecewiseLinearInterp v ξ * Real.exp (-lam * (x1 - ξ))) =
        ∫ ξ in G.a..x0, Real.exp (-lam * (x1 - ξ)) *
          ((x0 - ξ) / (x0 - G.a) * G.extrapLeft v + (ξ - G.a) / (x0 - G.a) * v i0) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le G.a_lt_staggeredNode_zero.le] at hξ
      rw [G.piecewiseLinearInterp_eq_left v hξ.2, G.staggeredStepLeft_def]
      ring
    rw [hcongr, MeasureTheory.integral_exp_left_mul_affine hlam G.a_lt_staggeredNode_zero]
    have hstep1 : G.staggeredStep ⟨1, by omega⟩ = x1 - x0 := by
      rw [G.staggeredStep_interior_eq ⟨0, by omega⟩, G.staggeredStepInterior_apply]
    have hstep0 : G.staggeredStep ⟨0, by omega⟩ = x0 - G.a := by
      change G.staggeredStep 0 = x0 - G.a
      rw [G.staggeredStep_zero_eq, G.staggeredStepLeft_def]
    have hsplit : x1 - G.a = (x1 - x0) + (x0 - G.a) := by ring
    have hexp_split : Real.exp (-lam * (x1 - G.a)) =
        Real.exp (-lam * (x1 - x0)) * Real.exp (-lam * (x0 - G.a)) := by
      rw [hsplit, ← Real.exp_add]; congr 1; ring
    have hsL_ne : x0 - G.a ≠ 0 := G.staggeredStepLeft_pos.ne'
    have hden : G.cellSize i0 + G.cellSize i1 ≠ 0 :=
      (add_pos (G.cellSize_pos i0) (G.cellSize_pos i1)).ne'
    have hext : G.extrapLeft v =
        ((2 * G.cellSize i0 + G.cellSize i1) * v i0 - G.cellSize i0 * v i1) /
          (G.cellSize i0 + G.cellSize i1) := rfl
    have h01 : (0 : ℕ) < 1 := Nat.zero_lt_one
    dsimp only [i0, i1]
    simp only [rhoL, sigmaL, etaL, zetaL, h01, ↓reduceDIte, ↓reduceIte, hstep1, hstep0]
    rw [hexp_split, hext]
    field [hlam.ne', hsL_ne, hden]
  | k + 1, hk => by
    have hM := G.hM
    have ih' := historyMomentL_eq_integral_nat G hlam v k (by omega)
    set xk := G.staggeredNode ⟨k, by omega⟩
    set xk1 := G.staggeredNode ⟨k + 1, by omega⟩
    set xk2 := G.staggeredNode ⟨k + 2, hk⟩
    have hxk_xk1 : xk < xk1 := G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hint1 : IntervalIntegrable
        (fun ξ ↦ G.piecewiseLinearInterp v ξ * Real.exp (-lam * (xk2 - ξ)))
        MeasureTheory.volume G.a xk :=
      ((G.continuous_piecewiseLinearInterp v).mul
        (by fun_prop : Continuous fun ξ : ℝ ↦
          Real.exp (-lam * (xk2 - ξ)))).continuousOn.intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun ξ ↦ G.piecewiseLinearInterp v ξ * Real.exp (-lam * (xk2 - ξ)))
        MeasureTheory.volume xk xk1 :=
      ((G.continuous_piecewiseLinearInterp v).mul
        (by fun_prop : Continuous fun ξ : ℝ ↦
          Real.exp (-lam * (xk2 - ξ)))).continuousOn.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hpart1 : (∫ ξ in G.a..xk,
          G.piecewiseLinearInterp v ξ * Real.exp (-lam * (xk2 - ξ))) =
        Real.exp (-lam * G.staggeredStepInterior ⟨k + 1, by omega⟩) *
          historyMomentL G lam v ⟨k + 1, by omega⟩ := by
      rw [ih', ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [G.staggeredStepInterior_apply]
      have hsub1 : (⟨(⟨k + 1, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ : Fin M) =
          ⟨k + 2, hk⟩ := rfl
      have hsub0 : (⟨(⟨k + 1, by omega⟩ : Fin (M - 1)).1, by omega⟩ : Fin M) =
          ⟨k + 1, by omega⟩ := rfl
      rw [hsub1, hsub0]
      change G.piecewiseLinearInterp v ξ * Real.exp (-lam * (xk2 - ξ)) =
        Real.exp (-lam * (xk2 - xk1)) *
          (G.piecewiseLinearInterp v ξ * Real.exp (-lam * (xk1 - ξ)))
      calc G.piecewiseLinearInterp v ξ * Real.exp (-lam * (xk2 - ξ))
          = G.piecewiseLinearInterp v ξ *
              (Real.exp (-lam * (xk2 - xk1)) * Real.exp (-lam * (xk1 - ξ))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = Real.exp (-lam * (xk2 - xk1)) *
              (G.piecewiseLinearInterp v ξ * Real.exp (-lam * (xk1 - ξ))) := by
            ring
    have hpart2 : (∫ ξ in xk..xk1,
          G.piecewiseLinearInterp v ξ * Real.exp (-lam * (xk2 - ξ))) =
        rhoL G lam ⟨k + 2, hk⟩ * v ⟨k, by omega⟩ +
          sigmaL G lam ⟨k + 2, hk⟩ * v ⟨k + 1, by omega⟩ := by
      have hcongr : (∫ ξ in xk..xk1,
            G.piecewiseLinearInterp v ξ * Real.exp (-lam * (xk2 - ξ))) =
          ∫ ξ in xk..xk1, Real.exp (-lam * (xk2 - ξ)) *
            ((xk1 - ξ) / (xk1 - xk) * v ⟨k, by omega⟩ +
              (ξ - xk) / (xk1 - xk) * v ⟨k + 1, by omega⟩) := by
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [Set.uIcc_of_le hxk_xk1.le] at hξ
        rw [G.piecewiseLinearInterp_eq_interior v ⟨k, by omega⟩ hξ.1 hξ.2,
          G.staggeredStepInterior_apply]
        ring
      rw [hcongr, MeasureTheory.integral_exp_left_mul_affine hlam hxk_xk1]
      have hstep_c : G.staggeredStep ⟨k + 2, by omega⟩ = xk2 - xk1 := by
        rw [G.staggeredStep_interior_eq ⟨k + 1, by omega⟩, G.staggeredStepInterior_apply]
      have hstep_p : G.staggeredStep ⟨k + 2 - 1, by omega⟩ = xk1 - xk := by
        rw [show (⟨k + 2 - 1, by omega⟩ : Fin (M + 1)) = ⟨k + 1, by omega⟩ from
          Fin.ext (by simp), G.staggeredStep_interior_eq ⟨k, by omega⟩,
          G.staggeredStepInterior_apply]
      have hsplit : xk2 - xk = (xk2 - xk1) + (xk1 - xk) := by ring
      have hexp_split : Real.exp (-lam * (xk2 - xk)) =
          Real.exp (-lam * (xk2 - xk1)) * Real.exp (-lam * (xk1 - xk)) := by
        rw [hsplit, ← Real.exp_add]; congr 1; ring
      have hne1 : k + 2 ≠ 1 := by omega
      have hk2pos : 0 < k + 2 := by omega
      have hstep_ne : xk1 - xk ≠ 0 := (sub_pos.mpr hxk_xk1).ne'
      simp only [rhoL, sigmaL, etaL, zetaL, hk2pos, ↓reduceDIte, hne1, ↓reduceIte,
        hstep_c, hstep_p]
      rw [hexp_split]
      field [hlam.ne', hstep_ne]
    rw [historyMomentL, hpart1, hpart2, add_assoc]

/-- Exact equivalence between the left-sided exponential recurrence `historyMomentL` and the
history integral $\mathcal{S}_{i,s}^{L,n} = \int_a^{x_{i-1}} \mathcal{L}_h[v](\xi)
e^{-\lambda_s (x_i - \xi)} \, d\xi$ (`\eqref{equ:his:e2}`–`\eqref{equ:recur-rela}`) for all
$1 \le i < M$ and $\lambda_s > 0$. -/
theorem historyMomentL_eq_integral {M : ℕ} (G : NonuniformGrid M) {lam : ℝ} (hlam : 0 < lam)
    (v : Fin M → ℝ) (i : Fin M) (hi : 0 < i.1) :
    historyMomentL G lam v i =
      ∫ ξ in G.a..G.staggeredNode ⟨i.1 - 1, by omega⟩,
        G.piecewiseLinearInterp v ξ * Real.exp (-lam * (G.staggeredNode i - ξ)) := by
  obtain ⟨k, hik⟩ : ∃ k : ℕ, i.1 = k + 1 := Nat.exists_eq_succ_of_ne_zero hi.ne'
  cases i with
  | mk val isLt =>
    dsimp only at hi hik
    subst hik
    simpa only [Nat.add_sub_cancel] using historyMomentL_eq_integral_nat G hlam v k isLt

/-- Right-sided exponential-moment quadrature weight $\eta_{i+1,s}^R$ in `\eqref{equ:recur-rela-r}`
for $0 \le i < M - 1$. -/
def etaR {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (i : Fin M) : ℝ :=
  if hi : i.1 + 1 < M then
    let hCurr := G.staggeredStep ⟨i.1 + 1, by omega⟩
    let hNext := G.staggeredStep ⟨i.1 + 2, by omega⟩
    (Real.exp (-lam * hCurr) / lam) *
      (-Real.exp (-lam * hNext) - (Real.exp (-lam * hNext) - 1) / (lam * hNext))
  else 0

/-- Definitional unfolding of `etaR`. -/
lemma etaR_def {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (i : Fin M) :
    etaR G lam i =
      if hi : i.1 + 1 < M then
        let hCurr := G.staggeredStep ⟨i.1 + 1, by omega⟩
        let hNext := G.staggeredStep ⟨i.1 + 2, by omega⟩
        (Real.exp (-lam * hCurr) / lam) *
          (-Real.exp (-lam * hNext) - (Real.exp (-lam * hNext) - 1) / (lam * hNext))
      else 0 := rfl

/-- Right-sided exponential-moment quadrature weight $\zeta_{i+1,s}^R$ in `\eqref{equ:recur-rela-r}`
for $0 \le i < M - 1$. -/
def zetaR {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (i : Fin M) : ℝ :=
  if hi : i.1 + 1 < M then
    let hCurr := G.staggeredStep ⟨i.1 + 1, by omega⟩
    let hNext := G.staggeredStep ⟨i.1 + 2, by omega⟩
    (Real.exp (-lam * hCurr) / lam) *
      (1 + (Real.exp (-lam * hNext) - 1) / (lam * hNext))
  else 0

/-- Definitional unfolding of `zetaR`. -/
lemma zetaR_def {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (i : Fin M) :
    zetaR G lam i =
      if hi : i.1 + 1 < M then
        let hCurr := G.staggeredStep ⟨i.1 + 1, by omega⟩
        let hNext := G.staggeredStep ⟨i.1 + 2, by omega⟩
        (Real.exp (-lam * hCurr) / lam) *
          (1 + (Real.exp (-lam * hNext) - 1) / (lam * hNext))
      else 0 := rfl

/-- Right-sided exponential-moment recurrence weight $\rho_{i+1,s}^R$ in `\eqref{equ:recur-rela-r}`
for $0 \le i < M - 1$. -/
def rhoR {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (i : Fin M) : ℝ :=
  have hM := G.hM
  if i.1 + 2 = M then
    let hP := G.cellSize ⟨M - 2, by omega⟩
    let hL := G.cellSize ⟨M - 1, by omega⟩
    (-(hL / (hP + hL))) * etaR G lam i
  else etaR G lam i

/-- Right-sided exponential-moment recurrence weight $\sigma_{i+1,s}^R$ in
`\eqref{equ:recur-rela-r}` for $0 \le i < M - 1$. -/
def sigmaR {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (i : Fin M) : ℝ :=
  have hM := G.hM
  if i.1 + 2 = M then
    let hP := G.cellSize ⟨M - 2, by omega⟩
    let hL := G.cellSize ⟨M - 1, by omega⟩
    (2 * hL + hP) / (hP + hL) * etaR G lam i + zetaR G lam i
  else zetaR G lam i

/-- Definitional unfolding of `sigmaR`. -/
lemma sigmaR_def {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (i : Fin M) :
    sigmaR G lam i =
      have hM := G.hM
      if i.1 + 2 = M then
        let hP := G.cellSize ⟨M - 2, by omega⟩
        let hL := G.cellSize ⟨M - 1, by omega⟩
        (2 * hL + hP) / (hP + hL) * etaR G lam i + zetaR G lam i
      else zetaR G lam i := rfl

/-- Auxiliary backward-stepped recursion for the right-sided exponential history moment
$\mathcal{S}_{i+1,s}^{R,n}$ (`\eqref{equ:recur-rela-r2}`–`\eqref{equ:recur-rela-r}`). -/
def historyMomentRAux {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (v : Fin M → ℝ) :
    ℕ → Fin M → ℝ
  | 0, _ => 0
  | d + 1, i =>
      if hi2 : i.1 + 2 = M then
        rhoR G lam i * v ⟨M - 2, by have := G.hM; omega⟩ +
          sigmaR G lam i * v ⟨M - 1, by have := G.hM; omega⟩
      else if hi1 : i.1 + 1 < M then
        Real.exp (-lam * G.staggeredStepInterior ⟨i.1, by omega⟩) *
            historyMomentRAux G lam v d ⟨i.1 + 1, hi1⟩ +
          rhoR G lam i * v ⟨i.1 + 2, by omega⟩ +
          sigmaR G lam i * v ⟨i.1 + 1, hi1⟩
      else 0

/-- Base equation for `historyMomentRAux` at step `0`. -/
lemma historyMomentRAux_zero {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (v : Fin M → ℝ)
    (i : Fin M) : historyMomentRAux G lam v 0 i = 0 := rfl

/-- Step equation for `historyMomentRAux` at `d + 1`. -/
lemma historyMomentRAux_succ {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (v : Fin M → ℝ)
    (d : ℕ) (i : Fin M) :
    historyMomentRAux G lam v (d + 1) i =
      if hi2 : i.1 + 2 = M then
        rhoR G lam i * v ⟨M - 2, by have := G.hM; omega⟩ +
          sigmaR G lam i * v ⟨M - 1, by have := G.hM; omega⟩
      else if hi1 : i.1 + 1 < M then
        Real.exp (-lam * G.staggeredStepInterior ⟨i.1, by omega⟩) *
            historyMomentRAux G lam v d ⟨i.1 + 1, hi1⟩ +
          rhoR G lam i * v ⟨i.1 + 2, by omega⟩ +
          sigmaR G lam i * v ⟨i.1 + 1, hi1⟩
      else 0 := rfl

/-- Right-sided exponential history moment $\mathcal{S}_{i+1,s}^{R,n}$ computed by the backward
$\mathcal{O}(1)$-per-step recurrence `\eqref{equ:recur-rela-r}` for $i \in \mathrm{Fin}\ M$
(returning $0$ at $i = M - 1$). -/
def historyMomentR {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (v : Fin M → ℝ) (i : Fin M) : ℝ :=
  historyMomentRAux G lam v (M - 1 - i.1) i

/-- Definitional unfolding of `historyMomentR`. -/
lemma historyMomentR_def {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (v : Fin M → ℝ) (i : Fin M) :
    historyMomentR G lam v i = historyMomentRAux G lam v (M - 1 - i.1) i := rfl

lemma historyMomentR_last {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (v : Fin M → ℝ) :
    historyMomentR G lam v ⟨M - 1, by have := G.hM; omega⟩ = 0 := by
  simp [historyMomentR, historyMomentRAux]

lemma historyMomentR_penult {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (v : Fin M → ℝ) :
    historyMomentR G lam v ⟨M - 2, by have := G.hM; omega⟩ =
      rhoR G lam ⟨M - 2, by have := G.hM; omega⟩ * v ⟨M - 2, by have := G.hM; omega⟩ +
        sigmaR G lam ⟨M - 2, by have := G.hM; omega⟩ * v ⟨M - 1, by have := G.hM; omega⟩ := by
  have hM := G.hM
  have hd : M - 1 - (M - 2) = 1 := by omega
  have h2 : (M - 2) + 2 = M := by omega
  simp [historyMomentR, hd, historyMomentRAux, h2]

lemma historyMomentR_of_lt_penult {M : ℕ} (G : NonuniformGrid M) (lam : ℝ) (v : Fin M → ℝ)
    {i : Fin M} (hi : i.1 + 2 < M) :
    historyMomentR G lam v i =
      Real.exp (-lam * G.staggeredStepInterior ⟨i.1, by omega⟩) *
          historyMomentR G lam v ⟨i.1 + 1, by omega⟩ +
        rhoR G lam i * v ⟨i.1 + 2, hi⟩ +
        sigmaR G lam i * v ⟨i.1 + 1, by omega⟩ := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, M - 1 - i.1 = d + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by omega)
  have hd_next : M - 1 - (i.1 + 1) = d := by omega
  have hnot2 : i.1 + 2 ≠ M := by omega
  have hi1 : i.1 + 1 < M := by omega
  simp only [historyMomentR, hd, historyMomentRAux, hnot2, hi1, ↓reduceDIte, hd_next]

private lemma historyMomentR_eq_integral_nat {M : ℕ} (G : NonuniformGrid M) {lam : ℝ}
    (hlam : 0 < lam) (v : Fin M → ℝ) :
    ∀ (d idx : ℕ) (hi : idx + 1 < M), M - 2 - idx = d →
      historyMomentR G lam v ⟨idx, by omega⟩ =
        ∫ ξ in G.staggeredNode ⟨idx + 1, hi⟩..G.b,
          G.piecewiseLinearInterp v ξ * Real.exp (-lam * (ξ - G.staggeredNode ⟨idx, by omega⟩))
  | 0, idx, hi, hd => by
    have hM := G.hM
    have hidx : idx = M - 2 := by omega
    subst hidx
    rw [historyMomentR_penult]
    set iP : Fin M := ⟨M - 2, by omega⟩
    set iL : Fin M := ⟨M - 1, by omega⟩
    set xP := G.staggeredNode iP
    set xL := G.staggeredNode iL
    have hi_next : (⟨(M - 2) + 1, hi⟩ : Fin M) = iL := Fin.ext (by simp [iL]; omega)
    rw [hi_next]
    have hcongr : (∫ ξ in xL..G.b,
          G.piecewiseLinearInterp v ξ * Real.exp (-lam * (ξ - xP))) =
        ∫ ξ in xL..G.b, Real.exp (-lam * (ξ - xP)) *
          ((G.b - ξ) / (G.b - xL) * v iL + (ξ - xL) / (G.b - xL) * G.extrapRight v) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le G.staggeredNode_last_lt_b.le] at hξ
      rw [G.piecewiseLinearInterp_eq_right v hξ.1, G.staggeredStepRight_def]
      ring
    rw [hcongr, MeasureTheory.integral_exp_right_mul_affine hlam G.staggeredNode_last_lt_b]
    have hstep1 : G.staggeredStep ⟨iP.1 + 1, by omega⟩ = xL - xP := by
      have heq1 : (⟨iP.1 + 1, by omega⟩ : Fin (M + 1)) =
          ⟨(⟨iP.1, by simp [iP]; omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ := rfl
      rw [heq1, G.staggeredStep_interior_eq, G.staggeredStepInterior_apply]
      congr 1
      exact congrArg G.staggeredNode (Fin.ext (by dsimp [iP, iL]; omega))
    have hstepM : G.staggeredStep ⟨M, Nat.lt_succ_self M⟩ = G.b - xL := by
      rw [G.staggeredStep_last_eq, G.staggeredStepRight_def]
    have hsplit : G.b - xP = (xL - xP) + (G.b - xL) := by ring
    have hexp_split : Real.exp (-lam * (G.b - xP)) =
        Real.exp (-lam * (xL - xP)) * Real.exp (-lam * (G.b - xL)) := by
      rw [hsplit, ← Real.exp_add]; congr 1; ring
    have hsR_ne : G.b - xL ≠ 0 := G.staggeredStepRight_pos.ne'
    have hden : G.cellSize iP + G.cellSize iL ≠ 0 :=
      (add_pos (G.cellSize_pos iP) (G.cellSize_pos iL)).ne'
    have hext : G.extrapRight v =
        ((2 * G.cellSize iL + G.cellSize iP) * v iL - G.cellSize iL * v iP) /
          (G.cellSize iP + G.cellSize iL) := rfl
    have hiP1 : M - 2 + 1 < M := by omega
    have hiP2 : M - 2 + 2 = M := by omega
    dsimp only [iP, iL] at hstep1 hstepM hext hden ⊢
    simp only [rhoR, sigmaR, etaR, zetaR, hiP1, ↓reduceDIte, hiP2, ↓reduceIte, hstep1]
    rw [hstepM, hexp_split, hext]
    field [hlam.ne', hsR_ne, hden]
  | d + 1, idx, hi, hd => by
    have hM := G.hM
    have hi2 : idx + 2 < M := by omega
    have ih' := historyMomentR_eq_integral_nat G hlam v d (idx + 1) hi2 (by omega)
    set xi := G.staggeredNode ⟨idx, by omega⟩
    set x1 := G.staggeredNode ⟨idx + 1, hi⟩
    set x2 := G.staggeredNode ⟨idx + 2, hi2⟩
    rw [historyMomentR_of_lt_penult G lam v hi2]
    have hx1_x2 : x1 < x2 :=
      G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (idx + 1)))
    have hint1 : IntervalIntegrable
        (fun ξ ↦ G.piecewiseLinearInterp v ξ * Real.exp (-lam * (ξ - xi)))
        MeasureTheory.volume x1 x2 :=
      ((G.continuous_piecewiseLinearInterp v).mul
        (by fun_prop : Continuous fun ξ : ℝ ↦
          Real.exp (-lam * (ξ - xi)))).continuousOn.intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun ξ ↦ G.piecewiseLinearInterp v ξ * Real.exp (-lam * (ξ - xi)))
        MeasureTheory.volume x2 G.b :=
      ((G.continuous_piecewiseLinearInterp v).mul
        (by fun_prop : Continuous fun ξ : ℝ ↦
          Real.exp (-lam * (ξ - xi)))).continuousOn.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hpart2 : (∫ ξ in x2..G.b,
          G.piecewiseLinearInterp v ξ * Real.exp (-lam * (ξ - xi))) =
        Real.exp (-lam * G.staggeredStepInterior ⟨idx, by omega⟩) *
          historyMomentR G lam v ⟨idx + 1, hi⟩ := by
      rw [ih', ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [G.staggeredStepInterior_apply]
      have hsub1 : (⟨(⟨idx, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ : Fin M) =
          ⟨idx + 1, hi⟩ := rfl
      have hsub0 : (⟨(⟨idx, by omega⟩ : Fin (M - 1)).1, by omega⟩ : Fin M) =
          ⟨idx, by omega⟩ := rfl
      rw [hsub1, hsub0]
      change G.piecewiseLinearInterp v ξ * Real.exp (-lam * (ξ - xi)) =
        Real.exp (-lam * (x1 - xi)) *
          (G.piecewiseLinearInterp v ξ * Real.exp (-lam * (ξ - x1)))
      calc G.piecewiseLinearInterp v ξ * Real.exp (-lam * (ξ - xi))
          = G.piecewiseLinearInterp v ξ *
              (Real.exp (-lam * (x1 - xi)) * Real.exp (-lam * (ξ - x1))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = Real.exp (-lam * (x1 - xi)) *
              (G.piecewiseLinearInterp v ξ * Real.exp (-lam * (ξ - x1))) := by
            ring
    have hpart1 : (∫ ξ in x1..x2,
          G.piecewiseLinearInterp v ξ * Real.exp (-lam * (ξ - xi))) =
        rhoR G lam ⟨idx, by omega⟩ * v ⟨idx + 2, hi2⟩ +
          sigmaR G lam ⟨idx, by omega⟩ * v ⟨idx + 1, hi⟩ := by
      have hcongr : (∫ ξ in x1..x2,
            G.piecewiseLinearInterp v ξ * Real.exp (-lam * (ξ - xi))) =
          ∫ ξ in x1..x2, Real.exp (-lam * (ξ - xi)) *
            ((x2 - ξ) / (x2 - x1) * v ⟨idx + 1, hi⟩ +
              (ξ - x1) / (x2 - x1) * v ⟨idx + 2, hi2⟩) := by
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [Set.uIcc_of_le hx1_x2.le] at hξ
        rw [G.piecewiseLinearInterp_eq_interior v ⟨idx + 1, by omega⟩ hξ.1 hξ.2,
          G.staggeredStepInterior_apply]
        ring
      rw [hcongr, MeasureTheory.integral_exp_right_mul_affine hlam hx1_x2]
      have hstep_c : G.staggeredStep ⟨idx + 1, by omega⟩ = x1 - xi := by
        rw [G.staggeredStep_interior_eq ⟨idx, by omega⟩, G.staggeredStepInterior_apply]
      have hstep_n : G.staggeredStep ⟨idx + 2, by omega⟩ = x2 - x1 := by
        rw [G.staggeredStep_interior_eq ⟨idx + 1, by omega⟩, G.staggeredStepInterior_apply]
      have hsplit : x2 - xi = (x1 - xi) + (x2 - x1) := by ring
      have hexp_split : Real.exp (-lam * (x2 - xi)) =
          Real.exp (-lam * (x1 - xi)) * Real.exp (-lam * (x2 - x1)) := by
        rw [hsplit, ← Real.exp_add]; congr 1; ring
      have hne : idx + 2 ≠ M := by omega
      have hstep_ne : x2 - x1 ≠ 0 := (sub_pos.mpr hx1_x2).ne'
      simp only [rhoR, sigmaR, etaR, zetaR, hi, ↓reduceDIte, hne, ↓reduceIte, hstep_c, hstep_n]
      rw [hexp_split]
      field [hlam.ne', hstep_ne]
    rw [hpart1, hpart2]
    ring

/-- Exact equivalence between the right-sided backward exponential recurrence `historyMomentR` and
the history integral $\mathcal{S}_{i,s}^{R,n} = \int_{x_{i+1}}^b \mathcal{L}_h[v](\xi)
e^{-\lambda_s (\xi - x_i)} \, d\xi$ (`\eqref{equ:recur-rela-r}`) for all $0 \le i < M - 1$ and
$\lambda_s > 0$. -/
theorem historyMomentR_eq_integral {M : ℕ} (G : NonuniformGrid M) {lam : ℝ} (hlam : 0 < lam)
    (v : Fin M → ℝ) (i : Fin M) (hi : i.1 + 1 < M) :
    historyMomentR G lam v i =
      ∫ ξ in G.staggeredNode ⟨i.1 + 1, hi⟩..G.b,
        G.piecewiseLinearInterp v ξ * Real.exp (-lam * (ξ - G.staggeredNode i)) := by
  cases i with
  | mk idx isLt =>
    exact historyMomentR_eq_integral_nat G hlam v (M - 2 - idx) idx hi rfl

/-! ### 3. Fast Fractional Integral Evaluation, Scheme, and Matrix-Free Operators -/

/-- Fast SOE approximation $g_{i+1}^{f,L,n}$ to the left-sided Riemann–Liouville fractional
integral (`\eqref{equ:fast-inte-appr-l}`):
$g_1^{f,L,n} = \mu_1^L v_1 + \nu_1^L v_2$, and for $0 < i$,
$g_{i+1}^{f,L,n} = \frac{1}{\Gamma(2-\alpha)} \sum_{s=0}^{N_{exp}-1} \theta_s
\mathcal{S}_{i+1,s}^{L,n} + \mu_{i+1}^L v_i + \nu_{i+1}^L v_{i+1}$. -/
def fastLeftFracApprox {M Nexp : ℕ} (G : NonuniformGrid M) (α : ℝ)
    (lam theta : Fin Nexp → ℝ) (v : Fin M → ℝ) (i : Fin M) : ℝ :=
  if hi : 0 < i.1 then
    (1 / Real.Gamma (2 - α)) * (∑ s : Fin Nexp, theta s * historyMomentL G (lam s) v i) +
      muL G α i * v ⟨i.1 - 1, by omega⟩ + nuL G α i * v i
  else
    muL G α i * v ⟨0, by have := G.hM; omega⟩ + nuL G α i * v ⟨1, by have := G.hM; omega⟩

/-- Fast SOE approximation $g_{i+1}^{f,R,n}$ to the right-sided Riemann–Liouville fractional
integral (`\eqref{equ:fast-inte-appr-r}`):
$g_M^{f,R,n} = \nu_M^R v_{M-1} + \mu_M^R v_M$, and for $i + 1 < M$,
$g_{i+1}^{f,R,n} = \frac{1}{\Gamma(2-\alpha)} \sum_{s=0}^{N_{exp}-1} \theta_s
\mathcal{S}_{i+1,s}^{R,n} + \nu_{i+1}^R v_{i+1} + \mu_{i+1}^R v_{i+2}$. -/
def fastRightFracApprox {M Nexp : ℕ} (G : NonuniformGrid M) (α : ℝ)
    (lam theta : Fin Nexp → ℝ) (v : Fin M → ℝ) (i : Fin M) : ℝ :=
  if hi : i.1 + 1 < M then
    (1 / Real.Gamma (2 - α)) * (∑ s : Fin Nexp, theta s * historyMomentR G (lam s) v i) +
      nuR G α i * v i + muR G α i * v ⟨i.1 + 1, hi⟩
  else
    nuR G α i * v ⟨M - 2, by have := G.hM; omega⟩ +
      muR G α i * v ⟨M - 1, by have := G.hM; omega⟩

/-- Definitional unfolding of `fastLeftFracApprox`. -/
lemma fastLeftFracApprox_def {M Nexp : ℕ} (G : NonuniformGrid M) (α : ℝ)
    (lam theta : Fin Nexp → ℝ) (v : Fin M → ℝ) (i : Fin M) :
    fastLeftFracApprox G α lam theta v i =
      if hi : 0 < i.1 then
        (1 / Real.Gamma (2 - α)) * (∑ s : Fin Nexp, theta s * historyMomentL G (lam s) v i) +
          muL G α i * v ⟨i.1 - 1, by omega⟩ + nuL G α i * v i
      else
        muL G α i * v ⟨0, by have := G.hM; omega⟩ +
          nuL G α i * v ⟨1, by have := G.hM; omega⟩ := rfl

/-- Definitional unfolding of `fastRightFracApprox`. -/
lemma fastRightFracApprox_def {M Nexp : ℕ} (G : NonuniformGrid M) (α : ℝ)
    (lam theta : Fin Nexp → ℝ) (v : Fin M → ℝ) (i : Fin M) :
    fastRightFracApprox G α lam theta v i =
      if hi : i.1 + 1 < M then
        (1 / Real.Gamma (2 - α)) * (∑ s : Fin Nexp, theta s * historyMomentR G (lam s) v i) +
          nuR G α i * v i + muR G α i * v ⟨i.1 + 1, hi⟩
      else
        nuR G α i * v ⟨M - 2, by have := G.hM; omega⟩ +
          muR G α i * v ⟨M - 1, by have := G.hM; omega⟩ := rfl

/-- Exact kernel-replacement integral representation for `fastLeftFracApprox`:
for $i = 0$, $g_1^{f,L,n} = g_1^{L,n}$; for $0 < i$,
$g_{i+1}^{f,L,n} = \int_a^{x_i} \frac{\mathrm{evalSOE}(\lambda, \theta; x_{i+1} - \xi)}
{\Gamma(2-\alpha)} \mathcal{L}_h[v](\xi) \, d\xi +
\mathcal{J}_{loc,i}^L[\mathcal{L}_h[v]]$. -/
theorem fastLeftFracApprox_eq_integral {M Nexp : ℕ} (G : NonuniformGrid M) {α : ℝ}
    (hα2 : α < 2) {lam theta : Fin Nexp → ℝ} (hlam : ∀ s, 0 < lam s)
    (v : Fin M → ℝ) (i : Fin M) :
    fastLeftFracApprox G α lam theta v i =
      if hi : 0 < i.1 then
        (∫ ξ in G.a..G.staggeredNode ⟨i.1 - 1, by omega⟩,
          (Approximation.evalSOE lam theta (G.staggeredNode i - ξ) / Real.Gamma (2 - α)) *
            G.piecewiseLinearInterp v ξ) +
          localFracIntegralL G α (G.piecewiseLinearInterp v) i
      else
        directLeftFracApprox G α v i := by
  have hM := G.hM
  have hloc := localFracIntegralL_piecewiseLinearInterp_eq G hα2 v i
  by_cases hi0 : 0 < i.1
  · rw [hloc]
    simp only [fastLeftFracApprox, hi0, ↓reduceDIte]
    rw [add_assoc]
    congr 1
    set xp := G.staggeredNode ⟨i.1 - 1, by omega⟩
    set xi := G.staggeredNode i
    have hint : ∀ s : Fin Nexp, IntervalIntegrable
        (fun ξ ↦ theta s * (G.piecewiseLinearInterp v ξ * Real.exp (-lam s * (xi - ξ))))
        MeasureTheory.volume G.a xp := fun s ↦
      (((G.continuous_piecewiseLinearInterp v).mul
        (by fun_prop : Continuous fun ξ : ℝ ↦ Real.exp (-lam s * (xi - ξ)))).const_mul
        (theta s)).continuousOn.intervalIntegrable
    simp_rw [historyMomentL_eq_integral G (hlam _) v i hi0,
      ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (fun s _ ↦ hint s),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    simp only [Approximation.evalSOE_apply]
    rw [Finset.mul_sum, mul_comm _ (G.piecewiseLinearInterp v ξ), ← mul_div_assoc, Finset.mul_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq]
    simp only [fastLeftFracApprox, lt_irrefl, ↓reduceDIte, directLeftFracApprox_zero]
    simp only [muL, nuL, lt_irrefl, ↓reduceDIte]

/-- Exact kernel-replacement integral representation for `fastRightFracApprox`:
for $i = M - 1$, $g_M^{f,R,n} = g_M^{R,n}$; for $i + 1 < M$,
$g_{i+1}^{f,R,n} = \mathcal{J}_{loc,i}^R[\mathcal{L}_h[v]] +
\int_{x_{i+2}}^b \frac{\mathrm{evalSOE}(\lambda, \theta; \xi - x_{i+1})}
{\Gamma(2-\alpha)} \mathcal{L}_h[v](\xi) \, d\xi$. -/
theorem fastRightFracApprox_eq_integral {M Nexp : ℕ} (G : NonuniformGrid M) {α : ℝ}
    (hα2 : α < 2) {lam theta : Fin Nexp → ℝ} (hlam : ∀ s, 0 < lam s)
    (v : Fin M → ℝ) (i : Fin M) :
    fastRightFracApprox G α lam theta v i =
      if hi : i.1 + 1 < M then
        localFracIntegralR G α (G.piecewiseLinearInterp v) i +
          ∫ ξ in G.staggeredNode ⟨i.1 + 1, hi⟩..G.b,
            (Approximation.evalSOE lam theta (ξ - G.staggeredNode i) / Real.Gamma (2 - α)) *
              G.piecewiseLinearInterp v ξ
      else
        directRightFracApprox G α v i := by
  have hM := G.hM
  have hloc := localFracIntegralR_piecewiseLinearInterp_eq G hα2 v i
  by_cases hiM : i.1 + 1 < M
  · rw [hloc]
    simp only [fastRightFracApprox, hiM, ↓reduceDIte]
    rw [add_assoc, add_comm (nuR G α i * v i + muR G α i * v ⟨i.1 + 1, hiM⟩)]
    congr 1
    set x1 := G.staggeredNode ⟨i.1 + 1, hiM⟩
    set xi := G.staggeredNode i
    have hint : ∀ s : Fin Nexp, IntervalIntegrable
        (fun ξ ↦ theta s * (G.piecewiseLinearInterp v ξ * Real.exp (-lam s * (ξ - xi))))
        MeasureTheory.volume x1 G.b := fun s ↦
      (((G.continuous_piecewiseLinearInterp v).mul
        (by fun_prop : Continuous fun ξ : ℝ ↦ Real.exp (-lam s * (ξ - xi)))).const_mul
        (theta s)).continuousOn.intervalIntegrable
    simp_rw [historyMomentR_eq_integral G (hlam _) v i hiM,
      ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (fun s _ ↦ hint s),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    simp only [Approximation.evalSOE_apply]
    rw [Finset.mul_sum, mul_comm _ (G.piecewiseLinearInterp v ξ), ← mul_div_assoc, Finset.mul_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  · have hi_eq : i = ⟨M - 1, by omega⟩ := Fin.ext (show i.1 = M - 1 by omega)
    rw [hi_eq]
    have hnot : ¬ ((M - 1) + 1 < M) := by omega
    simp only [fastRightFracApprox, hnot, ↓reduceDIte, directRightFracApprox_last]
    simp only [nuR, muR, hnot, ↓reduceDIte]

/-- Fast discrete fractional flux $p_{k+1/2}^n$ on the primary cell interfaces
$k \in \mathrm{Fin}\ (M + 1)$ in `\eqref{equ:sche-fcn-bcfd}`. -/
def fastFluxHalf (P : ContinuousSFDE1D) {M Nexp : ℕ} (G : NonuniformGrid M)
    (lam theta : Fin Nexp → ℝ) (t : ℝ) (uVec : Fin M → ℝ) (k : Fin (M + 1)) : ℝ :=
  let gL := fastLeftFracApprox G P.α lam theta uVec
  let gR := fastRightFracApprox G P.α lam theta uVec
  if hk0 : k.1 = 0 then P.phi t
  else if hkM : k.1 = M then P.varphi t
  else
    let idx : Fin (M - 1) := ⟨k.1 - 1, by omega⟩
    P.γ * P.K_L (G.xHalf ⟨idx.1 + 1, by omega⟩) t * G.primalDiff gL idx +
      (1 - P.γ) * P.K_R (G.xHalf ⟨idx.1 + 1, by omega⟩) t * G.primalDiff gR idx

@[simp, grind =] lemma fastFluxHalf_zero (P : ContinuousSFDE1D) {M Nexp : ℕ}
    (G : NonuniformGrid M) (lam theta : Fin Nexp → ℝ) (t : ℝ) (uVec : Fin M → ℝ) :
    fastFluxHalf P G lam theta t uVec 0 = P.phi t := rfl

@[simp, grind =] lemma fastFluxHalf_last (P : ContinuousSFDE1D) {M Nexp : ℕ}
    (G : NonuniformGrid M) (lam theta : Fin Nexp → ℝ) (t : ℝ) (uVec : Fin M → ℝ) :
    fastFluxHalf P G lam theta t uVec ⟨M, Nat.lt_succ_self M⟩ = P.varphi t := by
  have hM := G.hM
  simp [fastFluxHalf, show M ≠ 0 by omega]

lemma fastFluxHalf_interior (P : ContinuousSFDE1D) {M Nexp : ℕ} (G : NonuniformGrid M)
    (lam theta : Fin Nexp → ℝ) (t : ℝ) (uVec : Fin M → ℝ) (i : Fin (M - 1)) :
    fastFluxHalf P G lam theta t uVec ⟨i.1 + 1, by omega⟩ =
      P.γ * P.K_L (G.xHalf ⟨i.1 + 1, by omega⟩) t *
          G.primalDiff (fastLeftFracApprox G P.α lam theta uVec) i +
        (1 - P.γ) * P.K_R (G.xHalf ⟨i.1 + 1, by omega⟩) t *
          G.primalDiff (fastRightFracApprox G P.α lam theta uVec) i := by
  have hM : i.1 + 1 ≠ M := by omega
  simp [fastFluxHalf, hM]

/-- Fully discrete fast SOE fractional Crank–Nicolson BCFD solution predicate
`\eqref{equ:sche-fcn-bcfd}` for `u : ℕ → Fin M → ℝ` over `N` uniform time steps on $[0, T]$. -/
def IsFastCNBCFDSolution (P : ContinuousSFDE1D) {M Nexp : ℕ} (G : NonuniformGrid M)
    (lam theta : Fin Nexp → ℝ) (N : ℕ) (u : ℕ → Fin M → ℝ) : Prop :=
  0 < N ∧
  (∀ n, 1 ≤ n → n ≤ N →
    let τ := P.T / (N : ℝ)
    let t := temporalNode P.T N
    let pCurr := fastFluxHalf P G lam theta (t n) (u n)
    let pPrev := fastFluxHalf P G lam theta (t (n - 1)) (u (n - 1))
    ∀ i : Fin M,
      temporalBackwardDiff τ (fun k ↦ u k i) n - (1 / 2 : ℝ) * G.fluxDiff pCurr i =
        (1 / 2 : ℝ) * G.fluxDiff pPrev i + P.f (G.staggeredNode i) (temporalMidpoint t n)) ∧
  (∀ i : Fin M, u 0 i = P.u0 (G.staggeredNode i))

/-- Forward difference shift vector $[\tilde{g}_2 - \tilde{g}_1, \dots, \tilde{g}_M -
\tilde{g}_{M-1}, 0]^\top$ appearing in `\eqref{equ:mv-BL}` and `\eqref{equ:mv-BR}`. -/
def fastForwardDiffVec {M : ℕ} (g : Fin M → ℝ) (i : Fin M) : ℝ :=
  if hi : i.1 + 1 < M then g ⟨i.1 + 1, hi⟩ - g i else 0

/-- Backward difference shift vector $[0, \tilde{g}_2 - \tilde{g}_1, \dots, \tilde{g}_M -
\tilde{g}_{M-1}]^\top$ appearing in `\eqref{equ:mv-BL}` and `\eqref{equ:mv-BR}`. -/
def fastBackwardDiffVec {M : ℕ} (g : Fin M → ℝ) (i : Fin M) : ℝ :=
  if hi : 0 < i.1 then g i - g ⟨i.1 - 1, by omega⟩ else 0

/-- Matrix-free left-sided fast stiffness action $\bm{B}^{L,n} \bm{v}$ in `\eqref{equ:mv-BL}`
via Hadamard (`Matrix.hadamard` / `⊙`) vector products. -/
def fastStiffnessMulL (P : ContinuousSFDE1D) {M Nexp : ℕ} (G : NonuniformGrid M)
    (lam theta : Fin Nexp → ℝ) (t : ℝ) (v : Fin M → ℝ) : Fin M → ℝ :=
  let gL := fastLeftFracApprox G P.α lam theta v
  fun i ↦
    ((Matrix.of fun k (_ : Fin 1) ↦ directStiffnessVecPosL P G t k) ⊙
        (Matrix.of fun k (_ : Fin 1) ↦ fastForwardDiffVec gL k) -
      (Matrix.of fun k (_ : Fin 1) ↦ directStiffnessVecNegL P G t k) ⊙
        (Matrix.of fun k (_ : Fin 1) ↦ fastBackwardDiffVec gL k)) i 0

/-- Matrix-free right-sided fast stiffness action $\bm{B}^{R,n} \bm{v}$ in `\eqref{equ:mv-BR}`
via Hadamard (`Matrix.hadamard` / `⊙`) vector products. -/
def fastStiffnessMulR (P : ContinuousSFDE1D) {M Nexp : ℕ} (G : NonuniformGrid M)
    (lam theta : Fin Nexp → ℝ) (t : ℝ) (v : Fin M → ℝ) : Fin M → ℝ :=
  let gR := fastRightFracApprox G P.α lam theta v
  fun i ↦
    ((Matrix.of fun k (_ : Fin 1) ↦ directStiffnessVecPosR P G t k) ⊙
        (Matrix.of fun k (_ : Fin 1) ↦ fastForwardDiffVec gR k) -
      (Matrix.of fun k (_ : Fin 1) ↦ directStiffnessVecNegR P G t k) ⊙
        (Matrix.of fun k (_ : Fin 1) ↦ fastBackwardDiffVec gR k)) i 0

/-- Matrix-free total fast stiffness action
$\bm{B}^n \bm{v} = \gamma \bm{B}^{L,n} \bm{v} + (1 - \gamma) \bm{B}^{R,n} \bm{v}$
(`\eqref{equ:matrix-a}`). -/
def fastStiffnessMul (P : ContinuousSFDE1D) {M Nexp : ℕ} (G : NonuniformGrid M)
    (lam theta : Fin Nexp → ℝ) (t : ℝ) (v : Fin M → ℝ) : Fin M → ℝ :=
  P.γ • fastStiffnessMulL P G lam theta t v + (1 - P.γ) • fastStiffnessMulR P G lam theta t v

/-- Componentwise entry formula for $(\bm{B}^n \bm{v})_i$ at boundary cells $i = 0$, $i = M - 1$,
and interior cells $0 < i < M - 1$ (correcting `\eqref{equ:AL}` so the $(1 - \gamma) / h_i$
right-flux bracket uses $\mathcal{K}_{i+3/2}^{R,n}$ rather than $\mathcal{K}_{i+3/2}^{L,n}$). -/
theorem fastStiffnessMul_apply_eq (P : ContinuousSFDE1D) {M Nexp : ℕ} (G : NonuniformGrid M)
    (lam theta : Fin Nexp → ℝ) (t : ℝ) (v : Fin M → ℝ) (i : Fin M) :
    let gL := fastLeftFracApprox G P.α lam theta v
    let gR := fastRightFracApprox G P.α lam theta v
    let KL := fun k : Fin (M - 1) ↦
      P.K_L (G.xHalf ⟨k.1 + 1, by omega⟩) t / G.staggeredStepInterior k
    let KR := fun k : Fin (M - 1) ↦
      P.K_R (G.xHalf ⟨k.1 + 1, by omega⟩) t / G.staggeredStepInterior k
    fastStiffnessMul P G lam theta t v i =
      if hi0 : i.1 = 0 then
        let k0 : Fin (M - 1) := ⟨0, by have := G.hM; omega⟩
        (P.γ / G.cellSize i) * (KL k0 * (gL ⟨1, by have := G.hM; omega⟩ - gL i)) +
          ((1 - P.γ) / G.cellSize i) * (KR k0 * (gR ⟨1, by have := G.hM; omega⟩ - gR i))
      else if hiM : i.1 + 1 = M then
        let kp : Fin (M - 1) := ⟨M - 2, by have := G.hM; omega⟩
        (-(P.γ / G.cellSize i)) * (KL kp * (gL i - gL ⟨M - 2, by have := G.hM; omega⟩)) -
          ((1 - P.γ) / G.cellSize i) * (KR kp * (gR i - gR ⟨M - 2, by have := G.hM; omega⟩))
      else
        let kp : Fin (M - 1) := ⟨i.1 - 1, by omega⟩
        let kc : Fin (M - 1) := ⟨i.1, by omega⟩
        (P.γ / G.cellSize i) *
            (KL kc * (gL ⟨i.1 + 1, by omega⟩ - gL i) -
              KL kp * (gL i - gL ⟨i.1 - 1, by omega⟩)) +
          ((1 - P.γ) / G.cellSize i) *
            (KR kc * (gR ⟨i.1 + 1, by omega⟩ - gR i) -
              KR kp * (gR i - gR ⟨i.1 - 1, by omega⟩)) := by
  have hM := G.hM
  simp only [fastStiffnessMul, fastStiffnessMulL, fastStiffnessMulR, Matrix.sub_apply,
    Matrix.hadamard_apply, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    fastForwardDiffVec, fastBackwardDiffVec, directStiffnessVecPosL_def,
    directStiffnessVecNegL_def, directStiffnessVecPosR_def, directStiffnessVecNegR_def]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq]
    have hlt : (0 : ℕ) + 1 < M := by omega
    have hnot : ¬ (0 < (0 : ℕ)) := Nat.lt_irrefl 0
    simp only [↓reduceDIte, hlt, hnot]
    ring
  · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    by_cases hiM : i.1 + 1 = M
    · have hi_eq : i = ⟨M - 1, by omega⟩ := Fin.ext (show i.1 = M - 1 by omega)
      rw [hi_eq]
      have hpos : 0 < M - 1 := by omega
      have hne0 : M - 1 ≠ 0 := by omega
      have hlast : (M - 1) + 1 = M := by omega
      simp only [hne0, ↓reduceDIte, hlast, hpos, lt_irrefl]
      have hsub1 : M - 1 - 1 = M - 2 := by omega
      have hkp : (⟨M - 1 - 1, by omega⟩ : Fin (M - 1)) = ⟨M - 2, by omega⟩ :=
        Fin.ext hsub1
      have hfm : (⟨M - 1 - 1, by omega⟩ : Fin M) = ⟨M - 2, by omega⟩ :=
        Fin.ext hsub1
      have hx : G.xHalf ⟨M - 2 + 1, by omega⟩ = G.xHalf ⟨M - 1, by omega⟩ :=
        congrArg G.xHalf (Fin.ext (by dsimp; omega))
      rw [hkp, hfm, hx]
      ring
    · have hlt : i.1 + 1 < M := by omega
      simp only [hi0, ↓reduceDIte, hiM, hlt, hi_pos]
      have hx_eq : G.xHalf ⟨i.1 - 1 + 1, by omega⟩ = G.xHalf ⟨i.1, by omega⟩ :=
        congrArg G.xHalf (Fin.ext (by dsimp; omega))
      rw [hx_eq]
      ring

private lemma fastFluxHalf_succ_eq (P : ContinuousSFDE1D) {M Nexp : ℕ} (G : NonuniformGrid M)
    (lam theta : Fin Nexp → ℝ) (t : ℝ) (v : Fin M → ℝ) (i : Fin M) :
    fastFluxHalf P G lam theta t v i.succ =
      if hi : i.1 + 1 < M then
        P.γ * P.K_L (G.xHalf ⟨i.1 + 1, by omega⟩) t *
            ((fastLeftFracApprox G P.α lam theta v ⟨i.1 + 1, hi⟩ -
                fastLeftFracApprox G P.α lam theta v i) /
              G.staggeredStepInterior ⟨i.1, by omega⟩) +
          (1 - P.γ) * P.K_R (G.xHalf ⟨i.1 + 1, by omega⟩) t *
            ((fastRightFracApprox G P.α lam theta v ⟨i.1 + 1, hi⟩ -
                fastRightFracApprox G P.α lam theta v i) /
              G.staggeredStepInterior ⟨i.1, by omega⟩)
      else P.varphi t := by
  have hM := G.hM
  by_cases hi : i.1 + 1 < M
  · simp only [hi, ↓reduceDIte]
    have hsucc : (i.succ : Fin (M + 1)) =
        ⟨(⟨i.1, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ := rfl
    rw [hsucc, fastFluxHalf_interior]
    simp only [G.primalDiff_apply]
  · simp only [hi, ↓reduceDIte]
    have hsucc : (i.succ : Fin (M + 1)) = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by simp; omega)
    rw [hsucc, fastFluxHalf_last]

private lemma fastFluxHalf_castSucc_eq (P : ContinuousSFDE1D) {M Nexp : ℕ} (G : NonuniformGrid M)
    (lam theta : Fin Nexp → ℝ) (t : ℝ) (v : Fin M → ℝ) (i : Fin M) :
    fastFluxHalf P G lam theta t v i.castSucc =
      if hi : 0 < i.1 then
        P.γ * P.K_L (G.xHalf ⟨i.1, by omega⟩) t *
            ((fastLeftFracApprox G P.α lam theta v i -
                fastLeftFracApprox G P.α lam theta v ⟨i.1 - 1, by omega⟩) /
              G.staggeredStepInterior ⟨i.1 - 1, by omega⟩) +
          (1 - P.γ) * P.K_R (G.xHalf ⟨i.1, by omega⟩) t *
            ((fastRightFracApprox G P.α lam theta v i -
                fastRightFracApprox G P.α lam theta v ⟨i.1 - 1, by omega⟩) /
              G.staggeredStepInterior ⟨i.1 - 1, by omega⟩)
      else P.phi t := by
  have hM := G.hM
  by_cases hi : 0 < i.1
  · simp only [hi, ↓reduceDIte]
    have hcast : (i.castSucc : Fin (M + 1)) =
        ⟨(⟨i.1 - 1, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hcast, fastFluxHalf_interior]
    simp only [G.primalDiff_apply]
    have h1 : (⟨(⟨i.1 - 1, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ : Fin M) = i :=
      Fin.ext (by simp; omega)
    have h0 : (⟨(⟨i.1 - 1, by omega⟩ : Fin (M - 1)).1, by omega⟩ : Fin M) =
        ⟨i.1 - 1, by omega⟩ := rfl
    have hx : G.xHalf ⟨(⟨i.1 - 1, by omega⟩ : Fin (M - 1)).1 + 1, by omega⟩ =
        G.xHalf ⟨i.1, by omega⟩ := congrArg G.xHalf (Fin.ext (by simp; omega))
    simp_rw [h1, h0, hx]
  · simp only [hi, ↓reduceDIte]
    have hcast : (i.castSucc : Fin (M + 1)) = 0 := Fin.ext (by simp; omega)
    rw [hcast, fastFluxHalf_zero]

/-- Exact relation between the fast flux divergence $D_x p_i^n$ in `\eqref{equ:sche-fcn-bcfd}`
and the matrix-free fast stiffness operator `fastStiffnessMul`. -/
theorem fluxDiff_fastFluxHalf_eq_fastStiffnessMul (P : ContinuousSFDE1D) {M Nexp : ℕ}
    (G : NonuniformGrid M) (lam theta : Fin Nexp → ℝ) (t : ℝ) (v : Fin M → ℝ) (i : Fin M) :
    G.fluxDiff (fastFluxHalf P G lam theta t v) i =
      fastStiffnessMul P G lam theta t v i -
        (if i.1 = 0 then P.phi t / G.cellSize i else 0) +
        (if i.1 + 1 = M then P.varphi t / G.cellSize i else 0) := by
  have hM := G.hM
  rw [G.fluxDiff_apply, fastFluxHalf_succ_eq, fastFluxHalf_castSucc_eq, fastStiffnessMul_apply_eq]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq]
    have hpos : ¬ (0 < (0 : ℕ)) := Nat.lt_irrefl 0
    have hlt : (0 : ℕ) + 1 < M := by omega
    have hlast : (0 : ℕ) + 1 ≠ M := by omega
    simp only [↓reduceIte, ↓reduceDIte, hpos, hlt, hlast]
    ring
  · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    by_cases hiM : i.1 + 1 = M
    · have hi_eq : i = ⟨M - 1, by omega⟩ := Fin.ext (show i.1 = M - 1 by omega)
      rw [hi_eq]
      have hne0 : M - 1 ≠ 0 := by omega
      have hpos' : 0 < M - 1 := by omega
      have hlast : (M - 1) + 1 = M := by omega
      simp only [hne0, ↓reduceIte, ↓reduceDIte, hpos', hlast, lt_irrefl]
      have hsub1 : M - 1 - 1 = M - 2 := by omega
      have hkp : (⟨M - 1 - 1, by omega⟩ : Fin (M - 1)) = ⟨M - 2, by omega⟩ :=
        Fin.ext hsub1
      have hfm : (⟨M - 1 - 1, by omega⟩ : Fin M) = ⟨M - 2, by omega⟩ :=
        Fin.ext hsub1
      have hx : G.xHalf ⟨M - 2 + 1, by omega⟩ = G.xHalf ⟨M - 1, by omega⟩ :=
        congrArg G.xHalf (Fin.ext (by dsimp; omega))
      rw [hkp, hfm, hx]
      ring
    · have hlt : i.1 + 1 < M := by omega
      simp only [hi0, ↓reduceIte, ↓reduceDIte, hpos, hlt, hiM]
      have hx_eq : G.xHalf ⟨i.1 - 1 + 1, by omega⟩ = G.xHalf ⟨i.1, by omega⟩ :=
        congrArg G.xHalf (Fin.ext (by dsimp; omega))
      rw [hx_eq]
      ring

/-- Matrix-free linear system equivalence `\eqref{equ:matrix form:f}` for `IsFastCNBCFDSolution`:
$\bm{u}^n - \frac{\tau}{2} \bm{B}^n \bm{u}^n =
\bm{u}^{n-1} + \frac{\tau}{2} \bm{B}^{n-1} \bm{u}^{n-1} + \tau \bm{F}^{n-1/2}$. -/
theorem isFastCNBCFDSolution_iff_matrixFreeSystem (P : ContinuousSFDE1D) {M Nexp : ℕ}
    (G : NonuniformGrid M) (lam theta : Fin Nexp → ℝ) (N : ℕ) (u : ℕ → Fin M → ℝ) :
    IsFastCNBCFDSolution P G lam theta N u ↔
      0 < N ∧
      (∀ n, 1 ≤ n → n ≤ N →
        let τ := P.T / (N : ℝ)
        let t := temporalNode P.T N
        u n - (τ / 2) • fastStiffnessMul P G lam theta (t n) (u n) =
          u (n - 1) + (τ / 2) • fastStiffnessMul P G lam theta (t (n - 1)) (u (n - 1)) +
            τ • directRHS P G (t (n - 1)) (t n)) ∧
      (∀ i : Fin M, u 0 i = P.u0 (G.staggeredNode i)) := by
  refine and_congr_right fun hN ↦ and_congr_left fun _ ↦ ?_
  refine forall₃_congr fun n _ _ ↦ ?_
  set τ : ℝ := P.T / (N : ℝ)
  have hτ_ne : τ ≠ 0 := (div_pos P.hT (Nat.cast_pos.mpr hN)).ne'
  set t := temporalNode P.T N
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [fluxDiff_fastFluxHalf_eq_fastStiffnessMul, fluxDiff_fastFluxHalf_eq_fastStiffnessMul,
    temporalBackwardDiff_def, temporalMidpoint_def]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, directRHS_def]
  by_cases hi0 : i.1 = 0
  · have hM : 2 ≤ M := G.hM
    have hiM : i.1 + 1 ≠ M := by omega
    simp only [hi0, ↓reduceIte]
    simp only [hi0 ▸ hiM, ↓reduceIte]
    rw [sub_eq_iff_eq_add, div_eq_iff hτ_ne]
    constructor <;> intro h <;> linear_combination h
  · by_cases hiM : i.1 + 1 = M
    · simp only [hi0, ↓reduceIte, hiM]
      rw [sub_eq_iff_eq_add, div_eq_iff hτ_ne]
      constructor <;> intro h <;> linear_combination h
    · simp only [hi0, ↓reduceIte, hiM]
      rw [sub_eq_iff_eq_add, div_eq_iff hτ_ne]
      constructor <;> intro h <;> linear_combination h

/-- Algorithm 1: fast matrix-vector multiplication $\bm{B}^n \bm{v}$
computing the forward left history sweep $\mathcal{S}^L$, fast left fractional integrals
$\{g_i^{f,L}\}$, left Hadamard product $\bm{B}^{L,n} \bm{v}$, backward right history sweep
$\mathcal{S}^R$, fast right fractional integrals $\{g_i^{f,R}\}$, right Hadamard product
$\bm{B}^{R,n} \bm{v}$, and convex combination $\gamma \bm{B}^{L,n} \bm{v} +
(1 - \gamma) \bm{B}^{R,n} \bm{v}$. -/
def fastMatVecAlg (P : ContinuousSFDE1D) {M Nexp : ℕ} (G : NonuniformGrid M)
    (lam theta : Fin Nexp → ℝ) (t : ℝ) (v : Fin M → ℝ) : Fin M → ℝ :=
  let sL := fun (i : Fin M) (s : Fin Nexp) ↦ historyMomentL G (lam s) v i
  let gL := fun i : Fin M ↦
    if hi : 0 < i.1 then
      (1 / Real.Gamma (2 - P.α)) * (∑ s : Fin Nexp, theta s * sL i s) +
        muL G P.α i * v ⟨i.1 - 1, by omega⟩ + nuL G P.α i * v i
    else
      muL G P.α i * v ⟨0, by have := G.hM; omega⟩ + nuL G P.α i * v ⟨1, by have := G.hM; omega⟩
  let bL : Fin M → ℝ := fun i ↦
    directStiffnessVecPosL P G t i * fastForwardDiffVec gL i -
      directStiffnessVecNegL P G t i * fastBackwardDiffVec gL i
  let sR := fun (i : Fin M) (s : Fin Nexp) ↦ historyMomentR G (lam s) v i
  let gR := fun i : Fin M ↦
    if hi : i.1 + 1 < M then
      (1 / Real.Gamma (2 - P.α)) * (∑ s : Fin Nexp, theta s * sR i s) +
        nuR G P.α i * v i + muR G P.α i * v ⟨i.1 + 1, hi⟩
    else
      nuR G P.α i * v ⟨M - 2, by have := G.hM; omega⟩ +
        muR G P.α i * v ⟨M - 1, by have := G.hM; omega⟩
  let bR : Fin M → ℝ := fun i ↦
    directStiffnessVecPosR P G t i * fastForwardDiffVec gR i -
      directStiffnessVecNegR P G t i * fastBackwardDiffVec gR i
  fun i ↦ P.γ * bL i + (1 - P.γ) * bR i

/-- Correctness of Algorithm 1: `fastMatVecAlg` computes `fastStiffnessMul`
entrywise for every input vector $\bm{v} \in \mathbb{R}^M$. -/
theorem fastMatVecAlg_eq_fastStiffnessMul (P : ContinuousSFDE1D) {M Nexp : ℕ}
    (G : NonuniformGrid M) (lam theta : Fin Nexp → ℝ) (t : ℝ) (v : Fin M → ℝ) :
    fastMatVecAlg P G lam theta t v = fastStiffnessMul P G lam theta t v := by
  ext i
  simp only [fastMatVecAlg, fastStiffnessMul, fastStiffnessMulL, fastStiffnessMulR,
    Matrix.sub_apply, Matrix.hadamard_apply, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rfl

end Papers.arxiv_2312_10577
