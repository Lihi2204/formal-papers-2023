module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641v4, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03641.KLConvergence

import PaperLib.Optimization.VariationalAnalysis.Coderivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2304_03641.OrthogonalBasis

/-!
# Kurdyka–Łojasiewicz Finite-Length Convergence Analysis and Partial-Block Refutations

This module formalizes the $k < n$ counterexamples for Theorem 4.6
(`\label{theorem:global:conv:subg}`, `L881–888`, Appendix F.3 `L3633–3652`) and Theorem 4.7
(`\label{theorem:conv:KL}`, `L947–960`, Appendix F.4 `L3669–3748`), under standing assumptions
`($\mathbb{A}$sm-i)`–`($\mathbb{A}$sm-iii)` (`L264–272`) and Assumption `\label{ass:KL}`
(`L901–903`), together with the subproblem KKT condition (Appendix F.2 `L3380–3383`), of Ganzhao
Yuan, *"A Block Coordinate Descent Method for Nonsmooth Composite Optimization under Orthogonality
Constraints"* (`arXiv:2304.03641v4`, `iclr2026_conference.tex`).
The repaired full-block ($k = n \ge 2$) Riemannian subgradient complexity theorem, finite-length
convergence theorem, convergence-rate theorems, and $\mathrm{St}(2, 1)$ non-vacuity witnesses are
formalized in `Papers.«arxiv-2304.03641».SubgradComplexity`,
`Papers.«arxiv-2304.03641».FullBlockKL`, `Papers.«arxiv-2304.03641».KLRates`, and
`Papers.«arxiv-2304.03641».FullBlockWitness`.

## Main declarations

* `counterexample_kl_subg_bridge`: rational $\ell_1$-SPCA witness on $\mathrm{St}(3, 1)$ with
  $k = 2$ refuting the Theorem 4.7 (`\label{theorem:conv:KL}`) subgradient-to-step bridge for
  $k < n$ both pointwise on inactive blocks and in uniform block expectation.
* `counterexample_theorem_global_conv_subg`: refutation of Theorem 4.6 for partial blocks
  $2 \le k < n$ on $\mathrm{St}(3, 1)$ with $k = 2$, $f = 0$, $\ell_1$ penalty $h'(z) = |z_0|$,
  $Q = 0$, $\theta = 1$, $C_F = 3$, $\varepsilon = 1/2$, and $T = 1$.
* `exists_kkt_of_mem_exactBlockMinSet_of_locallyLipschitz`: generalized block subproblem KKT
  multiplier condition (Appendix F.2 `L3380–3383`) at any minimizer
  $\bar{V} \in \mathrm{St}(k, k)$ under local Lipschitz continuity of the row penalty.
-/

public section

open Filter
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology Kronecker NNReal Pointwise

namespace Papers.arxiv_2304_03641

attribute [local instance] Matrix.frobeniusInnerProductSpace

/-! ### 1. Counterexample to the Theorem 4.7 Subgradient Bridge for `k < n` -/

section SubgradientBridgeCounterexample

private lemma abs_add_abs_ge_one_kl {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : 1 ≤ |a| + |b| := by
  have ha2 : |a| ^ 2 ≤ |a| := by
    have hle : |a| ≤ 1 := (sq_le_sq₀ (abs_nonneg a) zero_le_one).mp
      (by rw [sq_abs]; linarith [sq_nonneg b])
    nlinarith [abs_nonneg a]
  have hb2 : |b| ^ 2 ≤ |b| := by
    have hle : |b| ≤ 1 := (sq_le_sq₀ (abs_nonneg b) zero_le_one).mp
      (by rw [sq_abs]; linarith [sq_nonneg a])
    nlinarith [abs_nonneg b]
  rw [sq_abs] at ha2 hb2
  linarith

private def block32KL (a b : Fin 3) (h : a < b) : Fin 2 ↪o Fin 3 :=
  ⟨⟨![a, b], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact (h.ne hij).elim | exact (h.ne' hij).elim⟩,
    by
      intro i j; fin_cases i <;> fin_cases j
      · simp
      · exact iff_of_true h.le (by decide)
      · exact iff_of_false h.not_ge (by decide)
      · simp⟩

@[simp] private lemma block32KL_apply {a b : Fin 3} (h : a < b) (i : Fin 2) :
    block32KL a b h i = ![a, b] i := rfl

private lemma sum_allKBlocks_three_two_kl (g : (Fin 2 ↪o Fin 3) → ℝ) :
    ∑ B ∈ allKBlocks 3 2, g B = g (block32KL 0 1 (by decide)) +
      g (block32KL 0 2 (by decide)) + g (block32KL 1 2 (by decide)) := by
  classical
  let b01 := block32KL 0 1 (by decide); let b02 := block32KL 0 2 (by decide)
  let b12 := block32KL 1 2 (by decide)
  have h012 : b01 ≠ b02 := fun h ↦ by simpa [b01, b02] using congrArg (· 1) h
  have h0112 : b01 ≠ b12 := fun h ↦ by simpa [b01, b12] using congrArg (· 0) h
  have h0212 : b02 ≠ b12 := fun h ↦ by simpa [b02, b12] using congrArg (· 0) h
  have hcard : ({b01, b02, b12} : Finset (Fin 2 ↪o Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h012, h0112]),
      Finset.card_insert_of_notMem (by simp [h0212]), Finset.card_singleton]
  have hall : allKBlocks 3 2 = {b01, b02, b12} :=
    (Finset.eq_of_subset_of_card_le (fun b _ ↦ mem_allKBlocks 3 2 b)
      (by rw [card_allKBlocks, hcard]; decide)).symm
  rw [hall, Finset.sum_insert (by simp [h012, h0112]), Finset.sum_insert (by simp [h0212]),
    Finset.sum_singleton, add_assoc]

private lemma nonempty_limitingSubdiff_of_inner {n r : ℕ}
    (Φ : Matrix (Fin n) (Fin r) ℝ → EReal) (X : Matrix (Fin n) (Fin r) ℝ)
    (hne : (VariationalAnalysis.innerLimitingSubdiff Φ X).Nonempty) :
    (VariationalAnalysis.limitingSubdiff Φ X).Nonempty := by
  obtain ⟨G, hG⟩ := hne
  let e := euclMatLIE n r
  let eCLE := e.toContinuousLinearEquiv
  have hG' : e.symm G ∈ VariationalAnalysis.innerLimitingSubdiff (Φ ∘ e) (e.symm X) :=
    (innerLimitingSubdiff_comp_euclMatLIE_iff Φ X G).mp hG
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hG'
  let ψ : Matrix (Fin n) (Fin r) ℝ →L[ℝ] ℝ :=
    (innerSL ℝ (e.symm G)).comp eCLE.symm.toContinuousLinearMap
  have hcomp : ψ.comp eCLE.toContinuousLinearMap = innerSL ℝ (e.symm G) := by
    ext u; change innerSL ℝ (e.symm G) (e.symm (e u)) = ⟪e.symm G, u⟫_ℝ
    rw [e.symm_apply_apply]; rfl
  have hmem := (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv eCLE).mp
    (show ψ.comp eCLE.toContinuousLinearMap ∈
      VariationalAnalysis.limitingSubdiff (Φ ∘ eCLE) (eCLE.symm X) by rw [hcomp]; exact hG')
  rw [eCLE.apply_symm_apply] at hmem
  exact ⟨ψ, hmem⟩

/-- **Counterexample to the Theorem 4.7 subgradient bridge for `k < n`**
(`\label{theorem:conv:KL}`, `iclr2026_conference.tex:947–960`,
Appendix F.4 `L3669–3748`, `arXiv:2304.03641v4`): on $\mathrm{St}(3, 1)$ with $k = 2$,
$X_0 = [9999/10001,\, 200/10001,\, 0]^\top$, $f = 0$ ($l_f = 1, L_f = 1, Q = 0$),
$h' = \mathrm{l1RowPenalty}\,1$ ($l_h = 3$), and $\theta = 1$, every global minimizer selection
`Vbar` satisfies `($\mathbb{A}$sm-i)`–`($\mathbb{A}$sm-iii)` (`L264–272`) and Assumption
`\label{ass:KL}` (`L901–903`; `IsMatrixSemialgebraicEReal` / `IsSubdiffKLFun`), yet:
(a) at both inactive blocks $B \in \{[0,2], [1,2]\}$, $\gamma\phi\|\bar{V}(B) - I_2\|_F = 0 <
    9799/10001 \le \mathrm{dist}(0, \partial F^\circ(\mathrm{blockUpdate}\,X_0\,B\,\bar{V}(B)))$;
(b) in uniform block expectation,
    $\gamma\phi\,\mathbb{E}_B[\|\bar{V}(B) - I_2\|_F] \le 22\sqrt{3}/100 < 3/5 < 19598/30003 \le
    \mathbb{E}_B[\mathrm{dist}(0, \partial F^\circ(\mathrm{blockUpdate}\,X_0\,B\,\bar{V}(B)))]$. -/
theorem counterexample_kl_subg_bridge :
    let X₀ : Matrix (Fin 3) (Fin 1) ℝ := !![(9999 / 10001 : ℝ); (200 / 10001 : ℝ); 0]
    let f : Matrix (Fin 3) (Fin 1) ℝ → ℝ := fun _ ↦ 0
    let gradf : Matrix (Fin 3) (Fin 1) ℝ → Matrix (Fin 3) (Fin 1) ℝ := fun _ ↦ 0
    let hRow : (Fin 1 → ℝ) → EReal := l1RowPenalty 1
    IsMatrixSemialgebraicEReal (stiefelCompositeObj f hRow) ∧
    VariationalAnalysis.IsSubdiffKLFun (stiefelCompositeObj f hRow) ∧
    SmoothBlockMajorization f gradf 0 1 ∧
    X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) ∧
    (∀ Y : Matrix (Fin 3) (Fin 1) ℝ, (gradf Y).spectralNorm ≤ 1) ∧
    (∀ Y : Matrix (Fin 3) (Fin 1) ℝ,
      ∀ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) Y,
        Hmat.spectralNorm ≤ 3) ∧
    (∀ B ∈ allKBlocks 3 2, (exactBlockMinSet (gradf X₀) hRow X₀ B.toEmbedding 0 1).Nonempty) ∧
    (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) X₀).Nonempty ∧
    (9799 / 10001 : ℝ) ≤
      Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) X₀) ∧
    ∀ Vbar : Fin 2 ↪o Fin 3 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ B ∈ allKBlocks 3 2, Vbar B ∈ exactBlockMinSet (gradf X₀) hRow X₀ B.toEmbedding 0 1) →
      (∀ B ∈ allKBlocks 3 2, (B 0 = 0 ∧ B 1 = 2) ∨ (B 0 = 1 ∧ B 1 = 2) →
        gammaConst 3 2 * phiConst 1 3 1 1 * ‖Vbar B - 1‖ = 0 ∧
        (9799 / 10001 : ℝ) ≤ Metric.infDist 0
          (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow)
            (blockUpdate X₀ B.toEmbedding (Vbar B))) ∧
        gammaConst 3 2 * phiConst 1 3 1 1 * ‖Vbar B - 1‖ < Metric.infDist 0
          (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow)
            (blockUpdate X₀ B.toEmbedding (Vbar B)))) ∧
      (gammaConst 3 2 * phiConst 1 3 1 1 * (((allKBlocks 3 2).card : ℝ)⁻¹ *
          ∑ B ∈ allKBlocks 3 2, ‖Vbar B - 1‖) ≤ 22 * Real.sqrt 3 / 100 ∧
        22 * Real.sqrt 3 / 100 < (3 / 5 : ℝ) ∧
        (3 / 5 : ℝ) < (19598 / 30003 : ℝ) ∧
        (19598 / 30003 : ℝ) ≤ ((allKBlocks 3 2).card : ℝ)⁻¹ *
          ∑ B ∈ allKBlocks 3 2, Metric.infDist 0
            (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow)
              (blockUpdate X₀ B.toEmbedding (Vbar B))) ∧
        gammaConst 3 2 * phiConst 1 3 1 1 * (((allKBlocks 3 2).card : ℝ)⁻¹ *
            ∑ B ∈ allKBlocks 3 2, ‖Vbar B - 1‖) <
          ((allKBlocks 3 2).card : ℝ)⁻¹ *
            ∑ B ∈ allKBlocks 3 2, Metric.infDist 0
              (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow)
                (blockUpdate X₀ B.toEmbedding (Vbar B)))) := by
  intro X₀ f gradf hRow
  have hsemi : IsMatrixSemialgebraicEReal (stiefelCompositeObj f hRow) := by
    have hcomp : stiefelCompositeObj f hRow = fun Y ↦
        ((0 : ℝ) : EReal) + rowSepPenalty hRow Y +
          VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin 3) (Fin 1)) Y := by
      ext Y; rw [stiefelCompositeObj_def, compositeObj_def]
    rw [hcomp]
    exact isMatrixSemialgebraicEReal_add
      (isMatrixSemialgebraicEReal_add (isMatrixSemialgebraicEReal_const 0)
        (isMatrixSemialgebraicEReal_rowSepPenalty_l1 1))
      (isMatrixSemialgebraicEReal_charIndicator_stiefelMatrixSet 3 1)
  have hkl_fun : VariationalAnalysis.IsSubdiffKLFun (stiefelCompositeObj f hRow) :=
    isSubdiffKLFun_of_isMatrixSemialgebraicEReal hsemi
  have hf : SmoothBlockMajorization f gradf 0 1 :=
    { contDiff := contDiff_const, continuous_gradf := continuous_const
      hasFDerivAt := fun X ↦ by
        have h0 : Matrix.frobeniusInnerCLM (0 : Matrix (Fin 3) (Fin 1) ℝ) = 0 := by ext Δ; simp
        rw [h0]; exact hasFDerivAt_const (0 : ℝ) X
      symm := Matrix.isSymm_zero, posSemidef := Matrix.PosSemidef.zero, Lf_pos := one_pos
      spectralNorm_le := by simp
      block_majorize := fun _ _ _ _ ↦ by simp [f, gradf, weightedNormSq_def] }
  have hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [X₀, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hlf : ∀ Y : Matrix (Fin 3) (Fin 1) ℝ, (gradf Y).spectralNorm ≤ 1 := fun _ ↦ by simp [gradf]
  have hlh : ∀ Y : Matrix (Fin 3) (Fin 1) ℝ,
      ∀ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) Y,
        Hmat.spectralNorm ≤ 3 := fun Y Hmat hH ↦ by
    rw [innerLimitingSubdiff_rowSepPenalty_eq_frechet (lowerSemicontinuous_l1RowPenalty 1)
      (l1RowPenalty_ne_bot 1) (rowInnerLimitingSubdiff_l1RowPenalty_subset_frechet zero_le_one) Y,
      mem_innerFrechetSubdiff_rowSepPenalty_iff (l1RowPenalty_ne_bot 1)] at hH
    have hentry : ∀ i : Fin 3, (Hmat i 0) ^ 2 ≤ 3 := fun i ↦ by
      obtain ⟨δ, _, hδ⟩ := (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp
        (mem_rowInnerFrechetSubdiff_iff.mp (hH i))).2.2 (1 / 4) (by positivity)
      have hbd : ∀ s : ℝ, |s| = δ / 2 → Hmat i 0 * s ≤ (5 / 4 : ℝ) * (δ / 2) := fun s hs ↦ by
        let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Y i) + PiLp.single 2 0 s
        have hyn : ‖y - WithLp.toLp 2 (Y i)‖ = δ / 2 := by simp [y, PiLp.norm_single, hs]
        have hstep := hδ y (by linarith); rw [hyn] at hstep
        simp only [l1RowPenalty_def, Fin.sum_univ_one, one_mul, EReal.toReal_coe,
          EReal.coe_le_coe_iff, y, add_sub_cancel_left, PiLp.inner_apply, PiLp.single_apply,
          ↓reduceIte, PiLp.add_apply, RCLike.inner_apply, conj_trivial] at hstep
        have := abs_add_le (Y i 0) s; rw [hs] at this; nlinarith
      have h1 := hbd (δ / 2) (abs_of_pos (by positivity))
      have h2 := hbd (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])
      nlinarith [show Hmat i 0 ≤ 5 / 4 by nlinarith, show -(5 / 4 : ℝ) ≤ Hmat i 0 by nlinarith]
    refine (Matrix.spectralNorm_le_frobenius_norm Hmat).trans
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq, Fin.sum_univ_three, Fin.sum_univ_one]; linarith [hentry 0, hentry 1, hentry 2]
  have hreal_exact : ∀ (B : Fin 2 ↪ Fin 3) (V : Matrix (Fin 2) (Fin 2) ℝ),
      obcdExactERealObj (gradf X₀) hRow X₀ B 0 1 V =
        ((|(V * ((blockIndMat B)ᵀ * X₀)) 0 0| + |(V * ((blockIndMat B)ᵀ * X₀)) 1 0| +
          (1 / 2 : ℝ) * ‖V - 1‖ ^ 2 : ℝ) : EReal) := fun B V ↦ by
    rw [obcdExactERealObj_def, rowSepPenalty_l1RowPenalty_eq]
    simp only [gradf, Matrix.zero_mul, Matrix.mul_zero, inner_zero_right, add_zero, zero_add,
      one_smul, weightedNormSq_one, one_mul, Fin.sum_univ_two, Fin.sum_univ_one, ← EReal.coe_add]
  have hmin_ne : ∀ B ∈ allKBlocks 3 2,
      (exactBlockMinSet (gradf X₀) hRow X₀ B.toEmbedding 0 1).Nonempty := fun B _ ↦ by
    let g : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun V ↦
      |(V * ((blockIndMat B.toEmbedding)ᵀ * X₀)) 0 0| +
        |(V * ((blockIndMat B.toEmbedding)ᵀ * X₀)) 1 0| + (1 / 2 : ℝ) * ‖V - 1‖ ^ 2
    have hg_cont : Continuous g :=
      (((Continuous.matrix_elem (continuous_id.matrix_mul continuous_const) 0 0).abs).add
        ((Continuous.matrix_elem (continuous_id.matrix_mul continuous_const) 1 0).abs)).add
        (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2))
    obtain ⟨V₀, hV₀_st, hV₀_min⟩ :=
      (Matrix.isCompact_stiefelMatrixSet (Fin 2) (Fin 2)).exists_isMinOn
        ⟨1, Matrix.isOrthonormalCols_one⟩ hg_cont.continuousOn
    refine ⟨V₀, mem_exactBlockMinSet_iff.mpr ⟨hV₀_st, fun V hV ↦ ?_⟩⟩
    change obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding 0 1 V₀ ≤
      obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding 0 1 V
    rw [hreal_exact, hreal_exact, EReal.coe_le_coe_iff]; exact hV₀_min hV
  have hH1_mem : !![(1 : ℝ); 1; 1] ∈
      VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X₀ := by
    apply VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff
    rw [mem_innerFrechetSubdiff_rowSepPenalty_iff (l1RowPenalty_ne_bot 1)]
    refine fun i ↦ mem_rowInnerFrechetSubdiff_iff.mpr
      (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mpr
        ⟨l1RowPenalty_ne_bot 1 _, l1RowPenalty_ne_top 1 _, fun ε hε ↦ ⟨1, one_pos, fun y _ ↦ ?_⟩⟩)
    have hxi_nn : 0 ≤ X₀ i 0 := by fin_cases i <;> simp [X₀] <;> norm_num
    have hgi : (!![(1 : ℝ); 1; 1] : Matrix (Fin 3) (Fin 1) ℝ) i 0 = 1 := by fin_cases i <;> rfl
    simp only [l1RowPenalty_def, Fin.sum_univ_one, one_mul, EReal.toReal_coe,
      EReal.coe_le_coe_iff, PiLp.inner_apply, PiLp.sub_apply, hgi, abs_of_nonneg hxi_nn,
      RCLike.inner_apply, conj_trivial]
    nlinarith [le_abs_self (y.ofLp 0), norm_nonneg (y - WithLp.toLp 2 (X₀ i))]
  have hinner_ne :
      (VariationalAnalysis.innerLimitingSubdiff (stiefelCompositeObj f hRow) X₀).Nonempty := by
    have hreg : VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X₀ ⊆
        VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty hRow) X₀ := by
      rw [innerLimitingSubdiff_rowSepPenalty_eq_frechet (lowerSemicontinuous_l1RowPenalty 1)
        (l1RowPenalty_ne_bot 1) (rowInnerLimitingSubdiff_l1RowPenalty_subset_frechet zero_le_one)]
    have hG_comp : !![(1 : ℝ); 1; 1] ∈
        VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X₀ := by
      rw [mem_innerLimitingSubdiff_compositeObj_iff hf hRow X₀]
      simpa [gradf] using hH1_mem
    have hsub := innerLimitingSubdiff_add_normal_subset_stiefelCompositeObj hf
      (l1RowPenalty_ne_bot 1) hX₀ hreg
    exact ⟨!![(1 : ℝ); 1; 1], hsub ⟨!![(1 : ℝ); 1; 1], hG_comp, 0,
      (Matrix.stiefelNormalSubspace X₀).zero_mem, add_zero _⟩⟩
  have hlim_ne : (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) X₀).Nonempty :=
    nonempty_limitingSubdiff_of_inner (stiefelCompositeObj f hRow) X₀ hinner_ne
  have hdist_X₀ : (9799 / 10001 : ℝ) ≤
      Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow) X₀) := by
    rw [infDist_zero_limitingSubdiff_eq_innerLimitingSubdiff, Metric.le_infDist hinner_ne]
    intro G hG
    rw [dist_zero_left]
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hG
    obtain ⟨_, _, U, D, hD_frech, hU_tend, _, hD_tend⟩ := hG
    let b01 := block32KL 0 1 (by decide)
    have hev_ball : ∀ᶠ m in atTop, ‖U m - X₀‖ < 1 / 100 := by
      have hU_dist := Metric.tendsto_nhds.mp hU_tend (1 / 100) (by positivity)
      filter_upwards [hU_dist] with m hm
      simpa [dist_eq_norm] using hm
    have hm_bound : ∀ᶠ m in atTop, (U m 0 0 - U m 1 0) ^ 2 ≤ ‖D m‖ ^ 2 := by
      filter_upwards [hev_ball] with m hm
      have hDm := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp (hD_frech m)
      have hUm_st : U m ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
        by_contra hnot
        exact hDm.2.1 (stiefelCompositeObj_of_notMem f (l1RowPenalty_ne_bot 1) hnot)
      have hU0_pos : 0 < U m 0 0 := by
        have h0 : |U m 0 0 - X₀ 0 0| ≤ ‖U m - X₀‖ := by
          refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
          rw [sq_abs, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
          simp_rw [← sq, Fin.sum_univ_three, Fin.sum_univ_one, Matrix.sub_apply]
          linarith [sq_nonneg (U m 1 0 - X₀ 1 0), sq_nonneg (U m 2 0 - X₀ 2 0)]
        have hX00 : X₀ 0 0 = 9999 / 10001 := rfl
        linarith [(abs_lt.mp (h0.trans_lt hm)).1]
      have hU1_pos : 0 < U m 1 0 := by
        have h1 : |U m 1 0 - X₀ 1 0| ≤ ‖U m - X₀‖ := by
          refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
          rw [sq_abs, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
          simp_rw [← sq, Fin.sum_univ_three, Fin.sum_univ_one, Matrix.sub_apply]
          linarith [sq_nonneg (U m 0 0 - X₀ 0 0), sq_nonneg (U m 2 0 - X₀ 2 0)]
        have hX10 : X₀ 1 0 = 200 / 10001 := rfl
        linarith [(abs_lt.mp (h1.trans_lt hm)).1]
      let γ : ℝ → Matrix (Fin 3) (Fin 1) ℝ := fun s ↦
        blockUpdate (U m) b01.toEmbedding (givensRot s)
      have hγ_st : ∀ s : ℝ, γ s ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := fun s ↦
        blockUpdate_mem_stiefelMatrixSet hUm_st b01.toEmbedding (givensRot_mem_stiefelMatrixSet s)
      have hγ_top : ∀ s : ℝ, stiefelCompositeObj f hRow (γ s) ≠ ⊤ := fun s ↦ by
        rw [stiefelCompositeObj_of_mem f hRow (hγ_st s), compositeObj_def,
          rowSepPenalty_l1RowPenalty_eq, ← EReal.coe_add]
        exact EReal.coe_ne_top _
      have hγ_bot : ∀ s : ℝ, stiefelCompositeObj f hRow (γ s) ≠ ⊥ := fun s ↦ by
        rw [stiefelCompositeObj_of_mem f hRow (hγ_st s), compositeObj_def]
        exact EReal.add_ne_bot_iff.mpr
          ⟨EReal.coe_ne_bot _, rowSepPenalty_ne_bot (l1RowPenalty_ne_bot 1) _⟩
      have hγ0 : ∀ s : ℝ, γ s 0 0 = Real.cos s * U m 0 0 + Real.sin s * U m 1 0 := fun s ↦ by
        have h := blockUpdate_apply_mem (U m) b01.toEmbedding (givensRot s) 0 0
        change γ s 0 0 = (givensRot s * ((blockIndMat b01.toEmbedding)ᵀ * U m)) 0 0 at h
        rw [h, Matrix.mul_apply, Fin.sum_univ_two, blockIndMat_transpose_mul_apply,
          blockIndMat_transpose_mul_apply]
        simp [b01]
      have hγ1 : ∀ s : ℝ, γ s 1 0 = -Real.sin s * U m 0 0 + Real.cos s * U m 1 0 := fun s ↦ by
        have h := blockUpdate_apply_mem (U m) b01.toEmbedding (givensRot s) 1 0
        change γ s 1 0 = (givensRot s * ((blockIndMat b01.toEmbedding)ᵀ * U m)) 1 0 at h
        rw [h, Matrix.mul_apply, Fin.sum_univ_two, blockIndMat_transpose_mul_apply,
          blockIndMat_transpose_mul_apply]
        simp [b01]
      have hγ2 : ∀ s : ℝ, γ s 2 0 = U m 2 0 := fun s ↦ by
        refine blockUpdate_apply_notMem (U m) b01.toEmbedding (givensRot s) ?_ 0
        rintro ⟨i, hi⟩; fin_cases i <;> simp [b01] at hi
      have hγ_norm : ∀ s : ℝ, ‖γ s - U m‖ ≤ 2 * |s| := fun s ↦ by
        have hhalf := half_norm_blockUpdate_sub_sq_le hUm_st b01.toEmbedding (givensRot s)
        have hV_le : ‖givensRot s - 1‖ ≤ 2 * |s| := by
          refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
          rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
          simp_rw [← sq, Fin.sum_univ_two]
          have hcos : |Real.cos s - 1| ≤ |s| := by
            simpa using Real.abs_cos_sub_cos_le s 0
          have hsin : |Real.sin s| ≤ |s| := by
            simpa using Real.abs_sin_sub_sin_le s 0
          have hcos2 : (Real.cos s - 1) ^ 2 ≤ s ^ 2 := by
            rw [← sq_abs s, ← sq_abs (Real.cos s - 1)]
            exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
          have hsin2 : (Real.sin s) ^ 2 ≤ s ^ 2 := by
            rw [← sq_abs s, ← sq_abs (Real.sin s)]
            exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
          have h00 : (givensRot s - 1) 0 0 = Real.cos s - 1 := by simp
          have h01 : (givensRot s - 1) 0 1 = Real.sin s := by simp
          have h10 : (givensRot s - 1) 1 0 = -Real.sin s := by simp
          have h11 : (givensRot s - 1) 1 1 = Real.cos s - 1 := by simp
          rw [h00, h01, h10, h11, neg_sq, mul_pow, sq_abs]; linarith
        have h1 : ‖γ s - U m‖ ≤ ‖givensRot s - 1‖ :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
        exact h1.trans hV_le
      have hpos_near : ∃ r₀ > (0 : ℝ), ∀ s : ℝ, |s| < r₀ → 0 ≤ γ s 0 0 ∧ 0 ≤ γ s 1 0 := by
        have hc0 : Continuous (fun s ↦ γ s 0 0) := by
          simp_rw [hγ0]
          exact (Real.continuous_cos.mul continuous_const).add
            (Real.continuous_sin.mul continuous_const)
        have hc1 : Continuous (fun s ↦ γ s 1 0) := by
          simp_rw [hγ1]
          exact (Real.continuous_sin.neg.mul continuous_const).add
            (Real.continuous_cos.mul continuous_const)
        have h0_nhd : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ γ s 0 0 :=
          (hc0.continuousAt.tendsto.eventually (Ici_mem_nhds (by simpa [hγ0] using hU0_pos)))
        have h1_nhd : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ γ s 1 0 :=
          (hc1.continuousAt.tendsto.eventually (Ici_mem_nhds (by simpa [hγ1] using hU1_pos)))
        obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (h0_nhd.and h1_nhd)
        exact ⟨r₀, hr₀, fun s hs ↦ hball (by simpa [Real.dist_eq] using hs)⟩
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := hpos_near
      let A_c : ℝ := (U m 0 0 + U m 1 0) - (D m 0 0 * U m 0 0 + D m 1 0 * U m 1 0)
      let B_c : ℝ := (U m 1 0 - U m 0 0) - (D m 0 0 * U m 1 0 - D m 1 0 * U m 0 0)
      let g_lin : ℝ → ℝ := fun s ↦ (Real.cos s - 1) * A_c + Real.sin s * B_c
      have hglin_eq : ∀ s : ℝ, |s| < r₀ →
          g_lin s = (stiefelCompositeObj f hRow (γ s)).toReal -
            (stiefelCompositeObj f hRow (U m)).toReal - ⟪D m, γ s - U m⟫_ℝ := fun s hs ↦ by
        have hnn := hr₀ s hs
        have hΦs : (stiefelCompositeObj f hRow (γ s)).toReal =
            γ s 0 0 + γ s 1 0 + |U m 2 0| := by
          rw [stiefelCompositeObj_of_mem f hRow (hγ_st s), compositeObj_def,
            rowSepPenalty_l1RowPenalty_eq, EReal.toReal_add (EReal.coe_ne_top _)
              (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
            EReal.toReal_coe, EReal.toReal_coe, Fin.sum_univ_three, Fin.sum_univ_one,
            Fin.sum_univ_one, Fin.sum_univ_one, one_mul, abs_of_nonneg hnn.1,
            abs_of_nonneg hnn.2, hγ2 s]
          simp [f]
        have hΦ0 : (stiefelCompositeObj f hRow (U m)).toReal =
            U m 0 0 + U m 1 0 + |U m 2 0| := by
          rw [stiefelCompositeObj_of_mem f hRow hUm_st, compositeObj_def,
            rowSepPenalty_l1RowPenalty_eq, EReal.toReal_add (EReal.coe_ne_top _)
              (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
            EReal.toReal_coe, EReal.toReal_coe, Fin.sum_univ_three, Fin.sum_univ_one,
            Fin.sum_univ_one, Fin.sum_univ_one, one_mul, abs_of_nonneg hU0_pos.le,
            abs_of_nonneg hU1_pos.le]
          simp [f]
        have hin : ⟪D m, γ s - U m⟫_ℝ =
            (Real.cos s - 1) * (D m 0 0 * U m 0 0 + D m 1 0 * U m 1 0) +
              Real.sin s * (D m 0 0 * U m 1 0 - D m 1 0 * U m 0 0) := by
          rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
          simp_rw [Fin.sum_univ_one, Matrix.sub_apply]
          rw [hγ0 s, hγ1 s, hγ2 s]
          ring
        rw [hΦs, hΦ0, hγ0 s, hγ1 s, hin]
        dsimp only [g_lin, A_c, B_c]; ring
      have hB_zero : B_c = 0 := by
        have hderiv_g : HasDerivAt g_lin B_c 0 := by
          have hd1 : HasDerivAt (fun s ↦ (Real.cos s - 1) * A_c) ((-Real.sin 0) * A_c) 0 :=
            ((Real.hasDerivAt_cos 0).sub_const 1).mul_const A_c
          have hd2 : HasDerivAt (fun s ↦ Real.sin s * B_c) (Real.cos 0 * B_c) 0 :=
            (Real.hasDerivAt_sin 0).mul_const B_c
          simpa using hd1.fun_add hd2
        have hslope := hderiv_g.tendsto_slope_zero
        have hε_bound : ∀ ε > (0 : ℝ), |B_c| ≤ 2 * ε := fun ε hε ↦ by
          obtain ⟨δ, hδ_pos, hδ⟩ := hDm.2.2 ε hε
          have hpos_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), -(2 * ε) ≤ slope g_lin 0 s := by
            have hr_min : min r₀ (δ / 2) > 0 := lt_min hr₀_pos (by positivity)
            filter_upwards [Ioo_mem_nhdsGT hr_min] with s hs
            have hs_abs : |s| < r₀ := by
              rw [abs_of_pos hs.1]; exact lt_of_lt_of_le hs.2 (min_le_left _ _)
            have hs_norm : ‖γ s - U m‖ < δ := by
              calc ‖γ s - U m‖ ≤ 2 * |s| := hγ_norm s
                _ = 2 * s := by rw [abs_of_pos hs.1]
                _ < 2 * (δ / 2) := by linarith [lt_of_lt_of_le hs.2 (min_le_right _ _)]
                _ = δ := by ring
            have hstep := hδ (γ s) hs_norm
            rw [← EReal.coe_toReal (hγ_top s) (hγ_bot s), EReal.coe_le_coe_iff] at hstep
            have hgl : -ε * ‖γ s - U m‖ ≤ g_lin s := by rw [hglin_eq s hs_abs]; linarith
            have hgl2 : -(2 * ε) * s ≤ g_lin s := by
              have := hγ_norm s; rw [abs_of_pos hs.1] at this
              nlinarith [mul_le_mul_of_nonneg_left this hε.le]
            rw [slope_def_field, show g_lin 0 = 0 by simp [g_lin], sub_zero, sub_zero,
              le_div_iff₀ hs.1]
            linarith
          have hneg_ev : ∀ᶠ s in 𝓝[<] (0 : ℝ), slope g_lin 0 s ≤ 2 * ε := by
            have hr_min : min r₀ (δ / 2) > 0 := lt_min hr₀_pos (by positivity)
            filter_upwards [Ioo_mem_nhdsLT (show -(min r₀ (δ / 2)) < 0 by linarith)] with s hs
            have hs_abs : |s| < r₀ := by
              rw [abs_of_neg hs.2]; exact lt_of_lt_of_le (by linarith [hs.1]) (min_le_left _ _)
            have hs_norm : ‖γ s - U m‖ < δ := by
              calc ‖γ s - U m‖ ≤ 2 * |s| := hγ_norm s
                _ = 2 * (-s) := by rw [abs_of_neg hs.2]
                _ < 2 * (δ / 2) := by linarith [hs.1, min_le_right r₀ (δ / 2)]
                _ = δ := by ring
            have hstep := hδ (γ s) hs_norm
            rw [← EReal.coe_toReal (hγ_top s) (hγ_bot s), EReal.coe_le_coe_iff] at hstep
            have hgl : -ε * ‖γ s - U m‖ ≤ g_lin s := by rw [hglin_eq s hs_abs]; linarith
            have hgl2 : -(2 * ε) * (-s) ≤ g_lin s := by
              have := hγ_norm s; rw [abs_of_neg hs.2] at this
              nlinarith [mul_le_mul_of_nonneg_left this hε.le]
            rw [slope_def_field, show g_lin 0 = 0 by simp [g_lin], sub_zero, sub_zero,
              div_le_iff_of_neg hs.2]
            linarith
          have hlo : -(2 * ε) ≤ B_c :=
            ge_of_tendsto (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx))
              (by
                filter_upwards [hpos_ev] with s hs
                simpa [slope_def_field, div_eq_inv_mul] using hs)
          have hhi : B_c ≤ 2 * ε :=
            le_of_tendsto (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx))
              (by
                filter_upwards [hneg_ev] with s hs
                simpa [slope_def_field, div_eq_inv_mul] using hs)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        by_contra hne
        have hpos : 0 < |B_c| := abs_pos.mpr hne
        linarith [hε_bound (|B_c| / 4) (by positivity)]
      have heq_B : U m 1 0 - U m 0 0 = D m 0 0 * U m 1 0 - D m 1 0 * U m 0 0 :=
        sub_eq_zero.mp hB_zero
      have hU_sq_le : (U m 0 0) ^ 2 + (U m 1 0) ^ 2 ≤ 1 := by
        have hUtU := congr_fun (congr_fun
          (Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hUm_st)) 0) 0
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
          Fin.sum_univ_three] at hUtU
        linarith [sq_nonneg (U m 2 0), sq (U m 0 0), sq (U m 1 0), sq (U m 2 0)]
      have hD_sq_ge : (D m 0 0) ^ 2 + (D m 1 0) ^ 2 ≤ ‖D m‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        simp_rw [← sq, Fin.sum_univ_three, Fin.sum_univ_one]
        linarith [sq_nonneg (D m 2 0)]
      have hcs_2d : (D m 0 0 * U m 1 0 - D m 1 0 * U m 0 0) ^ 2 ≤
          ((D m 0 0) ^ 2 + (D m 1 0) ^ 2) * ((U m 0 0) ^ 2 + (U m 1 0) ^ 2) := by
        nlinarith [sq_nonneg (D m 0 0 * U m 0 0 + D m 1 0 * U m 1 0)]
      have hsq_diff : (U m 0 0 - U m 1 0) ^ 2 = (U m 1 0 - U m 0 0) ^ 2 := by ring
      rw [hsq_diff, heq_B]
      calc (D m 0 0 * U m 1 0 - D m 1 0 * U m 0 0) ^ 2
          ≤ ((D m 0 0) ^ 2 + (D m 1 0) ^ 2) * ((U m 0 0) ^ 2 + (U m 1 0) ^ 2) := hcs_2d
        _ ≤ ‖D m‖ ^ 2 * 1 := mul_le_mul hD_sq_ge hU_sq_le (by positivity) (sq_nonneg _)
        _ = ‖D m‖ ^ 2 := mul_one _
    have htend_lhs : Tendsto (fun m ↦ (U m 0 0 - U m 1 0) ^ 2) atTop
        (𝓝 ((X₀ 0 0 - X₀ 1 0) ^ 2)) := by
      have hc0 : Continuous (fun M : Matrix (Fin 3) (Fin 1) ℝ ↦ M 0 0) :=
        Continuous.matrix_elem continuous_id 0 0
      have hc1 : Continuous (fun M : Matrix (Fin 3) (Fin 1) ℝ ↦ M 1 0) :=
        Continuous.matrix_elem continuous_id 1 0
      exact (((hc0.sub hc1).pow 2).continuousAt.tendsto).comp hU_tend
    have htend_rhs : Tendsto (fun m ↦ ‖D m‖ ^ 2) atTop (𝓝 (‖G‖ ^ 2)) :=
      ((continuous_norm.pow 2).continuousAt.tendsto).comp hD_tend
    have hsq_lim : (9799 / 10001 : ℝ) ^ 2 ≤ ‖G‖ ^ 2 := by
      have hX_diff : (X₀ 0 0 - X₀ 1 0) ^ 2 = (9799 / 10001 : ℝ) ^ 2 := by
        simp [X₀]; norm_num
      rw [← hX_diff]
      exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hm_bound
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_lim
  refine ⟨hsemi, hkl_fun, hf, hX₀, hlf, hlh, hmin_ne, hlim_ne, hdist_X₀, fun Vbar hVbar ↦ ?_⟩
  let b01 := block32KL 0 1 (by decide); let b02 := block32KL 0 2 (by decide)
  let b12 := block32KL 1 2 (by decide)
  have hB_idle : ∀ (B : Fin 2 ↪o Fin 3) (c : ℝ), 0 ≤ c →
      (blockIndMat B.toEmbedding)ᵀ * X₀ = !![c; 0] → Vbar B = 1 := fun B c hc hBX ↦ by
    obtain ⟨hV_st, hV_min⟩ := mem_exactBlockMinSet_iff.mp (hVbar B (mem_allKBlocks 3 2 B))
    have hopt := hV_min Matrix.isOrthonormalCols_one
    change obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding 0 1 (Vbar B) ≤
      obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding 0 1 1 at hopt
    rw [hreal_exact, hreal_exact, hBX, Matrix.one_mul, sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero, EReal.coe_le_coe_iff] at hopt
    have hcol : (Vbar B 0 0) ^ 2 + (Vbar B 1 0) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using
        congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hV_st) 0) 0
    have hl1 : c ≤ |(Vbar B * !![c; 0]) 0 0| + |(Vbar B * !![c; 0]) 1 0| := by
      have he0 : (Vbar B * !![c; 0]) 0 0 = Vbar B 0 0 * c := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have he1 : (Vbar B * !![c; 0]) 1 0 = Vbar B 1 0 * c := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [he0, he1, abs_mul, abs_mul, abs_of_nonneg hc, ← add_mul]
      nlinarith [abs_add_abs_ge_one_kl hcol]
    rw [show !![c; (0 : ℝ)] 0 0 = c from rfl, show !![c; (0 : ℝ)] 1 0 = 0 from rfl,
      abs_of_nonneg hc, abs_zero, add_zero] at hopt
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith [sq_nonneg ‖Vbar B - 1‖, norm_nonneg (Vbar B - 1)]))
  have hV₀₂ : Vbar b02 = 1 := hB_idle b02 (9999 / 10001) (by positivity) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b02, X₀])
  have hV₁₂ : Vbar b12 = 1 := hB_idle b12 (200 / 10001) (by positivity) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b12, X₀])
  have hBX₀₁ : (blockIndMat b01.toEmbedding)ᵀ * X₀ = !![(9999 / 10001 : ℝ); (200 / 10001 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b01, X₀]
  have hV₀₁_le : ‖Vbar b01 - 1‖ ≤ 3 / 100 := by
    obtain ⟨hV_st, hV_min⟩ := mem_exactBlockMinSet_iff.mp (hVbar b01 (mem_allKBlocks 3 2 b01))
    let Vstar : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(9999 / 10001 : ℝ), (200 / 10001 : ℝ); -(200 / 10001 : ℝ), (9999 / 10001 : ℝ)]
    have hVstar_st : Vstar ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
      rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        { simp [Vstar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num }
    have hopt := hV_min hVstar_st
    change obcdExactERealObj (gradf X₀) hRow X₀ b01.toEmbedding 0 1 (Vbar b01) ≤
      obcdExactERealObj (gradf X₀) hRow X₀ b01.toEmbedding 0 1 Vstar at hopt
    rw [hreal_exact, hreal_exact, EReal.coe_le_coe_iff] at hopt
    set u := Vbar b01 * ((blockIndMat b01.toEmbedding)ᵀ * X₀)
    have hu_unit : (u 0 0) ^ 2 + (u 1 0) ^ 2 = 1 := by
      have hVtV := Matrix.isOrthonormalCols_iff.mp hV_st
      have hut : uᵀ * u = ((blockIndMat b01.toEmbedding)ᵀ * X₀)ᵀ *
          ((blockIndMat b01.toEmbedding)ᵀ * X₀) := by
        dsimp only [u]; rw [Matrix.transpose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (Vbar b01)ᵀ, hVtV, Matrix.one_mul]
      have h0 := congr_fun (congr_fun hut 0) 0
      rw [show (((blockIndMat b01.toEmbedding)ᵀ * X₀)ᵀ *
        ((blockIndMat b01.toEmbedding)ᵀ * X₀)) 0 0 = 1 by
        rw [hBX₀₁]; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num] at h0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h0
    have hl1_u : 1 ≤ |u 0 0| + |u 1 0| := abs_add_abs_ge_one_kl hu_unit
    have hsp0 : (Vstar * ((blockIndMat b01.toEmbedding)ᵀ * X₀)) 0 0 = 1 := by
      rw [hBX₀₁]; simp [Vstar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hsp1 : (Vstar * ((blockIndMat b01.toEmbedding)ᵀ * X₀)) 1 0 = 0 := by
      rw [hBX₀₁]; simp [Vstar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hsn : ‖Vstar - 1‖ ^ 2 = 8 / 10001 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp_rw [← sq, Fin.sum_univ_two]; simp [Vstar]; norm_num
    rw [hsp0, hsp1, abs_one, abs_zero, add_zero, hsn] at hopt
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith)
  have hgamma : gammaConst 3 2 = Real.sqrt 3 := by
    rw [gammaConst_def,
      show (Nat.choose 3 2 : ℝ) = 3 by exact_mod_cast (by decide : Nat.choose 3 2 = 3),
      show (Nat.choose (3 - 2) (2 - 2) : ℝ) = 1 by exact_mod_cast (by decide : Nat.choose 1 0 = 1),
      div_one]
  have hphi : phiConst 1 3 1 1 = 22 := by rw [phiConst_def]; norm_num
  have hcard3 : ((allKBlocks 3 2).card : ℝ) = 3 := by rw [card_allKBlocks]; norm_num
  refine ⟨?_, ?_⟩
  · intro B _ hB_pair
    have hVB1 : Vbar B = 1 := by
      rcases hB_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have heq : B = b02 := by ext i; fin_cases i <;> simp [b02, h0, h1]
        rw [heq]; exact hV₀₂
      · have heq : B = b12 := by ext i; fin_cases i <;> simp [b12, h0, h1]
        rw [heq]; exact hV₁₂
    rw [hVB1, blockUpdate_one, sub_self, norm_zero, mul_zero]
    exact ⟨rfl, hdist_X₀, by linarith⟩
  · have hlhs : gammaConst 3 2 * phiConst 1 3 1 1 * (((allKBlocks 3 2).card : ℝ)⁻¹ *
        ∑ B ∈ allKBlocks 3 2, ‖Vbar B - 1‖) ≤ 22 * Real.sqrt 3 / 100 := by
      rw [hgamma, hphi, hcard3, sum_allKBlocks_three_two_kl, hV₀₂, hV₁₂, sub_self, norm_zero]
      have hsqrt_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      nlinarith
    have hsq1 : (22 * Real.sqrt 3 / 100 : ℝ) < 3 / 5 := by
      have hsq : (22 * Real.sqrt 3 / 100 : ℝ) ^ 2 < (3 / 5 : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hmid : (3 / 5 : ℝ) < 19598 / 30003 := by norm_num
    have hrhs : (19598 / 30003 : ℝ) ≤ ((allKBlocks 3 2).card : ℝ)⁻¹ *
        ∑ B ∈ allKBlocks 3 2, Metric.infDist 0
          (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow)
            (blockUpdate X₀ B.toEmbedding (Vbar B))) := by
      rw [hcard3, sum_allKBlocks_three_two_kl]
      have hnn : 0 ≤ Metric.infDist 0
          (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow)
            (blockUpdate X₀ (block32KL 0 1 (by decide)).toEmbedding
              (Vbar (block32KL 0 1 (by decide))))) := Metric.infDist_nonneg
      have h02 : (9799 / 10001 : ℝ) ≤ Metric.infDist 0
          (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow)
            (blockUpdate X₀ (block32KL 0 2 (by decide)).toEmbedding
              (Vbar (block32KL 0 2 (by decide))))) := by
        simpa [b02, hV₀₂, blockUpdate_one] using hdist_X₀
      have h12 : (9799 / 10001 : ℝ) ≤ Metric.infDist 0
          (VariationalAnalysis.limitingSubdiff (stiefelCompositeObj f hRow)
            (blockUpdate X₀ (block32KL 1 2 (by decide)).toEmbedding
              (Vbar (block32KL 1 2 (by decide))))) := by
        simpa [b12, hV₁₂, blockUpdate_one] using hdist_X₀
      linarith
    exact ⟨hlhs, hsq1, hmid, hrhs, by linarith⟩

private lemma l1RowPenalty_subgrad_entry_bound_kl {m : ℕ} (Y Hmat : Matrix (Fin m) (Fin 1) ℝ)
    (hH : Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty (l1RowPenalty 1)) Y) :
    ∀ i : Fin m, |Hmat i 0| ≤ 5 / 4 := fun i ↦ by
  rw [innerLimitingSubdiff_rowSepPenalty_eq_frechet (lowerSemicontinuous_l1RowPenalty 1)
    (l1RowPenalty_ne_bot 1) (rowInnerLimitingSubdiff_l1RowPenalty_subset_frechet zero_le_one) Y,
    mem_innerFrechetSubdiff_rowSepPenalty_iff (l1RowPenalty_ne_bot 1)] at hH
  obtain ⟨δ, _, hδ⟩ := (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp
    (mem_rowInnerFrechetSubdiff_iff.mp (hH i))).2.2 (1 / 4) (by positivity)
  have hbd : ∀ s : ℝ, |s| = δ / 2 → Hmat i 0 * s ≤ (5 / 4 : ℝ) * (δ / 2) := fun s hs ↦ by
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Y i) + PiLp.single 2 0 s
    have hyn : ‖y - WithLp.toLp 2 (Y i)‖ = δ / 2 := by simp [y, PiLp.norm_single, hs]
    have hstep := hδ y (by linarith); rw [hyn] at hstep
    simp only [l1RowPenalty_def, Fin.sum_univ_one, one_mul, EReal.toReal_coe,
      EReal.coe_le_coe_iff, y, add_sub_cancel_left, PiLp.inner_apply, PiLp.single_apply,
      ↓reduceIte, PiLp.add_apply, RCLike.inner_apply, conj_trivial] at hstep
    have := abs_add_le (Y i 0) s; rw [hs] at this; nlinarith
  have h1 := hbd (δ / 2) (abs_of_pos (by positivity))
  have h2 := hbd (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Refutation of Theorem 4.6 (`\label{theorem:global:conv:subg}`, `L881–888`,
Appendix F.3 `L3633–3652`) for partial blocks `2 ≤ k < n`**: on $\mathrm{St}(3, 1)$ with $k = 2$,
$X_0 = [(10^{10}-1)/(10^{10}+1),\, 2\cdot 10^5/(10^{10}+1),\, 0]^\top$, $f = 0$ ($L_f = 1$,
$Q = 0$), $\ell_1$ penalty $h'(z) = |z_0|$ ($C_F = 3$), $\theta = 1$, $\varepsilon = 1/2$, and
$T = 1$, all hypotheses and the threshold $T \ge \gamma\phi\tilde{c}/\varepsilon$ hold, yet for
every valid minimizer selection `stepV`, the expected squared Riemannian subdifferential distance at
$t + 1 = 1$ strictly exceeds $\varepsilon = 1/2$. -/
theorem counterexample_theorem_global_conv_subg :
    let X₀ : Matrix (Fin 3) (Fin 1) ℝ :=
      !![(10 ^ 10 - 1 : ℝ) / (10 ^ 10 + 1); (2 * 10 ^ 5 : ℝ) / (10 ^ 10 + 1); 0]
    let f : Matrix (Fin 3) (Fin 1) ℝ → ℝ := fun _ ↦ 0
    let gradf : Matrix (Fin 3) (Fin 1) ℝ → Matrix (Fin 3) (Fin 1) ℝ := fun _ ↦ 0
    let hRow : (Fin 1 → ℝ) → EReal := l1RowPenalty 1
    SmoothBlockMajorization f gradf 0 1 ∧
    X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) ∧
    (∀ Y : Matrix (Fin 3) (Fin 1) ℝ,
      ∀ G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) Y, ‖G‖ ≤ 3) ∧
    (∀ Y ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1),
      (1 : ℝ) ≤ (compositeObj f hRow Y).toReal) ∧
    (∀ B ∈ allKBlocks 3 2, (exactBlockMinSet (gradf X₀) hRow X₀ B.toEmbedding 0 1).Nonempty) ∧
    (gammaConst 3 2) ^ 2 * (72 * (3 ^ 2 + 1 ^ 2 + 1 ^ 2)) *
        (2 * ((compositeObj f hRow X₀).toReal - 1) / 1) / (1 / 2) ≤ (1 : ℝ) ∧
    (∀ (stepV : Matrix (Fin 3) (Fin 1) ℝ → Fin 2 ↪o Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ Y ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1), ∀ B ∈ allKBlocks 3 2,
        stepV Y B ∈ exactBlockMinSet (gradf Y) hRow Y B.toEmbedding 0 1) →
      ∀ t < 1, (1 / 2 : ℝ) < (Fintype.card (Fin 1 → ↥(allKBlocks 3 2)) : ℝ)⁻¹ *
        ∑ ω : Fin 1 → ↥(allKBlocks 3 2),
          Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ)
            (riemSubdiff (compositeObj f hRow) (obcdPath X₀ stepV ω (t + 1))) ^ 2) ∧
    (¬ ∃ (stepV : Matrix (Fin 3) (Fin 1) ℝ → Fin 2 ↪o Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ Y ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1), ∀ B ∈ allKBlocks 3 2,
        stepV Y B ∈ exactBlockMinSet (gradf Y) hRow Y B.toEmbedding 0 1) ∧
      ∃ t < 1, (Fintype.card (Fin 1 → ↥(allKBlocks 3 2)) : ℝ)⁻¹ *
        ∑ ω : Fin 1 → ↥(allKBlocks 3 2),
          Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ)
            (riemSubdiff (compositeObj f hRow) (obcdPath X₀ stepV ω (t + 1))) ^ 2 ≤ 1 / 2) := by
  intro X₀ f gradf hRow
  have hf : SmoothBlockMajorization f gradf 0 1 :=
    { contDiff := contDiff_const, continuous_gradf := continuous_const
      hasFDerivAt := fun X ↦ by
        have h0 : Matrix.frobeniusInnerCLM (0 : Matrix (Fin 3) (Fin 1) ℝ) = 0 := by ext Δ; simp
        rw [h0]; exact hasFDerivAt_const (0 : ℝ) X
      symm := Matrix.isSymm_zero, posSemidef := Matrix.PosSemidef.zero, Lf_pos := one_pos
      spectralNorm_le := by simp
      block_majorize := fun _ _ _ _ ↦ by simp [f, gradf, weightedNormSq_def] }
  have hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [X₀, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hCF : ∀ Y : Matrix (Fin 3) (Fin 1) ℝ,
      ∀ G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) Y, ‖G‖ ≤ 3 := by
    intro Y G hG
    have hG' : G ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) Y := by
      have := (mem_innerLimitingSubdiff_compositeObj_iff hf hRow Y G).mp hG
      simpa [gradf] using this
    have hentry := l1RowPenalty_subgrad_entry_bound_kl Y G hG'
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq, Fin.sum_univ_three, Fin.sum_univ_one]
    have hsq : ∀ i : Fin 3, (G i 0) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := fun i ↦ by
      rw [← sq_abs (G i 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hentry i) 2
    linarith [hsq 0, hsq 1, hsq 2]
  have hlow : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1),
      (1 : ℝ) ≤ (compositeObj f hRow Y).toReal := by
    intro Y hY
    have hYtY := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hY)
    have hsum1 : (Y 0 0) ^ 2 + (Y 1 0) ^ 2 + (Y 2 0) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congr_fun (congr_fun hYtY 0) 0
    have hge1 : 1 ≤ |Y 0 0| + |Y 1 0| + |Y 2 0| := by
      have hsub : ∀ a : ℝ, |a| ≤ 1 → a ^ 2 ≤ |a| := fun a ha ↦ by
        rw [← sq_abs a]; nlinarith [abs_nonneg a]
      have ha0 : |Y 0 0| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
        rw [sq_abs]; linarith [sq_nonneg (Y 1 0), sq_nonneg (Y 2 0)])
      have ha1 : |Y 1 0| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
        rw [sq_abs]; linarith [sq_nonneg (Y 0 0), sq_nonneg (Y 2 0)])
      have ha2 : |Y 2 0| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
        rw [sq_abs]; linarith [sq_nonneg (Y 0 0), sq_nonneg (Y 1 0)])
      have hsum_le := add_le_add (add_le_add (hsub _ ha0) (hsub _ ha1)) (hsub _ ha2)
      linarith
    rw [compositeObj_def, rowSepPenalty_l1RowPenalty_eq, ← EReal.coe_add, EReal.toReal_coe]
    simpa [f, Fin.sum_univ_three] using hge1
  have hreal_exact : ∀ (B : Fin 2 ↪ Fin 3) (V : Matrix (Fin 2) (Fin 2) ℝ),
      obcdExactERealObj (gradf X₀) hRow X₀ B 0 1 V =
        ((|(V * ((blockIndMat B)ᵀ * X₀)) 0 0| + |(V * ((blockIndMat B)ᵀ * X₀)) 1 0| +
          (1 / 2 : ℝ) * ‖V - 1‖ ^ 2 : ℝ) : EReal) := fun B V ↦ by
    rw [obcdExactERealObj_def, rowSepPenalty_l1RowPenalty_eq]
    simp only [gradf, Matrix.zero_mul, Matrix.mul_zero, inner_zero_right, add_zero, zero_add,
      one_smul, weightedNormSq_one, one_mul, Fin.sum_univ_two, Fin.sum_univ_one, ← EReal.coe_add]
  have hmin_ne : ∀ B ∈ allKBlocks 3 2,
      (exactBlockMinSet (gradf X₀) hRow X₀ B.toEmbedding 0 1).Nonempty := fun B _ ↦ by
    let g : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun V ↦
      |(V * ((blockIndMat B.toEmbedding)ᵀ * X₀)) 0 0| +
        |(V * ((blockIndMat B.toEmbedding)ᵀ * X₀)) 1 0| + (1 / 2 : ℝ) * ‖V - 1‖ ^ 2
    have hg_cont : Continuous g :=
      (((Continuous.matrix_elem (continuous_id.matrix_mul continuous_const) 0 0).abs).add
        ((Continuous.matrix_elem (continuous_id.matrix_mul continuous_const) 1 0).abs)).add
        (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2))
    obtain ⟨V₀, hV₀_st, hV₀_min⟩ :=
      (Matrix.isCompact_stiefelMatrixSet (Fin 2) (Fin 2)).exists_isMinOn
        ⟨1, Matrix.isOrthonormalCols_one⟩ hg_cont.continuousOn
    refine ⟨V₀, mem_exactBlockMinSet_iff.mpr ⟨hV₀_st, fun V hV ↦ ?_⟩⟩
    change obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding 0 1 V₀ ≤
      obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding 0 1 V
    rw [hreal_exact, hreal_exact, EReal.coe_le_coe_iff]; exact hV₀_min hV
  have hFX₀ : (compositeObj f hRow X₀).toReal =
      (10 ^ 10 - 1 + 2 * 10 ^ 5 : ℝ) / (10 ^ 10 + 1) := by
    rw [compositeObj_def, rowSepPenalty_l1RowPenalty_eq, ← EReal.coe_add, EReal.toReal_coe]
    simp [f, X₀, Fin.sum_univ_three]
    norm_num
  have hgamma_sq : (gammaConst 3 2) ^ 2 = 3 := by
    rw [gammaConst_def, Real.sq_sqrt (by positivity)]
    rw [show (Nat.choose 3 2 : ℝ) = 3 by exact_mod_cast (by decide : Nat.choose 3 2 = 3),
      show (Nat.choose (3 - 2) (2 - 2) : ℝ) = 1 by exact_mod_cast (by decide : Nat.choose 1 0 = 1),
      div_one]
  have hT_thresh : (gammaConst 3 2) ^ 2 * (72 * (3 ^ 2 + 1 ^ 2 + 1 ^ 2)) *
      (2 * ((compositeObj f hRow X₀).toReal - 1) / 1) / (1 / 2) ≤ (1 : ℝ) := by
    rw [hgamma_sq, hFX₀]
    norm_num
  refine ⟨hf, hX₀, hCF, hlow, hmin_ne, hT_thresh, ?_⟩
  suffices h_forall : ∀ (stepV :
      Matrix (Fin 3) (Fin 1) ℝ → Fin 2 ↪o Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ Y ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1), ∀ B ∈ allKBlocks 3 2,
        stepV Y B ∈ exactBlockMinSet (gradf Y) hRow Y B.toEmbedding 0 1) →
      ∀ t < 1, (1 / 2 : ℝ) < (Fintype.card (Fin 1 → ↥(allKBlocks 3 2)) : ℝ)⁻¹ *
        ∑ ω : Fin 1 → ↥(allKBlocks 3 2),
          Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ)
            (riemSubdiff (compositeObj f hRow) (obcdPath X₀ stepV ω (t + 1))) ^ 2 from
    ⟨h_forall, fun ⟨stepV, hstepV, t, ht, hle⟩ ↦ not_lt_of_ge hle (h_forall stepV hstepV t ht)⟩
  intro stepV hstepV t ht
  obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
  let b01 := block32KL 0 1 (by decide)
  let b02 := block32KL 0 2 (by decide)
  let b12 := block32KL 1 2 (by decide)
  have hB_idle : ∀ (B : Fin 2 ↪o Fin 3) (c : ℝ), 0 ≤ c →
      (blockIndMat B.toEmbedding)ᵀ * X₀ = !![c; 0] → stepV X₀ B = 1 := fun B c hc hBX ↦ by
    obtain ⟨hV_st, hV_min⟩ :=
      mem_exactBlockMinSet_iff.mp (hstepV X₀ hX₀ B (mem_allKBlocks 3 2 B))
    have hopt := hV_min Matrix.isOrthonormalCols_one
    change obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding 0 1 (stepV X₀ B) ≤
      obcdExactERealObj (gradf X₀) hRow X₀ B.toEmbedding 0 1 1 at hopt
    rw [hreal_exact, hreal_exact, hBX, Matrix.one_mul, sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero, EReal.coe_le_coe_iff] at hopt
    have hcol : (stepV X₀ B 0 0) ^ 2 + (stepV X₀ B 1 0) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using
        congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hV_st) 0) 0
    have hl1 : c ≤ |(stepV X₀ B * !![c; 0]) 0 0| + |(stepV X₀ B * !![c; 0]) 1 0| := by
      have he0 : (stepV X₀ B * !![c; 0]) 0 0 = stepV X₀ B 0 0 * c := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have he1 : (stepV X₀ B * !![c; 0]) 1 0 = stepV X₀ B 1 0 * c := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [he0, he1, abs_mul, abs_mul, abs_of_nonneg hc, ← add_mul]
      nlinarith [abs_add_abs_ge_one_kl hcol]
    rw [show !![c; (0 : ℝ)] 0 0 = c from rfl, show !![c; (0 : ℝ)] 1 0 = 0 from rfl,
      abs_of_nonneg hc, abs_zero, add_zero] at hopt
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith [sq_nonneg ‖stepV X₀ B - 1‖, norm_nonneg (stepV X₀ B - 1)]))
  have hV₀₂ : stepV X₀ b02 = 1 := hB_idle b02 ((10 ^ 10 - 1 : ℝ) / (10 ^ 10 + 1))
    (by positivity) (by ext i j; fin_cases i <;> fin_cases j <;> simp [b02, X₀])
  have hV₁₂ : stepV X₀ b12 = 1 := hB_idle b12 ((2 * 10 ^ 5 : ℝ) / (10 ^ 10 + 1))
    (by positivity) (by ext i j; fin_cases i <;> fin_cases j <;> simp [b12, X₀])
  have hH1_mem : !![(1 : ℝ); 1; 1] ∈
      VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X₀ := by
    apply VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff
    rw [mem_innerFrechetSubdiff_rowSepPenalty_iff (l1RowPenalty_ne_bot 1)]
    refine fun i ↦ mem_rowInnerFrechetSubdiff_iff.mpr
      (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mpr
        ⟨l1RowPenalty_ne_bot 1 _, l1RowPenalty_ne_top 1 _, fun ε hε ↦ ⟨1, one_pos, fun y _ ↦ ?_⟩⟩)
    have hxi_nn : 0 ≤ X₀ i 0 := by fin_cases i <;> simp [X₀] <;> norm_num
    have hgi : (!![(1 : ℝ); 1; 1] : Matrix (Fin 3) (Fin 1) ℝ) i 0 = 1 := by fin_cases i <;> rfl
    simp only [l1RowPenalty_def, Fin.sum_univ_one, one_mul, EReal.toReal_coe,
      EReal.coe_le_coe_iff, PiLp.inner_apply, PiLp.sub_apply, hgi, abs_of_nonneg hxi_nn,
      RCLike.inner_apply, conj_trivial]
    nlinarith [le_abs_self (y.ofLp 0), norm_nonneg (y - WithLp.toLp 2 (X₀ i))]
  have hriem_ne : (riemSubdiff (compositeObj f hRow) X₀).Nonempty := by
    have hG1 : !![(1 : ℝ); 1; 1] ∈
        VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X₀ := by
      rw [mem_innerLimitingSubdiff_compositeObj_iff hf hRow X₀]
      simpa [gradf] using hH1_mem
    exact ⟨Matrix.stiefelCanonicalGrad X₀ !![(1 : ℝ); 1; 1],
      mem_riemSubdiff_iff.mpr ⟨_, hG1, by rw [Matrix.stiefelCanonicalGrad_def]⟩⟩
  have hinf_X₀ : (9 / 10 : ℝ) ≤
      Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ) (riemSubdiff (compositeObj f hRow) X₀) := by
    rw [Metric.le_infDist hriem_ne]
    intro W hW
    rcases mem_riemSubdiff_iff.mp hW with ⟨G, hG, rfl⟩
    have hG' : G ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X₀ := by
      have := (mem_innerLimitingSubdiff_compositeObj_iff hf hRow X₀ G).mp hG
      simpa [gradf] using this
    rw [innerLimitingSubdiff_rowSepPenalty_eq_frechet (lowerSemicontinuous_l1RowPenalty 1)
      (l1RowPenalty_ne_bot 1) (rowInnerLimitingSubdiff_l1RowPenalty_subset_frechet zero_le_one) X₀,
      mem_innerFrechetSubdiff_rowSepPenalty_iff (l1RowPenalty_ne_bot 1)] at hG'
    have hrow_close : ∀ i : Fin 3, 0 < X₀ i 0 →
        99 / 100 ≤ G i 0 ∧ G i 0 ≤ 101 / 100 := fun i hxi ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp
        (mem_rowInnerFrechetSubdiff_iff.mp (hG' i))).2.2 (1 / 100) (by positivity)
      set r := min (δ / 2) (X₀ i 0 / 2)
      have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
      have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (by linarith)
      have htest : ∀ s : ℝ, |s| = r → X₀ i 0 + G i 0 * s - (1 / 100 : ℝ) * r ≤ X₀ i 0 + s := by
        intro s hs
        let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (X₀ i) + PiLp.single 2 0 s
        have hyn : ‖y - WithLp.toLp 2 (X₀ i)‖ = r := by
          dsimp [y]; rw [add_sub_cancel_left, PiLp.norm_single]; simpa [Real.norm_eq_abs] using hs
        have hstep := hδ y (by linarith); rw [hyn] at hstep
        have hpos_ys : 0 ≤ X₀ i 0 + s := by
          linarith [(abs_le.mp hs.le).1, min_le_right (δ / 2) (X₀ i 0 / 2)]
        simp only [l1RowPenalty_def, Fin.sum_univ_one, one_mul, EReal.toReal_coe,
          EReal.coe_le_coe_iff, y, add_sub_cancel_left, PiLp.inner_apply, PiLp.single_apply,
          ↓reduceIte, abs_of_nonneg hxi.le, PiLp.add_apply, abs_of_nonneg hpos_ys,
          RCLike.inner_apply, conj_trivial] at hstep
        nlinarith
      exact ⟨by nlinarith [htest (-r) (by rw [abs_neg, abs_of_pos hr_pos])],
        by nlinarith [htest r (abs_of_pos hr_pos)]⟩
    obtain ⟨h0_lo, h0_hi⟩ := hrow_close 0 (by simp [X₀]; norm_num)
    obtain ⟨h1_lo, h1_hi⟩ := hrow_close 1 (by simp [X₀]; norm_num)
    have hW10 : (G - X₀ * Gᵀ * X₀) 1 0 =
        G 1 0 - X₀ 1 0 * (G 0 0 * X₀ 0 0 + G 1 0 * X₀ 1 0) := by
      simp only [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, Fin.sum_univ_one]
      simp [X₀]
    have hW10_ge : (9 / 10 : ℝ) ≤ (G - X₀ * Gᵀ * X₀) 1 0 := by
      rw [hW10]
      have hX0_eq : X₀ 0 0 = (10 ^ 10 - 1 : ℝ) / (10 ^ 10 + 1) := rfl
      have hX1_eq : X₀ 1 0 = (2 * 10 ^ 5 : ℝ) / (10 ^ 10 + 1) := rfl
      have hsum_le : G 0 0 * X₀ 0 0 + G 1 0 * X₀ 1 0 ≤ 101 / 100 * (X₀ 0 0 + X₀ 1 0) := by
        have hX0_nn : 0 ≤ X₀ 0 0 := by rw [hX0_eq]; norm_num
        have hX1_nn : 0 ≤ X₀ 1 0 := by rw [hX1_eq]; norm_num
        nlinarith
      have hX1_nn : 0 ≤ X₀ 1 0 := by rw [hX1_eq]; norm_num
      have hprod_le : X₀ 1 0 * (G 0 0 * X₀ 0 0 + G 1 0 * X₀ 1 0) ≤
          X₀ 1 0 * (101 / 100 * (X₀ 0 0 + X₀ 1 0)) :=
        mul_le_mul_of_nonneg_left hsum_le hX1_nn
      have hnum : X₀ 1 0 * (101 / 100 * (X₀ 0 0 + X₀ 1 0)) ≤ 1 / 100 := by
        rw [hX0_eq, hX1_eq]; norm_num
      linarith
    rw [dist_zero_left]
    exact hW10_ge.trans (by
      simpa only [Real.norm_eq_abs] using
        (le_abs_self _).trans (Matrix.norm_apply_le_frobenius_norm (G - X₀ * Gᵀ * X₀) 1 0))
  have hinf_sq_X₀ : (81 / 100 : ℝ) ≤
      Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ) (riemSubdiff (compositeObj f hRow) X₀) ^ 2 := by
    have h9 : (81 / 100 : ℝ) = (9 / 10 : ℝ) ^ 2 := by norm_num
    rw [h9]
    exact pow_le_pow_left₀ (by positivity) hinf_X₀ 2
  let α := ↥(allKBlocks 3 2)
  let e : (Fin 1 → α) ≃ α := Equiv.funUnique (Fin 1) α
  have hcard_eq : (Fintype.card (Fin 1 → ↥(allKBlocks 3 2)) : ℝ) = 3 := by
    rw [Fintype.card_fun, Fintype.card_coe, card_allKBlocks, Fintype.card_fin]
    norm_num
  have heval_sum : (∑ ω : Fin 1 → ↥(allKBlocks 3 2),
      Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ)
        (riemSubdiff (compositeObj f hRow) (obcdPath X₀ stepV ω 1)) ^ 2) =
      ∑ B ∈ allKBlocks 3 2,
        Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ)
          (riemSubdiff (compositeObj f hRow)
            (blockUpdate X₀ B.toEmbedding (stepV X₀ B))) ^ 2 := by
    have heq_path : ∀ ω : Fin 1 → ↥(allKBlocks 3 2),
        obcdPath X₀ stepV ω 1 = blockUpdate X₀ (e ω).1.toEmbedding (stepV X₀ (e ω).1) := by
      intro ω
      have hs := obcdPath_succ_of_lt X₀ stepV ω (t := 0) zero_lt_one
      rwa [obcdPath_zero] at hs
    simp_rw [heq_path]
    rw [Fintype.sum_equiv e _ (fun b ↦ Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ)
        (riemSubdiff (compositeObj f hRow)
          (blockUpdate X₀ b.1.toEmbedding (stepV X₀ b.1))) ^ 2) (fun _ ↦ rfl)]
    exact Finset.sum_coe_sort (allKBlocks 3 2) fun B ↦
      Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ)
        (riemSubdiff (compositeObj f hRow)
          (blockUpdate X₀ B.toEmbedding (stepV X₀ B))) ^ 2
  have hgt : (1 / 2 : ℝ) < (Fintype.card (Fin 1 → ↥(allKBlocks 3 2)) : ℝ)⁻¹ *
      ∑ ω : Fin 1 → ↥(allKBlocks 3 2),
        Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ)
          (riemSubdiff (compositeObj f hRow) (obcdPath X₀ stepV ω (0 + 1))) ^ 2 := by
    rw [zero_add, hcard_eq, heval_sum, sum_allKBlocks_three_two_kl]
    have h01_nn : 0 ≤ Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ)
        (riemSubdiff (compositeObj f hRow) (blockUpdate X₀ b01.toEmbedding (stepV X₀ b01))) ^ 2 :=
      sq_nonneg _
    have h02_ge : (81 / 100 : ℝ) ≤ Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ)
        (riemSubdiff (compositeObj f hRow)
          (blockUpdate X₀ b02.toEmbedding (stepV X₀ b02))) ^ 2 := by
      simpa [b02, hV₀₂, blockUpdate_one] using hinf_sq_X₀
    have h12_ge : (81 / 100 : ℝ) ≤ Metric.infDist (0 : Matrix (Fin 3) (Fin 1) ℝ)
        (riemSubdiff (compositeObj f hRow)
          (blockUpdate X₀ b12.toEmbedding (stepV X₀ b12))) ^ 2 := by
      simpa [b12, hV₁₂, blockUpdate_one] using hinf_sq_X₀
    change (1 / 2 : ℝ) < (3 : ℝ)⁻¹ * _
    linarith
  exact hgt

end SubgradientBridgeCounterexample

/-! ### 2. Generalized Lipschitz Subproblem KKT Condition -/

section SubproblemKKT

private lemma real_inner_eq_trace_transpose_mul_kl {m p : ℕ} (A B : Matrix (Fin m) (Fin p) ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma coe_finset_sum_ereal_kl {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma locallyLipschitz_rowSepReal_kl {m r : ℕ} {hReal : (Fin r → ℝ) → ℝ}
    (hLip : LocallyLipschitz hReal) :
    LocallyLipschitz (fun Z : Matrix (Fin m) (Fin r) ℝ ↦ ∑ i : Fin m, hReal (Z i)) := by
  have hrow : ∀ i : Fin m, LocallyLipschitz (fun Z : Matrix (Fin m) (Fin r) ℝ ↦ hReal (Z i)) := by
    intro i
    refine hLip.comp (LipschitzWith.of_dist_le_mul (K := 1) fun A B ↦ ?_).locallyLipschitz
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
    rw [sq_abs, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq]
    have h1 : ((A - B) i j) ^ 2 ≤ ∑ l : Fin r, ((A - B) i l) ^ 2 :=
      Finset.single_le_sum (fun l _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact h1.trans (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _)
      (Finset.mem_univ i))
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using (LocallyLipschitz.const (0 : ℝ))
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hrow a).add ih

private lemma innerLimitingSubdiff_const_mul_infDist_subset_normalCone_at {k : ℕ} {C : ℝ}
    (hC : 0 ≤ C) {Vbar : Matrix (Fin k) (Fin k) ℝ}
    (hVbar : Vbar ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    VariationalAnalysis.innerLimitingSubdiff
      (fun V : Matrix (Fin k) (Fin k) ℝ ↦
        ((C * Metric.infDist V (Matrix.stiefelMatrixSet (Fin k) (Fin k)) : ℝ) : EReal)) Vbar ⊆
      VariationalAnalysis.innerLimitingNormalCone
        (Matrix.stiefelMatrixSet (Fin k) (Fin k)) Vbar := by
  let e := euclMatLIE k k
  set Ω := Matrix.stiefelMatrixSet (Fin k) (Fin k)
  set S : Set (EuclideanSpace ℝ (Fin k × Fin k)) := e ⁻¹' Ω
  have hS_closed : IsClosed S :=
    (Matrix.isClosed_stiefelMatrixSet (Fin k) (Fin k)).preimage e.continuous
  have hVS : e.symm Vbar ∈ S := by
    change e (e.symm Vbar) ∈ Ω; rw [e.apply_symm_apply]; exact hVbar
  intro G₂ hG₂
  rw [innerLimitingSubdiff_comp_euclMatLIE_iff] at hG₂
  rw [innerLimitingNormalCone_comp_euclMatLIE_iff]
  have him : e '' S = Ω := e.toEquiv.image_preimage Ω
  have hcomp : ((fun V : Matrix (Fin k) (Fin k) ℝ ↦ ((C * Metric.infDist V Ω : ℝ) : EReal)) ∘
      e) = fun u ↦ ((C * Metric.infDist u S : ℝ) : EReal) := by
    funext u; dsimp only [Function.comp_apply]; rw [← him, Metric.infDist_image e.isometry]
  rw [hcomp, VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hG₂
  rcases hG₂ with ⟨_, _, Vseq, dseq, hd_fre, hV_tend, _, hd_tend⟩
  choose Useq hU_mem hVU_dist hVU_norm using fun m : ℕ ↦
    VariationalAnalysis.exists_mem_innerFrechetNormalCone_of_isClosed hS_closed ⟨e.symm Vbar, hVS⟩
      (Vseq m)
  have hU_tend : Tendsto Useq atTop (𝓝 (e.symm Vbar)) := by
    rw [tendsto_iff_dist_tendsto_zero] at hV_tend ⊢
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) (by simpa using hV_tend.const_mul 2)
    have hinf : Metric.infDist (Vseq m) S ≤ dist (Vseq m) (e.symm Vbar) :=
      Metric.infDist_le_dist_of_mem hVS
    have htri := dist_triangle (Useq m) (Vseq m) (e.symm Vbar)
    rw [dist_comm (Useq m) (Vseq m), dist_eq_norm (Vseq m) (Useq m), hVU_dist m] at htri
    linarith
  have hd_norm : ∀ m : ℕ, dseq m ∈ VariationalAnalysis.innerFrechetNormalCone S (Useq m) := by
    intro m
    by_cases hEq : Vseq m = Useq m
    · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨hU_mem m, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ :=
        (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp (hd_fre m)).2.2 ε hε
      refine ⟨δ, hδ, fun Y hY hYU ↦ ?_⟩
      have hstep := hball Y (hEq.symm ▸ hYU)
      rw [hEq, Metric.infDist_zero_of_mem (hU_mem m), Metric.infDist_zero_of_mem hY, mul_zero,
        EReal.toReal_coe, EReal.coe_le_coe_iff] at hstep
      linarith
    · set w := Vseq m - Useq m
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
      let g₀ : EuclideanSpace ℝ (Fin k × Fin k) := (C / ‖w‖) • w
      have hd_eq : dseq m = g₀ := by
        by_contra hne
        set v := dseq m - g₀
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        obtain ⟨δ, hδ, hball⟩ := (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp
          (hd_fre m)).2.2 (‖v‖ / 4) (by positivity)
        set t : ℝ := min (min (δ / (2 * ‖v‖)) (‖w‖ / (2 * ‖v‖))) (‖w‖ / (4 * (C + 1)))
        have ht_pos : 0 < t := by positivity
        let Δ := t • v
        have hΔ_norm : ‖Δ‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hΔ_δ : ‖(Vseq m + Δ) - Vseq m‖ < δ := by
          have ht_δ : t * (2 * ‖v‖) ≤ δ :=
            (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_left _ _))
          rw [add_sub_cancel_left, hΔ_norm]
          linarith [ht_δ, mul_pos ht_pos hv_pos]
        have hlow := hball (Vseq m + Δ) hΔ_δ
        rw [add_sub_cancel_left, ← hVU_dist m, EReal.toReal_coe, EReal.coe_le_coe_iff] at hlow
        have hΔ_w : ‖Δ‖ ≤ ‖w‖ / 2 := by
          have ht_w : t * (2 * ‖v‖) ≤ ‖w‖ :=
            (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_right _ _))
          linarith
        have hupper_w : ‖w + Δ‖ ≤ ‖w‖ + ⟪w, Δ⟫_ℝ / ‖w‖ + ‖Δ‖ ^ 2 / (2 * ‖w‖) := by
          set b := ⟪w, Δ⟫_ℝ / ‖w‖ + ‖Δ‖ ^ 2 / (2 * ‖w‖)
          have hb_ge : -‖Δ‖ ≤ ⟪w, Δ⟫_ℝ / ‖w‖ := by
            rw [le_div_iff₀ hw_pos]; linarith [(abs_le.mp (abs_real_inner_le_norm w Δ)).1]
          have hpos_rhs : 0 ≤ ‖w‖ + b := by
            dsimp [b]; linarith [show 0 ≤ ‖Δ‖ ^ 2 / (2 * ‖w‖) by positivity]
          have hle_b : ‖w + Δ‖ ≤ ‖w‖ + b := (sq_le_sq₀ (norm_nonneg _) hpos_rhs).mp <| by
            have hid : (‖w‖ + b) ^ 2 = ‖w + Δ‖ ^ 2 + b ^ 2 := by
              rw [norm_add_sq_real]; dsimp [b]; field_simp [hw_pos.ne']; ring
            linarith [sq_nonneg b]
          dsimp only [b] at hle_b; linarith
        have hinf_up : C * Metric.infDist (Vseq m + Δ) S ≤
            C * ‖w‖ + ⟪g₀, Δ⟫_ℝ + (C / (2 * ‖w‖)) * ‖Δ‖ ^ 2 := by
          have h1 : Metric.infDist (Vseq m + Δ) S ≤ ‖w + Δ‖ := by
            have hd := Metric.infDist_le_dist_of_mem (hU_mem m) (x := Vseq m + Δ)
            rwa [dist_eq_norm, show Vseq m + Δ - Useq m = w + Δ by dsimp [w]; abel] at hd
          have h2 := mul_le_mul_of_nonneg_left (h1.trans hupper_w) hC
          have hg₀Δ : ⟪g₀, Δ⟫_ℝ = C * (⟪w, Δ⟫_ℝ / ‖w‖) := by
            dsimp [g₀]; rw [real_inner_smul_left]; ring
          linarith [show C * (‖w‖ + ⟪w, Δ⟫_ℝ / ‖w‖ + ‖Δ‖ ^ 2 / (2 * ‖w‖)) =
            C * ‖w‖ + C * (⟪w, Δ⟫_ℝ / ‖w‖) + (C / (2 * ‖w‖)) * ‖Δ‖ ^ 2 by ring]
        have hdiff_in : ⟪dseq m, Δ⟫_ℝ - ⟪g₀, Δ⟫_ℝ = t * ‖v‖ ^ 2 := by
          rw [← inner_sub_left]; change ⟪v, t • v⟫_ℝ = t * ‖v‖ ^ 2
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        have ht_small : (C / (2 * ‖w‖)) * t ≤ 1 / 4 := by
          have h1 : t * (4 * (C + 1)) ≤ ‖w‖ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        have hquad_small : (C / (2 * ‖w‖)) * ‖Δ‖ ^ 2 ≤ (1 / 4 : ℝ) * (t * ‖v‖ ^ 2) := by
          rw [hΔ_norm, show (C / (2 * ‖w‖)) * (t * ‖v‖) ^ 2 =
            ((C / (2 * ‖w‖)) * t) * (t * ‖v‖ ^ 2) by ring]
          exact mul_le_mul_of_nonneg_right ht_small (by positivity)
        have hlin_err : (‖v‖ / 4) * ‖Δ‖ = (1 / 4 : ℝ) * (t * ‖v‖ ^ 2) := by rw [hΔ_norm]; ring
        have hpos_tv : 0 < t * ‖v‖ ^ 2 := by positivity
        linarith
      rw [hd_eq]
      exact VariationalAnalysis.smul_mem_innerFrechetNormalCone (div_nonneg hC hw_pos.le)
        (hVU_norm m)
  exact VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.mpr
    ⟨Useq, dseq, hU_mem, hU_tend, hd_tend, hd_norm⟩

private lemma isCriticalPoint_of_isMinOn_locallyLipschitz_at {k : ℕ}
    {Jreal : Matrix (Fin k) (Fin k) ℝ → ℝ} (hLip : LocallyLipschitz Jreal)
    {Vbar : Matrix (Fin k) (Fin k) ℝ} (hVbar : Vbar ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k))
    (hmin : IsMinOn (fun V ↦ (Jreal V : EReal)) (Matrix.stiefelMatrixSet (Fin k) (Fin k)) Vbar) :
    IsCriticalPoint (fun V ↦ (Jreal V : EReal)) Vbar := by
  let e := euclMatLIE k k
  set Ω := Matrix.stiefelMatrixSet (Fin k) (Fin k)
  set S : Set (EuclideanSpace ℝ (Fin k × Fin k)) := e ⁻¹' Ω
  have hVS : e.symm Vbar ∈ S := by
    change e (e.symm Vbar) ∈ Ω; rw [e.apply_symm_apply]; exact hVbar
  have hS_closed : IsClosed S :=
    (Matrix.isClosed_stiefelMatrixSet (Fin k) (Fin k)).preimage e.continuous
  have hLipE : LocallyLipschitz (Jreal ∘ e) := hLip.comp e.lipschitzWith.locallyLipschitz
  obtain ⟨Kf, r₀, hr₀, hLipBall⟩ :=
    (hLipE.locallyLipschitzAt (e.symm Vbar)).exists_ball_lipschitzOnWith
  let dΩ : Matrix (Fin k) (Fin k) ℝ → ℝ := fun V ↦ (Kf : ℝ) * Metric.infDist V Ω
  have hloc_min : IsLocalMin (fun u ↦ ((Jreal (e u) + dΩ (e u) : ℝ) : EReal)) (e.symm Vbar) := by
    filter_upwards [Metric.ball_mem_nhds (e.symm Vbar) (show 0 < r₀ / 3 by positivity)] with u hu
    obtain ⟨uU, huU_mem, hVU, _⟩ :=
      VariationalAnalysis.exists_mem_innerFrechetNormalCone_of_isClosed
        hS_closed ⟨e.symm Vbar, hVS⟩ u
    have hu_norm : ‖u - e.symm Vbar‖ < r₀ / 3 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu
    have hVU_le : ‖u - uU‖ ≤ ‖u - e.symm Vbar‖ := by
      rw [hVU]; simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hVS (x := u)
    have huU_ball : uU ∈ Metric.ball (e.symm Vbar) r₀ := by
      have htri : ‖uU - e.symm Vbar‖ ≤ ‖u - uU‖ + ‖u - e.symm Vbar‖ := by
        simpa [norm_sub_rev uU u] using norm_sub_le_norm_sub_add_norm_sub uU u (e.symm Vbar)
      exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)
    have hu_ball : u ∈ Metric.ball (e.symm Vbar) r₀ :=
      Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)
    have hlip_UV := hLipBall.dist_le_mul uU huU_ball u hu_ball
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev uU u, hVU] at hlip_UV
    dsimp only [Function.comp_apply] at hlip_UV
    have hmin_U : Jreal Vbar ≤ Jreal (e uU) :=
      EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin (e uU) huU_mem)
    have him : e '' S = Ω := e.toEquiv.image_preimage Ω
    have hinf_eq : Metric.infDist (e u) Ω = Metric.infDist u S := by
      rw [← him, Metric.infDist_image e.isometry]
    change ((Jreal (e (e.symm Vbar)) + dΩ (e (e.symm Vbar)) : ℝ) : EReal) ≤
      ((Jreal (e u) + dΩ (e u) : ℝ) : EReal)
    rw [e.apply_symm_apply, EReal.coe_le_coe_iff]
    simp only [dΩ, Metric.infDist_zero_of_mem hVbar, mul_zero, add_zero, hinf_eq]
    linarith [(abs_le.mp hlip_UV).2]
  have h0_lim : (0 : EuclideanSpace ℝ (Fin k × Fin k)) ∈
      VariationalAnalysis.innerLimitingSubdiff
        (fun u ↦ ((Jreal (e u) + dΩ (e u) : ℝ) : EReal)) (e.symm Vbar) := by
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
    exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hloc_min
  have hLipJ_at : VariationalAnalysis.IsLocallyLipschitzAt (Jreal ∘ e) (e.symm Vbar) :=
    VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.mp (hLipE.locallyLipschitzAt _)
  have hLipD : LocallyLipschitz dΩ := by
    refine (LipschitzWith.of_dist_le_mul (K := Kf) fun A B ↦ ?_).locallyLipschitz
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg Kf.coe_nonneg]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt Ω).dist_le_mul A B)
      Kf.coe_nonneg
  have hLipD_at : VariationalAnalysis.IsLocallyLipschitzAt (dΩ ∘ e) (e.symm Vbar) :=
    VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.mp
      ((hLipD.comp e.lipschitzWith.locallyLipschitz).locallyLipschitzAt _)
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum0⟩ := Set.mem_add.mp
    (VariationalAnalysis.innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt
      hLipJ_at hLipD_at h0_lim)
  have hG₁ : e u₁ ∈ VariationalAnalysis.innerLimitingSubdiff (fun V ↦ (Jreal V : EReal)) Vbar :=
    (innerLimitingSubdiff_comp_euclMatLIE_iff (fun V ↦ (Jreal V : EReal)) Vbar (e u₁)).mpr
      (by rwa [e.symm_apply_apply])
  have hG₂ : e u₂ ∈ VariationalAnalysis.innerLimitingSubdiff (fun V ↦ (dΩ V : EReal)) Vbar :=
    (innerLimitingSubdiff_comp_euclMatLIE_iff (fun V ↦ (dΩ V : EReal)) Vbar (e u₂)).mpr
      (by rwa [e.symm_apply_apply])
  have hG₂_norm :=
    innerLimitingSubdiff_const_mul_infDist_subset_normalCone_at Kf.coe_nonneg hVbar hG₂
  have hsum : e u₁ + e u₂ = 0 := by rw [← map_add, hsum0, map_zero]
  exact (isCriticalPoint_iff_mem_innerLimitingSubdiff_add_normal _ hVbar).mpr
    ⟨e u₁, hG₁, e u₂, hG₂_norm, hsum⟩

private lemma hasFDerivAt_half_weightedNormSq_sub_one_at {k : ℕ}
    {A : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} (hA : A.IsSymm)
    (Vbar : Matrix (Fin k) (Fin k) ℝ) :
    HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
        (1 / 2 : ℝ) * weightedNormSq A (euclMatLIE k k u - 1))
      (innerSL ℝ ((euclMatLIE k k).symm (vecMat (A *ᵥ (Vbar - 1).vec))))
      ((euclMatLIE k k).symm Vbar) := by
  let e := euclMatLIE k k
  let L₁ : EuclideanSpace ℝ (Fin k × Fin k) →L[ℝ] (Fin k × Fin k → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ (e u).vec
        map_add' := fun _ _ ↦ funext fun ⟨_, _⟩ ↦ rfl
        map_smul' := fun _ _ ↦ funext fun ⟨_, _⟩ ↦ rfl }
  let L₂ : EuclideanSpace ℝ (Fin k × Fin k) →L[ℝ] (Fin k × Fin k → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ A *ᵥ (e u).vec
        map_add' := fun a b ↦ by
          have ha : (e (a + b)).vec = (e a).vec + (e b).vec := funext fun ⟨_, _⟩ ↦ rfl
          rw [ha, Matrix.mulVec_add]
        map_smul' := fun c a ↦ by
          have hs : (e (c • a)).vec = c • (e a).vec := funext fun ⟨_, _⟩ ↦ rfl
          rw [hs, Matrix.mulVec_smul]; rfl }
  have hfn : (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
      (1 / 2 : ℝ) * weightedNormSq A (e u - 1)) =
      fun u ↦ (1 / 2 : ℝ) * ∑ p : Fin k × Fin k,
        L₁ (u - e.symm 1) p * L₂ (u - e.symm 1) p := by
    ext u
    have hsub : e u - 1 = e (u - e.symm 1) := by ext a b; rfl
    rw [weightedNormSq_def, dotProduct, hsub]; rfl
  rw [hfn]
  have hu : ∀ p : Fin k × Fin k,
      HasFDerivAt (fun u ↦ L₁ (u - e.symm 1) p)
        ((ContinuousLinearMap.proj p).comp L₁) (e.symm Vbar) := fun p ↦
    (((ContinuousLinearMap.proj (R := ℝ) p).comp L₁).hasFDerivAt.comp _
      ((hasFDerivAt_id _).sub_const _)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hv : ∀ p : Fin k × Fin k,
      HasFDerivAt (fun u ↦ L₂ (u - e.symm 1) p)
        ((ContinuousLinearMap.proj p).comp L₂) (e.symm Vbar) := fun p ↦
    (((ContinuousLinearMap.proj (R := ℝ) p).comp L₂).hasFDerivAt.comp _
      ((hasFDerivAt_id _).sub_const _)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hsum := (HasFDerivAt.fun_sum fun p (_ : p ∈ (Finset.univ : Finset (Fin k × Fin k))) ↦
    (hu p).mul (hv p)).const_mul (1 / 2 : ℝ)
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  have hsub_V : e (e.symm Vbar - e.symm 1) = Vbar - 1 := by ext a b; rfl
  have hL1_V : L₁ (e.symm Vbar - e.symm 1) = (Vbar - 1).vec := by
    ext ⟨j, i⟩; change (e (e.symm Vbar - e.symm 1)) i j = (Vbar - 1) i j; rw [hsub_V]
  have hL2_V : L₂ (e.symm Vbar - e.symm 1) = A *ᵥ (Vbar - 1).vec := by
    change A *ᵥ (e (e.symm Vbar - e.symm 1)).vec = A *ᵥ (Vbar - 1).vec; rw [hsub_V]
  have hsym_dot : dotProduct (Vbar - 1).vec (A *ᵥ (e δ).vec) =
      dotProduct (e δ).vec (A *ᵥ (Vbar - 1).vec) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hA.eq]
  simp only [smul_apply, smul_eq_mul, sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hL1_V, hL2_V]
  have hsplit : ∑ p : Fin k × Fin k,
      ((Vbar - 1).vec p * L₂ δ p + (A *ᵥ (Vbar - 1).vec) p * L₁ δ p) =
      dotProduct (Vbar - 1).vec (A *ᵥ (e δ).vec) + dotProduct (e δ).vec (A *ᵥ (Vbar - 1).vec) := by
    rw [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [hsplit, hsym_dot, innerSL_apply_apply, ← euclMatLIE_inner_eq,
    (euclMatLIE k k).apply_symm_apply, real_inner_comm, ← dotProduct_vec_eq_inner, vec_vecMat]
  change (1 / 2 : ℝ) * (dotProduct (e δ).vec (A *ᵥ (Vbar - 1).vec) +
    dotProduct (e δ).vec (A *ᵥ (Vbar - 1).vec)) = dotProduct (e δ).vec (A *ᵥ (Vbar - 1).vec)
  ring

private lemma hasStrictFDerivAt_blockUpdate_eucl_at {n r k : ℕ}
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (u₀ : EuclideanSpace ℝ (Fin k × Fin k)) :
    HasStrictFDerivAt
      (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
        (euclMatLIE n r).symm (blockUpdate X B (euclMatLIE k k u)))
      (blockUpdateLin X B) u₀ := by
  have heq : (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
      (euclMatLIE n r).symm (blockUpdate X B (euclMatLIE k k u))) =
      fun u ↦ (euclMatLIE n r).symm X + blockUpdateLin X B (u - (euclMatLIE k k).symm 1) := by
    have hsub : ∀ u : EuclideanSpace ℝ (Fin k × Fin k),
        euclMatLIE k k (u - (euclMatLIE k k).symm 1) = euclMatLIE k k u - 1 := fun u ↦ by
      ext a b; rfl
    ext u ⟨i, j⟩
    simp only [blockUpdate_def, blockUpdateLin_apply, PiLp.add_apply, euclMatLIE_symm_apply,
      Matrix.add_apply, Matrix.mul_assoc, hsub u]
  rw [heq]
  have hid := (blockUpdateLin X B).hasStrictFDerivAt.comp u₀
    ((hasStrictFDerivAt_id u₀).sub
      (hasStrictFDerivAt_const ((euclMatLIE k k).symm 1) u₀))
  have hzero :
      HasStrictFDerivAt (fun _ : EuclideanSpace ℝ (Fin k × Fin k) ↦ (euclMatLIE n r).symm X)
        (0 : EuclideanSpace ℝ (Fin k × Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin r)) u₀ :=
    hasStrictFDerivAt_const _ _
  refine (hzero.add hid).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp

/-- Generalized Lipschitz subproblem KKT condition
(`iclr2026_conference.tex`, Appendix F.2 `L3380–3383`,
`arXiv:2304.03641v4`): if `hReal` is locally
Lipschitz, `Q` is symmetric, and $\bar{V} \in \mathrm{St}(k, k)$ minimizes
`obcdExactERealObj (gradf X) (fun z ↦ (hReal z : EReal)) X B Q θ` over $\mathrm{St}(k, k)$,
then there exists $H^+ \in \partial h(\mathrm{blockUpdate}\,X\,B\,\bar{V})$ satisfying the block
KKT equation $\widetilde{G} - \bar{V} \widetilde{G}^\top \bar{V} = 0$. -/
theorem exists_kkt_of_mem_exactBlockMinSet_of_locallyLipschitz {n r k : ℕ}
    (gradfX : Matrix (Fin n) (Fin r) ℝ)
    {hReal : (Fin r → ℝ) → ℝ} (hLip : LocallyLipschitz hReal)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} (hQ : Q.IsSymm) (θ : ℝ)
    {Vbar : Matrix (Fin k) (Fin k) ℝ}
    (hVbar : Vbar ∈ exactBlockMinSet gradfX (fun z ↦ (hReal z : EReal)) X B Q θ) :
    ∃ Hnext ∈ VariationalAnalysis.innerLimitingSubdiff
        (rowSepPenalty (fun z ↦ (hReal z : EReal))) (blockUpdate X B Vbar),
      let Gtilde := vecMat ((Q + θ • 1) *ᵥ (Vbar - 1).vec) +
        (blockIndMat B)ᵀ * ((gradfX + Hnext) * Xᵀ) * blockIndMat B
      Gtilde - Vbar * Gtildeᵀ * Vbar = 0 := by
  let e := euclMatLIE k k
  let eNR := euclMatLIE n r
  set hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
  rcases mem_exactBlockMinSet_iff.mp hVbar with ⟨hV_st, hV_min⟩
  let M : Matrix (Fin k) (Fin k) ℝ := (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B
  let Jreal : Matrix (Fin k) (Fin k) ℝ → ℝ := fun V ↦
    (∑ i : Fin k, hReal ((V * ((blockIndMat B)ᵀ * X)) i)) +
      ((1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (V - 1) + ⟪V - 1, M⟫_ℝ)
  have hJ_eq : obcdExactERealObj gradfX hRow X B Q θ = fun V ↦ (Jreal V : EReal) := by
    ext V; rw [obcdExactERealObj_def, rowSepPenalty_def, ← coe_finset_sum_ereal_kl, ← EReal.coe_add]
  have hmul_lip : LocallyLipschitz
      (fun V : Matrix (Fin k) (Fin k) ℝ ↦ V * ((blockIndMat B)ᵀ * X)) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨‖(blockIndMat B)ᵀ * X‖,
      norm_nonneg _⟩) fun V₁ V₂ ↦ ?_).locallyLipschitz
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.sub_mul, mul_comm]
    exact Matrix.frobenius_norm_mul (V₁ - V₂) _
  obtain ⟨hcd_q, _⟩ := contDiff_and_hasFDerivAt_weightedNormSq_sub_one (Q + θ • 1)
  obtain ⟨hcd_lin, _⟩ := contDiff_and_hasFDerivAt_inner_sub_one M
  have hquad_lip : LocallyLipschitz (fun V : Matrix (Fin k) (Fin k) ℝ ↦
      (1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (V - 1) + ⟪V - 1, M⟫_ℝ) := by
    have hcd : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
        (1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (e u - 1) + ⟪e u - 1, M⟫_ℝ) :=
      (contDiff_const.mul hcd_q).add hcd_lin
    have heq : (fun V : Matrix (Fin k) (Fin k) ℝ ↦
        (1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (V - 1) + ⟪V - 1, M⟫_ℝ) =
        (fun u ↦ (1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (e u - 1) + ⟪e u - 1, M⟫_ℝ) ∘
          e.symm := funext fun V ↦ by simp [e]
    rw [heq]
    exact hcd.locallyLipschitz.comp e.symm.lipschitzWith.locallyLipschitz
  have hLipJ : LocallyLipschitz Jreal :=
    ((locallyLipschitz_rowSepReal_kl hLip).comp hmul_lip).add hquad_lip
  have hcrit := isCriticalPoint_of_isMinOn_locallyLipschitz_at hLipJ hV_st
    (hJ_eq ▸ hV_min)
  rw [← hJ_eq] at hcrit
  rcases mem_riemSubdiff_iff.mp (isCriticalPoint_iff.mp hcrit).2 with ⟨Gsub, hGsub, hGsub_skew⟩
  have hQθ_symm : (Q + θ • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, hQ.eq, Matrix.transpose_smul, Matrix.transpose_one]
  let g₁ : EuclideanSpace ℝ (Fin k × Fin k) → ℝ := fun u ↦
    (1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (e u - 1) + ⟪e u - 1, M⟫_ℝ
  have hcd_g₁ : ContDiff ℝ 1 g₁ := (contDiff_const.mul hcd_q).add hcd_lin
  have hfd_lin_at : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦ ⟪e u - 1, M⟫_ℝ)
      (innerSL ℝ (e.symm M)) (e.symm Vbar) := by
    have heq : (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦ ⟪e u - 1, M⟫_ℝ) =
        fun u ↦ innerSL ℝ (e.symm M) (u - e.symm 1) := by
      ext u
      have hsub : e u - 1 = e (u - e.symm 1) := by ext a b; rfl
      rw [innerSL_apply_apply, real_inner_comm, hsub, ← e.apply_symm_apply M,
        euclMatLIE_inner_eq, e.symm_apply_apply]
    rw [heq]
    exact ((innerSL ℝ (e.symm M)).hasFDerivAt.comp _
      ((hasFDerivAt_id _).sub_const _)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  let Y₁ : Matrix (Fin k) (Fin k) ℝ := vecMat ((Q + θ • 1) *ᵥ (Vbar - 1).vec)
  have hfd_g₁ : HasFDerivAt g₁ (innerSL ℝ (e.symm (Y₁ + M))) (e.symm Vbar) := by
    have hq := hasFDerivAt_half_weightedNormSq_sub_one_at hQθ_symm Vbar
    refine (hq.add hfd_lin_at).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp [Y₁, e]
  have heq₁ : (obcdExactERealObj gradfX hRow X B Q θ) ∘ e =
      fun u ↦ rowSepPenalty hRow (e u * ((blockIndMat B)ᵀ * X)) + (g₁ u : EReal) :=
    funext fun u ↦ obcdExactERealObj_def _ _ _ _ _ _ (e u)
  rw [innerLimitingSubdiff_comp_euclMatLIE_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    heq₁, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (φ := fun u ↦ rowSepPenalty hRow (e u * ((blockIndMat B)ᵀ * X))) hcd_g₁.contDiffAt,
    hfd_g₁.fderiv] at hGsub
  rw [← map_sub, ← LinearIsometryEquiv.map_sub,
    ← VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hGsub
  let rowFull : Matrix (Fin n) (Fin r) ℝ → ℝ := fun Y ↦ ∑ a : Fin n, hReal (Y a)
  have hpen_full : rowSepPenalty hRow = fun Y ↦ (rowFull Y : EReal) := by
    ext Y; rw [rowSepPenalty_def, ← coe_finset_sum_ereal_kl]
  set cCompl : ℝ := ∑ a : Fin n with a ∉ Set.range B, hReal (X a)
  have hblock_comp : (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
      rowSepPenalty hRow (e u * ((blockIndMat B)ᵀ * X))) =
      fun u ↦ (((rowFull ∘ eNR) (eNR.symm (blockUpdate X B (e u))) : EReal) +
        ((-cCompl : ℝ) : EReal)) := by
    ext u
    dsimp only [Function.comp_apply]
    rw [eNR.apply_symm_apply]
    have hsp := rowSepPenalty_blockUpdate hRow X B (e u)
    have hc_eq : complRowPenalty hRow X B = (cCompl : EReal) := by
      rw [complRowPenalty_def, ← coe_finset_sum_ereal_kl]
    have hreal : (rowSepPenalty hRow (e u * ((blockIndMat B)ᵀ * X))) =
        ((∑ i : Fin k, hReal ((e u * ((blockIndMat B)ᵀ * X)) i) : ℝ) : EReal) := by
      rw [rowSepPenalty_def, ← coe_finset_sum_ereal_kl]
    rw [hpen_full, hc_eq, hreal, ← EReal.coe_add] at hsp
    rw [hreal, ← EReal.coe_add]; congr 1; linarith [EReal.coe_injective hsp]
  rw [hblock_comp, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (φ := fun u ↦ ((rowFull ∘ eNR) (eNR.symm (blockUpdate X B (e u))) : EReal))
      contDiffAt_const,
    fderiv_const_apply, sub_zero, ← VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hGsub
  have hLipFull : VariationalAnalysis.IsLocallyLipschitzAt (rowFull ∘ euclMatLIE n r)
      ((euclMatLIE n r).symm (blockUpdate X B (euclMatLIE k k ((euclMatLIE k k).symm Vbar)))) :=
    VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.mp
      (((locallyLipschitz_rowSepReal_kl hLip).comp
        eNR.lipschitzWith.locallyLipschitz).locallyLipschitzAt _)
  change (euclMatLIE k k).symm (Gsub - (Y₁ + M)) ∈
    VariationalAnalysis.innerLimitingSubdiff
      (fun u ↦ ((rowFull ∘ euclMatLIE n r)
        ((euclMatLIE n r).symm (blockUpdate X B ((euclMatLIE k k) u))) : EReal))
      ((euclMatLIE k k).symm Vbar) at hGsub
  obtain ⟨uH, huH, hAdj⟩ :=
    VariationalAnalysis.innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt
      (f := rowFull ∘ euclMatLIE n r)
      (G := fun u ↦ (euclMatLIE n r).symm (blockUpdate X B (euclMatLIE k k u)))
      hLipFull (hasStrictFDerivAt_blockUpdate_eucl_at X B _) hGsub
  have hHmat : eNR uH ∈
      VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) (blockUpdate X B Vbar) := by
    apply (innerLimitingSubdiff_comp_euclMatLIE_iff (rowSepPenalty hRow)
      (blockUpdate X B Vbar) (eNR uH)).mpr
    rw [eNR.symm_apply_apply]
    have hcomp_eq : rowSepPenalty hRow ∘ eNR = fun w ↦ ((rowFull ∘ eNR) w : EReal) := by
      ext w; rw [Function.comp_apply, Function.comp_apply, hpen_full]
    rw [hcomp_eq]
    dsimp only [e, eNR] at huH ⊢
    rwa [LinearIsometryEquiv.apply_symm_apply] at huH
  have hAdj_mat := congrArg (euclMatLIE k k) hAdj
  rw [(euclMatLIE k k).apply_symm_apply] at hAdj_mat
  have hAdj_eval : (blockIndMat B)ᵀ * (eNR uH * Xᵀ) * blockIndMat B = Gsub - (Y₁ + M) := by
    have h1 := adjoint_blockUpdateLin X B (eNR uH)
    rw [eNR.symm_apply_apply] at h1; rw [← h1, hAdj_mat]
  have hGsub_eq : Gsub = Y₁ + (blockIndMat B)ᵀ * ((gradfX + eNR uH) * Xᵀ) * blockIndMat B := by
    rw [show Gsub = (Y₁ + M) + (Gsub - (Y₁ + M)) by abel, ← hAdj_eval]
    dsimp only [M]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  refine ⟨eNR uH, hHmat, ?_⟩
  change Y₁ + (blockIndMat B)ᵀ * ((gradfX + eNR uH) * Xᵀ) * blockIndMat B -
    Vbar * (Y₁ + (blockIndMat B)ᵀ * ((gradfX + eNR uH) * Xᵀ) * blockIndMat B)ᵀ * Vbar = 0
  rwa [← hGsub_eq]

end SubproblemKKT

end Papers.arxiv_2304_03641
