module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Doheon Kim, Seok-Bae Yun,
   "On the convergence result of the gradient-push algorithm on directed graphs with constant
   stepsize", arXiv:2302.08779, https://arxiv.org/abs/2302.08779. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08779.Convergence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Source Discrepancy Counterexamples and Non-Degenerate Intended-Domain Witness

This module provides:

1. **Intended-domain non-vacuity witness (`asymmetricThreeDigraph`)**: a 3-vertex asymmetric
   strongly connected digraph with self-loops (`(G1)` and `(G2)`) whose push-sum mixing matrix $W$
   is genuinely column-stochastic and **not** doubly stochastic ($\pi \ne \frac{1}{3} 1_3$,
   $\sigma_W > 0$), paired with heterogeneous quadratic local costs on $\mathbb{R}^2$ ($d = 2$)
   where one local objective is affine (not strongly convex on its own, matching the paper's key
   motivation that only the aggregate cost need be strongly convex) and verifying simultaneous
   satisfiability of all hypotheses of `uniform_bounded_avg`, `uniform_bounded_total`,
   `convergence_estimates_avg`, `convergence_estimates_total`,
   `full_gradient_push_convergence_avg`, and `full_gradient_push_convergence_total` with
   non-zero minimizer $w_* \ne 0$.
2. **Counterexample 1 (`counterexample_section3_minus_sign`)**: disproves the literal `-` sign in
   the Section 3 unnumbered lemma (lines 361–367) for *every* choice of constants $D > 0$ and
   $\zeta \in (0, 1)$ on `asymmetricThreeDigraph` (`(G1)` and `(G2)`), confirming that `+` is
   required.
3. **Counterexample 2 (`counterexample_lem_4_1_unnormalized_gamma` &
   `counterexample_gamma_in_unit_interval`)**: disproves the literal unnormalized-sum contraction
   rate $\gamma = \frac{\beta L}{L + \beta}$ in Proposition `\label{lem-4-1}` (`\eqref{eq-3-2}`)
   under `\eqref{goal}` ($f = \sum_{i = 1}^n f_i$ $\beta$-strongly convex, each $f_i$ $L$-smooth,
   `(G1)`, `(G2)` on an asymmetric directed 3-cycle with self-loops), showing that the repaired
   rate $\gamma_n = \frac{\beta L}{n L + \beta}$ (or normalizing $f$ by $1 / n$) is necessary, and
   also showing that $\frac{\beta L}{L + \beta} \notin (0, 1)$ when $\beta = L = 4$.
4. **Counterexample 3 (`counterexample_thm_2_5_missing_rho_lt_one`)**: disproves the literal bound
   `\eqref{eq-2-16}` in Theorem `\label{thm-2-5}` on an asymmetric directed 4-cycle with self-loops
   (`(G1)`, `(G2)`, `(F1)`, `(F2)`) under both objective normalizations (`totalObjective` and
   `avgObjective`) when $\alpha$ satisfies the stated stepsize condition and $\sup_t A_t \le R$
   holds, but $\rho = \sigma_W (1 + \alpha L \delta) > 1$ (`1 - \rho < 0`), confirming that the
   explicit subcriticality condition $\rho < 1$ is required.

## Main declarations

- `Papers.arxiv_2302_08779.asymmetricThreeDigraph`,
  `Papers.arxiv_2302_08779.asymmetricThreeDigraph_hasSelfLoops`,
  `Papers.arxiv_2302_08779.asymmetricThreeDigraph_isStronglyConnected`,
  `Papers.arxiv_2302_08779.asymmetricThreeDigraph_not_rowStochastic`,
  `Papers.arxiv_2302_08779.asymmetricThreeDigraph_sigmaW_pos`.
- `Papers.arxiv_2302_08779.exists_intended_domain_witness`: joint satisfiability witness for all
  main theorems on `asymmetricThreeDigraph` and $d = 2$.
- `Papers.arxiv_2302_08779.counterexample_section3_minus_sign`: disproof of the `-` sign in the
  Section 3 unnumbered lemma.
- `Papers.arxiv_2302_08779.counterexample_gamma_in_unit_interval` and
  `Papers.arxiv_2302_08779.counterexample_lem_4_1_unnormalized_gamma`: disproof of unnormalized
  $\gamma = \frac{\beta L}{L + \beta}$ in Proposition `\label{lem-4-1}`.
- `Papers.arxiv_2302_08779.counterexample_thm_2_5_missing_rho_lt_one`: disproof of
  `\eqref{eq-2-16}` without $\rho < 1$.

## Source correspondence

- `Near_DGD-Direct_gp-version11.tex`:
  - Section 3 unnumbered lemma (lines 361–367): `counterexample_section3_minus_sign`.
  - Section 6 Proposition `\label{lem-4-1}` (lines 733–743):
    `counterexample_gamma_in_unit_interval`, `counterexample_lem_4_1_unnormalized_gamma`.
  - Section 4 Theorem `\label{thm-2-5}` (`\eqref{eq-2-16}`, lines 529–532):
    `counterexample_thm_2_5_missing_rho_lt_one`.
  - Sections 4–8 joint non-vacuity: `exists_intended_domain_witness`.

## Formalization Notes

Documents and machine-checks the exact statement discrepancies listed in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_08779

open Filter Finset Matrix Set TauCeti
open scoped BigOperators InnerProductSpace

/-! ### 1. Asymmetric 3-vertex strongly connected digraph (`(G1)` & `(G2)`) -/

/-- Asymmetric 3-vertex digraph on `Fin 3` with self-loops at `0, 1, 2`, directed cycle
`0 → 1 → 2 → 0`, and extra chord `0 → 2` (so out-degrees are `d_0 = 3`, `d_1 = 2`, `d_2 = 2` and
`pushWeightMatrix` is column-stochastic but **not** row-stochastic). -/
def asymmetricThreeDigraph : Digraph (Fin 3) where
  Adj i j :=
    i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2)

/-- `asymmetricThreeDigraph` satisfies `(G1)` (`HasSelfLoops`). -/
theorem asymmetricThreeDigraph_hasSelfLoops : HasSelfLoops asymmetricThreeDigraph :=
  fun _ ↦ Or.inl rfl

/-- `asymmetricThreeDigraph` satisfies `(G2)` (`IsStronglyConnected`). -/
theorem asymmetricThreeDigraph_isStronglyConnected :
    IsStronglyConnected asymmetricThreeDigraph := by
  have h01 : asymmetricThreeDigraph.Adj 0 1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : asymmetricThreeDigraph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h20 : asymmetricThreeDigraph.Adj 2 0 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h02 : asymmetricThreeDigraph.Adj 0 2 := Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  intro i j
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact Relation.ReflTransGen.single h02
  · exact (Relation.ReflTransGen.single h12).tail h20
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h12
  · exact Relation.ReflTransGen.single h20
  · exact (Relation.ReflTransGen.single h20).tail h01
  · exact Relation.ReflTransGen.refl

private lemma outDeg_asymmetric_zero : outDeg asymmetricThreeDigraph 0 = 3 := by
  have huniv : outNeighbors asymmetricThreeDigraph 0 = {0, 1, 2} := by
    ext j
    rw [mem_outNeighbors]
    fin_cases j <;> simp [asymmetricThreeDigraph]
  rw [outDeg_def, huniv]
  decide

private lemma outDeg_asymmetric_one : outDeg asymmetricThreeDigraph 1 = 2 := by
  have huniv : outNeighbors asymmetricThreeDigraph 1 = {1, 2} := by
    ext j
    rw [mem_outNeighbors]
    fin_cases j <;> simp [asymmetricThreeDigraph]
  rw [outDeg_def, huniv]
  decide

private lemma outDeg_asymmetric_two : outDeg asymmetricThreeDigraph 2 = 2 := by
  have huniv : outNeighbors asymmetricThreeDigraph 2 = {0, 2} := by
    ext j
    rw [mem_outNeighbors]
    fin_cases j <;> simp [asymmetricThreeDigraph]
  rw [outDeg_def, huniv]
  decide

/-- `pushWeightMatrix asymmetricThreeDigraph` is **not** row-stochastic (row `2` sums to
`1 / 3 + 1 / 2 + 1 / 2 = 4 / 3 ≠ 1`), confirming genuine directed asymmetry. -/
theorem asymmetricThreeDigraph_not_rowStochastic :
    ∑ j : Fin 3, pushWeightMatrix asymmetricThreeDigraph 2 j ≠ 1 := by
  have h20 : pushWeightMatrix asymmetricThreeDigraph 2 0 = 1 / 3 := by
    rw [pushWeightMatrix_apply_of_adj (by simp [asymmetricThreeDigraph]), outDeg_asymmetric_zero]
    norm_num
  have h21 : pushWeightMatrix asymmetricThreeDigraph 2 1 = 1 / 2 := by
    rw [pushWeightMatrix_apply_of_adj (by simp [asymmetricThreeDigraph]), outDeg_asymmetric_one]
    norm_num
  have h22 : pushWeightMatrix asymmetricThreeDigraph 2 2 = 1 / 2 := by
    rw [pushWeightMatrix_apply_of_adj (by simp [asymmetricThreeDigraph]), outDeg_asymmetric_two]
    norm_num
  rw [Fin.sum_univ_three, h20, h21, h22]
  norm_num

private lemma stationaryDist_asymmetric_eq :
    stationaryDist asymmetricThreeDigraph
      asymmetricThreeDigraph_hasSelfLoops asymmetricThreeDigraph_isStronglyConnected =
      fun i : Fin 3 ↦
        if i = 0 then (1 : ℝ) / 3 else if i = 1 then (2 : ℝ) / 9 else (4 : ℝ) / 9 := by
  let hG1 := asymmetricThreeDigraph_hasSelfLoops
  let hG2 := asymmetricThreeDigraph_isStronglyConnected
  let q : Fin 3 → ℝ :=
    fun i ↦ if i = 0 then (1 : ℝ) / 3 else if i = 1 then (2 : ℝ) / 9 else (4 : ℝ) / 9
  have hq_sum : ∑ i : Fin 3, q i = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [q]
  have hW00 : pushWeightMatrix asymmetricThreeDigraph 0 0 = 1 / 3 := by
    rw [pushWeightMatrix_apply_of_adj (by simp [asymmetricThreeDigraph]), outDeg_asymmetric_zero]
    norm_num
  have hW01 : pushWeightMatrix asymmetricThreeDigraph 0 1 = 0 :=
    pushWeightMatrix_apply_of_not_adj (by simp [asymmetricThreeDigraph])
  have hW02 : pushWeightMatrix asymmetricThreeDigraph 0 2 = 1 / 2 := by
    rw [pushWeightMatrix_apply_of_adj (by simp [asymmetricThreeDigraph]), outDeg_asymmetric_two]
    norm_num
  have hW10 : pushWeightMatrix asymmetricThreeDigraph 1 0 = 1 / 3 := by
    rw [pushWeightMatrix_apply_of_adj (by simp [asymmetricThreeDigraph]), outDeg_asymmetric_zero]
    norm_num
  have hW11 : pushWeightMatrix asymmetricThreeDigraph 1 1 = 1 / 2 := by
    rw [pushWeightMatrix_apply_of_adj (by simp [asymmetricThreeDigraph]), outDeg_asymmetric_one]
    norm_num
  have hW12 : pushWeightMatrix asymmetricThreeDigraph 1 2 = 0 :=
    pushWeightMatrix_apply_of_not_adj (by simp [asymmetricThreeDigraph])
  have hW20 : pushWeightMatrix asymmetricThreeDigraph 2 0 = 1 / 3 := by
    rw [pushWeightMatrix_apply_of_adj (by simp [asymmetricThreeDigraph]), outDeg_asymmetric_zero]
    norm_num
  have hW21 : pushWeightMatrix asymmetricThreeDigraph 2 1 = 1 / 2 := by
    rw [pushWeightMatrix_apply_of_adj (by simp [asymmetricThreeDigraph]), outDeg_asymmetric_one]
    norm_num
  have hW22 : pushWeightMatrix asymmetricThreeDigraph 2 2 = 1 / 2 := by
    rw [pushWeightMatrix_apply_of_adj (by simp [asymmetricThreeDigraph]), outDeg_asymmetric_two]
    norm_num
  have hWq : pushWeightMatrix asymmetricThreeDigraph *ᵥ q = q := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i
    · dsimp
      rw [hW00, hW01, hW02]
      norm_num [q]
    · dsimp
      rw [hW10, hW11, hW12]
      norm_num [q]
    · dsimp
      rw [hW20, hW21, hW22]
      norm_num [q]
  exact stationaryDist_unique hG1 hG2 hq_sum hWq

/-- On `asymmetricThreeDigraph`, `0 < sigmaW` (so $W \ne W^\infty$ and consensus mixing is
nontrivial). -/
theorem asymmetricThreeDigraph_sigmaW_pos :
    0 < sigmaW asymmetricThreeDigraph
      asymmetricThreeDigraph_hasSelfLoops asymmetricThreeDigraph_isStronglyConnected := by
  let hG1 := asymmetricThreeDigraph_hasSelfLoops
  let hG2 := asymmetricThreeDigraph_isStronglyConnected
  let W := pushWeightMatrix asymmetricThreeDigraph
  let π := stationaryDist asymmetricThreeDigraph hG1 hG2
  obtain ⟨hπ, -, -⟩ := stationaryDist_spec hG1 hG2
  by_contra hle
  push Not at hle
  have h0 : sigmaW asymmetricThreeDigraph hG1 hG2 = 0 :=
    le_antisymm hle (sigmaW_nonneg hG1 hG2)
  let e1 : Fin 3 → ℝ := fun j ↦ if j = 1 then 1 else 0
  have hmul1 := piNorm_mulVec_le hπ (W - limitMatrix π) e1
  rw [← sigmaW_def, h0, zero_mul] at hmul1
  have hsq1 : piNorm π ((W - limitMatrix π) *ᵥ e1) ^ 2 = 0 := by
    have hzero := le_antisymm hmul1 (piNorm_nonneg π _)
    rw [hzero, sq, zero_mul]
  rw [piNorm_sq hπ] at hsq1
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      0 ≤ (π j)⁻¹ * ((W - limitMatrix π) *ᵥ e1) j ^ 2 :=
    fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hπ j).le) (sq_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsq1 0 (Finset.mem_univ 0)
  have hterm1 : ((W - limitMatrix π) *ᵥ e1) 0 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hall).resolve_left (inv_ne_zero (hπ 0).ne'))
  have hW01 : W 0 1 = 0 := by
    dsimp [W]
    exact pushWeightMatrix_apply_of_not_adj (by simp [asymmetricThreeDigraph])
  have hπ0 : π 0 = 1 / 3 := by
    dsimp [π]
    rw [stationaryDist_asymmetric_eq]
    norm_num
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, limitMatrix_apply, e1,
    Fin.sum_univ_three, Fin.isValue] at hterm1
  rw [hW01, hπ0] at hterm1
  norm_num at hterm1

/-! ### 2. Non-degenerate intended-domain witness ($n = 3$, $d = 2$, heterogeneous costs) -/

private lemma hasLipschitzGrad_shifted_quad {d : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (c : EuclideanSpace ℝ (Fin d)) :
    HasLipschitzGrad m (fun x ↦ (m / 2) * ‖x - c‖ ^ 2) (fun x ↦ m • (x - c)) := by
  rw [hasLipschitzGrad_iff]
  refine ⟨hm, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsub0 : HasFDerivAt
        ((fun z : EuclideanSpace ℝ (Fin d) ↦ z) - fun _ ↦ c)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - 0) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) c x)
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - c)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
      rw [sub_zero] at hsub0
      exact hsub0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hnorm : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2)
        (2 • innerSL ℝ (x - c)) (x - c) :=
      (hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt
    have hcomp := (HasFDerivAt.comp x hnorm hsub).const_smul (m / 2)
    have hfun := hcomp.congr_of_eventuallyEq
      (f := fun z ↦ (m / 2) * ‖z - c‖ ^ 2) (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hfun.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_id, smul_apply, map_smul,
      innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
    ring
  · have hdiff : m • (x - c) - m • (y - c) = m • (x - y) := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
    rw [hdiff, norm_smul, Real.norm_of_nonneg hm]

private lemma strongConvexOn_shifted_quad {d : ℕ} (m : ℝ)
    (c : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn univ m (fun x ↦ (m / 2) * ‖x - c‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have haff : ∀ x : EuclideanSpace ℝ (Fin d),
      (m / 2) * ‖x - c‖ ^ 2 - (m / 2) * ‖x‖ ^ 2 =
        ⟪-(m • c), x⟫_ℝ + (m / 2) * ‖c‖ ^ 2 := by
    intro x
    rw [norm_sub_sq_real, inner_neg_left, real_inner_smul_left, real_inner_comm c x]
    ring
  have hlin : ConvexOn ℝ univ
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪-(m • c), x⟫_ℝ + (m / 2) * ‖c‖ ^ 2) :=
    ((innerSL ℝ (-(m • c))).toLinearMap.convexOn convex_univ).add_const _
  exact hlin.congr fun x _ ↦ (haff x).symm

private lemma hasLipschitzGrad_linear_inner {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (a : EuclideanSpace ℝ (Fin d)) :
    HasLipschitzGrad L (fun x ↦ ⟪a, x⟫_ℝ) (fun _ ↦ a) := by
  rw [hasLipschitzGrad_iff]
  refine ⟨hL, fun x ↦ ContinuousLinearMap.hasFDerivAt (innerSL ℝ a), fun x y ↦ ?_⟩
  rw [sub_self, norm_zero]
  exact mul_nonneg hL (norm_nonneg _)

/-- Joint intended-domain witness on `asymmetricThreeDigraph` (`Fin 3`, $d = 2$): constructs
heterogeneous local objectives $f_0, f_1, f_2 : \mathbb{R}^2 \to \mathbb{R}$ where
$f_0(x) = \|x - e_0\|^2$ (`2`-smooth, `2`-strongly convex),
$f_1(x) = \frac{1}{2}\|x\|^2$ (`2`-smooth, `1`-strongly convex), and
$f_2(x) = \langle e_1, x \rangle$ (`2`-smooth, affine so **not** strongly convex on its own),
verifying that `totalObjective f` is `3`-strongly convex, `avgObjective f` is `1`-strongly convex,
the unique global minimizer $w_*$ is non-zero, and a positive constant stepsize $\alpha > 0$
simultaneously satisfies all hypotheses and conclusions of `full_gradient_push_convergence_avg`
and `full_gradient_push_convergence_total` on a genuinely non-doubly-stochastic digraph with
$\sigma_W \in (0, 1)$ and $\rho \in (0, 1)$. -/
theorem exists_intended_domain_witness :
    let G := asymmetricThreeDigraph
    let hG1 := asymmetricThreeDigraph_hasSelfLoops
    let hG2 := asymmetricThreeDigraph_isStronglyConnected
    ∃ (f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (α : ℝ),
      0 < sigmaW G hG1 hG2 ∧
      sigmaW G hG1 hG2 < 1 ∧
      (∑ j : Fin 3, pushWeightMatrix G 2 j ≠ 1) ∧
      (∀ i : Fin 3, HasLipschitzGrad 2 (f i) (g i)) ∧
      (¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m (f 2)) ∧
      (∃ hsc_tot : StrongConvexOn univ 3 (totalObjective f),
        ∃ hsc_avg : StrongConvexOn univ 1 (avgObjective f),
          minimizer (by norm_num : (0 : ℝ) < 3) hsc_tot ≠ 0 ∧
          0 < α ∧ α ≤ 2 / (2 + 1) ∧
          α ≤ 2 * (Fintype.card (Fin 3) : ℝ) / ((Fintype.card (Fin 3) : ℝ) * 2 + 3) ∧
          rhoRate G hG1 hG2 α 2 < 1 ∧
          (∃ R ≥ 0,
            let wStar := minimizer (by norm_num : (0 : ℝ) < 1) hsc_avg
            let barR := barRadius G hG1 hG2 2 R g wStar
            ∃ E_tr : ℕ → ℝ, Tendsto E_tr atTop (nhds 0) ∧
              ∀ t : ℕ,
                piKronNorm (stationaryDist G hG1 hG2)
                  (wSeq (pushWeightMatrix G) α g w₀ t -
                    kronTensor ((Fintype.card (Fin 3) : ℝ) • stationaryDist G hG1 hG2) wStar) ≤
                  E_tr t +
                    α * (sigmaW G hG1 hG2 * barR *
                      (1 + 2 * invYSup G / (1 * 2 / (2 + 1)))) /
                      (1 - rhoRate G hG1 hG2 α 2))) := by
  intro G hG1 hG2
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i x ↦
      if i = 0 then (2 / 2 : ℝ) * ‖x - e0‖ ^ 2
      else if i = 1 then (1 / 2 : ℝ) * ‖x - 0‖ ^ 2
      else ⟪e1, x⟫_ℝ
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i x ↦
      if i = 0 then (2 : ℝ) • (x - e0)
      else if i = 1 then (1 : ℝ) • (x - 0)
      else e1
  have hf_smooth : ∀ i : Fin 3, HasLipschitzGrad 2 (f i) (g i) := by
    intro i
    fin_cases i
    · simpa [f, g] using hasLipschitzGrad_shifted_quad (d := 2) (by norm_num : (0 : ℝ) ≤ 2) e0
    · have h1 := hasLipschitzGrad_shifted_quad (d := 2) (by norm_num : (0 : ℝ) ≤ 1) 0
      simpa [f, g] using h1.mono (by norm_num : (1 : ℝ) ≤ 2)
    · simpa [f, g] using hasLipschitzGrad_linear_inner (d := 2) (by norm_num : (0 : ℝ) ≤ 2) e1
  have hf2_not_sc : ¬ ∃ m : ℝ, 0 < m ∧ StrongConvexOn univ m (f 2) := by
    rintro ⟨m, hm, hsc⟩
    have hsmooth0 : HasLipschitzGrad 0 (f 2) (g 2) := by
      simpa [f, g] using hasLipschitzGrad_linear_inner (d := 2) le_rfl e1
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) := by
      refine ⟨0, e0, fun h ↦ ?_⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp [e0] at h0
    have hle := @StrongConvexOn.le_of_hasLipschitzGrad _ _ _ hnt _ _ _ _ hsc hsmooth0
    linarith
  have hsc_tot : StrongConvexOn univ 3 (totalObjective f) := by
    rw [strongConvexOn_iff_convex]
    have hc0 : ConvexOn ℝ univ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ f 0 x - (2 / 2 : ℝ) * ‖x‖ ^ 2) := by
      rw [← strongConvexOn_iff_convex]
      simpa [f] using strongConvexOn_shifted_quad 2 e0
    have hc1 : ConvexOn ℝ univ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ f 1 x - (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
      rw [← strongConvexOn_iff_convex]
      simpa [f] using strongConvexOn_shifted_quad 1 0
    have hc2 : ConvexOn ℝ univ (f 2) := by
      simpa [f] using (innerSL ℝ e1).toLinearMap.convexOn convex_univ
    have hsum := (hc0.add hc1).add hc2
    refine hsum.congr fun x _ ↦ ?_
    simp only [Pi.add_apply, totalObjective_apply, Fin.sum_univ_three, Fin.isValue]
    ring
  have hsc_avg : StrongConvexOn univ 1 (avgObjective f) := by
    have h := strongConvexOn_avgObjective_of_totalObjective hsc_tot
    have hcard : (3 : ℝ) / (Fintype.card (Fin 3) : ℝ) = 1 := by norm_num
    rwa [hcard] at h
  have hwStar_ne : minimizer (by norm_num : (0 : ℝ) < 3) hsc_tot ≠ 0 := by
    intro h0
    have hgrad0 := grad_minimizer_eq_zero (by norm_num : (0 : ℝ) < 3) hsc_tot
      (hasLipschitzGrad_totalObjective (by norm_num : (0 : ℝ) ≤ 2) hf_smooth)
    rw [h0, totalGrad_apply, Fin.sum_univ_three] at hgrad0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hgrad0
    simp [g, e0, e1] at hcoord
  let n : ℝ := (Fintype.card (Fin 3) : ℝ)
  let δ := invYSup G
  let γ : ℝ := 1 * 2 / (2 + 1)
  let b : ℝ := n * γ / (4 * 2 * δ)
  let σ := sigmaW G hG1 hG2
  have hσ_pos : 0 < σ := asymmetricThreeDigraph_sigmaW_pos
  have hσ_lt : σ < 1 := sigmaW_lt_one hG1 hG2
  have hδ_pos : 0 < δ := invYSup_pos hG1 hG2
  have hn_pos : 0 < n := by norm_num [n]
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hb_pos : 0 < b := div_pos (mul_pos hn_pos hγ_pos) (mul_pos (by norm_num) hδ_pos)
  have hD1_pos : 0 < constD1 G hG1 hG2 := constD1_pos hG1 hG2
  let α_cap : ℝ := b * (1 - σ) / (2 * σ * (δ * b + constD1 G hG1 hG2))
  have hα_cap_pos : 0 < α_cap := by
    dsimp [α_cap]
    exact div_pos (mul_pos hb_pos (sub_pos.mpr hσ_lt)) (by positivity)
  let α : ℝ := min (1 / 3) (α_cap / 2)
  have hα_pos : 0 < α := lt_min (by norm_num) (half_pos hα_cap_pos)
  have hα1_avg : α ≤ 2 / (2 + 1) := (min_le_left _ _).trans (by norm_num)
  have hα1_tot : α ≤ 2 * (Fintype.card (Fin 3) : ℝ) / ((Fintype.card (Fin 3) : ℝ) * 2 + 3) :=
    (min_le_left _ _).trans (by norm_num)
  have hα_lt_cap : α < α_cap :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hα_cap_pos)
  have hα2 : α * 2 * σ * (δ * b + constD1 G hG1 hG2) < b * (1 - σ) :=
    (stepsize_bound_iff_lt_div hG1 hG2 (by norm_num : (0 : ℝ) < 2) hb_pos hσ_pos).mpr hα_lt_cap
  let w₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  obtain ⟨hρ_lt, R, hR_nn, E_tr, hE_lim, hconv⟩ :=
    full_gradient_push_convergence_avg hG1 hG2 (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 2) hα_pos hα1_avg hf_smooth hsc_avg hα2 w₀
  exact ⟨f, g, w₀, α, hσ_pos, hσ_lt, asymmetricThreeDigraph_not_rowStochastic,
    hf_smooth, hf2_not_sc, hsc_tot, hsc_avg, hwStar_ne, hα_pos, hα1_avg, hα1_tot,
    hρ_lt, R, hR_nn, E_tr, hE_lim, hconv⟩

/-! ### 3. Counterexample 1: Section 3 unnumbered lemma `-` sign (lines 361–367) -/

/-- Counterexample to the literal `-` sign in the Section 3 unnumbered consensus lemma (lines
361–367 of `arXiv:2302.08779`): on `asymmetricThreeDigraph` (`(G1)` and `(G2)`, $d = 1$) with
$w(0) = 0$, $\alpha = 1 > 0$, and bounded constant forcing $u(s) = (1, 0, 0)^\top$
(`BddAbove`), for *every* choice of constants $D > 0$ and $\zeta \in (0, 1)$, the literal bound
$\|w(t) - n\pi \otimes \bar w(t)\| \le D \zeta^t \|w(0)\| - \frac{\alpha D \zeta}{1 - \zeta}
\sup_{s \ge 0} \|u(s)\|$ is violated at $t = 1$ (since the LHS is strictly positive while the RHS
is strictly negative). -/
theorem counterexample_section3_minus_sign :
    let G := asymmetricThreeDigraph
    let hG1 := asymmetricThreeDigraph_hasSelfLoops
    let hG2 := asymmetricThreeDigraph_isStronglyConnected
    ∃ (w₀ : Fin 3 → EuclideanSpace ℝ (Fin 1))
      (u : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1)),
      BddAbove (Set.range fun s : ℕ ↦ ‖stackVec (u s)‖) ∧
      ∀ D ζ : ℝ, 0 < D → 0 < ζ → ζ < 1 →
        D * ζ ^ (1 : ℕ) * ‖stackVec w₀‖ -
          ((1 * D) * ζ / (1 - ζ)) * (⨆ s : ℕ, ‖stackVec (u s)‖) <
        ‖stackVec (wPerturbedSeq (pushWeightMatrix G) 1 w₀ u 1 -
          kronTensor ((Fintype.card (Fin 3) : ℝ) • stationaryDist G hG1 hG2)
            (avgVec (wPerturbedSeq (pushWeightMatrix G) 1 w₀ u 1)))‖ := by
  intro G hG1 hG2
  let w₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) := 0
  let u₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ if i = 0 then WithLp.toLp 2 ![1] else 0
  let u : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ u₀
  have hu₀_norm : ‖stackVec u₀‖ = 1 := by
    have hsq : ‖stackVec u₀‖ ^ 2 = 1 := by
      rw [norm_stackVec_sq, Fin.sum_univ_three]
      simp [u₀, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg (stackVec u₀)]
  have hbdd : BddAbove (Set.range fun s : ℕ ↦ ‖stackVec (u s)‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    simp [u, hu₀_norm]
  have hsup : (⨆ s : ℕ, ‖stackVec (u s)‖) = 1 := by
    simp [u, hu₀_norm]
  refine ⟨w₀, u, hbdd, fun D ζ hD hζ0 hζ1 ↦ ?_⟩
  have hw0_norm : ‖stackVec w₀‖ = 0 := by simp [w₀]
  have hrhs_neg : D * ζ ^ (1 : ℕ) * ‖stackVec w₀‖ -
      ((1 * D) * ζ / (1 - ζ)) * (⨆ s : ℕ, ‖stackVec (u s)‖) < 0 := by
    rw [hw0_norm, mul_zero, hsup, mul_one, zero_sub, neg_lt_zero]
    exact div_pos (by positivity) (sub_pos.mpr hζ1)
  let diff := wPerturbedSeq (pushWeightMatrix G) 1 w₀ u 1 -
    kronTensor ((Fintype.card (Fin 3) : ℝ) • stationaryDist G hG1 hG2)
      (avgVec (wPerturbedSeq (pushWeightMatrix G) 1 w₀ u 1))
  have hdiff_ne : stackVec diff ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ v.ofLp (1, 0)) h0
    have hW10 : pushWeightMatrix G 1 0 = 1 / 3 := by
      dsimp [G]
      rw [pushWeightMatrix_apply_of_adj (by simp [asymmetricThreeDigraph]), outDeg_asymmetric_zero]
      norm_num
    have havg : (avgVec (wPerturbedSeq (pushWeightMatrix G) 1 w₀ u 1)).ofLp 0 = -1 / 3 := by
      have hcol : ∀ j, ∑ i, pushWeightMatrix G i j = 1 := sum_col_pushWeightMatrix hG1
      have hw1 : wPerturbedSeq (pushWeightMatrix G) 1 w₀ u 1 =
          kronAct (pushWeightMatrix G) (-u₀) := by
        simp [w₀, u]
      rw [hw1, avgVec_kronAct_of_colStochastic hcol, avgVec_def]
      simp [u₀]
      norm_num
    have hπ1 : stationaryDist G hG1 hG2 1 = 2 / 9 := by
      dsimp [G, hG1, hG2]
      rw [stationaryDist_asymmetric_eq]
      norm_num
    have hval : (stackVec diff).ofLp (1, 0) =
        (wPerturbedSeq (pushWeightMatrix G) 1 w₀ u 1 1).ofLp 0 -
          3 * stationaryDist G hG1 hG2 1 *
            (avgVec (wPerturbedSeq (pushWeightMatrix G) 1 w₀ u 1)).ofLp 0 := by
      simp [diff, mul_assoc]
    have hw1_1 : (wPerturbedSeq (pushWeightMatrix G) 1 w₀ u 1 1).ofLp 0 = -1 / 3 := by
      simp only [wPerturbedSeq_succ, wPerturbedSeq_zero, w₀, u, one_smul, zero_sub,
        kronAct_apply, Fin.sum_univ_three, Fin.isValue, u₀]
      simp [hW10]
      norm_num
    rw [hval, hw1_1, hπ1, havg] at hc
    simp at hc
    norm_num at hc
  exact hrhs_neg.trans (norm_pos_iff.mpr hdiff_ne)

/-! ### 4. Counterexample 2: Proposition `lem-4-1` unnormalized $\gamma$ -/

/-- Directed 3-cycle with self-loops (`i → i` and `i → i + 1` on `Fin 3`): asymmetric
(non-undirected) strongly connected digraph satisfying `(G1)` and `(G2)` with uniform out-degree
`2` and stationary distribution $\pi = \frac{1}{3} 1_3$. -/
def directedThreeCycle : Digraph (Fin 3) where
  Adj i j := i = j ∨ j = i + 1

theorem directedThreeCycle_hasSelfLoops : HasSelfLoops directedThreeCycle :=
  fun _ ↦ Or.inl rfl

theorem directedThreeCycle_isStronglyConnected : IsStronglyConnected directedThreeCycle := by
  have h01 : directedThreeCycle.Adj 0 1 := Or.inr rfl
  have h12 : directedThreeCycle.Adj 1 2 := Or.inr rfl
  have h20 : directedThreeCycle.Adj 2 0 := Or.inr rfl
  intro i j
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact (Relation.ReflTransGen.single h12).tail h20
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h12
  · exact Relation.ReflTransGen.single h20
  · exact (Relation.ReflTransGen.single h20).tail h01
  · exact Relation.ReflTransGen.refl

theorem directedThreeCycle_not_symmetric :
    directedThreeCycle.Adj 0 1 ∧ ¬ directedThreeCycle.Adj 1 0 := by
  refine ⟨Or.inr rfl, ?_⟩
  simp [directedThreeCycle]

private lemma outDeg_threeCycle (i : Fin 3) : outDeg directedThreeCycle i = 2 := by
  fin_cases i
  · dsimp
    have h : outNeighbors directedThreeCycle 0 = {0, 1} := by
      ext j; rw [mem_outNeighbors]; fin_cases j <;> simp [directedThreeCycle]
    rw [outDeg_def, h]; decide
  · dsimp
    have h : outNeighbors directedThreeCycle 1 = {1, 2} := by
      ext j; rw [mem_outNeighbors]; fin_cases j <;> simp [directedThreeCycle]
    rw [outDeg_def, h]; decide
  · dsimp
    have h : outNeighbors directedThreeCycle 2 = {2, 0} := by
      ext j; rw [mem_outNeighbors]; fin_cases j <;> simp [directedThreeCycle]
    rw [outDeg_def, h]; decide

private lemma stationaryDist_threeCycle_eq :
    stationaryDist directedThreeCycle
      directedThreeCycle_hasSelfLoops directedThreeCycle_isStronglyConnected =
      fun _ : Fin 3 ↦ (1 : ℝ) / 3 := by
  let hG1 := directedThreeCycle_hasSelfLoops
  let hG2 := directedThreeCycle_isStronglyConnected
  let q : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) / 3
  have hq_sum : ∑ i : Fin 3, q i = 1 := by rw [Fin.sum_univ_three]; norm_num [q]
  have ha00 : directedThreeCycle.Adj 0 0 := Or.inl rfl
  have ha01 : directedThreeCycle.Adj 0 1 := Or.inr rfl
  have ha11 : directedThreeCycle.Adj 1 1 := Or.inl rfl
  have ha12 : directedThreeCycle.Adj 1 2 := Or.inr rfl
  have ha22 : directedThreeCycle.Adj 2 2 := Or.inl rfl
  have ha20 : directedThreeCycle.Adj 2 0 := Or.inr rfl
  have h00 : pushWeightMatrix directedThreeCycle 0 0 = 1 / 2 := by
    rw [pushWeightMatrix_apply_of_adj ha00, outDeg_threeCycle]; norm_num
  have h01 : pushWeightMatrix directedThreeCycle 0 1 = 0 :=
    pushWeightMatrix_apply_of_not_adj (by simp [directedThreeCycle])
  have h02 : pushWeightMatrix directedThreeCycle 0 2 = 1 / 2 := by
    rw [pushWeightMatrix_apply_of_adj ha20, outDeg_threeCycle]; norm_num
  have h10 : pushWeightMatrix directedThreeCycle 1 0 = 1 / 2 := by
    rw [pushWeightMatrix_apply_of_adj ha01, outDeg_threeCycle]; norm_num
  have h11 : pushWeightMatrix directedThreeCycle 1 1 = 1 / 2 := by
    rw [pushWeightMatrix_apply_of_adj ha11, outDeg_threeCycle]; norm_num
  have h12 : pushWeightMatrix directedThreeCycle 1 2 = 0 :=
    pushWeightMatrix_apply_of_not_adj (by simp [directedThreeCycle])
  have h20 : pushWeightMatrix directedThreeCycle 2 0 = 0 :=
    pushWeightMatrix_apply_of_not_adj (by simp [directedThreeCycle])
  have h21 : pushWeightMatrix directedThreeCycle 2 1 = 1 / 2 := by
    rw [pushWeightMatrix_apply_of_adj ha12, outDeg_threeCycle]; norm_num
  have h22 : pushWeightMatrix directedThreeCycle 2 2 = 1 / 2 := by
    rw [pushWeightMatrix_apply_of_adj ha22, outDeg_threeCycle]; norm_num
  have hWq : pushWeightMatrix directedThreeCycle *ᵥ q = q := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, q]
    fin_cases i
    · dsimp; rw [h00, h01, h02]; norm_num
    · dsimp; rw [h10, h11, h12]; norm_num
    · dsimp; rw [h20, h21, h22]; norm_num
  exact stationaryDist_unique hG1 hG2 hq_sum hWq

/-- Arithmetic disproof of the inline parenthetical claim `∈ (0, 1)` in Proposition
`\label{lem-4-1}` (line 736): for valid positive smoothness and strong-convexity moduli
$L = \beta = 4$, $\gamma = \frac{\beta L}{L + \beta} = 2 \notin (0, 1)$. -/
theorem counterexample_gamma_in_unit_interval :
    ∃ β L : ℝ, 0 < β ∧ 0 < L ∧ ¬ ((β * L / (L + β)) ∈ Set.Ioo (0 : ℝ) 1) :=
  ⟨4, 4, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample to the literal unnormalized-sum contraction rate
$\gamma = \frac{\beta L}{L + \beta}$ in Proposition `\label{lem-4-1}` (`\eqref{eq-3-2}`, lines
733–743 of `arXiv:2302.08779`): on `directedThreeCycle` (`(G1)` and `(G2)`, asymmetric digraph) and
$d = 1$, take $f_0(x) = \frac{1}{2} x^2$ (sharp $L = 1$), $f_1 = f_2 = 0$ ($L = 1$), so
$f = \sum_{i = 0}^2 f_i = \frac{1}{2} x^2$ has sharp strong-convexity modulus $\beta = 1$ under
`\eqref{goal}`, $\gamma = \frac{\beta L}{L + \beta} = \frac{1}{2} \in (0, 1)$, and stepsize
$\alpha = \frac{1}{2} \in (0, \frac{2}{L + \beta}] = (0, 1]$. For synchronized initial state
$w(0) = (1, 1, 1)$ (while $w_* = 0$), both consensus perturbation terms in `\eqref{eq-3-2}` vanish
identically (`‖1_3 - 3π‖_π = 0` and `‖(W^∞ ⊗ I_1) w(0) - w(0)‖ = 0`), yet
$\|\bar w(1) - w_*\| = \frac{5}{6} > \frac{3}{4} = (1 - \gamma \alpha) \|\bar w(0) - w_*\|$. -/
theorem counterexample_lem_4_1_unnormalized_gamma :
    let G := directedThreeCycle
    let hG1 := directedThreeCycle_hasSelfLoops
    let hG2 := directedThreeCycle_isStronglyConnected
    let β : ℝ := 1
    let L : ℝ := 1
    let γ : ℝ := β * L / (L + β)
    let α : ℝ := 1 / 2
    ∃ (f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (w₀ : Fin 3 → EuclideanSpace ℝ (Fin 1))
      (hsc : StrongConvexOn univ β (totalObjective f)),
      (∀ i : Fin 3, HasLipschitzGrad L (f i) (g i)) ∧
      γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < α ∧ α ≤ 2 / (L + β) ∧
      let π := stationaryDist G hG1 hG2
      let wStar := minimizer (by norm_num : (0 : ℝ) < β) hsc
      let w := wSeq (pushWeightMatrix G) α g w₀
      (1 - γ * α + (α * L * invYSup G / (Fintype.card (Fin 3) : ℝ)) *
          piNorm π ((fun _ : Fin 3 ↦ (1 : ℝ)) - (Fintype.card (Fin 3) : ℝ) • π) *
          (sigmaW G hG1 hG2) ^ (0 : ℕ)) * ‖avgVec (w 0) - wStar‖ +
        (α * L * invYSup G / (Fintype.card (Fin 3) : ℝ)) *
          piKronNorm π (kronAct (limitMatrix π) (w 0) - w 0) +
        (α * L * invYSup G / (Fintype.card (Fin 3) : ℝ)) *
          piNorm π ((fun _ : Fin 3 ↦ (1 : ℝ)) - (Fintype.card (Fin 3) : ℝ) • π) *
          (sigmaW G hG1 hG2) ^ (0 : ℕ) * ‖wStar‖ <
      ‖avgVec (w 1) - wStar‖ := by
  intro G hG1 hG2 β L γ α
  let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun i x ↦ if i = 0 then (1 / 2 : ℝ) * ‖x - 0‖ ^ 2 else 0
  let g : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun i x ↦ if i = 0 then (1 : ℝ) • (x - 0) else 0
  have hf_smooth : ∀ i : Fin 3, HasLipschitzGrad L (f i) (g i) := by
    intro i
    fin_cases i
    · simpa [f, g, L] using hasLipschitzGrad_shifted_quad (d := 1) (by norm_num : (0 : ℝ) ≤ 1) 0
    · simpa [f, g, L] using hasLipschitzGrad_linear_inner (d := 1) (by norm_num : (0 : ℝ) ≤ 1) 0
    · simpa [f, g, L] using hasLipschitzGrad_linear_inner (d := 1) (by norm_num : (0 : ℝ) ≤ 1) 0
  have hsc : StrongConvexOn univ β (totalObjective f) := by
    rw [strongConvexOn_iff_convex]
    have h0 : ConvexOn ℝ univ
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x - 0‖ ^ 2 - (β / 2) * ‖x‖ ^ 2) := by
      rw [← strongConvexOn_iff_convex]
      simpa [β] using strongConvexOn_shifted_quad (d := 1) 1 0
    refine h0.congr fun x _ ↦ ?_
    simp [totalObjective_apply, f]
  have hwStar0 : minimizer (by norm_num : (0 : ℝ) < β) hsc = 0 := by
    symm
    refine eq_minimizer_of_isMinOn (by norm_num : (0 : ℝ) < β) hsc fun x _ ↦ ?_
    change totalObjective f 0 ≤ totalObjective f x
    simp only [totalObjective_apply, Fin.sum_univ_three, Fin.isValue, f, sub_zero, norm_zero,
      ↓reduceIte, Fin.reduceEq]
    nlinarith [sq_nonneg ‖x‖]
  let oneVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let w₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ oneVec
  refine ⟨f, g, w₀, hsc, hf_smooth, by norm_num [γ, β, L], by norm_num [α],
    by norm_num [α, L, β], ?_⟩
  intro π wStar w
  have hπ_eq : π = fun _ : Fin 3 ↦ (1 : ℝ) / 3 := stationaryDist_threeCycle_eq
  have hones_sub : ((fun _ : Fin 3 ↦ (1 : ℝ)) - (Fintype.card (Fin 3) : ℝ) • π) = 0 := by
    ext i
    simp [hπ_eq]
  have hpiNorm_zero :
      piNorm π ((fun _ : Fin 3 ↦ (1 : ℝ)) - (Fintype.card (Fin 3) : ℝ) • π) = 0 := by
    rw [hones_sub, piNorm_def, piInner_def]
    simp
  have hone_norm : ‖oneVec‖ = 1 := by
    have hsq : ‖oneVec‖ ^ 2 = 1 := by simp [oneVec, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg oneVec]
  have hw0_eq : w 0 = w₀ := rfl
  have havg0 : avgVec (w 0) = oneVec := by
    rw [hw0_eq, avgVec_def]
    ext k
    fin_cases k
    simp [w₀, oneVec]
  have hkron0 : kronAct (limitMatrix π) (w 0) - w 0 = 0 := by
    rw [kronAct_limitMatrix, havg0, hw0_eq]
    ext i k
    fin_cases k
    simp [hπ_eq, w₀, oneVec]
  have hpiKron_zero : piKronNorm π (kronAct (limitMatrix π) (w 0) - w 0) = 0 := by
    rw [hkron0]
    exact piKronNorm_zero π
  have havg1 : avgVec (w 1) = (5 / 6 : ℝ) • oneVec := by
    dsimp only [w]
    rw [avgVec_wSeq_succ hG1, wSeq_zero]
    have havg_w0 : avgVec w₀ = oneVec := by
      rw [avgVec_def]
      ext k; fin_cases k; simp [w₀, oneVec]
    rw [havg_w0]
    ext k
    fin_cases k
    simp [zSeq_apply, w₀, g, oneVec, α]
    norm_num
  have hwStar_eq : wStar = 0 := hwStar0
  have hnorm0 : ‖avgVec (w 0) - wStar‖ = 1 := by
    rw [havg0, hwStar_eq, sub_zero, hone_norm]
  have hnorm1 : ‖avgVec (w 1) - wStar‖ = 5 / 6 := by
    rw [havg1, hwStar_eq, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), hone_norm,
      mul_one]
  rw [hpiNorm_zero, hpiKron_zero, hnorm0, hnorm1, hwStar_eq, norm_zero]
  norm_num [γ, β, L, α]

/-! ### 5. Counterexample 3: Theorem `thm-2-5` (`\eqref{eq-2-16}`) without $\rho < 1$ -/

/-- Directed 4-cycle with self-loops on `Fin 4` (`i → i` and `i → i + 1`): asymmetric
(non-undirected) strongly connected digraph satisfying `(G1)` and `(G2)`, with stationary
distribution $\pi = \frac{1}{4} 1_4$, $\delta = 1$, and $\sigma_W \ge \frac{1}{\sqrt{2}}$. -/
def directedFourCycle : Digraph (Fin 4) where
  Adj i j := i = j ∨ j = i + 1

theorem directedFourCycle_hasSelfLoops : HasSelfLoops directedFourCycle :=
  fun _ ↦ Or.inl rfl

theorem directedFourCycle_isStronglyConnected : IsStronglyConnected directedFourCycle := by
  have h01 : directedFourCycle.Adj 0 1 := Or.inr rfl
  have h12 : directedFourCycle.Adj 1 2 := Or.inr rfl
  have h23 : directedFourCycle.Adj 2 3 := Or.inr rfl
  have h30 : directedFourCycle.Adj 3 0 := Or.inr rfl
  intro i j
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact ((Relation.ReflTransGen.single h01).tail h12).tail h23
  · exact ((Relation.ReflTransGen.single h12).tail h23).tail h30
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h12
  · exact (Relation.ReflTransGen.single h12).tail h23
  · exact (Relation.ReflTransGen.single h23).tail h30
  · exact ((Relation.ReflTransGen.single h23).tail h30).tail h01
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h23
  · exact Relation.ReflTransGen.single h30
  · exact (Relation.ReflTransGen.single h30).tail h01
  · exact ((Relation.ReflTransGen.single h30).tail h01).tail h12
  · exact Relation.ReflTransGen.refl

private lemma outDeg_fourCycle (i : Fin 4) : outDeg directedFourCycle i = 2 := by
  fin_cases i
  · dsimp
    have h : outNeighbors directedFourCycle 0 = {0, 1} := by
      ext j; rw [mem_outNeighbors]; fin_cases j <;> simp [directedFourCycle]
    rw [outDeg_def, h]; decide
  · dsimp
    have h : outNeighbors directedFourCycle 1 = {1, 2} := by
      ext j; rw [mem_outNeighbors]; fin_cases j <;> simp [directedFourCycle]
    rw [outDeg_def, h]; decide
  · dsimp
    have h : outNeighbors directedFourCycle 2 = {2, 3} := by
      ext j; rw [mem_outNeighbors]; fin_cases j <;> simp [directedFourCycle]
    rw [outDeg_def, h]; decide
  · dsimp
    have h : outNeighbors directedFourCycle 3 = {3, 0} := by
      ext j; rw [mem_outNeighbors]; fin_cases j <;> simp [directedFourCycle]
    rw [outDeg_def, h]; decide

private lemma pushWeightMatrix_fourCycle_entries :
    pushWeightMatrix directedFourCycle 0 0 = 1 / 2 ∧
    pushWeightMatrix directedFourCycle 0 1 = 0 ∧
    pushWeightMatrix directedFourCycle 0 2 = 0 ∧
    pushWeightMatrix directedFourCycle 0 3 = 1 / 2 ∧
    pushWeightMatrix directedFourCycle 1 0 = 1 / 2 ∧
    pushWeightMatrix directedFourCycle 1 1 = 1 / 2 ∧
    pushWeightMatrix directedFourCycle 1 2 = 0 ∧
    pushWeightMatrix directedFourCycle 1 3 = 0 ∧
    pushWeightMatrix directedFourCycle 2 0 = 0 ∧
    pushWeightMatrix directedFourCycle 2 1 = 1 / 2 ∧
    pushWeightMatrix directedFourCycle 2 2 = 1 / 2 ∧
    pushWeightMatrix directedFourCycle 2 3 = 0 ∧
    pushWeightMatrix directedFourCycle 3 0 = 0 ∧
    pushWeightMatrix directedFourCycle 3 1 = 0 ∧
    pushWeightMatrix directedFourCycle 3 2 = 1 / 2 ∧
    pushWeightMatrix directedFourCycle 3 3 = 1 / 2 := by
  have ha00 : directedFourCycle.Adj 0 0 := Or.inl rfl
  have ha01 : directedFourCycle.Adj 0 1 := Or.inr rfl
  have ha11 : directedFourCycle.Adj 1 1 := Or.inl rfl
  have ha12 : directedFourCycle.Adj 1 2 := Or.inr rfl
  have ha22 : directedFourCycle.Adj 2 2 := Or.inl rfl
  have ha23 : directedFourCycle.Adj 2 3 := Or.inr rfl
  have ha33 : directedFourCycle.Adj 3 3 := Or.inl rfl
  have ha30 : directedFourCycle.Adj 3 0 := Or.inr rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pushWeightMatrix_apply_of_adj ha00, outDeg_fourCycle]; norm_num
  · exact pushWeightMatrix_apply_of_not_adj (by simp [directedFourCycle])
  · exact pushWeightMatrix_apply_of_not_adj (by simp [directedFourCycle])
  · rw [pushWeightMatrix_apply_of_adj ha30, outDeg_fourCycle]; norm_num
  · rw [pushWeightMatrix_apply_of_adj ha01, outDeg_fourCycle]; norm_num
  · rw [pushWeightMatrix_apply_of_adj ha11, outDeg_fourCycle]; norm_num
  · exact pushWeightMatrix_apply_of_not_adj (by simp [directedFourCycle])
  · exact pushWeightMatrix_apply_of_not_adj (by simp [directedFourCycle])
  · exact pushWeightMatrix_apply_of_not_adj (by simp [directedFourCycle])
  · rw [pushWeightMatrix_apply_of_adj ha12, outDeg_fourCycle]; norm_num
  · rw [pushWeightMatrix_apply_of_adj ha22, outDeg_fourCycle]; norm_num
  · exact pushWeightMatrix_apply_of_not_adj (by simp [directedFourCycle])
  · exact pushWeightMatrix_apply_of_not_adj (by simp [directedFourCycle])
  · exact pushWeightMatrix_apply_of_not_adj (by simp [directedFourCycle])
  · rw [pushWeightMatrix_apply_of_adj ha23, outDeg_fourCycle]; norm_num
  · rw [pushWeightMatrix_apply_of_adj ha33, outDeg_fourCycle]; norm_num

private lemma stationaryDist_fourCycle_eq :
    stationaryDist directedFourCycle
      directedFourCycle_hasSelfLoops directedFourCycle_isStronglyConnected =
      fun _ : Fin 4 ↦ (1 : ℝ) / 4 := by
  let hG1 := directedFourCycle_hasSelfLoops
  let hG2 := directedFourCycle_isStronglyConnected
  let q : Fin 4 → ℝ := fun _ ↦ (1 : ℝ) / 4
  have hq_sum : ∑ i : Fin 4, q i = 1 := by
    rw [Fin.sum_univ_four]
    norm_num [q]
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ :=
    pushWeightMatrix_fourCycle_entries
  have hWq : pushWeightMatrix directedFourCycle *ᵥ q = q := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, q]
    fin_cases i
    · dsimp; rw [h00, h01, h02, h03]; norm_num
    · dsimp; rw [h10, h11, h12, h13]; norm_num
    · dsimp; rw [h20, h21, h22, h23]; norm_num
    · dsimp; rw [h30, h31, h32, h33]; norm_num
  exact stationaryDist_unique hG1 hG2 hq_sum hWq

private lemma sigmaW_fourCycle_sq_ge_half :
    (1 / 2 : ℝ) ≤ (sigmaW directedFourCycle
      directedFourCycle_hasSelfLoops directedFourCycle_isStronglyConnected) ^ 2 := by
  let hG1 := directedFourCycle_hasSelfLoops
  let hG2 := directedFourCycle_isStronglyConnected
  obtain ⟨hπ, -, -⟩ := stationaryDist_spec hG1 hG2
  have hπ_eq : stationaryDist directedFourCycle hG1 hG2 = fun _ : Fin 4 ↦ (1 : ℝ) / 4 :=
    stationaryDist_fourCycle_eq
  let v : Fin 4 → ℝ := ![1, 0, -1, 0]
  have hv_sq : piNorm (stationaryDist directedFourCycle hG1 hG2) v ^ 2 = 8 := by
    rw [piNorm_sq hπ, Fin.sum_univ_four, hπ_eq]
    simp [v]
    norm_num
  obtain ⟨h00, -, h02, -, h10, -, h12, -, h20, -, h22, -, h30, -, h32, -⟩ :=
    pushWeightMatrix_fourCycle_entries
  have hWv_sq :
      piNorm (stationaryDist directedFourCycle hG1 hG2)
        ((pushWeightMatrix directedFourCycle -
            limitMatrix (stationaryDist directedFourCycle hG1 hG2)) *ᵥ v) ^ 2 = 4 := by
    rw [piNorm_sq hπ, Fin.sum_univ_four]
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, limitMatrix_apply,
      Fin.sum_univ_four, Fin.isValue, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [h00, h02, h10, h12, h20, h22, h30, h32, hπ_eq]
    norm_num
  have hmul := piNorm_mulVec_le hπ
    (pushWeightMatrix directedFourCycle -
      limitMatrix (stationaryDist directedFourCycle hG1 hG2)) v
  rw [← sigmaW_def] at hmul
  have hsq_le :
      piNorm (stationaryDist directedFourCycle hG1 hG2)
          ((pushWeightMatrix directedFourCycle -
              limitMatrix (stationaryDist directedFourCycle hG1 hG2)) *ᵥ v) ^ 2 ≤
        (sigmaW directedFourCycle hG1 hG2) ^ 2 *
          piNorm (stationaryDist directedFourCycle hG1 hG2) v ^ 2 := by
    have := mul_self_le_mul_self
      (piNorm_nonneg (stationaryDist directedFourCycle hG1 hG2) _) hmul
    nlinarith
  rw [hWv_sq, hv_sq] at hsq_le
  linarith

private lemma ySeq_fourCycle_eq_one (t : ℕ) (i : Fin 4) :
    ySeq (pushWeightMatrix directedFourCycle) t i = 1 := by
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ :=
    pushWeightMatrix_fourCycle_entries
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    simp only [ySeq_succ, Matrix.mulVec, dotProduct, ih, mul_one, Fin.sum_univ_four]
    fin_cases i
    · dsimp; rw [h00, h01, h02, h03]; norm_num
    · dsimp; rw [h10, h11, h12, h13]; norm_num
    · dsimp; rw [h20, h21, h22, h23]; norm_num
    · dsimp; rw [h30, h31, h32, h33]; norm_num

/-- Counterexample to the literal statement of Theorem `\label{thm-2-5}` (`\eqref{eq-2-16}`, lines
529–532 of `arXiv:2302.08779`) without the subcriticality hypothesis $\rho < 1$:
on `directedFourCycle` (`(G1)` and `(G2)`) and $d = 2$, let
$f_i(x_1, x_2) = \frac{1}{8} x_1^2 + 4 x_2^2$ (`L = 8`, `avgObjective f` is
$\frac{1}{4}$-strongly convex and `totalObjective f` is $1$-strongly convex, $w_* = 0$). With
stepsize $\alpha = \frac{2}{9}$ satisfying $\alpha \le \frac{2}{L + \beta_{\mathrm{avg}}}
= \frac{8}{33}$ (and $\alpha \le \frac{2}{L + \beta_{\mathrm{tot}}} = \frac{2}{9}$ as well as
$\alpha \le \frac{2 n}{n L + \beta_{\mathrm{tot}}} = \frac{8}{33}$) and antisymmetric initial state
$w_0 = (e_0, 0, -e_0, 0)$, the average $\bar w(t) = 0 = w_*$ vanishes identically for **every**
$t \in \mathbb{N}$ (so $A_t = 0 \le R = 1$ holds for all $t \ge 0$), yet $\rho > 1$
(`1 - \rho < 0`) and `\eqref{eq-2-16}` fails already at $t = 0$. -/
theorem counterexample_thm_2_5_missing_rho_lt_one :
    let G := directedFourCycle
    let hG1 := directedFourCycle_hasSelfLoops
    let hG2 := directedFourCycle_isStronglyConnected
    let L : ℝ := 8
    let α : ℝ := 2 / 9
    let R : ℝ := 1
    ∃ (f : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w₀ : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (hsc_avg : StrongConvexOn univ (1 / 4) (avgObjective f))
      (hsc_tot : StrongConvexOn univ 1 (totalObjective f)),
      (∀ i : Fin 4, HasLipschitzGrad L (f i) (g i)) ∧
      0 < α ∧ α ≤ 2 / (L + 1 / 4) ∧ α ≤ 2 / (L + 1) ∧
      α ≤ 2 * (Fintype.card (Fin 4) : ℝ) / ((Fintype.card (Fin 4) : ℝ) * L + 1) ∧
      (∀ t : ℕ,
        avgErrorSeq (pushWeightMatrix G) α g w₀
          (minimizer (by norm_num : (0 : ℝ) < 1 / 4) hsc_avg) t ≤ R) ∧
      (∀ t : ℕ,
        avgErrorSeq (pushWeightMatrix G) α g w₀
          (minimizer (by norm_num : (0 : ℝ) < 1) hsc_tot) t ≤ R) ∧
      1 < rhoRate G hG1 hG2 α L ∧
      let wStar := minimizer (by norm_num : (0 : ℝ) < 1 / 4) hsc_avg
      let barR := barRadius G hG1 hG2 L R g wStar
      let B := consensusErrorSeq G hG1 hG2 α g w₀
      (rhoRate G hG1 hG2 α L) ^ (0 : ℕ) * B 0 +
        α * sigmaW G hG1 hG2 * barR / (1 - rhoRate G hG1 hG2 α L) < B 0 := by
  intro G hG1 hG2 L α R
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (1 / 8 : ℝ) * ‖x‖ ^ 2 + (31 / 8 : ℝ) * ⟪e1, x⟫_ℝ ^ 2
  let g₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (1 / 4 : ℝ) • x + ((31 / 4 : ℝ) * ⟪e1, x⟫_ℝ) • e1
  let f : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ f₀
  let g : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ g₀
  have he1_inner : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪e1, z⟫_ℝ = z.ofLp 1 := by
    intro z
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e1]
  have hf₀_smooth : HasLipschitzGrad L f₀ g₀ := by
    rw [hasLipschitzGrad_iff]
    refine ⟨by norm_num [L], fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd_norm := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 8 : ℝ)
      have hd_proj := HasDerivAt.comp_hasFDerivAt x (hasDerivAt_pow 2 ⟪e1, x⟫_ℝ)
        (ContinuousLinearMap.hasFDerivAt (innerSL ℝ e1))
      have hd_comb := hd_norm.add (hd_proj.const_smul (31 / 8 : ℝ))
      have hfun := hd_comb.congr_of_eventuallyEq (f := f₀)
        (Filter.Eventually.of_forall fun _ ↦ rfl)
      refine hfun.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, innerSL_apply_apply, map_add, map_smul,
        nsmul_eq_mul, smul_eq_mul, g₀]
      ring
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [g₀, he1_inner, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
        e1, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, L]
      nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0), sq_nonneg (x.ofLp 1 - y.ofLp 1)]
  have hf₀_sc : StrongConvexOn univ (1 / 4) f₀ := by
    rw [strongConvexOn_iff_convex]
    have hrem : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₀ x - (1 / 4) / 2 * ‖x‖ ^ 2) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ (31 / 8 : ℝ) * ⟪e1, x⟫_ℝ ^ 2 := by
      ext x
      simp only [f₀]
      ring
    rw [hrem]
    have hsq_conv : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hnonneg : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hid : (a * u + b * v) ^ 2 =
          (a + b) * (a * u ^ 2 + b * v ^ 2) - a * b * (u - v) ^ 2 := by ring
      rw [hid, hab, one_mul]
      linarith
    have hcomp := hsq_conv.comp_linearMap (innerSL ℝ e1).toLinearMap
    simpa [Function.comp_def] using hcomp.smul (by norm_num : (0 : ℝ) ≤ 31 / 8)
  have hsc_avg : StrongConvexOn univ (1 / 4) (avgObjective f) := by
    rw [strongConvexOn_iff_convex]
    have h0 : ConvexOn ℝ univ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₀ x - (1 / 4) / 2 * ‖x‖ ^ 2) := by
      rwa [← strongConvexOn_iff_convex]
    refine h0.congr fun x _ ↦ ?_
    simp [avgObjective_apply, f]
  have hsc_tot : StrongConvexOn univ 1 (totalObjective f) := by
    rw [strongConvexOn_iff_convex]
    have h0 : ConvexOn ℝ univ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₀ x - (1 / 4) / 2 * ‖x‖ ^ 2) := by
      rwa [← strongConvexOn_iff_convex]
    have hsmul := h0.smul (by norm_num : (0 : ℝ) ≤ 4)
    refine hsmul.congr fun x _ ↦ ?_
    simp [totalObjective_apply, f]
    ring
  have hf₀_nonneg : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ f₀ x := fun x ↦ by
    dsimp [f₀]
    positivity
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀]
  have hwStar_avg : minimizer (by norm_num : (0 : ℝ) < 1 / 4) hsc_avg = 0 := by
    symm
    refine eq_minimizer_of_isMinOn (by norm_num : (0 : ℝ) < 1 / 4) hsc_avg fun x _ ↦ ?_
    change avgObjective f 0 ≤ avgObjective f x
    rw [avgObjective_apply, avgObjective_apply]
    simp only [f, hf₀_zero, Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hf₀_nonneg x)
  have hwStar_tot : minimizer (by norm_num : (0 : ℝ) < 1) hsc_tot = 0 := by
    symm
    refine eq_minimizer_of_isMinOn (by norm_num : (0 : ℝ) < 1) hsc_tot fun x _ ↦ ?_
    change totalObjective f 0 ≤ totalObjective f x
    rw [totalObjective_apply, totalObjective_apply]
    simp only [f, hf₀_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ hf₀_nonneg x
  let w₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e0, 0, -e0, 0]
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ :=
    pushWeightMatrix_fourCycle_entries
  have hanti : ∀ t : ℕ,
      let w := wSeq (pushWeightMatrix directedFourCycle) α g w₀ t
      w 2 = -w 0 ∧ w 3 = -w 1 := by
    intro t
    induction t with
    | zero => simp [w₀]
    | succ t ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hg_odd : ∀ u : EuclideanSpace ℝ (Fin 2), g₀ (-u) = -g₀ u := by
        intro u
        dsimp [g₀]
        rw [inner_neg_right, mul_neg, neg_smul, smul_neg]
        abel
      have hz_anti0 : zSeq (pushWeightMatrix directedFourCycle) α g w₀ t 2 =
          -zSeq (pushWeightMatrix directedFourCycle) α g w₀ t 0 := by
        simp [zSeq_apply, ySeq_fourCycle_eq_one, ih0]
      have hz_anti1 : zSeq (pushWeightMatrix directedFourCycle) α g w₀ t 3 =
          -zSeq (pushWeightMatrix directedFourCycle) α g w₀ t 1 := by
        simp [zSeq_apply, ySeq_fourCycle_eq_one, ih1]
      have hx0 : xSeq (pushWeightMatrix directedFourCycle) α g w₀ t 2 =
          -xSeq (pushWeightMatrix directedFourCycle) α g w₀ t 0 := by
        simp only [xSeq_eq_wSeq_sub, Pi.sub_apply, Pi.smul_apply, stackedGrad_apply, g]
        rw [ih0, hz_anti0, hg_odd, smul_neg, sub_neg_eq_add]
        abel
      have hx1 : xSeq (pushWeightMatrix directedFourCycle) α g w₀ t 3 =
          -xSeq (pushWeightMatrix directedFourCycle) α g w₀ t 1 := by
        simp only [xSeq_eq_wSeq_sub, Pi.sub_apply, Pi.smul_apply, stackedGrad_apply, g]
        rw [ih1, hz_anti1, hg_odd, smul_neg, sub_neg_eq_add]
        abel
      dsimp only [wSeq_succ]
      constructor
      · rw [kronAct_apply, kronAct_apply, Fin.sum_univ_four,
          Fin.sum_univ_four, h20, h21, h22, h23, h00, h01, h02, h03, hx0, hx1]
        simp only [zero_smul, smul_neg, zero_add, add_zero]
        abel
      · rw [kronAct_apply, kronAct_apply, Fin.sum_univ_four,
          Fin.sum_univ_four, h30, h31, h32, h33, h10, h11, h12, h13, hx0, hx1]
        simp only [zero_smul, smul_neg, zero_add, add_zero]
        abel
  have havg_zero : ∀ t : ℕ, avgVec (wSeq (pushWeightMatrix G) α g w₀ t) = 0 := by
    intro t
    obtain ⟨h0, h1⟩ := hanti t
    rw [avgVec_def, Fin.sum_univ_four]
    dsimp [G]
    rw [h0, h1]
    have hsum0 : wSeq (pushWeightMatrix directedFourCycle) α g w₀ t 0 +
        wSeq (pushWeightMatrix directedFourCycle) α g w₀ t 1 +
        -wSeq (pushWeightMatrix directedFourCycle) α g w₀ t 0 +
        -wSeq (pushWeightMatrix directedFourCycle) α g w₀ t 1 = 0 := by abel
    rw [hsum0, smul_zero]
  have hA_avg_le : ∀ t : ℕ,
      avgErrorSeq (pushWeightMatrix G) α g w₀
        (minimizer (by norm_num : (0 : ℝ) < 1 / 4) hsc_avg) t ≤ R := by
    intro t
    rw [avgErrorSeq_def, havg_zero t, hwStar_avg, sub_zero, norm_zero]
    norm_num [R]
  have hA_tot_le : ∀ t : ℕ,
      avgErrorSeq (pushWeightMatrix G) α g w₀
        (minimizer (by norm_num : (0 : ℝ) < 1) hsc_tot) t ≤ R := by
    intro t
    rw [avgErrorSeq_def, havg_zero t, hwStar_tot, sub_zero, norm_zero]
    norm_num [R]
  have hσ_ge : (7 / 10 : ℝ) ≤ sigmaW G hG1 hG2 := by
    have hsq : (7 / 10 : ℝ) ^ 2 ≤ (sigmaW G hG1 hG2) ^ 2 := by
      dsimp [G, hG1, hG2]
      linarith [sigmaW_fourCycle_sq_ge_half]
    exact (sq_le_sq₀ (by norm_num) (sigmaW_nonneg hG1 hG2)).mp hsq
  have hρ_gt_one : 1 < rhoRate G hG1 hG2 α L := by
    rw [rhoRate_def]
    have hδ_ge : 1 ≤ invYSup G := one_le_invYSup hG1 hG2
    have hfac : (25 / 9 : ℝ) ≤ 1 + α * L * invYSup G := by
      have hm : (16 / 9 : ℝ) ≤ α * L * invYSup G := by
        dsimp [α, L]
        linarith
      linarith
    have hprod : (7 / 10 : ℝ) * (25 / 9) ≤ sigmaW G hG1 hG2 * (1 + α * L * invYSup G) :=
      mul_le_mul hσ_ge hfac (by norm_num) (sigmaW_nonneg hG1 hG2)
    have hgt : (1 : ℝ) < (7 / 10) * (25 / 9) := by norm_num
    exact hgt.trans_le hprod
  refine ⟨f, g, w₀, hsc_avg, hsc_tot, fun _ ↦ hf₀_smooth, by norm_num [α],
    by norm_num [α, L], by norm_num [α, L], by norm_num [α, L],
    hA_avg_le, hA_tot_le, hρ_gt_one, ?_⟩
  intro wStar barR B
  have hbarR_pos : 0 < barR := by
    dsimp only [barR]
    rw [barRadius_def]
    have hD1 : 0 < constD1 G hG1 hG2 := constD1_pos hG1 hG2
    have hD2 : 0 ≤ constD2 G hG1 hG2 L g wStar :=
      constD2_nonneg hG1 hG2 (by norm_num [L]) g wStar
    have hL : (0 : ℝ) < L := by norm_num [L]
    have hR : (0 : ℝ) < R := by norm_num [R]
    linarith [mul_pos (mul_pos hL hD1) hR]
  have hσ_pos : 0 < sigmaW G hG1 hG2 := lt_of_lt_of_le (by norm_num) hσ_ge
  have hα_pos : 0 < α := by norm_num [α]
  have hnum_pos : 0 < α * sigmaW G hG1 hG2 * barR := by positivity
  have hden_neg : 1 - rhoRate G hG1 hG2 α L < 0 := sub_neg.mpr hρ_gt_one
  have hquot_neg : α * sigmaW G hG1 hG2 * barR / (1 - rhoRate G hG1 hG2 α L) < 0 :=
    div_neg_of_pos_of_neg hnum_pos hden_neg
  rw [pow_zero, one_mul]
  linarith

end Papers.arxiv_2302_08779
