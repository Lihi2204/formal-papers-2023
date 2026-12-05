module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yanxi Chen, Yu Huang, Yuejie Chi,
   H. Vincent Poor, Yuxin Chen, "Fast Computation of Optimal Transport via Entropy-Regularized
   Extragradient Methods", arXiv:2301.13006, https://arxiv.org/abs/2301.13006v2, DOI:
   https://doi.org/10.1137/23m1581443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
public import TauCeti.Data.Matrix.EntropicTransport

/-!
# Primal, Penalized, and Entropy-Regularized Minimax OT Formulations

Formalization under standard Lean axioms of the optimization problem hierarchy and saddle-point
optimality framework of Li, Chen, Huang, Chi, Poor, and Chen, *Fast Computation of Optimal
Transport via Entropy-Regularized Extragradient Methods* (`arXiv:2301.13006`,
`arXiv:2301.13006`):

1. **Primal optimal transport and row-scaled parameterization**: `otCost`, `rowScaledMatrix`,
   `otMinCost`, existence of optimal plans (`exists_isMinOn_otCost`) via
   `Matrix.isCompact_setOf_nonneg_hasMarginals` and `Matrix.hasMarginals_mul_mul_inv`, and
   exact row-stochastic decomposition `exists_isProbDist_rowScaledMatrix_eq`.
2. **$\ell_1$-penalized unconstrained simplex problem**: `penalizedObj` and optimality transfer
   (`otCost_add_two_mul_l1_le_of_penalizedObj_le`,
   `otCost_add_two_mul_l1_le_of_penalizedObj_le_sInf`).
3. **Bilinear minimax reformulation**: `bilinearGame`, upper bound and exact $\ell_1$-attainment
   (`bilinearGame_le_penalizedObj`, `exists_isProbDist_bilinearGame_eq_penalizedObj`,
   `sSup_bilinearGame_eq_penalizedObj`), saddle-point existence and strong minimax duality via
   `GameTheory.exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn`.
4. **Entropy-regularized game and approximation gap**: `regGame` built on
   `InformationTheory.finiteShannonEntropy`, $1$-strong convexity of `-finiteShannonEntropy` wrt
   `GameTheory.l1NormVec` via `GameTheory.isStronglyConvexWrt_l1NormVec_shiftedNegEntropy`, uniform
   approximation gap `abs_regGame_sub_bilinearGame_le`, saddle-point existence, uniqueness, and
   translation bounds (`regGame_saddle_sub_penalizedObj_le`,
   `otCost_add_two_mul_l1_le_of_isSaddlePointOn_regGame`).
5. **First-order softmax optimality**: exact Boltzmann-softmax characterizations of saddle-point
   strategies (`isSaddlePointOn_regGame_mu_eq_softmax`, `isSaddlePointOn_regGame_p_eq_softmax`)
   and strictly positive saddle-point existence `exists_isSaddlePointOn_regGame_pos_softmax`.
6. **Binary `Fin 2` witnesses**: active nontrivial positive and sharpness witnesses on `Fin 2`.

## Main declarations

* `Papers.arxiv_2301_13006.otCost`, `Papers.arxiv_2301_13006.otCost_sub_le`,
  `Papers.arxiv_2301_13006.rowScaledMatrix`, `Papers.arxiv_2301_13006.otMinCost`,
  `Papers.arxiv_2301_13006.exists_isMinOn_otCost`,
  `Papers.arxiv_2301_13006.exists_isProbDist_rowScaledMatrix_eq`
* `Papers.arxiv_2301_13006.penalizedObj`,
  `Papers.arxiv_2301_13006.otCost_add_two_mul_l1_le_of_penalizedObj_le`,
  `Papers.arxiv_2301_13006.otCost_add_two_mul_l1_le_of_penalizedObj_le_sInf`
* `Papers.arxiv_2301_13006.bilinearGame`,
  `Papers.arxiv_2301_13006.bilinearGame_le_penalizedObj`,
  `Papers.arxiv_2301_13006.exists_isProbDist_bilinearGame_eq_penalizedObj`,
  `Papers.arxiv_2301_13006.sSup_bilinearGame_eq_penalizedObj`,
  `Papers.arxiv_2301_13006.exists_isSaddlePointOn_bilinearGame`,
  `Papers.arxiv_2301_13006.maximinValue_bilinearGame_eq_minimaxValue`
* `Papers.arxiv_2301_13006.regGame`,
  `Papers.arxiv_2301_13006.abs_regGame_sub_bilinearGame_le`,
  `Papers.arxiv_2301_13006.exists_isSaddlePointOn_regGame`,
  `Papers.arxiv_2301_13006.maximinValue_regGame_eq_minimaxValue`,
  `Papers.arxiv_2301_13006.eq_of_isSaddlePointOn_regGame`,
  `Papers.arxiv_2301_13006.regGame_saddle_sub_penalizedObj_le`,
  `Papers.arxiv_2301_13006.otCost_add_two_mul_l1_le_of_isSaddlePointOn_regGame`
* `Papers.arxiv_2301_13006.isSaddlePointOn_regGame_mu_eq_softmax`,
  `Papers.arxiv_2301_13006.isSaddlePointOn_regGame_p_eq_softmax`,
  `Papers.arxiv_2301_13006.exists_isSaddlePointOn_regGame_pos_softmax`

## Source correspondence

Anchored to `arXiv:2301.13006`:
* `intro.tex` (, lines 22–28): `otCost`, `otMinCost`,
  `exists_isMinOn_otCost`.
* `algorithm.tex` (, , lines 18–52):
  `rowScaledMatrix`, `sum_rowScaledMatrix_row`, `otCost_rowScaledMatrix`,
  `exists_isProbDist_rowScaledMatrix_eq`.
* `algorithm.tex` (, , lines 66–87):
  `penalizedObj`, `otCost_add_two_mul_l1_le_of_penalizedObj_le`,
  `otCost_add_two_mul_l1_le_of_penalizedObj_le_sInf`.
* `algorithm.tex` (, ,
  , , lines 193–218):
  `bilinearGame`, `bilinearGame_eq`, `bilinearGame_le_penalizedObj`,
  `exists_isProbDist_bilinearGame_eq_penalizedObj`, `sSup_bilinearGame_eq_penalizedObj`,
  `exists_isSaddlePointOn_bilinearGame`, `maximinValue_bilinearGame_eq_minimaxValue`,
  `minimaxValue_bilinearGame_eq_sInf_penalizedObj`.
* `algorithm.tex` (, ,
  lines 230–239, 535–545): `regGame`, `abs_regGame_sub_bilinearGame_le`,
  `exists_isSaddlePointOn_regGame`, `maximinValue_regGame_eq_minimaxValue`.
* `analysis.tex` (, , lines 250–272):
  `regGame_saddle_sub_penalizedObj_le`, `otCost_add_two_mul_l1_le_of_isSaddlePointOn_regGame`.
* `proofs.tex` (, lines 12–16):
  `isSaddlePointOn_regGame_mu_eq_softmax`, `isSaddlePointOn_regGame_p_eq_softmax`,
  `exists_isSaddlePointOn_regGame_pos_softmax`.

## Formalization Notes

* `analysis.tex`, line 261: writes the
  row-marginal residual `$\|\bm{P}^{\star,\mathsf{reg}}\bm{1}-\bm{c}\|_1$` on the left-hand side of
  the identity with `$f(\{\bm{p}_i^{\star,\mathsf{reg}}\}, \{\overline{\bm{\mu}}_j^{\star}\})$`
  instead of the column-marginal residual `$(\bm{P}^{\star,\mathsf{reg}})^{\top}\bm{1}-\bm{c}$`
  (repaired here by `regGame_saddle_sub_penalizedObj_le` and witnessed by
  `exists_regGame_saddle_rowSum_l1_ne_penalizedObj` in `ParamVerify.lean`), and lines 251, 263–269
  index `$\{\bm{\mu}_j\}_{i=1}^n$` rather than `$\{\bm{\mu}_j\}_{j=1}^n$`. Similarly,
  `algorithm.tex`, line 75 omits `$+\,\varepsilon$` (included in line 81) and lines 80, 83 write
  `$r_i \sum_{i=1}^n \widehat{\bm{p}}_i$` for `$\sum_{i=1}^n r_i \widehat{\bm{p}}_i$`.
-/

@[expose] public section

open Filter Set Topology InformationTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2301_13006

/-! ### 1. Primal optimal transport and row-scaled parameterization -/

section RowScaled

variable {ι κ : Type*}

/-- Row-scaled matrix construction `rowScaledMatrix r p` with `(i, j)`-entry `r i * p i j`. -/
def rowScaledMatrix (r : ι → ℝ) (p : ι → κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ r i * p i j

/-- Definitional equality for `rowScaledMatrix`. -/
theorem rowScaledMatrix_def (r : ι → ℝ) (p : ι → κ → ℝ) :
    rowScaledMatrix r p = Matrix.of fun i j ↦ r i * p i j := rfl

/-- Pointwise evaluation of `rowScaledMatrix`. -/
@[simp, grind =]
theorem rowScaledMatrix_apply (r : ι → ℝ) (p : ι → κ → ℝ) (i : ι) (j : κ) :
    rowScaledMatrix r p i j = r i * p i j := rfl

/-- Nonnegativity of `rowScaledMatrix r p` when `r` and `p` are pointwise nonnegative. -/
theorem rowScaledMatrix_nonneg {r : ι → ℝ} {p : ι → κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i j, 0 ≤ p i j) (i : ι) (j : κ) :
    0 ≤ rowScaledMatrix r p i j := mul_nonneg (hr i) (hp i j)

/-- Row sum of `rowScaledMatrix r p` at row `i` equals `r i` when `∑ j, p i j = 1`. -/
theorem sum_rowScaledMatrix_row [Fintype κ] {r : ι → ℝ} {p : ι → κ → ℝ}
    (hp : ∀ i, ∑ j, p i j = 1) (i : ι) :
    ∑ j, rowScaledMatrix r p i j = r i := by
  simp only [rowScaledMatrix_apply, ← Finset.mul_sum, hp i, mul_one]

/-- Column sum of `rowScaledMatrix r p` at column `j` equals `∑ i, r i * p i j`. -/
theorem sum_rowScaledMatrix_col [Fintype ι] (r : ι → ℝ) (p : ι → κ → ℝ) (j : κ) :
    ∑ i, rowScaledMatrix r p i j = ∑ i, r i * p i j := rfl

/-- Membership of `rowScaledMatrix r p` in `Matrix.transportPolytope r c` for nonnegative `r` and
row probability vectors `p i` is equivalent to matching the column marginals `c`. -/
theorem mem_transportPolytope_rowScaledMatrix [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {c : κ → ℝ} {p : ι → κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) :
    rowScaledMatrix r p ∈ Matrix.transportPolytope r c ↔ ∀ j, ∑ i, r i * p i j = c j := by
  rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
  exact ⟨fun h ↦ h.2.2, fun hcol ↦
    ⟨fun i j ↦ rowScaledMatrix_nonneg hr (fun i' j' ↦ (hp i').nonneg j') i j,
      fun i ↦ sum_rowScaledMatrix_row (fun i' ↦ (hp i').sum_eq_one) i, hcol⟩⟩

end RowScaled

section PrimalOT

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Primal optimal transport cost $\langle W, P \rangle = \sum_{i, j} W_{ij} P_{ij}$. -/
def otCost (W P : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, W i j * P i j

/-- Definitional equality for `otCost`. -/
theorem otCost_def (W P : Matrix ι κ ℝ) : otCost W P = ∑ i, ∑ j, W i j * P i j := rfl

/-- Continuity of `otCost W` in the transport plan `P`. -/
theorem continuous_otCost (W : Matrix ι κ ℝ) : Continuous (otCost W) := by
  have h : otCost W = fun P ↦ ∑ i, ∑ j, W i j * P i j := funext (otCost_def W)
  rw [h]; fun_prop

/-- $\ell^\infty$--$\ell^1$ Lipschitz bound
`|otCost W P - otCost W Q| ≤ ‖W‖ * ∑ i, ∑ j, |P i j - Q i j|`. -/
theorem otCost_sub_le (W P Q : Matrix ι κ ℝ) :
    |otCost W P - otCost W Q| ≤ ‖W‖ * ∑ i, ∑ j, |P i j - Q i j| := by
  have hsub : otCost W P - otCost W Q = ∑ i, ∑ j, W i j * (P i j - Q i j) := by
    simp only [otCost_def, ← Finset.sum_sub_distrib, mul_sub]
  rw [hsub]
  calc |∑ i, ∑ j, W i j * (P i j - Q i j)|
      ≤ ∑ i, |∑ j, W i j * (P i j - Q i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |W i j * (P i j - Q i j)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, |W i j| * |P i j - Q i j| :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ i, ∑ j, ‖W‖ * |P i j - Q i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (Real.norm_eq_abs (W i j) ▸ Matrix.norm_apply_le_norm W) (abs_nonneg _)
    _ = ‖W‖ * ∑ i, ∑ j, |P i j - Q i j| := by simp only [← Finset.mul_sum]

/-- Row-scaled evaluation of `otCost`:
`otCost W (rowScaledMatrix r p) = ∑ i, r i * ∑ j, W i j * p i j`. -/
theorem otCost_rowScaledMatrix (W : Matrix ι κ ℝ) (r : ι → ℝ) (p : ι → κ → ℝ) :
    otCost W (rowScaledMatrix r p) = ∑ i, r i * ∑ j, W i j * p i j := by
  simp only [otCost_def, rowScaledMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma transportPolytope_eq_setOf (r : ι → ℝ) (c : κ → ℝ) :
    Matrix.transportPolytope r c =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ P.HasMarginals r c} := by
  ext P; exact Matrix.mem_transportPolytope

/-- Compactness of `Matrix.transportPolytope r c`. -/
theorem isCompact_transportPolytope (r : ι → ℝ) (c : κ → ℝ) :
    IsCompact (Matrix.transportPolytope r c) := by
  rw [transportPolytope_eq_setOf]
  exact Matrix.isCompact_setOf_nonneg_hasMarginals r c

/-- Optimal value of the primal optimal transport problem over `Matrix.transportPolytope r c`. -/
noncomputable def otMinCost (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) : ℝ :=
  sInf (otCost W '' Matrix.transportPolytope r c)

/-- Definitional equality for `otMinCost`. -/
theorem otMinCost_def (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    otMinCost W r c = sInf (otCost W '' Matrix.transportPolytope r c) := rfl

/-- Every feasible plan `P ∈ Matrix.transportPolytope r c` bounds `otMinCost W r c` above. -/
theorem otMinCost_le_otCost {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope r c) : otMinCost W r c ≤ otCost W P :=
  csInf_le ((isCompact_transportPolytope r c).image (continuous_otCost W)).bddBelow
    (Set.mem_image_of_mem _ hP)

/-- Attainment of `otMinCost W r c` by any constrained minimizer in
`Matrix.transportPolytope r c`. -/
theorem otMinCost_eq_of_isMinOn {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope r c)
    (hmin : IsMinOn (otCost W) (Matrix.transportPolytope r c) P) :
    otMinCost W r c = otCost W P :=
  IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hP, fun _ ⟨_, hQ, hq⟩ ↦
    hq ▸ isMinOn_iff.mp hmin _ hQ⟩

/-- Nonemptiness of `Matrix.transportPolytope r c` for balanced nonnegative marginals `r, c`. -/
theorem nonempty_transportPolytope_of_nonneg {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hmass : ∑ i, r i = ∑ j, c j) :
    (Matrix.transportPolytope r c).Nonempty := by
  by_cases hpos : 0 < ∑ i, r i
  · exact ⟨Matrix.of fun i j ↦ r i * (c j * (∑ k, r k)⁻¹), Matrix.mem_transportPolytope.mpr
      ⟨fun i j ↦ mul_nonneg (hr i) (mul_nonneg (hc j) (inv_nonneg.mpr hpos.le)),
        Matrix.hasMarginals_mul_mul_inv hmass hpos.ne'⟩⟩
  · have hr0 : ∑ i, r i = 0 := le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun i _ ↦ hr i)
    have hc0 : ∑ j, c j = 0 := hmass.symm.trans hr0
    refine ⟨0, Matrix.mem_transportPolytope.mpr ⟨fun _ _ ↦ le_rfl,
      (Matrix.hasMarginals_def _ _ _).mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩⟩
    · have hi := Finset.single_le_sum (fun k _ ↦ hr k) (Finset.mem_univ i)
      simp only [Matrix.zero_apply, Finset.sum_const_zero]
      exact (le_antisymm (hi.trans_eq hr0) (hr i)).symm
    · have hj := Finset.single_le_sum (fun k _ ↦ hc k) (Finset.mem_univ j)
      simp only [Matrix.zero_apply, Finset.sum_const_zero]
      exact (le_antisymm (hj.trans_eq hc0) (hc j)).symm

/-- **Existence of an optimal transport plan**: for any real cost matrix `W` and balanced
nonnegative marginals `r, c`, `otCost W` attains its minimum on `Matrix.transportPolytope r c`. -/
theorem exists_isMinOn_otCost (W : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hmass : ∑ i, r i = ∑ j, c j) :
    ∃ P ∈ Matrix.transportPolytope r c,
      IsMinOn (otCost W) (Matrix.transportPolytope r c) P :=
  (isCompact_transportPolytope r c).exists_isMinOn
    (nonempty_transportPolytope_of_nonneg hr hc hmass) (continuous_otCost W).continuousOn

/-- **Row-stochastic simplex decomposition**: for `[Nonempty κ]`, every feasible transport plan
`P ∈ Matrix.transportPolytope r c` decomposes as `P = rowScaledMatrix r p` where each row `p i`
satisfies `ProbabilityTheory.IsProbDist`, choosing the uniform distribution whenever `r i = 0`. -/
theorem exists_isProbDist_rowScaledMatrix_eq [Nonempty κ] {r : ι → ℝ} {c : κ → ℝ}
    {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope r c) :
    ∃ p : ι → κ → ℝ, (∀ i, ProbabilityTheory.IsProbDist (p i)) ∧ rowScaledMatrix r p = P := by
  classical
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.mp hP
  obtain ⟨hrow, _⟩ := (Matrix.hasMarginals_def P r c).mp hPm
  refine ⟨fun i j ↦ if r i = 0 then (Fintype.card κ : ℝ)⁻¹ else P i j / r i,
    fun i ↦ ?_, ?_⟩
  · by_cases hri : r i = 0
    · simp only [hri, ↓reduceIte]; exact GameTheory.isProbDist_uniform
    · simp only [hri, ↓reduceIte]
      have hr_pos : 0 < r i := lt_of_le_of_ne
        (hrow i ▸ Finset.sum_nonneg fun j _ ↦ hP0 i j) (Ne.symm hri)
      refine ProbabilityTheory.isProbDist_iff.mpr
        ⟨fun j ↦ div_nonneg (hP0 i j) hr_pos.le, ?_⟩
      rw [← Finset.sum_div, hrow i, div_self hri]
  · ext i j; rw [rowScaledMatrix_apply]
    by_cases hri : r i = 0
    · simp only [hri, ↓reduceIte, zero_mul]
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hP0 i j').mp
        ((hrow i).trans hri) j (Finset.mem_univ j)).symm
    · simp only [hri, ↓reduceIte, mul_div_cancel₀ _ hri]

end PrimalOT

/-! ### 2. $\ell_1$-penalized simplex problem and optimality transfer -/

section PenalizedOT

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- $\ell_1$-penalized unconstrained simplex objective
$f_{\ell_1}(p) = \frac{1}{2}\langle W, \mathrm{rowScaledMatrix}\, r\, p\rangle +
\|W\|_\infty \left\|\sum_i r_i p_i - c\right\|_1$. -/
noncomputable def penalizedObj (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (p : ι → κ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * otCost W (rowScaledMatrix r p) +
    ‖W‖ * GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * p i j) - c)

/-- Definitional equality for `penalizedObj`. -/
theorem penalizedObj_def (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (p : ι → κ → ℝ) :
    penalizedObj W r c p = (1 / 2 : ℝ) * otCost W (rowScaledMatrix r p) +
      ‖W‖ * GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * p i j) - c) := rfl

/-- Continuity of `penalizedObj W r c` in `p`. -/
theorem continuous_penalizedObj (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    Continuous (penalizedObj W r c) := by
  have h : penalizedObj W r c = fun p ↦ (1 / 2 : ℝ) * (∑ i, ∑ j, W i j * (r i * p i j)) +
      ‖W‖ * ∑ j, |((fun j' ↦ ∑ i, r i * p i j') - c) j| :=
    funext fun p ↦ by
      simp only [penalizedObj_def, otCost_def, rowScaledMatrix_apply, GameTheory.l1NormVec_apply]
  rw [h]; fun_prop

/-- At a row-scaled decomposition `rowScaledMatrix r p = P` of a feasible transport plan
`P ∈ Matrix.transportPolytope r c`, the $\ell_1$-penalty term vanishes and
`penalizedObj W r c p = (1 / 2 : ℝ) * otCost W P`. -/
theorem penalizedObj_eq_half_otCost_of_mem_transportPolytope
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {p : ι → κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope r c) (hrow : rowScaledMatrix r p = P) :
    penalizedObj W r c p = (1 / 2 : ℝ) * otCost W P := by
  obtain ⟨_, hPm⟩ := Matrix.mem_transportPolytope.mp hP
  obtain ⟨_, hcol⟩ := (Matrix.hasMarginals_def P r c).mp hPm
  have hdiff : (fun j ↦ ∑ i, r i * p i j) - c = 0 := by
    ext j; simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    have hj : ∑ i, r i * p i j = ∑ i, P i j := Finset.sum_congr rfl fun i _ ↦ by
      simpa [rowScaledMatrix_apply] using congrFun (congrFun hrow i) j
    exact hj.trans (hcol j)
  rw [penalizedObj_def, hrow, hdiff, GameTheory.l1NormVec_zero, mul_zero, add_zero]

private lemma isCompact_pi_isProbDist {α β : Type*} [Fintype β] :
    IsCompact {p : α → β → ℝ | ∀ i, ProbabilityTheory.IsProbDist (p i)} := by
  have heq : {p : α → β → ℝ | ∀ i, ProbabilityTheory.IsProbDist (p i)} =
      Set.pi Set.univ fun _ : α ↦ {q : β → ℝ | ProbabilityTheory.IsProbDist q} := by
    ext p; simp
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ GameTheory.isCompact_isProbDist

private lemma convex_pi_isProbDist {α β : Type*} [Fintype β] :
    Convex ℝ {p : α → β → ℝ | ∀ i, ProbabilityTheory.IsProbDist (p i)} :=
  fun _ hp₁ _ hp₂ _ _ ha hb hab i ↦ GameTheory.convex_isProbDist (hp₁ i) (hp₂ i) ha hb hab

/-- **Optimality transfer for the $\ell_1$-penalized problem**: any $\varepsilon$-optimal row
probability family `p` for `penalizedObj W r c` against all feasible simplex competitors satisfies
`otCost W (rowScaledMatrix r p) + 2 * ‖W‖ * l1NormVec ((fun j ↦ ∑ i, r i * p i j) - c) ≤
otCost W PStar + 2 * ε` for every exact feasible plan `PStar ∈ Matrix.transportPolytope r c`. -/
theorem otCost_add_two_mul_l1_le_of_penalizedObj_le
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {p : ι → κ → ℝ} {PStar : Matrix ι κ ℝ} {ε : ℝ}
    (hPStar : PStar ∈ Matrix.transportPolytope r c)
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i))
    (hpen : ∀ q : ι → κ → ℝ, (∀ i, ProbabilityTheory.IsProbDist (q i)) →
      penalizedObj W r c p ≤ penalizedObj W r c q + ε) :
    otCost W (rowScaledMatrix r p) +
        2 * ‖W‖ * GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * p i j) - c) ≤
      otCost W PStar + 2 * ε := by
  have hle : penalizedObj W r c p ≤ (1 / 2 : ℝ) * otCost W PStar + ε := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · obtain ⟨_, hPm⟩ := Matrix.mem_transportPolytope.mp hPStar
      obtain ⟨_, hcol⟩ := (Matrix.hasMarginals_def PStar r c).mp hPm
      have hc0 : ∀ j, c j = 0 := fun j ↦ by simpa using (hcol j).symm
      have h0 : penalizedObj W r c p = 0 := by
        simp [penalizedObj_def, otCost_def, hc0, GameTheory.l1NormVec_apply]
      have hP0 : otCost W PStar = 0 := by simp [otCost_def]
      have hq : penalizedObj W r c p ≤ penalizedObj W r c p + ε := hpen p hp
      rw [h0, hP0]; linarith
    · have _ : Nonempty κ := (hp i₀).nonempty
      obtain ⟨pStar, hpStar, hrow⟩ := exists_isProbDist_rowScaledMatrix_eq hPStar
      have h1 := hpen pStar hpStar
      rwa [penalizedObj_eq_half_otCost_of_mem_transportPolytope hPStar hrow] at h1
  rw [penalizedObj_def] at hle; linarith

/-- Infimum formulation of `otCost_add_two_mul_l1_le_of_penalizedObj_le`: when
`penalizedObj W r c p ≤ sInf (penalizedObj W r c '' {q | ∀ i, IsProbDist (q i)}) + ε`, the same
cost-plus-penalty bound holds against every exact feasible plan
`PStar ∈ Matrix.transportPolytope r c`. -/
theorem otCost_add_two_mul_l1_le_of_penalizedObj_le_sInf
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {p : ι → κ → ℝ} {PStar : Matrix ι κ ℝ} {ε : ℝ}
    (hPStar : PStar ∈ Matrix.transportPolytope r c)
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i))
    (hpen : penalizedObj W r c p ≤
      sInf (penalizedObj W r c '' {q | ∀ i, ProbabilityTheory.IsProbDist (q i)}) + ε) :
    otCost W (rowScaledMatrix r p) +
        2 * ‖W‖ * GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * p i j) - c) ≤
      otCost W PStar + 2 * ε := by
  have hcomp : IsCompact (penalizedObj W r c '' {q | ∀ i, ProbabilityTheory.IsProbDist (q i)}) :=
    isCompact_pi_isProbDist.image (continuous_penalizedObj W r c)
  refine otCost_add_two_mul_l1_le_of_penalizedObj_le hPStar hp fun q hq ↦ ?_
  exact hpen.trans (add_le_add (csInf_le hcomp.bddBelow (Set.mem_image_of_mem _ hq)) le_rfl)

end PenalizedOT

/-! ### 3. Bilinear minimax reformulation -/

section BilinearMinimax

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Bilinear minimax objective
$f(p, \mu) = \frac{1}{2}\langle W, \mathrm{rowScaledMatrix}\, r\, p\rangle +
\sum_{j} (\mu_{j,+} - \mu_{j,-}) \left(\sum_i r_i p_{ij} - c_j\right)$,
with `Bool` encoding `{+, -}` (`true ↦ +`, `false ↦ -`). -/
noncomputable def bilinearGame (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (p : ι → κ → ℝ) (μ : κ → Bool → ℝ) : ℝ :=
  (1 / 2 : ℝ) * otCost W (rowScaledMatrix r p) +
    ∑ j, (μ j true - μ j false) * ((∑ i, r i * p i j) - c j)

/-- Definitional equality for `bilinearGame`. -/
theorem bilinearGame_def (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (p : ι → κ → ℝ) (μ : κ → Bool → ℝ) :
    bilinearGame W r c p μ = (1 / 2 : ℝ) * otCost W (rowScaledMatrix r p) +
      ∑ j, (μ j true - μ j false) * ((∑ i, r i * p i j) - c j) := rfl

/-- Expanded bilinear identity separating the column-marginal pairing and row-scaled interaction:
`bilinearGame W r c p μ = (1 / 2) * otCost W (rowScaledMatrix r p) -
∑ j, (μ j true - μ j false) * c j + ∑ i, ∑ j, r i * (μ j true - μ j false) * p i j`. -/
theorem bilinearGame_eq (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (p : ι → κ → ℝ) (μ : κ → Bool → ℝ) :
    bilinearGame W r c p μ = (1 / 2 : ℝ) * otCost W (rowScaledMatrix r p) -
      ∑ j, (μ j true - μ j false) * c j +
      ∑ i, ∑ j, r i * (μ j true - μ j false) * p i j := by
  rw [bilinearGame_def]
  have hsum : ∑ j, (μ j true - μ j false) * ((∑ i, r i * p i j) - c j) =
      (∑ i, ∑ j, r i * (μ j true - μ j false) * p i j) -
        ∑ j, (μ j true - μ j false) * c j := by
    have hsplit : ∀ j, (μ j true - μ j false) * ((∑ i, r i * p i j) - c j) =
        (∑ i, r i * (μ j true - μ j false) * p i j) - (μ j true - μ j false) * c j := fun j ↦ by
      rw [mul_sub, Finset.mul_sum]
      exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hsplit, Finset.sum_sub_distrib]; rw [Finset.sum_comm]
  linarith

/-- Continuity of `Function.uncurry (bilinearGame W r c)` on the full product space. -/
theorem continuous_bilinearGame (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    Continuous (Function.uncurry (bilinearGame W r c)) := by
  change Continuous (fun pμ : (ι → κ → ℝ) × (κ → Bool → ℝ) ↦
    (1 / 2 : ℝ) * otCost W (rowScaledMatrix r pμ.1) +
      ∑ j, (pμ.2 j true - pμ.2 j false) * ((∑ i, r i * pμ.1 i j) - c j))
  simp only [otCost_def, rowScaledMatrix_apply]; fun_prop

/-- Unnormalized upper bound: for every `μ` with `∀ j, ProbabilityTheory.IsProbDist (μ j)`,
`bilinearGame W r c p μ` is bounded above by `(1 / 2) * otCost W (rowScaledMatrix r p)` plus the
$\ell_1$ column-marginal residual. -/
theorem bilinearGame_le_half_otCost_add_l1 (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (p : ι → κ → ℝ) {μ : κ → Bool → ℝ} (hμ : ∀ j, ProbabilityTheory.IsProbDist (μ j)) :
    bilinearGame W r c p μ ≤ (1 / 2 : ℝ) * otCost W (rowScaledMatrix r p) +
      GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * p i j) - c) := by
  rw [bilinearGame_def, GameTheory.l1NormVec_apply]
  refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
  have hdiff_abs : |μ j true - μ j false| ≤ 1 := by
    have h1 := (hμ j).nonneg true; have h2 := (hμ j).nonneg false
    have hsum : μ j true + μ j false = 1 := by simpa [Fintype.sum_bool] using (hμ j).sum_eq_one
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc (μ j true - μ j false) * ((∑ i, r i * p i j) - c j)
      ≤ |(μ j true - μ j false) * ((∑ i, r i * p i j) - c j)| := le_abs_self _
    _ = |μ j true - μ j false| * |(∑ i, r i * p i j) - c j| := abs_mul _ _
    _ ≤ 1 * |(∑ i, r i * p i j) - c j| := mul_le_mul_of_nonneg_right hdiff_abs (abs_nonneg _)
    _ = |(fun j' ↦ ∑ i, r i * p i j') j - c j| := by simp

/-- Under `‖W‖ = 1`, `bilinearGame W r c p μ ≤ penalizedObj W r c p` for every `μ` with
`∀ j, ProbabilityTheory.IsProbDist (μ j)`. -/
theorem bilinearGame_le_penalizedObj {W : Matrix ι κ ℝ} (hW : ‖W‖ = 1)
    (r : ι → ℝ) (c : κ → ℝ) (p : ι → κ → ℝ) {μ : κ → Bool → ℝ}
    (hμ : ∀ j, ProbabilityTheory.IsProbDist (μ j)) :
    bilinearGame W r c p μ ≤ penalizedObj W r c p := by
  rw [penalizedObj_def, hW, one_mul]
  exact bilinearGame_le_half_otCost_add_l1 W r c p hμ

/-- Exact $\ell_1$ attainment for the unnormalized dual supremum over `μ`: there exists
`μOpt` with `∀ j, ProbabilityTheory.IsProbDist (μOpt j)` attaining
`(1 / 2) * otCost W (rowScaledMatrix r p) + l1NormVec ((fun j ↦ ∑ i, r i * p i j) - c)`. -/
theorem exists_isProbDist_bilinearGame_eq_half_otCost_add_l1
    (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (p : ι → κ → ℝ) :
    ∃ μOpt : κ → Bool → ℝ, (∀ j, ProbabilityTheory.IsProbDist (μOpt j)) ∧
      bilinearGame W r c p μOpt = (1 / 2 : ℝ) * otCost W (rowScaledMatrix r p) +
        GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * p i j) - c) := by
  let μOpt : κ → Bool → ℝ := fun j b ↦
    if c j ≤ ∑ i, r i * p i j then (if b then 1 else 0) else (if b then 0 else 1)
  refine ⟨μOpt, fun j ↦ ?_, ?_⟩
  · by_cases hj : c j ≤ ∑ i, r i * p i j
    · refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun b ↦ ?_, ?_⟩
      · cases b <;> simp [μOpt, hj]
      · simp [μOpt, hj]
    · refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun b ↦ ?_, ?_⟩
      · cases b <;> simp [μOpt, hj]
      · simp [μOpt, hj]
  · rw [bilinearGame_def, GameTheory.l1NormVec_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : c j ≤ ∑ i, r i * p i j
    · simp [μOpt, hj, abs_of_nonneg (sub_nonneg.mpr hj)]
    · simp [μOpt, hj, abs_of_neg (sub_neg.mpr (lt_of_not_ge hj))]

/-- Under `‖W‖ = 1`, there exists `μOpt` with `∀ j, ProbabilityTheory.IsProbDist (μOpt j)`
attaining `bilinearGame W r c p μOpt = penalizedObj W r c p`. -/
theorem exists_isProbDist_bilinearGame_eq_penalizedObj {W : Matrix ι κ ℝ} (hW : ‖W‖ = 1)
    (r : ι → ℝ) (c : κ → ℝ) (p : ι → κ → ℝ) :
    ∃ μOpt : κ → Bool → ℝ, (∀ j, ProbabilityTheory.IsProbDist (μOpt j)) ∧
      bilinearGame W r c p μOpt = penalizedObj W r c p := by
  obtain ⟨μOpt, hμOpt, heq⟩ := exists_isProbDist_bilinearGame_eq_half_otCost_add_l1 W r c p
  exact ⟨μOpt, hμOpt, by rw [heq, penalizedObj_def, hW, one_mul]⟩

/-- Exact variational equivalence: under `‖W‖ = 1`,
`sSup ((fun μ ↦ bilinearGame W r c p μ) '' {μ | ∀ j, IsProbDist (μ j)}) = penalizedObj W r c p`. -/
theorem sSup_bilinearGame_eq_penalizedObj {W : Matrix ι κ ℝ} (hW : ‖W‖ = 1)
    (r : ι → ℝ) (c : κ → ℝ) (p : ι → κ → ℝ) :
    sSup ((fun μ ↦ bilinearGame W r c p μ) ''
        {μ : κ → Bool → ℝ | ∀ j, ProbabilityTheory.IsProbDist (μ j)}) =
      penalizedObj W r c p := by
  obtain ⟨μOpt, hμOpt, heq⟩ := exists_isProbDist_bilinearGame_eq_penalizedObj hW r c p
  exact IsGreatest.csSup_eq ⟨⟨μOpt, hμOpt, heq⟩, by
    rintro _ ⟨μ, hμ, rfl⟩; exact bilinearGame_le_penalizedObj hW r c p hμ⟩

end BilinearMinimax

/-! ### 4. Regularized game `regGame` and translation bounds -/

section RegularizedGame

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma continuous_finiteShannonEntropy {α : Type*} [Fintype α] :
    Continuous (finiteShannonEntropy (X := α)) := by
  have h : finiteShannonEntropy (X := α) =
      fun q ↦ -∑ a, q a * Real.log (q a) :=
    funext finiteShannonEntropy_def
  rw [h]
  exact (continuous_finsetSum Finset.univ fun a _ ↦
    Real.continuous_mul_log.comp (continuous_apply a)).neg

private lemma isStronglyConvexWrt_neg_finiteShannonEntropy {α : Type*} [Fintype α] :
    TauCeti.IsStronglyConvexWrt {q : α → ℝ | ProbabilityTheory.IsProbDist q}
      GameTheory.l1NormVec 1 (fun q ↦ -finiteShannonEntropy q) := by
  have hsc := GameTheory.isStronglyConvexWrt_l1NormVec_shiftedNegEntropy (A := α)
  have heq : ∀ q : α → ℝ, -finiteShannonEntropy q =
      GameTheory.shiftedNegEntropy q - Real.log (Fintype.card α) := fun q ↦ by
    rw [finiteShannonEntropy_def, GameTheory.shiftedNegEntropy_apply]; ring
  refine ⟨hsc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy := hsc.2 hx hy ha hb hab
  simp only [heq]
  linear_combination hxy + Real.log (Fintype.card α) * hab

/-- Entropy-regularized minimax game objective
$F(p, \mu) = f(p, \mu) + \sum_j \tau_{\mu, j} \mathcal{H}(\mu_j) -
\sum_i \tau_{p, i} \mathcal{H}(p_i)$. -/
noncomputable def regGame (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (τp : ι → ℝ) (τμ : κ → ℝ) (p : ι → κ → ℝ) (μ : κ → Bool → ℝ) : ℝ :=
  bilinearGame W r c p μ + ∑ j, τμ j * finiteShannonEntropy (μ j) -
    ∑ i, τp i * finiteShannonEntropy (p i)

/-- Definitional equality for `regGame`. -/
theorem regGame_def (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (τp : ι → ℝ) (τμ : κ → ℝ) (p : ι → κ → ℝ) (μ : κ → Bool → ℝ) :
    regGame W r c τp τμ p μ =
      bilinearGame W r c p μ + ∑ j, τμ j * finiteShannonEntropy (μ j) -
        ∑ i, τp i * finiteShannonEntropy (p i) := rfl

/-- At zero regularization parameters `τp = 0, τμ = 0`, `regGame` reduces to `bilinearGame`. -/
@[simp, grind =]
theorem regGame_zero (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (p : ι → κ → ℝ) (μ : κ → Bool → ℝ) :
    regGame W r c 0 0 p μ = bilinearGame W r c p μ := by
  simp [regGame_def]

private lemma regGame_zero_eq (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    regGame W r c 0 0 = bilinearGame W r c := by
  ext p μ; exact regGame_zero W r c p μ

/-- Continuity of `Function.uncurry (regGame W r c τp τμ)` on the full product space. -/
theorem continuous_regGame (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (τp : ι → ℝ) (τμ : κ → ℝ) :
    Continuous (Function.uncurry (regGame W r c τp τμ)) := by
  change Continuous (fun pμ : (ι → κ → ℝ) × (κ → Bool → ℝ) ↦
    Function.uncurry (bilinearGame W r c) pμ +
      ∑ j, τμ j * finiteShannonEntropy (pμ.2 j) -
      ∑ i, τp i * finiteShannonEntropy (pμ.1 i))
  have h1 := continuous_bilinearGame W r c
  have h2 : Continuous (fun pμ : (ι → κ → ℝ) × (κ → Bool → ℝ) ↦
      ∑ j, τμ j * finiteShannonEntropy (pμ.2 j)) :=
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul
      (continuous_finiteShannonEntropy.comp ((continuous_apply j).comp continuous_snd))
  have h3 : Continuous (fun pμ : (ι → κ → ℝ) × (κ → Bool → ℝ) ↦
      ∑ i, τp i * finiteShannonEntropy (pμ.1 i)) :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
      (continuous_finiteShannonEntropy.comp ((continuous_apply i).comp continuous_fst))
  exact (h1.add h2).sub h3

/-- **Uniform regularization gap bound**: for nonnegative
`τp`, `τμ` and feasible simplex strategies `p`, `μ`,
`|regGame W r c τp τμ p μ - bilinearGame W r c p μ| ≤ ∑ j, τμ j * log 2 + ∑ i, τp i * log |κ|`. -/
theorem abs_regGame_sub_bilinearGame_le (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    {τp : ι → ℝ} {τμ : κ → ℝ} (hτp : ∀ i, 0 ≤ τp i) (hτμ : ∀ j, 0 ≤ τμ j)
    {p : ι → κ → ℝ} {μ : κ → Bool → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i))
    (hμ : ∀ j, ProbabilityTheory.IsProbDist (μ j)) :
    |regGame W r c τp τμ p μ - bilinearGame W r c p μ| ≤
      ∑ j, τμ j * Real.log 2 + ∑ i, τp i * Real.log (Fintype.card κ) := by
  have hdiff : regGame W r c τp τμ p μ - bilinearGame W r c p μ =
      (∑ j, τμ j * finiteShannonEntropy (μ j)) -
        ∑ i, τp i * finiteShannonEntropy (p i) := by
    rw [regGame_def]; ring
  rw [hdiff, abs_le]
  have hμ_nn : 0 ≤ ∑ j, τμ j * finiteShannonEntropy (μ j) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hτμ j) (finiteShannonEntropy_nonneg (hμ j))
  have hμ_ub : ∑ j, τμ j * finiteShannonEntropy (μ j) ≤
      ∑ j, τμ j * Real.log 2 :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (by simpa [Fintype.card_bool] using finiteShannonEntropy_le_log_card (hμ j))
      (hτμ j)
  have hp_nn : 0 ≤ ∑ i, τp i * finiteShannonEntropy (p i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hτp i) (finiteShannonEntropy_nonneg (hp i))
  have hp_ub : ∑ i, τp i * finiteShannonEntropy (p i) ≤
      ∑ i, τp i * Real.log (Fintype.card κ) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (finiteShannonEntropy_le_log_card (hp i)) (hτp i)
  exact ⟨by linarith, by linarith⟩

private lemma bilinearGame_combo_left (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    {p₁ p₂ : ι → κ → ℝ} (μ : κ → Bool → ℝ) {a b : ℝ} (hab : a + b = 1) :
    bilinearGame W r c (a • p₁ + b • p₂) μ =
      a * bilinearGame W r c p₁ μ + b * bilinearGame W r c p₂ μ := by
  simp only [bilinearGame_def, otCost_def, rowScaledMatrix_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have h1 : ∑ i, ∑ j, W i j * (r i * (a * p₁ i j + b * p₂ i j)) =
      a * (∑ i, ∑ j, W i j * (r i * p₁ i j)) + b * (∑ i, ∑ j, W i j * (r i * p₂ i j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinner : ∀ j, (∑ i, r i * (a * p₁ i j + b * p₂ i j)) - c j =
      a * ((∑ i, r i * p₁ i j) - c j) + b * ((∑ i, r i * p₂ i j) - c j) := fun j ↦ by
    have hsum : ∑ i, r i * (a * p₁ i j + b * p₂ i j) =
        a * ∑ i, r i * p₁ i j + b * ∑ i, r i * p₂ i j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; linear_combination c j * hab
  have h2 : ∑ j, (μ j true - μ j false) * ((∑ i, r i * (a * p₁ i j + b * p₂ i j)) - c j) =
      a * (∑ j, (μ j true - μ j false) * ((∑ i, r i * p₁ i j) - c j)) +
        b * (∑ j, (μ j true - μ j false) * ((∑ i, r i * p₂ i j) - c j)) := by
    simp_rw [hinner]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  linarith

private lemma bilinearGame_combo_right (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (p : ι → κ → ℝ) {μ₁ μ₂ : κ → Bool → ℝ} {a b : ℝ} (hab : a + b = 1) :
    bilinearGame W r c p (a • μ₁ + b • μ₂) =
      a * bilinearGame W r c p μ₁ + b * bilinearGame W r c p μ₂ := by
  simp only [bilinearGame_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc : (1 / 2 : ℝ) * otCost W (rowScaledMatrix r p) =
      a * ((1 / 2 : ℝ) * otCost W (rowScaledMatrix r p)) +
        b * ((1 / 2 : ℝ) * otCost W (rowScaledMatrix r p)) := by
    linear_combination -((1 / 2 : ℝ) * otCost W (rowScaledMatrix r p)) * hab
  have h2 : ∑ j, (a * μ₁ j true + b * μ₂ j true - (a * μ₁ j false + b * μ₂ j false)) *
        ((∑ i, r i * p i j) - c j) =
      a * (∑ j, (μ₁ j true - μ₁ j false) * ((∑ i, r i * p i j) - c j)) +
        b * (∑ j, (μ₂ j true - μ₂ j false) * ((∑ i, r i * p i j) - c j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma convexOn_regGame_left (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    {τp : ι → ℝ} (hτp : ∀ i, 0 ≤ τp i) (τμ : κ → ℝ) (μ : κ → Bool → ℝ) :
    ConvexOn ℝ {p : ι → κ → ℝ | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      (fun p ↦ regGame W r c τp τμ p μ) := by
  refine ⟨convex_pi_isProbDist, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hbil := bilinearGame_combo_left W r c (p₁ := p₁) (p₂ := p₂) μ hab
  have hconst : ∑ j, τμ j * finiteShannonEntropy (μ j) =
      a * ∑ j, τμ j * finiteShannonEntropy (μ j) +
        b * ∑ j, τμ j * finiteShannonEntropy (μ j) := by
    linear_combination -(∑ j, τμ j * finiteShannonEntropy (μ j)) * hab
  have hconv := (isStronglyConvexWrt_neg_finiteShannonEntropy (α := κ)).convexOn zero_le_one
  have hent : -∑ i, τp i * finiteShannonEntropy ((a • p₁ + b • p₂) i) ≤
      a * (-∑ i, τp i * finiteShannonEntropy (p₁ i)) +
        b * (-∑ i, τp i * finiteShannonEntropy (p₂ i)) := by
    simp only [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hconv.2 (hp₁ i) (hp₂ i) ha hb hab
    simp only [smul_eq_mul] at hi
    have hmul := mul_le_mul_of_nonneg_left hi (hτp i)
    change -(τp i * finiteShannonEntropy (a • p₁ i + b • p₂ i)) ≤ _
    linarith
  simp only [regGame_def, smul_eq_mul]; linarith

private lemma concaveOn_regGame_right (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (τp : ι → ℝ) {τμ : κ → ℝ} (hτμ : ∀ j, 0 ≤ τμ j) (p : ι → κ → ℝ) :
    ConcaveOn ℝ {μ : κ → Bool → ℝ | ∀ j, ProbabilityTheory.IsProbDist (μ j)}
      (fun μ ↦ regGame W r c τp τμ p μ) := by
  refine ⟨convex_pi_isProbDist, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦ ?_⟩
  have hbil := bilinearGame_combo_right W r c p (μ₁ := μ₁) (μ₂ := μ₂) hab
  have hconst : ∑ i, τp i * finiteShannonEntropy (p i) =
      a * ∑ i, τp i * finiteShannonEntropy (p i) +
        b * ∑ i, τp i * finiteShannonEntropy (p i) := by
    linear_combination -(∑ i, τp i * finiteShannonEntropy (p i)) * hab
  have hconc := (strictConcaveOn_finiteShannonEntropy (X := Bool)).concaveOn
  have hent : a * ∑ j, τμ j * finiteShannonEntropy (μ₁ j) +
        b * ∑ j, τμ j * finiteShannonEntropy (μ₂ j) ≤
      ∑ j, τμ j * finiteShannonEntropy ((a • μ₁ + b • μ₂) j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := hconc.2 (hμ₁ j).nonneg (hμ₂ j).nonneg ha hb hab
    simp only [smul_eq_mul] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (hτμ j)
    change _ ≤ τμ j * finiteShannonEntropy (a • μ₁ j + b • μ₂ j)
    linarith
  simp only [regGame_def, smul_eq_mul]; linarith

/-- **Saddle-point existence and strong minimax duality for `regGame`**: for `[Nonempty κ]` and
nonnegative regularization parameters `0 ≤ τp`, `0 ≤ τμ`, `regGame W r c τp τμ` admits a saddle
point `(pStar, μStar)` attaining both `maximinValue` and `minimaxValue`. -/
theorem exists_isSaddlePointOn_and_value_regGame [Nonempty κ]
    (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) {τp : ι → ℝ} {τμ : κ → ℝ}
    (hτp : ∀ i, 0 ≤ τp i) (hτμ : ∀ j, 0 ≤ τμ j) :
    ∃ p ∈ {p : ι → κ → ℝ | ∀ i, ProbabilityTheory.IsProbDist (p i)},
      ∃ μ ∈ {μ : κ → Bool → ℝ | ∀ j, ProbabilityTheory.IsProbDist (μ j)},
        IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
          {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) p μ ∧
          GameTheory.maximinValue {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
            {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) =
            regGame W r c τp τμ p μ ∧
          regGame W r c τp τμ p μ =
            GameTheory.minimaxValue {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
              {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) :=
  GameTheory.exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn
    ⟨fun _ _ ↦ (Fintype.card κ : ℝ)⁻¹, fun _ ↦ GameTheory.isProbDist_uniform⟩
    isCompact_pi_isProbDist
    ⟨fun _ _ ↦ (2 : ℝ)⁻¹, fun _ ↦ GameTheory.isProbDist_uniform (A := Bool)⟩
    isCompact_pi_isProbDist
    (continuous_regGame W r c τp τμ).continuousOn
    (fun μ _ ↦ (convexOn_regGame_left W r c hτp τμ μ).quasiconvexOn)
    (fun p _ ↦ (concaveOn_regGame_right W r c τp hτμ p).quasiconcaveOn)

/-- **Saddle-point existence for `regGame`**: under `[Nonempty κ]` and `0 ≤ τp`, `0 ≤ τμ`,
`regGame W r c τp τμ` admits a feasible saddle point on the product simplex. -/
theorem exists_isSaddlePointOn_regGame [Nonempty κ]
    (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) {τp : ι → ℝ} {τμ : κ → ℝ}
    (hτp : ∀ i, 0 ≤ τp i) (hτμ : ∀ j, 0 ≤ τμ j) :
    ∃ p ∈ {p : ι → κ → ℝ | ∀ i, ProbabilityTheory.IsProbDist (p i)},
      ∃ μ ∈ {μ : κ → Bool → ℝ | ∀ j, ProbabilityTheory.IsProbDist (μ j)},
        IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
          {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) p μ := by
  obtain ⟨p, hp, μ, hμ, hs, -⟩ := exists_isSaddlePointOn_and_value_regGame W r c hτp hτμ
  exact ⟨p, hp, μ, hμ, hs⟩

/-- **Strong minimax duality for `regGame`**: under `[Nonempty κ]` and `0 ≤ τp`, `0 ≤ τμ`,
`maximinValue` equals `minimaxValue` for `regGame W r c τp τμ`. -/
theorem maximinValue_regGame_eq_minimaxValue [Nonempty κ]
    (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) {τp : ι → ℝ} {τμ : κ → ℝ}
    (hτp : ∀ i, 0 ≤ τp i) (hτμ : ∀ j, 0 ≤ τμ j) :
    GameTheory.maximinValue {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
        {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) =
      GameTheory.minimaxValue {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
        {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) := by
  obtain ⟨_, _, _, _, _, h₁, h₂⟩ := exists_isSaddlePointOn_and_value_regGame W r c hτp hτμ
  exact h₁.trans h₂

/-- **Saddle-point existence for `bilinearGame`**: under `[Nonempty κ]`, `bilinearGame W r c`
admits a feasible saddle point. -/
theorem exists_isSaddlePointOn_bilinearGame [Nonempty κ]
    (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    ∃ p ∈ {p : ι → κ → ℝ | ∀ i, ProbabilityTheory.IsProbDist (p i)},
      ∃ μ ∈ {μ : κ → Bool → ℝ | ∀ j, ProbabilityTheory.IsProbDist (μ j)},
        IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
          {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (bilinearGame W r c) p μ := by
  rw [← regGame_zero_eq]
  exact exists_isSaddlePointOn_regGame W r c (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

/-- **von Neumann minimax duality for `bilinearGame`**: under `[Nonempty κ]`, `maximinValue` equals
`minimaxValue` for `bilinearGame W r c`. -/
theorem maximinValue_bilinearGame_eq_minimaxValue [Nonempty κ]
    (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    GameTheory.maximinValue {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
        {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (bilinearGame W r c) =
      GameTheory.minimaxValue {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
        {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (bilinearGame W r c) := by
  rw [← regGame_zero_eq]
  exact maximinValue_regGame_eq_minimaxValue W r c (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

/-- Equivalence of the minimax value of `bilinearGame` and the minimum of `penalizedObj` when
`‖W‖ = 1`. -/
theorem minimaxValue_bilinearGame_eq_sInf_penalizedObj {W : Matrix ι κ ℝ} (hW : ‖W‖ = 1)
    (r : ι → ℝ) (c : κ → ℝ) :
    GameTheory.minimaxValue {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
        {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (bilinearGame W r c) =
      sInf (penalizedObj W r c '' {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}) := by
  rw [GameTheory.minimaxValue_def]
  exact congrArg sInf (Set.image_congr fun p _ ↦ sSup_bilinearGame_eq_penalizedObj hW r c p)

private lemma regGame_sub_left_eval (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (τp : ι → ℝ) (τμ : κ → ℝ) (p p' : ι → κ → ℝ) (μ : κ → Bool → ℝ) :
    regGame W r c τp τμ p' μ - regGame W r c τp τμ p μ =
      (∑ i, ∑ j, (p' i j - p i j) * (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false)))) +
        ∑ i, τp i * (-finiteShannonEntropy (p' i) - (-finiteShannonEntropy (p i))) := by
  simp only [regGame_def, bilinearGame_eq, otCost_rowScaledMatrix, Finset.mul_sum]
  have hlin : (∑ i, ∑ j, (1 / 2 : ℝ) * (r i * (W i j * p' i j)) +
        ∑ i, ∑ j, r i * (μ j true - μ j false) * p' i j) -
      (∑ i, ∑ j, (1 / 2 : ℝ) * (r i * (W i j * p i j)) +
        ∑ i, ∑ j, r i * (μ j true - μ j false) * p i j) =
      ∑ i, ∑ j, (p' i j - p i j) * (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false))) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hent : -(∑ i, τp i * finiteShannonEntropy (p' i)) -
      (-(∑ i, τp i * finiteShannonEntropy (p i))) =
      ∑ i, τp i * (-finiteShannonEntropy (p' i) - (-finiteShannonEntropy (p i))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma regGame_sub_right_eval (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (τp : ι → ℝ) (τμ : κ → ℝ) (p : ι → κ → ℝ) (μ μ' : κ → Bool → ℝ) :
    regGame W r c τp τμ p μ - regGame W r c τp τμ p μ' =
      (∑ j, ((μ j true - μ j false) - (μ' j true - μ' j false)) * ((∑ i, r i * p i j) - c j)) +
        ∑ j, τμ j * (-finiteShannonEntropy (μ' j) - (-finiteShannonEntropy (μ j))) := by
  simp only [regGame_def, bilinearGame_def]
  have hlin : ∑ j, (μ j true - μ j false) * ((∑ i, r i * p i j) - c j) -
      ∑ j, (μ' j true - μ' j false) * ((∑ i, r i * p i j) - c j) =
      ∑ j, ((μ j true - μ j false) - (μ' j true - μ' j false)) * ((∑ i, r i * p i j) - c j) := by
    simp only [← Finset.sum_sub_distrib, sub_mul]
  have hent : ∑ j, τμ j * finiteShannonEntropy (μ j) - ∑ j, τμ j * finiteShannonEntropy (μ' j) =
      ∑ j, τμ j * (-finiteShannonEntropy (μ' j) - (-finiteShannonEntropy (μ j))) := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma regGame_quadratic_growth_left {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {τp : ι → ℝ} {τμ : κ → ℝ} (hτp : ∀ i, 0 ≤ τp i)
    {p p' : ι → κ → ℝ} {μ : κ → Bool → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i))
    (hp' : ∀ i, ProbabilityTheory.IsProbDist (p' i))
    (hmin : ∀ q : ι → κ → ℝ, (∀ i, ProbabilityTheory.IsProbDist (q i)) →
      regGame W r c τp τμ p μ ≤ regGame W r c τp τμ q μ) :
    ∑ i, (τp i / 2) * GameTheory.l1NormVec (p' i - p i) ^ 2 ≤
      regGame W r c τp τμ p' μ - regGame W r c τp τμ p μ := by
  classical
  have hgrowth_i : ∀ i : ι, (τp i / 2) * GameTheory.l1NormVec (p' i - p i) ^ 2 ≤
      (∑ j, (p' i j - p i j) * (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false)))) +
        τp i * (-finiteShannonEntropy (p' i) - (-finiteShannonEntropy (p i))) := by
    intro i
    let φ : (κ → ℝ) → ℝ := fun q ↦
      (∑ j, q j * (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false)))) +
        τp i * (-finiteShannonEntropy q)
    let L : (κ → ℝ) →ₗ[ℝ] ℝ :=
      ∑ j : κ, (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false))) • LinearMap.proj j
    have hL : ∀ q : κ → ℝ, L q =
        ∑ j, q j * (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false))) := fun q ↦ by
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hsc0 : TauCeti.IsStronglyConvexWrt {q : κ → ℝ | ProbabilityTheory.IsProbDist q}
        GameTheory.l1NormVec 0 (L : (κ → ℝ) → ℝ) :=
      TauCeti.isStronglyConvexWrt_zero_iff.mpr (L.convexOn GameTheory.convex_isProbDist)
    have hsc_tot := hsc0.add
      ((isStronglyConvexWrt_neg_finiteShannonEntropy (α := κ)).const_mul (hτp i))
    rw [zero_add, mul_one] at hsc_tot
    have hsc_φ : TauCeti.IsStronglyConvexWrt {q : κ → ℝ | ProbabilityTheory.IsProbDist q}
        GameTheory.l1NormVec (τp i) φ :=
      ⟨hsc_tot.1, fun x hx y hy a b ha hb hab ↦ by
        simpa only [φ, hL] using hsc_tot.2 hx hy ha hb hab⟩
    have hmin_φ : IsMinOn φ {q : κ → ℝ | ProbabilityTheory.IsProbDist q} (p i) := by
      intro q hq
      have hupd : ∀ i', ProbabilityTheory.IsProbDist (Function.update p i q i') := fun i' ↦ by
        rcases eq_or_ne i' i with rfl | hne
        · simpa [Function.update_self] using hq
        · simpa [Function.update_of_ne hne] using hp i'
      have hreg := sub_nonneg.mpr (hmin (Function.update p i q) hupd)
      rw [regGame_sub_left_eval] at hreg
      have hsingle : (∑ i', ∑ j, (Function.update p i q i' j - p i' j) *
            (r i' * ((1 / 2 : ℝ) * W i' j + (μ j true - μ j false)))) +
          ∑ i', τp i' * (-finiteShannonEntropy (Function.update p i q i') -
            (-finiteShannonEntropy (p i'))) = φ q - φ (p i) := by
        rw [Finset.sum_eq_single i _ (by simp), Finset.sum_eq_single i _ (by simp)]
        · simp only [φ, Function.update_self]
          have hsub : ∑ j, (q j - p i j) *
                (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false))) =
              (∑ j, q j * (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false)))) -
                ∑ j, p i j * (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false))) := by
            simp only [← Finset.sum_sub_distrib, sub_mul]
          rw [hsub]; ring
        · intro i' _ hne; simp [Function.update_of_ne hne]
        · intro i' _ hne; simp [Function.update_of_ne hne]
      rw [hsingle] at hreg; exact sub_nonneg.mp hreg
    have hquad := GameTheory.mul_sq_le_sub_of_isStronglyConvexWrt_isMinOn
      hsc_φ GameTheory.l1NormVec_neg (hp i) hmin_φ (hp' i)
    have hφ_eq : φ (p' i) - φ (p i) =
        (∑ j, (p' i j - p i j) * (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false)))) +
          τp i * (-finiteShannonEntropy (p' i) - (-finiteShannonEntropy (p i))) := by
      have hsub : ∑ j, (p' i j - p i j) *
            (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false))) =
          (∑ j, p' i j * (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false)))) -
            ∑ j, p i j * (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false))) := by
        simp only [← Finset.sum_sub_distrib, sub_mul]
      rw [hsub]; simp only [φ]; ring
    linarith
  calc ∑ i, (τp i / 2) * GameTheory.l1NormVec (p' i - p i) ^ 2
      ≤ ∑ i, ((∑ j, (p' i j - p i j) *
            (r i * ((1 / 2 : ℝ) * W i j + (μ j true - μ j false)))) +
          τp i * (-finiteShannonEntropy (p' i) - (-finiteShannonEntropy (p i)))) :=
        Finset.sum_le_sum fun i _ ↦ hgrowth_i i
    _ = regGame W r c τp τμ p' μ - regGame W r c τp τμ p μ := by
        rw [Finset.sum_add_distrib, regGame_sub_left_eval]

private lemma regGame_quadratic_growth_right {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {τp : ι → ℝ} {τμ : κ → ℝ} (hτμ : ∀ j, 0 ≤ τμ j)
    {p : ι → κ → ℝ} {μ μ' : κ → Bool → ℝ}
    (hμ : ∀ j, ProbabilityTheory.IsProbDist (μ j))
    (hμ' : ∀ j, ProbabilityTheory.IsProbDist (μ' j))
    (hmax : ∀ ν : κ → Bool → ℝ, (∀ j, ProbabilityTheory.IsProbDist (ν j)) →
      regGame W r c τp τμ p ν ≤ regGame W r c τp τμ p μ) :
    ∑ j, (τμ j / 2) * GameTheory.l1NormVec (μ' j - μ j) ^ 2 ≤
      regGame W r c τp τμ p μ - regGame W r c τp τμ p μ' := by
  classical
  have hgrowth_j : ∀ j : κ, (τμ j / 2) * GameTheory.l1NormVec (μ' j - μ j) ^ 2 ≤
      ((μ j true - μ j false) - (μ' j true - μ' j false)) * ((∑ i, r i * p i j) - c j) +
        τμ j * (-finiteShannonEntropy (μ' j) - (-finiteShannonEntropy (μ j))) := by
    intro j
    let d : ℝ := (∑ i, r i * p i j) - c j
    let ψ : (Bool → ℝ) → ℝ := fun q ↦ -(q true - q false) * d + τμ j * (-finiteShannonEntropy q)
    let L : (Bool → ℝ) →ₗ[ℝ] ℝ := (-d) • LinearMap.proj true + d • LinearMap.proj false
    have hL : ∀ q : Bool → ℝ, L q = -(q true - q false) * d := fun q ↦ by
      simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      ring
    have hsc0 : TauCeti.IsStronglyConvexWrt {q : Bool → ℝ | ProbabilityTheory.IsProbDist q}
        GameTheory.l1NormVec 0 (L : (Bool → ℝ) → ℝ) :=
      TauCeti.isStronglyConvexWrt_zero_iff.mpr (L.convexOn GameTheory.convex_isProbDist)
    have hsc_tot := hsc0.add
      ((isStronglyConvexWrt_neg_finiteShannonEntropy (α := Bool)).const_mul (hτμ j))
    rw [zero_add, mul_one] at hsc_tot
    have hsc_ψ : TauCeti.IsStronglyConvexWrt {q : Bool → ℝ | ProbabilityTheory.IsProbDist q}
        GameTheory.l1NormVec (τμ j) ψ :=
      ⟨hsc_tot.1, fun x hx y hy a b ha hb hab ↦ by
        simpa only [ψ, hL] using hsc_tot.2 hx hy ha hb hab⟩
    have hmin_ψ : IsMinOn ψ {q : Bool → ℝ | ProbabilityTheory.IsProbDist q} (μ j) := by
      intro q hq
      have hupd : ∀ j', ProbabilityTheory.IsProbDist (Function.update μ j q j') := fun j' ↦ by
        rcases eq_or_ne j' j with rfl | hne
        · simpa [Function.update_self] using hq
        · simpa [Function.update_of_ne hne] using hμ j'
      have hreg := sub_nonneg.mpr (hmax (Function.update μ j q) hupd)
      rw [regGame_sub_right_eval] at hreg
      have hsingle : (∑ j', ((μ j' true - μ j' false) -
            (Function.update μ j q j' true - Function.update μ j q j' false)) *
            ((∑ i, r i * p i j') - c j')) +
          ∑ j', τμ j' * (-finiteShannonEntropy (Function.update μ j q j') -
            (-finiteShannonEntropy (μ j'))) = ψ q - ψ (μ j) := by
        rw [Finset.sum_eq_single j _ (by simp), Finset.sum_eq_single j _ (by simp)]
        · simp only [ψ, d, Function.update_self]; ring
        · intro j' _ hne; simp [Function.update_of_ne hne]
        · intro j' _ hne; simp [Function.update_of_ne hne]
      rw [hsingle] at hreg; exact sub_nonneg.mp hreg
    have hquad := GameTheory.mul_sq_le_sub_of_isStronglyConvexWrt_isMinOn
      hsc_ψ GameTheory.l1NormVec_neg (hμ j) hmin_ψ (hμ' j)
    have hψ_eq : ψ (μ' j) - ψ (μ j) =
        ((μ j true - μ j false) - (μ' j true - μ' j false)) * d +
          τμ j * (-finiteShannonEntropy (μ' j) - (-finiteShannonEntropy (μ j))) := by
      simp only [ψ]; ring
    linarith
  calc ∑ j, (τμ j / 2) * GameTheory.l1NormVec (μ' j - μ j) ^ 2
      ≤ ∑ j, (((μ j true - μ j false) - (μ' j true - μ' j false)) * ((∑ i, r i * p i j) - c j) +
          τμ j * (-finiteShannonEntropy (μ' j) - (-finiteShannonEntropy (μ j)))) :=
        Finset.sum_le_sum fun j _ ↦ hgrowth_j j
    _ = regGame W r c τp τμ p μ - regGame W r c τp τμ p μ' := by
        rw [Finset.sum_add_distrib, regGame_sub_right_eval]

/-- **Uniqueness of saddle points for `regGame`** under strictly positive regularization
parameters `0 < τp`, `0 < τμ`. -/
theorem eq_of_isSaddlePointOn_regGame {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {τp : ι → ℝ} {τμ : κ → ℝ} (hτp : ∀ i, 0 < τp i) (hτμ : ∀ j, 0 < τμ j)
    {p₁ p₂ : ι → κ → ℝ} {μ₁ μ₂ : κ → Bool → ℝ}
    (hp₁ : ∀ i, ProbabilityTheory.IsProbDist (p₁ i))
    (hμ₁ : ∀ j, ProbabilityTheory.IsProbDist (μ₁ j))
    (hp₂ : ∀ i, ProbabilityTheory.IsProbDist (p₂ i))
    (hμ₂ : ∀ j, ProbabilityTheory.IsProbDist (μ₂ j))
    (hs₁ : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) p₁ μ₁)
    (hs₂ : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) p₂ μ₂) :
    p₁ = p₂ ∧ μ₁ = μ₂ := by
  have hp_g₁ := regGame_quadratic_growth_left (fun i ↦ (hτp i).le) hp₁ hp₂
    (fun q hq ↦ hs₁ q hq μ₁ hμ₁)
  have hμ_g₁ := regGame_quadratic_growth_right (fun j ↦ (hτμ j).le) hμ₁ hμ₂
    (fun ν hν ↦ hs₁ p₁ hp₁ ν hν)
  have hp_g₂ := regGame_quadratic_growth_left (fun i ↦ (hτp i).le) hp₂ hp₁
    (fun q hq ↦ hs₂ q hq μ₂ hμ₂)
  have hμ_g₂ := regGame_quadratic_growth_right (fun j ↦ (hτμ j).le) hμ₂ hμ₁
    (fun ν hν ↦ hs₂ p₂ hp₂ ν hν)
  have hsp : 0 ≤ ∑ i : ι, (τp i / 2) * GameTheory.l1NormVec (p₁ i - p₂ i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (half_pos (hτp i)).le (sq_nonneg _)
  have hsp' : 0 ≤ ∑ i : ι, (τp i / 2) * GameTheory.l1NormVec (p₂ i - p₁ i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (half_pos (hτp i)).le (sq_nonneg _)
  have hsμ : 0 ≤ ∑ j : κ, (τμ j / 2) * GameTheory.l1NormVec (μ₁ j - μ₂ j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (half_pos (hτμ j)).le (sq_nonneg _)
  have hsμ' : 0 ≤ ∑ j : κ, (τμ j / 2) * GameTheory.l1NormVec (μ₂ j - μ₁ j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (half_pos (hτμ j)).le (sq_nonneg _)
  have hp_zero : ∑ i, (τp i / 2) * GameTheory.l1NormVec (p₁ i - p₂ i) ^ 2 = 0 := by linarith
  have hμ_zero : ∑ j, (τμ j / 2) * GameTheory.l1NormVec (μ₁ j - μ₂ j) ^ 2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (half_pos (hτp i)).le (sq_nonneg _)] at hp_zero
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (half_pos (hτμ j)).le (sq_nonneg _)] at hμ_zero
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · have hi := hp_zero i (Finset.mem_univ i)
    rwa [mul_eq_zero, or_iff_right (half_pos (hτp i)).ne', sq_eq_zero_iff,
      GameTheory.l1NormVec_eq_zero_iff, sub_eq_zero] at hi
  · have hj := hμ_zero j (Finset.mem_univ j)
    rwa [mul_eq_zero, or_iff_right (half_pos (hτμ j)).ne', sq_eq_zero_iff,
      GameTheory.l1NormVec_eq_zero_iff, sub_eq_zero] at hj

/-- **Regularized saddle-point translation bound**: for any saddle
point `(pReg, μReg)` of `regGame W r c τp τμ` with `0 ≤ τp`, `0 ≤ τμ` and any exact feasible
transport plan `PStar ∈ Matrix.transportPolytope r c`,
`(1 / 2) * otCost W (rowScaledMatrix r pReg) + l1NormVec ((fun j ↦ ∑ i, r i * pReg i j) - c)`
is bounded above by `(1 / 2) * otCost W PStar + (∑ j, τμ j * log 2 + ∑ i, τp i * log |κ|)`. -/
theorem regGame_saddle_sub_penalizedObj_le {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {τp : ι → ℝ} {τμ : κ → ℝ} (hτp : ∀ i, 0 ≤ τp i) (hτμ : ∀ j, 0 ≤ τμ j)
    {pReg : ι → κ → ℝ} {μReg : κ → Bool → ℝ} {PStar : Matrix ι κ ℝ}
    (hpReg : ∀ i, ProbabilityTheory.IsProbDist (pReg i))
    (hμReg : ∀ j, ProbabilityTheory.IsProbDist (μReg j))
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) pReg μReg)
    (hPStar : PStar ∈ Matrix.transportPolytope r c) :
    (1 / 2 : ℝ) * otCost W (rowScaledMatrix r pReg) +
        GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * pReg i j) - c) ≤
      (1 / 2 : ℝ) * otCost W PStar +
        (∑ j, τμ j * Real.log 2 + ∑ i, τp i * Real.log (Fintype.card κ)) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · obtain ⟨_, hPm⟩ := Matrix.mem_transportPolytope.mp hPStar
    obtain ⟨_, hcol⟩ := (Matrix.hasMarginals_def PStar r c).mp hPm
    have hc0 : ∀ j, c j = 0 := fun j ↦ by simpa using (hcol j).symm
    have hL : (1 / 2 : ℝ) * otCost W (rowScaledMatrix r pReg) +
        GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * pReg i j) - c) = 0 := by
      simp [otCost_def, hc0, GameTheory.l1NormVec_apply]
    have hP0 : otCost W PStar = 0 := by simp [otCost_def]
    have hp0 : ∑ i : ι, τp i * Real.log (Fintype.card κ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hι.elim i
    have hμ_nn : 0 ≤ ∑ j, τμ j * Real.log 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hτμ j) (Real.log_nonneg (by norm_num))
    rw [hL, hP0, hp0]; linarith
  · have _ : Nonempty κ := (hpReg i₀).nonempty
    obtain ⟨pStar, hpStar, hrow⟩ := exists_isProbDist_rowScaledMatrix_eq hPStar
    obtain ⟨μBar, hμBar, hbar_eq⟩ :=
      exists_isProbDist_bilinearGame_eq_half_otCost_add_l1 W r c pReg
    have hstep1 : bilinearGame W r c pReg μBar ≤
        regGame W r c τp τμ pReg μBar + ∑ i, τp i * Real.log (Fintype.card κ) := by
      have hμ_nn : 0 ≤ ∑ j, τμ j * finiteShannonEntropy (μBar j) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hτμ j) (finiteShannonEntropy_nonneg (hμBar j))
      have hp_ub : ∑ i, τp i * finiteShannonEntropy (pReg i) ≤
          ∑ i, τp i * Real.log (Fintype.card κ) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (finiteShannonEntropy_le_log_card (hpReg i)) (hτp i)
      rw [regGame_def]; linarith
    have hstep2 : regGame W r c τp τμ pReg μBar ≤ regGame W r c τp τμ pStar μReg :=
      hsaddle pStar hpStar μBar hμBar
    have hstep3 : regGame W r c τp τμ pStar μReg ≤
        bilinearGame W r c pStar μReg + ∑ j, τμ j * Real.log 2 := by
      have hp_nn : 0 ≤ ∑ i, τp i * finiteShannonEntropy (pStar i) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hτp i) (finiteShannonEntropy_nonneg (hpStar i))
      have hμ_ub : ∑ j, τμ j * finiteShannonEntropy (μReg j) ≤ ∑ j, τμ j * Real.log 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Fintype.card_bool] using finiteShannonEntropy_le_log_card (hμReg j)) (hτμ j)
      rw [regGame_def]; linarith
    have hstep4 : bilinearGame W r c pStar μReg = (1 / 2 : ℝ) * otCost W PStar := by
      obtain ⟨_, hPm⟩ := Matrix.mem_transportPolytope.mp hPStar
      obtain ⟨_, hcol⟩ := (Matrix.hasMarginals_def PStar r c).mp hPm
      have hdiff0 : ∀ j, (∑ i, r i * pStar i j) - c j = 0 := fun j ↦ by
        have hj : ∑ i, r i * pStar i j = ∑ i, PStar i j := Finset.sum_congr rfl fun i _ ↦ by
          simpa [rowScaledMatrix_apply] using congrFun (congrFun hrow i) j
        rw [hj, hcol j, sub_self]
      simp [bilinearGame_def, hrow, hdiff0]
    linarith

/-- Normalized corollary of `regGame_saddle_sub_penalizedObj_le`: under `‖W‖ = 1`, `0 ≤ τp`,
`0 ≤ τμ`, any saddle point `(pReg, μReg)` of `regGame W r c τp τμ` and any exact feasible plan
`PStar ∈ Matrix.transportPolytope r c` satisfy the doubled bound with `2 * ‖W‖ * l1NormVec ...`. -/
theorem otCost_add_two_mul_l1_le_of_isSaddlePointOn_regGame
    {W : Matrix ι κ ℝ} (hW : ‖W‖ = 1) {r : ι → ℝ} {c : κ → ℝ}
    {τp : ι → ℝ} {τμ : κ → ℝ} (hτp : ∀ i, 0 ≤ τp i) (hτμ : ∀ j, 0 ≤ τμ j)
    {pReg : ι → κ → ℝ} {μReg : κ → Bool → ℝ} {PStar : Matrix ι κ ℝ}
    (hpReg : ∀ i, ProbabilityTheory.IsProbDist (pReg i))
    (hμReg : ∀ j, ProbabilityTheory.IsProbDist (μReg j))
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) pReg μReg)
    (hPStar : PStar ∈ Matrix.transportPolytope r c) :
    otCost W (rowScaledMatrix r pReg) +
        2 * ‖W‖ * GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * pReg i j) - c) ≤
      otCost W PStar +
        2 * (∑ j, τμ j * Real.log 2 + ∑ i, τp i * Real.log (Fintype.card κ)) := by
  have hle := regGame_saddle_sub_penalizedObj_le hτp hτμ hpReg hμReg hsaddle hPStar
  rw [hW, mul_one]; linarith

end RegularizedGame

/-! ### 5. First-order softmax optimality and positive saddle-point existence -/

section SoftmaxOptimality

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma isSimplexWeightOn_univ_iff_isProbDist {α : Type*} [Fintype α] {q : α → ℝ} :
    (Finset.univ : Finset α).IsSimplexWeightOn q ↔ ProbabilityTheory.IsProbDist q := by
  simp only [Finset.isSimplexWeightOn_iff, Finset.mem_univ, forall_true_left,
    ProbabilityTheory.isProbDist_iff]

private lemma eq_softmax_of_isMaxOn_gibbs {α : Type*} [Fintype α] [Nonempty α]
    {x f : α → ℝ} (hx : ProbabilityTheory.IsProbDist x)
    (hmax : ∀ q : α → ℝ, ProbabilityTheory.IsProbDist q →
      ∑ a, q a * f a - ∑ a, q a * Real.log (q a) ≤
        ∑ a, x a * f a - ∑ a, x a * Real.log (x a)) :
    x = Finset.univ.softmax f := by
  have hs : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  have hxs : (Finset.univ : Finset α).IsSimplexWeightOn x :=
    isSimplexWeightOn_univ_iff_isProbDist.mpr hx
  have hq : ProbabilityTheory.IsProbDist (Finset.univ.softmax f) :=
    isSimplexWeightOn_univ_iff_isProbDist.mp (Finset.isSimplexWeightOn_softmax hs f)
  have hlse : (Finset.univ : Finset α).logSumExp f =
      ∑ a, Finset.univ.softmax f a * f a -
        ∑ a, Finset.univ.softmax f a * Real.log (Finset.univ.softmax f a) :=
    ((Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff
      (Finset.isSimplexWeightOn_softmax hs f) f).mpr fun _ _ ↦ rfl).symm
  have hge : (Finset.univ : Finset α).logSumExp f ≤
      ∑ a, x a * f a - ∑ a, x a * Real.log (x a) := hlse.symm ▸ hmax _ hq
  have heq : ∑ a, x a * f a - ∑ a, x a * Real.log (x a) =
      (Finset.univ : Finset α).logSumExp f :=
    le_antisymm (Finset.sum_mul_sub_sum_mul_log_le_logSumExp hxs f) hge
  exact funext fun a ↦ (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hxs f).mp
    heq a (Finset.mem_univ a)

/-- **First-order softmax optimality for `μStar`**: if `(pStar, μStar)` is a saddle point of
`regGame W r c τp τμ` and `0 < τμ j`, then `μStar j = Finset.univ.softmax` at potential
`fun b ↦ ((if b then 1 else -1) * ((∑ i, r i * pStar i j) - c j)) / τμ j`. -/
theorem isSaddlePointOn_regGame_mu_eq_softmax
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {τp : ι → ℝ} {τμ : κ → ℝ}
    {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) pStar μStar)
    {j : κ} (hτμ : 0 < τμ j) :
    μStar j = Finset.univ.softmax (fun b : Bool ↦
      ((if b then (1 : ℝ) else (-1 : ℝ)) * ((∑ i, r i * pStar i j) - c j)) / τμ j) := by
  classical
  let d : ℝ := (∑ i, r i * pStar i j) - c j
  let f : Bool → ℝ := fun b ↦ ((if b then (1 : ℝ) else (-1 : ℝ)) * d) / τμ j
  refine eq_softmax_of_isMaxOn_gibbs (hμStar j) fun q hq ↦ ?_
  have hupd : ∀ j', ProbabilityTheory.IsProbDist (Function.update μStar j q j') := fun j' ↦ by
    rcases eq_or_ne j' j with rfl | hne
    · simpa [Function.update_self] using hq
    · simpa [Function.update_of_ne hne] using hμStar j'
  have hreg : 0 ≤ regGame W r c τp τμ pStar μStar -
      regGame W r c τp τμ pStar (Function.update μStar j q) :=
    sub_nonneg.mpr (hsaddle pStar hpStar (Function.update μStar j q) hupd)
  rw [regGame_sub_right_eval] at hreg
  have hsingle : (∑ j', ((μStar j' true - μStar j' false) -
        (Function.update μStar j q j' true - Function.update μStar j q j' false)) *
        ((∑ i, r i * pStar i j') - c j')) +
      ∑ j', τμ j' * (-finiteShannonEntropy (Function.update μStar j q j') -
        (-finiteShannonEntropy (μStar j'))) =
      ((μStar j true - μStar j false) - (q true - q false)) * d +
        τμ j * (-finiteShannonEntropy q - (-finiteShannonEntropy (μStar j))) := by
    rw [Finset.sum_eq_single j _ (by simp), Finset.sum_eq_single j _ (by simp)]
    · simp only [d, Function.update_self]
    · intro j' _ hne; simp [Function.update_of_ne hne]
    · intro j' _ hne; simp [Function.update_of_ne hne]
  rw [hsingle] at hreg
  have hbool : ∀ v : Bool → ℝ, (v true - v false) * d = τμ j * ∑ b : Bool, v b * f b := fun v ↦ by
    simp only [Fintype.sum_bool, f, ite_true, Bool.false_eq_true, ite_false]
    field_simp [hτμ.ne']; ring
  have hmul : 0 ≤ τμ j *
      ((∑ b, μStar j b * f b - ∑ b, μStar j b * Real.log (μStar j b)) -
        (∑ b, q b * f b - ∑ b, q b * Real.log (q b))) := by
    have hμ_sum := hbool (μStar j); have hq_sum := hbool q
    simp only [finiteShannonEntropy_def] at hreg; linarith
  linarith [nonneg_of_mul_nonneg_right hmul hτμ]

/-- Strict positivity of `μStar j b` at any saddle point of `regGame` with `0 < τμ j`. -/
theorem isSaddlePointOn_regGame_mu_pos
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {τp : ι → ℝ} {τμ : κ → ℝ}
    {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) pStar μStar)
    {j : κ} (hτμ : 0 < τμ j) (b : Bool) : 0 < μStar j b := by
  rw [isSaddlePointOn_regGame_mu_eq_softmax hpStar hμStar hsaddle hτμ]
  exact Finset.softmax_pos Finset.univ_nonempty _ b

/-- **First-order softmax optimality for `pStar`**: if `(pStar, μStar)` is a saddle point of
`regGame W r c τp τμ` and `0 < τp i`, then `pStar i = Finset.univ.softmax` at potential
`fun j ↦ -(r i * ((1 / 2) * W i j + (μStar j true - μStar j false))) / τp i`. -/
theorem isSaddlePointOn_regGame_p_eq_softmax
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {τp : ι → ℝ} {τμ : κ → ℝ}
    {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) pStar μStar)
    {i : ι} (hτp : 0 < τp i) :
    pStar i = Finset.univ.softmax (fun j : κ ↦
      -(r i * ((1 / 2 : ℝ) * W i j + (μStar j true - μStar j false))) / τp i) := by
  classical
  have _ : Nonempty κ := (hpStar i).nonempty
  let H : κ → ℝ := fun j ↦ r i * ((1 / 2 : ℝ) * W i j + (μStar j true - μStar j false))
  let g : κ → ℝ := fun j ↦ -H j / τp i
  refine eq_softmax_of_isMaxOn_gibbs (hpStar i) fun q hq ↦ ?_
  have hupd : ∀ i', ProbabilityTheory.IsProbDist (Function.update pStar i q i') := fun i' ↦ by
    rcases eq_or_ne i' i with rfl | hne
    · simpa [Function.update_self] using hq
    · simpa [Function.update_of_ne hne] using hpStar i'
  have hreg : 0 ≤ regGame W r c τp τμ (Function.update pStar i q) μStar -
      regGame W r c τp τμ pStar μStar :=
    sub_nonneg.mpr (hsaddle (Function.update pStar i q) hupd μStar hμStar)
  rw [regGame_sub_left_eval] at hreg
  have hsingle : (∑ i', ∑ j, (Function.update pStar i q i' j - pStar i' j) *
        (r i' * ((1 / 2 : ℝ) * W i' j + (μStar j true - μStar j false)))) +
      ∑ i', τp i' * (-finiteShannonEntropy (Function.update pStar i q i') -
        (-finiteShannonEntropy (pStar i'))) =
      (∑ j, (q j - pStar i j) * H j) +
        τp i * (-finiteShannonEntropy q - (-finiteShannonEntropy (pStar i))) := by
    rw [Finset.sum_eq_single i _ (by simp), Finset.sum_eq_single i _ (by simp)]
    · simp only [H, Function.update_self]
    · intro i' _ hne; simp [Function.update_of_ne hne]
    · intro i' _ hne; simp [Function.update_of_ne hne]
  rw [hsingle] at hreg
  have hlin : ∑ j, (q j - pStar i j) * H j =
      τp i * ((∑ j, pStar i j * g j) - ∑ j, q j * g j) := by
    simp only [g, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hτp.ne']; ring
  have hmul : 0 ≤ τp i *
      ((∑ j, pStar i j * g j - ∑ j, pStar i j * Real.log (pStar i j)) -
        (∑ j, q j * g j - ∑ j, q j * Real.log (q j))) := by
    simp only [finiteShannonEntropy_def] at hreg; linarith [hlin]
  linarith [nonneg_of_mul_nonneg_right hmul hτp]

/-- Strict positivity of `pStar i j` at any saddle point of `regGame` with `0 < τp i`. -/
theorem isSaddlePointOn_regGame_p_pos
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {τp : ι → ℝ} {τμ : κ → ℝ}
    {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) pStar μStar)
    {i : ι} (hτp : 0 < τp i) (j : κ) : 0 < pStar i j := by
  have _ : Nonempty κ := (hpStar i).nonempty
  rw [isSaddlePointOn_regGame_p_eq_softmax hpStar hμStar hsaddle hτp]
  exact Finset.softmax_pos Finset.univ_nonempty _ j

/-- **Strictly positive softmax saddle-point existence for `regGame`**: under `[Nonempty κ]`,
`∀ i, 0 ≤ τp i`, `∀ j, 0 < τμ j`, and `∀ i, τp i = 0 → r i = 0`, `regGame W r c τp τμ` admits
a feasible saddle point `(pStar, μStar)` whose entries are everywhere strictly positive and which
satisfies the exact Boltzmann-softmax optimality equations for `μStar` and every `pStar i` with
`τp i ≠ 0`. -/
theorem exists_isSaddlePointOn_regGame_pos_softmax [Nonempty κ]
    (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) {τp : ι → ℝ} {τμ : κ → ℝ}
    (hτp : ∀ i, 0 ≤ τp i) (hτμ : ∀ j, 0 < τμ j) (hr0 : ∀ i, τp i = 0 → r i = 0) :
    ∃ (pStar : ι → κ → ℝ) (μStar : κ → Bool → ℝ),
      (∀ i, ProbabilityTheory.IsProbDist (pStar i)) ∧
      (∀ j, ProbabilityTheory.IsProbDist (μStar j)) ∧
      IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
        {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) pStar μStar ∧
      (∀ i j, 0 < pStar i j) ∧
      (∀ j b, 0 < μStar j b) ∧
      (∀ j, μStar j = Finset.univ.softmax (fun b : Bool ↦
        ((if b then (1 : ℝ) else (-1 : ℝ)) * ((∑ i, r i * pStar i j) - c j)) / τμ j)) ∧
      (∀ i, τp i ≠ 0 → pStar i = Finset.univ.softmax (fun j : κ ↦
        -(r i * ((1 / 2 : ℝ) * W i j + (μStar j true - μStar j false))) / τp i)) := by
  classical
  obtain ⟨p₀, hp₀, μStar, hμStar, hs₀⟩ :=
    exists_isSaddlePointOn_regGame W r c hτp (fun j ↦ (hτμ j).le)
  let pStar : ι → κ → ℝ := fun i ↦
    if τp i = 0 then (fun _ ↦ (Fintype.card κ : ℝ)⁻¹) else p₀ i
  have hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i) := fun i ↦ by
    by_cases hi : τp i = 0
    · simp only [pStar, hi, ↓reduceIte]; exact GameTheory.isProbDist_uniform
    · simp only [pStar, hi, ↓reduceIte]; exact hp₀ i
  have hcol_eq : ∀ j, ∑ i, r i * pStar i j = ∑ i, r i * p₀ i j := fun j ↦
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : τp i = 0 <;> simp [pStar, hi, hr0 i]
  have hgame_eq : ∀ μ, regGame W r c τp τμ pStar μ = regGame W r c τp τμ p₀ μ := fun μ ↦ by
    have hot : otCost W (rowScaledMatrix r pStar) = otCost W (rowScaledMatrix r p₀) := by
      simp only [otCost_def, rowScaledMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : τp i = 0 <;> simp [pStar, hi, hr0 i]
    have hent : ∑ i, τp i * finiteShannonEntropy (pStar i) =
        ∑ i, τp i * finiteShannonEntropy (p₀ i) :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : τp i = 0 <;> simp [pStar, hi]
    simp only [regGame_def, bilinearGame_def, hot, hcol_eq, hent]
  have hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)} (regGame W r c τp τμ) pStar μStar :=
    fun p hp μ hμ ↦ by rw [hgame_eq μ]; exact hs₀ p hp μ hμ
  refine ⟨pStar, μStar, hpStar, hμStar, hsaddle, fun i j ↦ ?_, fun j b ↦ ?_, fun j ↦ ?_,
    fun i hi ↦ ?_⟩
  · by_cases hi : τp i = 0
    · simp only [pStar, hi, ↓reduceIte]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    · exact isSaddlePointOn_regGame_p_pos hpStar hμStar hsaddle ((hτp i).lt_of_ne' hi) j
  · exact isSaddlePointOn_regGame_mu_pos hpStar hμStar hsaddle (hτμ j) b
  · exact isSaddlePointOn_regGame_mu_eq_softmax hpStar hμStar hsaddle (hτμ j)
  · exact isSaddlePointOn_regGame_p_eq_softmax hpStar hμStar hsaddle ((hτp i).lt_of_ne' hi)

end SoftmaxOptimality

/-! ### 6. Binary `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active nontrivial positive witness on `Fin 2`: for the `2 × 2` identity cost matrix
`W = (1 : Matrix (Fin 2) (Fin 2) ℝ)` (`‖W‖ = 1`), uniform marginals `r = c = 2⁻¹`, and positive
parameters `τp = τμ = 1`, there exist an exact optimal transport plan `PStar` and a strictly
positive softmax saddle point `(pStar, μStar)` of `regGame`. -/
theorem exists_nontrivial_otMinCost_and_regGame_fin_two :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι)
      (W : Matrix ι ι ℝ) (r c : ι → ℝ),
      ‖W‖ = 1 ∧
      ProbabilityTheory.IsProbDist r ∧ ProbabilityTheory.IsProbDist c ∧
      (∃ PStar ∈ Matrix.transportPolytope r c,
        IsMinOn (otCost W) (Matrix.transportPolytope r c) PStar ∧
        otMinCost W r c = otCost W PStar) ∧
      (∃ (pStar : ι → ι → ℝ) (μStar : ι → Bool → ℝ),
        (∀ i, ProbabilityTheory.IsProbDist (pStar i)) ∧
        (∀ j, ProbabilityTheory.IsProbDist (μStar j)) ∧
        IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
          {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)}
          (regGame W r c (fun _ ↦ 1) (fun _ ↦ 1)) pStar μStar ∧
        (∀ i j, 0 < pStar i j) ∧ (∀ j b, 0 < μStar j b)) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let r : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let c : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  have hW : ‖W‖ = 1 := by simp [W]
  have hr : ProbabilityTheory.IsProbDist r := GameTheory.isProbDist_uniform (A := Fin 2)
  have hc : ProbabilityTheory.IsProbDist c := hr
  have hmin : ∃ PStar ∈ Matrix.transportPolytope r c,
      IsMinOn (otCost W) (Matrix.transportPolytope r c) PStar ∧
      otMinCost W r c = otCost W PStar := by
    obtain ⟨PStar, hPStar, hmin⟩ :=
      exists_isMinOn_otCost W (fun i ↦ hr.nonneg i) (fun j ↦ hc.nonneg j)
        (hr.sum_eq_one.trans hc.sum_eq_one.symm)
    exact ⟨PStar, hPStar, hmin, otMinCost_eq_of_isMinOn hPStar hmin⟩
  obtain ⟨pStar, μStar, hpStar, hμStar, hs, hppos, hμpos, -, -⟩ :=
    exists_isSaddlePointOn_regGame_pos_softmax W r c
      (τp := fun _ ↦ 1) (τμ := fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) (fun _ h ↦ False.elim (one_ne_zero h))
  exact ⟨Fin 2, inferInstance, inferInstance, W, r, c, hW, hr, hc, hmin,
    ⟨pStar, μStar, hpStar, hμStar, hs, hppos, hμpos⟩⟩

/-- **Sharpness of `‖W‖ = 1`** in `bilinearGame_le_penalizedObj` and
`sSup_bilinearGame_eq_penalizedObj`: on `Fin 2` with `W = 0` (`‖W‖ = 0 ≠ 1`), `bilinearGame`
strictly exceeds `penalizedObj` at feasible simplex strategies `(p, μ)`. -/
theorem exists_bilinearGame_gt_penalizedObj_fin_two :
    ∃ (r c : Fin 2 → ℝ) (p : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → Bool → ℝ),
      ProbabilityTheory.IsProbDist r ∧ ProbabilityTheory.IsProbDist c ∧
      (∀ i, ProbabilityTheory.IsProbDist (p i)) ∧ (∀ j, ProbabilityTheory.IsProbDist (μ j)) ∧
      penalizedObj (0 : Matrix (Fin 2) (Fin 2) ℝ) r c p <
        bilinearGame (0 : Matrix (Fin 2) (Fin 2) ℝ) r c p μ := by
  let r : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let c : Fin 2 → ℝ := Pi.single 0 1
  let p : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ (2 : ℝ)⁻¹
  let μ : Fin 2 → Bool → ℝ := fun j b ↦
    if j = 0 then (if b then 0 else 1) else (if b then 1 else 0)
  have hr : ProbabilityTheory.IsProbDist r := GameTheory.isProbDist_uniform (A := Fin 2)
  have hc : ProbabilityTheory.IsProbDist c := ProbabilityTheory.isProbDist_pi_single 0
  have hp : ∀ i, ProbabilityTheory.IsProbDist (p i) := fun _ ↦ hr
  have hμ : ∀ j, ProbabilityTheory.IsProbDist (μ j) := fun j ↦ by
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun b ↦ ?_, ?_⟩
    · fin_cases j <;> cases b <;> norm_num [μ]
    · fin_cases j <;> simp [μ]
  refine ⟨r, c, p, μ, hr, hc, hp, hμ, ?_⟩
  have hpen : penalizedObj (0 : Matrix (Fin 2) (Fin 2) ℝ) r c p = 0 := by
    simp [penalizedObj_def, otCost_def]
  have hbil : bilinearGame (0 : Matrix (Fin 2) (Fin 2) ℝ) r c p μ = 1 := by
    simp [bilinearGame_def, otCost_def, Fin.sum_univ_two, r, c, p, μ]
  linarith

/-- **Sharpness of `0 < τp`, `0 < τμ`** for strict positivity of `regGame` saddle points: at
`τp = 0, τμ = 0` on `Fin 2` with `W = 1`, `regGame W r c 0 0` admits a saddle point `(pStar, μStar)`
with a zero entry `pStar 0 0 = 0`. -/
theorem exists_isSaddlePointOn_regGame_zero_tau_not_pos_fin_two :
    ∃ (pStar : Fin 2 → Fin 2 → ℝ) (μStar : Fin 2 → Bool → ℝ),
      (∀ i, ProbabilityTheory.IsProbDist (pStar i)) ∧
      (∀ j, ProbabilityTheory.IsProbDist (μStar j)) ∧
      IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
        {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)}
        (regGame (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ (2 : ℝ)⁻¹) (fun _ ↦ (2 : ℝ)⁻¹) 0 0)
        pStar μStar ∧
      pStar 0 0 = 0 := by
  let pStar : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
  let μStar : Fin 2 → Bool → ℝ := fun _ _ ↦ (2 : ℝ)⁻¹
  have hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i) := fun i ↦ by
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [pStar]
    · fin_cases i <;> simp [pStar, Fin.sum_univ_two]
  have hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j) :=
    fun _ ↦ GameTheory.isProbDist_uniform (A := Bool)
  refine ⟨pStar, μStar, hpStar, hμStar, fun p hp μ _ ↦ ?_, by simp [pStar]⟩
  simp only [regGame_zero, bilinearGame_def, otCost_def, rowScaledMatrix_apply,
    Fin.sum_univ_two, Matrix.one_apply, pStar, μStar]
  have hp00 := (hp 0).nonneg 0
  have hp11 := (hp 1).nonneg 1
  simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
  linarith

end Witnesses

end Papers.arxiv_2301_13006
end
