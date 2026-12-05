module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, Changxi Li, "Design of
   zero-determinant strategies and its application to networked repeated games",
   arXiv:2311.07124, https://arxiv.org/abs/2311.07124v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_07124/README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2311_07124.PrimitivePEE
public import Papers.arxiv_2311_07124.RepeatedGameModel

import Mathlib.Tactic

/-!
# Universal Design Formula and Availability Theory for Zero-Determinant Strategies

This module formalizes under standard Lean axioms the algebraic design theory, permissibility,
and ergodic availability characterization of memory-one zero-determinant (ZD) strategies in
finitely repeated $n$-player games $G^r$ ($G \in \mathcal{G}_{[n; k_1, \dots, k_n]}$),
corresponding to Subsection 3.1 (`main.tex` lines 541–749) and Appendix item 4 (`main.tex`
lines 1400–1429) of Cheng and Li (`arXiv:2311.07124v1`):

1. **Strategy extraction vectors and action slices**: STP indicative vectors $\xi_{i,j} =
   \ltimes_{\tau=1}^n \gamma_\tau \in \mathbb{R}^\kappa$, action slices $\Phi_{i,j}$, row-sum and
   player-row extraction $\xi_{i,j}^\top L = \sum_{a \in \Phi_{i,j}} \mathrm{Row}_a(L) =
   [p^1_{i,j}, \dots, p^\kappa_{i,j}]$, and orthogonality and linear independence of
   $\{\xi_{i,j}\}$.
2. **Stationary annihilation and Ueda–Tanaka subspace criterion**: $[\xi_{i,j}^\top L -
   \xi_{i,j}^\top] \mu = 0$ on stationary distributions, $T_i = \xi_i^\top L - \xi_i^\top = L_i -
   \xi_i^\top$, and $\mathrm{Span}(V) \cap \mathrm{Span}(T_i^\top) \ne \{0\}$.
3. **Universal ZD design formula, permissibility, and completion**: affine-linear payoff functionals
   $\ell(E c_1, \dots, E c_n, 1) = 0$, $p_{i,j} = \mu_{i,j} \ell_{i,j}(V^c_1, \dots, V^c_n,
   \mathbf{1}_\kappa^\top) + \xi_{i,j}$, single- and multi-player enforcement on stationary and
   Cesàro-limiting distributions, permissibility bounds, and unique completion in
   $\Upsilon_{k_i \times \kappa}$.
4. **Availability characterization, determinant row-replacement, and counterexample**: equivalence
   of `HasLimitingStationaryDist` with $L^t \to \mu \mathbf{1}_\kappa^\top$ and
   $\mathrm{rank}(L - I_\kappa) = \kappa - 1$, Laplace row-replacement proof of enforcement,
   primitive-PEE availability, the $2 \times 2$ block lower triangular counterexample, and a
   Prisoner's Dilemma equalizer witness.

## Main declarations

* `Papers.arxiv_2311_07124.actionSlice`, `Papers.arxiv_2311_07124.strategyExtractFactor`,
  `Papers.arxiv_2311_07124.strategyExtractVec`,
  `Papers.arxiv_2311_07124.lem3vc_strategyExtractVec`,
  `Papers.arxiv_2311_07124.linearIndependent_strategyExtractVec`.
* `Papers.arxiv_2311_07124.strategyExtractMatrix`, `Papers.arxiv_2311_07124.peeTransitionDiff`,
  `Papers.arxiv_2311_07124.payoffSpan`, `Papers.arxiv_2311_07124.pressDysonSpan`,
  `Papers.arxiv_2311_07124.IsZDStrategy`.
* `Papers.arxiv_2311_07124.expectedPayoff`, `Papers.arxiv_2311_07124.evalPayoffLinear`,
  `Papers.arxiv_2311_07124.mkPayoffLinear`, `Papers.arxiv_2311_07124.zdSingleRow`,
  `Papers.arxiv_2311_07124.zdDesignRow`,
  `Papers.arxiv_2311_07124.zdDesignRow_enforces_payoff_relations`,
  `Papers.arxiv_2311_07124.expectedPayoff_cesaro_enforces_relation`.
* `Papers.arxiv_2311_07124.IsPermissibleZDDesign`,
  `Papers.arxiv_2311_07124.completeStrategyMatrix`,
  `Papers.arxiv_2311_07124.isColRandomMatrix_completeStrategyMatrix_iff`,
  `Papers.arxiv_2311_07124.existsUnique_colRandomMatrix_extending`.
* `Papers.arxiv_2311_07124.HasLimitingStationaryDist`,
  `Papers.arxiv_2311_07124.hasLimitingStationaryDist_iff_tendsto_pow_and_rank`,
  `Papers.arxiv_2311_07124.zdSingleRow_enforces_via_det_updateRow`,
  `Papers.arxiv_2311_07124.IsZDAvailable`,
  `Papers.arxiv_2311_07124.isZDAvailable_of_isPrimitive`,
  `Papers.arxiv_2311_07124.permissible_not_available_counterexample`,
  `Papers.arxiv_2311_07124.prisonersDilemma_equalizer_available`.

## Source correspondence

Source file: `main.tex` (`arXiv:2311.07124v1`), Subsection 3.1 and
Appendix item 4:
* Equation `\label{1.4}`, Lemma `\label{lem3vc}`, and Remark `\label{r3.101}`:
  `actionSlice`, `strategyExtractFactor`, `strategyExtractVec`,
  `strategyExtractVec_vecMul_eq_sum_rows`, `strategyExtractVec_vecMul_peeMatrix`,
  `lem3vc_strategyExtractVec`.
* Equations `\label{CV1.4.1}`–`\label{1.4.2}` and Definition `\label{lem.1}`:
  `strategyExtractVec_vecMul_sub_dotProduct_eq_zero`, `pressDysonDiff_dotProduct_eq_zero`,
  `strategyExtractMatrix`, `peeTransitionDiff`, `peeTransitionDiff_eq_sub`, `payoffSpan`,
  `pressDysonSpan`, `IsZDStrategy`, `isZDStrategy_iff_peeTransitionDiff`.
* Proposition `\label{a3.2}` (`\label{3.7}`–`\label{3.8.1}`) and Cesàro remark (lines 698–701):
  `expectedPayoff`, `evalPayoffLinear`, `evalPayoffLinear_mem_payoffSpan`,
  `evalPayoffLinear_dotProduct_of_isProbDist`, `mkPayoffLinear`, `zdSingleRow`, `zdDesignRow`,
  `zdSingleRow_enforces_payoff_relation`, `zdDesignRow_enforces_payoff_relations`,
  `multiPlayer_zdDesignRow_enforces_payoff_relations`, `isZDStrategy_of_zdSingleRow`,
  `expectedPayoff_cesaro_enforces_relation`.
* Definition `\label{d3.8}` (`\label{3.9}`–`\label{3.10}`) and Remark `\label{r3.9}`(ii), (v), (vi):
  `IsPermissibleZDDesign`, `completeStrategyMatrix`, `isColRandomMatrix_completeStrategyMatrix_iff`,
  `eq_completeStrategyMatrix_of_isColRandomMatrix`, `existsUnique_colRandomMatrix_extending`.
* Theorem `\label{t3.10}` (`\label{3.11}`–`\label{3.12}`), Appendix item 4,
  Remark `\label{r3.1001}`, Corollary `\label{c3.11}`, and Remark `\label{r3.12}`(ii):
  `HasLimitingStationaryDist`, `hasLimitingStationaryDist_iff_tendsto_pow_and_rank`,
  `peeMatrix_hasLimitingStationaryDist_iff`, `det_updateRow_peeLaplacian_of_mem_actionSlice`,
  `det_updateRow_peeLaplacian_pressDysonDiff_eq_zero`, `zdSingleRow_enforces_via_det_updateRow`,
  `IsZDAvailable`, `isZDAvailable_of_hasLimitingStationaryDist`, `isZDAvailable_of_isPrimitive`,
  `isZDAvailable_completeStrategyMatrix_of_isPrimitive`,
  `reindex_pressDysonSwap_twoByTwoPeeMatrix_of_zero_cols`,
  `permissible_not_available_counterexample`, `linearIndependent_strategyExtractVec`,
  `prisonersDilemma_equalizer_available`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2311_07124

private lemma neZero_prod_of_forall {n : ℕ} (k : Fin n → ℕ) [∀ m, NeZero (k m)] :
    NeZero (∏ m, k m) := ⟨Finset.prod_ne_zero_iff.mpr fun m _ ↦ NeZero.ne (k m)⟩

/-! ### 1. Strategy extraction vectors, action slices, row extraction, and linear independence -/

/-- Action slice $\Phi_{i,j} = \{a \in A \mid a_i = j\}$ of encoded profiles where player $i$ plays
action $j$. -/
def actionSlice {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (j : Fin (k i)) : Finset (Fin (∏ m, k m)) :=
  Finset.univ.filter fun a ↦ (Matrix.lexMultiIndexEquiv k).symm a i = j
/-- Definitional expansion of `actionSlice`. -/
theorem actionSlice_def {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (j : Fin (k i)) :
    actionSlice k i j = Finset.univ.filter fun a ↦ (Matrix.lexMultiIndexEquiv k).symm a i = j := rfl
/-- Membership characterization for `actionSlice k i j`. -/
@[simp, grind =] theorem mem_actionSlice {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (j : Fin (k i))
    (a : Fin (∏ m, k m)) : a ∈ actionSlice k i j ↔ (Matrix.lexMultiIndexEquiv k).symm a i = j := by
  simp [actionSlice_def]
/-- Encoded profile `Matrix.lexMultiIndexEquiv k s` belongs to `actionSlice k i j` iff $s_i = j$. -/
@[grind =] theorem mem_actionSlice_lexMultiIndexEquiv {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (j : Fin (k i)) (s : (m : Fin n) → Fin (k m)) :
    Matrix.lexMultiIndexEquiv k s ∈ actionSlice k i j ↔ s i = j := by simp
/-- Action slices for distinct actions $j_1 \ne j_2$ of player $i$ are disjoint. -/
theorem disjoint_actionSlice {n : ℕ} (k : Fin n → ℕ) (i : Fin n) {j₁ j₂ : Fin (k i)}
    (hne : j₁ ≠ j₂) : Disjoint (actionSlice k i j₁) (actionSlice k i j₂) := by
  rw [Finset.disjoint_left]; intro a ha₁ ha₂; rw [mem_actionSlice] at ha₁ ha₂
  exact hne (ha₁.symm.trans ha₂)
/-- For any player $i$, the action slices $\Phi_{i,j}$ partition `Finset.univ`. -/
theorem biUnion_actionSlice_eq_univ {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    Finset.univ.biUnion (actionSlice k i) = Finset.univ := by ext a; simp
/-- When every player's action space is nonempty, each slice `actionSlice k i j` is nonempty. -/
theorem actionSlice_nonempty {n : ℕ} (k : Fin n → ℕ) [∀ m, NeZero (k m)] (i : Fin n)
    (j : Fin (k i)) : (actionSlice k i j).Nonempty := by
  classical exact ⟨Matrix.lexMultiIndexEquiv k (Function.update (fun _ ↦ 0) i j), by simp⟩

/-- Mode-$\tau$ factor $\gamma_\tau$ of $\xi_{i,j}$, equal to $\delta_{k_i}^j$ at $\tau = i$ and
$\mathbf{1}_{k_\tau}$ for $\tau \ne i$. -/
def strategyExtractFactor {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (j : Fin (k i)) (τ : Fin n) :
    Fin (k τ) → ℝ := if h : τ = i then deltaVec (k τ) (h ▸ j) else 1
/-- Definitional expansion of `strategyExtractFactor`. -/
theorem strategyExtractFactor_def {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (j : Fin (k i)) (τ : Fin n) :
    strategyExtractFactor k i j τ = if h : τ = i then deltaVec (k τ) (h ▸ j) else 1 := rfl
/-- At mode $\tau = i$, `strategyExtractFactor k i j i` equals `deltaVec (k i) j`. -/
@[simp, grind =] theorem strategyExtractFactor_same {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (j : Fin (k i)) : strategyExtractFactor k i j i = deltaVec (k i) j := by
  simp [strategyExtractFactor_def]
/-- At any mode $\tau \ne i$, `strategyExtractFactor k i j τ` is the all-ones vector $1$. -/
theorem strategyExtractFactor_of_ne {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (j : Fin (k i))
    {τ : Fin n} (h : τ ≠ i) : strategyExtractFactor k i j τ = 1 := by
  simp [strategyExtractFactor_def, h]

/-- Strategy extraction vector $\xi_{i,j} = \ltimes_{\tau=1}^n \gamma_\tau \in \mathbb{R}^\kappa$
indicating whether player $i$ plays action $j$ in the current profile. -/
def strategyExtractVec {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (j : Fin (k i)) :
    Fin (∏ m, k m) → ℝ := Matrix.iteratedSemiTensorVec (strategyExtractFactor k i j)
/-- Definitional expansion of `strategyExtractVec`. -/
theorem strategyExtractVec_def {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (j : Fin (k i)) :
    strategyExtractVec k i j = Matrix.iteratedSemiTensorVec (strategyExtractFactor k i j) := rfl
/-- Coordinate evaluation of `strategyExtractVec k i j` at encoded profile `r`. -/
@[simp, grind =] theorem strategyExtractVec_apply {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (j : Fin (k i)) (r : Fin (∏ m, k m)) :
    strategyExtractVec k i j r =
      if (Matrix.lexMultiIndexEquiv k).symm r i = j then 1 else 0 := by
  rw [strategyExtractVec_def, Matrix.iteratedSemiTensorVec_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), strategyExtractFactor_same,
    deltaVec_apply]
  have hrest : ∏ τ ∈ Finset.univ.erase i,
      strategyExtractFactor k i j τ ((Matrix.lexMultiIndexEquiv k).symm r τ) = 1 :=
    Finset.prod_eq_one fun τ hτ ↦ by
      rw [strategyExtractFactor_of_ne k i j (Finset.ne_of_mem_erase hτ), Pi.one_apply]
  rw [hrest, mul_one]
/-- Evaluation of `strategyExtractVec k i j` at `Matrix.lexMultiIndexEquiv k s`. -/
@[grind =] theorem strategyExtractVec_lexMultiIndexEquiv {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (j : Fin (k i)) (s : (m : Fin n) → Fin (k m)) :
    strategyExtractVec k i j (Matrix.lexMultiIndexEquiv k s) = if s i = j then 1 else 0 := by simp
/-- Summing `strategyExtractVec k i j` over $j \in \mathrm{Fin}\,k_i$ yields $\mathbf{1}_\kappa$. -/
theorem sum_strategyExtractVec_eq_one {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    ∑ j : Fin (k i), strategyExtractVec k i j = 1 := by ext r; simp

/-- Left-multiplying any $\kappa \times \kappa$ matrix $M$ by $\xi_{i,j}^\top$ sums the rows of $M$
indexed by `actionSlice k i j`. -/
theorem strategyExtractVec_vecMul_eq_sum_rows {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (j : Fin (k i))
    (M : Matrix (Fin (∏ m, k m)) (Fin (∏ m, k m)) ℝ) :
    strategyExtractVec k i j ᵥ* M = ∑ a ∈ actionSlice k i j, fun c ↦ M a c := by
  ext c; simp [Matrix.vecMul, dotProduct, actionSlice_def, Finset.sum_apply, Finset.sum_filter]

/-- Under column-random strategies $L_\tau \in \Upsilon_{k_\tau \times \kappa}$, left-multiplying
`peeMatrix L` by $\xi_{i,j}^\top$ extracts row $j$ of $L_i$: $\xi_{i,j}^\top L = [p^1_{i,j}, \dots,
p^\kappa_{i,j}]$. -/
theorem strategyExtractVec_vecMul_peeMatrix {n : ℕ} {k : Fin n → ℕ}
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) (i : Fin n) (j : Fin (k i)) :
    strategyExtractVec k i j ᵥ* peeMatrix L = fun c ↦ L i j c := by
  ext c; change strategyExtractVec k i j ⬝ᵥ (fun r ↦ peeMatrix L r c) = L i j c
  rw [strategyExtractVec_def, peeMatrix_def, lexKhatriRao_col_eq_iteratedSemiTensorVec,
    Matrix.dotProduct_iteratedSemiTensorVec,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    strategyExtractFactor_same, dotProduct_comm, dotProduct_deltaVec]
  have hrest : ∏ τ ∈ Finset.univ.erase i, strategyExtractFactor k i j τ ⬝ᵥ (fun a ↦ L τ a c) = 1 :=
    Finset.prod_eq_one fun τ hτ ↦ by
      rw [strategyExtractFactor_of_ne k i j (Finset.ne_of_mem_erase hτ), one_dotProduct,
        (hL τ).col_sum_eq_one c]
  rw [hrest, mul_one]

/-- Combined row-slice summation and extraction property of $\xi_{i,j}$ on `peeMatrix L`. -/
theorem lem3vc_strategyExtractVec {n : ℕ} {k : Fin n → ℕ}
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) (i : Fin n) (j : Fin (k i)) :
    strategyExtractVec k i j ᵥ* peeMatrix L = (∑ a ∈ actionSlice k i j, fun c ↦ peeMatrix L a c) ∧
    strategyExtractVec k i j ᵥ* peeMatrix L = fun c ↦ L i j c :=
  ⟨strategyExtractVec_vecMul_eq_sum_rows k i j (peeMatrix L),
    strategyExtractVec_vecMul_peeMatrix hL i j⟩

/-- Strategy extraction vectors for distinct actions $j_1 \ne j_2$ of player $i$ are orthogonal. -/
theorem dotProduct_strategyExtractVec_eq_zero_of_ne {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    {j₁ j₂ : Fin (k i)} (hne : j₁ ≠ j₂) :
    strategyExtractVec k i j₁ ⬝ᵥ strategyExtractVec k i j₂ = 0 := by
  simp only [dotProduct, strategyExtractVec_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  split_ifs with h₁ h₂
  · exact absurd (h₁.symm.trans h₂) hne
  all_goals ring

/-- When every player's action space is nonempty, $\xi_{i,j} \cdot \xi_{i,j} > 0$. -/
theorem dotProduct_strategyExtractVec_self_pos {n : ℕ} (k : Fin n → ℕ) [∀ m, NeZero (k m)]
    (i : Fin n) (j : Fin (k i)) : 0 < strategyExtractVec k i j ⬝ᵥ strategyExtractVec k i j := by
  obtain ⟨r₀, hr₀⟩ := actionSlice_nonempty k i j
  rw [mem_actionSlice] at hr₀
  exact lt_of_lt_of_le (by simp [hr₀] : (0 : ℝ) < strategyExtractVec k i j r₀ * _) <|
    Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (strategyExtractVec k i j r))
      (Finset.mem_univ r₀)

/-- When every player's action space is nonempty, player $i$'s strategy extraction vectors
$\{\xi_{i,j}\}_{j \in \mathrm{Fin}\,k_i}$ are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_strategyExtractVec {n : ℕ} (k : Fin n → ℕ) [∀ m, NeZero (k m)]
    (i : Fin n) : LinearIndependent ℝ (strategyExtractVec k i) := by
  rw [Fintype.linearIndependent_iff]; intro g hg j
  obtain ⟨r, hr⟩ := actionSlice_nonempty k i j
  rw [mem_actionSlice] at hr
  have hgr := congr_fun hg r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, strategyExtractVec_apply,
    Pi.zero_apply, mul_ite, mul_one, mul_zero] at hgr
  simpa [hr] using hgr

/-! ### 2. Stationary annihilation and Ueda–Tanaka ZD subspace criterion -/

/-- Any vector $\mu$ fixed by `peeMatrix L` is orthogonal to $\xi_{i,j}^\top L - \xi_{i,j}^\top$. -/
theorem strategyExtractVec_vecMul_sub_dotProduct_eq_zero {n : ℕ} {k : Fin n → ℕ}
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    {μ : Fin (∏ m, k m) → ℝ} (hμ : peeMatrix L *ᵥ μ = μ) (i : Fin n) (j : Fin (k i)) :
    (strategyExtractVec k i j ᵥ* peeMatrix L - strategyExtractVec k i j) ⬝ᵥ μ = 0 := by
  rw [sub_dotProduct, ← Matrix.dotProduct_mulVec, hμ, sub_self]

/-- Stationary annihilation identity: under column-random strategies $L_\tau$, any stationary vector
$\mu$ of `peeMatrix L` satisfies $(p_{i,j} - \xi_{i,j}) \cdot \mu = 0$. -/
theorem pressDysonDiff_dotProduct_eq_zero {n : ℕ} {k : Fin n → ℕ}
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) {μ : Fin (∏ m, k m) → ℝ}
    (hμ : peeMatrix L *ᵥ μ = μ) (i : Fin n) (j : Fin (k i)) :
    ((fun r ↦ L i j r) - strategyExtractVec k i j) ⬝ᵥ μ = 0 := by
  rw [← strategyExtractVec_vecMul_peeMatrix hL i j]
  exact strategyExtractVec_vecMul_sub_dotProduct_eq_zero hμ i j

/-- Strategy extraction matrix $\xi_i = [\xi_{i,1}, \dots, \xi_{i,k_i}] \in
\mathcal{M}_{\kappa \times k_i}$. -/
def strategyExtractMatrix {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    Matrix (Fin (∏ m, k m)) (Fin (k i)) ℝ := Matrix.of fun r j ↦ strategyExtractVec k i j r
/-- Definitional expansion of `strategyExtractMatrix`. -/
theorem strategyExtractMatrix_def {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    strategyExtractMatrix k i = Matrix.of fun r j ↦ strategyExtractVec k i j r := rfl
/-- Entrywise evaluation of `strategyExtractMatrix k i`. -/
@[simp, grind =] theorem strategyExtractMatrix_apply {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (r : Fin (∏ m, k m)) (j : Fin (k i)) :
    strategyExtractMatrix k i r j =
      if (Matrix.lexMultiIndexEquiv k).symm r i = j then 1 else 0 := by
  simp [strategyExtractMatrix_def]

/-- Player-$i$ PEE transition difference matrix $T_i = \xi_i^\top L - \xi_i^\top \in
\mathcal{M}_{k_i \times \kappa}$. -/
def peeTransitionDiff {n : ℕ} {k : Fin n → ℕ}
    (L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ) (i : Fin n) :
    Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ :=
  (strategyExtractMatrix k i)ᵀ * peeMatrix L - (strategyExtractMatrix k i)ᵀ
/-- Definitional expansion of `peeTransitionDiff`. -/
theorem peeTransitionDiff_def {n : ℕ} {k : Fin n → ℕ}
    (L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ) (i : Fin n) :
    peeTransitionDiff L i =
      (strategyExtractMatrix k i)ᵀ * peeMatrix L - (strategyExtractMatrix k i)ᵀ := rfl
/-- Any stationary vector $\mu$ of `peeMatrix L` lies in the right kernel of `peeTransitionDiff`. -/
theorem peeTransitionDiff_mulVec_eq_zero {n : ℕ} {k : Fin n → ℕ}
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    {μ : Fin (∏ m, k m) → ℝ} (hμ : peeMatrix L *ᵥ μ = μ) (i : Fin n) :
    peeTransitionDiff L i *ᵥ μ = 0 := by
  rw [peeTransitionDiff_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hμ, sub_self]
/-- Under column-random strategies $L_\tau$, $T_i = L_i - \xi_i^\top$. -/
theorem peeTransitionDiff_eq_sub {n : ℕ} {k : Fin n → ℕ}
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) (i : Fin n) :
    peeTransitionDiff L i = L i - (strategyExtractMatrix k i)ᵀ := by
  ext j r; rw [peeTransitionDiff_def, Matrix.sub_apply, Matrix.sub_apply]; congr 1
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, strategyExtractMatrix_def] using
    congr_fun (strategyExtractVec_vecMul_peeMatrix hL i j) r

/-- Payoff subspace $\mathrm{Span}(V) \subseteq \mathbb{R}^\kappa$ spanned by $\mathbf{1}_\kappa$
and $V_1^c, \dots, V_n^c$. -/
def payoffSpan {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) : Submodule ℝ (Fin (∏ m, k m) → ℝ) :=
  Submodule.span ℝ (insert (1 : Fin (∏ m, k m) → ℝ) (Set.range G.payoffRowVec))
/-- Definitional expansion of `payoffSpan`. -/
theorem payoffSpan_def {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) :
    payoffSpan G =
      Submodule.span ℝ (insert (1 : Fin (∏ m, k m) → ℝ) (Set.range G.payoffRowVec)) := rfl
/-- The all-ones vector $\mathbf{1}_\kappa$ belongs to `payoffSpan G`. -/
theorem one_mem_payoffSpan {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) :
    (1 : Fin (∏ m, k m) → ℝ) ∈ payoffSpan G := Submodule.subset_span (Set.mem_insert _ _)
/-- Every player's vectorized payoff vector `G.payoffRowVec m` belongs to `payoffSpan G`. -/
theorem payoffRowVec_mem_payoffSpan {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (m : Fin n) :
    G.payoffRowVec m ∈ payoffSpan G := Submodule.subset_span (Set.mem_insert_of_mem _ ⟨m, rfl⟩)

/-- Strategy-difference subspace $\mathrm{Span}(T_i^\top) \subseteq \mathbb{R}^\kappa$ spanned by
the shifted rows $p_{i,j} - \xi_{i,j}$ ($j \in \mathrm{Fin}\,k_i$) of $L_i$. -/
def pressDysonSpan {n : ℕ} {k : Fin n → ℕ} (i : Fin n)
    (L_i : Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ) : Submodule ℝ (Fin (∏ m, k m) → ℝ) :=
  Submodule.span ℝ (Set.range fun j : Fin (k i) ↦ (fun r ↦ L_i j r) - strategyExtractVec k i j)
/-- Definitional expansion of `pressDysonSpan`. -/
theorem pressDysonSpan_def {n : ℕ} {k : Fin n → ℕ} (i : Fin n)
    (L_i : Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ) :
    pressDysonSpan i L_i =
      Submodule.span ℝ (Set.range fun j : Fin (k i) ↦
        (fun r ↦ L_i j r) - strategyExtractVec k i j) := rfl
/-- Under column-random strategies $L_\tau$, `pressDysonSpan i (L i)` equals the column span of
`(peeTransitionDiff L i)ᵀ`. -/
theorem pressDysonSpan_eq_span_peeTransitionDiff {n : ℕ} {k : Fin n → ℕ}
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) (i : Fin n) :
    pressDysonSpan i (L i) = Submodule.span ℝ (Set.range (peeTransitionDiff L i)ᵀ.col) := by
  rw [pressDysonSpan_def, peeTransitionDiff_eq_sub hL i]; rfl

/-- Subspace-intersection definition of a zero-determinant strategy: $L_i$ is a ZD strategy for
player $i$ in game $G$ iff $\mathrm{Span}(V) \cap \mathrm{Span}(T_i^\top) \ne \{0\}$. -/
def IsZDStrategy {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (i : Fin n)
    (L_i : Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ) : Prop :=
  payoffSpan G ⊓ pressDysonSpan i L_i ≠ ⊥
/-- Definitional expansion of `IsZDStrategy`. -/
theorem isZDStrategy_def {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (i : Fin n)
    (L_i : Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ) :
    IsZDStrategy G i L_i = (payoffSpan G ⊓ pressDysonSpan i L_i ≠ ⊥) := rfl
/-- Subspace-intersection characterization of `IsZDStrategy`. -/
@[grind =] theorem isZDStrategy_iff {n : ℕ} {k : Fin n → ℕ} {G : FiniteGame n k} {i : Fin n}
    {L_i : Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ} :
    IsZDStrategy G i L_i ↔ payoffSpan G ⊓ pressDysonSpan i L_i ≠ ⊥ := Iff.rfl
/-- Explicit nonzero-witness characterization of `IsZDStrategy`. -/
theorem isZDStrategy_iff_exists_ne_zero {n : ℕ} {k : Fin n → ℕ} {G : FiniteGame n k} {i : Fin n}
    {L_i : Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ} :
    IsZDStrategy G i L_i ↔
      ∃ v : Fin (∏ m, k m) → ℝ, v ≠ 0 ∧ v ∈ payoffSpan G ∧ v ∈ pressDysonSpan i L_i := by
  rw [isZDStrategy_iff, Submodule.ne_bot_iff]
  exact ⟨fun ⟨v, hv, hv0⟩ ↦ ⟨v, hv0, hv.1, hv.2⟩, fun ⟨v, hv0, h1, h2⟩ ↦ ⟨v, ⟨h1, h2⟩, hv0⟩⟩
/-- Under column-random strategies $L_\tau$, `IsZDStrategy G i (L i)` is equivalent to nontrivial
intersection of `payoffSpan G` with the column span of `(peeTransitionDiff L i)ᵀ`. -/
theorem isZDStrategy_iff_peeTransitionDiff {n : ℕ} {k : Fin n → ℕ} {G : FiniteGame n k}
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) (i : Fin n) :
    IsZDStrategy G i (L i) ↔
      payoffSpan G ⊓ Submodule.span ℝ (Set.range (peeTransitionDiff L i)ᵀ.col) ≠ ⊥ := by
  rw [isZDStrategy_iff, pressDysonSpan_eq_span_peeTransitionDiff hL i]

/-! ### 3. Universal ZD design formula, permissibility, and unique last-row completion -/

/-- Expected payoff tuple $E c = (E c_1, \dots, E c_n) \in \mathbb{R}^n$ under profile vector $\mu$,
defined by $E c_m = V_m^c \cdot \mu$. -/
def expectedPayoff {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (μ : Fin (∏ m, k m) → ℝ) : Fin n → ℝ := fun m ↦ G.payoffRowVec m ⬝ᵥ μ
/-- Definitional expansion of `expectedPayoff`. -/
theorem expectedPayoff_def {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (μ : Fin (∏ m, k m) → ℝ) : expectedPayoff G μ = fun m ↦ G.payoffRowVec m ⬝ᵥ μ := rfl
/-- Coordinate evaluation of `expectedPayoff G μ` for player `m`. -/
@[simp, grind =] theorem expectedPayoff_apply {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (μ : Fin (∏ m, k m) → ℝ) (m : Fin n) : expectedPayoff G μ m = G.payoffRowVec m ⬝ᵥ μ := rfl

/-- Profile-space evaluation $\ell(V^c_1, \dots, V^c_n, \mathbf{1}_\kappa^\top) \in
\mathbb{R}^\kappa$ of a linear functional
$\ell : (\mathrm{Fin}(n + 1) \to \mathbb{R}) \to_\mathbb{R} \mathbb{R}$. -/
def evalPayoffLinear {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (ℓ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) : Fin (∏ m, k m) → ℝ :=
  fun r ↦ ℓ (Fin.snoc (fun m ↦ G.payoffRowVec m r) 1)
/-- Definitional expansion of `evalPayoffLinear`. -/
theorem evalPayoffLinear_def {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (ℓ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) :
    evalPayoffLinear G ℓ = fun r ↦ ℓ (Fin.snoc (fun m ↦ G.payoffRowVec m r) 1) := rfl
/-- Coordinate evaluation of `evalPayoffLinear G ℓ` at profile `r`. -/
@[simp, grind =] theorem evalPayoffLinear_apply {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (ℓ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (r : Fin (∏ m, k m)) :
    evalPayoffLinear G ℓ r = ℓ (Fin.snoc (fun m ↦ G.payoffRowVec m r) 1) := rfl

private lemma linearMap_apply_snoc {n : ℕ} (ℓ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (y : Fin n → ℝ)
    (c : ℝ) :
    ℓ (Fin.snoc y c) =
      (∑ m : Fin n, y m * ℓ (Pi.single m.castSucc 1)) + c * ℓ (Pi.single (Fin.last n) 1) := by
  have hdecomp : Fin.snoc y c = (∑ m : Fin n, y m • Pi.single m.castSucc (1 : ℝ)) +
      c • Pi.single (Fin.last n) (1 : ℝ) := by
    ext p; refine Fin.lastCases ?_ (fun m ↦ ?_) p
    · rw [Fin.snoc_last, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, Finset.sum_eq_zero fun m _ ↦ by
          rw [Pi.smul_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last m).symm, smul_zero], zero_add]
    · simp [Finset.sum_apply, Pi.single_apply, Fin.castSucc_inj, Fin.castSucc_ne_last]
  rw [hdecomp, map_add, map_smul, map_sum]; simp [map_smul, smul_eq_mul]

/-- Basis expansion of `evalPayoffLinear G ℓ` in terms of `G.payoffRowVec` and $1$. -/
theorem evalPayoffLinear_eq_sum {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (ℓ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) :
    evalPayoffLinear G ℓ =
      (∑ m : Fin n, ℓ (Pi.single m.castSucc 1) • G.payoffRowVec m) +
        ℓ (Pi.single (Fin.last n) 1) • 1 := by
  ext r; rw [evalPayoffLinear_apply, linearMap_apply_snoc]; simp [Finset.sum_apply, mul_comm]

/-- For every linear functional $\ell$, `evalPayoffLinear G ℓ` belongs to `payoffSpan G`. -/
theorem evalPayoffLinear_mem_payoffSpan {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (ℓ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) : evalPayoffLinear G ℓ ∈ payoffSpan G := by
  rw [evalPayoffLinear_eq_sum]
  exact Submodule.add_mem _
    (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (payoffRowVec_mem_payoffSpan G m))
    (Submodule.smul_mem _ _ (one_mem_payoffSpan G))

/-- Dot product of `evalPayoffLinear G ℓ` with $\mu \in \mathbb{R}^\kappa$ equals
$\ell(E c_1, \dots, E c_n, \sum_r \mu_r)$. -/
theorem evalPayoffLinear_dotProduct {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (ℓ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (μ : Fin (∏ m, k m) → ℝ) :
    evalPayoffLinear G ℓ ⬝ᵥ μ = ℓ (Fin.snoc (expectedPayoff G μ) (∑ r, μ r)) := by
  rw [evalPayoffLinear_eq_sum, add_dotProduct, sum_dotProduct, smul_dotProduct, one_dotProduct,
    linearMap_apply_snoc]
  simp [smul_dotProduct, expectedPayoff_apply, mul_comm]

/-- On any probability distribution $\mu \in \Upsilon^\kappa$, `evalPayoffLinear G ℓ ⬝ᵥ μ` equals
$\ell(E c_1, \dots, E c_n, 1)$. -/
theorem evalPayoffLinear_dotProduct_of_isProbDist {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (ℓ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) {μ : Fin (∏ m, k m) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) :
    evalPayoffLinear G ℓ ⬝ᵥ μ = ℓ (Fin.snoc (expectedPayoff G μ) 1) := by
  rw [evalPayoffLinear_dotProduct, hμ.sum_eq_one]

/-- Constructor for $z \mapsto \sum_{m=1}^n \alpha_m z_m + \alpha_0 z_{n+1}$ representing the
affine payoff relation $\sum_{m=1}^n \alpha_m E c_m + \alpha_0 = 0$. -/
def mkPayoffLinear {n : ℕ} (α : Fin n → ℝ) (α₀ : ℝ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun z := (∑ m : Fin n, α m * z m.castSucc) + α₀ * z (Fin.last n)
  map_add' _ _ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c,
      ← Finset.mul_sum, mul_add]
/-- Definitional evaluation of `mkPayoffLinear α α₀`. -/
theorem mkPayoffLinear_def {n : ℕ} (α : Fin n → ℝ) (α₀ : ℝ) (z : Fin (n + 1) → ℝ) :
    mkPayoffLinear α α₀ z = (∑ m : Fin n, α m * z m.castSucc) + α₀ * z (Fin.last n) := rfl
/-- Evaluating `mkPayoffLinear α α₀` on `Fin.snoc y c` produces $\sum_m \alpha_m y_m + \alpha_0 c$.
-/
@[simp, grind =] theorem mkPayoffLinear_snoc {n : ℕ} (α : Fin n → ℝ) (α₀ : ℝ) (y : Fin n → ℝ)
    (c : ℝ) : mkPayoffLinear α α₀ (Fin.snoc y c) = (∑ m : Fin n, α m * y m) + α₀ * c := by
  simp [mkPayoffLinear_def]
/-- Profile-space evaluation of `mkPayoffLinear α α₀` equals $\sum_m \alpha_m V_m^c + \alpha_0
\mathbf{1}_\kappa$. -/
theorem evalPayoffLinear_mkPayoffLinear {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (α : Fin n → ℝ) (α₀ : ℝ) :
    evalPayoffLinear G (mkPayoffLinear α α₀) =
      (∑ m : Fin n, α m • G.payoffRowVec m) + α₀ • 1 := by ext r; simp [Finset.sum_apply]

/-- Single-action universal ZD row design
$p_{i,j} = \mu_0 \ell_0(V^c_1, \dots, V^c_n, \mathbf{1}_\kappa^\top) + \xi_{i,j}$. -/
def zdSingleRow {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (i : Fin n) (j : Fin (k i))
    (ℓ₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (μ₀ : ℝ) : Fin (∏ m, k m) → ℝ :=
  μ₀ • evalPayoffLinear G ℓ₀ + strategyExtractVec k i j
/-- Definitional expansion of `zdSingleRow`. -/
theorem zdSingleRow_def {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (i : Fin n) (j : Fin (k i))
    (ℓ₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (μ₀ : ℝ) :
    zdSingleRow G i j ℓ₀ μ₀ = μ₀ • evalPayoffLinear G ℓ₀ + strategyExtractVec k i j := rfl
/-- Coordinate evaluation of `zdSingleRow G i j ℓ₀ μ₀` at profile `r`. -/
@[simp, grind =] theorem zdSingleRow_apply {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (i : Fin n) (j : Fin (k i)) (ℓ₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (μ₀ : ℝ) (r : Fin (∏ m, k m)) :
    zdSingleRow G i j ℓ₀ μ₀ r = μ₀ * ℓ₀ (Fin.snoc (fun m ↦ G.payoffRowVec m r) 1) +
      if (Matrix.lexMultiIndexEquiv k).symm r i = j then 1 else 0 := by simp [zdSingleRow_def]
/-- Subtracting $\xi_{i,j}$ from `zdSingleRow G i j ℓ₀ μ₀` isolates $\mu_0 \ell_0(V^c, \mathbf{1})$.
-/
theorem zdSingleRow_sub_strategyExtractVec {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    (i : Fin n) (j : Fin (k i)) (ℓ₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (μ₀ : ℝ) :
    zdSingleRow G i j ℓ₀ μ₀ - strategyExtractVec k i j = μ₀ • evalPayoffLinear G ℓ₀ :=
  add_sub_cancel_right _ _

/-- Universal $(k_i - 1)$-row ZD design family $p_{i,j} = \mu_{i,j} \ell_{i,j}(V^c_1, \dots, V^c_n,
\mathbf{1}_\kappa^\top) + \xi_{i,j}$ ($j \in \mathrm{Fin}(k_i - 1)$) for player $i$. -/
def zdDesignRow {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (i : Fin n)
    (ℓ : Fin (k i - 1) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (μParam : Fin (k i - 1) → ℝ)
    (j : Fin (k i - 1)) : Fin (∏ m, k m) → ℝ :=
  zdSingleRow G i (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))) (ℓ j) (μParam j)
/-- Definitional expansion of `zdDesignRow`. -/
theorem zdDesignRow_def {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (i : Fin n)
    (ℓ : Fin (k i - 1) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (μParam : Fin (k i - 1) → ℝ)
    (j : Fin (k i - 1)) :
    zdDesignRow G i ℓ μParam j =
      zdSingleRow G i (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
        (ℓ j) (μParam j) := rfl
/-- Explicit linear-plus-extraction expansion of `zdDesignRow`. -/
theorem zdDesignRow_eq_zdSingleRow {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (i : Fin n)
    (ℓ : Fin (k i - 1) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (μParam : Fin (k i - 1) → ℝ)
    (j : Fin (k i - 1)) :
    zdDesignRow G i ℓ μParam j = μParam j • evalPayoffLinear G (ℓ j) +
      strategyExtractVec k i (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))) := rfl

/-- Single-row universal ZD enforcement: if all players use column-random strategies, $\mu \in
\Upsilon^\kappa$ is stationary under `peeMatrix L`, and row $j$ of $L_i$ equals `zdSingleRow G i j
ℓ₀ μ₀` with $\mu_0 \ne 0$, then $\ell_0(E c_1, \dots, E c_n, 1) = 0$. -/
theorem zdSingleRow_enforces_payoff_relation {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) {μ : Fin (∏ m, k m) → ℝ}
    (hμ_prob : ProbabilityTheory.IsProbDist μ) (hμ_stat : peeMatrix L *ᵥ μ = μ)
    {i : Fin n} {j : Fin (k i)} {ℓ₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ} {μ₀ : ℝ}
    (hrow : (fun r ↦ L i j r) = zdSingleRow G i j ℓ₀ μ₀) (hμ₀ : μ₀ ≠ 0) :
    ℓ₀ (Fin.snoc (expectedPayoff G μ) 1) = 0 := by
  have hann := pressDysonDiff_dotProduct_eq_zero hL hμ_stat i j
  rw [hrow, zdSingleRow_sub_strategyExtractVec, smul_dotProduct,
    evalPayoffLinear_dotProduct_of_isProbDist G ℓ₀ hμ_prob, smul_eq_mul, mul_eq_zero] at hann
  exact hann.resolve_left hμ₀

/-- Multi-row universal ZD enforcement: if rows $0, \dots, k_i - 2$ of $L_i$ equal `zdDesignRow G i
ℓ μParam` with $\mu_{i,j} \ne 0$, every stationary distribution $\mu \in \Upsilon^\kappa$ satisfies
$\ell_{i,j}(E c_1, \dots, E c_n, 1) = 0$ for all $j \in \mathrm{Fin}(k_i - 1)$. -/
theorem zdDesignRow_enforces_payoff_relations {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) {μ : Fin (∏ m, k m) → ℝ}
    (hμ_prob : ProbabilityTheory.IsProbDist μ) (hμ_stat : peeMatrix L *ᵥ μ = μ)
    {i : Fin n} {ℓ : Fin (k i - 1) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ} {μParam : Fin (k i - 1) → ℝ}
    (hrows : ∀ j : Fin (k i - 1),
      (fun r ↦ L i (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))) r) =
        zdDesignRow G i ℓ μParam j)
    (hμParam : ∀ j : Fin (k i - 1), μParam j ≠ 0) (j : Fin (k i - 1)) :
    ℓ j (Fin.snoc (expectedPayoff G μ) 1) = 0 :=
  zdSingleRow_enforces_payoff_relation G hL hμ_prob hμ_stat (hrows j) (hμParam j)

/-- Simultaneous multi-player ZD enforcement: when any coalition $S \subseteq \mathrm{Fin}\,n$
designs its first $k_i - 1$ rows via `zdDesignRow`, every stationary distribution $\mu \in
\Upsilon^\kappa$ simultaneously satisfies all designed linear payoff relations of all $i \in S$. -/
theorem multiPlayer_zdDesignRow_enforces_payoff_relations {n : ℕ} {k : Fin n → ℕ}
    (G : FiniteGame n k) {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) {μ : Fin (∏ m, k m) → ℝ}
    (hμ_prob : ProbabilityTheory.IsProbDist μ) (hμ_stat : peeMatrix L *ᵥ μ = μ)
    (S : Finset (Fin n)) (ℓ : (i : Fin n) → Fin (k i - 1) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ)
    (μParam : (i : Fin n) → Fin (k i - 1) → ℝ)
    (hrows : ∀ i ∈ S, ∀ j : Fin (k i - 1),
      (fun r ↦ L i (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))) r) =
        zdDesignRow G i (ℓ i) (μParam i) j)
    (hμParam : ∀ i ∈ S, ∀ j : Fin (k i - 1), μParam i j ≠ 0) :
    ∀ i ∈ S, ∀ j : Fin (k i - 1), ℓ i j (Fin.snoc (expectedPayoff G μ) 1) = 0 :=
  fun i hi j ↦ zdDesignRow_enforces_payoff_relations G hL hμ_prob hμ_stat (hrows i hi)
    (hμParam i hi) j

/-- Any strategy matrix $L_i$ containing a row `zdSingleRow G i j ℓ₀ μ₀` with $\mu_0 \ne 0$ and
`evalPayoffLinear G ℓ₀ ≠ 0` satisfies `IsZDStrategy G i L_i`. -/
theorem isZDStrategy_of_zdSingleRow {n : ℕ} {k : Fin n → ℕ} {G : FiniteGame n k} {i : Fin n}
    {L_i : Matrix (Fin (k i)) (Fin (∏ m, k m)) ℝ} {j : Fin (k i)}
    {ℓ₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ} {μ₀ : ℝ}
    (hrow : (fun r ↦ L_i j r) = zdSingleRow G i j ℓ₀ μ₀) (hμ₀ : μ₀ ≠ 0)
    (hℓ₀ : evalPayoffLinear G ℓ₀ ≠ 0) : IsZDStrategy G i L_i := by
  rw [isZDStrategy_iff_exists_ne_zero]
  refine ⟨μ₀ • evalPayoffLinear G ℓ₀, smul_ne_zero hμ₀ hℓ₀,
    Submodule.smul_mem _ μ₀ (evalPayoffLinear_mem_payoffSpan G ℓ₀), ?_⟩
  rw [pressDysonSpan_def]; refine Submodule.subset_span ⟨j, ?_⟩
  dsimp only; rw [hrow, zdSingleRow_sub_strategyExtractVec]

/-- Cesàro time-average availability theorem: if $\frac{1}{T} \sum_{t=0}^{T-1} x(t) \to \bar{x}$
from $x_0 \in \Upsilon^\kappa$, then $\bar{x}$ is a stationary probability distribution of
`peeMatrix L` and satisfies $\ell_0(E c_1(\bar{x}), \dots, E c_n(\bar{x}), 1) = 0$. -/
theorem expectedPayoff_cesaro_enforces_relation {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k)
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) {x₀ bar_x : Fin (∏ m, k m) → ℝ}
    (hx₀ : ProbabilityTheory.IsProbDist x₀)
    (hcesaro : Tendsto
      (fun T : ℕ ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, peeOrbit L x₀ t) atTop (𝓝 bar_x))
    {i : Fin n} {j : Fin (k i)} {ℓ₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ} {μ₀ : ℝ}
    (hrow : (fun r ↦ L i j r) = zdSingleRow G i j ℓ₀ μ₀) (hμ₀ : μ₀ ≠ 0) :
    ProbabilityTheory.IsProbDist bar_x ∧ peeMatrix L *ᵥ bar_x = bar_x ∧
      ℓ₀ (Fin.snoc (expectedPayoff G bar_x) 1) = 0 := by
  let avg : ℕ → Fin (∏ m, k m) → ℝ := fun T ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, peeOrbit L x₀ t
  have hbar_prob : ProbabilityTheory.IsProbDist bar_x := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun r ↦ ge_of_tendsto' (tendsto_pi_nhds.mp hcesaro r) fun T ↦ ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
        (Finset.sum_nonneg fun t _ ↦ (isProbDist_peeOrbit hL hx₀ t).nonneg r)
    · have hsum_tend : Tendsto (fun T : ℕ ↦ ∑ r, avg T r) atTop (𝓝 (∑ r, bar_x r)) := by
        have hdot : Tendsto (fun T : ℕ ↦ (1 : Fin (∏ m, k m) → ℝ) ⬝ᵥ avg T) atTop
            (𝓝 ((1 : Fin (∏ m, k m) → ℝ) ⬝ᵥ bar_x)) :=
          ((continuous_const.dotProduct continuous_id).tendsto bar_x).comp hcesaro
        simpa only [one_dotProduct] using hdot
      have hev : (fun T : ℕ ↦ ∑ r, avg T r) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with T hT
        have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [avg]; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Finset.mul_sum]
        rw [Finset.sum_comm]; simp [(isProbDist_peeOrbit hL hx₀ _).sum_eq_one, hT0]
      exact tendsto_nhds_unique hsum_tend (tendsto_const_nhds.congr' hev.symm)
  have hbar_stat : peeMatrix L *ᵥ bar_x = bar_x := by
    have hcont : Tendsto (fun T : ℕ ↦ peeMatrix L *ᵥ avg T - avg T) atTop
        (𝓝 (peeMatrix L *ᵥ bar_x - bar_x)) :=
      (((continuous_const.matrix_mulVec continuous_id).sub continuous_id).tendsto bar_x).comp
        hcesaro
    have hzero : Tendsto (fun T : ℕ ↦ peeMatrix L *ᵥ avg T - avg T) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun r ↦ ?_
      have htel : ∀ T : ℕ,
          (peeMatrix L *ᵥ avg T - avg T) r = (T : ℝ)⁻¹ * (peeOrbit L x₀ T r - x₀ r) := fun T ↦ by
        have hvec : peeMatrix L *ᵥ avg T - avg T =
            (T : ℝ)⁻¹ • (peeOrbit L x₀ T - peeOrbit L x₀ 0) := by
          dsimp only [avg]; rw [Matrix.mulVec_smul, ← smul_sub, Matrix.mulVec_sum]; congr 1
          rw [show (∑ t ∈ Finset.range T, peeMatrix L *ᵥ peeOrbit L x₀ t) =
            ∑ t ∈ Finset.range T, peeOrbit L x₀ (t + 1) from
            Finset.sum_congr rfl fun t _ ↦ (peeOrbit_succ L x₀ t).symm,
            ← Finset.sum_sub_distrib, Finset.sum_range_sub]
        simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hvec r
      simp_rw [htel]
      refine squeeze_zero_norm (fun T ↦ ?_)
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hT_prob := isProbDist_peeOrbit hL hx₀ T
      have habs : |peeOrbit L x₀ T r - x₀ r| ≤ 1 :=
        abs_sub_le_iff.mpr ⟨by linarith [hT_prob.le_one r, hx₀.nonneg r],
          by linarith [hx₀.le_one r, hT_prob.nonneg r]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg T)) habs
    exact sub_eq_zero.mp (tendsto_nhds_unique hcont hzero)
  exact ⟨hbar_prob, hbar_stat,
    zdSingleRow_enforces_payoff_relation G hL hbar_prob hbar_stat hrow hμ₀⟩

/-- Permissibility predicate for $m$ designed strategy rows $p_j \in \mathbb{R}^\kappa$: every entry
and every column sum lies in $[0, 1]$. -/
def IsPermissibleZDDesign {m κ : ℕ} (p : Fin m → Fin κ → ℝ) : Prop :=
  (∀ j r, 0 ≤ p j r ∧ p j r ≤ 1) ∧ (∀ r, 0 ≤ ∑ j, p j r ∧ ∑ j, p j r ≤ 1)
/-- Definitional expansion of `IsPermissibleZDDesign`. -/
theorem isPermissibleZDDesign_def {m κ : ℕ} (p : Fin m → Fin κ → ℝ) :
    IsPermissibleZDDesign p =
      ((∀ j r, 0 ≤ p j r ∧ p j r ≤ 1) ∧ (∀ r, 0 ≤ ∑ j, p j r ∧ ∑ j, p j r ≤ 1)) := rfl
/-- Entrywise and column-sum characterization of `IsPermissibleZDDesign`. -/
@[grind =] theorem isPermissibleZDDesign_iff {m κ : ℕ} {p : Fin m → Fin κ → ℝ} :
    IsPermissibleZDDesign p ↔
      (∀ j r, 0 ≤ p j r ∧ p j r ≤ 1) ∧ (∀ r, 0 ≤ ∑ j, p j r ∧ ∑ j, p j r ≤ 1) := Iff.rfl

/-- Canonical $k_i \times \kappa$ strategy matrix completing $k_i - 1$ designed rows $p$ by setting
the final row $k_i - 1$ equal to $\mathbf{1}_\kappa^\top - \sum_{j=0}^{k_i-2} p_j$. -/
def completeStrategyMatrix {k_i κ : ℕ} (p : Fin (k_i - 1) → Fin κ → ℝ) :
    Matrix (Fin k_i) (Fin κ) ℝ :=
  Matrix.of fun a r ↦
    if h : a.val < k_i - 1 then p ⟨a.val, h⟩ r else 1 - ∑ j : Fin (k_i - 1), p j r
/-- Definitional expansion of `completeStrategyMatrix`. -/
theorem completeStrategyMatrix_def {k_i κ : ℕ} (p : Fin (k_i - 1) → Fin κ → ℝ) :
    completeStrategyMatrix p = Matrix.of fun a r ↦
      if h : a.val < k_i - 1 then p ⟨a.val, h⟩ r else 1 - ∑ j : Fin (k_i - 1), p j r := rfl
/-- On any row index $j < k_i - 1$, `completeStrategyMatrix p` agrees with $p_j$. -/
@[simp, grind =] theorem completeStrategyMatrix_apply_lt {k_i κ : ℕ}
    (p : Fin (k_i - 1) → Fin κ → ℝ) (j : Fin (k_i - 1)) (r : Fin κ) :
    completeStrategyMatrix p
      (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))) r = p j r := by
  simp [completeStrategyMatrix_def, j.isLt]
/-- On the last row $k_i - 1$, `completeStrategyMatrix p` equals $1 - \sum_j p_j(r)$. -/
@[simp, grind =] theorem completeStrategyMatrix_apply_last {k_i κ : ℕ} [NeZero k_i]
    (p : Fin (k_i - 1) → Fin κ → ℝ) (r : Fin κ) :
    completeStrategyMatrix p ⟨k_i - 1, Nat.sub_one_lt (NeZero.ne k_i)⟩ r =
      1 - ∑ j : Fin (k_i - 1), p j r := by simp [completeStrategyMatrix_def]

/-- `completeStrategyMatrix p` is column-random iff `IsPermissibleZDDesign p` holds. -/
theorem isColRandomMatrix_completeStrategyMatrix_iff {k_i κ : ℕ} [NeZero k_i]
    {p : Fin (k_i - 1) → Fin κ → ℝ} :
    IsColRandomMatrix (completeStrategyMatrix p) ↔ IsPermissibleZDDesign p := by
  rcases k_i with _ | m
  · exact absurd rfl (NeZero.ne 0)
  rw [isColRandomMatrix_iff, isPermissibleZDDesign_iff]
  have hsum : ∀ r : Fin κ, ∑ a : Fin (m + 1), completeStrategyMatrix p a r = 1 := fun r ↦ by
    rw [Fin.sum_univ_castSucc,
      show (∑ j : Fin m, completeStrategyMatrix p j.castSucc r) = ∑ j : Fin m, p j r from
        Finset.sum_congr rfl fun j _ ↦ completeStrategyMatrix_apply_lt p j r]
    have hlast : completeStrategyMatrix p (Fin.last m) r = 1 - ∑ j : Fin m, p j r :=
      completeStrategyMatrix_apply_last p r
    rw [hlast, add_sub_cancel]
  constructor
  · intro hcol; refine ⟨fun j r ↦ ?_, fun r ↦ ⟨Finset.sum_nonneg fun j _ ↦ ?_, ?_⟩⟩
    · have hj : completeStrategyMatrix p j.castSucc r = p j r :=
        completeStrategyMatrix_apply_lt p j r
      exact ⟨hj ▸ (hcol r).nonneg j.castSucc, hj ▸ (hcol r).le_one j.castSucc⟩
    · have hj : completeStrategyMatrix p j.castSucc r = p j r :=
        completeStrategyMatrix_apply_lt p j r
      exact hj ▸ (hcol r).nonneg j.castSucc
    · have hlast : 0 ≤ completeStrategyMatrix p (Fin.last m) r := (hcol r).nonneg (Fin.last m)
      have hlast_eq := completeStrategyMatrix_apply_last p r
      change completeStrategyMatrix p (Fin.last m) r = 1 - ∑ j, p j r at hlast_eq
      linarith
  · rintro ⟨hp_ent, hp_sum⟩ r; rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun a ↦ Fin.lastCases ?_ (fun j ↦ ?_) a, hsum r⟩
    · have hlast_eq := completeStrategyMatrix_apply_last p r
      change completeStrategyMatrix p (Fin.last m) r = 1 - ∑ j, p j r at hlast_eq
      linarith [(hp_sum r).2]
    · have hj : completeStrategyMatrix p j.castSucc r = p j r :=
        completeStrategyMatrix_apply_lt p j r
      rw [hj]; exact (hp_ent j r).1

/-- Any column-random matrix $M \in \Upsilon_{k_i \times \kappa}$ matching $p$ on its first
$k_i - 1$ rows coincides with `completeStrategyMatrix p`. -/
theorem eq_completeStrategyMatrix_of_isColRandomMatrix {k_i κ : ℕ} [NeZero k_i]
    {p : Fin (k_i - 1) → Fin κ → ℝ} {M : Matrix (Fin k_i) (Fin κ) ℝ} (hM : IsColRandomMatrix M)
    (hinit : ∀ (j : Fin (k_i - 1)) (r : Fin κ),
      M (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))) r = p j r) :
    M = completeStrategyMatrix p := by
  rcases k_i with _ | m
  · exact absurd rfl (NeZero.ne 0)
  ext a r; refine Fin.lastCases ?_ (fun j ↦ ?_) a
  · have hcol := hM.col_sum_eq_one r; rw [Fin.sum_univ_castSucc] at hcol
    have hsum_init : (∑ j : Fin m, M j.castSucc r) = ∑ j : Fin m, p j r :=
      Finset.sum_congr rfl fun j _ ↦ hinit j r
    have hlast_eq : completeStrategyMatrix p (Fin.last m) r = 1 - ∑ j : Fin m, p j r :=
      completeStrategyMatrix_apply_last p r
    linarith
  · exact (hinit j r).trans (completeStrategyMatrix_apply_lt p j r).symm

/-- For any permissible $(k_i - 1)$-row design $p$, `completeStrategyMatrix p` is the unique
column-random matrix in $\Upsilon_{k_i \times \kappa}$ extending $p$. -/
theorem existsUnique_colRandomMatrix_extending {k_i κ : ℕ} [NeZero k_i]
    {p : Fin (k_i - 1) → Fin κ → ℝ} (hp : IsPermissibleZDDesign p) :
    ∃! M : Matrix (Fin k_i) (Fin κ) ℝ, IsColRandomMatrix M ∧
      ∀ (j : Fin (k_i - 1)) (r : Fin κ),
        M (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))) r = p j r :=
  ⟨completeStrategyMatrix p,
    ⟨isColRandomMatrix_completeStrategyMatrix_iff.mpr hp, completeStrategyMatrix_apply_lt p⟩,
    fun _ ⟨hM, hinit⟩ ↦ eq_completeStrategyMatrix_of_isColRandomMatrix hM hinit⟩

/-! ### 4. Availability characterization, determinant row-replacement, and counterexample -/

/-- Limiting stationary distribution property: $\exists \mu \in \Upsilon^\kappa$ such that
$\lim_{t \to \infty} L^t x_0 = \mu$ for all $x_0 \in \Upsilon^\kappa$. -/
def HasLimitingStationaryDist {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ) : Prop :=
  ∃ μ : Fin κ → ℝ, ProbabilityTheory.IsProbDist μ ∧
    ∀ x₀ : Fin κ → ℝ, ProbabilityTheory.IsProbDist x₀ →
      Tendsto (fun t : ℕ ↦ (L ^ t) *ᵥ x₀) atTop (𝓝 μ)
/-- Definitional expansion of `HasLimitingStationaryDist`. -/
theorem hasLimitingStationaryDist_def {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ) :
    HasLimitingStationaryDist L = (∃ μ : Fin κ → ℝ, ProbabilityTheory.IsProbDist μ ∧
      ∀ x₀ : Fin κ → ℝ, ProbabilityTheory.IsProbDist x₀ →
        Tendsto (fun t : ℕ ↦ (L ^ t) *ᵥ x₀) atTop (𝓝 μ)) := rfl
/-- Existential characterization of `HasLimitingStationaryDist`. -/
@[grind =] theorem hasLimitingStationaryDist_iff {κ : ℕ} {L : Matrix (Fin κ) (Fin κ) ℝ} :
    HasLimitingStationaryDist L ↔ ∃ μ : Fin κ → ℝ, ProbabilityTheory.IsProbDist μ ∧
      ∀ x₀ : Fin κ → ℝ, ProbabilityTheory.IsProbDist x₀ →
        Tendsto (fun t : ℕ ↦ (L ^ t) *ᵥ x₀) atTop (𝓝 μ) := Iff.rfl

/-- Characterization of limiting stationary distributions on nonempty $\mathrm{Fin}\,\kappa$:
`HasLimitingStationaryDist L` holds iff $L^t \to \mu \mathbf{1}_\kappa^\top$ for some $\mu \in
\Upsilon^\kappa$ and $\mathrm{rank}(L - I_\kappa) = \kappa - 1$. -/
theorem hasLimitingStationaryDist_iff_tendsto_pow_and_rank {κ : ℕ} [NeZero κ]
    (L : Matrix (Fin κ) (Fin κ) ℝ) :
    HasLimitingStationaryDist L ↔
      (∃ μ : Fin κ → ℝ, ProbabilityTheory.IsProbDist μ ∧
        Tendsto (fun t : ℕ ↦ L ^ t) atTop (𝓝 (Matrix.vecMulVec μ 1))) ∧
      (peeLaplacian L).rank = κ - 1 := by
  rw [hasLimitingStationaryDist_iff]
  refine ⟨fun ⟨μ, hμ, hall⟩ ↦ ?_, fun ⟨⟨μ, hμ, hlim⟩, _⟩ ↦
    ⟨μ, hμ, forall_isProbDist_tendsto_pow_mulVec_iff_tendsto_pow.mpr hlim⟩⟩
  have hlim := forall_isProbDist_tendsto_pow_mulVec_iff_tendsto_pow.mp hall
  exact ⟨⟨μ, hμ, hlim⟩, rank_peeLaplacian_of_tendsto_pow ⟨μ, hμ, hlim⟩⟩

/-- PEE specialization of `hasLimitingStationaryDist_iff_tendsto_pow_and_rank`. -/
theorem peeMatrix_hasLimitingStationaryDist_iff {n : ℕ} {k : Fin n → ℕ} [∀ m, NeZero (k m)]
    (L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ) :
    HasLimitingStationaryDist (peeMatrix L) ↔
      (∃ μ : Fin (∏ m, k m) → ℝ, ProbabilityTheory.IsProbDist μ ∧
        Tendsto (fun t : ℕ ↦ peeMatrix L ^ t) atTop (𝓝 (Matrix.vecMulVec μ 1))) ∧
      (peeLaplacian (peeMatrix L)).rank = (∏ m, k m) - 1 := by
  have hκ : NeZero (∏ m, k m) := neZero_prod_of_forall k
  exact hasLimitingStationaryDist_iff_tendsto_pow_and_rank (peeMatrix L)

/-- Under column-random strategies $L_\tau$, $p_{i,j} - \xi_{i,j}$ equals the sum of the rows of
`peeLaplacian (peeMatrix L)` over `actionSlice k i j`. -/
theorem pressDysonDiff_eq_sum_actionSlice_peeLaplacian {n : ℕ} {k : Fin n → ℕ}
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) (i : Fin n) (j : Fin (k i)) :
    (fun r ↦ L i j r) - strategyExtractVec k i j =
      ∑ a ∈ actionSlice k i j, fun r ↦ peeLaplacian (peeMatrix L) a r := by
  rw [← strategyExtractVec_vecMul_peeMatrix hL i j, ← vecMul_peeLaplacian,
    strategyExtractVec_vecMul_eq_sum_rows]

/-- Elementary row-replacement determinant identity: for any $s \in \Phi_{i,j}$ under column-random
strategies $L_\tau$, replacing row $s$ of $M = L - I_\kappa$ by $p_{i,j} - \xi_{i,j}$ yields
determinant $0$. -/
theorem det_updateRow_peeLaplacian_of_mem_actionSlice {n : ℕ} {k : Fin n → ℕ} [∀ m, NeZero (k m)]
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) (i : Fin n) (j : Fin (k i))
    {s : Fin (∏ m, k m)} (hs : s ∈ actionSlice k i j) :
    ((peeLaplacian (peeMatrix L)).updateRow s
      ((fun r ↦ L i j r) - strategyExtractVec k i j)).det = 0 := by
  classical
  have hκ : NeZero (∏ m, k m) := neZero_prod_of_forall k
  let M := peeLaplacian (peeMatrix L)
  have hdetM : M.det = 0 := by
    by_contra hne
    have hker : Mᵀ *ᵥ (1 : Fin (∏ m, k m) → ℝ) = 0 := by
      rw [Matrix.mulVec_transpose]
      exact one_vecMul_peeLaplacian_eq_zero (peeMatrix_mem_colStochastic hL)
    have hone := Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) hker
    exact one_ne_zero (congr_fun hone 0)
  rw [pressDysonDiff_eq_sum_actionSlice_peeLaplacian hL i j,
    det_updateRow_eq_dotProduct_adjugate_col, sum_dotProduct]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [← det_updateRow_eq_dotProduct_adjugate_col]
  by_cases has : a = s
  · subst has; rw [Matrix.updateRow_eq_self M a]; exact hdetM
  · refine Matrix.det_zero_of_row_eq has ?_
    rw [Matrix.updateRow_ne has, Matrix.updateRow_self]

/-- Corank-one row-replacement determinant identity: when $\mathrm{rank}(L - I_\kappa) = \kappa - 1$
and $\mu \in \Upsilon^\kappa$ is stationary, replacing any row $s$ of `peeLaplacian (peeMatrix L)`
by $p_{i,j} - \xi_{i,j}$ yields determinant $0$. -/
theorem det_updateRow_peeLaplacian_pressDysonDiff_eq_zero {n : ℕ} {k : Fin n → ℕ}
    [∀ m, NeZero (k m)] {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ))
    (hrank : (peeLaplacian (peeMatrix L)).rank = (∏ m, k m) - 1)
    {μ : Fin (∏ m, k m) → ℝ} (hμ_prob : ProbabilityTheory.IsProbDist μ)
    (hμ_stat : peeMatrix L *ᵥ μ = μ) (i : Fin n) (j : Fin (k i)) (s : Fin (∏ m, k m)) :
    ((peeLaplacian (peeMatrix L)).updateRow s
      ((fun r ↦ L i j r) - strategyExtractVec k i j)).det = 0 := by
  have hκ : NeZero (∏ m, k m) := neZero_prod_of_forall k
  have hμ0 : μ ≠ 0 := fun h0 ↦ ProbabilityTheory.not_isProbDist_zero (h0 ▸ hμ_prob)
  rw [det_updateRow_peeLaplacian_eq_zero_iff (peeMatrix_mem_colStochastic hL) hrank hμ0 hμ_stat]
  exact pressDysonDiff_dotProduct_eq_zero hL hμ_stat i j

/-- Determinant row-replacement proof of payoff enforcement: replacing $s \in \Phi_{i,j}$ of
$M = L - I_\kappa$ by $p_{i,j} - \xi_{i,j}$ gives determinant $0$, and expanding via
`det_updateRow_peeLaplacian_eq_zero_iff` under $\mathrm{rank}(L - I_\kappa) = \kappa - 1$ yields
$\ell_0(E c_1, \dots, E c_n, 1) = 0$. -/
theorem zdSingleRow_enforces_via_det_updateRow {n : ℕ} {k : Fin n → ℕ} [∀ m, NeZero (k m)]
    (G : FiniteGame n k) {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ))
    (hrank : (peeLaplacian (peeMatrix L)).rank = (∏ m, k m) - 1)
    {μ : Fin (∏ m, k m) → ℝ} (hμ_prob : ProbabilityTheory.IsProbDist μ)
    (hμ_stat : peeMatrix L *ᵥ μ = μ)
    {i : Fin n} {j : Fin (k i)} {ℓ₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ} {μ₀ : ℝ}
    (hrow : (fun r ↦ L i j r) = zdSingleRow G i j ℓ₀ μ₀) (hμ₀ : μ₀ ≠ 0) :
    ℓ₀ (Fin.snoc (expectedPayoff G μ) 1) = 0 := by
  have hκ : NeZero (∏ m, k m) := neZero_prod_of_forall k
  have hμ0 : μ ≠ 0 := fun h0 ↦ ProbabilityTheory.not_isProbDist_zero (h0 ▸ hμ_prob)
  obtain ⟨s, hs⟩ := actionSlice_nonempty k i j
  have hdot := (det_updateRow_peeLaplacian_eq_zero_iff (peeMatrix_mem_colStochastic hL) hrank hμ0
    hμ_stat s _).mp (det_updateRow_peeLaplacian_of_mem_actionSlice hL i j hs)
  rw [hrow, zdSingleRow_sub_strategyExtractVec, smul_dotProduct,
    evalPayoffLinear_dotProduct_of_isProbDist G ℓ₀ hμ_prob, smul_eq_mul, mul_eq_zero] at hdot
  exact hdot.resolve_left hμ₀

/-- Availability predicate for $(k_i - 1)$ linear payoff relations $\ell$: expected payoffs along
every PEE trajectory from $x_0 \in \Upsilon^\kappa$ converge to a vector $E c \in \mathbb{R}^n$
satisfying $\ell_j(E c_1, \dots, E c_n, 1) = 0$ for all $j$. -/
def IsZDAvailable {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (i : Fin n)
    (ℓ : Fin (k i - 1) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ)
    (L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ) : Prop :=
  ∃ Ec : Fin n → ℝ,
    (∀ x₀ : Fin (∏ m, k m) → ℝ, ProbabilityTheory.IsProbDist x₀ → ∀ m : Fin n,
      Tendsto (fun t : ℕ ↦ expectedPayoff G (peeOrbit L x₀ t) m) atTop (𝓝 (Ec m))) ∧
    ∀ j : Fin (k i - 1), ℓ j (Fin.snoc Ec 1) = 0
/-- Definitional expansion of `IsZDAvailable`. -/
theorem isZDAvailable_def {n : ℕ} {k : Fin n → ℕ} (G : FiniteGame n k) (i : Fin n)
    (ℓ : Fin (k i - 1) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ)
    (L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ) :
    IsZDAvailable G i ℓ L = (∃ Ec : Fin n → ℝ,
      (∀ x₀ : Fin (∏ m, k m) → ℝ, ProbabilityTheory.IsProbDist x₀ → ∀ m : Fin n,
        Tendsto (fun t : ℕ ↦ expectedPayoff G (peeOrbit L x₀ t) m) atTop (𝓝 (Ec m))) ∧
      ∀ j : Fin (k i - 1), ℓ j (Fin.snoc Ec 1) = 0) := rfl
/-- Existential characterization of `IsZDAvailable`. -/
@[grind =] theorem isZDAvailable_iff {n : ℕ} {k : Fin n → ℕ} {G : FiniteGame n k} {i : Fin n}
    {ℓ : Fin (k i - 1) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ}
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ} :
    IsZDAvailable G i ℓ L ↔ ∃ Ec : Fin n → ℝ,
      (∀ x₀ : Fin (∏ m, k m) → ℝ, ProbabilityTheory.IsProbDist x₀ → ∀ m : Fin n,
        Tendsto (fun t : ℕ ↦ expectedPayoff G (peeOrbit L x₀ t) m) atTop (𝓝 (Ec m))) ∧
      ∀ j : Fin (k i - 1), ℓ j (Fin.snoc Ec 1) = 0 := Iff.rfl

/-- Sufficiency of `HasLimitingStationaryDist (peeMatrix L)` for `IsZDAvailable G i ℓ L`. -/
theorem isZDAvailable_of_hasLimitingStationaryDist {n : ℕ} {k : Fin n → ℕ} [∀ m, NeZero (k m)]
    (G : FiniteGame n k) {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) (hlim : HasLimitingStationaryDist (peeMatrix L))
    {i : Fin n} {ℓ : Fin (k i - 1) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ} {μParam : Fin (k i - 1) → ℝ}
    (hrows : ∀ j : Fin (k i - 1),
      (fun r ↦ L i (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))) r) =
        zdDesignRow G i ℓ μParam j)
    (hμParam : ∀ j : Fin (k i - 1), μParam j ≠ 0) : IsZDAvailable G i ℓ L := by
  have hκ : NeZero (∏ m, k m) := neZero_prod_of_forall k
  obtain ⟨⟨μ, hμ_prob, hpow⟩, hrank⟩ := (peeMatrix_hasLimitingStationaryDist_iff L).mp hlim
  have hμ_stat := mulVec_eq_of_tendsto_pow_vecMulVec_one hpow
  have hall := forall_isProbDist_tendsto_pow_mulVec_iff_tendsto_pow.mpr hpow
  refine ⟨expectedPayoff G μ, fun x₀ hx₀ m ↦ ?_, fun j ↦
    zdSingleRow_enforces_via_det_updateRow G hL hrank hμ_prob hμ_stat (hrows j) (hμParam j)⟩
  simp only [expectedPayoff_apply, peeOrbit_def]
  exact ((continuous_const.dotProduct continuous_id).tendsto μ).comp (hall x₀ hx₀)

/-- Primitive-PEE availability theorem: if all $L_\tau$ are column-random, `peeMatrix L` is
primitive, and player $i$'s first $k_i - 1$ rows follow `zdDesignRow G i ℓ μParam` ($\mu_{i,j} \ne
0$), then `IsZDAvailable G i ℓ L` holds. -/
theorem isZDAvailable_of_isPrimitive {n : ℕ} {k : Fin n → ℕ} [∀ m, NeZero (k m)]
    (G : FiniteGame n k) {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) (hprim : (peeMatrix L).IsPrimitive)
    {i : Fin n} {ℓ : Fin (k i - 1) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ} {μParam : Fin (k i - 1) → ℝ}
    (hrows : ∀ j : Fin (k i - 1),
      (fun r ↦ L i (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))) r) =
        zdDesignRow G i ℓ μParam j)
    (hμParam : ∀ j : Fin (k i - 1), μParam j ≠ 0) : IsZDAvailable G i ℓ L := by
  have hκ : NeZero (∏ m, k m) := neZero_prod_of_forall k
  have hsto := peeMatrix_mem_colStochastic hL
  exact isZDAvailable_of_hasLimitingStationaryDist G hL
    ⟨primitiveStationaryVec (peeMatrix L) hsto hprim,
      isProbDist_primitiveStationaryVec (peeMatrix L) hsto hprim,
      fun _ hx₀ ↦ tendsto_pow_mulVec_primitiveStationaryVec hsto hprim hx₀⟩ hrows hμParam

/-- Primitive-PEE availability for `completeStrategyMatrix (zdDesignRow G i ℓ μParam)`. -/
theorem isZDAvailable_completeStrategyMatrix_of_isPrimitive {n : ℕ} {k : Fin n → ℕ}
    [∀ m, NeZero (k m)] (G : FiniteGame n k)
    {L : (τ : Fin n) → Matrix (Fin (k τ)) (Fin (∏ m, k m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) (hprim : (peeMatrix L).IsPrimitive)
    {i : Fin n} {ℓ : Fin (k i - 1) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ} {μParam : Fin (k i - 1) → ℝ}
    (hLi : L i = completeStrategyMatrix (zdDesignRow G i ℓ μParam))
    (hμParam : ∀ j : Fin (k i - 1), μParam j ≠ 0) : IsZDAvailable G i ℓ L :=
  isZDAvailable_of_isPrimitive G hL hprim
    (fun j ↦ funext fun r ↦ by rw [hLi, completeStrategyMatrix_apply_lt]) hμParam

/-! ### 5. Block lower triangular counterexample and Prisoner's Dilemma equalizer witness -/

private lemma twoByTwoStrategy_zero_row0 (p q : Fin 4 → ℝ)
    (c : Fin (∏ m : Fin 2, twoByTwoActions m)) :
    twoByTwoStrategy p q 0 0 c = p (twoByTwoProfileFinEquiv c) := rfl
private lemma twoByTwoStrategy_zero_row1 (p q : Fin 4 → ℝ)
    (c : Fin (∏ m : Fin 2, twoByTwoActions m)) :
    twoByTwoStrategy p q 0 1 c = 1 - p (twoByTwoProfileFinEquiv c) := rfl

private lemma lexSymm_twoByTwo_pair (a b : Fin 2) :
    (Matrix.lexMultiIndexEquiv twoByTwoActions).symm
      (twoByTwoProfileFinEquiv.symm ⟨2 * a.val + b.val, by omega⟩) = ![a, b] := by
  rw [Equiv.symm_apply_eq]; ext
  have h1 : (twoByTwoProfileFinEquiv.symm ⟨2 * a.val + b.val, by omega⟩).val =
      2 * a.val + b.val := rfl
  have hv := congrArg Fin.val (Matrix.lexMultiIndexEquiv_fin_two twoByTwoActions ![a, b])
  simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, show twoByTwoActions 1 = 2 from rfl] at hv
  omega

private lemma strategyExtractVec_twoByTwo_zero_zero (u : Fin 4) :
    strategyExtractVec twoByTwoActions 0 0 (twoByTwoProfileFinEquiv.symm u) =
      (![1, 1, 0, 0] : Fin 4 → ℝ) u := by
  rw [strategyExtractVec_apply]; fin_cases u
  · have h : (Matrix.lexMultiIndexEquiv twoByTwoActions).symm (twoByTwoProfileFinEquiv.symm 0) 0 =
        0 := congr_fun (lexSymm_twoByTwo_pair 0 0) 0
    simp [h]
  · have h : (Matrix.lexMultiIndexEquiv twoByTwoActions).symm (twoByTwoProfileFinEquiv.symm 1) 0 =
        0 := congr_fun (lexSymm_twoByTwo_pair 0 1) 0
    simp [h]
  · have h : (Matrix.lexMultiIndexEquiv twoByTwoActions).symm (twoByTwoProfileFinEquiv.symm 2) 0 =
        1 := congr_fun (lexSymm_twoByTwo_pair 1 0) 0
    simp [h]
  · have h : (Matrix.lexMultiIndexEquiv twoByTwoActions).symm (twoByTwoProfileFinEquiv.symm 3) 0 =
        1 := congr_fun (lexSymm_twoByTwo_pair 1 1) 0
    simp [h]

/-- Block lower triangular similarity of $2 \times 2$ PEE transition matrices with
$p^2_{1,1} = p^4_{1,1} = p^2_{2,1} = p^4_{2,1} = 0$: conjugating `twoByTwoPeeMatrix p q` by
`pressDysonSwap` zeroes the upper-right $3 \times 2$ block and places $[1, 1]$ in the bottom-right
$1 \times 2$ block. -/
theorem reindex_pressDysonSwap_twoByTwoPeeMatrix_of_zero_cols {p q : Fin 4 → ℝ}
    (hp1 : p 1 = 0) (hp3 : p 3 = 0) (hq1 : q 1 = 0) (hq3 : q 3 = 0) :
    (twoByTwoPeeMatrix p q).reindex pressDysonSwap pressDysonSwap =
      !![p 0 * q 0, p 2 * q 2, 0, 0;
         (1 - p 0) * q 0, (1 - p 2) * q 2, 0, 0;
         p 0 * (1 - q 0), p 2 * (1 - q 2), 0, 0;
         (1 - p 0) * (1 - q 0), (1 - p 2) * (1 - q 2), 1, 1] := by
  have hs : pressDysonSwap.symm = pressDysonSwap ∧ pressDysonSwap 0 = 0 ∧ pressDysonSwap 1 = 2 ∧
      pressDysonSwap 2 = 1 ∧ pressDysonSwap 3 = 3 := ⟨Equiv.symm_swap 1 2, by decide⟩
  have ⟨h00, h01, h02, h03⟩ := twoByTwoPeeMatrix_col_entries p q 0
  have ⟨h10, h11, h12, h13⟩ := twoByTwoPeeMatrix_col_entries p q 1
  have ⟨h20, h21, h22, h23⟩ := twoByTwoPeeMatrix_col_entries p q 2
  have ⟨h30, h31, h32, h33⟩ := twoByTwoPeeMatrix_col_entries p q 3
  ext r c; rw [Matrix.reindex_apply, Matrix.submatrix_apply, hs.1]
  fin_cases r <;> fin_cases c <;>
    simp [hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2, h00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33, hp1, hp3, hq1, hq3]

/-- Concrete $2 \times 2$ counterexample demonstrating that permissibility does not imply
availability: player $1$'s `zdDesignRow` for $E c_2 = 0$ ($\mu_{1,1} = 1$) produces the permissible
strategy $p = (0, 0, 1, 0)$ (with $L_1 = \mathrm{completeStrategyMatrix}(\mathrm{zdDesignRow})$ and
`IsZDStrategy`), and against $q = (1, 0, 1, 0)$ both players' strategies are column-random and
conjugate via `pressDysonSwap` to a block lower triangular matrix, yet neither $L^t \to \mu
\mathbf{1}^\top$, nor $\mathrm{rank}(L - I_4) = 3$, nor `HasLimitingStationaryDist`, nor
`IsZDAvailable` holds because expected payoffs oscillate between $-1$ and $+1$ on
$CC \leftrightarrow DC$. -/
theorem permissible_not_available_counterexample :
    let G : FiniteGame 2 twoByTwoActions :=
      { payoff := fun i s ↦ match i with
          | 0 => (![3, 0, 5, 1] : Fin 4 → ℝ)
              (twoByTwoProfileFinEquiv (Matrix.lexMultiIndexEquiv twoByTwoActions s))
          | 1 => (![-1, -1, 1, 0] : Fin 4 → ℝ)
              (twoByTwoProfileFinEquiv (Matrix.lexMultiIndexEquiv twoByTwoActions s)) }
    let ℓ : Fin (twoByTwoActions 0 - 1) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ := fun _ ↦ mkPayoffLinear ![0, 1] 0
    let μParam : Fin (twoByTwoActions 0 - 1) → ℝ := fun _ ↦ 1
    let p : Fin 4 → ℝ := ![0, 0, 1, 0]
    let q : Fin 4 → ℝ := ![1, 0, 1, 0]
    let L := twoByTwoStrategy p q
    (∀ j, μParam j ≠ 0) ∧ p 1 = 0 ∧ p 3 = 0 ∧ q 1 = 0 ∧ q 3 = 0 ∧
    IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) ∧
    L 0 = completeStrategyMatrix (zdDesignRow G 0 ℓ μParam) ∧
    IsZDStrategy G 0 (L 0) ∧ (∀ τ, IsColRandomMatrix (L τ)) ∧
    ¬ (∃ μ : Fin (∏ m, twoByTwoActions m) → ℝ, ProbabilityTheory.IsProbDist μ ∧
        Tendsto (fun t : ℕ ↦ peeMatrix L ^ t) atTop (𝓝 (Matrix.vecMulVec μ 1))) ∧
    (peeLaplacian (peeMatrix L)).rank ≠ (∏ m, twoByTwoActions m) - 1 ∧
    ¬ HasLimitingStationaryDist (peeMatrix L) ∧ ¬ IsZDAvailable G 0 ℓ L := by
  intro G ℓ μParam p q L
  let j₀ : Fin (twoByTwoActions 0 - 1) := ⟨0, by decide⟩
  have hj₀ : ∀ j : Fin (twoByTwoActions 0 - 1), j = j₀ := fun j ↦ by
    ext; have hj : j.val < 1 := j.isLt; simp only [j₀]; omega
  have hpay1 : ∀ u : Fin 4,
      G.payoffRowVec 1 (twoByTwoProfileFinEquiv.symm u) = (![-1, -1, 1, 0] : Fin 4 → ℝ) u := by
    intro u; rw [G.payoffRowVec_apply]; simp [G]
  have hzd : ∀ c : Fin (∏ m, twoByTwoActions m),
      zdDesignRow G 0 ℓ μParam j₀ c = p (twoByTwoProfileFinEquiv c) := fun c ↦ by
    obtain ⟨u, rfl⟩ := twoByTwoProfileFinEquiv.symm.surjective c
    rw [zdDesignRow_eq_zdSingleRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      evalPayoffLinear_apply, show Fin.castLT j₀ _ = (0 : Fin 2) from rfl,
      strategyExtractVec_twoByTwo_zero_zero u, Equiv.apply_symm_apply]
    simp only [ℓ, μParam, mkPayoffLinear_snoc, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero, hpay1 u]
    fin_cases u <;> norm_num [p]
  have hperm : IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) := by
    rw [isPermissibleZDDesign_iff]; refine ⟨fun j c ↦ ?_, fun c ↦ ?_⟩
    · rw [hj₀ j, hzd c]; obtain ⟨u, rfl⟩ := twoByTwoProfileFinEquiv.symm.surjective c
      fin_cases u <;> simp [p]
    · rw [show (∑ j : Fin (twoByTwoActions 0 - 1), zdDesignRow G 0 ℓ μParam j c) =
          zdDesignRow G 0 ℓ μParam j₀ c from Fin.sum_univ_one _, hzd c]
      obtain ⟨u, rfl⟩ := twoByTwoProfileFinEquiv.symm.surjective c; fin_cases u <;> simp [p]
  have hL0 : L 0 = completeStrategyMatrix (zdDesignRow G 0 ℓ μParam) := by
    ext a c; fin_cases a
    · exact (twoByTwoStrategy_zero_row0 p q c).trans ((hzd c).symm.trans
        (completeStrategyMatrix_apply_lt (zdDesignRow G 0 ℓ μParam) j₀ c).symm)
    · change twoByTwoStrategy p q 0 1 c =
        completeStrategyMatrix (zdDesignRow G 0 ℓ μParam) ⟨2 - 1, by decide⟩ c
      rw [twoByTwoStrategy_zero_row1 p q c, completeStrategyMatrix_apply_last,
        show (∑ j : Fin (twoByTwoActions 0 - 1), zdDesignRow G 0 ℓ μParam j c) =
          zdDesignRow G 0 ℓ μParam j₀ c from Fin.sum_univ_one _, hzd c]
  have hzd_strat : IsZDStrategy G 0 (L 0) := by
    refine isZDStrategy_of_zdSingleRow (j := 0) (ℓ₀ := ℓ j₀) (μ₀ := 1) ?_ one_ne_zero ?_
    · ext c; rw [hL0]; exact completeStrategyMatrix_apply_lt (zdDesignRow G 0 ℓ μParam) j₀ c
    · intro h0; have hval := congr_fun h0 (twoByTwoProfileFinEquiv.symm 2)
      simp [ℓ, Fin.sum_univ_two, hpay1 2] at hval
  have hcol : ∀ τ, IsColRandomMatrix (L τ) := isColRandomMatrix_twoByTwoStrategy_iff.mpr
    ⟨fun u ↦ by fin_cases u <;> simp [p], fun u ↦ by fin_cases u <;> simp [q]⟩
  let r₀ := twoByTwoProfileFinEquiv.symm 0
  let r₂ := twoByTwoProfileFinEquiv.symm 2
  let r₃ := twoByTwoProfileFinEquiv.symm 3
  have hstep0 : peeMatrix L *ᵥ deltaVec (∏ m, twoByTwoActions m) r₀ =
      deltaVec (∏ m, twoByTwoActions m) r₂ := by
    rw [mulVec_deltaVec]; ext c; obtain ⟨v, rfl⟩ := twoByTwoProfileFinEquiv.symm.surjective c
    change twoByTwoPeeMatrix p q v 0 = deltaVec _ r₂ _
    have ⟨h0, h1, h2, h3⟩ := twoByTwoPeeMatrix_col_entries p q 0
    fin_cases v <;> simp [h0, h1, h2, h3, p, q, r₂]
  have hstep2 : peeMatrix L *ᵥ deltaVec (∏ m, twoByTwoActions m) r₂ =
      deltaVec (∏ m, twoByTwoActions m) r₀ := by
    rw [mulVec_deltaVec]; ext c; obtain ⟨v, rfl⟩ := twoByTwoProfileFinEquiv.symm.surjective c
    change twoByTwoPeeMatrix p q v 2 = deltaVec _ r₀ _
    have ⟨h0, h1, h2, h3⟩ := twoByTwoPeeMatrix_col_entries p q 2
    fin_cases v <;> simp [h0, h1, h2, h3, p, q, r₀]
  have hstep3 : peeMatrix L *ᵥ deltaVec (∏ m, twoByTwoActions m) r₃ =
      deltaVec (∏ m, twoByTwoActions m) r₃ := by
    rw [mulVec_deltaVec]; ext c; obtain ⟨v, rfl⟩ := twoByTwoProfileFinEquiv.symm.surjective c
    change twoByTwoPeeMatrix p q v 3 = deltaVec _ r₃ _
    have ⟨h0, h1, h2, h3⟩ := twoByTwoPeeMatrix_col_entries p q 3
    fin_cases v <;> simp [h0, h1, h2, h3, p, q, r₃]
  have horbit0 : ∀ t : ℕ, peeOrbit L (deltaVec _ r₀) (2 * t) = deltaVec _ r₀ ∧
      peeOrbit L (deltaVec _ r₀) (2 * t + 1) = deltaVec _ r₂ := fun t ↦ by
    induction t with
    | zero => exact ⟨peeOrbit_zero _ _, by rw [peeOrbit_succ, peeOrbit_zero, hstep0]⟩
    | succ t ih =>
      have heven : peeOrbit L (deltaVec _ r₀) (2 * (t + 1)) = deltaVec _ r₀ := by
        rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, peeOrbit_succ, ih.2, hstep2]
      exact ⟨heven, by rw [peeOrbit_succ, heven, hstep0]⟩
  have hnot_pow : ¬ (∃ μ : Fin (∏ m, twoByTwoActions m) → ℝ, ProbabilityTheory.IsProbDist μ ∧
      Tendsto (fun t : ℕ ↦ peeMatrix L ^ t) atTop (𝓝 (Matrix.vecMulVec μ 1))) := by
    rintro ⟨μ, -, hpow⟩
    have hlim0 := tendsto_pi_nhds.mp
      (forall_isProbDist_tendsto_pow_mulVec_iff_tendsto_pow.mpr hpow _ (isProbDist_deltaVec _ r₀))
      r₀
    have heven : Tendsto (fun t : ℕ ↦ ((peeMatrix L ^ (2 * t)) *ᵥ deltaVec _ r₀) r₀)
        atTop (𝓝 (μ r₀)) := hlim0.comp (tendsto_atTop_mono (fun t : ℕ ↦ by dsimp; omega) tendsto_id)
    have hodd : Tendsto (fun t : ℕ ↦ ((peeMatrix L ^ (2 * t + 1)) *ᵥ deltaVec _ r₀) r₀)
        atTop (𝓝 (μ r₀)) := hlim0.comp (tendsto_atTop_mono (fun t : ℕ ↦ by dsimp; omega) tendsto_id)
    rw [show (fun t : ℕ ↦ ((peeMatrix L ^ (2 * t)) *ᵥ deltaVec _ r₀) r₀) = fun _ ↦ 1 from
      funext fun t ↦ by rw [← peeOrbit_def, (horbit0 t).1, deltaVec_self]] at heven
    rw [show (fun t : ℕ ↦ ((peeMatrix L ^ (2 * t + 1)) *ᵥ deltaVec _ r₀) r₀) = fun _ ↦ 0 from
      funext fun t ↦ by rw [← peeOrbit_def, (horbit0 t).2, deltaVec_ne _ (by decide : r₀ ≠ r₂)]]
      at hodd
    linarith [tendsto_nhds_unique heven tendsto_const_nhds,
      tendsto_nhds_unique hodd tendsto_const_nhds]
  have hnot_lim : ¬ HasLimitingStationaryDist (peeMatrix L) := fun hlim ↦
    hnot_pow ((peeMatrix_hasLimitingStationaryDist_iff L).mp hlim).1
  have hnot_rank : (peeLaplacian (peeMatrix L)).rank ≠ (∏ m, twoByTwoActions m) - 1 := by
    intro hrank
    let u₁ : Fin (∏ m, twoByTwoActions m) → ℝ := deltaVec _ r₀ + deltaVec _ r₂
    let u₂ : Fin (∏ m, twoByTwoActions m) → ℝ := deltaVec _ r₃
    have hu₂0 : u₂ ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [u₂] using congr_fun h0 r₃)
    have hMu₂ := (peeLaplacian_mulVec_eq_zero_iff_mulVec_eq (peeMatrix L) u₂).mpr hstep3
    have hMu₁ := (peeLaplacian_mulVec_eq_zero_iff_mulVec_eq (peeMatrix L) u₁).mpr
      (by simp [u₁, Matrix.mulVec_add, hstep0, hstep2, add_comm])
    have hκ : NeZero (∏ m, twoByTwoActions m) := neZero_prod_of_forall twoByTwoActions
    obtain ⟨c, hc⟩ := (mulVec_eq_zero_iff_exists_eq_smul hrank hu₂0 hMu₂ u₁).mp hMu₁
    have hc0 := congr_fun hc r₀
    simp [u₁, u₂, show r₀ ≠ r₂ by decide, show r₀ ≠ r₃ by decide] at hc0
  have hnot_avail : ¬ IsZDAvailable G 0 ℓ L := by
    rintro ⟨Ec, hconv, -⟩
    have hf := hconv (deltaVec _ r₀) (isProbDist_deltaVec _ r₀) 1
    have heven : Tendsto
        (fun t : ℕ ↦ expectedPayoff G (peeOrbit L (deltaVec _ r₀) (2 * t)) 1) atTop (𝓝 (Ec 1)) :=
      hf.comp (tendsto_atTop_mono (fun t : ℕ ↦ by dsimp; omega) tendsto_id)
    have hodd : Tendsto
        (fun t : ℕ ↦ expectedPayoff G (peeOrbit L (deltaVec _ r₀) (2 * t + 1)) 1)
        atTop (𝓝 (Ec 1)) :=
      hf.comp (tendsto_atTop_mono (fun t : ℕ ↦ by dsimp; omega) tendsto_id)
    rw [show (fun t : ℕ ↦ expectedPayoff G (peeOrbit L (deltaVec _ r₀) (2 * t)) 1) =
        fun _ ↦ (-1 : ℝ) from funext fun t ↦ by
      rw [expectedPayoff_apply, (horbit0 t).1, dotProduct_deltaVec]; exact hpay1 0] at heven
    rw [show (fun t : ℕ ↦ expectedPayoff G (peeOrbit L (deltaVec _ r₀) (2 * t + 1)) 1) =
        fun _ ↦ (1 : ℝ) from funext fun t ↦ by
      rw [expectedPayoff_apply, (horbit0 t).2, dotProduct_deltaVec]; exact hpay1 2] at hodd
    linarith [tendsto_nhds_unique heven tendsto_const_nhds,
      tendsto_nhds_unique hodd tendsto_const_nhds]
  exact ⟨fun _ ↦ one_ne_zero, rfl, rfl, rfl, rfl, hperm, hL0, hzd_strat, hcol, hnot_pow,
    hnot_rank, hnot_lim, hnot_avail⟩

/-- Intended-domain Prisoner's Dilemma equalizer witness: in the repeated Prisoner's Dilemma with
payoffs $(R, S, T, P) = (3, 0, 5, 1)$, player $1$'s `zdDesignRow` with $\ell_0(E c_1, E c_2, 1) =
E c_2 - 2$ and $\mu_0 = -1/5$ yields the strictly interior strategy $p = (4/5, 2/5, 2/5, 1/5)$,
which is permissible, satisfies `IsZDStrategy`, and is unconditionally available (`IsZDAvailable`)
against *every* strictly interior memory-one strategy $q \in (0, 1)^4$ of player $2$. -/
theorem prisonersDilemma_equalizer_available (q : Fin 4 → ℝ) (hq : ∀ u, q u ∈ Set.Ioo 0 1) :
    let G : FiniteGame 2 twoByTwoActions :=
      { payoff := fun i s ↦ match i with
          | 0 => (![3, 0, 5, 1] : Fin 4 → ℝ)
              (twoByTwoProfileFinEquiv (Matrix.lexMultiIndexEquiv twoByTwoActions s))
          | 1 => (![3, 5, 0, 1] : Fin 4 → ℝ)
              (twoByTwoProfileFinEquiv (Matrix.lexMultiIndexEquiv twoByTwoActions s)) }
    let ℓ : Fin (twoByTwoActions 0 - 1) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      fun _ ↦ mkPayoffLinear ![0, 1] (-2)
    let μParam : Fin (twoByTwoActions 0 - 1) → ℝ := fun _ ↦ -1 / 5
    let p : Fin 4 → ℝ := ![4 / 5, 2 / 5, 2 / 5, 1 / 5]
    let L := twoByTwoStrategy p q
    IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) ∧
    L 0 = completeStrategyMatrix (zdDesignRow G 0 ℓ μParam) ∧
    IsZDStrategy G 0 (L 0) ∧ (peeMatrix L).IsPrimitive ∧ IsZDAvailable G 0 ℓ L := by
  intro G ℓ μParam p L
  let j₀ : Fin (twoByTwoActions 0 - 1) := ⟨0, by decide⟩
  have hpay1 : ∀ u : Fin 4,
      G.payoffRowVec 1 (twoByTwoProfileFinEquiv.symm u) = (![3, 5, 0, 1] : Fin 4 → ℝ) u := by
    intro u; rw [G.payoffRowVec_apply]; simp [G]
  have hzd : ∀ c : Fin (∏ m, twoByTwoActions m),
      zdDesignRow G 0 ℓ μParam j₀ c = p (twoByTwoProfileFinEquiv c) := fun c ↦ by
    obtain ⟨u, rfl⟩ := twoByTwoProfileFinEquiv.symm.surjective c
    rw [zdDesignRow_eq_zdSingleRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      evalPayoffLinear_apply, show Fin.castLT j₀ _ = (0 : Fin 2) from rfl,
      strategyExtractVec_twoByTwo_zero_zero u, Equiv.apply_symm_apply]
    simp only [ℓ, μParam, mkPayoffLinear_snoc, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, one_mul, zero_add, mul_one, hpay1 u]
    fin_cases u <;> norm_num [p]
  have hL0 : L 0 = completeStrategyMatrix (zdDesignRow G 0 ℓ μParam) := by
    ext a c; fin_cases a
    · exact (twoByTwoStrategy_zero_row0 p q c).trans ((hzd c).symm.trans
        (completeStrategyMatrix_apply_lt (zdDesignRow G 0 ℓ μParam) j₀ c).symm)
    · change twoByTwoStrategy p q 0 1 c =
        completeStrategyMatrix (zdDesignRow G 0 ℓ μParam) ⟨2 - 1, by decide⟩ c
      rw [twoByTwoStrategy_zero_row1 p q c, completeStrategyMatrix_apply_last,
        show (∑ j : Fin (twoByTwoActions 0 - 1), zdDesignRow G 0 ℓ μParam j c) =
          zdDesignRow G 0 ℓ μParam j₀ c from Fin.sum_univ_one _, hzd c]
  have hcol : ∀ τ, IsColRandomMatrix (L τ) := isColRandomMatrix_twoByTwoStrategy_iff.mpr
    ⟨fun u ↦ by fin_cases u <;> simp [p] <;> norm_num, fun u ↦ ⟨(hq u).1.le, (hq u).2.le⟩⟩
  have hperm : IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) :=
    isColRandomMatrix_completeStrategyMatrix_iff.mp (hL0 ▸ hcol 0)
  have hzd_strat : IsZDStrategy G 0 (L 0) := by
    refine isZDStrategy_of_zdSingleRow (j := 0) (ℓ₀ := ℓ j₀) (μ₀ := -1 / 5) ?_ (by norm_num) ?_
    · ext c; rw [hL0]; exact completeStrategyMatrix_apply_lt (zdDesignRow G 0 ℓ μParam) j₀ c
    · intro h0; have hval := congr_fun h0 (twoByTwoProfileFinEquiv.symm 0)
      simp [ℓ, Fin.sum_univ_two, hpay1 0] at hval; norm_num at hval
  have hpos : ∀ τ a c, 0 < L τ a c := fun τ a c ↦ by
    obtain ⟨u, rfl⟩ := twoByTwoProfileFinEquiv.symm.surjective c
    fin_cases τ <;> fin_cases a
    · change 0 < p (twoByTwoProfileFinEquiv (twoByTwoProfileFinEquiv.symm u))
      rw [Equiv.apply_symm_apply]; fin_cases u <;> norm_num [p]
    · change 0 < 1 - p (twoByTwoProfileFinEquiv (twoByTwoProfileFinEquiv.symm u))
      rw [Equiv.apply_symm_apply]; fin_cases u <;> norm_num [p]
    · change 0 < q (twoByTwoProfileFinEquiv (twoByTwoProfileFinEquiv.symm u))
      rw [Equiv.apply_symm_apply]; exact (hq u).1
    · change 0 < 1 - q (twoByTwoProfileFinEquiv (twoByTwoProfileFinEquiv.symm u))
      rw [Equiv.apply_symm_apply]; linarith [(hq u).2]
  have hprim : (peeMatrix L).IsPrimitive := isPrimitive_peeMatrix_of_pos hpos
  exact ⟨hperm, hL0, hzd_strat, hprim,
    isZDAvailable_completeStrategyMatrix_of_isPrimitive G hcol hprim hL0 (fun _ ↦ by norm_num)⟩

end Papers.arxiv_2311_07124
