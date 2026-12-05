module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Linear Eulerian Extensions of Inhomogenous Random Graphs", arXiv:2305.07137,
   https://arxiv.org/abs/2305.07137 (2023-05-11). Original paper copyright (c) 2023
   Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Inhomogeneous Edge Densities and Multiplicative Chernoff Bounds (`arxiv-2305.07137`)

Foundational definitions, combinatorial density identities, deterministic probability-`1` core
subgraphs, and multiplicative Chernoff concentration bounds for Section 2 of Ghurumuruhan Ganesan,
*Linear Eulerian Extensions of Inhomogenous Random Graphs* (`arXiv:2305.07137v1`,
`main.tex`), formalized in Lean with standard axioms.

1. **Inhomogeneous vertex-degree probabilities and edge density**:
   `Papers.arxiv_2305_07137.inhomogeneousAvgProb`, `Papers.arxiv_2305_07137.alphaLow`,
   `Papers.arxiv_2305_07137.alphaUp`, and `Papers.arxiv_2305_07137.alphaEdge`, together with
   off-diagonal double counting
   (`Papers.arxiv_2305_07137.sum_sum_erase_eq_two_mul_sum_nonDiagSym2Finset`), the
   degree-density identity (`Papers.arxiv_2305_07137.sum_inhomogeneousAvgProb_eq_mul_alphaEdge`),
   the sandwich bounds `alphaLow p ≤ alphaEdge p ≤ alphaUp p`, the permissible density inequality
   `Papers.arxiv_2305_07137.le_one_sub_sqrt_half_sub_of_le_half_sub`, the minimum vertex-order
   bound `65 ≤ n` under Condition `(2.2)`
   (`Papers.arxiv_2305_07137.sixty_five_le_of_alpha_cond`), and the deterministic probability-`1`
   core graph `Papers.arxiv_2305_07137.supportOneGraph`.
2. **Multiplicative Chernoff bounds and Equation `(2.6)` analysis**:
   concrete counterexamples on `Fin m → ℕ` for every odd `m` (and specialized at `m = 3`) showing
   that the unprefixed two-sided bound in Equation `(2.6)` omits the leading factor of `2` from
   Corollary A.1.14 of Alon and Spencer (2008), paired with the sharp one-sided bounds
   `Papers.arxiv_2305_07137.iIndepFun_measureReal_sum_sub_ge_le_exp_div_four` and
   `Papers.arxiv_2305_07137.iIndepFun_measureReal_sum_sub_le_neg_le_exp_div_four`
   (`≤ exp(-(ε²/4) μ_s)`) and the sharp two-sided bound
   `Papers.arxiv_2305_07137.iIndepFun_measureReal_abs_sum_sub_ge_le_two_mul_exp_div_four`
   (`≤ 2 * exp(-(ε²/4) μ_s)`). See `Papers/arxiv_2305_07137/README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2305_07137.inhomogeneousAvgProb`,
  `Papers.arxiv_2305_07137.inhomogeneousAvgProb_def`,
  `Papers.arxiv_2305_07137.mul_inhomogeneousAvgProb`,
  `Papers.arxiv_2305_07137.inhomogeneousAvgProb_nonneg`,
  `Papers.arxiv_2305_07137.inhomogeneousAvgProb_le_one`.
- `Papers.arxiv_2305_07137.alphaLow`, `Papers.arxiv_2305_07137.alphaLow_def`,
  `Papers.arxiv_2305_07137.alphaLow_le`, `Papers.arxiv_2305_07137.le_alphaLow_iff`,
  `Papers.arxiv_2305_07137.alphaLow_nonneg`, `Papers.arxiv_2305_07137.alphaLow_le_one`.
- `Papers.arxiv_2305_07137.alphaUp`, `Papers.arxiv_2305_07137.alphaUp_def`,
  `Papers.arxiv_2305_07137.le_alphaUp`, `Papers.arxiv_2305_07137.alphaUp_le_iff`,
  `Papers.arxiv_2305_07137.alphaLow_le_alphaUp`, `Papers.arxiv_2305_07137.alphaUp_nonneg`,
  `Papers.arxiv_2305_07137.alphaUp_le_one`.
- `Papers.arxiv_2305_07137.alphaEdge`, `Papers.arxiv_2305_07137.alphaEdge_def`,
  `Papers.arxiv_2305_07137.choose_two_mul_alphaEdge`,
  `Papers.arxiv_2305_07137.alphaEdge_nonneg`, `Papers.arxiv_2305_07137.alphaEdge_le_one`.
- `Papers.arxiv_2305_07137.sum_sum_erase_eq_two_mul_sum_nonDiagSym2Finset`,
  `Papers.arxiv_2305_07137.sum_inhomogeneousAvgProb_eq_mul_alphaEdge`,
  `Papers.arxiv_2305_07137.alphaLow_le_alphaEdge`,
  `Papers.arxiv_2305_07137.alphaEdge_le_alphaUp`,
  `Papers.arxiv_2305_07137.le_one_sub_sqrt_half_sub_of_le_half_sub`,
  `Papers.arxiv_2305_07137.sixty_five_le_of_alpha_cond`.
- `Papers.arxiv_2305_07137.supportOneGraph`, `Papers.arxiv_2305_07137.supportOneGraph_adj`,
  `Papers.arxiv_2305_07137.inhomogeneousWeight_supportOneGraph_pos`,
  `Papers.arxiv_2305_07137.ncard_neighborSet_supportOneGraph_le`,
  `Papers.arxiv_2305_07137.ncard_edgeSet_supportOneGraph_le`.
- `Papers.arxiv_2305_07137.not_twoSided_bernoulli_chernoff_without_two_of_odd`,
  `Papers.arxiv_2305_07137.not_twoSided_bernoulli_chernoff_without_two_fin_three`,
  `Papers.arxiv_2305_07137.iIndepFun_measureReal_sum_sub_ge_le_exp_div_four`,
  `Papers.arxiv_2305_07137.iIndepFun_measureReal_sum_sub_le_neg_le_exp_div_four`,
  `Papers.arxiv_2305_07137.iIndepFun_measureReal_abs_sum_sub_ge_le_two_mul_exp_div_four`.

## Source correspondence

`main.tex`, Section 2:
- Lines 318–319 (average edge probabilities `\alpha_{low}(n)`, `\alpha_{up}(n)`, and edge density
  `\alpha_e(n)`): `Papers.arxiv_2305_07137.inhomogeneousAvgProb`,
  `Papers.arxiv_2305_07137.alphaLow`, `Papers.arxiv_2305_07137.alphaUp`,
  `Papers.arxiv_2305_07137.alphaEdge`.
- Condition `(2.2)` (lines 321–324) and discussion on lines 331–332:
  `Papers.arxiv_2305_07137.sum_sum_erase_eq_two_mul_sum_nonDiagSym2Finset`,
  `Papers.arxiv_2305_07137.sum_inhomogeneousAvgProb_eq_mul_alphaEdge`,
  `Papers.arxiv_2305_07137.alphaLow_le_alphaEdge`,
  `Papers.arxiv_2305_07137.alphaEdge_le_alphaUp`,
  `Papers.arxiv_2305_07137.le_one_sub_sqrt_half_sub_of_le_half_sub`,
  `Papers.arxiv_2305_07137.sixty_five_le_of_alpha_cond`,
  `Papers.arxiv_2305_07137.supportOneGraph`,
  `Papers.arxiv_2305_07137.inhomogeneousWeight_supportOneGraph_pos`,
  `Papers.arxiv_2305_07137.ncard_neighborSet_supportOneGraph_le`,
  `Papers.arxiv_2305_07137.ncard_edgeSet_supportOneGraph_le`.
- Equation `(2.6)` (lines 369–373):
  `Papers.arxiv_2305_07137.not_twoSided_bernoulli_chernoff_without_two_of_odd`,
  `Papers.arxiv_2305_07137.not_twoSided_bernoulli_chernoff_without_two_fin_three`,
  `Papers.arxiv_2305_07137.iIndepFun_measureReal_sum_sub_ge_le_exp_div_four`,
  `Papers.arxiv_2305_07137.iIndepFun_measureReal_sum_sub_le_neg_le_exp_div_four`,
  `Papers.arxiv_2305_07137.iIndepFun_measureReal_abs_sum_sub_ge_le_two_mul_exp_div_four`.
-/

public section

namespace Papers.arxiv_2305_07137

open SimpleGraph MeasureTheory ProbabilityTheory Real Set unitInterval
open scoped Finset ProbabilityTheory

/-! ### 1. Inhomogeneous vertex-degree probabilities, edge density, and core graph -/

section AverageProbabilities

/-- The average edge probability incident to vertex `u : Fin n` under an inhomogeneous
edge-probability assignment `p : Sym2 (Fin n) → unitInterval`, defined as
`((n : ℝ) - 1)⁻¹ * ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ)`. -/
noncomputable def inhomogeneousAvgProb {n : ℕ} (p : Sym2 (Fin n) → unitInterval) (u : Fin n) :
    ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ)

/-- Definitional unfolding of `inhomogeneousAvgProb`. -/
theorem inhomogeneousAvgProb_def {n : ℕ} (p : Sym2 (Fin n) → unitInterval) (u : Fin n) :
    inhomogeneousAvgProb p u =
      ((n : ℝ) - 1)⁻¹ * ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ) := by
  rfl

/-- Clearing the denominator `(n : ℝ) - 1` of `inhomogeneousAvgProb p u` for `2 ≤ n`. -/
theorem mul_inhomogeneousAvgProb {n : ℕ} (hn : 2 ≤ n) (p : Sym2 (Fin n) → unitInterval)
    (u : Fin n) :
    ((n : ℝ) - 1) * inhomogeneousAvgProb p u = ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [inhomogeneousAvgProb_def, mul_inv_cancel_left₀ hne]

/-- For `2 ≤ n`, `inhomogeneousAvgProb p u` is nonnegative. -/
theorem inhomogeneousAvgProb_nonneg {n : ℕ} (hn : 2 ≤ n) (p : Sym2 (Fin n) → unitInterval)
    (u : Fin n) :
    0 ≤ inhomogeneousAvgProb p u := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [inhomogeneousAvgProb_def]
  exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun v _ ↦ (p s(u, v)).2.1)

/-- For `2 ≤ n`, `inhomogeneousAvgProb p u` is at most `1`. -/
theorem inhomogeneousAvgProb_le_one {n : ℕ} (hn : 2 ≤ n) (p : Sym2 (Fin n) → unitInterval)
    (u : Fin n) :
    inhomogeneousAvgProb p u ≤ 1 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) - 1 := by linarith
  have hsum : (∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ)) ≤ (n : ℝ) - 1 := by
    calc
      (∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ))
        ≤ ∑ _v ∈ Finset.univ.erase u, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ (p s(u, v)).2.2
      _ = ((Finset.univ.erase u).card : ℝ) := by simp
      _ = (n : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega), Nat.cast_one]
  rw [inhomogeneousAvgProb_def]
  calc
    ((n : ℝ) - 1)⁻¹ * ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ)
      ≤ ((n : ℝ) - 1)⁻¹ * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Minimum vertex-average edge probability across `Fin n`, defaulting to `0` when `n = 0`. -/
noncomputable def alphaLow {n : ℕ} (p : Sym2 (Fin n) → unitInterval) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.inf' h (inhomogeneousAvgProb p)
  else 0

/-- Definitional unfolding of `alphaLow`. -/
theorem alphaLow_def {n : ℕ} (p : Sym2 (Fin n) → unitInterval) :
    alphaLow p =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.inf' h (inhomogeneousAvgProb p)
      else 0 := by
  rfl

/-- `alphaLow p` is at most `inhomogeneousAvgProb p u` for every vertex `u : Fin n`. -/
theorem alphaLow_le {n : ℕ} (p : Sym2 (Fin n) → unitInterval) (u : Fin n) :
    alphaLow p ≤ inhomogeneousAvgProb p u := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨u, Finset.mem_univ u⟩
  rw [alphaLow_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le _ (Finset.mem_univ u)

/-- For `n ≠ 0`, `c ≤ alphaLow p` holds iff `c ≤ inhomogeneousAvgProb p u` for all `u : Fin n`. -/
@[simp, grind =]
theorem le_alphaLow_iff {n : ℕ} [NeZero n] {p : Sym2 (Fin n) → unitInterval} {c : ℝ} :
    c ≤ alphaLow p ↔ ∀ u : Fin n, c ≤ inhomogeneousAvgProb p u := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  rw [alphaLow_def, dite_eq_left_of_eq_true (eq_true hne), Finset.le_inf'_iff]
  exact ⟨fun h u ↦ h u (Finset.mem_univ u), fun h u _ ↦ h u⟩

/-- For `2 ≤ n`, `alphaLow p` is nonnegative. -/
theorem alphaLow_nonneg {n : ℕ} (hn : 2 ≤ n) (p : Sym2 (Fin n) → unitInterval) :
    0 ≤ alphaLow p := by
  have : NeZero n := ⟨by omega⟩
  exact le_alphaLow_iff.mpr fun u ↦ inhomogeneousAvgProb_nonneg hn p u

/-- For `2 ≤ n`, `alphaLow p` is at most `1`. -/
theorem alphaLow_le_one {n : ℕ} (hn : 2 ≤ n) (p : Sym2 (Fin n) → unitInterval) :
    alphaLow p ≤ 1 :=
  (alphaLow_le p ⟨0, by omega⟩).trans (inhomogeneousAvgProb_le_one hn p ⟨0, by omega⟩)

/-- Maximum vertex-average edge probability across `Fin n`, defaulting to `0` when `n = 0`. -/
noncomputable def alphaUp {n : ℕ} (p : Sym2 (Fin n) → unitInterval) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (inhomogeneousAvgProb p)
  else 0

/-- Definitional unfolding of `alphaUp`. -/
theorem alphaUp_def {n : ℕ} (p : Sym2 (Fin n) → unitInterval) :
    alphaUp p =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h (inhomogeneousAvgProb p)
      else 0 := by
  rfl

/-- `inhomogeneousAvgProb p u` is at most `alphaUp p` for every vertex `u : Fin n`. -/
theorem le_alphaUp {n : ℕ} (p : Sym2 (Fin n) → unitInterval) (u : Fin n) :
    inhomogeneousAvgProb p u ≤ alphaUp p := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨u, Finset.mem_univ u⟩
  rw [alphaUp_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' _ (Finset.mem_univ u)

/-- For `n ≠ 0`, `alphaUp p ≤ c` holds iff `inhomogeneousAvgProb p u ≤ c` for all `u : Fin n`. -/
@[simp, grind =]
theorem alphaUp_le_iff {n : ℕ} [NeZero n] {p : Sym2 (Fin n) → unitInterval} {c : ℝ} :
    alphaUp p ≤ c ↔ ∀ u : Fin n, inhomogeneousAvgProb p u ≤ c := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  rw [alphaUp_def, dite_eq_left_of_eq_true (eq_true hne), Finset.sup'_le_iff]
  exact ⟨fun h u ↦ h u (Finset.mem_univ u), fun h u _ ↦ h u⟩

/-- For `1 ≤ n`, `alphaLow p ≤ alphaUp p`. -/
theorem alphaLow_le_alphaUp {n : ℕ} (hn : 1 ≤ n) (p : Sym2 (Fin n) → unitInterval) :
    alphaLow p ≤ alphaUp p :=
  (alphaLow_le p ⟨0, hn⟩).trans (le_alphaUp p ⟨0, hn⟩)

/-- For `2 ≤ n`, `alphaUp p` is nonnegative. -/
theorem alphaUp_nonneg {n : ℕ} (hn : 2 ≤ n) (p : Sym2 (Fin n) → unitInterval) :
    0 ≤ alphaUp p :=
  (inhomogeneousAvgProb_nonneg hn p ⟨0, by omega⟩).trans (le_alphaUp p ⟨0, by omega⟩)

/-- For `2 ≤ n`, `alphaUp p` is at most `1`. -/
theorem alphaUp_le_one {n : ℕ} (hn : 2 ≤ n) (p : Sym2 (Fin n) → unitInterval) :
    alphaUp p ≤ 1 := by
  have : NeZero n := ⟨by omega⟩
  exact alphaUp_le_iff.mpr fun u ↦ inhomogeneousAvgProb_le_one hn p u

/-- Average edge density across all `n.choose 2` off-diagonal unordered vertex pairs in `Fin n`. -/
noncomputable def alphaEdge {n : ℕ} (p : Sym2 (Fin n) → unitInterval) : ℝ :=
  (n.choose 2 : ℝ)⁻¹ * ∑ e ∈ nonDiagSym2Finset (Fin n), (p e : ℝ)

/-- Definitional unfolding of `alphaEdge`. -/
theorem alphaEdge_def {n : ℕ} (p : Sym2 (Fin n) → unitInterval) :
    alphaEdge p = (n.choose 2 : ℝ)⁻¹ * ∑ e ∈ nonDiagSym2Finset (Fin n), (p e : ℝ) := by
  rfl

/-- Clearing the denominator `n.choose 2` of `alphaEdge p` for `2 ≤ n`. -/
theorem choose_two_mul_alphaEdge {n : ℕ} (hn : 2 ≤ n) (p : Sym2 (Fin n) → unitInterval) :
    (n.choose 2 : ℝ) * alphaEdge p = ∑ e ∈ nonDiagSym2Finset (Fin n), (p e : ℝ) := by
  have hpos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [alphaEdge_def, mul_inv_cancel_left₀ hpos.ne']

/-- The average edge density `alphaEdge p` is nonnegative for all `n : ℕ`. -/
theorem alphaEdge_nonneg {n : ℕ} (p : Sym2 (Fin n) → unitInterval) :
    0 ≤ alphaEdge p := by
  rw [alphaEdge_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun e _ ↦ (p e).2.1)

/-- For `2 ≤ n`, `alphaEdge p` is at most `1`. -/
theorem alphaEdge_le_one {n : ℕ} (hn : 2 ≤ n) (p : Sym2 (Fin n) → unitInterval) :
    alphaEdge p ≤ 1 := by
  have hpos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hsum : (∑ e ∈ nonDiagSym2Finset (Fin n), (p e : ℝ)) ≤ (n.choose 2 : ℝ) := by
    calc
      (∑ e ∈ nonDiagSym2Finset (Fin n), (p e : ℝ))
        ≤ ∑ _e ∈ nonDiagSym2Finset (Fin n), (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ (p e).2.2
      _ = ((nonDiagSym2Finset (Fin n)).card : ℝ) := by simp
      _ = (n.choose 2 : ℝ) := by rw [card_nonDiagSym2Finset, Fintype.card_fin]
  rw [alphaEdge_def]
  calc
    (n.choose 2 : ℝ)⁻¹ * ∑ e ∈ nonDiagSym2Finset (Fin n), (p e : ℝ)
      ≤ (n.choose 2 : ℝ)⁻¹ * (n.choose 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

end AverageProbabilities

/-! ### 2. Handshaking double counting, sandwich inequalities, and Condition `(2.2)` -/

section HandshakingAndDensityBounds

/-- Off-diagonal double-counting identity: summing a symmetric function `f : Sym2 V → ℝ` over all
ordered pairs `(u, v)` with `v ≠ u` equals twice its sum over `nonDiagSym2Finset V`. -/
theorem sum_sum_erase_eq_two_mul_sum_nonDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (f : Sym2 V → ℝ) :
    (∑ u : V, ∑ v ∈ Finset.univ.erase u, f s(u, v)) =
      2 * ∑ e ∈ nonDiagSym2Finset V, f e := by
  have hrow : ∀ u : V,
      (∑ v ∈ Finset.univ.erase u, f s(u, v)) =
        ∑ e ∈ (nonDiagSym2Finset V).filter (u ∈ ·), f e := fun u ↦ by
    refine Finset.sum_bij (fun v _ ↦ s(u, v)) ?_ ?_ ?_ ?_
    · intro v hv
      have hne : v ≠ u := (Finset.mem_erase.mp hv).1
      exact Finset.mem_filter.mpr
        ⟨mem_nonDiagSym2Finset_iff.mpr (Sym2.mk_isDiag_iff.not.mpr hne.symm),
          Sym2.mem_mk_left u v⟩
    · intro v₁ hv₁ v₂ _ hEq
      have hne₁ : v₁ ≠ u := (Finset.mem_erase.mp hv₁).1
      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hne₁ rfl).elim
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hnd, hue⟩
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (mem_nonDiagSym2Finset_iff.mp hnd)
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩, rfl⟩
      · exact ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩, Sym2.eq_swap⟩
    · intro _ _; rfl
  simp_rw [hrow, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (mem_nonDiagSym2Finset_iff.mp he)
  have hcard : (Finset.univ.filter (fun u : V ↦ u ∈ s(a, b))).card = 2 := by
    have hset : Finset.univ.filter (fun u : V ↦ u ∈ s(a, b)) = ({a, b} : Finset V) := by
      ext u; simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair hab]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_two]

/-- For `2 ≤ n`, the sum of `inhomogeneousAvgProb p u` over `u : Fin n` equals `n * alphaEdge p`. -/
theorem sum_inhomogeneousAvgProb_eq_mul_alphaEdge {n : ℕ} (hn : 2 ≤ n)
    (p : Sym2 (Fin n) → unitInterval) :
    (∑ u : Fin n, inhomogeneousAvgProb p u) = (n : ℝ) * alphaEdge p := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2choose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
  have h2choose_real : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2choose
    simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] using hcast
  apply mul_left_cancel₀ hne
  calc
    ((n : ℝ) - 1) * ∑ u : Fin n, inhomogeneousAvgProb p u
      = ∑ u : Fin n, ((n : ℝ) - 1) * inhomogeneousAvgProb p u := Finset.mul_sum _ _ _
    _ = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ) :=
        Finset.sum_congr rfl fun u _ ↦ mul_inhomogeneousAvgProb hn p u
    _ = 2 * ∑ e ∈ nonDiagSym2Finset (Fin n), (p e : ℝ) :=
        sum_sum_erase_eq_two_mul_sum_nonDiagSym2Finset (fun e ↦ (p e : ℝ))
    _ = 2 * ((n.choose 2 : ℝ) * alphaEdge p) := by rw [choose_two_mul_alphaEdge hn p]
    _ = (2 * (n.choose 2 : ℝ)) * alphaEdge p := (mul_assoc _ _ _).symm
    _ = ((n : ℝ) - 1) * ((n : ℝ) * alphaEdge p) := by rw [h2choose_real]; ring

/-- For `2 ≤ n`, the minimum vertex-average probability `alphaLow p` is at most `alphaEdge p`. -/
theorem alphaLow_le_alphaEdge {n : ℕ} (hn : 2 ≤ n) (p : Sym2 (Fin n) → unitInterval) :
    alphaLow p ≤ alphaEdge p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmul : (n : ℝ) * alphaLow p ≤ (n : ℝ) * alphaEdge p := by
    calc
      (n : ℝ) * alphaLow p
        = ∑ _u : Fin n, alphaLow p := by simp
      _ ≤ ∑ u : Fin n, inhomogeneousAvgProb p u := Finset.sum_le_sum fun u _ ↦ alphaLow_le p u
      _ = (n : ℝ) * alphaEdge p := sum_inhomogeneousAvgProb_eq_mul_alphaEdge hn p
  exact le_of_mul_le_mul_left hmul hn_pos

/-- For `2 ≤ n`, the average edge density `alphaEdge p` is at most `alphaUp p`. -/
theorem alphaEdge_le_alphaUp {n : ℕ} (hn : 2 ≤ n) (p : Sym2 (Fin n) → unitInterval) :
    alphaEdge p ≤ alphaUp p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmul : (n : ℝ) * alphaEdge p ≤ (n : ℝ) * alphaUp p := by
    calc
      (n : ℝ) * alphaEdge p
        = ∑ u : Fin n, inhomogeneousAvgProb p u :=
          (sum_inhomogeneousAvgProb_eq_mul_alphaEdge hn p).symm
      _ ≤ ∑ _u : Fin n, alphaUp p := Finset.sum_le_sum fun u _ ↦ le_alphaUp p u
      _ = (n : ℝ) * alphaUp p := by simp
  exact le_of_mul_le_mul_left hmul hn_pos

/-- Permissible edge-density bound: whenever `0 ≤ x`, `0 ≤ δ`, and `x ≤ 1 / 2 - δ`, one also has
`x ≤ 1 - √(x / 2) - δ`. -/
theorem le_one_sub_sqrt_half_sub_of_le_half_sub {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ)
    (h : x ≤ 1 / 2 - δ) :
    x ≤ 1 - Real.sqrt (x / 2) - δ := by
  have hsq : Real.sqrt (x / 2) ^ 2 = x / 2 := Real.sq_sqrt (div_nonneg hx zero_le_two)
  have hnn : 0 ≤ Real.sqrt (x / 2) := Real.sqrt_nonneg (x / 2)
  have hsqrt_le : Real.sqrt (x / 2) ≤ 1 / 2 := by nlinarith
  linarith

/-- Any inhomogeneous edge-probability assignment `p : Sym2 (Fin n) → unitInterval` on `2 ≤ n`
vertices satisfying Condition `(2.2)` with `0 < β < 1 / 2` and `0 < γ < 1 / 2 - β` necessarily has
at least `65` vertices (`65 ≤ n`). -/
theorem sixty_five_le_of_alpha_cond {n : ℕ} {β γ : ℝ} (hn : 2 ≤ n)
    (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / 2 - β)
    {p : Sym2 (Fin n) → unitInterval}
    (hlow : (n : ℝ) ^ (-β) ≤ alphaLow p)
    (hup : alphaUp p ≤ max (1 / 2) (1 - Real.sqrt (alphaEdge p / 2)) - (n : ℝ) ^ (-γ)) :
    65 ≤ n := by
  by_contra hlt
  have hn64 : (n : ℝ) ≤ 64 := by exact_mod_cast (by omega : n ≤ 64)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h64_half : (64 : ℝ) ^ (1 / 2 : ℝ) = 8 := by
    have h64 : (64 : ℝ) = (8 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h64, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  set x : ℝ := (n : ℝ) ^ (-β)
  set y : ℝ := (n : ℝ) ^ (-γ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hn_pos (-β)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos (-γ)
  have hnb_lt8 : (n : ℝ) ^ β < 8 := by
    calc
      (n : ℝ) ^ β ≤ (64 : ℝ) ^ β := Real.rpow_le_rpow hn_pos.le hn64 hβ_pos.le
      _ < (64 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 64) hβ_lt
      _ = 8 := h64_half
  have hx_gt : 1 / 8 < x := by
    have hnb_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
    have hinv : 8⁻¹ < ((n : ℝ) ^ β)⁻¹ := inv_strictAnti₀ hnb_pos hnb_lt8
    rw [← Real.rpow_neg hn_pos.le] at hinv
    linarith
  have hns_lt8 : (n : ℝ) ^ (β + γ) < 8 := by
    calc
      (n : ℝ) ^ (β + γ) ≤ (64 : ℝ) ^ (β + γ) :=
        Real.rpow_le_rpow hn_pos.le hn64 (add_pos hβ_pos hγ_pos).le
      _ < (64 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 64) (by linarith [hγ_lt])
      _ = 8 := h64_half
  have hxy_gt : 1 / 8 < x * y := by
    have hxy_eq : x * y = ((n : ℝ) ^ (β + γ))⁻¹ := by
      dsimp only [x, y]
      rw [← Real.rpow_add hn_pos, show -β + -γ = -(β + γ) by ring, Real.rpow_neg hn_pos.le]
    have hns_pos : 0 < (n : ℝ) ^ (β + γ) := Real.rpow_pos_of_pos hn_pos (β + γ)
    rw [hxy_eq, one_div]
    exact inv_strictAnti₀ hns_pos hns_lt8
  have hsum_le_max : x + y ≤ max (1 / 2) (1 - Real.sqrt (alphaEdge p / 2)) := by
    have hlu : alphaLow p ≤ alphaUp p := alphaLow_le_alphaUp (by omega) p
    linarith
  have hsq_sum : 1 / 2 < (x + y) ^ 2 := by
    have hdiff : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
    nlinarith
  rcases le_max_iff.mp hsum_le_max with hhalf | hrad
  · nlinarith
  · have hx_le_edge : x ≤ alphaEdge p := hlow.trans (alphaLow_le_alphaEdge hn p)
    have hsqrt_mono : Real.sqrt (x / 2) ≤ Real.sqrt (alphaEdge p / 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have htot_le : x + Real.sqrt (x / 2) + y ≤ 1 := by linarith
    have hsq_x : Real.sqrt (x / 2) ^ 2 = x / 2 := Real.sq_sqrt (div_nonneg hx_pos.le zero_le_two)
    have hsqrt_nn : 0 ≤ Real.sqrt (x / 2) := Real.sqrt_nonneg (x / 2)
    rcases le_or_gt x (1 / 5) with hx_le | hx_gt5
    · have hy_gt : 5 / 8 < y := by nlinarith
      have hsqrt_gt : 1 / 4 < Real.sqrt (x / 2) := by nlinarith
      linarith
    · have hsum_gt : 7 / 10 < x + y := by nlinarith
      have hsqrt_gt : 3 / 10 < Real.sqrt (x / 2) := by nlinarith
      linarith

end HandshakingAndDensityBounds

/-! ### 3. Deterministic probability-`1` core graph `supportOneGraph` -/

section SupportOneGraph

/-- The deterministic simple graph on `V` whose edges are the off-diagonal pairs `s(u, v)` assigned
probability `1` under `p : Sym2 V → unitInterval`. -/
def supportOneGraph {V : Type*} (p : Sym2 V → unitInterval) : SimpleGraph V where
  Adj u v := u ≠ v ∧ p s(u, v) = 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `supportOneGraph p` holds iff `u ≠ v` and `p s(u, v) = 1`. -/
@[simp, grind =]
theorem supportOneGraph_adj {V : Type*} (p : Sym2 V → unitInterval) (u v : V) :
    (supportOneGraph p).Adj u v ↔ u ≠ v ∧ p s(u, v) = 1 := by
  rfl

/-- On any finite vertex type `V`, `supportOneGraph p` has strictly positive weight under
`inhomogeneousWeight p`. -/
theorem inhomogeneousWeight_supportOneGraph_pos {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) :
    0 < inhomogeneousWeight p (supportOneGraph p) := by
  rw [inhomogeneousWeight_pos_iff]
  refine ⟨fun e he ↦ ?_, fun e hnd he ↦ ?_⟩
  · induction e using Sym2.ind with | _ u v =>
    rcases (mem_edgeSet (supportOneGraph p)).mp he with ⟨_, hp1⟩
    simp [hp1]
  · induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
    have hp_ne : p s(u, v) ≠ 1 := fun hp1 ↦ he ((mem_edgeSet (supportOneGraph p)).mpr ⟨huv, hp1⟩)
    exact lt_of_le_of_ne (p s(u, v)).2.2 fun hval ↦ hp_ne (Subtype.ext hval)

/-- For `2 ≤ n`, the degree of every vertex `u : Fin n` in `supportOneGraph p` is at most
`((n : ℝ) - 1) * alphaUp p`. -/
theorem ncard_neighborSet_supportOneGraph_le {n : ℕ} (hn : 2 ≤ n)
    (p : Sym2 (Fin n) → unitInterval) (u : Fin n) :
    (((supportOneGraph p).neighborSet u).ncard : ℝ) ≤ ((n : ℝ) - 1) * alphaUp p := by
  classical
  let S : Finset (Fin n) := (Finset.univ.erase u).filter (fun v ↦ p s(u, v) = 1)
  have hset : (supportOneGraph p).neighborSet u = (S : Set (Fin n)) := by
    ext v
    simp [S, mem_neighborSet, ne_comm]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    (((supportOneGraph p).neighborSet u).ncard : ℝ)
      = (S.card : ℝ) := by rw [hset, Set.ncard_coe_finset]
    _ = ∑ _v ∈ S, (1 : ℝ) := by simp
    _ = ∑ v ∈ S, (p s(u, v) : ℝ) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    _ ≤ ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ ↦
          (p s(u, v)).2.1
    _ = ((n : ℝ) - 1) * inhomogeneousAvgProb p u := (mul_inhomogeneousAvgProb hn p u).symm
    _ ≤ ((n : ℝ) - 1) * alphaUp p := mul_le_mul_of_nonneg_left (le_alphaUp p u) (by linarith)

/-- For `2 ≤ n`, the edge count of `supportOneGraph p` is at most `(n.choose 2 : ℝ) * alphaEdge p`.
-/
theorem ncard_edgeSet_supportOneGraph_le {n : ℕ} (hn : 2 ≤ n)
    (p : Sym2 (Fin n) → unitInterval) :
    ((supportOneGraph p).edgeSet.ncard : ℝ) ≤ (n.choose 2 : ℝ) * alphaEdge p := by
  classical
  let E : Finset (Sym2 (Fin n)) := (nonDiagSym2Finset (Fin n)).filter (fun e ↦ p e = 1)
  have hset : (supportOneGraph p).edgeSet = (E : Set (Sym2 (Fin n))) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp [E, Sym2.mk_isDiag_iff]
  calc
    ((supportOneGraph p).edgeSet.ncard : ℝ)
      = (E.card : ℝ) := by rw [hset, Set.ncard_coe_finset]
    _ = ∑ _e ∈ E, (1 : ℝ) := by simp
    _ = ∑ e ∈ E, (p e : ℝ) :=
        Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
    _ ≤ ∑ e ∈ nonDiagSym2Finset (Fin n), (p e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦ (p e).2.1
    _ = (n.choose 2 : ℝ) * alphaEdge p := (choose_two_mul_alphaEdge hn p).symm

end SupportOneGraph

/-! ### 4. Equation `(2.6)` counterexamples and sharp repaired multiplicative Chernoff bounds -/

section CounterexampleEq26

/-- For every odd `m : ℕ`, `m` mutually independent fair `Bernoulli(1 / 2)` random variables on
`Fin m → ℕ` satisfy all hypotheses of Equation `(2.6)` (`P(X_j = 1) = 1 - P(X_j = 0) > 0`,
`μ_m = E[T_m] = m / 2`, and `0 < ε ≤ 1 / 2` for `ε = min (1 / 2) (1 / m)`), yet
`P(|T_m - μ_m| ≥ ε * μ_m) = 1 > exp(-(ε ^ 2 / 4) * μ_m)`, refuting the two-sided inequality
without the factor of `2`. -/
theorem not_twoSided_bernoulli_chernoff_without_two_of_odd {m : ℕ} (hm : Odd m) :
    let μ : Measure (Fin m → ℕ) :=
      Measure.pi fun _ : Fin m ↦ bernoulliMeasure 1 0 ⟨1 / 2, by norm_num, by norm_num⟩
    let X : Fin m → (Fin m → ℕ) → ℝ := fun j ω ↦ (ω j : ℝ)
    let T : (Fin m → ℕ) → ℝ := fun ω ↦ ∑ j : Fin m, X j ω
    let μ_m : ℝ := ∫ ω, T ω ∂μ
    let ε : ℝ := min (1 / 2) (1 / (m : ℝ))
    IsProbabilityMeasure μ ∧
      iIndepFun X μ ∧
      (∀ j : Fin m,
        μ.real {ω | X j ω = 1} = 1 - μ.real {ω | X j ω = 0} ∧
          0 < μ.real {ω | X j ω = 1}) ∧
      (0 < ε ∧ ε ≤ 1 / 2) ∧
      μ_m = (m : ℝ) / 2 ∧
      μ.real {ω | ε * μ_m ≤ |T ω - μ_m|} = 1 ∧
      Real.exp (-(ε ^ 2 / 4) * μ_m) < 1 ∧
      ¬ (μ.real {ω | ε * μ_m ≤ |T ω - μ_m|} ≤ Real.exp (-(ε ^ 2 / 4) * μ_m)) := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m ↦ bernoulliMeasure 1 0 p₀
  let X : Fin m → (Fin m → ℕ) → ℝ := fun j ω ↦ (ω j : ℝ)
  let T : (Fin m → ℕ) → ℝ := fun ω ↦ ∑ j : Fin m, X j ω
  let μ_m : ℝ := ∫ ω, T ω ∂μ
  let ε : ℝ := min (1 / 2) (1 / (m : ℝ))
  rcases hm with ⟨k, rfl⟩
  have hm_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hindep : iIndepFun X μ := by
    simpa [X, μ, Function.comp_def] using
      (iIndepFun_eval_pi_bernoulliMeasure (Fin (2 * k + 1)) p₀).comp
        (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hmarg : ∀ j : Fin (2 * k + 1),
      μ.real {ω | X j ω = 1} = 1 - μ.real {ω | X j ω = 0} ∧
        0 < μ.real {ω | X j ω = 1} := fun j ↦ by
    have hlaw := hasLaw_eval_pi_bernoulliMeasure (ι := Fin (2 * k + 1)) p₀ j
    have hset1 : ({ω : Fin (2 * k + 1) → ℕ | X j ω = 1} : Set _) = {ω | ω j = 1} := by
      ext ω; simp [X]
    have hset0 : ({ω : Fin (2 * k + 1) → ℕ | X j ω = 0} : Set _) = {ω | ω j = 0} := by
      ext ω; simp [X]
    have h1 : μ.real {ω | X j ω = 1} = 1 / 2 := by
      rw [hset1, measureReal_eq_one_of_hasLaw_bernoulliMeasure hlaw]
    have h0 : μ.real {ω | X j ω = 0} = 1 - 1 / 2 := by
      rw [hset0, measureReal_eq_zero_of_hasLaw_bernoulliMeasure hlaw]
    rw [h1, h0]
    norm_num
  have hε : 0 < ε ∧ ε ≤ 1 / 2 := ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩
  have hmean : μ_m = ((2 * k + 1 : ℕ) : ℝ) / 2 := by
    have hT : T = fun ω : Fin (2 * k + 1) → ℕ ↦ ((∑ j : Fin (2 * k + 1), ω j : ℕ) : ℝ) := by
      ext ω; exact (Nat.cast_sum _ _).symm
    dsimp only [μ_m]
    rw [hT, integral_natCast_sum_pi_bernoulliMeasure (Fin (2 * k + 1)) p₀, Fintype.card_fin]
    change (1 / 2 : ℝ) * ((2 * k + 1 : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) / 2
    ring
  have hprob1 : μ.real {ω | ε * μ_m ≤ |T ω - μ_m|} = 1 := by
    have huniv : ({ω : Fin (2 * k + 1) → ℕ | ε * μ_m ≤ |T ω - μ_m|} : Set _) = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hε_le : ε ≤ 1 / ((2 * k + 1 : ℕ) : ℝ) := min_le_right _ _
      have hprod_le : ε * μ_m ≤ 1 / 2 := by
        rw [hmean]
        calc
          ε * (((2 * k + 1 : ℕ) : ℝ) / 2)
            ≤ (1 / ((2 * k + 1 : ℕ) : ℝ)) * (((2 * k + 1 : ℕ) : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hε_le (by positivity)
          _ = 1 / 2 := by field_simp [hm_pos.ne']
      let N : ℕ := ∑ j : Fin (2 * k + 1), ω j
      have hTω : T ω = (N : ℝ) := (Nat.cast_sum _ _).symm
      have hm_cast : (((2 * k + 1 : ℕ) : ℝ) / 2) = (k : ℝ) + 1 / 2 := by push_cast; ring
      have habs_ge : 1 / 2 ≤ |T ω - μ_m| := by
        rw [hTω, hmean, hm_cast]
        rcases le_or_gt N k with hNk | hNk
        · have hNr : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
          exact le_abs.mpr (Or.inr (by linarith))
        · have hNr : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ N)
          exact le_abs.mpr (Or.inl (by linarith))
      exact hprod_le.trans habs_ge
    rw [huniv, probReal_univ]
  have hexp_lt : Real.exp (-(ε ^ 2 / 4) * μ_m) < 1 := by
    have hμ_pos : 0 < μ_m := by rw [hmean]; positivity
    have hpos : 0 < (ε ^ 2 / 4) * μ_m := by have := hε.1; positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  exact ⟨inferInstance, hindep, hmarg, hε, hmean, hprob1, hexp_lt, by linarith⟩

/-- Concrete three-variable specialization (`m = 3`, `μ_3 = 3 / 2`, `ε = 1 / 3`) on `Fin 3 → ℕ`
refuting the unprefixed two-sided bound in Equation `(2.6)`:
`P(|T_3 - μ_3| ≥ ε * μ_3) = 1 > exp(-1 / 24) = exp(-(ε ^ 2 / 4) * μ_3)`. -/
theorem not_twoSided_bernoulli_chernoff_without_two_fin_three :
    let μ : Measure (Fin 3 → ℕ) :=
      Measure.pi fun _ : Fin 3 ↦ bernoulliMeasure 1 0 ⟨1 / 2, by norm_num, by norm_num⟩
    let X : Fin 3 → (Fin 3 → ℕ) → ℝ := fun j ω ↦ (ω j : ℝ)
    let T : (Fin 3 → ℕ) → ℝ := fun ω ↦ ∑ j : Fin 3, X j ω
    let μ_3 : ℝ := ∫ ω, T ω ∂μ
    let ε : ℝ := min (1 / 2) (1 / (3 : ℝ))
    IsProbabilityMeasure μ ∧
      iIndepFun X μ ∧
      (∀ j : Fin 3,
        μ.real {ω | X j ω = 1} = 1 - μ.real {ω | X j ω = 0} ∧
          0 < μ.real {ω | X j ω = 1}) ∧
      ε = 1 / 3 ∧
      μ_3 = 3 / 2 ∧
      μ.real {ω | ε * μ_3 ≤ |T ω - μ_3|} = 1 ∧
      Real.exp (-(ε ^ 2 / 4) * μ_3) = Real.exp (-1 / 24) ∧
      ¬ (μ.real {ω | ε * μ_3 ≤ |T ω - μ_3|} ≤ Real.exp (-(ε ^ 2 / 4) * μ_3)) := by
  obtain ⟨hprob, hind, hmarg, _, hmean, hprob1, _, hnot⟩ :=
    not_twoSided_bernoulli_chernoff_without_two_of_odd (m := 3) ⟨1, rfl⟩
  have hε : min (1 / 2 : ℝ) (1 / (3 : ℝ)) = 1 / 3 := by norm_num
  have h3 : ((3 : ℕ) : ℝ) / 2 = 3 / 2 := by norm_num
  have hmean' := hmean.trans h3
  refine ⟨hprob, hind, hmarg, hε, hmean', hprob1, ?_, hnot⟩
  rw [hmean', hε]
  norm_num

end CounterexampleEq26

section MultiplicativeChernoffBounds

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- **Sharp one-sided upper multiplicative Chernoff bound (`-(ε ^ 2 / 4) * μ_s` rate)**: for
mutually independent `[0, 1]`-valued random variables `(X j)_{j ∈ s}` and every `0 < ε ≤ 1 / 2`,
`μ.real {ω | ε * μ_s ≤ (∑ j ∈ s, X j ω) - μ_s} ≤ exp (-(ε ^ 2 / 4) * μ_s)` where
`μ_s = ∑ j ∈ s, μ[X j]`. -/
theorem iIndepFun_measureReal_sum_sub_ge_le_exp_div_four (h_indep : iIndepFun X μ)
    {s : Finset ι} {ε : ℝ} (hX : ∀ j ∈ s, AEMeasurable (X j) μ)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc (0 : ℝ) 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    μ.real {ω | ε * (∑ j ∈ s, μ[X j]) ≤ (∑ j ∈ s, X j ω) - ∑ j ∈ s, μ[X j]} ≤
      Real.exp (-(ε ^ 2 / 4) * ∑ j ∈ s, μ[X j]) := by
  set μ_s : ℝ := ∑ j ∈ s, μ[X j]
  have hset : ({ω | ε * μ_s ≤ (∑ j ∈ s, X j ω) - μ_s} : Set Ω) =
      {ω | (1 + ε) * μ_s ≤ ∑ j ∈ s, X j ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 hε0.le).trans ?_
  have hμs : 0 ≤ μ_s :=
    Finset.sum_nonneg fun j hj ↦ integral_nonneg_of_ae ((h01 j hj).mono fun _ hω ↦ hω.1)
  have hdiv : (ε ^ 2 / 4) * μ_s ≤ μ_s * ε ^ 2 / (2 + 2 * ε / 3) := by
    rw [show (ε ^ 2 / 4) * μ_s = μ_s * ε ^ 2 / 4 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  have halg : -(μ_s * ε ^ 2 / (2 + 2 * ε / 3)) = -μ_s * ε ^ 2 / (2 + 2 * ε / 3) := by ring
  linarith

/-- **Sharp one-sided lower multiplicative Chernoff bound (`-(ε ^ 2 / 4) * μ_s` rate)**: for
mutually independent `[0, 1]`-valued random variables `(X j)_{j ∈ s}` and every `0 < ε ≤ 1 / 2`,
`μ.real {ω | (∑ j ∈ s, X j ω) - μ_s ≤ -(ε * μ_s)} ≤ exp (-(ε ^ 2 / 4) * μ_s)` where
`μ_s = ∑ j ∈ s, μ[X j]`. -/
theorem iIndepFun_measureReal_sum_sub_le_neg_le_exp_div_four (h_indep : iIndepFun X μ)
    {s : Finset ι} {ε : ℝ} (hX : ∀ j ∈ s, AEMeasurable (X j) μ)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc (0 : ℝ) 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    μ.real {ω | (∑ j ∈ s, X j ω) - ∑ j ∈ s, μ[X j] ≤ -(ε * ∑ j ∈ s, μ[X j])} ≤
      Real.exp (-(ε ^ 2 / 4) * ∑ j ∈ s, μ[X j]) := by
  set μ_s : ℝ := ∑ j ∈ s, μ[X j]
  have hset : ({ω | (∑ j ∈ s, X j ω) - μ_s ≤ -(ε * μ_s)} : Set Ω) =
      {ω | ∑ j ∈ s, X j ω ≤ (1 - ε) * μ_s} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  have hε_lt1 : ε < 1 := by linarith
  refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp_bennettRate hX h01 hε0.le hε_lt1).trans ?_
  have hμs : 0 ≤ μ_s :=
    Finset.sum_nonneg fun j hj ↦ integral_nonneg_of_ae ((h01 j hj).mono fun _ hω ↦ hω.1)
  have hrate : ε ^ 2 / 4 ≤ bennettRate (-ε) := by
    have hlt := sq_div_two_lt_bennettRate_neg hε0 hε_lt1
    have hq : ε ^ 2 / 4 ≤ ε ^ 2 / 2 := by nlinarith
    exact hq.trans hlt.le
  have hmul := mul_le_mul_of_nonneg_right hrate hμs
  refine Real.exp_le_exp.mpr ?_
  linarith

/-- **Repaired two-sided multiplicative Chernoff bound** (Alon and Spencer 2008, Corollary A.1.14,
p. 312): for mutually independent `[0, 1]`-valued random variables `(X j)_{j ∈ s}` and every
`0 < ε ≤ 1 / 2`,
`μ.real {ω | ε * μ_s ≤ |(∑ j ∈ s, X j ω) - μ_s|} ≤ 2 * exp (-(ε ^ 2 / 4) * μ_s)` where
`μ_s = ∑ j ∈ s, μ[X j]`. -/
theorem iIndepFun_measureReal_abs_sum_sub_ge_le_two_mul_exp_div_four (h_indep : iIndepFun X μ)
    {s : Finset ι} {ε : ℝ} (hX : ∀ j ∈ s, AEMeasurable (X j) μ)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc (0 : ℝ) 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    μ.real {ω | ε * (∑ j ∈ s, μ[X j]) ≤ |(∑ j ∈ s, X j ω) - ∑ j ∈ s, μ[X j]|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * ∑ j ∈ s, μ[X j]) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set μ_s : ℝ := ∑ j ∈ s, μ[X j]
  have hunion : ({ω | ε * μ_s ≤ |(∑ j ∈ s, X j ω) - μ_s|} : Set Ω) =
      {ω | ε * μ_s ≤ (∑ j ∈ s, X j ω) - μ_s} ∪
        {ω | (∑ j ∈ s, X j ω) - μ_s ≤ -(ε * μ_s)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
    refine ⟨fun h ↦ h.imp id (fun hn ↦ by linarith), fun h ↦ h.imp id (fun hn ↦ by linarith)⟩
  rw [hunion]
  calc
    μ.real ({ω | ε * μ_s ≤ (∑ j ∈ s, X j ω) - μ_s} ∪
        {ω | (∑ j ∈ s, X j ω) - μ_s ≤ -(ε * μ_s)})
      ≤ μ.real {ω | ε * μ_s ≤ (∑ j ∈ s, X j ω) - μ_s} +
          μ.real {ω | (∑ j ∈ s, X j ω) - μ_s ≤ -(ε * μ_s)} := measureReal_union_le _ _
    _ ≤ Real.exp (-(ε ^ 2 / 4) * μ_s) + Real.exp (-(ε ^ 2 / 4) * μ_s) :=
        add_le_add (iIndepFun_measureReal_sum_sub_ge_le_exp_div_four h_indep hX h01 hε0 hε1)
          (iIndepFun_measureReal_sum_sub_le_neg_le_exp_div_four h_indep hX h01 hε0 hε1)
    _ = 2 * Real.exp (-(ε ^ 2 / 4) * μ_s) := (two_mul _).symm

end MultiplicativeChernoffBounds

end Papers.arxiv_2305_07137
