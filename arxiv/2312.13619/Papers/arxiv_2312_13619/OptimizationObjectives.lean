module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Hamilton, Nicholas Tawn (Nick Tawn),
   and David Firth, "The many routes to the ubiquitous Bradley-Terry model", arXiv:2312.13619v2
   (2025-08-07 revision), https://arxiv.org/abs/2312.13619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2312_13619.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Objective Function Maximisation Routes to the Bradley–Terry Model

Formalization of Section 3 (§§3.1–3.3) of Ian Hamilton, Nicholas Tawn, and David Firth,
*The many routes to the ubiquitous Bradley-Terry model* (`arXiv:2312.13619v2`, 2025-08-07).

## Main declarations

- **§3.1 Maximum entropy (`lines 210–252`)**: `avgWinProb`, `effectiveMatches`,
  `effectiveMatches_roundRobin`, `effectiveMatches_lt_sum_iff`, `sum_lt_effectiveMatches_iff`,
  `avgWinProb_eq_rowWins_div_effectiveMatches_iff`, `btEntropy`, `btEntropy_eq_ordered`,
  `btEntropy_eq_ordered_binEntropy`, `btEntropyLagrangian`, `pairUpdate`,
  `hasDerivAt_btEntropy_pairUpdate`, `hasDerivAt_btEntropyLagrangian_pairUpdate`,
  `neg_log_add_log_one_sub_eq_iff`, `hasDerivAt_btEntropyLagrangian_zero_iff`,
  `btEntropy_le_of_retrodictiveCriterion`, `btEntropy_eq_iff_of_retrodictiveCriterion`.
- **§3.2 Maximum likelihood (`lines 254–297`)**: `btLogLikelihood`, `btLogLikelihood_eq_sum`,
  `retrodictiveCriterion_sub_eq`, `hasDerivAt_log_iff_hasDerivAt_logistic`,
  `hasDerivAt_btLogLikelihood_update`, `hasDerivAt_btLogLikelihood_btLogProb_update`,
  `eq_sigmoid_of_hasDerivAt_logistic`, `eq_btLogProb_of_hasDerivAt_logistic`,
  `concaveOn_btLogLikelihood_btLogProb`, `btLogLikelihood_btLogProb_le_of_retrodictiveCriterion`,
  `btLogLikelihood_btLogProb_eq_iff_of_retrodictiveCriterion`.
- **§3.3 Geometric minimisation (`lines 300–316`)**: `sq_norm_sub_eq_of_norm_eq_one`,
  `sum_mul_inner_mcCullaghVec`, `sum_mul_sq_norm_sub_mcCullaghVec`,
  `sum_mul_sq_norm_sub_mcCullaghVec_le_iff`.
-/

public section

namespace Papers.arxiv_2312_13619

open scoped Matrix InnerProductSpace

private lemma sum_skew_eq_zero {ι : Type*} [Fintype ι] {A : ι → ι → ℝ}
    (hA : ∀ i j, A j i = -A i j) : ∑ i, ∑ j, A i j = 0 := by
  have h : (∑ i, ∑ j, A i j) = -∑ i, ∑ j, A i j := by
    calc (∑ i, ∑ j, A i j) = ∑ j, ∑ i, A i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -A j i :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hA j i
      _ = -∑ j, ∑ i, A j i := by simp only [Finset.sum_neg_distrib]
  linarith

section MaximumEntropy

section EffectiveMatches

variable {ι : Type*} [Fintype ι]

/-- Total matches played by `i` in a round-robin tournament with `m` matches per pair. -/
theorem sum_roundRobin_eq {M : Matrix ι ι ℝ} {i : ι} {m : ℝ}
    (hdiag : M i i = 0) (hoff : ∀ j ≠ i, M i j = m) :
    ∑ j, M i j = (Fintype.card ι - 1 : ℝ) * m := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ M i j) (Finset.mem_univ i), hdiag, zero_add,
    Finset.sum_congr rfl fun j hj ↦ hoff j (Finset.ne_of_mem_erase hj), Finset.sum_const,
    nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]

variable [DecidableEq ι]

/-- Average win probability `\bar{p}_{i\cdot} = (n - 1)⁻¹ ∑_{j ≠ i} p i j` of competitor `i`. -/
noncomputable def avgWinProb (p : ι → ι → ℝ) (i : ι) : ℝ :=
  (Fintype.card ι - 1 : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, p i j

/-- Definitional unfolding of `avgWinProb`. -/
theorem avgWinProb_def (p : ι → ι → ℝ) (i : ι) :
    avgWinProb p i = (Fintype.card ι - 1 : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, p i j := by rfl

/-- Nonnegativity of `avgWinProb p i` when off-diagonal probabilities are nonnegative. -/
theorem avgWinProb_nonneg {p : ι → ι → ℝ} {i : ι} (hp : ∀ j ≠ i, 0 ≤ p i j) :
    0 ≤ avgWinProb p i := by
  rw [avgWinProb_def]
  have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  exact mul_nonneg (inv_nonneg.mpr (by linarith))
    (Finset.sum_nonneg fun j hj ↦ hp j (Finset.ne_of_mem_erase hj))

/-- Positivity of `avgWinProb p i` when `2 ≤ Fintype.card ι` and off-diagonal terms are > 0. -/
theorem avgWinProb_pos {p : ι → ι → ℝ} {i : ι} (hcard : 2 ≤ Fintype.card ι)
    (hp : ∀ j ≠ i, 0 < p i j) : 0 < avgWinProb p i := by
  rw [avgWinProb_def]
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hne : (Finset.univ.erase i : Finset ι).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
  exact mul_pos (inv_pos.mpr (by linarith))
    (Finset.sum_pos (fun j hj ↦ hp j (Finset.ne_of_mem_erase hj)) hne)

/-- Firth's effective matches played `m'_i = (∑ j, M i j * p i j) / \bar{p}_{i\cdot}`. -/
noncomputable def effectiveMatches (M : Matrix ι ι ℝ) (p : ι → ι → ℝ) (i : ι) : ℝ :=
  (∑ j, M i j * p i j) / avgWinProb p i

/-- Definitional unfolding of `effectiveMatches`. -/
theorem effectiveMatches_def (M : Matrix ι ι ℝ) (p : ι → ι → ℝ) (i : ι) :
    effectiveMatches M p i = (∑ j, M i j * p i j) / avgWinProb p i := by rfl

/-- In a round-robin tournament (`m` matches per pair, `avgWinProb p i ≠ 0`), Firth's
effective matches equal actual matches played. -/
theorem effectiveMatches_roundRobin {M : Matrix ι ι ℝ} {p : ι → ι → ℝ} {i : ι} {m : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (hdiag : M i i = 0) (hoff : ∀ j ≠ i, M i j = m)
    (hp : avgWinProb p i ≠ 0) :
    effectiveMatches M p i = ∑ j, M i j := by
  rw [effectiveMatches_def, sum_roundRobin_eq hdiag hoff]
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hcard_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hnum : ∑ j, M i j * p i j = ((Fintype.card ι - 1 : ℝ) * m) * avgWinProb p i := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ M i j * p i j) (Finset.mem_univ i),
      hdiag, zero_mul, zero_add, Finset.sum_congr rfl fun j hj ↦
        by rw [hoff j (Finset.ne_of_mem_erase hj)], ← Finset.mul_sum, avgWinProb_def]
    field_simp [hcard_ne]
  rw [hnum, mul_div_cancel_right₀ _ hp]

/-- Stronger-than-average opponents yield strictly fewer effective matches than actual matches. -/
theorem effectiveMatches_lt_sum_iff {M : Matrix ι ι ℝ} {p : ι → ι → ℝ} {i : ι}
    (hp : 0 < avgWinProb p i) :
    effectiveMatches M p i < ∑ j, M i j ↔
      ∑ j, M i j * p i j < (∑ j, M i j) * avgWinProb p i := by
  rw [effectiveMatches_def, div_lt_iff₀ hp]

/-- Weaker-than-average opponents yield strictly more effective matches than actual matches. -/
theorem sum_lt_effectiveMatches_iff {M : Matrix ι ι ℝ} {p : ι → ι → ℝ} {i : ι}
    (hp : 0 < avgWinProb p i) :
    ∑ j, M i j < effectiveMatches M p i ↔
      (∑ j, M i j) * avgWinProb p i < ∑ j, M i j * p i j := by
  rw [effectiveMatches_def, lt_div_iff₀ hp]

/-- Fewer effective matches than actual matches increases observed wins per effective match. -/
theorem div_sum_lt_div_effectiveMatches {M : Matrix ι ι ℝ} {p : ι → ι → ℝ} {i : ι} {w : ℝ}
    (hw : 0 < w) (heff : 0 < effectiveMatches M p i)
    (hlt : effectiveMatches M p i < ∑ j, M i j) :
    w / (∑ j, M i j) < w / effectiveMatches M p i :=
  div_lt_div_of_pos_left hw heff hlt

/-- More effective matches than actual matches decreases observed wins per effective match. -/
theorem div_effectiveMatches_lt_div_sum {M : Matrix ι ι ℝ} {p : ι → ι → ℝ} {i : ι} {w : ℝ}
    (hw : 0 < w) (hsum : 0 < ∑ j, M i j) (hlt : ∑ j, M i j < effectiveMatches M p i) :
    w / effectiveMatches M p i < w / (∑ j, M i j) :=
  div_lt_div_of_pos_left hw hsum hlt

/-- Equating `avgWinProb p i` and `rowWins C i / effectiveMatches (matchMatrix C) p i` is
equivalent to the retrodictive criterion at `i`. -/
theorem avgWinProb_eq_rowWins_div_effectiveMatches_iff {C : Matrix ι ι ℝ} {p : ι → ι → ℝ} {i : ι}
    (hp : 0 < avgWinProb p i) (hsum : 0 < ∑ j, matchMatrix C i j * p i j) :
    avgWinProb p i = rowWins C i / effectiveMatches (matchMatrix C) p i ↔
      rowWins C i = ∑ j, matchMatrix C i j * p i j := by
  have heff : 0 < effectiveMatches (matchMatrix C) p i := by
    rw [effectiveMatches_def]; exact div_pos hsum hp
  rw [eq_div_iff heff.ne', effectiveMatches_def, mul_div_cancel₀ _ hp.ne', eq_comm]

/-- Global equivalence between equality of Firth's ratings and the retrodictive criterion. -/
theorem retrodictiveCriterion_iff_avgWinProb_eq_div_effectiveMatches {C : Matrix ι ι ℝ}
    {p : ι → ι → ℝ} (hp : ∀ i, 0 < avgWinProb p i)
    (hsum : ∀ i, 0 < ∑ j, matchMatrix C i j * p i j) :
    retrodictiveCriterion C p ↔
      ∀ i, avgWinProb p i = rowWins C i / effectiveMatches (matchMatrix C) p i := by
  rw [retrodictiveCriterion_iff]
  exact forall_congr' fun i ↦
    (avgWinProb_eq_rowWins_div_effectiveMatches_iff (hp i) (hsum i)).symm

end EffectiveMatches

section Entropy

/-- Pairwise Shannon entropy `S(p) = - ∑ i, ∑ j, M i j * (p i j * log (p i j))`. -/
noncomputable def btEntropy {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (p : ι → ι → ℝ) : ℝ :=
  -∑ i, ∑ j, M i j * (p i j * Real.log (p i j))

/-- Definitional unfolding of `btEntropy`. -/
theorem btEntropy_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (p : ι → ι → ℝ) :
    btEntropy M p = -∑ i, ∑ j, M i j * (p i j * Real.log (p i j)) := by rfl

/-- Nonnegativity of `btEntropy` for nonnegative match counts and probabilities in `[0, 1]`. -/
theorem btEntropy_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {p : ι → ι → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hp : ∀ i j, p i j ∈ Set.Icc 0 1) : 0 ≤ btEntropy M p := by
  rw [btEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have h := mul_nonneg (hM i j) (Real.negMulLog_nonneg (hp i j).1 (hp i j).2)
  rw [Real.negMulLog_eq_neg] at h; linarith

/-- Ordered upper-triangular sum representation of `btEntropy (matchMatrix C) p`. -/
theorem btEntropy_eq_ordered {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n → Fin n → ℝ} (hdiag : ∀ i, C i i = 0) (hswap : ∀ i j, p i j + p j i = 1) :
    btEntropy (matchMatrix C) p =
      -∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
        matchMatrix C i j *
          (p i j * Real.log (p i j) + (1 - p i j) * Real.log (1 - p i j)) := by
  rw [btEntropy_def]; congr 1
  have hsum := sum_fin_lt_add_swap (fun i j ↦ matchMatrix C i j * (p i j * Real.log (p i j)))
  have hdiag0 : ∑ i : Fin n, matchMatrix C i i * (p i i * Real.log (p i i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [matchMatrix_diag_eq_zero hdiag i, zero_mul]
  rw [hdiag0, sub_zero] at hsum; rw [← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hM : matchMatrix C j i = matchMatrix C i j := by
    rw [matchMatrix_apply, matchMatrix_apply, add_comm]
  rw [eq_sub_of_add_eq' (hswap i j), hM, mul_add]

/-- Ordered upper-triangular binary-entropy form of `btEntropy (matchMatrix C) p`. -/
theorem btEntropy_eq_ordered_binEntropy {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n → Fin n → ℝ} (hdiag : ∀ i, C i i = 0) (hswap : ∀ i j, p i j + p j i = 1) :
    btEntropy (matchMatrix C) p =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
        matchMatrix C i j * Real.binEntropy (p i j) := by
  rw [btEntropy_eq_ordered hdiag hswap, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; dsimp only; ring

end Entropy

section Lagrangian

/-- Symmetric pair update of `p` at `(i, j)` and `(j, i)`: `(i, j) ↦ q`, `(j, i) ↦ 1 - q`. -/
def pairUpdate {ι : Type*} [DecidableEq ι] (p : ι → ι → ℝ) (i j : ι) (q : ℝ) : ι → ι → ℝ :=
  fun a b ↦ if a = i ∧ b = j then q else if a = j ∧ b = i then 1 - q else p a b

/-- Definitional unfolding of `pairUpdate`. -/
theorem pairUpdate_def {ι : Type*} [DecidableEq ι] (p : ι → ι → ℝ) (i j : ι) (q : ℝ) :
    pairUpdate p i j q =
      fun a b ↦ if a = i ∧ b = j then q else if a = j ∧ b = i then 1 - q else p a b := by rfl

@[simp]
theorem pairUpdate_self {ι : Type*} [DecidableEq ι] (p : ι → ι → ℝ) (i j : ι) (q : ℝ) :
    pairUpdate p i j q i j = q := by rw [pairUpdate_def]; simp

@[simp]
theorem pairUpdate_swap {ι : Type*} [DecidableEq ι] (p : ι → ι → ℝ) {i j : ι} (hij : i ≠ j)
    (q : ℝ) : pairUpdate p i j q j i = 1 - q := by rw [pairUpdate_def]; simp [hij.symm]

/-- Entries of `pairUpdate p i j q` outside `{(i, j), (j, i)}` are unchanged. -/
theorem pairUpdate_of_ne {ι : Type*} [DecidableEq ι] (p : ι → ι → ℝ) {i j a b : ι}
    (h1 : ¬(a = i ∧ b = j)) (h2 : ¬(a = j ∧ b = i)) (q : ℝ) :
    pairUpdate p i j q a b = p a b := by rw [pairUpdate_def]; simp [h1, h2]

/-- Second-order partial derivative of `btEntropy (matchMatrix C)` wrt `q = p i j`. -/
theorem hasDerivAt_deriv_btEntropy_pairUpdate {ι : Type*} (C : Matrix ι ι ℝ) (i j : ι)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    HasDerivAt (fun x ↦ matchMatrix C i j * (-Real.log x + Real.log (1 - x)))
      (-matchMatrix C i j * (q⁻¹ + (1 - q)⁻¹)) q := by
  have hd1 : HasDerivAt (fun x ↦ -Real.log x) (-q⁻¹) q := (Real.hasDerivAt_log hq₀.ne').neg
  have hd2 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-(1 - q)⁻¹) q :=
    ((Real.hasDerivAt_log (sub_pos.mpr hq₁).ne').comp q
      ((hasDerivAt_id q).const_sub 1)).congr_deriv (by ring)
  exact ((hd1.fun_add hd2).const_mul (matchMatrix C i j)).congr_deriv (by ring)

variable {ι : Type*} [Fintype ι]

/-- Lagrangian `L(p, η) = S(p) - ∑ i, η i * (∑ j, matchMatrix C i j * p i j - rowWins C i)`. -/
noncomputable def btEntropyLagrangian (C : Matrix ι ι ℝ) (p : ι → ι → ℝ) (η : ι → ℝ) : ℝ :=
  btEntropy (matchMatrix C) p - ∑ i, η i * (∑ j, matchMatrix C i j * p i j - rowWins C i)

/-- Definitional unfolding of `btEntropyLagrangian`. -/
theorem btEntropyLagrangian_def (C : Matrix ι ι ℝ) (p : ι → ι → ℝ) (η : ι → ℝ) :
    btEntropyLagrangian C p η =
      btEntropy (matchMatrix C) p -
        ∑ i, η i * (∑ j, matchMatrix C i j * p i j - rowWins C i) := by rfl

private lemma hasDerivAt_pairUpdate_sum [DecidableEq ι] (W : ι → ι → ℝ) (p : ι → ι → ℝ)
    {i j : ι} (hij : i ≠ j) {q dg d1g : ℝ} {g : ℝ → ℝ} (hg : HasDerivAt g dg q)
    (hg1 : HasDerivAt (fun x ↦ g (1 - x)) d1g q) :
    HasDerivAt (fun x ↦ ∑ a, ∑ b, W a b * g (pairUpdate p i j x a b))
      (W i j * dg + W j i * d1g) q := by
  have hterm : ∀ a b : ι, HasDerivAt (fun x ↦ W a b * g (pairUpdate p i j x a b))
      ((if a = i ∧ b = j then W i j * dg else 0) +
        (if a = j ∧ b = i then W j i * d1g else 0)) q := by
    intro a b; by_cases h1 : a = i ∧ b = j
    · rcases h1 with ⟨rfl, rfl⟩
      simpa [hij, pairUpdate_self] using hg.const_mul (W a b)
    · by_cases h2 : a = j ∧ b = i
      · rcases h2 with ⟨rfl, rfl⟩
        simpa [hij.symm, pairUpdate_swap p hij] using hg1.const_mul (W a b)
      · simp_rw [pairUpdate_of_ne p h1 h2]
        simpa [h1, h2] using hasDerivAt_const q (W a b * g (p a b))
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦ hterm a b
  simpa [Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq'] using hsum

/-- Partial derivative of `btEntropy (matchMatrix C)` wrt `q = p i j` (`i ≠ j`, `q ∈ (0, 1)`). -/
theorem hasDerivAt_btEntropy_pairUpdate [DecidableEq ι] (C : Matrix ι ι ℝ) (p : ι → ι → ℝ)
    {i j : ι} (hij : i ≠ j) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    HasDerivAt (fun x ↦ btEntropy (matchMatrix C) (pairUpdate p i j x))
      (matchMatrix C i j * (-Real.log q + Real.log (1 - q))) q := by
  have h1q : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 - x)) (-(Real.log (1 - q) + 1)) q :=
    ((Real.hasDerivAt_mul_log (sub_pos.mpr hq₁).ne').comp q
      ((hasDerivAt_id q).const_sub 1)).congr_deriv (by ring)
  have hM : matchMatrix C j i = matchMatrix C i j := by
    rw [matchMatrix_apply, matchMatrix_apply, add_comm]
  have hS := (hasDerivAt_pairUpdate_sum (fun a b ↦ matchMatrix C a b) p hij
    (Real.hasDerivAt_mul_log hq₀.ne') h1q).fun_neg
  exact (hS.congr_deriv (by rw [hM]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ btEntropy_def _ _)

/-- Partial derivative of `btEntropyLagrangian` wrt `q = p i j` (`i ≠ j`, `q ∈ (0, 1)`). -/
theorem hasDerivAt_btEntropyLagrangian_pairUpdate [DecidableEq ι] (C : Matrix ι ι ℝ)
    (p : ι → ι → ℝ) (η : ι → ℝ) {i j : ι} (hij : i ≠ j) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    HasDerivAt (fun x ↦ btEntropyLagrangian C (pairUpdate p i j x) η)
      (matchMatrix C i j * (-Real.log q + Real.log (1 - q) - (η i - η j))) q := by
  have hS := hasDerivAt_btEntropy_pairUpdate C p hij hq₀ hq₁
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) q :=
    ((hasDerivAt_id q).const_sub 1).congr_deriv (by ring)
  have hW := (hasDerivAt_pairUpdate_sum (fun a b ↦ η a * matchMatrix C a b) p hij
    (hasDerivAt_id q) hlin).sub_const (∑ a, η a * rowWins C a)
  have hM : matchMatrix C j i = matchMatrix C i j := by
    rw [matchMatrix_apply, matchMatrix_apply, add_comm]
  have heq : ∀ x, btEntropyLagrangian C (pairUpdate p i j x) η =
      btEntropy (matchMatrix C) (pairUpdate p i j x) -
        ((∑ a, ∑ b, (η a * matchMatrix C a b) * pairUpdate p i j x a b) -
          ∑ a, η a * rowWins C a) := fun x ↦ by
    rw [btEntropyLagrangian_def]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  exact ((hS.fun_sub hW).congr_deriv (by rw [hM]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall heq)

/-- Stationarity equivalence: `-log q + log (1 - q) = a - b` holds on `q ∈ (0, 1)` iff
`q = exp (-a) / (exp (-a) + exp (-b))`. -/
theorem neg_log_add_log_one_sub_eq_iff {q a b : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    -Real.log q + Real.log (1 - q) = a - b ↔
      q = Real.exp (-a) / (Real.exp (-a) + Real.exp (-b)) := by
  have hlog : -Real.log q + Real.log (1 - q) = -Real.log (q / (1 - q)) := by
    rw [Real.log_div hq₀.ne' (sub_pos.mpr hq₁).ne']; ring
  have hexp : Real.exp (-a) / (Real.exp (-a) + Real.exp (-b)) = Real.sigmoid ((-a) - (-b)) := by
    rw [← btProb_def (fun x ↦ Real.exp x) (-a) (-b), btProb_exp (fun x ↦ x) (-a) (-b)]
  rw [hlog, hexp]
  constructor
  · intro h; have h' : Real.log (q / (1 - q)) = (-a) - (-b) := by linarith
    rw [← h', Real.sigmoid_log_div_one_sub hq₀ hq₁]
  · intro h; rw [h, Real.log_sigmoid_div_one_sub]; ring

/-- First-order stationarity of `btEntropyLagrangian` at `q ∈ (0, 1)` when `matchMatrix C i j ≠ 0`
yields `btProb (fun k ↦ Real.exp (-η k)) i j`. -/
theorem hasDerivAt_btEntropyLagrangian_zero_iff [DecidableEq ι] (C : Matrix ι ι ℝ)
    (p : ι → ι → ℝ) (η : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (hM : matchMatrix C i j ≠ 0) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    HasDerivAt (fun x ↦ btEntropyLagrangian C (pairUpdate p i j x) η) 0 q ↔
      q = btProb (fun k ↦ Real.exp (-η k)) i j := by
  have hd := hasDerivAt_btEntropyLagrangian_pairUpdate C p η hij hq₀ hq₁
  constructor
  · intro h0
    have heq : -Real.log q + Real.log (1 - q) = η i - η j := by
      rcases mul_eq_zero.mp (hd.unique h0) with h | h
      · exact absurd h hM
      · linarith
    rw [btProb_def]; exact (neg_log_add_log_one_sub_eq_iff hq₀ hq₁).mp heq
  · intro hq; rw [btProb_def] at hq
    have h0 : matchMatrix C i j * (-Real.log q + Real.log (1 - q) - (η i - η j)) = 0 := by
      rw [(neg_log_add_log_one_sub_eq_iff hq₀ hq₁).mpr hq, sub_self, mul_zero]
    rwa [h0] at hd

end Lagrangian

section EntropyOptimality

private lemma kl_term_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * Real.log (x / y) - (x - y) := by
  have hmul :=
    mul_le_mul_of_nonneg_left (Real.self_sub_one_le_mul_log (div_nonneg hx hy.le)) hy.le
  rw [mul_sub_one, mul_div_cancel₀ _ hy.ne', ← mul_assoc, mul_div_cancel₀ _ hy.ne'] at hmul
  linarith

private lemma kl_term_pos_of_ne {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    0 < x * Real.log (x / y) - (x - y) := by
  have hne1 : x / y ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hy.ne').mp h)
  have hmul := mul_lt_mul_of_pos_left
    (Real.self_sub_one_lt_mul_log (div_nonneg hx hy.le) hne1) hy
  rw [mul_sub_one, mul_div_cancel₀ _ hy.ne', ← mul_assoc, mul_div_cancel₀ _ hy.ne'] at hmul
  linarith

private lemma btEntropy_diff_eq_kl {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℝ} {π : ι → ℝ} {p : ι → ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hRetroStar : retrodictiveCriterion C (btProb π))
    (hpSwap : ∀ i j, p i j + p j i = 1) (hRetro : retrodictiveCriterion C p) :
    btEntropy (matchMatrix C) (btProb π) - btEntropy (matchMatrix C) p =
      ∑ i, ∑ j, matchMatrix C i j *
        (p i j * Real.log (p i j / btProb π i j) - (p i j - btProb π i j)) := by
  have hstar_pos : ∀ i j, 0 < btProb π i j := fun i j ↦ btProb_pos (hπ i) (hπ j).le
  have hrow0 : ∀ i, ∑ j, matchMatrix C i j * (p i j - btProb π i j) = 0 := fun i ↦ by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← (retrodictiveCriterion_iff C p).mp hRetro i,
      ← (retrodictiveCriterion_iff C (btProb π)).mp hRetroStar i, sub_self]
  have hcross : ∑ i, ∑ j, matchMatrix C i j * (p i j - btProb π i j) *
      Real.log (btProb π i j) = 0 := by
    have hsplit : ∀ i j, matchMatrix C i j * (p i j - btProb π i j) * Real.log (btProb π i j) =
        Real.log (π i) * (matchMatrix C i j * (p i j - btProb π i j)) -
        matchMatrix C i j * (p i j - btProb π i j) * Real.log (π i + π j) := fun i j ↦ by
      rw [btProb_def, Real.log_div (hπ i).ne' (add_pos (hπ i) (hπ j)).ne']; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : (∑ i, ∑ j, Real.log (π i) * (matchMatrix C i j * (p i j - btProb π i j))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, hrow0 i, mul_zero]
    have h2 := sum_skew_eq_zero
      (A := fun i j ↦ matchMatrix C i j * (p i j - btProb π i j) * Real.log (π i + π j))
      fun i j ↦ by
        have hM : matchMatrix C j i = matchMatrix C i j := by
          rw [matchMatrix_apply, matchMatrix_apply, add_comm]
        rw [hM, eq_sub_of_add_eq' (hpSwap i j),
          ← btProb_one_sub (add_pos (hπ i) (hπ j)).ne', add_comm (π j) (π i)]; ring
    rw [h1, h2, sub_zero]
  have hsum_eq : (∑ i, ∑ j, matchMatrix C i j * (p i j * Real.log (btProb π i j))) =
      ∑ i, ∑ j, matchMatrix C i j * (btProb π i j * Real.log (btProb π i j)) := by
    have hdiff : (∑ i, ∑ j, matchMatrix C i j * (p i j * Real.log (btProb π i j))) -
        (∑ i, ∑ j, matchMatrix C i j * (btProb π i j * Real.log (btProb π i j))) = 0 := by
      rw [← Finset.sum_sub_distrib, ← hcross]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hrhs : (∑ i, ∑ j, matchMatrix C i j *
      (p i j * Real.log (p i j / btProb π i j) - (p i j - btProb π i j))) =
      (∑ i, ∑ j, matchMatrix C i j * (p i j * Real.log (p i j))) -
      (∑ i, ∑ j, matchMatrix C i j * (p i j * Real.log (btProb π i j))) -
      (∑ i, ∑ j, matchMatrix C i j * (p i j - btProb π i j)) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hp0 : p i j = 0
    · simp [hp0]
    · rw [Real.log_div hp0 (hstar_pos i j).ne']; ring
  rw [btEntropy_def, btEntropy_def, hrhs, hsum_eq, Finset.sum_eq_zero fun i _ ↦ hrow0 i,
    sub_zero]
  ring

/-- Global optimality of `btProb π` for maximizing pairwise entropy under the retrodictive
criterion. -/
theorem btEntropy_le_of_retrodictiveCriterion {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℝ} {π : ι → ℝ} {p : ι → ι → ℝ}
    (hC : IsCompetitionMatrix C) (hπ : ∀ i, 0 < π i)
    (hRetroStar : retrodictiveCriterion C (btProb π))
    (hpIcc : ∀ i j, p i j ∈ Set.Icc 0 1) (hpSwap : ∀ i j, p i j + p j i = 1)
    (hRetro : retrodictiveCriterion C p) :
    btEntropy (matchMatrix C) p ≤ btEntropy (matchMatrix C) (btProb π) := by
  have hnonneg : 0 ≤ ∑ i, ∑ j, matchMatrix C i j *
      (p i j * Real.log (p i j / btProb π i j) - (p i j - btProb π i j)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (matchMatrix_nonneg hC.nonneg i j)
        (kl_term_nonneg (hpIcc i j).1 (btProb_pos (hπ i) (hπ j).le))
  linarith [btEntropy_diff_eq_kl hπ hRetroStar hpSwap hRetro]

/-- Uniqueness of the maximum-entropy distribution on pairs with positive match count. -/
theorem btEntropy_eq_iff_of_retrodictiveCriterion {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℝ} {π : ι → ℝ} {p : ι → ι → ℝ}
    (hC : IsCompetitionMatrix C) (hπ : ∀ i, 0 < π i)
    (hRetroStar : retrodictiveCriterion C (btProb π))
    (hpIcc : ∀ i j, p i j ∈ Set.Icc 0 1) (hpSwap : ∀ i j, p i j + p j i = 1)
    (hRetro : retrodictiveCriterion C p) :
    btEntropy (matchMatrix C) p = btEntropy (matchMatrix C) (btProb π) ↔
      ∀ i j, 0 < matchMatrix C i j → p i j = btProb π i j := by
  constructor
  · intro heq i j hMpos
    have hsum0 : ∑ a, ∑ b, matchMatrix C a b *
        (p a b * Real.log (p a b / btProb π a b) - (p a b - btProb π a b)) = 0 := by
      linarith [btEntropy_diff_eq_kl hπ hRetroStar hpSwap hRetro]
    have hterm : ∀ a b, 0 ≤ matchMatrix C a b *
        (p a b * Real.log (p a b / btProb π a b) - (p a b - btProb π a b)) := fun a b ↦
      mul_nonneg (matchMatrix_nonneg hC.nonneg a b)
        (kl_term_nonneg (hpIcc a b).1 (btProb_pos (hπ a) (hπ b).le))
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ hterm a b).mp hsum0 i (Finset.mem_univ i)
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hterm i b).mp hrow0 j
      (Finset.mem_univ j)
    by_contra hne
    exact (mul_pos hMpos
      (kl_term_pos_of_ne (hpIcc i j).1 (btProb_pos (hπ i) (hπ j).le) hne)).ne' hij0
  · intro hp_eq
    rw [btEntropy_def, btEntropy_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases (matchMatrix_nonneg hC.nonneg i j).eq_or_lt with hM0 | hMpos
    · rw [← hM0, zero_mul, zero_mul]
    · rw [hp_eq i j hMpos]

end EntropyOptimality

end MaximumEntropy

section MaximumLikelihood

/-- Bradley–Terry log-likelihood `∑_{i < j} (C i j * log (p i j) + C j i * log (p j i))`. -/
noncomputable def btLogLikelihood {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
    (C i j * Real.log (p i j) + C j i * Real.log (p j i))

/-- Definitional unfolding of `btLogLikelihood`. -/
theorem btLogLikelihood_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → Fin n → ℝ) :
    btLogLikelihood C p =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
        (C i j * Real.log (p i j) + C j i * Real.log (p j i)) := by rfl

/-- For zero-diagonal `C`, `btLogLikelihood C p = ∑ i, ∑ j, C i j * log (p i j)`. -/
theorem btLogLikelihood_eq_sum {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, C i i = 0) (p : Fin n → Fin n → ℝ) :
    btLogLikelihood C p = ∑ i : Fin n, ∑ j : Fin n, C i j * Real.log (p i j) := by
  rw [btLogLikelihood_def, sum_fin_lt_add_swap (fun i j ↦ C i j * Real.log (p i j))]
  have h0 : ∑ i : Fin n, C i i * Real.log (p i i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hdiag i, zero_mul]
  rw [h0, sub_zero]

/-- Reformulation of `rowWins C k - ∑ j, matchMatrix C k j * p k j` as
`∑ j, (C k j * (1 - p k j) - C j k * (1 - p j k))`. -/
theorem retrodictiveCriterion_sub_eq {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℝ) {p : ι → ι → ℝ} (hswap : ∀ i j, p i j + p j i = 1) (k : ι) :
    rowWins C k - ∑ j, matchMatrix C k j * p k j =
      ∑ j, (C k j * (1 - p k j) - C j k * (1 - p j k)) := by
  rw [rowWins_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [matchMatrix_apply, eq_sub_of_add_eq (hswap k j)]; ring

/-- Equivalence between `d/dx log(h x) = 1 - h x₀` and `h' x₀ = h x₀ * (1 - h x₀)`. -/
theorem hasDerivAt_log_iff_hasDerivAt_logistic {h : ℝ → ℝ} {x₀ : ℝ}
    (hhpos : 0 < h x₀) (hhcont : ContinuousAt h x₀) :
    HasDerivAt (fun x ↦ Real.log (h x)) (1 - h x₀) x₀ ↔
      HasDerivAt h (h x₀ * (1 - h x₀)) x₀ := by
  constructor
  · intro hlog
    have hev : h =ᶠ[nhds x₀] (fun x ↦ Real.exp (Real.log (h x))) := by
      filter_upwards [hhcont.eventually (Ioi_mem_nhds hhpos)] with x hx
      exact (Real.exp_log hx).symm
    have hderiv := hlog.exp.congr_of_eventuallyEq hev
    rwa [Real.exp_log hhpos] at hderiv
  · intro hh; convert hh.log hhpos.ne' using 1; field_simp [hhpos.ne']

private lemma hasDerivAt_log_logistic (g : ℝ → ℝ) {x d : ℝ}
    (hg : 0 < g x) (hd : HasDerivAt g (d * g x * (1 - g x)) x) :
    HasDerivAt (fun y ↦ Real.log (g y)) (d * (1 - g x)) x :=
  (hd.log hg.ne').congr_deriv (by field_simp [hg.ne'])

/-- Coordinate partial derivative of `btLogLikelihood` wrt `lam k` under the logistic
derivative equations, returning the retrodictive residual. -/
theorem hasDerivAt_btLogLikelihood_update {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → ℝ → ℝ) (lam : Fin n → ℝ) (k : Fin n)
    (hfIoo : ∀ a b, f (lam a) (lam b) ∈ Set.Ioo 0 1)
    (hfSwap : ∀ a b, f (lam a) (lam b) + f (lam b) (lam a) = 1)
    (hfLeft : ∀ j, HasDerivAt (fun x ↦ f x (lam j))
      (f (lam k) (lam j) * (1 - f (lam k) (lam j))) (lam k))
    (hfRight : ∀ j, HasDerivAt (fun x ↦ f (lam j) x)
      (-f (lam j) (lam k) * (1 - f (lam j) (lam k))) (lam k)) :
    HasDerivAt
      (fun x ↦ btLogLikelihood C
        (fun i j ↦ f (Function.update lam k x i) (Function.update lam k x j)))
      (rowWins C k - ∑ j, matchMatrix C k j * f (lam k) (lam j)) (lam k) := by
  let r : Fin n → ℝ := fun j ↦
    C k j * (1 - f (lam k) (lam j)) - C j k * (1 - f (lam j) (lam k))
  let g : Fin n → Fin n → ℝ := fun i j ↦ if i = k then r j else 0
  have hterm : ∀ j : Fin n, ∀ i ∈ Finset.univ.filter (· < j),
      HasDerivAt (fun x ↦
        C i j * Real.log (f (Function.update lam k x i) (Function.update lam k x j)) +
        C j i * Real.log (f (Function.update lam k x j) (Function.update lam k x i)))
      (g i j + g j i) (lam k) := by
    intro j i hi
    have hij : i < j := (Finset.mem_filter.mp hi).2
    rcases eq_or_ne i k with rfl | hik
    · simp_rw [Function.update_self, Function.update_of_ne hij.ne']
      have hd1 := hasDerivAt_log_logistic (fun x ↦ f x (lam j)) (d := 1) (hfIoo i j).1
        (by simpa using hfLeft j)
      have hd2 := hasDerivAt_log_logistic (fun x ↦ f (lam j) x) (d := -1) (hfIoo j i).1
        (by simpa using hfRight j)
      exact ((hd1.const_mul (C i j)).fun_add (hd2.const_mul (C j i))).congr_deriv
        (by simp [g, r, hij.ne']; ring)
    · rcases eq_or_ne j k with rfl | hjk
      · simp_rw [Function.update_self, Function.update_of_ne hik]
        have hd1 := hasDerivAt_log_logistic (fun x ↦ f (lam i) x) (d := -1) (hfIoo i j).1
          (by simpa using hfRight i)
        have hd2 := hasDerivAt_log_logistic (fun x ↦ f x (lam i)) (d := 1) (hfIoo j i).1
          (by simpa using hfLeft i)
        exact ((hd1.const_mul (C i j)).fun_add (hd2.const_mul (C j i))).congr_deriv
          (by simp [g, r, hik]; ring)
      · simp_rw [Function.update_of_ne hik, Function.update_of_ne hjk]
        simpa [g, hik, hjk] using hasDerivAt_const (lam k) _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    HasDerivAt.fun_sum fun i hi ↦ hterm j i hi
  have hg_sum : (∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j), (g i j + g j i)) =
      ∑ j : Fin n, r j := by
    rw [sum_fin_lt_add_swap g, Finset.sum_comm]; simp [g, r]
  rw [hg_sum, (retrodictiveCriterion_sub_eq C hfSwap k).symm] at hsum
  simpa [btLogLikelihood_def] using hsum

/-- Coordinate partial derivative of `btLogLikelihood C (btLogProb ·)` wrt `lam k`. -/
theorem hasDerivAt_btLogLikelihood_btLogProb_update {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun x ↦ btLogLikelihood C (btLogProb (Function.update lam k x)))
      (rowWins C k - ∑ j, matchMatrix C k j * btLogProb lam k j) (lam k) := by
  have h := hasDerivAt_btLogLikelihood_update C (fun x y ↦ Real.sigmoid (x - y)) lam k
    (fun a b ↦ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩)
    (fun a b ↦ by rw [← btLogProb_eq_sigmoid, ← btLogProb_eq_sigmoid, btLogProb_add_swap])
    (fun j ↦ ((Real.hasDerivAt_sigmoid _).comp (lam k)
      ((hasDerivAt_id (lam k)).sub_const (lam j))).congr_deriv (by simp))
    (fun j ↦ ((Real.hasDerivAt_sigmoid _).comp (lam k)
      ((hasDerivAt_id (lam k)).const_sub (lam j))).congr_deriv (by simp))
  simp_rw [← btLogProb_eq_sigmoid] at h; exact h

/-- Solution of the separable logistic ODE: any `g : ℝ → ℝ` into `(0, 1)` with `g 0 = 2⁻¹` and
`HasDerivAt g (g t * (1 - g t)) t` equals `Real.sigmoid`. -/
theorem eq_sigmoid_of_hasDerivAt_logistic {g : ℝ → ℝ}
    (hgIoo : ∀ t, g t ∈ Set.Ioo 0 1) (hg0 : g 0 = 2⁻¹)
    (hgDeriv : ∀ t, HasDerivAt g (g t * (1 - g t)) t) :
    ∀ t, g t = Real.sigmoid t := by
  let h : ℝ → ℝ := fun t ↦ Real.log (g t) - Real.log (1 - g t) - t
  have hderiv : ∀ t, HasDerivAt h 0 t := fun t ↦ by
    have hgpos : 0 < g t := (hgIoo t).1
    have h1g : 0 < 1 - g t := sub_pos.mpr (hgIoo t).2
    have hd1 : HasDerivAt (fun s ↦ Real.log (g s)) (1 - g t) t :=
      ((hgDeriv t).log hgpos.ne').congr_deriv (by field_simp [hgpos.ne'])
    have hd2 : HasDerivAt (fun s ↦ Real.log (1 - g s)) (-g t) t :=
      (((hasDerivAt_const t 1).fun_sub (hgDeriv t)).log h1g.ne').congr_deriv
        (by field_simp [h1g.ne']; ring)
    exact ((hd1.fun_sub hd2).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hconst : ∀ t, h t = h 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  have h0 : h 0 = 0 := by dsimp [h]; rw [hg0]; norm_num
  intro t
  have ht := hconst t; rw [h0] at ht
  have hlog : Real.log (g t / (1 - g t)) = t := by
    rw [Real.log_div (hgIoo t).1.ne' (sub_pos.mpr (hgIoo t).2).ne']; linarith [ht]
  rw [← Real.sigmoid_log_div_one_sub (hgIoo t).1 (hgIoo t).2, hlog]

/-- Two-variable logistic ODE corollary yielding `btLogProb` and `btProb (exp ∘ lam)`. -/
theorem eq_btLogProb_of_hasDerivAt_logistic {ι : Type*} {f : ℝ → ℝ → ℝ}
    (hfIoo : ∀ x y, f x y ∈ Set.Ioo 0 1) (hfSwap : ∀ x y, f x y + f y x = 1)
    (hfDeriv : ∀ x y, HasDerivAt (fun u ↦ f u y) (f x y * (1 - f x y)) x)
    (lam : ι → ℝ) (i j : ι) :
    f (lam i) (lam j) = btLogProb lam i j ∧
      f (lam i) (lam j) = btProb (fun k ↦ Real.exp (lam k)) i j := by
  have hg : ∀ t, f (lam j + t) (lam j) = Real.sigmoid t := by
    apply eq_sigmoid_of_hasDerivAt_logistic (fun t ↦ hfIoo _ _)
    · rw [add_zero]; linarith [hfSwap (lam j) (lam j)]
    · intro t
      exact ((hfDeriv (lam j + t) (lam j)).comp t
        ((hasDerivAt_id t).const_add (lam j))).congr_deriv (by ring)
  have hval := hg (lam i - lam j)
  rw [add_sub_cancel] at hval
  rw [hval, ← btLogProb_eq_sigmoid, btLogProb_eq_btProb_exp]
  exact ⟨rfl, rfl⟩

/-- Derivative of `t ↦ log (Real.sigmoid t)` is `1 - Real.sigmoid t`. -/
theorem hasDerivAt_log_sigmoid (t : ℝ) :
    HasDerivAt (fun x ↦ Real.log (Real.sigmoid x)) (1 - Real.sigmoid t) t := by
  convert (Real.hasDerivAt_sigmoid t).log (Real.sigmoid_pos t).ne' using 1
  field_simp [(Real.sigmoid_pos t).ne']

/-- Strict concavity of `t ↦ log (Real.sigmoid t)` on `ℝ`. -/
theorem strictConcaveOn_log_sigmoid :
    StrictConcaveOn ℝ Set.univ (fun t ↦ Real.log (Real.sigmoid t)) := by
  refine StrictAnti.strictConcaveOn_univ_of_deriv
    (_root_.continuous_sigmoid.log fun x ↦ (Real.sigmoid_pos x).ne') ?_
  rw [show deriv (fun x ↦ Real.log (Real.sigmoid x)) = fun x ↦ 1 - Real.sigmoid x from
    funext fun x ↦ (hasDerivAt_log_sigmoid x).deriv]
  exact fun a b hab ↦ sub_lt_sub_left (Real.sigmoid_lt hab) 1

/-- Strict tangent upper bound for `log ∘ Real.sigmoid` at distinct points `u ≠ v`. -/
theorem log_sigmoid_sub_lt {u v : ℝ} (huv : u ≠ v) :
    Real.log (Real.sigmoid u) - Real.log (Real.sigmoid v) < (1 - Real.sigmoid v) * (u - v) := by
  rcases huv.lt_or_gt with h | h
  · have hlt := strictConcaveOn_log_sigmoid.lt_slope_of_hasDerivAt
      (Set.mem_univ u) (Set.mem_univ v) h (hasDerivAt_log_sigmoid v)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at hlt; linarith
  · have hlt := strictConcaveOn_log_sigmoid.slope_lt_of_hasDerivAt
      (Set.mem_univ v) (Set.mem_univ u) h (hasDerivAt_log_sigmoid v)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at hlt; exact hlt

/-- Tangent upper bound for `log ∘ Real.sigmoid` from strict concavity. -/
theorem log_sigmoid_sub_le (u v : ℝ) :
    Real.log (Real.sigmoid u) - Real.log (Real.sigmoid v) ≤ (1 - Real.sigmoid v) * (u - v) := by
  rcases eq_or_ne u v with rfl | huv
  · simp [sub_self]
  · exact (log_sigmoid_sub_lt huv).le

/-- For entrywise nonnegative `C`, `lam ↦ btLogLikelihood C (btLogProb lam)` is concave on
`Fin n → ℝ`. -/
theorem concaveOn_btLogLikelihood_btLogProb {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) :
    ConcaveOn ℝ Set.univ (fun lam : Fin n → ℝ ↦ btLogLikelihood C (btLogProb lam)) := by
  have hconc := strictConcaveOn_log_sigmoid.concaveOn
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [btLogLikelihood_def, btLogProb_eq_sigmoid, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hij := hconc.2 (Set.mem_univ (x i - x j)) (Set.mem_univ (y i - y j)) ha hb hab
  have hji := hconc.2 (Set.mem_univ (x j - x i)) (Set.mem_univ (y j - y i)) ha hb hab
  rw [show a • (x i - x j) + b • (y i - y j) = (a • x + b • y) i - (a • x + b • y) j by
    simp [smul_eq_mul]; ring] at hij
  rw [show a • (x j - x i) + b • (y j - y i) = (a • x + b • y) j - (a • x + b • y) i by
    simp [smul_eq_mul]; ring] at hji
  have h1 := mul_le_mul_of_nonneg_left hij (hC i j)
  have h2 := mul_le_mul_of_nonneg_left hji (hC j i)
  dsimp only [smul_eq_mul] at h1 h2; linarith

private noncomputable def mleBregmanTerm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (lam lam' : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (C i j * (1 - btLogProb lam i j) - C j i * (1 - btLogProb lam j i)) *
      ((lam' i - lam i) - (lam' j - lam j)) -
    (C i j * Real.log (btLogProb lam' i j) + C j i * Real.log (btLogProb lam' j i) -
      (C i j * Real.log (btLogProb lam i j) + C j i * Real.log (btLogProb lam j i)))

private lemma mleBregmanTerm_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (lam lam' : Fin n → ℝ) (i j : Fin n) :
    0 ≤ mleBregmanTerm C lam lam' i j := by
  have h1 := mul_le_mul_of_nonneg_left
    (log_sigmoid_sub_le (lam' i - lam' j) (lam i - lam j)) (hC i j)
  have h2 := mul_le_mul_of_nonneg_left
    (log_sigmoid_sub_le (lam' j - lam' i) (lam j - lam i)) (hC j i)
  rw [← btLogProb_eq_sigmoid lam' i j, ← btLogProb_eq_sigmoid lam i j] at h1
  rw [← btLogProb_eq_sigmoid lam' j i, ← btLogProb_eq_sigmoid lam j i] at h2
  dsimp [mleBregmanTerm]; linarith

private lemma sum_mleBregmanTerm_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {lam lam' : Fin n → ℝ} (hRetro : retrodictiveCriterion C (btLogProb lam)) :
    ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j), mleBregmanTerm C lam lam' i j =
      btLogLikelihood C (btLogProb lam) - btLogLikelihood C (btLogProb lam') := by
  let A : Fin n → Fin n → ℝ := fun i j ↦
    C i j * (1 - btLogProb lam i j) - C j i * (1 - btLogProb lam j i)
  let d : Fin n → ℝ := fun i ↦ lam' i - lam i
  have hasym : ∀ i j, A j i = -A i j := fun i j ↦ by dsimp [A]; ring
  have hsumA : ∀ i, ∑ j, A i j = 0 := fun i ↦ by
    dsimp [A]; rw [← retrodictiveCriterion_sub_eq C (btLogProb_add_swap lam) i,
      (retrodictiveCriterion_iff C (btLogProb lam)).mp hRetro i, sub_self]
  have htot0 : ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j), A i j * (d i - d j) = 0 := by
    rw [sum_fin_lt_eq_half_sum (fun i j ↦ by dsimp [A]; ring) fun i ↦ by ring]
    simp_rw [show ∀ i j, A i j * (d i - d j) = d i * A i j - d j * A i j from fun _ _ ↦ by ring,
      Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, d i * A i j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, hsumA i, mul_zero]
    have h2 : (∑ i : Fin n, ∑ j : Fin n, d j * A i j) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hcol : ∑ i : Fin n, A i j = 0 := by
        simp_rw [hasym j _, Finset.sum_neg_distrib, hsumA j, neg_zero]
      rw [← Finset.mul_sum, hcol, mul_zero]
    rw [h1, h2, sub_zero, mul_zero]
  simp only [mleBregmanTerm, Finset.sum_sub_distrib]
  change (∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j), A i j * (d i - d j)) -
      (btLogLikelihood C (btLogProb lam') - btLogLikelihood C (btLogProb lam)) = _
  rw [htot0]; ring

/-- Global maximality of a retrodictive Bradley–Terry log-strength vector `lam` for
`btLogLikelihood C (btLogProb ·)`. -/
theorem btLogLikelihood_btLogProb_le_of_retrodictiveCriterion {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hRetro : retrodictiveCriterion C (btLogProb lam))
    (lam' : Fin n → ℝ) :
    btLogLikelihood C (btLogProb lam') ≤ btLogLikelihood C (btLogProb lam) := by
  have hnonneg : 0 ≤ ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
      mleBregmanTerm C lam lam' i j :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mleBregmanTerm_nonneg hC lam lam' i j
  rw [sum_mleBregmanTerm_eq hRetro] at hnonneg
  linarith

/-- Uniqueness of maximizing Bradley–Terry probabilities `btLogProb lam` on pairs with positive
match count under `retrodictiveCriterion`. -/
theorem btLogLikelihood_btLogProb_eq_iff_of_retrodictiveCriterion {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {lam lam' : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hRetro : retrodictiveCriterion C (btLogProb lam)) :
    btLogLikelihood C (btLogProb lam') = btLogLikelihood C (btLogProb lam) ↔
      ∀ i j, 0 < matchMatrix C i j → btLogProb lam' i j = btLogProb lam i j := by
  constructor
  · intro heq
    have hsum0 : ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
        mleBregmanTerm C lam lam' i j = 0 := by
      rw [sum_mleBregmanTerm_eq hRetro, heq, sub_self]
    have hlt_eq : ∀ {i j}, i < j → 0 < matchMatrix C i j →
        btLogProb lam' i j = btLogProb lam i j := by
      intro i j hij hM
      have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        Finset.sum_nonneg fun a _ ↦ mleBregmanTerm_nonneg hC lam lam' a b).mp hsum0 j
        (Finset.mem_univ j)
      have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        mleBregmanTerm_nonneg hC lam lam' a j).mp hrow0 i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)
      by_contra hne
      have hd1 : lam' i - lam' j ≠ lam i - lam j := fun h ↦
        hne (by rw [btLogProb_eq_sigmoid, btLogProb_eq_sigmoid, h])
      have hd2 : lam' j - lam' i ≠ lam j - lam i := fun h ↦ hd1 (by linarith)
      rw [matchMatrix_apply] at hM
      have hpos : 0 < mleBregmanTerm C lam lam' i j := by
        rcases lt_or_ge 0 (C i j) with hCij | hCij
        · have h1 := mul_lt_mul_of_pos_left (log_sigmoid_sub_lt hd1) hCij
          have h2 := mul_le_mul_of_nonneg_left
            (log_sigmoid_sub_le (lam' j - lam' i) (lam j - lam i)) (hC j i)
          rw [← btLogProb_eq_sigmoid lam' i j, ← btLogProb_eq_sigmoid lam i j] at h1
          rw [← btLogProb_eq_sigmoid lam' j i, ← btLogProb_eq_sigmoid lam j i] at h2
          dsimp [mleBregmanTerm]; linarith
        · have hCji : 0 < C j i := by linarith [hC i j]
          have h1 := mul_le_mul_of_nonneg_left
            (log_sigmoid_sub_le (lam' i - lam' j) (lam i - lam j)) (hC i j)
          have h2 := mul_lt_mul_of_pos_left (log_sigmoid_sub_lt hd2) hCji
          rw [← btLogProb_eq_sigmoid lam' i j, ← btLogProb_eq_sigmoid lam i j] at h1
          rw [← btLogProb_eq_sigmoid lam' j i, ← btLogProb_eq_sigmoid lam j i] at h2
          dsimp [mleBregmanTerm]; linarith
      exact hpos.ne' hij0
    intro i j hM
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hlt_eq hij hM
    · simp [btLogProb_self]
    · have hM' : 0 < matchMatrix C j i := by
        rwa [matchMatrix_apply, add_comm, ← matchMatrix_apply]
      have hji := hlt_eq hij hM'
      rw [← btLogProb_one_sub lam' j i, ← btLogProb_one_sub lam j i, hji]
  · intro hp_eq
    rw [btLogLikelihood_def, btLogLikelihood_def]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hM : ∀ a b, C a b ≠ 0 → btLogProb lam' a b = btLogProb lam a b := fun a b hCab ↦
      hp_eq a b (by
        rw [matchMatrix_apply]
        exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hC a b) hCab.symm) (hC b a))
    have h1 : C i j * Real.log (btLogProb lam' i j) = C i j * Real.log (btLogProb lam i j) := by
      by_cases h0 : C i j = 0 <;> simp [h0, hM]
    have h2 : C j i * Real.log (btLogProb lam' j i) = C j i * Real.log (btLogProb lam j i) := by
      by_cases h0 : C j i = 0 <;> simp [h0, hM]
    rw [h1, h2]

end MaximumLikelihood

section GeometricMinimisation

/-- For unit vectors `x, lam` in a real inner product space,
`‖x - lam‖ ^ 2 = 2 - 2 * ⟪x, lam⟫_ℝ`. -/
theorem sq_norm_sub_eq_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x lam : E} (hx : ‖x‖ = 1) (hlam : ‖lam‖ = 1) :
    ‖x - lam‖ ^ 2 = 2 - 2 * ⟪x, lam⟫_ℝ := by
  rw [norm_sub_sq_real, hx, hlam]; ring

/-- Aggregate inner product of McCullagh outcome vectors weighted by `C` equals
`(1 / √2) * ∑ i, lam i * (rowWins C i - colLosses C i)`. -/
theorem sum_mul_inner_mcCullaghVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (lam : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, C i j * ⟪mcCullaghVec i j, lam⟫_ℝ =
      (1 / Real.sqrt 2) * ∑ i, lam i * (rowWins C i - colLosses C i) := by
  simp_rw [inner_mcCullaghVec_left]
  have hfactor : (∑ i, ∑ j, C i j * ((1 / Real.sqrt 2) * (lam i - lam j))) =
      (1 / Real.sqrt 2) * ∑ i, ∑ j, (C i j * lam i - C i j * lam j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfactor]; congr 1
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ C i j * lam j), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_comm _ (lam i)]
  rw [rowWins_def, colLosses_def, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]

/-- Aggregate squared Euclidean distance from McCullagh outcome vectors to a unit vector `lam`
for a competition matrix `C`. -/
theorem sum_mul_sq_norm_sub_mcCullaghVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : IsCompetitionMatrix C) {lam : EuclideanSpace ℝ ι}
    (hlam : ‖lam‖ = 1) :
    ∑ i, ∑ j, C i j * ‖mcCullaghVec i j - lam‖ ^ 2 =
      2 * (∑ i, ∑ j, C i j) - 2 * ∑ i, ∑ j, C i j * ⟪mcCullaghVec i j, lam⟫_ℝ := by
  have hcongr : (∑ i, ∑ j, C i j * ‖mcCullaghVec i j - lam‖ ^ 2) =
      ∑ i, ∑ j, (2 * C i j - 2 * (C i j * ⟪mcCullaghVec i j, lam⟫_ℝ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [hC.diag_zero i]; ring
    · rw [sq_norm_sub_eq_of_norm_eq_one (norm_mcCullaghVec hij) hlam]; ring
  rw [hcongr]; simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Minimizing aggregate squared distance to McCullagh outcome vectors on the unit sphere is
equivalent to maximizing `∑ i, lam i * (rowWins C i - colLosses C i)`. -/
theorem sum_mul_sq_norm_sub_mcCullaghVec_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : IsCompetitionMatrix C) {lam₁ lam₂ : EuclideanSpace ℝ ι}
    (hlam₁ : ‖lam₁‖ = 1) (hlam₂ : ‖lam₂‖ = 1) :
    ∑ i, ∑ j, C i j * ‖mcCullaghVec i j - lam₁‖ ^ 2 ≤
        ∑ i, ∑ j, C i j * ‖mcCullaghVec i j - lam₂‖ ^ 2 ↔
      ∑ i, lam₂ i * (rowWins C i - colLosses C i) ≤
        ∑ i, lam₁ i * (rowWins C i - colLosses C i) := by
  rw [sum_mul_sq_norm_sub_mcCullaghVec hC hlam₁, sum_mul_sq_norm_sub_mcCullaghVec hC hlam₂,
    sum_mul_inner_mcCullaghVec, sum_mul_inner_mcCullaghVec]
  have hpos : 0 < 2 * (1 / Real.sqrt 2) := by positivity
  constructor <;> intro h <;> nlinarith

end GeometricMinimisation

end Papers.arxiv_2312_13619
