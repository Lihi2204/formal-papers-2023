module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iain Burge, Michel Barbeau, Joaquin
   Garcia-Alfaro, "A Quantum Algorithm for Shapley Value Estimation", arXiv:2301.04727 (v4),
   https://arxiv.org/abs/2301.04727v4, DOI: https://doi.org/10.1109/QCE57702.2023.00024. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ColumnPermutedQR
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2301_04727.QuantumEstimation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Voting Game Oracle Circuit, Worked Example, and Section VII / Appendix Errata

Formalization of Section VII (`\label{sec:example}`, lines 751–845), Figure 3, and the Appendix
(`lines 1005–1058`) of Iain Burge, Michel Barbeau, and Joaquin Garcia-Alfaro, *Quantum Algorithms
for Shapley Value Calculation* (`arXiv:2301.04727v4`), using standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `votingThresholdIndicator`, `auxiliaryVoteTally`,
  `marginalContribution_weightedVotingGame_eq_indicator`,
  `marginalContribution_eq_votingThresholdIndicator_auxiliaryVoteTally`,
  `marginalContribution_weightedVotingGame_zero_or_one`,
  `isValidWMax_weightedVotingGame_one`, `utilityKet_weightedVotingGame_one`: deciding-vote
  threshold indicator $W'(\mathrm{Votes})$, auxiliary vote tally $\mathrm{Votes}(S_h)$,
  $W_{\max} = 1$ validity, and binary utility kets for weighted voting games.
- `VotingRegIndex`, `ctrlAddVoteGate`, `voteComparatorGate`, `votingTallyCircuit`,
  `votingUncomputeCircuit`, `votingGameOracleCircuit`, `votingGameOracleUncomputeCircuit`,
  `votingTallyCircuit_apply_zero`, `votingGameOracleCircuit_apply_zero`,
  `votingGameOracleUncomputeCircuit_apply_zero`: factored three-register `(Pl, Aux, Ut)`
  permutation-unitary oracle circuit from Figure 3 via
  `Matrix.permMatrixHom`, uncomputation, and matching `utilityKet`.
- `FourRegIndex`, `embedAuxZero`, `liftVotingOracle`, `psi2VoteTallyState`, `psi3WithAuxState`,
  `toEuclideanLin_liftVotingOracle_votingTallyCircuit_psi2State`,
  `toEuclideanLin_liftVotingOracle_votingGameOracleCircuit_psi2State`,
  `toEuclideanLin_liftVotingOracle_votingGameOracleUncomputeCircuit_psi2State`: four-register
  `(Pt, Pl, Aux, Ut)` embedding lifting `psi2State` through Figure 3 to `psi3State`.
- `coalitionOfIndex_*`, `auxiliaryVoteTally_chineseFood_zero`,
  `auxiliaryVoteTally_chineseFood_zero_msbSwap`, `quantumShapleyEstimator_chineseFoodGame_*_two`,
  `appendix_initialState_eq`, `appendix_step1_psi2State_msb`, `appendix_step2_tallyState_msb`,
  `appendix_step2_oracleState_msb`, `appendix_step2_uncompute_psi3State`,
  `qae_weightedVotingGame_query_complexity`, `chineseFoodGame_end_to_end_witness`: $\ell = 2$
  worked calculation, Appendix MSB circuit evolution, Section VII $O(\varepsilon^{-1})$ QAE, and
  joint non-vacuity witness.
- `sum_sq_trigWidth_two_ne_one`, `not_isNormalizedState_literalAppendixPsi2State`,
  `chineseFoodGame_zero_two_lt_midpoint_066165`: formal refutations of the missing $\sqrt{\cdot}$
  on $w_2(k)$ (`main.tex:1019, 1030, 1044`) and the `0.6617` rounding of $(12 - \sqrt{2})/16$
  (`main.tex:804, 1054`).

## Source correspondence & errata

- `main.tex`, Section VII (`\label{sec:example}`, lines 751–845),
  `Images/votingGameU_W.pdf` (Figure 3), and Appendix (lines 1005–1058).
- Erratum 1 (`main.tex:1019, 1030, 1044`): the Appendix writes $w_2(k)$ instead of
  $\sqrt{w_2(k)}$ in the prepared states; $\sum_{k=0}^3 w_2(k)^2 = 1 - \sqrt{2}/2 \ne 1$.
- Erratum 2 (`main.tex:804, 1054`): $\tilde{\Phi}_0(2) = \frac{12 - \sqrt{2}}{16} \approx
  0.66161165 < 0.66165$ rounds to `0.6616`, not `0.6617`.
-/

public section

namespace Papers.arxiv_2301_04727

open scoped Matrix Kronecker InnerProductSpace MeasureTheory ENNReal
open GameTheory MeasureTheory

/-! ### Section VII: Deciding-vote threshold indicator, validity, and binary utility kets -/

/-- The weighted voting deciding-vote threshold indicator $W'(\mathrm{Votes})$
(Section VII, lines 770–775): equals $1$ when $q - w_i \le \mathrm{Votes} < q$ and $0$
otherwise. -/
noncomputable def votingThresholdIndicator (q wi votes : ℝ) : ℝ :=
  if q - wi ≤ votes ∧ votes < q then 1 else 0

lemma votingThresholdIndicator_def (q wi votes : ℝ) :
    votingThresholdIndicator q wi votes =
      if q - wi ≤ votes ∧ votes < q then 1 else 0 := by rfl

@[simp] lemma votingThresholdIndicator_eq_one_iff (q wi votes : ℝ) :
    votingThresholdIndicator q wi votes = 1 ↔ q - wi ≤ votes ∧ votes < q := by
  by_cases h : q - wi ≤ votes ∧ votes < q <;> simp [votingThresholdIndicator_def, h]

@[simp] lemma votingThresholdIndicator_eq_zero_iff (q wi votes : ℝ) :
    votingThresholdIndicator q wi votes = 0 ↔ ¬ (q - wi ≤ votes ∧ votes < q) := by
  by_cases h : q - wi ≤ votes ∧ votes < q <;> simp [votingThresholdIndicator_def, h]

lemma votingThresholdIndicator_zero_or_one (q wi votes : ℝ) :
    votingThresholdIndicator q wi votes = 0 ∨ votingThresholdIndicator q wi votes = 1 := by
  rw [votingThresholdIndicator_def]; split_ifs <;> simp

lemma votingThresholdIndicator_nonneg (q wi votes : ℝ) :
    0 ≤ votingThresholdIndicator q wi votes := by
  rw [votingThresholdIndicator_def]; split_ifs <;> norm_num

lemma votingThresholdIndicator_le_one (q wi votes : ℝ) :
    votingThresholdIndicator q wi votes ≤ 1 := by
  rw [votingThresholdIndicator_def]; split_ifs <;> norm_num

/-- Auxiliary register vote tally $\mathrm{Votes}(S_h) = \sum_{j \in S_h} w_j$ for coalition
$S_h \subseteq F \setminus \{i\}$ encoded by $h \in \{0, \dots, 2^n - 1\}$
(Section VII, line 766 and Figure 3). -/
noncomputable def auxiliaryVoteTally {n : ℕ} (w : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (h : Fin (2 ^ n)) : ℝ :=
  ∑ j ∈ coalitionOfIndex i h, w j

lemma auxiliaryVoteTally_def {n : ℕ} (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (h : Fin (2 ^ n)) :
    auxiliaryVoteTally w i h = ∑ j ∈ coalitionOfIndex i h, w j := by rfl

private lemma sum_coalitionOfIndex_eq_sum_testBit {n : ℕ} {β : Type*} [AddCommMonoid β]
    (g : Fin (n + 1) → β) (i : Fin (n + 1)) (h : Fin (2 ^ n)) :
    ∑ x ∈ coalitionOfIndex i h, g x =
      ∑ j : Fin n, if h.val.testBit j.val then g (i.succAbove j) else 0 := by
  have h1 : ∑ x ∈ coalitionOfIndex i h, g x = ∑ j ∈ bitSupport n h, g (i.succAbove j) :=
    Finset.sum_map (bitSupport n h) (succAboveEmbedding i) g
  have h2 : ∑ j ∈ bitSupport n h, g (i.succAbove j) =
      ∑ j : Fin n, if j ∈ bitSupport n h then g (i.succAbove j) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mem_bitSupport]

/-- Bitwise decomposition of `auxiliaryVoteTally w i h` matching the controlled $+w_j$ gates in
Figure 3. -/
theorem auxiliaryVoteTally_eq_sum_testBit {n : ℕ} (w : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (h : Fin (2 ^ n)) :
    auxiliaryVoteTally w i h =
      ∑ j : Fin n, if h.val.testBit j.val then w (i.succAbove j) else 0 := by
  rw [auxiliaryVoteTally_def, sum_coalitionOfIndex_eq_sum_testBit]

/-- For a weighted voting game with $w_i \ge 0$ and $S \subseteq F \setminus \{i\}$, player
$i$'s marginal contribution equals $W'\!\left(\sum_{j \in S} w_j\right)$
(Section VII, lines 765–775). -/
theorem marginalContribution_weightedVotingGame_eq_indicator {α : Type*} [DecidableEq α]
    (w : α → ℝ) {q : ℝ} (hq : 0 < q) {i : α} (hwi : 0 ≤ w i) {S : Finset α} (hiS : i ∉ S) :
    marginalContribution (weightedVotingGame w q hq) i S =
      votingThresholdIndicator q (w i) (∑ j ∈ S, w j) := by
  rw [marginalContribution_def, weightedVotingGame_apply, weightedVotingGame_apply,
    votingThresholdIndicator_def, Finset.sum_insert hiS]
  by_cases hS : q ≤ ∑ j ∈ S, w j
  · have hSi : q ≤ w i + ∑ j ∈ S, w j := by linarith
    have hnot : ¬ (q - w i ≤ ∑ j ∈ S, w j ∧ ∑ j ∈ S, w j < q) := fun h ↦ not_lt.mpr hS h.2
    simp only [hSi, hS, hnot, ↓reduceIte, sub_self]
  · have hlt : ∑ j ∈ S, w j < q := lt_of_not_ge hS
    by_cases hSi : q ≤ w i + ∑ j ∈ S, w j
    · have h1 : q - w i ≤ ∑ j ∈ S, w j := by linarith
      simp only [hSi, hS, h1, hlt, and_self, ↓reduceIte, sub_zero]
    · have hnot : ¬ (q - w i ≤ ∑ j ∈ S, w j ∧ ∑ j ∈ S, w j < q) :=
        fun h ↦ hSi (by linarith [h.1])
      simp only [hSi, hS, hnot, ↓reduceIte, sub_self]

/-- Characterization of the weighted-voting marginal contribution on coalition index $h$ via
`auxiliaryVoteTally` and `votingThresholdIndicator`. -/
theorem marginalContribution_eq_votingThresholdIndicator_auxiliaryVoteTally {n : ℕ}
    (w : Fin (n + 1) → ℝ) {q : ℝ} (hq : 0 < q) {i : Fin (n + 1)} (hwi : 0 ≤ w i)
    (h : Fin (2 ^ n)) :
    marginalContribution (weightedVotingGame w q hq) i (coalitionOfIndex i h) =
      votingThresholdIndicator q (w i) (auxiliaryVoteTally w i h) :=
  marginalContribution_weightedVotingGame_eq_indicator w hq hwi (notMem_coalitionOfIndex i h)

/-- Every marginal contribution of player $i$ with $w_i \ge 0$ in a weighted voting game is $0$
or $1$ (Section VII, line 777). -/
theorem marginalContribution_weightedVotingGame_zero_or_one {α : Type*} [DecidableEq α]
    (w : α → ℝ) {q : ℝ} (hq : 0 < q) {i : α} (hwi : 0 ≤ w i) (S : Finset α) :
    marginalContribution (weightedVotingGame w q hq) i S = 0 ∨
      marginalContribution (weightedVotingGame w q hq) i S = 1 := by
  by_cases hiS : i ∈ S
  · left; rw [marginalContribution_def, Finset.insert_eq_of_mem hiS, sub_self]
  · rw [marginalContribution_weightedVotingGame_eq_indicator w hq hwi hiS]
    exact votingThresholdIndicator_zero_or_one q (w i) (∑ j ∈ S, w j)

/-- Validity of $W_{\max} = 1$ for any weighted voting game with $w_i \ge 0$
(Section VII, line 778). -/
theorem isValidWMax_weightedVotingGame_one {n : ℕ} (w : Fin (n + 1) → ℝ) {q : ℝ} (hq : 0 < q)
    {i : Fin (n + 1)} (hwi : 0 ≤ w i) :
    IsValidWMax (weightedVotingGame w q hq) i 1 := by
  rw [isValidWMax_iff]
  refine ⟨zero_lt_one, fun S _ ↦ ?_⟩
  rcases marginalContribution_weightedVotingGame_zero_or_one w hq hwi S with h0 | h1
  · rw [h0, abs_zero]; exact zero_le_one
  · rw [h1, abs_one]

/-- For $W_{\max} = 1$ in a weighted voting game with $w_i \ge 0$, the binary utility ket in
`EuclideanSpace ℂ (Fin 2)` simplifies to $(1 - \hat{W}(h))|0\rangle + \hat{W}(h)|1\rangle$
(Section VII, line 781). -/
theorem utilityKet_weightedVotingGame_one {n : ℕ} (w : Fin (n + 1) → ℝ) {q : ℝ} (hq : 0 < q)
    {i : Fin (n + 1)} (hwi : 0 ≤ w i) (h : Fin (2 ^ n)) :
    utilityKet (weightedVotingGame w q hq) i 1 h =
      (1 - (normalizedMarginal (weightedVotingGame w q hq) i 1 h : ℂ)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        (normalizedMarginal (weightedVotingGame w q hq) i 1 h : ℂ) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  have hmc : normalizedMarginal (weightedVotingGame w q hq) i 1 h = 0 ∨
      normalizedMarginal (weightedVotingGame w q hq) i 1 h = 1 := by
    rw [normalizedMarginal_def, div_one]
    exact marginalContribution_weightedVotingGame_zero_or_one w hq hwi (coalitionOfIndex i h)
  ext u
  rw [utilityKet_def]
  rcases hmc with h0 | h1
  · rw [h0]; fin_cases u <;> simp
  · rw [h1]; fin_cases u <;> simp

/-- Computational-basis ket form of `utilityKet_weightedVotingGame_one`: the utility ket equals
$|1\rangle$ when $q - w_i \le \mathrm{Votes}(S_h) < q$ and $|0\rangle$ otherwise. -/
theorem utilityKet_weightedVotingGame_one_eq_single {n : ℕ} (w : Fin (n + 1) → ℝ) {q : ℝ}
    (hq : 0 < q) {i : Fin (n + 1)} (hwi : 0 ≤ w i) (h : Fin (2 ^ n)) :
    utilityKet (weightedVotingGame w q hq) i 1 h =
      EuclideanSpace.single
        (if q - w i ≤ auxiliaryVoteTally w i h ∧ auxiliaryVoteTally w i h < q
          then (1 : Fin 2) else 0)
        (1 : ℂ) := by
  rw [utilityKet_weightedVotingGame_one w hq hwi h, normalizedMarginal_def, div_one,
    marginalContribution_eq_votingThresholdIndicator_auxiliaryVoteTally w hq hwi h,
    votingThresholdIndicator_def]
  split_ifs with hcond <;> ext u <;> fin_cases u <;> simp

/-! ### Figure 3: Explicit permutation-unitary circuit -/

/-- Joint register index `(Pl, Aux, Ut)` for the Figure 3 voting oracle circuit on
$n$ player qubits, an auxiliary sum register of capacity $K$, and one utility qubit. -/
abbrev VotingRegIndex (n K : ℕ) : Type := Fin (2 ^ n) × Fin K × Fin 2

private lemma star_permMatrixHom {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    star (Matrix.permMatrixHom (R := ℂ) σ) = Matrix.permMatrixHom (R := ℂ) σ⁻¹ := by
  rw [Matrix.permMatrixHom_apply, Matrix.permMatrixHom_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, inv_inv]

private lemma permMatrixHom_apply_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (r c : ι) :
    (Matrix.permMatrixHom (R := ℂ) σ) r c = if r = σ c then 1 else 0 := by
  rw [Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp only [Option.mem_def, Option.some.injEq, Equiv.Perm.inv_def, Equiv.symm_apply_eq]

private lemma toEuclideanLin_permMatrixHom_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (x : ι) :
    (Matrix.permMatrixHom (R := ℂ) σ).toEuclideanLin (EuclideanSpace.single x (1 : ℂ)) =
      EuclideanSpace.single (σ x) (1 : ℂ) := by
  rw [Matrix.toLpLin_apply]
  have hsingle : (EuclideanSpace.single x (1 : ℂ)).ofLp = Pi.single x (1 : ℂ) := by
    ext y; simp [PiLp.single_apply, Pi.single_apply]
  rw [hsingle, Matrix.permMatrixHom_mulVec]
  ext y
  simp only [Function.comp_apply, PiLp.single_apply, Pi.single_apply, Equiv.Perm.inv_def,
    Equiv.symm_apply_eq]

/-- Reversible controlled modular adder permutation on `(Pl, Aux, Ut)`: when bit $j$ of $h$ is
$1$, adds $\mathrm{wt} \pmod K$ to the auxiliary register while preserving $h$ and $u$. -/
def ctrlAddVotePerm (n K : ℕ) [NeZero K] (j : Fin n) (wt : ℕ) :
    Equiv.Perm (VotingRegIndex n K) where
  toFun p := (p.1, if p.1.val.testBit j.val then p.2.1 + Fin.ofNat K wt else p.2.1, p.2.2)
  invFun p := (p.1, if p.1.val.testBit j.val then p.2.1 - Fin.ofNat K wt else p.2.1, p.2.2)
  left_inv p := by rcases p with ⟨h, a, u⟩; cases hb : h.val.testBit j.val <;> simp [hb]
  right_inv p := by rcases p with ⟨h, a, u⟩; cases hb : h.val.testBit j.val <;> simp [hb]

@[simp]
lemma ctrlAddVotePerm_apply (n K : ℕ) [NeZero K] (j : Fin n) (wt : ℕ) (h : Fin (2 ^ n))
    (a : Fin K) (u : Fin 2) :
    ctrlAddVotePerm n K j wt (h, a, u) =
      (h, if h.val.testBit j.val then a + Fin.ofNat K wt else a, u) := by rfl

lemma ctrlAddVotePerm_inv_apply (n K : ℕ) [NeZero K] (j : Fin n) (wt : ℕ) (h : Fin (2 ^ n))
    (a : Fin K) (u : Fin 2) :
    (ctrlAddVotePerm n K j wt)⁻¹ (h, a, u) =
      (h, if h.val.testBit j.val then a - Fin.ofNat K wt else a, u) := by rfl

/-- Reversible comparator gate $U'_W$ permutation on `(Pl, Aux, Ut)` (Figure 3): flips the
utility qubit `u ↦ 1 - u` iff $q \le a + w_i \land a < q$, preserving `Pl` and `Aux`. -/
def voteComparatorPerm (n K q wi : ℕ) : Equiv.Perm (VotingRegIndex n K) where
  toFun p := (p.1, p.2.1, if q ≤ p.2.1.val + wi ∧ p.2.1.val < q then 1 - p.2.2 else p.2.2)
  invFun p := (p.1, p.2.1, if q ≤ p.2.1.val + wi ∧ p.2.1.val < q then 1 - p.2.2 else p.2.2)
  left_inv p := by
    rcases p with ⟨h, a, u⟩; dsimp only
    by_cases hc : q ≤ a.val + wi ∧ a.val < q
    · simp only [hc, and_self, ↓reduceIte]; fin_cases u <;> rfl
    · simp only [hc, ↓reduceIte]
  right_inv p := by
    rcases p with ⟨h, a, u⟩; dsimp only
    by_cases hc : q ≤ a.val + wi ∧ a.val < q
    · simp only [hc, and_self, ↓reduceIte]; fin_cases u <;> rfl
    · simp only [hc, ↓reduceIte]

@[simp]
lemma voteComparatorPerm_apply (n K q wi : ℕ) (h : Fin (2 ^ n)) (a : Fin K) (u : Fin 2) :
    voteComparatorPerm n K q wi (h, a, u) =
      (h, a, if q ≤ a.val + wi ∧ a.val < q then 1 - u else u) := by rfl

/-- Controlled-$+w$ adder gate on `VotingRegIndex n K` via `Matrix.permMatrixHom`. -/
noncomputable def ctrlAddVoteGate (n K : ℕ) [NeZero K] (j : Fin n) (wt : ℕ) :
    Matrix (VotingRegIndex n K) (VotingRegIndex n K) ℂ :=
  Matrix.permMatrixHom (ctrlAddVotePerm n K j wt)

lemma ctrlAddVoteGate_def (n K : ℕ) [NeZero K] (j : Fin n) (wt : ℕ) :
    ctrlAddVoteGate n K j wt = Matrix.permMatrixHom (ctrlAddVotePerm n K j wt) := by rfl

theorem ctrlAddVoteGate_mem_unitaryGroup (n K : ℕ) [NeZero K] (j : Fin n) (wt : ℕ) :
    ctrlAddVoteGate n K j wt ∈ Matrix.unitaryGroup (VotingRegIndex n K) ℂ :=
  Matrix.permMatrixHom_mem_unitaryGroup _

/-- Vote-comparator gate $U'_W$ on `VotingRegIndex n K` (Figure 3) via `Matrix.permMatrixHom`. -/
noncomputable def voteComparatorGate (n K q wi : ℕ) :
    Matrix (VotingRegIndex n K) (VotingRegIndex n K) ℂ :=
  Matrix.permMatrixHom (voteComparatorPerm n K q wi)

lemma voteComparatorGate_def (n K q wi : ℕ) :
    voteComparatorGate n K q wi = Matrix.permMatrixHom (voteComparatorPerm n K q wi) := by rfl

theorem voteComparatorGate_mem_unitaryGroup (n K q wi : ℕ) :
    voteComparatorGate n K q wi ∈ Matrix.unitaryGroup (VotingRegIndex n K) ℂ :=
  Matrix.permMatrixHom_mem_unitaryGroup _

/-- Permutation realizing the first half of Figure 3 (`main.tex:791, 1025`): controlled $+w_j$
adders over $j \ne i$ computing $\mathrm{Votes}(S_h)$ into `Aux`. -/
def votingTallyPerm {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (K : ℕ) [NeZero K] :
    Equiv.Perm (VotingRegIndex n K) :=
  ((List.finRange n).map fun j ↦ ctrlAddVotePerm n K j (w (i.succAbove j))).prod

/-- Uncomputation permutation running the inverse controlled $+w_j$ adders in reverse order. -/
def votingUncomputePerm {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (K : ℕ) [NeZero K] :
    Equiv.Perm (VotingRegIndex n K) :=
  ((List.finRange n).reverse.map fun j ↦ (ctrlAddVotePerm n K j (w (i.succAbove j)))⁻¹).prod

/-- First half of the Figure 3 voting-game oracle circuit (`main.tex:791, 1025`): controlled
$+w_j$ adders over $j \ne i$ up to and excluding $U'_W$. -/
noncomputable def votingTallyCircuit {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (K : ℕ) [NeZero K] :
    Matrix (VotingRegIndex n K) (VotingRegIndex n K) ℂ :=
  ((List.finRange n).map fun j ↦ ctrlAddVoteGate n K j (w (i.succAbove j))).prod

lemma votingTallyCircuit_def {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (K : ℕ) [NeZero K] :
    votingTallyCircuit w i K =
      ((List.finRange n).map fun j ↦ ctrlAddVoteGate n K j (w (i.succAbove j))).prod := by rfl

/-- Reverse-order inverse controlled $+w_j$ adder product uncomputing `Aux`. -/
noncomputable def votingUncomputeCircuit {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (K : ℕ) [NeZero K] :
    Matrix (VotingRegIndex n K) (VotingRegIndex n K) ℂ :=
  ((List.finRange n).reverse.map
    fun j ↦ star (ctrlAddVoteGate n K j (w (i.succAbove j)))).prod

lemma votingUncomputeCircuit_def {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (K : ℕ) [NeZero K] :
    votingUncomputeCircuit w i K =
      ((List.finRange n).reverse.map
        fun j ↦ star (ctrlAddVoteGate n K j (w (i.succAbove j)))).prod := by rfl

/-- `votingTallyCircuit` is unitary for every choice of weights and register size $K$. -/
theorem votingTallyCircuit_mem_unitaryGroup {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (K : ℕ) [NeZero K] :
    votingTallyCircuit w i K ∈ Matrix.unitaryGroup (VotingRegIndex n K) ℂ := by
  rw [votingTallyCircuit_def]
  refine Submonoid.list_prod_mem _ fun M hM ↦ ?_
  rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
  exact ctrlAddVoteGate_mem_unitaryGroup n K j (w (i.succAbove j))

/-- `votingUncomputeCircuit` is unitary. -/
theorem votingUncomputeCircuit_mem_unitaryGroup {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (K : ℕ) [NeZero K] :
    votingUncomputeCircuit w i K ∈ Matrix.unitaryGroup (VotingRegIndex n K) ℂ := by
  rw [votingUncomputeCircuit_def]
  refine Submonoid.list_prod_mem _ fun M hM ↦ ?_
  rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
  exact Unitary.star_mem (ctrlAddVoteGate_mem_unitaryGroup n K j (w (i.succAbove j)))

/-- Full Figure 3 voting-game oracle circuit: controlled $+w_j$
adders over $j \neq i$ (`votingTallyCircuit`) followed by the comparator $U'_W$. -/
noncomputable def votingGameOracleCircuit {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (q K : ℕ) [NeZero K] :
    Matrix (VotingRegIndex n K) (VotingRegIndex n K) ℂ :=
  voteComparatorGate n K q (w i) * votingTallyCircuit w i K

lemma votingGameOracleCircuit_def {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (q K : ℕ)
    [NeZero K] :
    votingGameOracleCircuit w i q K =
      voteComparatorGate n K q (w i) * votingTallyCircuit w i K := by rfl

/-- Uncomputed Figure 3 voting-game oracle circuit: runs `votingGameOracleCircuit` and then
applies `votingUncomputeCircuit` so `Aux` returns to $|0\rangle_{\mathrm{Aux}}$. -/
noncomputable def votingGameOracleUncomputeCircuit {n : ℕ} (w : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) (q K : ℕ) [NeZero K] :
    Matrix (VotingRegIndex n K) (VotingRegIndex n K) ℂ :=
  votingUncomputeCircuit w i K * votingGameOracleCircuit w i q K

lemma votingGameOracleUncomputeCircuit_def {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (q K : ℕ) [NeZero K] :
    votingGameOracleUncomputeCircuit w i q K =
      votingUncomputeCircuit w i K * votingGameOracleCircuit w i q K := by rfl

/-- `votingGameOracleCircuit` is unitary for every choice of weights, threshold, and register size
$K$. -/
theorem votingGameOracleCircuit_mem_unitaryGroup {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (q K : ℕ) [NeZero K] :
    votingGameOracleCircuit w i q K ∈ Matrix.unitaryGroup (VotingRegIndex n K) ℂ :=
  Submonoid.mul_mem _ (voteComparatorGate_mem_unitaryGroup n K q (w i))
    (votingTallyCircuit_mem_unitaryGroup w i K)

/-- `votingGameOracleUncomputeCircuit` is unitary. -/
theorem votingGameOracleUncomputeCircuit_mem_unitaryGroup {n : ℕ} (w : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) (q K : ℕ) [NeZero K] :
    votingGameOracleUncomputeCircuit w i q K ∈ Matrix.unitaryGroup (VotingRegIndex n K) ℂ :=
  Submonoid.mul_mem _ (votingUncomputeCircuit_mem_unitaryGroup w i K)
    (votingGameOracleCircuit_mem_unitaryGroup w i q K)

private lemma fin_ofNat_add {K : ℕ} [NeZero K] (a b : ℕ) :
    Fin.ofNat K (a + b) = Fin.ofNat K a + Fin.ofNat K b := by
  ext; simp [Fin.val_add, Nat.add_mod]

private lemma list_prod_ctrlAddVotePerm (n K : ℕ) [NeZero K] (wt : Fin n → ℕ)
    (L : List (Fin n)) (h : Fin (2 ^ n)) (a : Fin K) (u : Fin 2) :
    (L.map fun j ↦ ctrlAddVotePerm n K j (wt j)).prod (h, a, u) =
      (h, a + Fin.ofNat K (L.map fun j ↦ if h.val.testBit j.val then wt j else 0).sum, u) := by
  induction L with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, ctrlAddVotePerm_apply,
      List.sum_cons, fin_ofNat_add]
    cases hb : h.val.testBit j.val
    · simp
    · simp only [↓reduceIte]; abel_nf

private lemma list_prod_inv_ctrlAddVotePerm (n K : ℕ) [NeZero K] (wt : Fin n → ℕ)
    (L : List (Fin n)) (h : Fin (2 ^ n)) (a : Fin K) (u : Fin 2) :
    (L.map fun j ↦ (ctrlAddVotePerm n K j (wt j))⁻¹).prod (h, a, u) =
      (h, a - Fin.ofNat K (L.map fun j ↦ if h.val.testBit j.val then wt j else 0).sum, u) := by
  induction L with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih,
      ctrlAddVotePerm_inv_apply, List.sum_cons, fin_ofNat_add]
    cases hb : h.val.testBit j.val
    · simp
    · simp only [↓reduceIte]; abel_nf

private lemma list_prod_ctrlAddVotePerm_fst (n K : ℕ) [NeZero K] (wt : Fin n → ℕ)
    (L : List (Fin n)) (p : VotingRegIndex n K) :
    ((L.map fun j ↦ ctrlAddVotePerm n K j (wt j)).prod p).1 = p.1 := by
  rcases p with ⟨h, a, u⟩; rw [list_prod_ctrlAddVotePerm]

private lemma list_prod_inv_ctrlAddVotePerm_fst (n K : ℕ) [NeZero K] (wt : Fin n → ℕ)
    (L : List (Fin n)) (p : VotingRegIndex n K) :
    ((L.map fun j ↦ (ctrlAddVotePerm n K j (wt j))⁻¹).prod p).1 = p.1 := by
  rcases p with ⟨h, a, u⟩; rw [list_prod_inv_ctrlAddVotePerm]

private lemma nat_sum_coalitionOfIndex_eq_list_sum {n : ℕ} (w : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) (h : Fin (2 ^ n)) :
    ((List.finRange n).map
        fun j ↦ if h.val.testBit j.val then w (i.succAbove j) else 0).sum =
      ∑ j ∈ coalitionOfIndex i h, w j := by
  rw [← List.ofFn_eq_map, List.sum_ofFn, sum_coalitionOfIndex_eq_sum_testBit]

private lemma nat_sum_coalitionOfIndex_lt {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    {K : ℕ} (hK : ∑ j : Fin n, w (i.succAbove j) < K) (h : Fin (2 ^ n)) :
    ∑ j ∈ coalitionOfIndex i h, w j < K := by
  rw [← nat_sum_coalitionOfIndex_eq_list_sum, ← List.ofFn_eq_map, List.sum_ofFn]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦ ?_) hK
  split_ifs <;> omega

private lemma votingTallyCircuit_eq_permMatrixHom {n : ℕ} (w : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) (K : ℕ) [NeZero K] :
    votingTallyCircuit w i K = Matrix.permMatrixHom (R := ℂ) (votingTallyPerm w i K) := by
  rw [votingTallyCircuit_def, votingTallyPerm, map_list_prod, List.map_map]; rfl

private lemma votingUncomputeCircuit_eq_permMatrixHom {n : ℕ} (w : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) (K : ℕ) [NeZero K] :
    votingUncomputeCircuit w i K = Matrix.permMatrixHom (R := ℂ) (votingUncomputePerm w i K) := by
  rw [votingUncomputeCircuit_def, votingUncomputePerm, map_list_prod]
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply, ctrlAddVoteGate_def, star_permMatrixHom]

private lemma votingGameOracleCircuit_eq_permMatrixHom {n : ℕ} (w : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) (q K : ℕ) [NeZero K] :
    votingGameOracleCircuit w i q K =
      Matrix.permMatrixHom (R := ℂ)
        (voteComparatorPerm n K q (w i) * votingTallyPerm w i K) := by
  rw [votingGameOracleCircuit_def, voteComparatorGate_def, votingTallyCircuit_eq_permMatrixHom,
    ← map_mul]

private lemma votingGameOracleUncomputeCircuit_eq_permMatrixHom {n : ℕ} (w : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) (q K : ℕ) [NeZero K] :
    votingGameOracleUncomputeCircuit w i q K =
      Matrix.permMatrixHom (R := ℂ)
        (votingUncomputePerm w i K * (voteComparatorPerm n K q (w i) * votingTallyPerm w i K)) := by
  rw [votingGameOracleUncomputeCircuit_def, votingUncomputeCircuit_eq_permMatrixHom,
    votingGameOracleCircuit_eq_permMatrixHom, ← map_mul]

private lemma nat_votes_cond_iff (q wi votes : ℕ) :
    (q ≤ votes + wi ∧ votes < q) ↔
      ((q : ℝ) - (wi : ℝ) ≤ (votes : ℝ) ∧ (votes : ℝ) < (q : ℝ)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (q : ℝ) ≤ (votes : ℝ) + (wi : ℝ) := by exact_mod_cast h1
    exact ⟨by linarith, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : (q : ℝ) ≤ (votes : ℝ) + (wi : ℝ) := by linarith
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2⟩

private lemma votingTallyPerm_apply_zero {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (K : ℕ) [NeZero K] (h : Fin (2 ^ n)) :
    votingTallyPerm w i K (h, (0 : Fin K), (0 : Fin 2)) =
      (h, Fin.ofNat K (∑ j ∈ coalitionOfIndex i h, w j), (0 : Fin 2)) := by
  rw [votingTallyPerm, list_prod_ctrlAddVotePerm, nat_sum_coalitionOfIndex_eq_list_sum, zero_add]

/-- Action of the first half of Figure 3 `votingTallyCircuit` on computational basis state
$|h\rangle_{\mathrm{Pl}} |0\rangle_{\mathrm{Aux}} |0\rangle_{\mathrm{Ut}}$: computes the modular
vote tally $\mathrm{Votes}(S_h) \pmod K$ into `Aux` while leaving `Pl` and `Ut` unchanged. -/
theorem votingTallyCircuit_apply_zero {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (K : ℕ) [NeZero K] (h : Fin (2 ^ n)) :
    (votingTallyCircuit w i K).toEuclideanLin
        (EuclideanSpace.single (h, (0 : Fin K), (0 : Fin 2)) (1 : ℂ)) =
      EuclideanSpace.single
        (h, Fin.ofNat K (∑ j ∈ coalitionOfIndex i h, w j), (0 : Fin 2)) (1 : ℂ) := by
  rw [votingTallyCircuit_eq_permMatrixHom, toEuclideanLin_permMatrixHom_single,
    votingTallyPerm_apply_zero]

/-- Action of the Figure 3 circuit `votingGameOracleCircuit` on computational basis state
$|h\rangle_{\mathrm{Pl}} |0\rangle_{\mathrm{Aux}} |0\rangle_{\mathrm{Ut}}$ when
$\sum_{j \ne i} w_j < K$: computes $\mathrm{Votes}(S_h)$ into `Aux` and writes
$W'(\mathrm{Votes}(S_h))$ into `Ut`. -/
theorem votingGameOracleCircuit_apply_zero {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    {q K : ℕ} [NeZero K] (hK : ∑ j : Fin n, w (i.succAbove j) < K) (h : Fin (2 ^ n)) :
    let votes : ℕ := ∑ j ∈ coalitionOfIndex i h, w j
    (votingGameOracleCircuit w i q K).toEuclideanLin
        (EuclideanSpace.single (h, (0 : Fin K), (0 : Fin 2)) (1 : ℂ)) =
      EuclideanSpace.single
        (h, Fin.ofNat K votes, if q ≤ votes + w i ∧ votes < q then (1 : Fin 2) else 0)
        (1 : ℂ) := by
  intro votes
  have hval : (Fin.ofNat K votes : ℕ) = votes := by
    rw [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (nat_sum_coalitionOfIndex_lt w i hK h)
  rw [votingGameOracleCircuit_eq_permMatrixHom, toEuclideanLin_permMatrixHom_single,
    Equiv.Perm.mul_apply, votingTallyPerm_apply_zero, voteComparatorPerm_apply, hval]
  simp only [sub_zero]
  rfl

/-- Exact equivalence between the Figure 3 utility output bit and `marginalContribution = 1`
in the associated real weighted voting game. -/
theorem votingGameOracleCircuit_utBit_eq_one_iff {n : ℕ} (w : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) {q : ℕ} (hq : 0 < (q : ℝ)) (h : Fin (2 ^ n)) :
    (let votes : ℕ := ∑ j ∈ coalitionOfIndex i h, w j
      if q ≤ votes + w i ∧ votes < q then (1 : Fin 2) else 0) = 1 ↔
      marginalContribution (weightedVotingGame (fun x ↦ (w x : ℝ)) (q : ℝ) hq)
        i (coalitionOfIndex i h) = 1 := by
  dsimp only
  rw [marginalContribution_eq_votingThresholdIndicator_auxiliaryVoteTally _ hq
      (Nat.cast_nonneg _) h,
    votingThresholdIndicator_eq_one_iff, auxiliaryVoteTally_def]
  have hcast :
      (∑ j ∈ coalitionOfIndex i h, (w j : ℝ)) = ((∑ j ∈ coalitionOfIndex i h, w j : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast, ← nat_votes_cond_iff q (w i) (∑ j ∈ coalitionOfIndex i h, w j)]
  split_ifs with hs
  · exact iff_of_true rfl hs
  · exact iff_of_false (by decide) hs

/-- Action of the uncomputed Figure 3 circuit `votingGameOracleUncomputeCircuit` on
$|h\rangle_{\mathrm{Pl}} |0\rangle_{\mathrm{Aux}} |0\rangle_{\mathrm{Ut}}$: restores `Aux` to
$|0\rangle_{\mathrm{Aux}}$ while retaining the deciding-vote bit on `Ut`. -/
theorem votingGameOracleUncomputeCircuit_apply_zero {n : ℕ} (w : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) {q K : ℕ} [NeZero K] (hK : ∑ j : Fin n, w (i.succAbove j) < K)
    (h : Fin (2 ^ n)) :
    let votes : ℕ := ∑ j ∈ coalitionOfIndex i h, w j
    (votingGameOracleUncomputeCircuit w i q K).toEuclideanLin
        (EuclideanSpace.single (h, (0 : Fin K), (0 : Fin 2)) (1 : ℂ)) =
      EuclideanSpace.single
        (h, (0 : Fin K), if q ≤ votes + w i ∧ votes < q then (1 : Fin 2) else 0)
        (1 : ℂ) := by
  intro votes
  have hsum_eq := nat_sum_coalitionOfIndex_eq_list_sum w i h
  have hrev_eq :
      ((List.finRange n).reverse.map
          fun j ↦ if h.val.testBit j.val then w (i.succAbove j) else 0).sum = votes := by
    rw [List.map_reverse, List.sum_reverse, hsum_eq]
  have hval : (Fin.ofNat K votes : ℕ) = votes := by
    rw [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (nat_sum_coalitionOfIndex_lt w i hK h)
  rw [votingGameOracleUncomputeCircuit_eq_permMatrixHom, toEuclideanLin_permMatrixHom_single,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, votingTallyPerm_apply_zero,
    voteComparatorPerm_apply, hval, votingUncomputePerm, list_prod_inv_ctrlAddVotePerm,
    hrev_eq, sub_self]
  simp only [sub_zero]

/-- Coordinate matching between `votingGameOracleUncomputeCircuit` on
$|h\rangle|0\rangle|0\rangle$ and `utilityKet` on `Pl × Ut`. -/
theorem votingGameOracleUncomputeCircuit_apply_zero_eq_utilityKet {n : ℕ} (w : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) {q K : ℕ} [NeZero K] (hq : 0 < (q : ℝ))
    (hK : ∑ j : Fin n, w (i.succAbove j) < K) (h : Fin (2 ^ n))
    (h' : Fin (2 ^ n)) (a' : Fin K) (u' : Fin 2) :
    ((votingGameOracleUncomputeCircuit w i q K).toEuclideanLin
        (EuclideanSpace.single (h, (0 : Fin K), (0 : Fin 2)) (1 : ℂ))).ofLp (h', a', u') =
      if h' = h ∧ a' = 0 then
        (utilityKet (weightedVotingGame (fun x ↦ (w x : ℝ)) (q : ℝ) hq) i 1 h).ofLp u'
      else 0 := by
  rw [votingGameOracleUncomputeCircuit_apply_zero w i hK h,
    utilityKet_weightedVotingGame_one_eq_single _ hq (Nat.cast_nonneg _) h]
  have haux :
      auxiliaryVoteTally (fun x ↦ (w x : ℝ)) i h =
        ((∑ j ∈ coalitionOfIndex i h, w j : ℕ) : ℝ) := by
    rw [auxiliaryVoteTally_def]; push_cast; rfl
  have hcond := nat_votes_cond_iff q (w i) (∑ j ∈ coalitionOfIndex i h, w j)
  rw [← haux] at hcond
  by_cases hha : h' = h ∧ a' = 0
  · rcases hha with ⟨rfl, rfl⟩
    simp only [↓reduceIte, PiLp.single_apply, Prod.mk.injEq, true_and]
    by_cases hc : q ≤ (∑ j ∈ coalitionOfIndex i h', w j) + w i ∧
        (∑ j ∈ coalitionOfIndex i h', w j) < q
    · have hc' := hcond.mp hc; simp only [hc, hc']
    · have hc' : ¬ _ := fun x ↦ hc (hcond.mpr x); simp only [hc, hc', ↓reduceIte]
  · simp only [hha, ↓reduceIte, PiLp.single_apply, Prod.mk.injEq]
    exact ite_eq_right_iff.mpr fun ⟨hh, ha, _⟩ ↦ False.elim (hha ⟨hh, ha⟩)

/-! ### Four-register embedding `(Pt, Pl, Aux, Ut)` bridging `psi2State` and `psi3State` -/

/-- Joint four-register computational basis `Fin (2 ^ ℓ) × Fin (2 ^ n) × Fin K × Fin 2` for
`(Pt, Pl, Aux, Ut)` (`FourRegIndex ℓ n K = Fin (2 ^ ℓ) × VotingRegIndex n K`). -/
abbrev FourRegIndex (ℓ n K : ℕ) : Type := Fin (2 ^ ℓ) × Fin (2 ^ n) × Fin K × Fin 2

/-- Embed a three-register `(Pt, Pl, Ut)` state into `(Pt, Pl, Aux, Ut)` with `Aux = |0⟩`. -/
noncomputable def embedAuxZero {ℓ n K : ℕ} [NeZero K]
    (ψ : EuclideanSpace ℂ (ThreeRegIndex ℓ n)) : EuclideanSpace ℂ (FourRegIndex ℓ n K) :=
  WithLp.toLp 2 fun ⟨k, h, a, u⟩ ↦ if a = 0 then ψ.ofLp (k, h, u) else 0

lemma embedAuxZero_def {ℓ n K : ℕ} [NeZero K] (ψ : EuclideanSpace ℂ (ThreeRegIndex ℓ n)) :
    embedAuxZero (K := K) ψ =
      WithLp.toLp 2 fun ⟨k, h, a, u⟩ ↦ if a = 0 then ψ.ofLp (k, h, u) else 0 := by rfl

@[simp]
lemma embedAuxZero_apply {ℓ n K : ℕ} [NeZero K] (ψ : EuclideanSpace ℂ (ThreeRegIndex ℓ n))
    (k : Fin (2 ^ ℓ)) (h : Fin (2 ^ n)) (a : Fin K) (u : Fin 2) :
    (embedAuxZero (K := K) ψ).ofLp (k, h, a, u) = if a = 0 then ψ.ofLp (k, h, u) else 0 := by
  rfl

theorem norm_embedAuxZero {ℓ n K : ℕ} [NeZero K]
    (ψ : EuclideanSpace ℂ (ThreeRegIndex ℓ n)) :
    ‖embedAuxZero (K := K) ψ‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  change (∑ x : FourRegIndex ℓ n K, ‖(embedAuxZero (K := K) ψ).ofLp x‖ ^ 2) =
    ∑ y : ThreeRegIndex ℓ n, ‖ψ.ofLp y‖ ^ 2
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Fin K)
    (fun a _ ha ↦ Finset.sum_eq_zero fun u _ ↦ by simp [ha])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  exact Finset.sum_congr rfl fun u _ ↦ by simp

theorem isNormalizedState_embedAuxZero {ℓ n K : ℕ} [NeZero K]
    {ψ : EuclideanSpace ℂ (ThreeRegIndex ℓ n)} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.IsNormalizedState (embedAuxZero (K := K) ψ) := by
  rw [QuantumInformation.isNormalizedState_iff, norm_embedAuxZero]
  exact (QuantumInformation.isNormalizedState_iff _).mp hψ

/-- Lift a `(Pl, Aux, Ut)` circuit `U` to `(Pt, Pl, Aux, Ut)` as `I_Pt ⊗ U`. -/
noncomputable def liftVotingOracle (ℓ : ℕ) {n K : ℕ}
    (U : Matrix (VotingRegIndex n K) (VotingRegIndex n K) ℂ) :
    Matrix (FourRegIndex ℓ n K) (FourRegIndex ℓ n K) ℂ :=
  (1 : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℂ) ⊗ₖ U

lemma liftVotingOracle_def (ℓ : ℕ) {n K : ℕ}
    (U : Matrix (VotingRegIndex n K) (VotingRegIndex n K) ℂ) :
    liftVotingOracle ℓ U = (1 : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℂ) ⊗ₖ U := by rfl

theorem liftVotingOracle_mem_unitaryGroup (ℓ : ℕ) {n K : ℕ}
    {U : Matrix (VotingRegIndex n K) (VotingRegIndex n K) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (VotingRegIndex n K) ℂ) :
    liftVotingOracle ℓ U ∈ Matrix.unitaryGroup (FourRegIndex ℓ n K) ℂ := by
  rw [liftVotingOracle_def, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.mul_one]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  rw [hU, Matrix.one_kronecker_one]

/-- Intermediate four-register state after the vote-tally half of Figure 3 (`votingTallyCircuit`):
stores `Fin.ofNat K (∑ j ∈ coalitionOfIndex i h, w j)` in `Aux` with `Ut = |0⟩`. -/
noncomputable def psi2VoteTallyState {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (ℓ K : ℕ) [NeZero K] : EuclideanSpace ℂ (FourRegIndex ℓ n K) :=
  WithLp.toLp 2 fun ⟨k, h, a, u⟩ ↦
    if a = Fin.ofNat K (∑ j ∈ coalitionOfIndex i h, w j) ∧ u = 0 then
      ((Real.sqrt (trigWidth ℓ k.val *
        betaIntegrand n (bitCount n h) (trigSample ℓ k.val)) : ℝ) : ℂ)
    else 0

@[simp]
lemma psi2VoteTallyState_apply {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (ℓ K : ℕ) [NeZero K] (k : Fin (2 ^ ℓ)) (h : Fin (2 ^ n)) (a : Fin K) (u : Fin 2) :
    (psi2VoteTallyState w i ℓ K).ofLp (k, h, a, u) =
      if a = Fin.ofNat K (∑ j ∈ coalitionOfIndex i h, w j) ∧ u = 0 then
        ((Real.sqrt (trigWidth ℓ k.val *
          betaIntegrand n (bitCount n h) (trigSample ℓ k.val)) : ℝ) : ℂ)
      else 0 := by rfl

/-- Intermediate four-register state after the full Figure 3 oracle (`votingGameOracleCircuit`)
before uncomputing `Aux`. -/
noncomputable def psi3WithAuxState {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (q ℓ K : ℕ) [NeZero K] : EuclideanSpace ℂ (FourRegIndex ℓ n K) :=
  WithLp.toLp 2 fun ⟨k, h, a, u⟩ ↦
    let votes := ∑ j ∈ coalitionOfIndex i h, w j
    if a = Fin.ofNat K votes ∧
        u = (if q ≤ votes + w i ∧ votes < q then (1 : Fin 2) else 0) then
      ((Real.sqrt (trigWidth ℓ k.val *
        betaIntegrand n (bitCount n h) (trigSample ℓ k.val)) : ℝ) : ℂ)
    else 0

@[simp]
lemma psi3WithAuxState_apply {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (q ℓ K : ℕ) [NeZero K] (k : Fin (2 ^ ℓ)) (h : Fin (2 ^ n)) (a : Fin K) (u : Fin 2) :
    (psi3WithAuxState w i q ℓ K).ofLp (k, h, a, u) =
      let votes := ∑ j ∈ coalitionOfIndex i h, w j
      if a = Fin.ofNat K votes ∧
          u = (if q ≤ votes + w i ∧ votes < q then (1 : Fin 2) else 0) then
        ((Real.sqrt (trigWidth ℓ k.val *
          betaIntegrand n (bitCount n h) (trigSample ℓ k.val)) : ℝ) : ℂ)
      else 0 := by rfl

private lemma toEuclideanLin_liftVotingOracle_perm_psi2State {ℓ n K : ℕ} [NeZero K]
    (σ : Equiv.Perm (VotingRegIndex n K)) (hfst : ∀ p : VotingRegIndex n K, (σ p).1 = p.1)
    (k' : Fin (2 ^ ℓ)) (h' : Fin (2 ^ n)) (a' : Fin K) (u' : Fin 2) :
    ((liftVotingOracle ℓ (Matrix.permMatrixHom (R := ℂ) σ)).toEuclideanLin
        (embedAuxZero (psi2State ℓ n))).ofLp (k', h', a', u') =
      if (h', a', u') = σ (h', (0 : Fin K), (0 : Fin 2)) then
        ((Real.sqrt (trigWidth ℓ k'.val *
          betaIntegrand n (bitCount n h') (trigSample ℓ k'.val)) : ℝ) : ℂ)
      else 0 := by
  rw [Matrix.toLpLin_apply 2 2]
  change (∑ y : FourRegIndex ℓ n K,
      liftVotingOracle ℓ (Matrix.permMatrixHom (R := ℂ) σ) (k', h', a', u') y *
        (embedAuxZero (psi2State ℓ n)).ofLp y) = _
  have hinv_fst : ∀ p : VotingRegIndex n K, (σ⁻¹ p).1 = p.1 := fun p ↦ by
    have := hfst (σ⁻¹ p)
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
    exact this.symm
  rw [Finset.sum_eq_single (k', σ⁻¹ (h', a', u')) (fun ⟨k, h, a, u⟩ _ hy ↦ ?_)
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  · rw [liftVotingOracle_def, Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul,
      permMatrixHom_apply_entry, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
      ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), one_mul, embedAuxZero_apply]
    have hcond : ((σ⁻¹ (h', a', u')).2.1 = 0 ∧ (σ⁻¹ (h', a', u')).2.2 = 0) ↔
        (h', a', u') = σ (h', (0 : Fin K), (0 : Fin 2)) := by
      have hprod : (σ⁻¹ (h', a', u') = (h', (0 : Fin K), (0 : Fin 2))) ↔
          (h', a', u') = σ (h', (0 : Fin K), (0 : Fin 2)) := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      rw [← hprod]
      constructor
      · rintro ⟨ha, hu⟩; exact Prod.ext (hinv_fst (h', a', u')) (Prod.ext ha hu)
      · intro heq; simp [heq]
    by_cases h0 : (σ⁻¹ (h', a', u')).2.1 = 0 ∧ (σ⁻¹ (h', a', u')).2.2 = 0
    · have h0' := hcond.mp h0
      rw [h0', Equiv.symm_apply_apply]
      simp only [↓reduceIte, psi2State_apply]
    · have h0' : ¬ (h', a', u') = σ (h', (0 : Fin K), (0 : Fin 2)) := fun hc ↦ h0 (hcond.mpr hc)
      simp only [h0', ↓reduceIte, psi2State_apply]
      split_ifs with ha hu
      · exact False.elim (h0 ⟨ha, hu⟩)
      · rfl
      · rfl
  · rw [liftVotingOracle_def, Matrix.kronecker_apply, Matrix.one_apply]
    by_cases hk : k' = k
    · subst hk
      have hne : (h, a, u) ≠ σ⁻¹ (h', a', u') := fun heq ↦ hy (congrArg (k', ·) heq)
      have hne' : (h', a', u') ≠ σ (h, a, u) := by
        intro heq; apply hne
        rw [Equiv.Perm.inv_def]
        exact ((Equiv.symm_apply_eq σ).mpr heq).symm
      simp [permMatrixHom_apply_entry, hne']
    · simp [hk]

/-- Lifting the first half of Figure 3 (`votingTallyCircuit`) maps `embedAuxZero (psi2State ℓ n)`
to the intermediate vote-tally state `psi2VoteTallyState`. -/
theorem toEuclideanLin_liftVotingOracle_votingTallyCircuit_psi2State {n : ℕ}
    (w : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (ℓ K : ℕ) [NeZero K] :
    (liftVotingOracle ℓ (votingTallyCircuit w i K)).toEuclideanLin
        (embedAuxZero (psi2State ℓ n)) = psi2VoteTallyState w i ℓ K := by
  ext ⟨k', h', a', u'⟩
  rw [votingTallyCircuit_eq_permMatrixHom,
    toEuclideanLin_liftVotingOracle_perm_psi2State (votingTallyPerm w i K)
      (fun p ↦ list_prod_ctrlAddVotePerm_fst n K (fun j ↦ w (i.succAbove j)) _ p)]
  rw [votingTallyPerm_apply_zero, psi2VoteTallyState_apply]
  simp only [Prod.mk.injEq, true_and]

/-- Lifting `votingGameOracleCircuit` maps `embedAuxZero (psi2State ℓ n)` to `psi3WithAuxState`
(when $\sum_{j \ne i} w_j < K$). -/
theorem toEuclideanLin_liftVotingOracle_votingGameOracleCircuit_psi2State {n : ℕ}
    (w : Fin (n + 1) → ℕ) (i : Fin (n + 1)) {q K : ℕ} [NeZero K]
    (hK : ∑ j : Fin n, w (i.succAbove j) < K) (ℓ : ℕ) :
    (liftVotingOracle ℓ (votingGameOracleCircuit w i q K)).toEuclideanLin
        (embedAuxZero (psi2State ℓ n)) = psi3WithAuxState w i q ℓ K := by
  ext ⟨k', h', a', u'⟩
  rw [votingGameOracleCircuit_eq_permMatrixHom, toEuclideanLin_liftVotingOracle_perm_psi2State _
    (fun p ↦ by
      rw [Equiv.Perm.mul_apply, voteComparatorPerm_apply]
      exact list_prod_ctrlAddVotePerm_fst n K (fun j ↦ w (i.succAbove j)) _ p)]
  have hval : (Fin.ofNat K (∑ j ∈ coalitionOfIndex i h', w j) : ℕ) =
      ∑ j ∈ coalitionOfIndex i h', w j := by
    rw [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (nat_sum_coalitionOfIndex_lt w i hK h')
  rw [Equiv.Perm.mul_apply, votingTallyPerm_apply_zero, voteComparatorPerm_apply, hval,
    psi3WithAuxState_apply]
  simp only [sub_zero, Prod.mk.injEq, true_and]

/-- **Four-register Figure 3 bridge theorem**: lifting the uncomputed Figure 3 voting-game oracle
`votingGameOracleUncomputeCircuit` to `(Pt, Pl, Aux, Ut)` maps `embedAuxZero (psi2State ℓ n)`
exactly to `embedAuxZero (psi3State (weightedVotingGame (fun x ↦ (w x : ℝ)) q hq) i 1 ℓ)`. -/
theorem toEuclideanLin_liftVotingOracle_votingGameOracleUncomputeCircuit_psi2State {n : ℕ}
    (w : Fin (n + 1) → ℕ) (i : Fin (n + 1)) {q K : ℕ} [NeZero K] (hq : 0 < (q : ℝ))
    (hK : ∑ j : Fin n, w (i.succAbove j) < K) (ℓ : ℕ) :
    (liftVotingOracle ℓ (votingGameOracleUncomputeCircuit w i q K)).toEuclideanLin
        (embedAuxZero (psi2State ℓ n)) =
      embedAuxZero
        (psi3State (weightedVotingGame (fun x ↦ (w x : ℝ)) (q : ℝ) hq) i 1 ℓ) := by
  ext ⟨k', h', a', u'⟩
  rw [votingGameOracleUncomputeCircuit_eq_permMatrixHom,
    toEuclideanLin_liftVotingOracle_perm_psi2State _
      (fun p ↦ by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, votingUncomputePerm,
          list_prod_inv_ctrlAddVotePerm_fst, voteComparatorPerm_apply]
        exact list_prod_ctrlAddVotePerm_fst n K (fun j ↦ w (i.succAbove j)) _ p)]
  have hsum_eq := nat_sum_coalitionOfIndex_eq_list_sum w i h'
  have hrev_eq :
      ((List.finRange n).reverse.map
          fun j ↦ if h'.val.testBit j.val then w (i.succAbove j) else 0).sum =
        ∑ j ∈ coalitionOfIndex i h', w j := by
    rw [List.map_reverse, List.sum_reverse, hsum_eq]
  have hval : (Fin.ofNat K (∑ j ∈ coalitionOfIndex i h', w j) : ℕ) =
      ∑ j ∈ coalitionOfIndex i h', w j := by
    rw [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (nat_sum_coalitionOfIndex_lt w i hK h')
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, votingTallyPerm_apply_zero,
    voteComparatorPerm_apply, hval, votingUncomputePerm, list_prod_inv_ctrlAddVotePerm,
    hrev_eq, sub_self, embedAuxZero_apply]
  have haux :
      auxiliaryVoteTally (fun x ↦ (w x : ℝ)) i h' =
        ((∑ j ∈ coalitionOfIndex i h', w j : ℕ) : ℝ) := by
    rw [auxiliaryVoteTally_def]; push_cast; rfl
  have hcond := nat_votes_cond_iff q (w i) (∑ j ∈ coalitionOfIndex i h', w j)
  rw [← haux] at hcond
  have hut := utilityKet_weightedVotingGame_one_eq_single
    (fun x ↦ (w x : ℝ)) hq (i := i) (Nat.cast_nonneg (w i)) h'
  by_cases ha : a' = 0
  · subst ha
    simp only [sub_zero, Prod.mk.injEq, true_and, ↓reduceIte, psi3State_apply]
    rw [hut]
    by_cases hc : q ≤ (∑ j ∈ coalitionOfIndex i h', w j) + w i ∧
        (∑ j ∈ coalitionOfIndex i h', w j) < q
    · have hc' := hcond.mp hc
      simp only [hc, hc', PiLp.single_apply]
      fin_cases u' <;> simp
    · have hc' : ¬ _ := fun x ↦ hc (hcond.mpr x)
      simp only [hc, hc', ↓reduceIte, PiLp.single_apply]
      fin_cases u' <;> simp
  · simp [ha, Prod.mk.injEq]

/-! ### Section VII & Appendix: `chineseFoodGame` at $\ell = 2$ and basis ordering -/

lemma coalitionOfIndex_zero_zero : coalitionOfIndex (0 : Fin 3) 0 = ∅ := by decide
lemma coalitionOfIndex_zero_one : coalitionOfIndex (0 : Fin 3) 1 = {1} := by decide
lemma coalitionOfIndex_zero_two : coalitionOfIndex (0 : Fin 3) 2 = {2} := by decide
lemma coalitionOfIndex_zero_three : coalitionOfIndex (0 : Fin 3) 3 = {1, 2} := by decide

lemma coalitionOfIndex_one_zero : coalitionOfIndex (1 : Fin 3) 0 = ∅ := by decide
lemma coalitionOfIndex_one_one : coalitionOfIndex (1 : Fin 3) 1 = {0} := by decide
lemma coalitionOfIndex_one_two : coalitionOfIndex (1 : Fin 3) 2 = {2} := by decide
lemma coalitionOfIndex_one_three : coalitionOfIndex (1 : Fin 3) 3 = {0, 2} := by decide

lemma coalitionOfIndex_two_zero : coalitionOfIndex (2 : Fin 3) 0 = ∅ := by decide
lemma coalitionOfIndex_two_one : coalitionOfIndex (2 : Fin 3) 1 = {0} := by decide
lemma coalitionOfIndex_two_two : coalitionOfIndex (2 : Fin 3) 2 = {1} := by decide
lemma coalitionOfIndex_two_three : coalitionOfIndex (2 : Fin 3) 3 = {0, 1} := by decide

/-- Auxiliary vote tallies for Alice ($i = 0$) in `chineseFoodGame` under LSB bit ordering
(`bitSupport 2`): `0, 2, 1, 3` on $h = 0, 1, 2, 3$.

In the Appendix (`main.tex:1032–1035`), the two-qubit player ket $|b_1 b_2\rangle_{\mathrm{Pl}}$
places Bob ($w_1 = 2$) on the leftmost/MSB bit and Charley ($w_2 = 1$) on the rightmost/LSB bit,
corresponding to swapping basis labels $1 \leftrightarrow 2$ (`0, 1, 2, 3`); both conventions share
the exact same Hamming shell $H_1 = \{1, 2\}$ and give identical shell sums and estimators. -/
theorem auxiliaryVoteTally_chineseFood_zero :
    auxiliaryVoteTally chineseFoodWeights 0 0 = 0 ∧
      auxiliaryVoteTally chineseFoodWeights 0 1 = 2 ∧
      auxiliaryVoteTally chineseFoodWeights 0 2 = 1 ∧
      auxiliaryVoteTally chineseFoodWeights 0 3 = 3 := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [auxiliaryVoteTally_def, coalitionOfIndex_zero_zero, coalitionOfIndex_zero_one,
    coalitionOfIndex_zero_two, coalitionOfIndex_zero_three, Finset.sum_empty,
    Finset.sum_singleton, Finset.sum_pair h12, chineseFoodWeights_one, chineseFoodWeights_two]
  norm_num

/-- Swapping basis labels `1 ↔ 2` maps the LSB `chineseFoodWeights` vote tallies `(0, 2, 1, 3)`
to the MSB Appendix tallies `(0, 1, 2, 3)` (`main.tex:1032–1035`) while preserving Hamming weight
`bitCount 2`. -/
theorem auxiliaryVoteTally_chineseFood_zero_msbSwap :
    let σ := Equiv.swap (1 : Fin (2 ^ 2)) 2
    (auxiliaryVoteTally chineseFoodWeights 0 (σ 0) = 0 ∧
      auxiliaryVoteTally chineseFoodWeights 0 (σ 1) = 1 ∧
      auxiliaryVoteTally chineseFoodWeights 0 (σ 2) = 2 ∧
      auxiliaryVoteTally chineseFoodWeights 0 (σ 3) = 3) ∧
      ∀ h : Fin (2 ^ 2), bitCount 2 (σ h) = bitCount 2 h := by
  intro σ
  have hvals := auxiliaryVoteTally_chineseFood_zero
  have hσ : σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1 ∧ σ 3 = 3 := by decide
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun h ↦ by fin_cases h <;> decide⟩
  · rw [hσ.1]; exact hvals.1
  · rw [hσ.2.1]; exact hvals.2.2.1
  · rw [hσ.2.2.1]; exact hvals.2.1
  · rw [hσ.2.2.2]; exact hvals.2.2.2

private lemma isValidWMax_chineseFoodGame_one_one : IsValidWMax chineseFoodGame 1 1 := by
  rw [isValidWMax_iff]
  refine ⟨zero_lt_one, fun S hS ↦ ?_⟩
  have hpow : (Finset.univ.erase (1 : Fin 3)).powerset = {∅, {0}, {2}, {0, 2}} := by decide
  have h01 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
  have h012 : insert (1 : Fin 3) ({0, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [hpow] at hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl <;> simp [marginalContribution_def, h01, h012]

private lemma isValidWMax_chineseFoodGame_two_one : IsValidWMax chineseFoodGame 2 1 := by
  rw [isValidWMax_iff]
  refine ⟨zero_lt_one, fun S hS ↦ ?_⟩
  have hpow : (Finset.univ.erase (2 : Fin 3)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  have h02 : insert (2 : Fin 3) ({0} : Finset (Fin 3)) = {0, 2} := by decide
  have h12 : insert (2 : Fin 3) ({1} : Finset (Fin 3)) = {1, 2} := by decide
  have h012 : insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = Finset.univ := by decide
  rw [hpow] at hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl <;> simp [marginalContribution_def, h02, h12, h012]

private lemma hammingShell_two_zero' : hammingShell 2 0 = {0} := by decide
private lemma hammingShell_two_one' : hammingShell 2 1 = {1, 2} := by decide
private lemma hammingShell_two_two' : hammingShell 2 2 = {3} := by decide

/-- Exact $\ell = 2$ quantum Shapley estimator for Alice ($i = 0$) in `chineseFoodGame`:
$\tilde{\Phi}_0(2) = \frac{12 - \sqrt{2}}{16}$ (Section VII, line 804 and Appendix, line 1054). -/
theorem quantumShapleyEstimator_chineseFoodGame_zero_two :
    quantumShapleyEstimator chineseFoodGame 0 1 2 = (12 - Real.sqrt 2) / 16 := by
  rw [quantumShapleyEstimator_eq_hammingSum isMonotonic_chineseFoodGame 0
    isValidWMax_chineseFoodGame_zero_one 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h12 : (1 : Fin (2 ^ 2)) ≠ 2 := by decide
  have hins3 : insert (0 : Fin 3) ({1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [hammingShell_two_zero', hammingShell_two_one', hammingShell_two_two',
    Finset.sum_singleton, Finset.sum_pair h12, Finset.sum_singleton,
    coalitionOfIndex_zero_zero, coalitionOfIndex_zero_one, coalitionOfIndex_zero_two,
    coalitionOfIndex_zero_three]
  simp only [Nat.reduceAdd, Fin.isValue, marginalContribution_def, insert_empty_eq,
    chineseFoodGame_singleton_zero, CooperativeGame.apply_empty, sub_self, mul_zero,
    chineseFoodGame_pair_zero_one, chineseFoodGame_singleton_one, sub_zero, mul_one,
    chineseFoodGame_pair_zero_two, chineseFoodGame_singleton_two, zero_add, hins3,
    chineseFoodGame_univ, chineseFoodGame_pair_one_two]
  rw [betaRiemannApprox_two_two_one, betaRiemannApprox_two_two_two]
  ring

/-- Exact $\ell = 2$ quantum Shapley estimator for Bob ($i = 1$) in `chineseFoodGame`:
$\tilde{\Phi}_1(2) = \frac{4 - \sqrt{2}}{16}$ (Section VII, line 804). -/
theorem quantumShapleyEstimator_chineseFoodGame_one_two :
    quantumShapleyEstimator chineseFoodGame 1 1 2 = (4 - Real.sqrt 2) / 16 := by
  rw [quantumShapleyEstimator_eq_hammingSum isMonotonic_chineseFoodGame 1
    isValidWMax_chineseFoodGame_one_one 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h12 : (1 : Fin (2 ^ 2)) ≠ 2 := by decide
  have hins1 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
  have hins3 : insert (1 : Fin 3) ({0, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [hammingShell_two_zero', hammingShell_two_one', hammingShell_two_two',
    Finset.sum_singleton, Finset.sum_pair h12, Finset.sum_singleton,
    coalitionOfIndex_one_zero, coalitionOfIndex_one_one, coalitionOfIndex_one_two,
    coalitionOfIndex_one_three]
  simp only [Nat.reduceAdd, Fin.isValue, marginalContribution_def, insert_empty_eq,
    chineseFoodGame_singleton_one, CooperativeGame.apply_empty, sub_self, mul_zero, hins1,
    chineseFoodGame_pair_zero_one, chineseFoodGame_singleton_zero, sub_zero, mul_one,
    chineseFoodGame_pair_one_two, chineseFoodGame_singleton_two, add_zero, zero_add, hins3,
    chineseFoodGame_univ, chineseFoodGame_pair_zero_two]
  rw [betaRiemannApprox_two_two_one]

/-- Exact $\ell = 2$ quantum Shapley estimator for Charley ($i = 2$) in `chineseFoodGame`:
$\tilde{\Phi}_2(2) = \frac{4 - \sqrt{2}}{16}$ (Section VII, line 804). -/
theorem quantumShapleyEstimator_chineseFoodGame_two_two :
    quantumShapleyEstimator chineseFoodGame 2 1 2 = (4 - Real.sqrt 2) / 16 := by
  rw [quantumShapleyEstimator_eq_hammingSum isMonotonic_chineseFoodGame 2
    isValidWMax_chineseFoodGame_two_one 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h12 : (1 : Fin (2 ^ 2)) ≠ 2 := by decide
  have hins1 : insert (2 : Fin 3) ({0} : Finset (Fin 3)) = {0, 2} := by decide
  have hins2 : insert (2 : Fin 3) ({1} : Finset (Fin 3)) = {1, 2} := by decide
  have hins3 : insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = Finset.univ := by decide
  rw [hammingShell_two_zero', hammingShell_two_one', hammingShell_two_two',
    Finset.sum_singleton, Finset.sum_pair h12, Finset.sum_singleton,
    coalitionOfIndex_two_zero, coalitionOfIndex_two_one, coalitionOfIndex_two_two,
    coalitionOfIndex_two_three]
  simp only [Nat.reduceAdd, Fin.isValue, marginalContribution_def, insert_empty_eq,
    chineseFoodGame_singleton_two, CooperativeGame.apply_empty, sub_self, mul_zero, hins1,
    chineseFoodGame_pair_zero_two, chineseFoodGame_singleton_zero, sub_zero, mul_one, hins2,
    chineseFoodGame_pair_one_two, chineseFoodGame_singleton_one, add_zero, zero_add, hins3,
    chineseFoodGame_univ, chineseFoodGame_pair_zero_one]
  rw [betaRiemannApprox_two_two_one]

private lemma sqrt_two_bounds_tight : 1.41408 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41424 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- Tight decimal bounds $0.66161 < \tilde{\Phi}_0(2) < 0.66162$. -/
theorem quantumShapleyEstimator_chineseFoodGame_zero_two_tight_bounds :
    0.66161 < quantumShapleyEstimator chineseFoodGame 0 1 2 ∧
      quantumShapleyEstimator chineseFoodGame 0 1 2 < 0.66162 := by
  rw [quantumShapleyEstimator_chineseFoodGame_zero_two]
  have ⟨hlo, hhi⟩ := sqrt_two_bounds_tight; constructor <;> linarith

/-- Decimal interval bounds $0.6616 < \tilde{\Phi}_0(2) < 0.6617$. -/
theorem quantumShapleyEstimator_chineseFoodGame_zero_two_bounds :
    0.6616 < quantumShapleyEstimator chineseFoodGame 0 1 2 ∧
      quantumShapleyEstimator chineseFoodGame 0 1 2 < 0.6617 := by
  have ⟨hlo, hhi⟩ := quantumShapleyEstimator_chineseFoodGame_zero_two_tight_bounds
  exact ⟨by linarith, by linarith⟩

/-- Tight decimal bounds $0.16161 < \tilde{\Phi}_1(2) < 0.16162$. -/
theorem quantumShapleyEstimator_chineseFoodGame_one_two_tight_bounds :
    0.16161 < quantumShapleyEstimator chineseFoodGame 1 1 2 ∧
      quantumShapleyEstimator chineseFoodGame 1 1 2 < 0.16162 := by
  rw [quantumShapleyEstimator_chineseFoodGame_one_two]
  have ⟨hlo, hhi⟩ := sqrt_two_bounds_tight; constructor <;> linarith

/-- Decimal interval bounds $0.1616 < \tilde{\Phi}_1(2) < 0.1617$. -/
theorem quantumShapleyEstimator_chineseFoodGame_one_two_bounds :
    0.1616 < quantumShapleyEstimator chineseFoodGame 1 1 2 ∧
      quantumShapleyEstimator chineseFoodGame 1 1 2 < 0.1617 := by
  have ⟨hlo, hhi⟩ := quantumShapleyEstimator_chineseFoodGame_one_two_tight_bounds
  exact ⟨by linarith, by linarith⟩

/-- Tight decimal bounds $0.16161 < \tilde{\Phi}_2(2) < 0.16162$. -/
theorem quantumShapleyEstimator_chineseFoodGame_two_two_tight_bounds :
    0.16161 < quantumShapleyEstimator chineseFoodGame 2 1 2 ∧
      quantumShapleyEstimator chineseFoodGame 2 1 2 < 0.16162 := by
  rw [quantumShapleyEstimator_chineseFoodGame_two_two]
  have ⟨hlo, hhi⟩ := sqrt_two_bounds_tight; constructor <;> linarith

/-- Decimal interval bounds $0.1616 < \tilde{\Phi}_2(2) < 0.1617$. -/
theorem quantumShapleyEstimator_chineseFoodGame_two_two_bounds :
    0.1616 < quantumShapleyEstimator chineseFoodGame 2 1 2 ∧
      quantumShapleyEstimator chineseFoodGame 2 1 2 < 0.1617 := by
  have ⟨hlo, hhi⟩ := quantumShapleyEstimator_chineseFoodGame_two_two_tight_bounds
  exact ⟨by linarith, by linarith⟩

/-! ### Section VII & Appendix errata: formal refutations -/

private lemma sin_sq_eq_half_sub_cos (θ : ℝ) :
    Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
  have h1 := Real.cos_two_mul' θ
  have h2 := Real.sin_sq_add_cos_sq θ
  linarith

private lemma trigPartition_two_vals :
    trigPartition 2 0 = 0 ∧ trigPartition 2 1 = (2 - Real.sqrt 2) / 4 ∧
      trigPartition 2 2 = 1 / 2 ∧ trigPartition 2 3 = (2 + Real.sqrt 2) / 4 ∧
      trigPartition 2 4 = 1 := by
  refine ⟨trigPartition_zero 2, ?_, ?_, ?_, trigPartition_two_pow 2⟩
  · rw [trigPartition_def, sin_sq_eq_half_sub_cos]
    have harg : 2 * (Real.pi * ((1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 + 1)) = Real.pi / 4 := by
      push_cast; ring
    rw [harg, Real.cos_pi_div_four]; ring
  · rw [trigPartition_def, sin_sq_eq_half_sub_cos]
    have harg : 2 * (Real.pi * ((2 : ℕ) : ℝ) / (2 : ℝ) ^ (2 + 1)) = Real.pi / 2 := by
      push_cast; ring
    rw [harg, Real.cos_pi_div_two]; ring
  · rw [trigPartition_def, sin_sq_eq_half_sub_cos]
    have harg : 2 * (Real.pi * ((3 : ℕ) : ℝ) / (2 : ℝ) ^ (2 + 1)) = Real.pi - Real.pi / 4 := by
      push_cast; ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four]; ring

private lemma trigWidth_two_vals :
    trigWidth 2 0 = (2 - Real.sqrt 2) / 4 ∧ trigWidth 2 1 = Real.sqrt 2 / 4 ∧
      trigWidth 2 2 = Real.sqrt 2 / 4 ∧ trigWidth 2 3 = (2 - Real.sqrt 2) / 4 := by
  have ⟨h0, h1, h2, h3, h4⟩ := trigPartition_two_vals
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [trigWidth_def]
  · rw [h1, h0]; ring
  · rw [h2, h1]; ring
  · rw [h3, h2]; ring
  · rw [h4, h3]; ring

/-- Refutation of the missing square root on $w_2(k)$ in the Appendix state displays
(`main.tex:1019, 1030, 1044`): summing $w_2(k)^2$ over $k \in \{0, 1, 2, 3\}$ gives
$(4 - 2\sqrt{2})/4 = 1 - \sqrt{2}/2 \ne 1$, whereas
$\sum_{k=0}^3 \left(\sqrt{w_2(k)}\right)^2 = 1$. -/
theorem sum_sq_trigWidth_two_ne_one :
    ∑ k ∈ Finset.range 4, (trigWidth 2 k) ^ 2 = 1 - Real.sqrt 2 / 2 ∧
      ∑ k ∈ Finset.range 4, (trigWidth 2 k) ^ 2 ≠ 1 := by
  have ⟨w0, w1, w2, w3⟩ := trigWidth_two_vals
  have hsum : ∑ k ∈ Finset.range 4, (trigWidth 2 k) ^ 2 = 1 - Real.sqrt 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [w0, w1, w2, w3]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * hsq
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Literal state written in `main.tex:1019` using $w_2(k)$ instead of $\sqrt{w_2(k)}$ on the
three-register space `ThreeRegIndex 2 2`. -/
noncomputable def literalAppendixPsi2State : EuclideanSpace ℂ (ThreeRegIndex 2 2) :=
  WithLp.toLp 2 fun ⟨k, h, u⟩ ↦
    if u = 0 then
      ((trigWidth 2 k.val *
        Real.sqrt (betaIntegrand 2 (bitCount 2 h) (trigSample 2 k.val)) : ℝ) : ℂ)
    else 0

lemma literalAppendixPsi2State_def :
    literalAppendixPsi2State = WithLp.toLp 2 fun ⟨k, h, u⟩ ↦
      if u = 0 then
        ((trigWidth 2 k.val *
          Real.sqrt (betaIntegrand 2 (bitCount 2 h) (trigSample 2 k.val)) : ℝ) : ℂ)
      else 0 := by
  rfl

/-- Refutation showing `literalAppendixPsi2State` (`main.tex:1019, 1030, 1044`) is not a
normalized quantum state: its squared norm equals $\sum_{k=0}^3 w_2(k)^2 = 1 - \sqrt{2}/2 \ne 1$. -/
theorem not_isNormalizedState_literalAppendixPsi2State :
    (∑ x : ThreeRegIndex 2 2, ‖literalAppendixPsi2State.ofLp x‖ ^ 2) = 1 - Real.sqrt 2 / 2 ∧
      ¬ QuantumInformation.IsNormalizedState literalAppendixPsi2State := by
  have hnormSq :
      (∑ x : ThreeRegIndex 2 2, ‖literalAppendixPsi2State.ofLp x‖ ^ 2) = 1 - Real.sqrt 2 / 2 := by
    rw [Fintype.sum_prod_type]
    have hk (k : Fin (2 ^ 2)) :
        (∑ y : Fin (2 ^ 2) × Fin 2, ‖literalAppendixPsi2State.ofLp (k, y)‖ ^ 2) =
          (trigWidth 2 k.val) ^ 2 := by
      have hterm (h : Fin (2 ^ 2)) :
          (∑ u : Fin 2, ‖literalAppendixPsi2State.ofLp (k, h, u)‖ ^ 2) =
            (trigWidth 2 k.val) ^ 2 * betaIntegrand 2 (bitCount 2 h) (trigSample 2 k.val) := by
        rw [Fin.sum_univ_two, literalAppendixPsi2State_def]
        simp only [Fin.isValue, ↓reduceIte, one_ne_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, Real.sq_sqrt (betaIntegrand_trigSample_nonneg 2 2 (bitCount 2 h) k.val)]
      rw [Fintype.sum_prod_type]
      simp_rw [hterm, ← Finset.mul_sum]
      have hbinom := add_pow (trigSample 2 k.val) (1 - trigSample 2 k.val) 2
      rw [add_sub_cancel, one_pow] at hbinom
      have hsum1 :
          (∑ h : Fin (2 ^ 2), betaIntegrand 2 (bitCount 2 h) (trigSample 2 k.val)) = 1 := by
        rw [← sum_hammingShell fun h ↦ betaIntegrand 2 (bitCount 2 h) (trigSample 2 k.val)]
        refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans hbinom.symm
        rw [Finset.sum_congr rfl fun h hh ↦ by rw [(mem_hammingShell h).mp hh],
          Finset.sum_const, card_hammingShell, nsmul_eq_mul, mul_comm, betaIntegrand_def]
      rw [hsum1, mul_one]
    simp_rw [hk, Fin.sum_univ_eq_sum_range (fun k ↦ (trigWidth 2 k) ^ 2)]
    exact sum_sq_trigWidth_two_ne_one.1
  refine ⟨hnormSq, fun hnorm ↦ ?_⟩
  have h1 : ‖literalAppendixPsi2State‖ ^ 2 = 1 := by
    rw [(QuantumInformation.isNormalizedState_iff _).mp hnorm, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h1
  exact sum_sq_trigWidth_two_ne_one.2 (by rw [sum_sq_trigWidth_two_ne_one.1, ← hnormSq, h1])

/-- Refutation of the `0.6617` rounding of $\tilde{\Phi}_0(2) = \frac{12 - \sqrt{2}}{16}$ in
Section VII (`main.tex:804`) and the Appendix (`main.tex:1054`): $\tilde{\Phi}_0(2) < 0.66165$
(since $\tilde{\Phi}_0(2) \in (0.66161, 0.66162)$), so it is strictly closer to `0.6616` than to
`0.6617`. -/
theorem chineseFoodGame_zero_two_lt_midpoint_066165 :
    quantumShapleyEstimator chineseFoodGame 0 1 2 < 0.66165 ∧
      |quantumShapleyEstimator chineseFoodGame 0 1 2 - 0.6616| <
        |quantumShapleyEstimator chineseFoodGame 0 1 2 - 0.6617| := by
  have ⟨hlo, hhi⟩ := quantumShapleyEstimator_chineseFoodGame_zero_two_tight_bounds
  refine ⟨by linarith, ?_⟩
  rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
  linarith

/-! ### Appendix step-by-step state verification (`main.tex:1007–1054`) and Section VII QAE -/

/-- Natural-number voting weights `(3, 2, 1)` for `chineseFoodGame`. -/
def chineseFoodNatWeights : Fin 3 → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 1

@[simp] lemma chineseFoodNatWeights_zero : chineseFoodNatWeights 0 = 3 := by rfl
@[simp] lemma chineseFoodNatWeights_one : chineseFoodNatWeights 1 = 2 := by rfl
@[simp] lemma chineseFoodNatWeights_two : chineseFoodNatWeights 2 = 1 := by rfl

lemma chineseFoodNatWeights_cast (j : Fin 3) :
    (chineseFoodNatWeights j : ℝ) = chineseFoodWeights j := by
  fin_cases j <;> norm_num

lemma weightedVotingGame_chineseFoodNatWeights_eq :
    weightedVotingGame (fun x ↦ (chineseFoodNatWeights x : ℝ)) ((4 : ℕ) : ℝ)
        (by norm_num) = chineseFoodGame := by
  ext S
  change weightedVotingGame (fun x ↦ (chineseFoodNatWeights x : ℝ)) ((4 : ℕ) : ℝ)
      (by norm_num) S = chineseFoodGame S
  rw [weightedVotingGame_apply]
  have hcast : ∀ j : Fin 3, ((chineseFoodNatWeights j : ℕ) : ℝ) = chineseFoodWeights j :=
    chineseFoodNatWeights_cast
  simp only [hcast]
  have hpow : S ∈ (Finset.univ : Finset (Fin 3)).powerset :=
    Finset.mem_powerset.mpr (Finset.subset_univ S)
  have hlist : (Finset.univ : Finset (Fin 3)).powerset =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, Finset.univ} := by decide
  rw [hlist] at hpow
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpow
  rcases hpow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Finset.sum_empty, chineseFoodGame_empty]; norm_num
  · rw [Finset.sum_singleton, chineseFoodWeights_zero, chineseFoodGame_singleton_zero]; norm_num
  · rw [Finset.sum_singleton, chineseFoodWeights_one, chineseFoodGame_singleton_one]; norm_num
  · rw [Finset.sum_singleton, chineseFoodWeights_two, chineseFoodGame_singleton_two]; norm_num
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    rw [Finset.sum_pair h01, chineseFoodWeights_zero, chineseFoodWeights_one,
      chineseFoodGame_pair_zero_one]
    norm_num
  · have h02 : (0 : Fin 3) ≠ 2 := by decide
    rw [Finset.sum_pair h02, chineseFoodWeights_zero, chineseFoodWeights_two,
      chineseFoodGame_pair_zero_two]
    norm_num
  · have h12 : (1 : Fin 3) ≠ 2 := by decide
    rw [Finset.sum_pair h12, chineseFoodWeights_one, chineseFoodWeights_two,
      chineseFoodGame_pair_one_two]
    norm_num
  · have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have h012 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rw [chineseFoodGame_univ, huniv, Finset.sum_insert h012, Finset.sum_pair h12,
      chineseFoodWeights_zero, chineseFoodWeights_one, chineseFoodWeights_two]
    norm_num

private lemma chineseFood_votes_lt_eight :
    ∑ j : Fin 2, chineseFoodNatWeights ((0 : Fin 3).succAbove j) < 8 := by decide

private lemma appendix_sum_collapse (k' : Fin (2 ^ 2)) (h' : Fin (2 ^ 2)) (a' : Fin 8)
    (u' : Fin 2) (f : Fin (2 ^ 2) → EuclideanSpace ℂ (FourRegIndex 2 2 8))
    (hf : ∀ k, k ≠ k' → (f k).ofLp (k', h', a', u') = 0) :
    (∑ k : Fin (2 ^ 2), ((Real.sqrt (trigWidth 2 k.val) : ℝ) : ℂ) • f k).ofLp (k', h', a', u') =
      ((Real.sqrt (trigWidth 2 k'.val) : ℝ) : ℂ) * (f k').ofLp (k', h', a', u') := by
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k'
    (fun k _ hk ↦ by simp [hf k hk]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp

private lemma chineseFood_votes_eq (h : Fin (2 ^ 2)) :
    ∑ j ∈ coalitionOfIndex (0 : Fin 3) h, chineseFoodNatWeights j =
      if h = 0 then 0 else if h = 1 then 2 else if h = 2 then 1 else 3 := by
  fin_cases h <;> decide

private lemma trigSample_two_one_sub_sq (k : Fin (2 ^ 2)) :
    Real.sqrt (trigWidth 2 k.val * (1 - trigSample 2 k.val) ^ 2) =
      Real.sqrt (trigWidth 2 k.val) * (1 - trigSample 2 k.val) := by
  rw [Real.sqrt_mul (trigWidth_nonneg k.isLt),
    Real.sqrt_sq (sub_nonneg.mpr (trigSample_le_one 2 k.val))]

private lemma trigSample_two_sq (k : Fin (2 ^ 2)) :
    Real.sqrt (trigWidth 2 k.val * trigSample 2 k.val ^ 2) =
      Real.sqrt (trigWidth 2 k.val) * trigSample 2 k.val := by
  rw [Real.sqrt_mul (trigWidth_nonneg k.isLt), Real.sqrt_sq (trigSample_nonneg 2 k.val)]

private lemma trigWidth_mul_betaIntegrand_one (k : Fin (2 ^ 2)) :
    Real.sqrt (trigWidth 2 k.val * (trigSample 2 k.val * (1 - trigSample 2 k.val))) =
      Real.sqrt (trigWidth 2 k.val) *
        Real.sqrt (trigSample 2 k.val * (1 - trigSample 2 k.val)) :=
  Real.sqrt_mul (trigWidth_nonneg k.isLt) _

/-- Appendix Step 0 (`main.tex:1012`): initial four-register state
$|00\rangle_{\mathrm{Pt}}|00\rangle_{\mathrm{Pl}}|000\rangle_{\mathrm{Aux}}|0\rangle_{\mathrm{Ut}}$
equals `embedAuxZero (psi0State 2 2)`. -/
theorem appendix_initialState_eq :
    embedAuxZero (psi0State 2 2) =
      EuclideanSpace.single ((0 : Fin (2 ^ 2)), (0 : Fin (2 ^ 2)), (0 : Fin 8), (0 : Fin 2))
        (1 : ℂ) := by
  ext ⟨k, h, a, u⟩
  rw [embedAuxZero_apply, psi0State_apply, PiLp.single_apply]
  by_cases ha : a = 0
  · subst ha; simp
  · simp [ha]

/-- Appendix Step 1 (`main.tex:1019–1021`, corrected with $\sqrt{w_2(k)}$): exact ket expansion
of `embedAuxZero (psi2State 2 2)` in MSB player-qubit order (`|00⟩, |01⟩, |10⟩, |11⟩`). -/
theorem appendix_step1_psi2State_msb :
    embedAuxZero (psi2State 2 2) =
      ∑ k : Fin (2 ^ 2), ((Real.sqrt (trigWidth 2 k.val) : ℝ) : ℂ) •
        (((1 - trigSample 2 k.val : ℝ) : ℂ) •
            EuclideanSpace.single (k, (0 : Fin (2 ^ 2)), (0 : Fin 8), (0 : Fin 2)) (1 : ℂ) +
          ((Real.sqrt (trigSample 2 k.val * (1 - trigSample 2 k.val)) : ℝ) : ℂ) •
            EuclideanSpace.single (k, (2 : Fin (2 ^ 2)), (0 : Fin 8), (0 : Fin 2)) (1 : ℂ) +
          ((Real.sqrt (trigSample 2 k.val * (1 - trigSample 2 k.val)) : ℝ) : ℂ) •
            EuclideanSpace.single (k, (1 : Fin (2 ^ 2)), (0 : Fin 8), (0 : Fin 2)) (1 : ℂ) +
          ((trigSample 2 k.val : ℝ) : ℂ) •
            EuclideanSpace.single (k, (3 : Fin (2 ^ 2)), (0 : Fin 8), (0 : Fin 2)) (1 : ℂ)) := by
  ext ⟨k', h', a', u'⟩
  rw [appendix_sum_collapse k' h' a' u' _ (fun k hk ↦ by simp [Ne.symm hk])]
  rw [embedAuxZero_apply, psi2State_apply]
  fin_cases h'
  · by_cases ha : a' = 0 <;> fin_cases u' <;>
      simp [ha, show bitCount 2 (0 : Fin (2 ^ 2)) = 0 by decide, trigSample_two_one_sub_sq]
  · by_cases ha : a' = 0 <;> fin_cases u' <;>
      simp [ha, show bitCount 2 (1 : Fin (2 ^ 2)) = 1 by decide,
        betaIntegrand_def, trigWidth_mul_betaIntegrand_one]
  · by_cases ha : a' = 0 <;> fin_cases u' <;>
      simp [ha, show bitCount 2 (2 : Fin (2 ^ 2)) = 1 by decide,
        betaIntegrand_def, trigWidth_mul_betaIntegrand_one]
  · by_cases ha : a' = 0 <;> fin_cases u' <;>
      simp [ha, show bitCount 2 (3 : Fin (2 ^ 2)) = 2 by decide, trigSample_two_sq]

/-- Appendix Step 2a (`main.tex:1024–1039`): applying the first half of Figure 3
(`votingTallyCircuit`) to `embedAuxZero (psi2State 2 2)` computes the vote tallies
`|000⟩, |001⟩, |010⟩, |011⟩` into `Aux` while keeping `Ut = |0⟩`. -/
theorem appendix_step2_tallyState_msb :
    (liftVotingOracle 2 (votingTallyCircuit chineseFoodNatWeights 0 8)).toEuclideanLin
        (embedAuxZero (psi2State 2 2)) =
      ∑ k : Fin (2 ^ 2), ((Real.sqrt (trigWidth 2 k.val) : ℝ) : ℂ) •
        (((1 - trigSample 2 k.val : ℝ) : ℂ) •
            EuclideanSpace.single (k, (0 : Fin (2 ^ 2)), (0 : Fin 8), (0 : Fin 2)) (1 : ℂ) +
          ((Real.sqrt (trigSample 2 k.val * (1 - trigSample 2 k.val)) : ℝ) : ℂ) •
            EuclideanSpace.single (k, (2 : Fin (2 ^ 2)), (1 : Fin 8), (0 : Fin 2)) (1 : ℂ) +
          ((Real.sqrt (trigSample 2 k.val * (1 - trigSample 2 k.val)) : ℝ) : ℂ) •
            EuclideanSpace.single (k, (1 : Fin (2 ^ 2)), (2 : Fin 8), (0 : Fin 2)) (1 : ℂ) +
          ((trigSample 2 k.val : ℝ) : ℂ) •
            EuclideanSpace.single (k, (3 : Fin (2 ^ 2)), (3 : Fin 8), (0 : Fin 2)) (1 : ℂ)) := by
  rw [toEuclideanLin_liftVotingOracle_votingTallyCircuit_psi2State]
  ext ⟨k', h', a', u'⟩
  rw [appendix_sum_collapse k' h' a' u' _ (fun k hk ↦ by simp [Ne.symm hk]),
    psi2VoteTallyState_apply, chineseFood_votes_eq h']
  have hnat1 : Fin.ofNat 8 1 = (1 : Fin 8) := rfl
  fin_cases h'
  · by_cases ha : a' = 0 <;> fin_cases u' <;>
      simp [ha, show bitCount 2 (0 : Fin (2 ^ 2)) = 0 by decide, trigSample_two_one_sub_sq]
  · by_cases ha : a' = 2 <;> fin_cases u' <;>
      simp [ha, show bitCount 2 (1 : Fin (2 ^ 2)) = 1 by decide,
        betaIntegrand_def, trigWidth_mul_betaIntegrand_one]
  · by_cases ha : a' = 1 <;> fin_cases u' <;>
      simp [-Fin.ofNat_eq_cast, ha, hnat1, show bitCount 2 (2 : Fin (2 ^ 2)) = 1 by decide,
        betaIntegrand_def, trigWidth_mul_betaIntegrand_one]
  · by_cases ha : a' = 3 <;> fin_cases u' <;>
      simp [ha, show bitCount 2 (3 : Fin (2 ^ 2)) = 2 by decide, trigSample_two_sq]

/-- Appendix Step 2b (`main.tex:1041–1052`): applying the full Figure 3 oracle
`votingGameOracleCircuit` to `embedAuxZero (psi2State 2 2)` writes Alice's deciding-vote bit
`0, 1, 1, 1` into `Ut` alongside `(Pl, Aux)`. -/
theorem appendix_step2_oracleState_msb :
    (liftVotingOracle 2 (votingGameOracleCircuit chineseFoodNatWeights 0 4 8)).toEuclideanLin
        (embedAuxZero (psi2State 2 2)) =
      ∑ k : Fin (2 ^ 2), ((Real.sqrt (trigWidth 2 k.val) : ℝ) : ℂ) •
        (((1 - trigSample 2 k.val : ℝ) : ℂ) •
            EuclideanSpace.single (k, (0 : Fin (2 ^ 2)), (0 : Fin 8), (0 : Fin 2)) (1 : ℂ) +
          ((Real.sqrt (trigSample 2 k.val * (1 - trigSample 2 k.val)) : ℝ) : ℂ) •
            EuclideanSpace.single (k, (2 : Fin (2 ^ 2)), (1 : Fin 8), (1 : Fin 2)) (1 : ℂ) +
          ((Real.sqrt (trigSample 2 k.val * (1 - trigSample 2 k.val)) : ℝ) : ℂ) •
            EuclideanSpace.single (k, (1 : Fin (2 ^ 2)), (2 : Fin 8), (1 : Fin 2)) (1 : ℂ) +
          ((trigSample 2 k.val : ℝ) : ℂ) •
            EuclideanSpace.single (k, (3 : Fin (2 ^ 2)), (3 : Fin 8), (1 : Fin 2)) (1 : ℂ)) := by
  rw [toEuclideanLin_liftVotingOracle_votingGameOracleCircuit_psi2State
    (hK := chineseFood_votes_lt_eight)]
  ext ⟨k', h', a', u'⟩
  rw [appendix_sum_collapse k' h' a' u' _ (fun k hk ↦ by simp [Ne.symm hk]),
    psi3WithAuxState_apply, chineseFood_votes_eq h']
  have hnat1 : Fin.ofNat 8 1 = (1 : Fin 8) := rfl
  fin_cases h'
  · by_cases ha : a' = 0 <;> fin_cases u' <;>
      simp [ha, show bitCount 2 (0 : Fin (2 ^ 2)) = 0 by decide, trigSample_two_one_sub_sq]
  · by_cases ha : a' = 2 <;> fin_cases u' <;>
      simp [ha, show bitCount 2 (1 : Fin (2 ^ 2)) = 1 by decide,
        betaIntegrand_def, trigWidth_mul_betaIntegrand_one]
  · by_cases ha : a' = 1 <;> fin_cases u' <;>
      simp [-Fin.ofNat_eq_cast, ha, hnat1, show bitCount 2 (2 : Fin (2 ^ 2)) = 1 by decide,
        betaIntegrand_def, trigWidth_mul_betaIntegrand_one]
  · by_cases ha : a' = 3 <;> fin_cases u' <;>
      simp [ha, show bitCount 2 (3 : Fin (2 ^ 2)) = 2 by decide, trigSample_two_sq]

/-- Appendix Step 2 uncomputed (`main.tex:1054`): uncomputing the Figure 3 oracle prepares
`embedAuxZero (psi3State chineseFoodGame 0 1 2)`, whose utility-qubit expectation equals
$(12 - \sqrt{2}) / 16$. -/
theorem appendix_step2_uncompute_psi3State :
    (liftVotingOracle 2
        (votingGameOracleUncomputeCircuit chineseFoodNatWeights 0 4 8)).toEuclideanLin
        (embedAuxZero (psi2State 2 2)) = embedAuxZero (psi3State chineseFoodGame 0 1 2) ∧
      utilityMeasurementExpectation chineseFoodGame 0 1 2 = (12 - Real.sqrt 2) / 16 := by
  have huncomp := toEuclideanLin_liftVotingOracle_votingGameOracleUncomputeCircuit_psi2State
    chineseFoodNatWeights 0 (q := 4) (by norm_num) chineseFood_votes_lt_eight 2
  rw [weightedVotingGame_chineseFoodNatWeights_eq] at huncomp
  refine ⟨huncomp, ?_⟩
  have hq := quantumShapleyEstimator_chineseFoodGame_zero_two
  rw [quantumShapleyEstimator_def, one_mul] at hq
  exact hq

/-- **Section VII $O(\varepsilon^{-1})$ QAE complexity for weighted voting games**
(`main.tex:778, 839–841`): since $W_{\max} = 1$, using $\ell = \lceil \log_2 \lceil a n \rceil
\rceil$ and $M = \max(1, \lceil (2\pi + \pi^2) / \varepsilon \rceil) = O(\varepsilon^{-1})$
oracle/Grover iterations achieves total error $\le \pi / (2a) + \varepsilon$ with probability
$\ge 8 / \pi^2$. -/
theorem qae_weightedVotingGame_query_complexity {n : ℕ} (w : Fin (n + 1) → ℝ)
    (hw : ∀ j : Fin (n + 1), 0 ≤ w j) {q a ε : ℝ} (hq : 0 < q) (ha : 0 < a) (hε : 0 < ε)
    (i : Fin (n + 1)) :
    let G := weightedVotingGame w q hq
    let ℓ : ℕ := Nat.clog 2 ⌈a * (n : ℝ)⌉₊
    let M : ℕ := max 1 ⌈(2 * Real.pi + Real.pi ^ 2) / ε⌉₊
    8 / Real.pi ^ 2 ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin M ↦
          |Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 - shapleyValue G i| ≤
            Real.pi / (2 * a) + ε),
        ‖psi3QpeSlice (isMonotonic_weightedVotingGame w q hq hw) i
          (isValidWMax_weightedVotingGame_one w hq (hw i)) ℓ M y‖ ^ 2 := by
  intro G ℓ M
  have hmain := qae_psi3State_total_error_of_param
    (isMonotonic_weightedVotingGame w q hq hw) i
    (isValidWMax_weightedVotingGame_one w hq (hw i)) ha hε
  simpa only [one_mul] using hmain

/-- **Joint end-to-end non-vacuity and faithfulness witness** on `chineseFoodGame` ($n = 2$,
$i = 0$, $W_{\max} = 1$, $K = 8$, $a = 4$, $\varepsilon = 1/10$, $\delta = 1/10$): confirms that
all unitary state-evolution, partial-trace, Chebyshev sampling, and BHMT QAE theorem hypotheses
are jointly satisfied on a non-degenerate three-player weighted voting game. -/
theorem chineseFoodGame_end_to_end_witness :
    let ℓ : ℕ := Nat.clog 2 ⌈(4 : ℝ) * (2 : ℝ)⌉₊
    let N : ℕ := max 1 ⌈(1 : ℝ) / (4 * (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ 2)⌉₊
    let M : ℕ := max 1 ⌈(2 * Real.pi + Real.pi ^ 2) / (1 / 10 : ℝ)⌉₊
    IsMonotonic chineseFoodGame ∧
      IsValidWMax chineseFoodGame 0 1 ∧
      (liftVotingOracle ℓ
          (votingGameOracleUncomputeCircuit chineseFoodNatWeights 0 4 8)).toEuclideanLin
          (embedAuxZero (psi2State ℓ 2)) =
        embedAuxZero (psi3State chineseFoodGame 0 1 ℓ) ∧
      Measure.pi (fun _ : Fin N ↦
          bernoulliMeasure (utilityMeasurementExpectation chineseFoodGame 0 1 ℓ))
        {ω : Fin N → Fin 2 |
          (1 : ℝ) * (Real.pi / (2 * 4) + 1 / 10) <
            |sampleMeanEstimator 1 N ω - shapleyValue chineseFoodGame 0|} ≤
        ENNReal.ofReal (1 / 10) ∧
      8 / Real.pi ^ 2 ≤
        ∑ y ∈ Finset.univ.filter (fun y : Fin M ↦
            |(1 : ℝ) * Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2 -
              shapleyValue chineseFoodGame 0| ≤
              (1 : ℝ) * (Real.pi / (2 * 4) + 1 / 10)),
          ‖psi3QpeSlice isMonotonic_chineseFoodGame 0 isValidWMax_chineseFoodGame_zero_one
            ℓ M y‖ ^ 2 := by
  intro ℓ N M
  refine ⟨isMonotonic_chineseFoodGame, isValidWMax_chineseFoodGame_zero_one, ?_, ?_, ?_⟩
  · have h := toEuclideanLin_liftVotingOracle_votingGameOracleUncomputeCircuit_psi2State
      chineseFoodNatWeights 0 (q := 4) (by norm_num) chineseFood_votes_lt_eight ℓ
    rwa [weightedVotingGame_chineseFoodNatWeights_eq] at h
  · exact chebyshev_sampleMeanEstimator_total_error_le isMonotonic_chineseFoodGame 0
      isValidWMax_chineseFoodGame_zero_one (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 10)
  · exact qae_psi3State_total_error_of_param isMonotonic_chineseFoodGame 0
      isValidWMax_chineseFoodGame_zero_one (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (0 : ℝ) < 1 / 10)

end Papers.arxiv_2301_04727
