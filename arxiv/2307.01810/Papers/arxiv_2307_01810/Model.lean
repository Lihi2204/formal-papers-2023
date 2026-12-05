module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac M. Sonin, "Symmetric Case of Locks,
   Bombs and Testing Model", arXiv:2307.01810 (v1), https://arxiv.org/abs/2307.01810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.ConditionalProbability

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# General Locks, Bombs, and Testing (G-LBT) Model and Stage 1–2 Formulas

This module formalizes the foundational probability space and Stage 1–2 definitions for the
General Locks, Bombs, and Testing (G-LBT) model $A(n, k, m)$ of Isaac M. Sonin
(`arXiv:2307.01810v1`, Sections 1–2):

- **State and signal spaces**: lock configurations `LockConfig n k` ($\Gamma_{n,k}$ of
  cardinality $\binom{n}{k}$), binary testing signals `Signal n` ($\Sigma_n$ of cardinality $2^n$),
  and discrete bomb allocations `Alloc n m`.
- **Two-stage probability model**: conditional signal law `signalGivenLock` given a lock
  placement $\gamma$, joint distribution `jointPMF` on $\Gamma_{n,k} \times \Sigma_n$ for an
  arbitrary prior $\pi$, and verification of the conditional independence equalities `\ref{be}`
  and independent-bomb explosion function `explosionProb` ($p(u) = 1 - (1 - p)^u$).
- **Proposition 1 (`\ref{Prop1}`)**: exact formulas for $p(s \mid \gamma)$ (`\ref{psg}`),
  $p(s \mid \pi)$ (`\ref{pspi}`), the posterior lock distribution $\theta(\gamma \mid s, \pi)$
  (`\ref{pgs}`), and the marginal posterior unlocked-site probabilities $\alpha_i(s, \pi)$
  summing to $n - k$ (`\ref{alp}`), matched directly to `ProbabilityTheory.cond` on
  `(jointPMF π a b).toMeasure`.

## Main declarations

- `Papers.arxiv_2307_01810.LockConfig`, `Papers.arxiv_2307_01810.Signal`,
  `Papers.arxiv_2307_01810.Alloc`: canonical state, signal, and allocation types.
- `Papers.arxiv_2307_01810.signalGivenLock`, `Papers.arxiv_2307_01810.jointPMF`,
  `Papers.arxiv_2307_01810.uniformPrior`: `PMF` constructions for the two-stage testing
  experiment.
- `Papers.arxiv_2307_01810.cond_signal_eq_of_lock`,
  `Papers.arxiv_2307_01810.cond_signal_eq_of_unlocked`: conditional signal laws `\ref{be}`.
- `Papers.arxiv_2307_01810.explosionProb`, `Papers.arxiv_2307_01810.bernoulliExplosionProb`:
  explosion function $p(u) = 1 - (1 - p)^u$ derived from independent Bernoulli trials.
- `Papers.arxiv_2307_01810.prop1_signalGivenLock`,
  `Papers.arxiv_2307_01810.prop1_priorSignalProb`,
  `Papers.arxiv_2307_01810.prop1_posteriorLock`,
  `Papers.arxiv_2307_01810.prop1_posteriorUnlocked_sum`: Stage 1–2 formulas of Proposition 1.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.01810v1`):

- Section 1 (`\label{setup}`, `\ref{be}`): `LockConfig`, `Signal`, `Alloc`,
  `lockInd`, `signalInd`, `minusCount`, `falseMinuses`, `correctMinuses`, `correctPluses`,
  `falsePluses`, `cond_signal_eq_of_lock`, `cond_signal_eq_of_unlocked`, `explosionProb`,
  `bernoulliExplosionProb`, `expectedDamage`, `mixedExpectedDamage`.
- Proposition 1:
  `prop1_signalGivenLock`, `prop1_priorSignalProb`, `prop1_posteriorLock`,
  `prop1_posteriorUnlocked`, `prop1_posteriorUnlocked_sum`.

## Formalization Notes

None for Sections 1–2.
-/

public section

open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2307_01810

section StateAndSignalSpaces

/-- Set of lock configurations $\Gamma_{n,k}$: $n$-bit vectors $\gamma : \mathrm{Fin}\, n \to
\mathrm{Bool}$ having exactly $k$ locked boxes (`γ i = true`). -/
abbrev LockConfig (n k : ℕ) : Type :=
  {γ : Fin n → Bool // (Finset.univ.filter fun i ↦ γ i = true).card = k}

/-- Set of test signals $\Sigma_n$: binary vectors $s : \mathrm{Fin}\, n \to \mathrm{Bool}$,
where `false` denotes a negative (minus, $0$) test and `true` a positive (plus, $1$) test. -/
abbrev Signal (n : ℕ) : Type := Fin n → Bool

/-- Deterministic allocation of $m$ identical bombs across $n$ boxes, with
$\sum_i u_i = m$. -/
abbrev Alloc (n m : ℕ) : Type :=
  {u : Fin n → Fin (m + 1) // ∑ i, (u i : ℕ) = m}

/-- Locked-box indicator $T_i(\gamma)$: `true` ($1$) when box $i$ has a lock, `false` ($0$)
otherwise. -/
def lockInd {n k : ℕ} (i : Fin n) (ω : LockConfig n k × Signal n) : Bool := ω.1.1 i

lemma lockInd_def {n k : ℕ} (i : Fin n) (ω : LockConfig n k × Signal n) :
    lockInd i ω = ω.1.1 i := by rw [lockInd]

@[simp]
lemma lockInd_apply {n k : ℕ} (i : Fin n) (γ : LockConfig n k) (s : Signal n) :
    lockInd i (γ, s) = γ.1 i := by rw [lockInd]

/-- Signal indicator $S_i(s)$: `true` ($1$, plus) or `false` ($0$, minus) at box $i$. -/
def signalInd {n k : ℕ} (i : Fin n) (ω : LockConfig n k × Signal n) : Bool := ω.2 i

lemma signalInd_def {n k : ℕ} (i : Fin n) (ω : LockConfig n k × Signal n) :
    signalInd i ω = ω.2 i := by rw [signalInd]

@[simp]
lemma signalInd_apply {n k : ℕ} (i : Fin n) (γ : LockConfig n k) (s : Signal n) :
    signalInd i (γ, s) = s i := by rw [signalInd]

/-- Number of minus (zero) test results $N(s)$ in signal $s$. -/
def minusCount {n : ℕ} (s : Signal n) : ℕ :=
  (Finset.univ.filter fun i ↦ s i = false).card

lemma minusCount_def {n : ℕ} (s : Signal n) :
    minusCount s = (Finset.univ.filter fun i ↦ s i = false).card := by rw [minusCount]

/-- Number of false minuses $N_1(\gamma, s)$: locked boxes that tested negative. -/
def falseMinuses {n k : ℕ} (γ : LockConfig n k) (s : Signal n) : ℕ :=
  (Finset.univ.filter fun i ↦ γ.1 i = true ∧ s i = false).card

lemma falseMinuses_def {n k : ℕ} (γ : LockConfig n k) (s : Signal n) :
    falseMinuses γ s = (Finset.univ.filter fun i ↦ γ.1 i = true ∧ s i = false).card := by
  rw [falseMinuses]

/-- Number of correct minuses $N_2(\gamma, s)$: unlocked boxes that tested negative. -/
def correctMinuses {n k : ℕ} (γ : LockConfig n k) (s : Signal n) : ℕ :=
  (Finset.univ.filter fun i ↦ γ.1 i = false ∧ s i = false).card

lemma correctMinuses_def {n k : ℕ} (γ : LockConfig n k) (s : Signal n) :
    correctMinuses γ s = (Finset.univ.filter fun i ↦ γ.1 i = false ∧ s i = false).card := by
  rw [correctMinuses]

/-- Number of correct pluses $U_1(\gamma, s)$: locked boxes that tested positive. -/
def correctPluses {n k : ℕ} (γ : LockConfig n k) (s : Signal n) : ℕ :=
  (Finset.univ.filter fun i ↦ γ.1 i = true ∧ s i = true).card

lemma correctPluses_def {n k : ℕ} (γ : LockConfig n k) (s : Signal n) :
    correctPluses γ s = (Finset.univ.filter fun i ↦ γ.1 i = true ∧ s i = true).card := by
  rw [correctPluses]

/-- Number of false pluses $U_2(\gamma, s)$: unlocked boxes that tested positive. -/
def falsePluses {n k : ℕ} (γ : LockConfig n k) (s : Signal n) : ℕ :=
  (Finset.univ.filter fun i ↦ γ.1 i = false ∧ s i = true).card

lemma falsePluses_def {n k : ℕ} (γ : LockConfig n k) (s : Signal n) :
    falsePluses γ s = (Finset.univ.filter fun i ↦ γ.1 i = false ∧ s i = true).card := by
  rw [falsePluses]

/-- The number of boxes without a lock in $\gamma \in \Gamma_{n,k}$ equals $n - k$. -/
theorem card_unlocked_eq {n k : ℕ} (γ : LockConfig n k) :
    (Finset.univ.filter fun i ↦ γ.1 i = false).card = n - k := by
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ γ.1 i = true)
      (Finset.univ.filter fun i ↦ γ.1 i = false) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h1] at h2
  have hunion : (Finset.univ.filter fun i ↦ γ.1 i = true) ∪
      (Finset.univ.filter fun i ↦ γ.1 i = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Bool.eq_false_or_eq_true (γ.1 i)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, γ.2] at hsum
  omega

/-- $N_1(\gamma, s) + N_2(\gamma, s) = N(s)$. -/
theorem falseMinuses_add_correctMinuses {n k : ℕ} (γ : LockConfig n k) (s : Signal n) :
    falseMinuses γ s + correctMinuses γ s = minusCount s := by
  rw [falseMinuses_def, correctMinuses_def, minusCount_def]
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ γ.1 i = true ∧ s i = false)
      (Finset.univ.filter fun i ↦ γ.1 i = false ∧ s i = false) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h1.1] at h2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  cases γ.1 i <;> simp

/-- $N_1(\gamma, s) + U_1(\gamma, s) = k$. -/
theorem falseMinuses_add_correctPluses {n k : ℕ} (γ : LockConfig n k) (s : Signal n) :
    falseMinuses γ s + correctPluses γ s = k := by
  rw [falseMinuses_def, correctPluses_def]
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ γ.1 i = true ∧ s i = false)
      (Finset.univ.filter fun i ↦ γ.1 i = true ∧ s i = true) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h1.2] at h2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun i ↦ γ.1 i = true ∧ s i = false) ∪
      (Finset.univ.filter fun i ↦ γ.1 i = true ∧ s i = true) =
      Finset.univ.filter fun i ↦ γ.1 i = true := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases s i <;> simp
  rw [hunion, γ.2]

/-- $N_2(\gamma, s) + U_2(\gamma, s) = n - k$. -/
theorem correctMinuses_add_falsePluses {n k : ℕ} (γ : LockConfig n k) (s : Signal n) :
    correctMinuses γ s + falsePluses γ s = n - k := by
  rw [correctMinuses_def, falsePluses_def]
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ γ.1 i = false ∧ s i = false)
      (Finset.univ.filter fun i ↦ γ.1 i = false ∧ s i = true) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h1.2] at h2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun i ↦ γ.1 i = false ∧ s i = false) ∪
      (Finset.univ.filter fun i ↦ γ.1 i = false ∧ s i = true) =
      Finset.univ.filter fun i ↦ γ.1 i = false := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases s i <;> simp
  rw [hunion, card_unlocked_eq]

/-- Total number of minus test results satisfies $N(s) \le n$. -/
theorem minusCount_le {n : ℕ} (s : Signal n) : minusCount s ≤ n := by
  rw [minusCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- False minuses satisfy $N_1(\gamma, s) \le N(s)$ and $N_1(\gamma, s) \le k$. -/
theorem falseMinuses_le_min {n k : ℕ} (γ : LockConfig n k) (s : Signal n) :
    falseMinuses γ s ≤ min (minusCount s) k :=
  le_min (Nat.le.intro (falseMinuses_add_correctMinuses γ s))
    (Nat.le.intro (falseMinuses_add_correctPluses γ s))

/-- Cardinality of $\Sigma_n$ is $2^n$. -/
theorem card_signal (n : ℕ) : Fintype.card (Signal n) = 2 ^ n := by
  simp

/-- Equivalence between `LockConfig n k` and `k`-element subsets of `Fin n`. -/
def lockConfigEquivPowersetCard (n k : ℕ) :
    LockConfig n k ≃ (Finset.univ : Finset (Fin n)).powersetCard k where
  toFun γ := ⟨Finset.univ.filter fun i ↦ γ.1 i = true,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, γ.2⟩⟩
  invFun S := ⟨fun i ↦ decide (i ∈ S.1), by
    have hcard := (Finset.mem_powersetCard.mp S.2).2
    convert hcard using 2
    ext i
    simp⟩
  left_inv γ := by
    ext i
    simp [Bool.decide_eq_true]
  right_inv S := by
    ext i
    simp

/-- Cardinality of $\Gamma_{n,k}$ is $M_{n,k} = \binom{n}{k}$. -/
theorem card_lockConfig (n k : ℕ) : Fintype.card (LockConfig n k) = n.choose k := by
  rw [Fintype.card_congr (lockConfigEquivPowersetCard n k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `LockConfig n k` is nonempty whenever $k \le n$. -/
theorem nonempty_lockConfig {n k : ℕ} (hk : k ≤ n) : Nonempty (LockConfig n k) := by
  have hle : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle
  exact ⟨(lockConfigEquivPowersetCard n k).symm ⟨S, Finset.mem_powersetCard.mpr ⟨hS_sub, hS_card⟩⟩⟩

end StateAndSignalSpaces

section TwoStageModel

/-- Single-site signal weight $P(S_i = s_i \mid T_i = r_i)$ for sensitivity $a_i$ and
specificity $b_i$. -/
def siteSignalWeight (a b : ℝ) (locked sig : Bool) : ℝ :=
  if locked then (if sig then a else 1 - a) else (if sig then 1 - b else b)

lemma siteSignalWeight_def (a b : ℝ) (locked sig : Bool) :
    siteSignalWeight a b locked sig =
      if locked then (if sig then a else 1 - a) else (if sig then 1 - b else b) := by
  rw [siteSignalWeight]

@[simp]
lemma siteSignalWeight_true_true (a b : ℝ) : siteSignalWeight a b true true = a := by
  rw [siteSignalWeight_def]; simp

@[simp]
lemma siteSignalWeight_true_false (a b : ℝ) : siteSignalWeight a b true false = 1 - a := by
  rw [siteSignalWeight_def]; simp

@[simp]
lemma siteSignalWeight_false_true (a b : ℝ) : siteSignalWeight a b false true = 1 - b := by
  rw [siteSignalWeight_def]; simp

@[simp]
lemma siteSignalWeight_false_false (a b : ℝ) : siteSignalWeight a b false false = b := by
  rw [siteSignalWeight_def]; simp

lemma siteSignalWeight_nonneg {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (locked sig : Bool) : 0 ≤ siteSignalWeight a b locked sig := by
  cases locked <;> cases sig <;> simp <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma siteSignalWeight_sum_bool (a b : ℝ) (locked : Bool) :
    siteSignalWeight a b locked false + siteSignalWeight a b locked true = 1 := by
  cases locked <;> simp

private lemma prod_siteSignalWeight_sum {n : ℕ} (a b : Fin n → ℝ) (γ : Fin n → Bool) :
    ∑ s : Signal n, ∏ i : Fin n, siteSignalWeight (a i) (b i) (γ i) (s i) = 1 := by
  rw [← Fintype.prod_sum (fun i (sig : Bool) ↦ siteSignalWeight (a i) (b i) (γ i) sig)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  exact siteSignalWeight_sum_bool (a i) (b i) (γ i)

/-- Real-valued signal probability $p(s \mid \gamma) = \prod_{i=1}^n P(S_i = s_i \mid T_i = r_i)$
given lock configuration $\gamma$. -/
def signalProbReal {n k : ℕ} (a b : Fin n → ℝ) (γ : LockConfig n k) (s : Signal n) : ℝ :=
  ∏ i : Fin n, siteSignalWeight (a i) (b i) (γ.1 i) (s i)

lemma signalProbReal_def {n k : ℕ} (a b : Fin n → ℝ) (γ : LockConfig n k) (s : Signal n) :
    signalProbReal a b γ s = ∏ i : Fin n, siteSignalWeight (a i) (b i) (γ.1 i) (s i) := by
  rw [signalProbReal]

lemma signalProbReal_nonneg {n k : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (γ : LockConfig n k) (s : Signal n) : 0 ≤ signalProbReal a b γ s := by
  rw [signalProbReal_def]
  exact Finset.prod_nonneg fun i _ ↦ siteSignalWeight_nonneg (ha i) (hb i) (γ.1 i) (s i)

lemma sum_signalProbReal {n k : ℕ} (a b : Fin n → ℝ) (γ : LockConfig n k) :
    ∑ s : Signal n, signalProbReal a b γ s = 1 := by
  simp_rw [signalProbReal_def]
  exact prod_siteSignalWeight_sum a b γ.1

/-- Conditional signal distribution $P(S = \cdot \mid \gamma)$ as a `PMF (Signal n)`. -/
noncomputable def signalGivenLock {n k : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (γ : LockConfig n k) : PMF (Signal n) :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (signalProbReal a b γ s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ signalProbReal_nonneg ha hb γ s),
      sum_signalProbReal, ENNReal.ofReal_one])

lemma signalGivenLock_def {n k : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (γ : LockConfig n k) :
    signalGivenLock a b ha hb γ =
      PMF.ofFintype (fun s ↦ ENNReal.ofReal (signalProbReal a b γ s)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ signalProbReal_nonneg ha hb γ s),
          sum_signalProbReal, ENNReal.ofReal_one]) := by
  rw [signalGivenLock]

@[simp]
lemma signalGivenLock_apply {n k : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (γ : LockConfig n k) (s : Signal n) :
    signalGivenLock a b ha hb γ s = ENNReal.ofReal (signalProbReal a b γ s) := by
  rw [signalGivenLock_def]
  exact PMF.ofFintype_apply _ s

/-- Joint distribution of lock positions and testing signals on $\Omega = \Gamma_{n,k} \times
\Sigma_n$ generated by prior $\pi$ and testing parameters $(a, b)$. -/
noncomputable def jointPMF {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    PMF (LockConfig n k × Signal n) :=
  π.bind fun γ ↦ (signalGivenLock a b ha hb γ).map (γ, ·)

lemma jointPMF_def {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    jointPMF π a b ha hb = π.bind fun γ ↦ (signalGivenLock a b ha hb γ).map (γ, ·) := by
  rw [jointPMF]

@[simp]
lemma jointPMF_apply {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (γ : LockConfig n k) (s : Signal n) :
    jointPMF π a b ha hb (γ, s) = π γ * ENNReal.ofReal (signalProbReal a b γ s) := by
  rw [jointPMF_def, PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single γ]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'; simp [hs'.symm]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · intro γ' _ hγ'
    rw [PMF.map_apply, tsum_fintype]
    simp [hγ'.symm]
  · intro h; exact absurd (Finset.mem_univ γ) h

lemma jointPMF_real_singleton {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (γ : LockConfig n k) (s : Signal n) :
    (jointPMF π a b ha hb).toMeasure.real {(γ, s)} =
      (π γ).toReal * signalProbReal a b γ s := by
  rw [MeasureTheory.Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    jointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (signalProbReal_nonneg ha hb γ s)]

/-- Uniform prior distribution $\pi_*$ on $\Gamma_{n,k}$ with $\pi_*(\gamma) = 1 / \binom{n}{k}$. -/
noncomputable def uniformPrior {n k : ℕ} (hk : k ≤ n) : PMF (LockConfig n k) :=
  PMF.ofFintype (fun _ : LockConfig n k ↦ (n.choose k : ℝ≥0∞)⁻¹) (by
    have hpos : n.choose k ≠ 0 := (Nat.choose_pos hk).ne'
    rw [Finset.sum_const, Finset.card_univ, card_lockConfig, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _)])

lemma uniformPrior_def {n k : ℕ} (hk : k ≤ n) :
    uniformPrior hk = PMF.ofFintype (fun _ : LockConfig n k ↦ (n.choose k : ℝ≥0∞)⁻¹) (by
      have hpos : n.choose k ≠ 0 := (Nat.choose_pos hk).ne'
      rw [Finset.sum_const, Finset.card_univ, card_lockConfig, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _)]) := by
  rw [uniformPrior]

@[simp]
lemma uniformPrior_apply {n k : ℕ} (hk : k ≤ n) (γ : LockConfig n k) :
    uniformPrior hk γ = (n.choose k : ℝ≥0∞)⁻¹ := by
  rw [uniformPrior_def]
  exact PMF.ofFintype_apply _ γ

lemma uniformPrior_toReal {n k : ℕ} (hk : k ≤ n) (γ : LockConfig n k) :
    (uniformPrior hk γ).toReal = (n.choose k : ℝ)⁻¹ := by
  simp [ENNReal.toReal_inv]

/-- Marginal signal probability $p(s \mid \pi) = \sum_{\gamma \in \Gamma} \pi(\gamma)
p(s \mid \gamma)$. -/
noncomputable def priorSignalProb {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (s : Signal n) : ℝ :=
  ∑ γ : LockConfig n k, (π γ).toReal * signalProbReal a b γ s

lemma priorSignalProb_def {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (s : Signal n) :
    priorSignalProb π a b s = ∑ γ : LockConfig n k, (π γ).toReal * signalProbReal a b γ s := by
  rw [priorSignalProb]

lemma priorSignalProb_nonneg {n k : ℕ} (π : PMF (LockConfig n k)) {a b : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1) (s : Signal n) :
    0 ≤ priorSignalProb π a b s := by
  rw [priorSignalProb_def]
  exact Finset.sum_nonneg fun γ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (signalProbReal_nonneg ha hb γ s)

/-- Posterior probability $\theta(\gamma \mid s, \pi)$ of lock configuration $\gamma$ given signal
$s$ and prior $\pi$. -/
noncomputable def posteriorLock {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (γ : LockConfig n k) (s : Signal n) : ℝ :=
  (π γ).toReal * signalProbReal a b γ s / priorSignalProb π a b s

lemma posteriorLock_def {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (γ : LockConfig n k) (s : Signal n) :
    posteriorLock π a b γ s =
      (π γ).toReal * signalProbReal a b γ s / priorSignalProb π a b s := by
  rw [posteriorLock]

/-- Marginal posterior probability $\alpha_i(s, \pi) = P(T_i = 0 \mid S = s, \pi)$ that box $i$
has no lock given signal $s$ and prior $\pi$. -/
noncomputable def posteriorUnlocked {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (i : Fin n) (s : Signal n) : ℝ :=
  ∑ γ : LockConfig n k with γ.1 i = false, posteriorLock π a b γ s

lemma posteriorUnlocked_def {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (i : Fin n) (s : Signal n) :
    posteriorUnlocked π a b i s =
      ∑ γ : LockConfig n k with γ.1 i = false, posteriorLock π a b γ s := by
  rw [posteriorUnlocked]

/-- Prior probability $\alpha_i(\pi) = P(T_i = 0 \mid \pi)$ that box $i$ has no lock. -/
noncomputable def priorUnlocked {n k : ℕ} (π : PMF (LockConfig n k)) (i : Fin n) : ℝ :=
  ∑ γ : LockConfig n k with γ.1 i = false, (π γ).toReal

lemma priorUnlocked_def {n k : ℕ} (π : PMF (LockConfig n k)) (i : Fin n) :
    priorUnlocked π i = ∑ γ : LockConfig n k with γ.1 i = false, (π γ).toReal := by
  rw [priorUnlocked]

lemma sum_priorUnlocked {n k : ℕ} (π : PMF (LockConfig n k)) (hk : k ≤ n) :
    ∑ i : Fin n, priorUnlocked π i = n - k := by
  simp_rw [priorUnlocked_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hsum_one : ∑ γ : LockConfig n k, (π γ).toReal = 1 := by
    have htsum : ∑' γ : LockConfig n k, π γ = 1 := π.tsum_coe
    rw [tsum_fintype] at htsum
    have hfin : ∀ γ : LockConfig n k, π γ ≠ ⊤ := fun γ ↦ π.apply_ne_top γ
    rw [← ENNReal.toReal_sum (fun γ _ ↦ hfin γ), htsum, ENNReal.toReal_one]
  calc ∑ γ : LockConfig n k, ∑ i : Fin n, (if γ.1 i = false then (π γ).toReal else 0)
      = ∑ γ : LockConfig n k, ((Finset.univ.filter fun i ↦ γ.1 i = false).card : ℝ) *
          (π γ).toReal := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        simp [Finset.sum_ite]
    _ = ∑ γ : LockConfig n k, ((n - k : ℕ) : ℝ) * (π γ).toReal := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [card_unlocked_eq]
    _ = ((n - k : ℕ) : ℝ) * ∑ γ : LockConfig n k, (π γ).toReal := by
        rw [Finset.mul_sum]
    _ = (n - k : ℝ) := by
        rw [hsum_one, mul_one, Nat.cast_sub hk]

end TwoStageModel

section BasicEqualitiesAndProp1

private lemma measure_real_signalEvent {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1) (s : Signal n) :
    (jointPMF π a b ha hb).toMeasure.real {ω | ω.2 = s} = priorSignalProb π a b s := by
  have hset : {ω : LockConfig n k × Signal n | ω.2 = s} =
      (Finset.univ.image fun γ : LockConfig n k ↦ (γ, s) : Finset (LockConfig n k × Signal n)) := by
    ext ⟨γ, s'⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨γ, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ ↦ h2 ▸ rfl⟩
  rw [MeasureTheory.Measure.real_def, hset, PMF.toMeasure_apply_finset,
    Finset.sum_image (fun γ₁ _ γ₂ _ h ↦ (Prod.ext_iff.mp h).1),
    ENNReal.toReal_sum (fun γ _ ↦ (jointPMF π a b ha hb).apply_ne_top (γ, s))]
  simp_rw [jointPMF_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (signalProbReal_nonneg ha hb _ s)]
  rw [priorSignalProb_def]

private lemma cond_signal_aux {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (i : Fin n) (locked sig : Bool) (s_other : {j : Fin n // j ≠ i} → Bool)
    (hpos : 0 < (jointPMF π a b ha hb).toMeasure.real
      {ω | lockInd i ω = locked ∧ ∀ j (hj : j ≠ i), signalInd j ω = s_other ⟨j, hj⟩}) :
    ((jointPMF π a b ha hb).toMeasure)[|{ω | lockInd i ω = locked ∧
        ∀ j (hj : j ≠ i), signalInd j ω = s_other ⟨j, hj⟩}].real
      {ω | signalInd i ω = sig} = siteSignalWeight (a i) (b i) locked sig := by
  classical
  let μ := (jointPMF π a b ha hb).toMeasure
  let E : Set (LockConfig n k × Signal n) :=
    {ω | lockInd i ω = locked ∧ ∀ j (hj : j ≠ i), signalInd j ω = s_other ⟨j, hj⟩}
  let A : Set (LockConfig n k × Signal n) := {ω | signalInd i ω = sig}
  have hcond : (μ[|E]).real A = μ.real (E ∩ A) / μ.real E := by
    have heq : (μ[|E]).real A = (μ[|E]).real (E ∩ A) := by
      rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
        ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
        ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
        ← Set.inter_assoc, Set.inter_self]
    rw [heq, ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete Set.inter_subset_left]
  rw [hcond]
  let s_full : Bool → Signal n := fun b_i j ↦
    if hj : j = i then b_i else s_other ⟨j, hj⟩
  have hs_full_self : ∀ b_i, s_full b_i i = b_i := fun b_i ↦ by simp [s_full]
  have hs_full_ne : ∀ b_i j (hj : j ≠ i), s_full b_i j = s_other ⟨j, hj⟩ :=
    fun b_i j hj ↦ by simp [s_full, hj]
  let w_other (γ : LockConfig n k) : ℝ :=
    ∏ j : Fin n, if hj : j = i then 1 else siteSignalWeight (a j) (b j) (γ.1 j) (s_other ⟨j, hj⟩)
  have hw_other_eq : ∀ γ b_i,
      signalProbReal a b γ (s_full b_i) = siteSignalWeight (a i) (b i) (γ.1 i) b_i * w_other γ := by
    intro γ b_i
    rw [signalProbReal_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      hs_full_self]
    congr 1
    dsimp [w_other]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceDIte, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hne, hs_full_ne _ j hne]
  have hjnt : ∀ ω : LockConfig n k × Signal n,
      (jointPMF π a b ha hb ω).toReal = (π ω.1).toReal * signalProbReal a b ω.1 ω.2 := by
    rintro ⟨γ, s⟩
    rw [jointPMF_apply, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (signalProbReal_nonneg ha hb γ s)]
  have hE_sum : μ.real E =
      ∑ γ : LockConfig n k with γ.1 i = locked, (π γ).toReal * w_other γ := by
    let F : Finset (LockConfig n k × Signal n) :=
      Finset.univ.filter fun ω ↦ lockInd i ω = locked ∧
        ∀ j (hj : j ≠ i), signalInd j ω = s_other ⟨j, hj⟩
    have hEF : E = (F : Set (LockConfig n k × Signal n)) := by
      ext ω
      simp only [E, F, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and]
    rw [MeasureTheory.Measure.real_def, hEF, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum (fun ω _ ↦ (jointPMF π a b ha hb).apply_ne_top ω)]
    simp_rw [hjnt]
    let S_prod : Finset (LockConfig n k × Bool) :=
      (Finset.univ.filter fun γ : LockConfig n k ↦ γ.1 i = locked) ×ˢ Finset.univ
    have hF_bij : ∑ ω ∈ F, (π ω.1).toReal * signalProbReal a b ω.1 ω.2 =
        ∑ p ∈ S_prod, (π p.1).toReal * signalProbReal a b p.1 (s_full p.2) := by
      refine Finset.sum_bij (fun ω _ ↦ (ω.1, ω.2 i)) ?_ ?_ ?_ ?_
      · intro ω hω
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, lockInd_def] at hω
        simp only [S_prod, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hω.1, trivial⟩
      · intro ω₁ hω₁ ω₂ hω₂ heq
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, signalInd_def] at hω₁ hω₂
        have h1 : ω₁.1 = ω₂.1 := (Prod.ext_iff.mp heq).1
        have h2 : ω₁.2 = ω₂.2 := by
          funext j
          by_cases hj : j = i
          · subst hj; exact (Prod.ext_iff.mp heq).2
          · exact (hω₁.2 j hj).trans (hω₂.2 j hj).symm
        exact Prod.ext h1 h2
      · intro ⟨γ, sig'⟩ hmem
        simp only [S_prod, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        refine ⟨(γ, s_full sig'), ?_, ?_⟩
        · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, lockInd_apply,
            signalInd_apply]
          exact ⟨hmem.1, fun j hj ↦ hs_full_ne sig' j hj⟩
        · simp only [hs_full_self]
      · intro ω hω
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, signalInd_def] at hω
        have hs_eq : s_full (ω.2 i) = ω.2 := by
          funext j
          by_cases hj : j = i
          · subst hj; exact hs_full_self _
          · exact (hs_full_ne _ j hj).trans (hω.2 j hj).symm
        rw [hs_eq]
    rw [hF_bij, Finset.sum_product]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Fintype.sum_bool]
    dsimp only
    simp_rw [hw_other_eq]
    rw [← mul_add, ← add_mul, add_comm (siteSignalWeight _ _ _ true), siteSignalWeight_sum_bool,
      one_mul]
  have hEA_sum : μ.real (E ∩ A) =
      siteSignalWeight (a i) (b i) locked sig * μ.real E := by
    let G : Finset (LockConfig n k × Signal n) :=
      Finset.univ.filter fun ω ↦ (lockInd i ω = locked ∧
        ∀ j (hj : j ≠ i), signalInd j ω = s_other ⟨j, hj⟩) ∧ signalInd i ω = sig
    have hEAG : E ∩ A = (G : Set (LockConfig n k × Signal n)) := by
      ext ω
      simp only [E, A, G, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
    rw [MeasureTheory.Measure.real_def, hEAG, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum (fun ω _ ↦ (jointPMF π a b ha hb).apply_ne_top ω)]
    simp_rw [hjnt]
    have hG_bij : ∑ ω ∈ G, (π ω.1).toReal * signalProbReal a b ω.1 ω.2 =
        ∑ γ : LockConfig n k with γ.1 i = locked,
          (π γ).toReal * signalProbReal a b γ (s_full sig) := by
      refine Finset.sum_bij (fun ω _ ↦ ω.1) ?_ ?_ ?_ ?_
      · intro ω hω
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, lockInd_def] at hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hω.1.1
      · intro ω₁ hω₁ ω₂ hω₂ heq
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, signalInd_def] at hω₁ hω₂
        have h2 : ω₁.2 = ω₂.2 := by
          funext j
          by_cases hj : j = i
          · subst hj; exact hω₁.2.trans hω₂.2.symm
          · exact (hω₁.1.2 j hj).trans (hω₂.1.2 j hj).symm
        exact Prod.ext heq h2
      · intro γ hγ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
        refine ⟨(γ, s_full sig), ?_, rfl⟩
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, lockInd_apply, signalInd_apply]
        exact ⟨⟨hγ, fun j hj ↦ hs_full_ne sig j hj⟩, hs_full_self sig⟩
      · intro ω hω
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, signalInd_def] at hω
        have hs_eq : s_full sig = ω.2 := by
          funext j
          by_cases hj : j = i
          · subst hj; rw [hs_full_self, hω.2]
          · exact (hs_full_ne _ j hj).trans (hω.1.2 j hj).symm
        rw [hs_eq]
    rw [hG_bij, hE_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    rw [hw_other_eq, hγ]
    ring
  rw [hEA_sum, mul_div_cancel_right₀ _ hpos.ne']

/-- Basic conditional testing equality `\ref{be}` for locked boxes:
$P(S_i = 1 \mid T_i = 1, S_{-i} = s_{-i}) = a_i$. -/
theorem cond_signal_eq_of_lock {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (i : Fin n) (s_other : {j : Fin n // j ≠ i} → Bool)
    (hpos : 0 < (jointPMF π a b ha hb).toMeasure.real
      {ω | lockInd i ω = true ∧ ∀ j (hj : j ≠ i), signalInd j ω = s_other ⟨j, hj⟩}) :
    ((jointPMF π a b ha hb).toMeasure)[|{ω | lockInd i ω = true ∧
        ∀ j (hj : j ≠ i), signalInd j ω = s_other ⟨j, hj⟩}].real
      {ω | signalInd i ω = true} = a i := by
  simpa using cond_signal_aux π a b ha hb i true true s_other hpos

/-- Basic conditional testing equality `\ref{be}` for unlocked boxes:
$P(S_i = 0 \mid T_i = 0, S_{-i} = s_{-i}) = b_i$. -/
theorem cond_signal_eq_of_unlocked {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (i : Fin n) (s_other : {j : Fin n // j ≠ i} → Bool)
    (hpos : 0 < (jointPMF π a b ha hb).toMeasure.real
      {ω | lockInd i ω = false ∧ ∀ j (hj : j ≠ i), signalInd j ω = s_other ⟨j, hj⟩}) :
    ((jointPMF π a b ha hb).toMeasure)[|{ω | lockInd i ω = false ∧
        ∀ j (hj : j ≠ i), signalInd j ω = s_other ⟨j, hj⟩}].real
      {ω | signalInd i ω = false} = b i := by
  simpa using cond_signal_aux π a b ha hb i false false s_other hpos

/-- Explosion probability function $p(u) = 1 - (1 - p)^u$ when $u$ bombs with single-bomb
explosion probability $p$ are placed in an unlocked box. -/
def explosionProb (p : ℝ) (u : ℕ) : ℝ := 1 - (1 - p) ^ u

lemma explosionProb_def (p : ℝ) (u : ℕ) : explosionProb p u = 1 - (1 - p) ^ u := by
  rw [explosionProb]

@[simp]
lemma explosionProb_zero (p : ℝ) : explosionProb p 0 = 0 := by
  simp [explosionProb_def]

@[simp]
lemma explosionProb_one (p : ℝ) : explosionProb p 1 = p := by
  simp [explosionProb_def]

lemma explosionProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℕ) :
    0 ≤ explosionProb p u := by
  rw [explosionProb_def, sub_nonneg]
  exact pow_le_one₀ (by linarith) (by linarith)

lemma explosionProb_le_one {p : ℝ} (hp1 : p ≤ 1) (u : ℕ) :
    explosionProb p u ≤ 1 := by
  rw [explosionProb_def, sub_le_self_iff]
  exact pow_nonneg (by linarith) u

lemma explosionProb_diff (p : ℝ) (u : ℕ) :
    explosionProb p (u + 1) - explosionProb p u = p * (1 - p) ^ u := by
  rw [explosionProb_def, explosionProb_def, pow_succ]
  ring

lemma explosionProb_strictMono {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMono (explosionProb p) := by
  refine strictMono_nat_of_lt_succ fun u ↦ ?_
  rw [← sub_pos, explosionProb_diff]
  exact mul_pos hp0 (pow_pos (by linarith) u)

lemma explosionProb_strictConcave_step {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {i j : ℕ}
    (hij : j + 2 ≤ i) :
    explosionProb p i + explosionProb p j < explosionProb p (i - 1) + explosionProb p (j + 1) := by
  have hi : 1 ≤ i := by omega
  have h1 : explosionProb p (j + 1) - explosionProb p j = p * (1 - p) ^ j :=
    explosionProb_diff p j
  have h2 : explosionProb p i - explosionProb p (i - 1) = p * (1 - p) ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega]
    exact explosionProb_diff p (i - 1)
  have hpow : (1 - p) ^ (i - 1) < (1 - p) ^ j :=
    pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) (by omega)
  linarith [mul_lt_mul_of_pos_left hpow hp0]

/-- Product `PMF` modeling $u$ independent Bernoulli bomb explosions (`true` = explodes with
probability $p$). -/
noncomputable def bernoulliBombPMF (p : ℝ) (hp : p ∈ Set.Icc 0 1) (u : ℕ) :
    PMF (Fin u → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (∏ r : Fin u, if x r then p else 1 - p)) (by
    have hnonneg : ∀ x : Fin u → Bool,
        0 ≤ ∏ r : Fin u, if x r then p else 1 - p := fun x ↦
      Finset.prod_nonneg fun r _ ↦ by cases x r <;> simp <;> linarith [hp.1, hp.2]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnonneg x),
      ← Fintype.prod_sum (fun (_ : Fin u) (b : Bool) ↦ if b then p else 1 - p)]
    rw [Finset.prod_eq_one (fun _ _ ↦ by
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring), ENNReal.ofReal_one])

/-- The probability that at least one of $u$ independent bombs explodes equals `explosionProb p u`
$= 1 - (1 - p)^u$ (`\ref{be}`). -/
theorem bernoulliExplosionProb (p : ℝ) (hp : p ∈ Set.Icc 0 1) (u : ℕ) :
    (bernoulliBombPMF p hp u).toMeasure.real {x | ∃ r, x r = true} = explosionProb p u := by
  have hcompl : ({x : Fin u → Bool | ∃ r, x r = true}ᶜ : Set (Fin u → Bool)) =
      {fun _ ↦ false} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, Set.mem_singleton_iff, funext_iff]
    constructor
    · intro hx r; exact Bool.eq_false_of_not_eq_true (hx r)
    · intro hx r; rw [hx r]; decide
  have hmeas : MeasurableSet ({x : Fin u → Bool | ∃ r, x r = true}) :=
    MeasurableSet.of_discrete
  have huniv : (bernoulliBombPMF p hp u).toMeasure.real Set.univ = 1 := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
  have hc := MeasureTheory.measureReal_compl hmeas (μ := (bernoulliBombPMF p hp u).toMeasure)
  rw [hcompl] at hc
  have hprob : (bernoulliBombPMF p hp u).toMeasure.real {x | ∃ r, x r = true} =
      1 - (bernoulliBombPMF p hp u).toMeasure.real {fun _ ↦ false} := by
    linarith [hc, huniv]
  rw [hprob, MeasureTheory.Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [bernoulliBombPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_ofReal (pow_nonneg (by linarith [hp.1, hp.2]) u), explosionProb_def]

/-- Expected destruction given signal $s$, prior $\pi$, and allocation $u : \mathrm{Fin}\, n \to
\mathbb{N}$: $\sum_{i=1}^n c_i \alpha_i(s, \pi) p(u_i)$. -/
noncomputable def signalDamage {n k : ℕ} (π : PMF (LockConfig n k)) (a b c : Fin n → ℝ)
    (p : ℝ) (s : Signal n) (u : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, c i * posteriorUnlocked π a b i s * explosionProb p (u i)

lemma signalDamage_def {n k : ℕ} (π : PMF (LockConfig n k)) (a b c : Fin n → ℝ)
    (p : ℝ) (s : Signal n) (u : Fin n → ℕ) :
    signalDamage π a b c p s u =
      ∑ i : Fin n, c i * posteriorUnlocked π a b i s * explosionProb p (u i) := by
  rw [signalDamage]

/-- Total expected damage $v(\pi, \varphi) = \sum_{s \in \Sigma_n} p(s \mid \pi)
\sum_{i=1}^n c_i \alpha_i(s, \pi) p(\varphi(s)_i)$ for a pure AT strategy $\varphi$. -/
noncomputable def expectedDamage {n k m : ℕ} (π : PMF (LockConfig n k)) (a b c : Fin n → ℝ)
    (p : ℝ) (φ : Signal n → Alloc n m) : ℝ :=
  ∑ s : Signal n, priorSignalProb π a b s *
    signalDamage π a b c p s (fun i ↦ ((φ s).1 i : ℕ))

lemma expectedDamage_def {n k m : ℕ} (π : PMF (LockConfig n k)) (a b c : Fin n → ℝ)
    (p : ℝ) (φ : Signal n → Alloc n m) :
    expectedDamage π a b c p φ =
      ∑ s : Signal n, priorSignalProb π a b s *
        signalDamage π a b c p s (fun i ↦ ((φ s).1 i : ℕ)) := by
  rw [expectedDamage]

/-- Total expected damage for a randomized AT strategy
$\varphi : \Sigma_n \to \mathrm{PMF}(\mathrm{Alloc}\, n\, m)$. -/
noncomputable def mixedExpectedDamage {n k m : ℕ} (π : PMF (LockConfig n k)) (a b c : Fin n → ℝ)
    (p : ℝ) (φ : Signal n → PMF (Alloc n m)) : ℝ :=
  ∑ s : Signal n, priorSignalProb π a b s *
    ∑ u : Alloc n m, (φ s u).toReal * signalDamage π a b c p s (fun i ↦ (u.1 i : ℕ))

lemma mixedExpectedDamage_def {n k m : ℕ} (π : PMF (LockConfig n k)) (a b c : Fin n → ℝ)
    (p : ℝ) (φ : Signal n → PMF (Alloc n m)) :
    mixedExpectedDamage π a b c p φ =
      ∑ s : Signal n, priorSignalProb π a b s *
        ∑ u : Alloc n m, (φ s u).toReal * signalDamage π a b c p s (fun i ↦ (u.1 i : ℕ)) := by
  rw [mixedExpectedDamage]

lemma mixedExpectedDamage_pure {n k m : ℕ} (π : PMF (LockConfig n k)) (a b c : Fin n → ℝ)
    (p : ℝ) (φ : Signal n → Alloc n m) :
    mixedExpectedDamage π a b c p (fun s ↦ PMF.pure (φ s)) =
      expectedDamage π a b c p φ := by
  simp only [mixedExpectedDamage_def, expectedDamage_def, PMF.pure_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single (φ s)]
  · simp
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Proposition 1(a)** (`\ref{Prop1}`, `\ref{psg}`):
$p(s \mid \gamma) = \prod_{i \in \gamma} a_i^{s_i} (1 - a_i)^{1 - s_i}
\prod_{i \notin \gamma} b_i^{1 - s_i} (1 - b_i)^{s_i}$. -/
theorem prop1_signalGivenLock {n k : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (γ : LockConfig n k) (s : Signal n) :
    (signalGivenLock a b ha hb γ s).toReal =
      (∏ i : Fin n with γ.1 i = true, if s i then a i else 1 - a i) *
      (∏ i : Fin n with γ.1 i = false, if s i then 1 - b i else b i) := by
  rw [signalGivenLock_apply, ENNReal.toReal_ofReal (signalProbReal_nonneg ha hb γ s),
    signalProbReal_def]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ γ.1 i = true)]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [siteSignalWeight_def, hi]
  · refine Finset.prod_congr ?_ fun i hi ↦ ?_
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [siteSignalWeight_def, hi]

/-- **Proposition 1(b)** (`\ref{Prop1}`, `\ref{pspi}`):
$p(s \mid \pi) = \sum_{\gamma \in \Gamma} \pi(\gamma) p(s \mid \gamma)$, equal to the
marginal probability $P_\pi(S = s)$ under `jointPMF`. -/
theorem prop1_priorSignalProb {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1) (s : Signal n) :
    (jointPMF π a b ha hb).toMeasure.real {ω | ω.2 = s} =
      ∑ γ : LockConfig n k, (π γ).toReal * signalProbReal a b γ s := by
  rw [measure_real_signalEvent, priorSignalProb_def]

/-- **Proposition 1(c)** (`\ref{Prop1}`, `\ref{pgs}`):
For any signal $s$, the conditional probability $P_\pi(\gamma \mid S = s)$ under `jointPMF`
equals $\theta(\gamma \mid s, \pi) = \pi(\gamma) p(s \mid \gamma) / p(s \mid \pi)$. -/
theorem prop1_posteriorLock {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (γ : LockConfig n k) (s : Signal n) :
    ((jointPMF π a b ha hb).toMeasure)[|{ω | ω.2 = s}].real {ω | ω.1 = γ} =
      posteriorLock π a b γ s := by
  let μ := (jointPMF π a b ha hb).toMeasure
  let E : Set (LockConfig n k × Signal n) := {ω | ω.2 = s}
  let A : Set (LockConfig n k × Signal n) := {ω | ω.1 = γ}
  have heq : (μ[|E]).real A = (μ[|E]).real {(γ, s)} := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def]
    congr 1
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
    congr 1
    have h1 : E ∩ A = {(γ, s)} := by
      ext ⟨γ', s'⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, E, A]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    have h2 : E ∩ {(γ, s)} = {(γ, s)} := by
      ext ⟨γ', s'⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, E]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2⟩⟩
    rw [h1, h2]
  rw [heq, ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete (fun ω hω ↦ by
    simp only [Set.mem_singleton_iff] at hω; subst hω; rfl),
    jointPMF_real_singleton, measure_real_signalEvent, posteriorLock_def]

/-- Sum of posterior lock probabilities $\sum_{\gamma \in \Gamma} \theta(\gamma \mid s, \pi) = 1$
when $p(s \mid \pi) \neq 0$. -/
theorem prop1_sum_posteriorLock {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (s : Signal n) (hs : priorSignalProb π a b s ≠ 0) :
    ∑ γ : LockConfig n k, posteriorLock π a b γ s = 1 := by
  simp_rw [posteriorLock_def, ← Finset.sum_div, ← priorSignalProb_def]
  exact div_self hs

/-- **Proposition 1(d), first part** (`\ref{Prop1}`, `\ref{alp}`):
The conditional unlocked-site probability $P_\pi(T_i = 0 \mid S = s)$ under `jointPMF` equals
$\alpha_i(s, \pi) = \sum_{\gamma : i \notin \gamma} \theta(\gamma \mid s, \pi)$. -/
theorem prop1_posteriorUnlocked {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (i : Fin n) (s : Signal n) :
    ((jointPMF π a b ha hb).toMeasure)[|{ω | ω.2 = s}].real {ω | lockInd i ω = false} =
      posteriorUnlocked π a b i s := by
  let μ := (jointPMF π a b ha hb).toMeasure
  let E : Set (LockConfig n k × Signal n) := {ω | ω.2 = s}
  let A : Set (LockConfig n k × Signal n) := {ω | lockInd i ω = false}
  have hA_fin : (E ∩ A) =
      ((Finset.univ.filter fun γ : LockConfig n k ↦ γ.1 i = false).image
        fun γ ↦ (γ, s) : Finset (LockConfig n k × Signal n)) := by
    ext ⟨γ, s'⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, E, A, lockInd_apply]
    exact ⟨fun ⟨hs', hγ⟩ ↦ ⟨γ, hγ, rfl, hs'.symm⟩, fun ⟨γ', hγ', h1, h2⟩ ↦
      ⟨h2.symm, h1 ▸ hγ'⟩⟩
  have hcond_eq : (μ[|E]).real A = (μ[|E]).real (E ∩ A) := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def]
    congr 1
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ← Set.inter_assoc, Set.inter_self]
  rw [hcond_eq, ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete
    Set.inter_subset_left, hA_fin, MeasureTheory.Measure.real_def, PMF.toMeasure_apply_finset,
    Finset.sum_image (fun γ₁ _ γ₂ _ h ↦ (Prod.ext_iff.mp h).1),
    ENNReal.toReal_sum (fun γ _ ↦ (jointPMF π a b ha hb).apply_ne_top (γ, s))]
  simp_rw [jointPMF_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (signalProbReal_nonneg ha hb _ s)]
  rw [measure_real_signalEvent, Finset.sum_div, posteriorUnlocked_def]
  rfl

/-- **Proposition 1(d), second part** (`\ref{Prop1}`, `\ref{alp}`):
$\sum_{i=1}^n \alpha_i(s, \pi) = n - k$ whenever $p(s \mid \pi) \neq 0$ and $k \le n$. -/
theorem prop1_posteriorUnlocked_sum {n k : ℕ} (π : PMF (LockConfig n k)) (a b : Fin n → ℝ)
    (hk : k ≤ n) (s : Signal n) (hs : priorSignalProb π a b s ≠ 0) :
    ∑ i : Fin n, posteriorUnlocked π a b i s = n - k := by
  simp_rw [posteriorUnlocked_def, posteriorLock_def]
  calc ∑ i : Fin n, ∑ γ : LockConfig n k with γ.1 i = false,
        (π γ).toReal * signalProbReal a b γ s / priorSignalProb π a b s
      = (∑ i : Fin n, ∑ γ : LockConfig n k,
          if γ.1 i = false then (π γ).toReal * signalProbReal a b γ s else 0) /
          priorSignalProb π a b s := by
        simp_rw [← Finset.sum_div, Finset.sum_filter]
    _ = (∑ γ : LockConfig n k, ∑ i : Fin n,
          if γ.1 i = false then (π γ).toReal * signalProbReal a b γ s else 0) /
          priorSignalProb π a b s := by
        rw [Finset.sum_comm]
    _ = (∑ γ : LockConfig n k,
          ((Finset.univ.filter fun i ↦ γ.1 i = false).card : ℝ) *
            ((π γ).toReal * signalProbReal a b γ s)) / priorSignalProb π a b s := by
        congr 1
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        simp [Finset.sum_ite]
    _ = ((n - k : ℕ) : ℝ) * priorSignalProb π a b s / priorSignalProb π a b s := by
        congr 1
        simp_rw [card_unlocked_eq, ← Finset.mul_sum, priorSignalProb_def]
    _ = n - k := by
        rw [mul_div_cancel_right₀ _ hs, Nat.cast_sub hk]

end BasicEqualitiesAndProp1

end Papers.arxiv_2307_01810
