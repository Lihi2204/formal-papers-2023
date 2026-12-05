module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Experimenting with the Dym-Luks Ball and Cell Game (almost) Sixty Years Later",
   arXiv:2301.05633, https://arxiv.org/abs/2301.05633. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Round Capture Combinatorics and Markov Chain for the Dym–Luks Game

This module formalizes the combinatorial single-round ball-and-cell capture model, the Dym–Luks
inclusion-exclusion transition probability formula, and the induced discrete-time Markov chain on
`ℕ` from Shalosh B. Ekhad and Doron Zeilberger, *Experimenting with the Dym-Luks Ball and Cell
Game (almost) Sixty Years Later* (`arXiv:2301.05633v1`).

## Main definitions and results

* `capturedBalls`, `singletonCells`, `capturedCount`, `captureCount`: exact finite combinatorics
  of distributing `r` balls into `n` cells (`ω : Fin r → Fin n`) and eliminating balls that are
  the sole occupant of their cell.
* `dymLuksProb`, `dymLuksProbReal`: the Dym–Luks alternating inclusion-exclusion formula for the
  probability `P_{r, r - t}(n)` of capturing `t` balls in one trial.
* `dymLuksProb_eq_captureCount_div`: exact identity proving under standard Lean axioms that the
  inclusion-exclusion sum equals `(captureCount n r t : ℚ) / (n : ℚ) ^ r`.
* `dymLuksProb_nonneg`, `dymLuksProb_eq_zero_of_lt`, `sum_dymLuksProb`: nonnegativity, support
  bound, and stochasticity of the transition probabilities.
* `dymLuksStepPMF`, `dymLuksKernel`, `dymLuksChainLaw`: canonical `PMF ℕ`, Markov kernel, and
  path-space law of the Dym–Luks Markov process with absorbing state `0`.
* `dymLuksProb_two_zero_of_three_le`, `dymLuksProb_two_one_of_three_le`,
  `dymLuksProb_two_of_two_le`, and small-`r` evaluations: closed-form evaluations for two cells
  (`n = 2`, `r ≥ 3`, reducing to a pure-death process) and initial ball counts `r ≤ 2`.

## Source correspondence

* `arXiv:2301.05633v1`, `main.tex` lines 56–90 (combinatorial capture model, Markov chain, and
  inclusion-exclusion transition probability `P_{r, r - t}(n)`); line 221 (`n = 2` reduction).
-/

public section

namespace Papers.arxiv_2301_05633

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-! ### Section 1: Combinatorial single-round ball-and-cell capture model -/

/-- The finset of balls `b : Fin r` that are the sole occupant of their cell under the placement
`ω : Fin r → Fin n`. -/
def capturedBalls {n r : ℕ} (ω : Fin r → Fin n) : Finset (Fin r) :=
  Finset.univ.filter fun b => ∀ b', ω b' = ω b → b' = b

theorem capturedBalls_def {n r : ℕ} (ω : Fin r → Fin n) :
    capturedBalls ω = Finset.univ.filter fun b => ∀ b', ω b' = ω b → b' = b := by
  rfl

@[simp]
theorem mem_capturedBalls {n r : ℕ} {ω : Fin r → Fin n} {b : Fin r} :
    b ∈ capturedBalls ω ↔ ∀ b', ω b' = ω b → b' = b := by
  simp [capturedBalls_def]

/-- Characterization of captured balls as balls whose cell fiber is a singleton. -/
theorem mem_capturedBalls_iff_filter_eq_singleton {n r : ℕ} {ω : Fin r → Fin n} {b : Fin r} :
    b ∈ capturedBalls ω ↔ Finset.univ.filter (fun b' => ω b' = ω b) = {b} := by
  rw [mem_capturedBalls]
  constructor
  · intro hb
    ext b'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hb b', fun h => h ▸ rfl⟩
  · intro h b' hb'
    have hmem : b' ∈ Finset.univ.filter (fun x => ω x = ω b) := by simp [hb']
    rw [h, Finset.mem_singleton] at hmem
    exact hmem

/-- The finset of cells `c : Fin n` occupied by exactly one ball under `ω : Fin r → Fin n`. -/
def singletonCells {n r : ℕ} (ω : Fin r → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun c => (Finset.univ.filter fun b => ω b = c).card = 1

theorem singletonCells_def {n r : ℕ} (ω : Fin r → Fin n) :
    singletonCells ω =
      Finset.univ.filter fun c => (Finset.univ.filter fun b => ω b = c).card = 1 := by
  rfl

@[simp]
theorem mem_singletonCells {n r : ℕ} {ω : Fin r → Fin n} {c : Fin n} :
    c ∈ singletonCells ω ↔ (Finset.univ.filter fun b => ω b = c).card = 1 := by
  simp [singletonCells_def]

/-- The placement map `ω` is injective on `capturedBalls ω`. -/
theorem injOn_capturedBalls {n r : ℕ} (ω : Fin r → Fin n) :
    Set.InjOn ω (capturedBalls ω) := by
  intro b₁ hb₁ b₂ hb₂ h
  exact (mem_capturedBalls.mp hb₂) b₁ h

/-- The image of `capturedBalls ω` under `ω` is `singletonCells ω`. -/
theorem image_capturedBalls {n r : ℕ} (ω : Fin r → Fin n) :
    (capturedBalls ω).image ω = singletonCells ω := by
  ext c
  simp only [Finset.mem_image, mem_capturedBalls, mem_singletonCells]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hfib : (Finset.univ.filter fun b' => ω b' = ω b) = {b} :=
      (mem_capturedBalls_iff_filter_eq_singleton.mp (mem_capturedBalls.mpr hb))
    rw [hfib, Finset.card_singleton]
  · intro hc
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
    have hb_mem : b ∈ Finset.univ.filter (fun b' => ω b' = c) := by
      rw [hb]
      exact Finset.mem_singleton_self b
    have hωb : ω b = c := (Finset.mem_filter.mp hb_mem).2
    refine ⟨b, ?_, hωb⟩
    intro b' hb'
    have hb'_mem : b' ∈ Finset.univ.filter (fun x => ω x = c) := by
      simp [hb', hωb]
    rw [hb, Finset.mem_singleton] at hb'_mem
    exact hb'_mem

/-- Number of balls captured in a single round under placement `ω : Fin r → Fin n`. -/
def capturedCount {n r : ℕ} (ω : Fin r → Fin n) : ℕ :=
  (capturedBalls ω).card

theorem capturedCount_def {n r : ℕ} :
    @capturedCount n r = fun ω => (capturedBalls ω).card := by
  rfl

@[simp]
theorem capturedCount_apply {n r : ℕ} (ω : Fin r → Fin n) :
    capturedCount ω = (capturedBalls ω).card := by
  rfl

/-- The number of singleton cells equals the number of captured balls. -/
theorem card_singletonCells {n r : ℕ} (ω : Fin r → Fin n) :
    (singletonCells ω).card = capturedCount ω := by
  rw [← image_capturedBalls, Finset.card_image_of_injOn (injOn_capturedBalls ω),
    capturedCount_apply]

/-- At most `r` balls can be captured in a round with `r` balls. -/
theorem capturedCount_le {n r : ℕ} (ω : Fin r → Fin n) : capturedCount ω ≤ r := by
  simpa [capturedCount_apply] using Finset.card_le_univ (capturedBalls ω)

/-- At most `n` balls can be captured in a round with `n` cells. -/
theorem capturedCount_le_cells {n r : ℕ} (ω : Fin r → Fin n) : capturedCount ω ≤ n := by
  rw [← card_singletonCells]
  simpa using Finset.card_le_univ (singletonCells ω)

/-- Exactly `r` balls are captured if and only if the placement `ω` is injective. -/
theorem capturedCount_eq_iff_injective {n r : ℕ} (ω : Fin r → Fin n) :
    capturedCount ω = r ↔ Function.Injective ω := by
  rw [capturedCount_apply]
  have huniv : (Finset.univ : Finset (Fin r)).card = r := Fintype.card_fin r
  constructor
  · intro hcard b₁ b₂ hω
    have hall : capturedBalls ω = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcard, huniv])
    have hb₂ : b₂ ∈ capturedBalls ω := by rw [hall]; exact Finset.mem_univ b₂
    exact (mem_capturedBalls.mp hb₂) b₁ hω
  · intro hinj
    have hall : capturedBalls ω = Finset.univ := by
      ext b
      simp only [mem_capturedBalls, Finset.mem_univ, iff_true]
      intro b' hb'
      exact hinj hb'
    rw [hall, huniv]

/-- With `r ≥ 2` balls, a single round can never capture `r - 1` balls (leaving one uncaptured
ball by itself is impossible). -/
theorem capturedCount_ne_sub_one {n r : ℕ} (hr : 2 ≤ r) (ω : Fin r → Fin n) :
    capturedCount ω ≠ r - 1 := by
  intro hcard
  rw [capturedCount_apply] at hcard
  have hcompl : (Finset.univ \ capturedBalls ω).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hcard]
    omega
  obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp hcompl
  have hb₀_mem : b₀ ∈ Finset.univ \ capturedBalls ω := by
    rw [hb₀]
    exact Finset.mem_singleton_self b₀
  have hb₀_not : b₀ ∉ capturedBalls ω := (Finset.mem_sdiff.mp hb₀_mem).2
  rw [mem_capturedBalls] at hb₀_not
  push Not at hb₀_not
  obtain ⟨b', hb'_eq, hb'_ne⟩ := hb₀_not
  have hb'_cap : b' ∈ capturedBalls ω := by
    by_contra hb'_not
    have hmem : b' ∈ Finset.univ \ capturedBalls ω :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ b', hb'_not⟩
    rw [hb₀, Finset.mem_singleton] at hmem
    exact hb'_ne hmem
  exact hb'_ne ((mem_capturedBalls.mp hb'_cap b₀ hb'_eq.symm).symm)

/-- Number of placements `ω : Fin r → Fin n` that capture `t` balls in one trial. -/
def captureCount (n r t : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Fin r → Fin n => capturedCount ω = t).card

theorem captureCount_def :
    captureCount = fun n r t =>
      (Finset.univ.filter fun ω : Fin r → Fin n => capturedCount ω = t).card := by
  rfl

@[simp]
theorem captureCount_apply (n r t : ℕ) :
    captureCount n r t =
      (Finset.univ.filter fun ω : Fin r → Fin n => capturedCount ω = t).card := by
  rfl

/-- `captureCount n r t` vanishes whenever `t > r`. -/
theorem captureCount_eq_zero_of_lt {n r t : ℕ} (ht : r < t) : captureCount n r t = 0 := by
  rw [captureCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _ hω
  have hle := capturedCount_le ω
  omega

/-- `captureCount n r t` vanishes whenever `t > n`. -/
theorem captureCount_eq_zero_of_cells_lt {n r t : ℕ} (ht : n < t) : captureCount n r t = 0 := by
  rw [captureCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _ hω
  have hle := capturedCount_le_cells ω
  omega

/-- Summing `captureCount n r t` over `0 ≤ t ≤ r` recovers all `n ^ r` placements. -/
theorem sum_captureCount (n r : ℕ) :
    ∑ t ∈ Finset.range (r + 1), captureCount n r t = n ^ r := by
  simp only [captureCount_apply]
  rw [← Finset.card_biUnion]
  · have hbi :
        (Finset.range (r + 1)).biUnion
            (fun t => Finset.univ.filter fun ω : Fin r → Fin n => capturedCount ω = t) =
          Finset.univ := by
      ext ω
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ⟨capturedCount ω, Nat.lt_succ_of_le (capturedCount_le ω), rfl⟩
    rw [hbi, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ω h₁ h₂
    have e₁ := (Finset.mem_filter.mp h₁).2
    have e₂ := (Finset.mem_filter.mp h₂).2
    exact hne (e₁.symm.trans e₂)

/-! ### Section 2: Dym–Luks inclusion-exclusion formula and combinatorial identity -/

/-- Dym–Luks single-round transition probability `P_{r, r - t}(n)` over `ℚ` (`main.tex` L85–L87),
giving the probability that `t` of `r` balls in `n` cells are captured in one trial. -/
def dymLuksProb (n r t : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc t n,
    ((-1 : ℚ) ^ (j - t)) * (j.choose t : ℚ) * (n.choose j : ℚ) *
      (r.choose j : ℚ) * (j.factorial : ℚ) * (((n - j : ℕ) : ℚ) ^ (r - j)) /
      ((n : ℚ) ^ r)

theorem dymLuksProb_def (n r t : ℕ) :
    dymLuksProb n r t =
      ∑ j ∈ Finset.Icc t n,
        ((-1 : ℚ) ^ (j - t)) * (j.choose t : ℚ) * (n.choose j : ℚ) *
          (r.choose j : ℚ) * (j.factorial : ℚ) * (((n - j : ℕ) : ℚ) ^ (r - j)) /
          ((n : ℚ) ^ r) := by
  rfl

/-- Real-valued Dym–Luks single-round transition probability `P_{r, r - t}(n)`. -/
def dymLuksProbReal (n r t : ℕ) : ℝ :=
  (dymLuksProb n r t : ℝ)

theorem dymLuksProbReal_def :
    dymLuksProbReal = fun n r t => (dymLuksProb n r t : ℝ) := by
  rfl

@[simp]
theorem dymLuksProbReal_apply (n r t : ℕ) :
    dymLuksProbReal n r t = (dymLuksProb n r t : ℝ) := by
  rfl

/-- Real-valued inclusion-exclusion expansion of `dymLuksProbReal`. -/
theorem dymLuksProbReal_eq_sum (n r t : ℕ) :
    dymLuksProbReal n r t =
      ∑ j ∈ Finset.Icc t n,
        ((-1 : ℝ) ^ (j - t)) * (j.choose t : ℝ) * (n.choose j : ℝ) *
          (r.choose j : ℝ) * (j.factorial : ℝ) * (((n - j : ℕ) : ℝ) ^ (r - j)) /
          ((n : ℝ) ^ r) := by
  rw [dymLuksProbReal_apply, dymLuksProb_def]
  push_cast
  rfl

private theorem sum_alternating_choose_mul (k t : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) * (k.choose j : ℤ)) =
      if k = t then 1 else 0 := by
  by_cases htk : t ≤ k
  · have hsub : Finset.Icc t k ⊆ Finset.range (k + 1) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)
    rw [← Finset.sum_subset hsub]
    · have hbij :
          (∑ j ∈ Finset.Icc t k,
              (-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) * (k.choose j : ℤ)) =
            ∑ i ∈ Finset.range (k - t + 1),
              (-1 : ℤ) ^ i * ((t + i).choose t : ℤ) * (k.choose (t + i) : ℤ) := by
        refine Finset.sum_bij (fun j _ => j - t) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_range]
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_Icc] at hj₁ hj₂
          omega
        · intro i hi
          rw [Finset.mem_range] at hi
          exact ⟨t + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          have hjt : t + (j - t) = j := by omega
          rw [hjt]
      rw [hbij]
      have hrewrite :
          ∀ i ∈ Finset.range (k - t + 1),
            (-1 : ℤ) ^ i * ((t + i).choose t : ℤ) * (k.choose (t + i) : ℤ) =
              (k.choose t : ℤ) * ((-1 : ℤ) ^ i * ((k - t).choose i : ℤ)) := by
        intro i _
        have hcm : k.choose (t + i) * (t + i).choose t = k.choose t * (k - t).choose i := by
          have h := Nat.choose_mul (n := k) (k := t + i) (s := t) (by omega)
          simpa [Nat.add_sub_cancel_left] using h
        have hcmZ :
            (k.choose (t + i) : ℤ) * ((t + i).choose t : ℤ) =
              (k.choose t : ℤ) * ((k - t).choose i : ℤ) := by
          exact_mod_cast hcm
        calc
          (-1 : ℤ) ^ i * ((t + i).choose t : ℤ) * (k.choose (t + i) : ℤ)
              = (-1 : ℤ) ^ i * ((k.choose (t + i) : ℤ) * ((t + i).choose t : ℤ)) := by ring
          _ = (-1 : ℤ) ^ i * ((k.choose t : ℤ) * ((k - t).choose i : ℤ)) := by rw [hcmZ]
          _ = (k.choose t : ℤ) * ((-1 : ℤ) ^ i * ((k - t).choose i : ℤ)) := by ring
      rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum, Int.alternating_sum_range_choose]
      by_cases hkt : k = t
      · subst hkt
        simp
      · have hne : k - t ≠ 0 := by omega
        simp [hkt, hne]
    · intro j hj hnot
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc] at hnot
      have hlt : j < t := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  · have hlt_k : k < t := by omega
    have hzero :
        ∀ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) * (k.choose j : ℤ) = 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hlt : j < t := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [Finset.sum_eq_zero hzero,
      ite_eq_right_iff.mpr fun h => False.elim ((by omega : k ≠ t) h)]

private theorem sum_powerset_alternating_choose {α : Type*} (A : Finset α) (t : ℕ) :
    (∑ S ∈ A.powerset, (-1 : ℤ) ^ (S.card - t) * (S.card.choose t : ℤ)) =
      if A.card = t then 1 else 0 := by
  classical
  have hdisj :
      (↑(Finset.range (A.card + 1)) : Set ℕ).PairwiseDisjoint
        (fun i => Finset.powersetCard i A) := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h₁ h₂
    exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  rw [Finset.powerset_card_biUnion, Finset.sum_biUnion hdisj]
  have hinner :
      ∀ j ∈ Finset.range (A.card + 1),
        (∑ S ∈ Finset.powersetCard j A, (-1 : ℤ) ^ (S.card - t) * (S.card.choose t : ℤ)) =
          (-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) * (A.card.choose j : ℤ) := by
    intro j _
    have hconst :
        ∀ S ∈ Finset.powersetCard j A,
          (-1 : ℤ) ^ (S.card - t) * (S.card.choose t : ℤ) =
            (-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) := by
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hinner, sum_alternating_choose_mul]

/-- Assemble a placement `ω : Fin r → Fin n` from a `j`-subset `T` of balls, a bijection
`e : T ≃ S` onto the forced singleton cells `S`, and `g : Tᶜ → Sᶜ` on the remaining balls. -/
private def mkPlacement {n r : ℕ} (S : Finset (Fin n))
    (x : Σ T : {T : Finset (Fin r) // T.card = S.card},
      (↥T.1 ≃ ↥S) × (↥(T.1ᶜ : Finset (Fin r)) → ↥(Sᶜ : Finset (Fin n)))) :
    {ω : Fin r → Fin n // S ⊆ singletonCells ω} := by
  refine ⟨fun b => if hb : b ∈ x.1.1 then (x.2.1 ⟨b, hb⟩).1
      else (x.2.2 ⟨b, Finset.mem_compl.mpr hb⟩).1, ?_⟩
  intro c hc
  rw [mem_singletonCells]
  have hfib :
      (Finset.univ.filter fun b : Fin r =>
        (if hb : b ∈ x.1.1 then (x.2.1 ⟨b, hb⟩).1
          else (x.2.2 ⟨b, Finset.mem_compl.mpr hb⟩).1) = c) =
        {(x.2.1.symm ⟨c, hc⟩).1} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hb : b ∈ x.1.1
    · simp only [hb, ↓reduceDIte]
      constructor
      · intro hval
        have he : x.2.1 ⟨b, hb⟩ = ⟨c, hc⟩ := Subtype.ext hval
        have hsymm := congrArg Subtype.val (x.2.1.eq_symm_apply.mpr he)
        exact hsymm
      · intro hb_eq
        have hsub : (⟨b, hb⟩ : ↥x.1.1) = x.2.1.symm ⟨c, hc⟩ := Subtype.ext hb_eq
        rw [hsub, Equiv.apply_symm_apply]
    · simp only [hb, ↓reduceDIte]
      constructor
      · intro hval
        have hnotS : (x.2.2 ⟨b, Finset.mem_compl.mpr hb⟩).1 ∉ S :=
          Finset.mem_compl.mp (x.2.2 ⟨b, Finset.mem_compl.mpr hb⟩).2
        exact False.elim (hnotS (hval ▸ hc))
      · intro hb_eq
        exact False.elim (hb (hb_eq ▸ (x.2.1.symm ⟨c, hc⟩).2))
  rw [hfib, Finset.card_singleton]

private theorem mkPlacement_mem_iff {n r : ℕ} (S : Finset (Fin n))
    (x : Σ T : {T : Finset (Fin r) // T.card = S.card},
      (↥T.1 ≃ ↥S) × (↥(T.1ᶜ : Finset (Fin r)) → ↥(Sᶜ : Finset (Fin n))))
    (b : Fin r) :
    (mkPlacement S x).1 b ∈ S ↔ b ∈ x.1.1 := by
  dsimp [mkPlacement]
  by_cases hb : b ∈ x.1.1
  · simp only [hb, iff_true]
    exact (x.2.1 ⟨b, hb⟩).2
  · simp only [hb, iff_false]
    exact Finset.mem_compl.mp (x.2.2 ⟨b, Finset.mem_compl.mpr hb⟩).2

private theorem mkPlacement_bijective {n r : ℕ} (S : Finset (Fin n)) :
    Function.Bijective (mkPlacement (n := n) (r := r) S) := by
  constructor
  · rintro ⟨⟨T₁, hT₁⟩, e₁, g₁⟩ ⟨⟨T₂, hT₂⟩, e₂, g₂⟩ heq
    have hfun : ∀ b, (mkPlacement S ⟨⟨T₁, hT₁⟩, e₁, g₁⟩).1 b =
        (mkPlacement S ⟨⟨T₂, hT₂⟩, e₂, g₂⟩).1 b :=
      congrFun (congrArg Subtype.val heq)
    have hT : T₁ = T₂ := by
      ext b
      rw [← mkPlacement_mem_iff S ⟨⟨T₁, hT₁⟩, e₁, g₁⟩ b,
        ← mkPlacement_mem_iff S ⟨⟨T₂, hT₂⟩, e₂, g₂⟩ b, hfun b]
    subst hT
    have hhT : hT₁ = hT₂ := Subsingleton.elim _ _
    subst hhT
    congr 1
    ext1
    · refine Equiv.ext fun b => Subtype.ext ?_
      have hb := hfun b.1
      dsimp [mkPlacement] at hb
      simpa only [b.2, ↓reduceDIte] using hb
    · refine funext fun b => Subtype.ext ?_
      have hb := hfun b.1
      have hnot : b.1 ∉ T₁ := Finset.mem_compl.mp b.2
      dsimp [mkPlacement] at hb
      simpa only [hnot, ↓reduceDIte] using hb
  · rintro ⟨ω, hω⟩
    let T : Finset (Fin r) := Finset.univ.filter fun b => ω b ∈ S
    let f : ↥T → ↥S := fun b => ⟨ω b.1, (Finset.mem_filter.mp b.2).2⟩
    have hf : Function.Bijective f := by
      constructor
      · intro b₁ b₂ hfeq
        have hval : ω b₁.1 = ω b₂.1 := congrArg Subtype.val hfeq
        have hc : ω b₂.1 ∈ S := (Finset.mem_filter.mp b₂.2).2
        have hcard : (Finset.univ.filter fun b => ω b = ω b₂.1).card ≤ 1 :=
          le_of_eq (mem_singletonCells.mp (hω hc))
        have hm₁ : b₁.1 ∈ Finset.univ.filter (fun b => ω b = ω b₂.1) := by simp [hval]
        have hm₂ : b₂.1 ∈ Finset.univ.filter (fun b => ω b = ω b₂.1) := by simp
        exact Subtype.ext (Finset.card_le_one.mp hcard b₁.1 hm₁ b₂.1 hm₂)
      · intro c
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (mem_singletonCells.mp (hω c.2))
        have ha_mem : a ∈ Finset.univ.filter (fun b => ω b = c.1) := by
          rw [ha]
          exact Finset.mem_singleton_self a
        have hωa : ω a = c.1 := (Finset.mem_filter.mp ha_mem).2
        have haT : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hωa ▸ c.2⟩
        exact ⟨⟨a, haT⟩, Subtype.ext hωa⟩
    let e : ↥T ≃ ↥S := Equiv.ofBijective f hf
    have hTcard : T.card = S.card := by
      simpa [Fintype.card_coe] using Fintype.card_congr e
    let g : ↥(Tᶜ : Finset (Fin r)) → ↥(Sᶜ : Finset (Fin n)) := fun b =>
      ⟨ω b.1, Finset.mem_compl.mpr fun hmem =>
        (Finset.mem_compl.mp b.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, hmem⟩)⟩
    refine ⟨⟨⟨T, hTcard⟩, e, g⟩, Subtype.ext (funext fun b => ?_)⟩
    dsimp [mkPlacement]
    by_cases hb : b ∈ T
    · simp [hb, e, f]
    · simp [hb, g]

/-- Exact count of placements `ω : Fin r → Fin n` whose singleton-cell set contains a given subset
`S : Finset (Fin n)`. -/
theorem card_filter_singletonCells_superset {n : ℕ} (S : Finset (Fin n)) (r : ℕ) :
    (Finset.univ.filter fun ω : Fin r → Fin n => S ⊆ singletonCells ω).card =
      r.choose S.card * S.card.factorial * (n - S.card) ^ (r - S.card) := by
  have hcard_sub :
      (Finset.univ.filter fun ω : Fin r → Fin n => S ⊆ singletonCells ω).card =
        Fintype.card {ω : Fin r → Fin n // S ⊆ singletonCells ω} := by
    rw [Fintype.card_subtype]
  rw [hcard_sub, ← Fintype.card_of_bijective (mkPlacement_bijective (n := n) (r := r) S)]
  rw [Fintype.card_sigma]
  have hfiber :
      ∀ T : {T : Finset (Fin r) // T.card = S.card},
        Fintype.card ((↥T.1 ≃ ↥S) × (↥(T.1ᶜ : Finset (Fin r)) → ↥(Sᶜ : Finset (Fin n)))) =
          S.card.factorial * (n - S.card) ^ (r - S.card) := by
    intro T
    rw [Fintype.card_prod]
    have heq_card : Fintype.card ↥T.1 = Fintype.card ↥S := by
      simpa [Fintype.card_coe] using T.2
    obtain ⟨e₀⟩ := Fintype.card_eq.mp heq_card
    rw [Fintype.card_equiv e₀, Fintype.card_coe, T.2, Fintype.card_fun]
    simp [Fintype.card_coe, T.2]
  simp only [hfiber, Finset.sum_const, smul_eq_mul]
  have hbase :
      (Finset.univ : Finset {T : Finset (Fin r) // T.card = S.card}).card = r.choose S.card := by
    rw [Finset.card_univ]
    have hequiv :
        {T : Finset (Fin r) // T.card = S.card} ≃
          ↥(Finset.powersetCard S.card (Finset.univ : Finset (Fin r))) :=
      { toFun := fun T => ⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩⟩
        invFun := fun T => ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩
        left_inv := fun T => Subtype.ext rfl
        right_inv := fun T => Subtype.ext rfl }
    rw [Fintype.card_congr hequiv, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [hbase, mul_assoc]

/-- Exact integer inclusion-exclusion identity for `captureCount n r t`. -/
theorem captureCount_eq_sum (n r t : ℕ) :
    (captureCount n r t : ℤ) =
      ∑ j ∈ Finset.Icc t n,
        (-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) * (n.choose j : ℤ) *
          (r.choose j : ℤ) * (j.factorial : ℤ) * (((n - j : ℕ) : ℤ) ^ (r - j)) := by
  have hstep1 :
      (captureCount n r t : ℤ) =
        ∑ ω : Fin r → Fin n, if (singletonCells ω).card = t then (1 : ℤ) else 0 := by
    rw [captureCount_apply]
    simp [card_singletonCells, Finset.sum_boole]
  rw [hstep1]
  have hstep2 :
      ∀ ω : Fin r → Fin n,
        (if (singletonCells ω).card = t then (1 : ℤ) else 0) =
          ∑ S : Finset (Fin n),
            if S ⊆ singletonCells ω then
              (-1 : ℤ) ^ (S.card - t) * (S.card.choose t : ℤ)
            else 0 := by
    intro ω
    rw [← sum_powerset_alternating_choose (singletonCells ω) t]
    rw [← Finset.sum_filter]
    congr 1
    ext S
    simp [Finset.mem_powerset]
  simp_rw [hstep2]
  rw [Finset.sum_comm]
  have hstep3 :
      ∀ S : Finset (Fin n),
        (∑ ω : Fin r → Fin n,
            if S ⊆ singletonCells ω then
              (-1 : ℤ) ^ (S.card - t) * (S.card.choose t : ℤ)
            else 0) =
          (-1 : ℤ) ^ (S.card - t) * (S.card.choose t : ℤ) *
            ((r.choose S.card : ℤ) * (S.card.factorial : ℤ) *
              (((n - S.card : ℕ) : ℤ) ^ (r - S.card))) := by
    intro S
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_singletonCells_superset S r]
    push_cast
    ring
  simp_rw [hstep3]
  have huniv_pow :
      (Finset.univ : Finset (Finset (Fin n))) =
        (Finset.univ : Finset (Fin n)).powerset := by
    ext S
    simp
  have hdisj :
      (↑(Finset.range ((Finset.univ : Finset (Fin n)).card + 1)) : Set ℕ).PairwiseDisjoint
        (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin n))) := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h₁ h₂
    exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  rw [huniv_pow, Finset.powerset_card_biUnion, Finset.sum_biUnion hdisj]
  have hcard_fin : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  rw [hcard_fin]
  have hstep4 :
      ∀ j ∈ Finset.range (n + 1),
        (∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            (-1 : ℤ) ^ (S.card - t) * (S.card.choose t : ℤ) *
              ((r.choose S.card : ℤ) * (S.card.factorial : ℤ) *
                (((n - S.card : ℕ) : ℤ) ^ (r - S.card)))) =
          (-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) * (n.choose j : ℤ) *
            (r.choose j : ℤ) * (j.factorial : ℤ) * (((n - j : ℕ) : ℤ) ^ (r - j)) := by
    intro j _
    have hconst :
        ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          (-1 : ℤ) ^ (S.card - t) * (S.card.choose t : ℤ) *
              ((r.choose S.card : ℤ) * (S.card.factorial : ℤ) *
                (((n - S.card : ℕ) : ℤ) ^ (r - S.card))) =
            (-1 : ℤ) ^ (j - t) * (j.choose t : ℤ) *
              ((r.choose j : ℤ) * (j.factorial : ℤ) *
                (((n - j : ℕ) : ℤ) ^ (r - j))) := by
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      hcard_fin, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hstep4]
  by_cases htn : t ≤ n
  · have hsub : Finset.Icc t n ⊆ Finset.range (n + 1) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)
    symm
    refine Finset.sum_subset hsub ?_
    intro j hj hnot
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc] at hnot
    have hlt : j < t := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  · have hlt_n : n < t := by omega
    have hempty : Finset.Icc t n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    refine Finset.sum_eq_zero ?_
    intro j hj
    rw [Finset.mem_range] at hj
    have hlt : j < t := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Combinatorial identity proving that the Dym–Luks inclusion-exclusion formula equals the
proportion `(captureCount n r t : ℚ) / (n : ℚ) ^ r` of placements capturing `t` balls. -/
theorem dymLuksProb_eq_captureCount_div (n r t : ℕ) :
    dymLuksProb n r t = (captureCount n r t : ℚ) / ((n : ℚ) ^ r) := by
  rw [dymLuksProb_def, ← Finset.sum_div]
  congr 1
  have hint := congrArg (Int.cast (R := ℚ)) (captureCount_eq_sum n r t)
  push_cast at hint
  exact hint.symm

/-- Real-valued combinatorial identity for `dymLuksProbReal`. -/
theorem dymLuksProbReal_eq_captureCount_div (n r t : ℕ) :
    dymLuksProbReal n r t = (captureCount n r t : ℝ) / ((n : ℝ) ^ r) := by
  rw [dymLuksProbReal_apply, dymLuksProb_eq_captureCount_div]
  push_cast
  rfl

/-! ### Section 3: Nonnegativity, stochasticity, `PMF` kernel, and Markov chain -/

/-- The Dym–Luks transition probabilities are nonnegative for all `n, r, t : ℕ`. -/
theorem dymLuksProb_nonneg (n r t : ℕ) : 0 ≤ dymLuksProb n r t := by
  rw [dymLuksProb_eq_captureCount_div]
  positivity

/-- Real-valued nonnegativity of `dymLuksProbReal`. -/
theorem dymLuksProbReal_nonneg (n r t : ℕ) : 0 ≤ dymLuksProbReal n r t := by
  rw [dymLuksProbReal_apply]
  exact_mod_cast dymLuksProb_nonneg n r t

/-- The Dym–Luks transition probabilities vanish whenever `t > r`. -/
theorem dymLuksProb_eq_zero_of_lt {n r t : ℕ} (ht : r < t) : dymLuksProb n r t = 0 := by
  rw [dymLuksProb_eq_captureCount_div, captureCount_eq_zero_of_lt ht, Nat.cast_zero, zero_div]

/-- Real-valued vanishing of `dymLuksProbReal` when `t > r`. -/
theorem dymLuksProbReal_eq_zero_of_lt {n r t : ℕ} (ht : r < t) : dymLuksProbReal n r t = 0 := by
  rw [dymLuksProbReal_apply, dymLuksProb_eq_zero_of_lt ht, Rat.cast_zero]

/-- The Dym–Luks transition probabilities vanish whenever `t > n`. -/
theorem dymLuksProb_eq_zero_of_cells_lt {n r t : ℕ} (ht : n < t) : dymLuksProb n r t = 0 := by
  rw [dymLuksProb_eq_captureCount_div, captureCount_eq_zero_of_cells_lt ht, Nat.cast_zero,
    zero_div]

/-- For `n ≥ 1`, the single-round capture probabilities sum to `1` over `0 ≤ t ≤ r`. -/
theorem sum_dymLuksProb {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ∑ t ∈ Finset.range (r + 1), dymLuksProb n r t = 1 := by
  simp_rw [dymLuksProb_eq_captureCount_div]
  rw [← Finset.sum_div]
  have hsum : (∑ t ∈ Finset.range (r + 1), (captureCount n r t : ℚ)) = (n : ℚ) ^ r := by
    exact_mod_cast sum_captureCount n r
  rw [hsum]
  have hne : ((n : ℚ) ^ r) ≠ 0 := pow_ne_zero r (by positivity)
  exact div_self hne

/-- Real-valued stochasticity of `dymLuksProbReal`. -/
theorem sum_dymLuksProbReal {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ∑ t ∈ Finset.range (r + 1), dymLuksProbReal n r t = 1 := by
  simp_rw [dymLuksProbReal_apply]
  exact_mod_cast sum_dymLuksProb hn r

/-- Every transition probability `dymLuksProb n r t` is at most `1`. -/
theorem dymLuksProb_le_one (n r t : ℕ) : dymLuksProb n r t ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [dymLuksProb_def]
      · rw [dymLuksProb_eq_zero_of_lt ht]
        norm_num
    · rw [dymLuksProb_eq_captureCount_div]
      push_cast
      rw [zero_pow (by omega), div_zero]
      norm_num
  · by_cases htr : t ≤ r
    · have hmem : t ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le htr)
      calc
        dymLuksProb n r t ≤ ∑ s ∈ Finset.range (r + 1), dymLuksProb n r s :=
          Finset.single_le_sum (fun s _ => dymLuksProb_nonneg n r s) hmem
        _ = 1 := sum_dymLuksProb hn r
    · rw [dymLuksProb_eq_zero_of_lt (by omega)]
      norm_num

/-- Real-valued upper bound `dymLuksProbReal n r t ≤ 1`. -/
theorem dymLuksProbReal_le_one (n r t : ℕ) : dymLuksProbReal n r t ≤ 1 := by
  rw [dymLuksProbReal_apply]
  exact_mod_cast dymLuksProb_le_one n r t

/-- The `ℝ≥0∞`-valued single-step transition weights from `r` to `m ∈ {0, ..., r}` sum to `1`. -/
theorem sum_dymLuksStepWeight {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (∑ m ∈ Finset.range (r + 1),
      if m ≤ r then ENNReal.ofReal (dymLuksProbReal n r (r - m)) else 0) = 1 := by
  have hcond :
      ∀ m ∈ Finset.range (r + 1),
        (if m ≤ r then ENNReal.ofReal (dymLuksProbReal n r (r - m)) else 0) =
          ENNReal.ofReal (dymLuksProbReal n r (r - m)) := by
    intro m hm
    rw [Finset.mem_range] at hm
    exact ite_eq_left_iff.mpr fun hnot => False.elim (hnot (Nat.lt_succ_iff.mp hm))
  rw [Finset.sum_congr rfl hcond]
  have hrefl :
      (∑ m ∈ Finset.range (r + 1), ENNReal.ofReal (dymLuksProbReal n r (r - m))) =
        ∑ t ∈ Finset.range (r + 1), ENNReal.ofReal (dymLuksProbReal n r t) := by
    refine Finset.sum_bij (fun m _ => r - m) ?_ ?_ ?_ ?_
    · intro m _
      rw [Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_range] at hm₁ hm₂
      omega
    · intro t ht
      rw [Finset.mem_range] at ht
      exact ⟨r - t, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  rw [hrefl, ← ENNReal.ofReal_sum_of_nonneg (fun t _ => dymLuksProbReal_nonneg n r t),
    sum_dymLuksProbReal hn r, ENNReal.ofReal_one]

/-- Single-step probability mass function on `ℕ` for the Dym–Luks ball-and-cell game with `n ≥ 1`
cells from current state `r`, assigning weight `P_{r, r - t}(n)` to `r - t` for `0 ≤ t ≤ r`. -/
noncomputable def dymLuksStepPMF (n : ℕ) (hn : 1 ≤ n) (r : ℕ) : PMF ℕ :=
  PMF.ofFinset
    (fun m => if m ≤ r then ENNReal.ofReal (dymLuksProbReal n r (r - m)) else 0)
    (Finset.range (r + 1))
    (sum_dymLuksStepWeight hn r)
    (fun _ hm => ite_eq_right_iff.mpr fun hp =>
      False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))))

theorem dymLuksStepPMF_def (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    dymLuksStepPMF n hn r =
      PMF.ofFinset
        (fun m => if m ≤ r then ENNReal.ofReal (dymLuksProbReal n r (r - m)) else 0)
        (Finset.range (r + 1))
        (sum_dymLuksStepWeight hn r)
        (fun _ hm => ite_eq_right_iff.mpr fun hp =>
          False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)))) := by
  rfl

@[simp]
theorem dymLuksStepPMF_apply (n : ℕ) (hn : 1 ≤ n) (r m : ℕ) :
    dymLuksStepPMF n hn r m =
      if m ≤ r then ENNReal.ofReal (dymLuksProbReal n r (r - m)) else 0 := by
  rw [dymLuksStepPMF_def, PMF.ofFinset_apply]

/-- Evaluation of `dymLuksStepPMF n hn r` at state `r - t` for `t ≤ r`. -/
theorem dymLuksStepPMF_apply_sub (n : ℕ) (hn : 1 ≤ n) {r t : ℕ} (ht : t ≤ r) :
    dymLuksStepPMF n hn r (r - t) = ENNReal.ofReal (dymLuksProbReal n r t) := by
  rw [dymLuksStepPMF_apply,
    ite_eq_left_iff.mpr fun h => False.elim (h (Nat.sub_le r t)),
    Nat.sub_sub_self ht]

/-- `dymLuksStepPMF n hn r` assigns zero mass strictly above `r`. -/
theorem dymLuksStepPMF_apply_of_lt (n : ℕ) (hn : 1 ≤ n) {r m : ℕ} (hm : r < m) :
    dymLuksStepPMF n hn r m = 0 := by
  rw [dymLuksStepPMF_apply,
    ite_eq_right_iff.mpr fun h => False.elim ((by omega : ¬ m ≤ r) h)]

/-- The support of `dymLuksStepPMF n hn r` is contained in `{r - t | t ≤ r}`. -/
theorem support_dymLuksStepPMF_subset (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    (dymLuksStepPMF n hn r).support ⊆ {m : ℕ | ∃ t ≤ r, m = r - t} := by
  intro m hm
  rw [PMF.mem_support_iff, dymLuksStepPMF_apply] at hm
  by_cases hmr : m ≤ r
  · exact ⟨r - m, Nat.sub_le r m, (Nat.sub_sub_self hmr).symm⟩
  · simp [hmr] at hm

/-- With `0` balls, `0` balls are captured with probability `1`. -/
theorem dymLuksProb_zero_zero (n : ℕ) : dymLuksProb n 0 0 = 1 := by
  rw [dymLuksProb_eq_captureCount_div]
  have hcap : captureCount n 0 0 = 1 := by
    rw [captureCount_apply]
    have hfilt :
        (Finset.univ.filter fun ω : Fin 0 → Fin n => capturedCount ω = 0) = Finset.univ := by
      ext ω
      simp [capturedCount_apply, capturedBalls_def]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
  rw [hcap]
  simp

/-- Real-valued identity `dymLuksProbReal n 0 0 = 1`. -/
theorem dymLuksProbReal_zero_zero (n : ℕ) : dymLuksProbReal n 0 0 = 1 := by
  rw [dymLuksProbReal_apply, dymLuksProb_zero_zero, Rat.cast_one]

/-- State `0` is absorbing under `dymLuksStepPMF`. -/
theorem dymLuksStepPMF_zero (n : ℕ) (hn : 1 ≤ n) :
    dymLuksStepPMF n hn 0 = PMF.pure 0 := by
  ext m
  rw [dymLuksStepPMF_apply, PMF.pure_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [dymLuksProb_zero_zero]
  · have hnot : ¬ m ≤ 0 := by omega
    have hne : m ≠ 0 := by omega
    simp [hnot, hne]

/-- Markov transition kernel on `ℕ` for the Dym–Luks ball-and-cell game with `n ≥ 1` cells. -/
noncomputable def dymLuksKernel (n : ℕ) (hn : 1 ≤ n) : Kernel ℕ ℕ :=
  Kernel.ofPMF (dymLuksStepPMF n hn)

theorem dymLuksKernel_def (n : ℕ) (hn : 1 ≤ n) :
    dymLuksKernel n hn = Kernel.ofPMF (dymLuksStepPMF n hn) := by
  rfl

/-- `dymLuksKernel n hn` is a Markov kernel. -/
instance instIsMarkovKernelDymLuksKernel (n : ℕ) (hn : 1 ≤ n) :
    IsMarkovKernel (dymLuksKernel n hn) := by
  rw [dymLuksKernel_def]
  infer_instance

@[simp]
theorem dymLuksKernel_apply (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    dymLuksKernel n hn r = (dymLuksStepPMF n hn r).toMeasure := by
  rw [dymLuksKernel_def, Kernel.ofPMF_apply]

/-- Singleton transition probability of `dymLuksKernel`. -/
theorem dymLuksKernel_apply_singleton (n : ℕ) (hn : 1 ≤ n) (r m : ℕ) :
    dymLuksKernel n hn r {m} = dymLuksStepPMF n hn r m := by
  rw [dymLuksKernel_def, Kernel.ofPMF_apply_singleton]

/-- State `0` is an absorbing Dirac state of `dymLuksKernel`. -/
theorem dymLuksKernel_zero (n : ℕ) (hn : 1 ≤ n) :
    dymLuksKernel n hn 0 = Measure.dirac 0 := by
  rw [dymLuksKernel_apply, dymLuksStepPMF_zero, PMF.toMeasure_pure]

/-- Canonical path-space measure on `ℕ → ℕ` of the Dym–Luks Markov chain started at `r` balls
with `n ≥ 1` cells. -/
noncomputable def dymLuksChainLaw (n : ℕ) (hn : 1 ≤ n) (r : ℕ) : Measure (ℕ → ℕ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac r) (dymLuksKernel n hn)

theorem dymLuksChainLaw_def (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    dymLuksChainLaw n hn r =
      TauCeti.Probability.markovChainLaw (Measure.dirac r) (dymLuksKernel n hn) := by
  rfl

/-- `dymLuksChainLaw n hn r` is a probability measure on sample paths `ℕ → ℕ`. -/
instance instIsProbabilityMeasureDymLuksChainLaw (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    IsProbabilityMeasure (dymLuksChainLaw n hn r) := by
  rw [dymLuksChainLaw_def]
  infer_instance

/-- Initial marginal of `dymLuksChainLaw n hn r` at time `0`. -/
theorem dymLuksChainLaw_map_eval_zero (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    (dymLuksChainLaw n hn r).map (fun ω => ω 0) = Measure.dirac r := by
  rw [dymLuksChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero]

/-- One-step marginal evolution of `dymLuksChainLaw n hn r`. -/
theorem dymLuksChainLaw_map_eval_succ (n : ℕ) (hn : 1 ≤ n) (r k : ℕ) :
    (dymLuksChainLaw n hn r).map (fun ω => ω (k + 1)) =
      dymLuksKernel n hn ∘ₘ ((dymLuksChainLaw n hn r).map fun ω => ω k) := by
  rw [dymLuksChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_succ]

/-! ### Section 4: Closed-form evaluations for `n = 2` and small ball counts -/

private theorem finset_icc_zero_two : Finset.Icc (0 : ℕ) 2 = {0, 1, 2} := by decide

private theorem finset_icc_one_two : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide

private theorem finset_icc_two_two : Finset.Icc (2 : ℕ) 2 = {2} := by decide

/-- For `n = 2` cells and `r ≥ 3` balls, the probability of capturing `0` balls in one trial is
`1 - r / 2 ^ (r - 1)`. -/
theorem dymLuksProb_two_zero_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    dymLuksProb 2 r 0 = 1 - (r : ℚ) / 2 ^ (r - 1) := by
  rw [dymLuksProb_def, finset_icc_zero_two]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  have hzero_pow : ((0 : ℚ) ^ (r - 2)) = 0 := zero_pow (by omega)
  have hpow2 : ((2 : ℚ) ^ r) = 2 * (2 : ℚ) ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
  norm_num [Nat.choose_zero_right, Nat.choose_one_right, hzero_pow]
  rw [hpow2]
  have hne : ((2 : ℚ) ^ (r - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hne]
  ring

/-- For `n = 2` cells and `r ≥ 3` balls, the probability of capturing `1` ball in one trial is
`r / 2 ^ (r - 1)`. -/
theorem dymLuksProb_two_one_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    dymLuksProb 2 r 1 = (r : ℚ) / 2 ^ (r - 1) := by
  rw [dymLuksProb_def, finset_icc_one_two]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  have hzero_pow : ((0 : ℚ) ^ (r - 2)) = 0 := zero_pow (by omega)
  have hpow2 : ((2 : ℚ) ^ r) = 2 * (2 : ℚ) ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
  norm_num [Nat.choose_one_right, hzero_pow]
  rw [hpow2]
  have hne : ((2 : ℚ) ^ (r - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hne]

/-- For `n = 2` cells and `r ≥ 3` balls, it is impossible to capture `t ≥ 2` balls in one
trial. -/
theorem dymLuksProb_two_of_two_le {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    dymLuksProb 2 r t = 0 := by
  by_cases ht2 : t = 2
  · subst ht2
    rw [dymLuksProb_def, finset_icc_two_two, Finset.sum_singleton]
    have hzero_pow : ((0 : ℚ) ^ (r - 2)) = 0 := zero_pow (by omega)
    norm_num [hzero_pow]
  · exact dymLuksProb_eq_zero_of_cells_lt (by omega)

/-- With `r ≥ 2` balls, the probability `P_{r, 1}(n)` of capturing `r - 1` balls in one trial
vanishes for every `n`. -/
theorem dymLuksProb_sub_one_eq_zero {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    dymLuksProb n r (r - 1) = 0 := by
  rw [dymLuksProb_eq_captureCount_div]
  have hcap : captureCount n r (r - 1) = 0 := by
    rw [captureCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ω _
    exact capturedCount_ne_sub_one hr ω
  rw [hcap, Nat.cast_zero, zero_div]

/-- With `1` ball and `n ≥ 1` cells, the ball is captured on the first trial with probability
`1`. -/
theorem dymLuksProb_one_one {n : ℕ} (hn : 1 ≤ n) : dymLuksProb n 1 1 = 1 := by
  rw [dymLuksProb_eq_captureCount_div]
  have hcap : captureCount n 1 1 = n := by
    rw [captureCount_apply]
    have hfilt :
        (Finset.univ.filter fun ω : Fin 1 → Fin n => capturedCount ω = 1) = Finset.univ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [capturedCount_eq_iff_injective]
      exact fun (a b : Fin 1) _ => Subsingleton.elim a b
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one]
  rw [hcap, pow_one]
  have hne : (n : ℚ) ≠ 0 := by positivity
  exact div_self hne

/-- With `1` ball, the probability of capturing `0` balls in one trial is `0` for all `n`. -/
theorem dymLuksProb_one_zero (n : ℕ) : dymLuksProb n 1 0 = 0 := by
  rw [dymLuksProb_eq_captureCount_div]
  have hcap : captureCount n 1 0 = 0 := by
    rw [captureCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ω _
    have h1 : capturedCount ω = 1 :=
      (capturedCount_eq_iff_injective ω).mpr fun (a b : Fin 1) _ => Subsingleton.elim a b
    omega
  rw [hcap, Nat.cast_zero, zero_div]

private theorem captureCount_two_zero (n : ℕ) : captureCount n 2 0 = n := by
  rw [captureCount_apply]
  have hiff : ∀ ω : Fin 2 → Fin n, capturedCount ω = 0 ↔ ω 0 = ω 1 := by
    intro ω
    rw [capturedCount_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h
      have h0 := h 0
      rw [mem_capturedBalls] at h0
      push Not at h0
      obtain ⟨b', hb'_eq, hb'_ne⟩ := h0
      fin_cases b'
      · exact False.elim (hb'_ne rfl)
      · exact hb'_eq.symm
    · intro h01 b hb
      rw [mem_capturedBalls] at hb
      fin_cases b
      · exact absurd (hb 1 h01.symm) (by decide)
      · exact absurd (hb 0 h01) (by decide)
  simp_rw [hiff]
  rw [← Fintype.card_subtype,
    ← Fintype.card_of_bijective (f := fun c : Fin n => (⟨fun _ => c, rfl⟩ :
      {ω : Fin 2 → Fin n // ω 0 = ω 1})) ?_, Fintype.card_fin]
  constructor
  · intro c₁ c₂ h
    exact congrFun (congrArg Subtype.val h) 0
  · rintro ⟨ω, hω⟩
    refine ⟨ω 0, Subtype.ext (funext fun b => ?_)⟩
    fin_cases b
    · rfl
    · simpa using hω

/-- With `2` balls and `n ≥ 1` cells, the probability of capturing `0` balls in one trial is
`1 / n`. -/
theorem dymLuksProb_two_zero {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 2 0 = 1 / (n : ℚ) := by
  rw [dymLuksProb_eq_captureCount_div, captureCount_two_zero]
  have hne : (n : ℚ) ≠ 0 := by positivity
  field_simp [hne]

/-- With `2` balls and `n` cells, the probability of capturing `1` ball in one trial is `0`. -/
theorem dymLuksProb_two_one (n : ℕ) : dymLuksProb n 2 1 = 0 :=
  dymLuksProb_sub_one_eq_zero (le_refl 2) n

/-- With `2` balls and `n ≥ 1` cells, the probability of capturing both balls in one trial is
`(n - 1) / n`. -/
theorem dymLuksProb_two_two {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 2 2 = ((n : ℚ) - 1) / (n : ℚ) := by
  have hsum := sum_dymLuksProb hn 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  rw [dymLuksProb_two_zero hn, dymLuksProb_two_one n] at hsum
  have hne : (n : ℚ) ≠ 0 := by positivity
  have hgoal : dymLuksProb n 2 2 = 1 - 1 / (n : ℚ) := by linarith
  rw [hgoal]
  field_simp [hne]

/-- For `n ≥ 2` cells and `r ≥ 1` balls, there is strictly positive probability of capturing at
least one ball in a round, i.e. `P_{r, r}(n) = dymLuksProb n r 0 < 1`. -/
theorem dymLuksProb_zero_lt_one {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    dymLuksProb n r 0 < 1 := by
  rw [dymLuksProb_eq_captureCount_div]
  let ω₀ : Fin r → Fin n := fun b =>
    if b = ⟨0, hr⟩ then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have h0_cap : (⟨0, hr⟩ : Fin r) ∈ capturedBalls ω₀ := by
    rw [mem_capturedBalls]
    intro b' hb'
    dsimp [ω₀] at hb'
    by_cases hb0 : b' = ⟨0, hr⟩
    · exact hb0
    · simp [hb0] at hb'
  have hne0 : capturedCount ω₀ ≠ 0 := by
    rw [capturedCount_apply, Finset.card_ne_zero]
    exact ⟨⟨0, hr⟩, h0_cap⟩
  have hlt_card : captureCount n r 0 < n ^ r := by
    rw [captureCount_apply]
    have hssub :
        (Finset.univ.filter fun ω : Fin r → Fin n => capturedCount ω = 0) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hmem : ω₀ ∈ Finset.univ.filter (fun ω : Fin r → Fin n => capturedCount ω = 0) := by
        rw [heq]
        exact Finset.mem_univ ω₀
      exact hne0 (Finset.mem_filter.mp hmem).2
    calc
      (Finset.univ.filter fun ω : Fin r → Fin n => capturedCount ω = 0).card <
          (Finset.univ : Finset (Fin r → Fin n)).card := Finset.card_lt_card hssub
      _ = n ^ r := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hpos : (0 : ℚ) < (n : ℚ) ^ r := pow_pos (by positivity) r
  rw [div_lt_one hpos]
  exact_mod_cast hlt_card

/-- Real-valued strict inequality `dymLuksProbReal n r 0 < 1` for `n ≥ 2` and `r ≥ 1`. -/
theorem dymLuksProbReal_zero_lt_one {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    dymLuksProbReal n r 0 < 1 := by
  rw [dymLuksProbReal_apply]
  exact_mod_cast dymLuksProb_zero_lt_one hn hr

/-- Real-valued identity `dymLuksProbReal 2 r 0 = 1 - r / 2 ^ (r - 1)` for `r ≥ 3`. -/
theorem dymLuksProbReal_two_zero_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    dymLuksProbReal 2 r 0 = 1 - (r : ℝ) / 2 ^ (r - 1) := by
  rw [dymLuksProbReal_apply, dymLuksProb_two_zero_of_three_le hr]
  push_cast
  rfl

/-- Real-valued identity `dymLuksProbReal 2 r 1 = r / 2 ^ (r - 1)` for `r ≥ 3`. -/
theorem dymLuksProbReal_two_one_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    dymLuksProbReal 2 r 1 = (r : ℝ) / 2 ^ (r - 1) := by
  rw [dymLuksProbReal_apply, dymLuksProb_two_one_of_three_le hr]
  push_cast
  rfl

/-- Real-valued identity `dymLuksProbReal 2 r t = 0` for `r ≥ 3` and `t ≥ 2`. -/
theorem dymLuksProbReal_two_of_two_le {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    dymLuksProbReal 2 r t = 0 := by
  rw [dymLuksProbReal_apply, dymLuksProb_two_of_two_le hr ht, Rat.cast_zero]

/-- Real-valued vanishing `dymLuksProbReal n r (r - 1) = 0` for `r ≥ 2`. -/
theorem dymLuksProbReal_sub_one_eq_zero {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    dymLuksProbReal n r (r - 1) = 0 := by
  rw [dymLuksProbReal_apply, dymLuksProb_sub_one_eq_zero hr n, Rat.cast_zero]

/-- Real-valued identity `dymLuksProbReal n 1 1 = 1` for `n ≥ 1`. -/
theorem dymLuksProbReal_one_one {n : ℕ} (hn : 1 ≤ n) : dymLuksProbReal n 1 1 = 1 := by
  rw [dymLuksProbReal_apply, dymLuksProb_one_one hn, Rat.cast_one]

/-- Real-valued identity `dymLuksProbReal n 1 0 = 0`. -/
theorem dymLuksProbReal_one_zero (n : ℕ) : dymLuksProbReal n 1 0 = 0 := by
  rw [dymLuksProbReal_apply, dymLuksProb_one_zero n, Rat.cast_zero]

/-- Real-valued identity `dymLuksProbReal n 2 0 = 1 / n` for `n ≥ 1`. -/
theorem dymLuksProbReal_two_zero {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 2 0 = 1 / (n : ℝ) := by
  rw [dymLuksProbReal_apply, dymLuksProb_two_zero hn]
  push_cast
  rfl

/-- Real-valued identity `dymLuksProbReal n 2 1 = 0`. -/
theorem dymLuksProbReal_two_one (n : ℕ) : dymLuksProbReal n 2 1 = 0 := by
  rw [dymLuksProbReal_apply, dymLuksProb_two_one n, Rat.cast_zero]

/-- Real-valued identity `dymLuksProbReal n 2 2 = (n - 1) / n` for `n ≥ 1`. -/
theorem dymLuksProbReal_two_two {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 2 2 = ((n : ℝ) - 1) / (n : ℝ) := by
  rw [dymLuksProbReal_apply, dymLuksProb_two_two hn]
  push_cast
  rfl

end Papers.arxiv_2301_05633
