module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Yao, Waleed Abu Laban, Christian
   Häger, Alexandre Graell i Amat, Henry D. Pfister, "Belief Propagation Decoding of Quantum
   LDPC Codes with Guided Decimation", arXiv:2312.10950 (v1), https://arxiv.org/abs/2312.10950v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10950.StabilizerCodes

import Mathlib.Tactic.FinCases

/-!
# Sampling Decoding for Stabilizer Codes and DQML vs. Sampling Error Bounds

Formalizes Section 2.3 (Eqs. 13–14), Section 4.1 (`\label{subsec:sampling}`, Eqs. 29–30, and
Theorem 1 `\label{thm:DQML_vs_sampling}`), and Appendix A (`main.tex:1903–1959`, Eqs. 44–45) of
Yao, Abu Laban, Häger, Graell i Amat, and Pfister, *Belief Propagation Decoding of Quantum LDPC
Codes with Guided Decimation* (`arXiv:2312.10950v1`), under standard Lean axioms on top of
`Papers.arxiv_2312_10950.StabilizerCodes`.

## Main declarations

* **Pauli Distributions, QML, and Coset Sampling (Section 2.3 & Section 4.1)**:
  `IsPauliErrorPMF`, `syndromeProb`, `samplingErrorPosterior`, `IsQMLDecoder`, `qmlDecoder`,
  `StabilizerCoset`, `cosetProb`, `cosetSyndrome`, `samplingCosetPosterior`,
  `samplingCosetPosterior_eq_div`, `sum_samplingCosetPosterior`.
* **DQML vs. Sampling Bounds (Section 2.3, Section 4.1 & Appendix A)**:
  `IsDQMLCosetDecoder`, `dqmlCosetDecoder`, `dqmlCosetDecoder_spec`, `cosetDecoderErrorProb`,
  `dqmlSuccessProb`, `dqmlErrorProb`, `samplingSuccessProb`, `samplingErrorProb`,
  `dqmlErrorProb_eq_sum_sub_max`, `samplingErrorProb_eq_sum_sub_sq`,
  `one_sub_sum_sq_ge_one_sub_max`, `one_sub_sum_sq_le_one_sub_max_sq`,
  `samplingErrorProb_le_one_sub_sq`, and Theorem 1 `theorem_dqml_vs_sampling`.
* **Non-Vacuity Witness & Appendix A Display-Typo Refutation**:
  `threeQubitRepHx`, `threeQubitRepHz`, `threeQubitRepPMF`, `threeQubitRep_nonvacuous`,
  and `appendixA_eq45_literal_false`.

## Formalization notes

In Appendix A, Equation (45) (`main.tex:1934–1957`, `arXiv:2312.10950v1`), a misplaced parenthesis
on line 1955 prints $1 - (1 - P_{\mathrm{DQML}}^2)$ instead of $1 - (1 - P_{\mathrm{DQML}})^2$
(and lines 1952–1954 omit the sum over $S$ inside the square). The sharp repair is proved in
`samplingErrorProb_le_one_sub_sq`, and the literal inequality is refuted on the 3-qubit
repetition code in `appendixA_eq45_literal_false`.
-/

public section
noncomputable section

open Finset Function Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2312_10950

/-! ### 1. Pauli Error Distributions, Syndrome Posteriors, and QML Decoding -/

section PauliErrorDistributions
variable {m n : ℕ} (Hx Hz : Matrix (Fin m) (Fin n) (ZMod 2))

/-- A probability mass function over $n$-qubit Pauli error pairs $e = (x, z)$ is valid if it is
entrywise nonnegative and sums to $1$. -/
def IsPauliErrorPMF (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) : Prop :=
  (∀ e, 0 ≤ P e) ∧ ∑ e, P e = 1

theorem isPauliErrorPMF_def (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) :
    IsPauliErrorPMF P = ((∀ e, 0 ≤ P e) ∧ ∑ e, P e = 1) := by rfl

@[simp, grind =]
theorem isPauliErrorPMF_iff {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ} :
    IsPauliErrorPMF P ↔ (∀ e, 0 ≤ P e) ∧ ∑ e, P e = 1 := by rfl

/-- Marginal syndrome probability $\Pr(S = s) = \sum_{e : \mathrm{syndrome}(e) = s} P(e)$. -/
def syndromeProb (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) (s : Fin m → ZMod 2) : ℝ :=
  ∑ e : (Fin n → ZMod 2) × (Fin n → ZMod 2), if pauliSyndrome Hx Hz e = s then P e else 0

theorem syndromeProb_def (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) (s : Fin m → ZMod 2) :
    syndromeProb Hx Hz P s =
      ∑ e : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        if pauliSyndrome Hx Hz e = s then P e else 0 := by rfl

theorem syndromeProb_nonneg {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    (hP : IsPauliErrorPMF P) (s : Fin m → ZMod 2) : 0 ≤ syndromeProb Hx Hz P s := by
  rw [syndromeProb_def]
  exact Finset.sum_nonneg fun e _ ↦ by split_ifs; exacts [hP.1 e, le_rfl]

theorem le_syndromeProb_pauliSyndrome {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    (hP : IsPauliErrorPMF P) (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    P e ≤ syndromeProb Hx Hz P (pauliSyndrome Hx Hz e) := by
  rw [syndromeProb_def]
  simpa using Finset.single_le_sum
    (f := fun e' : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
      if pauliSyndrome Hx Hz e' = pauliSyndrome Hx Hz e then P e' else 0)
    (fun e' _ ↦ by split_ifs; exacts [hP.1 e', le_rfl]) (Finset.mem_univ e)

theorem sum_syndromeProb_eq_one {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    (hP : IsPauliErrorPMF P) : ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s = 1 := by
  simp only [syndromeProb_def]; rw [Finset.sum_comm]; simpa using hP.2

private lemma sum_syndromeProb_mul_one_sub {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    (hP : IsPauliErrorPMF P) (f : (Fin m → ZMod 2) → ℝ) :
    (∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s * (1 - f s)) =
      1 - ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s * f s := by
  have hsplit : (∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s * (1 - f s)) =
      (∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s) -
      ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s * f s := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsplit, sum_syndromeProb_eq_one Hx Hz hP]

/-- Conditional error posterior of the sampling decoder given syndrome $S = s$:
$\Pr((X, Z) = (x, z) \mid S = s) = \mathbf{1}_{\mathrm{syndrome}(x, z) = s} P(x, z) / \Pr(S = s)$.
-/
def samplingErrorPosterior (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (s : Fin m → ZMod 2) (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℝ :=
  if pauliSyndrome Hx Hz e = s then P e / syndromeProb Hx Hz P s else 0

theorem samplingErrorPosterior_def (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (s : Fin m → ZMod 2) (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    samplingErrorPosterior Hx Hz P s e =
      if pauliSyndrome Hx Hz e = s then P e / syndromeProb Hx Hz P s else 0 := by rfl

theorem samplingErrorPosterior_nonneg {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    (hP : IsPauliErrorPMF P) (s : Fin m → ZMod 2)
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    0 ≤ samplingErrorPosterior Hx Hz P s e := by
  rw [samplingErrorPosterior_def]
  split_ifs
  · exact div_nonneg (hP.1 e) (syndromeProb_nonneg Hx Hz hP s)
  · exact le_rfl

theorem sum_samplingErrorPosterior_eq_one (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    {s : Fin m → ZMod 2} (hs : 0 < syndromeProb Hx Hz P s) :
    ∑ e : (Fin n → ZMod 2) × (Fin n → ZMod 2), samplingErrorPosterior Hx Hz P s e = 1 := by
  simp only [samplingErrorPosterior_def]
  have hpull :
      (∑ e : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        if pauliSyndrome Hx Hz e = s then P e / syndromeProb Hx Hz P s else 0) =
      (∑ e : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        if pauliSyndrome Hx Hz e = s then P e else 0) / syndromeProb Hx Hz P s := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  rw [hpull, ← syndromeProb_def, div_self hs.ne']

/-- A decoder `dec` is a Quantum Maximum Likelihood (QML) decoder if `dec s` maximizes
$\Pr((X, Z) = e \mid S = s)$ over all $e \in \mathbb{F}_2^n \times \mathbb{F}_2^n$. -/
def IsQMLDecoder (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (dec : (Fin m → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Prop :=
  ∀ s e, samplingErrorPosterior Hx Hz P s e ≤ samplingErrorPosterior Hx Hz P s (dec s)

theorem isQMLDecoder_def (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (dec : (Fin m → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    IsQMLDecoder Hx Hz P dec =
      (∀ s e, samplingErrorPosterior Hx Hz P s e ≤
        samplingErrorPosterior Hx Hz P s (dec s)) := by rfl

@[simp, grind =]
theorem isQMLDecoder_iff {Hx Hz : Matrix (Fin m) (Fin n) (ZMod 2)}
    {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    {dec : (Fin m → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    IsQMLDecoder Hx Hz P dec ↔
      ∀ s e, samplingErrorPosterior Hx Hz P s e ≤
        samplingErrorPosterior Hx Hz P s (dec s) := by rfl

private lemma exists_max_on_univ {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) :
    ∃ a₀ : α, ∀ a : α, f a ≤ f a₀ := by
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨a₀, fun a ↦ ha₀ a (Finset.mem_univ a)⟩

/-- Canonical QML decoder choosing a maximizer of `samplingErrorPosterior Hx Hz P s`. -/
def qmlDecoder (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) (s : Fin m → ZMod 2) :
    (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  Classical.choose (exists_max_on_univ (samplingErrorPosterior Hx Hz P s))

theorem isQMLDecoder_qmlDecoder (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) :
    IsQMLDecoder Hx Hz P (qmlDecoder Hx Hz P) :=
  fun s ↦ Classical.choose_spec (exists_max_on_univ (samplingErrorPosterior Hx Hz P s))

end PauliErrorDistributions

/-! ### 2. Stabilizer Cosets and Coset Sampling Equivalence -/

section StabilizerCosets
variable {m n : ℕ} (Hx Hz : Matrix (Fin m) (Fin n) (ZMod 2))

/-- Quotient group $\mathcal{P}_n / \mathcal{S}$ of stabilizer cosets $E\mathcal{S}$ in the
binary symplectic Pauli space $\mathbb{F}_2^n \times \mathbb{F}_2^n$. -/
abbrev StabilizerCoset : Type :=
  ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ⧸ (stabilizerSubspace Hx Hz).toAddSubgroup

/-- Unconditional probability $\Pr(E\mathcal{S} = C) = \sum_{e \in C} P(e)$ of coset $C$. -/
def cosetProb (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (C : StabilizerCoset Hx Hz) : ℝ :=
  ∑ e : (Fin n → ZMod 2) × (Fin n → ZMod 2),
    Set.indicator {e | (QuotientAddGroup.mk e : StabilizerCoset Hx Hz) = C} P e

theorem cosetProb_def (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (C : StabilizerCoset Hx Hz) :
    cosetProb Hx Hz P C =
      ∑ e : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        Set.indicator {e | (QuotientAddGroup.mk e : StabilizerCoset Hx Hz) = C} P e := by rfl

/-- Conditional coset posterior $\Pr(E\mathcal{S} = C \mid S = s)$ obtained by summing the
sampling error posterior over all $e \in C$. -/
def samplingCosetPosterior (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (s : Fin m → ZMod 2) (C : StabilizerCoset Hx Hz) : ℝ :=
  ∑ e : (Fin n → ZMod 2) × (Fin n → ZMod 2),
    Set.indicator {e | (QuotientAddGroup.mk e : StabilizerCoset Hx Hz) = C}
      (samplingErrorPosterior Hx Hz P s) e

theorem samplingCosetPosterior_def (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (s : Fin m → ZMod 2) (C : StabilizerCoset Hx Hz) :
    samplingCosetPosterior Hx Hz P s C =
      ∑ e : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        Set.indicator {e | (QuotientAddGroup.mk e : StabilizerCoset Hx Hz) = C}
          (samplingErrorPosterior Hx Hz P s) e := by rfl

/-- Under `symplecticCommuteCondition Hx Hz`, errors in the same stabilizer coset share the same
syndrome. -/
theorem pauliSyndrome_eq_of_mk_eq {Hx Hz : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hComm : symplecticCommuteCondition Hx Hz)
    {e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (hmk : (QuotientAddGroup.mk e₁ : StabilizerCoset Hx Hz) = QuotientAddGroup.mk e₂) :
    pauliSyndrome Hx Hz e₁ = pauliSyndrome Hx Hz e₂ := by
  have hmem : -e₁ + e₂ ∈ stabilizerSubspace Hx Hz := QuotientAddGroup.eq.mp hmk
  have hneg : -e₁ = e₁ := by ext i <;> exact CharTwo.neg_eq _
  rw [hneg] at hmem
  exact (pauliSyndrome_eq_iff_add_mem_symplecticNormalizer Hx Hz e₁ e₂).mpr
    ((stabilizerSubspace_le_symplecticNormalizer_iff Hx Hz).mpr hComm hmem)

/-- Well-defined syndrome of a stabilizer coset $C \in \mathcal{P}_n / \mathcal{S}$. -/
def cosetSyndrome (hComm : symplecticCommuteCondition Hx Hz) (C : StabilizerCoset Hx Hz) :
    Fin m → ZMod 2 :=
  Quotient.liftOn' C (pauliSyndrome Hx Hz) fun _ _ hrel ↦
    pauliSyndrome_eq_of_mk_eq hComm (Quotient.sound hrel)

@[simp, grind =]
theorem cosetSyndrome_mk (hComm : symplecticCommuteCondition Hx Hz)
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    cosetSyndrome Hx Hz hComm (QuotientAddGroup.mk e) = pauliSyndrome Hx Hz e := by rfl

/-- Coset sampling equivalence: under `symplecticCommuteCondition Hx Hz`, sampling from the error
posterior induces the exact conditional coset posterior
$\Pr(E\mathcal{S} = C \mid S = s) =
\mathbf{1}_{\mathrm{syndrome}(C) = s} \Pr(E\mathcal{S} = C) / \Pr(S = s)$. -/
theorem samplingCosetPosterior_eq_div (hComm : symplecticCommuteCondition Hx Hz)
    (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) (s : Fin m → ZMod 2)
    (C : StabilizerCoset Hx Hz) :
    samplingCosetPosterior Hx Hz P s C =
      if cosetSyndrome Hx Hz hComm C = s then
        cosetProb Hx Hz P C / syndromeProb Hx Hz P s
      else 0 := by
  classical
  rw [samplingCosetPosterior_def, cosetProb_def, Finset.sum_div]
  simp only [Set.indicator, Set.mem_ofPred_eq]
  split_ifs with hCs
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with hmk
    · have hes : pauliSyndrome Hx Hz e = s := by
        rw [← cosetSyndrome_mk Hx Hz hComm e, hmk, hCs]
      simp [samplingErrorPosterior_def, hes]
    · simp
  · refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with hmk
    · have hes : pauliSyndrome Hx Hz e ≠ s := by
        rw [← cosetSyndrome_mk Hx Hz hComm e, hmk]; exact hCs
      simp [samplingErrorPosterior_def, hes]
    · rfl

theorem samplingCosetPosterior_nonneg {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    (hP : IsPauliErrorPMF P) (s : Fin m → ZMod 2) (C : StabilizerCoset Hx Hz) :
    0 ≤ samplingCosetPosterior Hx Hz P s C := by
  classical
  rw [samplingCosetPosterior_def]
  exact Finset.sum_nonneg fun e _ ↦ Set.indicator_nonneg
    (fun _ _ ↦ samplingErrorPosterior_nonneg Hx Hz hP s e) e

/-- Whenever `0 < syndromeProb Hx Hz P s`, the conditional coset probabilities sum to $1$. -/
theorem sum_samplingCosetPosterior (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    {s : Fin m → ZMod 2} (hs : 0 < syndromeProb Hx Hz P s) :
    ∑ᶠ C : StabilizerCoset Hx Hz, samplingCosetPosterior Hx Hz P s C = 1 := by
  classical
  rw [finsum_eq_sum_of_fintype]
  have hswap : ∑ C : StabilizerCoset Hx Hz, samplingCosetPosterior Hx Hz P s C =
      ∑ e : (Fin n → ZMod 2) × (Fin n → ZMod 2), samplingErrorPosterior Hx Hz P s e := by
    simp only [samplingCosetPosterior_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have heq : (∑ C : StabilizerCoset Hx Hz,
        Set.indicator {e' | (QuotientAddGroup.mk e' : StabilizerCoset Hx Hz) = C}
          (samplingErrorPosterior Hx Hz P s) e) =
        ∑ C : StabilizerCoset Hx Hz,
          if (QuotientAddGroup.mk e : StabilizerCoset Hx Hz) = C then
            samplingErrorPosterior Hx Hz P s e else 0 :=
      Finset.sum_congr rfl fun C _ ↦ by
        by_cases h : (QuotientAddGroup.mk e : StabilizerCoset Hx Hz) = C <;>
          simp [Set.indicator, h]
    simp [heq]
  rw [hswap, sum_samplingErrorPosterior_eq_one Hx Hz P hs]

end StabilizerCosets

/-! ### 3. DQML Decoding, Sampling Error Probabilities, Appendix A, and Theorem 1 -/

section DQMLVsSampling
variable {m n : ℕ} (Hx Hz : Matrix (Fin m) (Fin n) (ZMod 2))

/-- A coset decoder `dec` is a Degenerate Quantum Maximum Likelihood (DQML) decoder if `dec s`
maximizes $\Pr(E\mathcal{S} = C \mid S = s)$ over all $C \in \mathcal{P}_n / \mathcal{S}$. -/
def IsDQMLCosetDecoder (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (dec : (Fin m → ZMod 2) → StabilizerCoset Hx Hz) : Prop :=
  ∀ s C, samplingCosetPosterior Hx Hz P s C ≤ samplingCosetPosterior Hx Hz P s (dec s)

theorem isDQMLCosetDecoder_def (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (dec : (Fin m → ZMod 2) → StabilizerCoset Hx Hz) :
    IsDQMLCosetDecoder Hx Hz P dec =
      (∀ s C, samplingCosetPosterior Hx Hz P s C ≤
        samplingCosetPosterior Hx Hz P s (dec s)) := by rfl

@[simp, grind =]
theorem isDQMLCosetDecoder_iff {Hx Hz : Matrix (Fin m) (Fin n) (ZMod 2)}
    {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    {dec : (Fin m → ZMod 2) → StabilizerCoset Hx Hz} :
    IsDQMLCosetDecoder Hx Hz P dec ↔
      ∀ s C, samplingCosetPosterior Hx Hz P s C ≤
        samplingCosetPosterior Hx Hz P s (dec s) := by rfl

/-- Canonical DQML coset decoder choosing a maximizer of `samplingCosetPosterior Hx Hz P s`. -/
def dqmlCosetDecoder (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) (s : Fin m → ZMod 2) :
    StabilizerCoset Hx Hz :=
  Classical.choose (exists_max_on_univ (samplingCosetPosterior Hx Hz P s))

/-- The canonical coset decoder `dqmlCosetDecoder Hx Hz P` satisfies `IsDQMLCosetDecoder`. -/
theorem dqmlCosetDecoder_spec (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) :
    IsDQMLCosetDecoder Hx Hz P (dqmlCosetDecoder Hx Hz P) :=
  fun s ↦ Classical.choose_spec (exists_max_on_univ (samplingCosetPosterior Hx Hz P s))

private lemma sup'_eq_of_isMax {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ} {a₀ : ι}
    (hmax : ∀ a, f a ≤ f a₀) : Finset.univ.sup' Finset.univ_nonempty f = f a₀ :=
  le_antisymm (Finset.sup'_le _ _ fun a _ ↦ hmax a) (Finset.le_sup' f (Finset.mem_univ a₀))

/-- Coset decoding error probability of a deterministic coset decoder `g`. -/
def cosetDecoderErrorProb (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (g : (Fin m → ZMod 2) → StabilizerCoset Hx Hz) : ℝ :=
  ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s *
    ∑ᶠ C : StabilizerCoset Hx Hz,
      Set.indicator {C | C ≠ g s} (samplingCosetPosterior Hx Hz P s) C

theorem cosetDecoderErrorProb_def (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (g : (Fin m → ZMod 2) → StabilizerCoset Hx Hz) :
    cosetDecoderErrorProb Hx Hz P g =
      ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s *
        ∑ᶠ C : StabilizerCoset Hx Hz,
          Set.indicator {C | C ≠ g s} (samplingCosetPosterior Hx Hz P s) C := by rfl

/-- Success probability $1 - P_{\mathrm{DQML}}$ of the DQML coset decoder. -/
def dqmlSuccessProb (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s *
    samplingCosetPosterior Hx Hz P s (dqmlCosetDecoder Hx Hz P s)

theorem dqmlSuccessProb_def (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) :
    dqmlSuccessProb Hx Hz P =
      ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s *
        samplingCosetPosterior Hx Hz P s (dqmlCosetDecoder Hx Hz P s) := by rfl

/-- Error probability $P_{\mathrm{DQML}}$ of the DQML coset decoder. -/
def dqmlErrorProb (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) : ℝ :=
  cosetDecoderErrorProb Hx Hz P (dqmlCosetDecoder Hx Hz P)

theorem dqmlErrorProb_def (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) :
    dqmlErrorProb Hx Hz P = cosetDecoderErrorProb Hx Hz P (dqmlCosetDecoder Hx Hz P) := by rfl

/-- Success probability $1 - P_{\mathrm{S}}$ of the randomized sampling decoder. -/
def samplingSuccessProb (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s *
    ∑ᶠ C : StabilizerCoset Hx Hz, samplingCosetPosterior Hx Hz P s C ^ 2

theorem samplingSuccessProb_def (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) :
    samplingSuccessProb Hx Hz P =
      ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s *
        ∑ᶠ C : StabilizerCoset Hx Hz, samplingCosetPosterior Hx Hz P s C ^ 2 := by rfl

/-- Error probability $P_{\mathrm{S}}$ of the randomized sampling decoder. -/
def samplingErrorProb (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s *
    ∑ᶠ C : StabilizerCoset Hx Hz, samplingCosetPosterior Hx Hz P s C *
      ∑ᶠ C' : StabilizerCoset Hx Hz,
        Set.indicator {C' | C ≠ C'} (samplingCosetPosterior Hx Hz P s) C'

theorem samplingErrorProb_def (P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ) :
    samplingErrorProb Hx Hz P =
      ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s *
        ∑ᶠ C : StabilizerCoset Hx Hz, samplingCosetPosterior Hx Hz P s C *
          ∑ᶠ C' : StabilizerCoset Hx Hz,
            Set.indicator {C' | C ≠ C'} (samplingCosetPosterior Hx Hz P s) C' := by rfl

private lemma sum_indicator_ne_eq_sum_sub {α : Type*} [Fintype α] (f : α → ℝ) (a₀ : α) :
    (∑ a : α, Set.indicator {a | a ≠ a₀} f a) = (∑ a : α, f a) - f a₀ := by
  classical
  have hsplit : (∑ a : α, Set.indicator {a | a ≠ a₀} f a) +
      (∑ a : α, if a = a₀ then f a else 0) = ∑ a : α, f a := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a = a₀ <;> simp [Set.indicator, ha]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsplit
  linarith

/-- Under `IsPauliErrorPMF P`, DQML minimizes error probability among deterministic decoders. -/
theorem dqmlErrorProb_le_cosetDecoderErrorProb
    {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ} (hP : IsPauliErrorPMF P)
    (g : (Fin m → ZMod 2) → StabilizerCoset Hx Hz) :
    dqmlErrorProb Hx Hz P ≤ cosetDecoderErrorProb Hx Hz P g := by
  classical
  rw [dqmlErrorProb_def, cosetDecoderErrorProb_def, cosetDecoderErrorProb_def]
  refine Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left ?_ (syndromeProb_nonneg Hx Hz hP s)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    sum_indicator_ne_eq_sum_sub, sum_indicator_ne_eq_sum_sub]
  linarith [dqmlCosetDecoder_spec Hx Hz P s (g s)]

/-- Per-syndrome identity for $P_{\mathrm{DQML}}$:
$P_{\mathrm{DQML}} = \sum_{s} \Pr(S = s)(1 - \Pr(\widehat{E\mathcal{S}}(s) \mid S = s))$. -/
theorem dqmlErrorProb_eq_sum_sub_max {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    (hP : IsPauliErrorPMF P) :
    dqmlErrorProb Hx Hz P =
      ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s *
        (1 - samplingCosetPosterior Hx Hz P s (dqmlCosetDecoder Hx Hz P s)) := by
  classical
  rw [dqmlErrorProb_def, cosetDecoderErrorProb_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : syndromeProb Hx Hz P s = 0
  · simp [hs]
  · have hpos : 0 < syndromeProb Hx Hz P s :=
      lt_of_le_of_ne (syndromeProb_nonneg Hx Hz hP s) (Ne.symm hs)
    have hsum1 := sum_samplingCosetPosterior Hx Hz P hpos
    rw [finsum_eq_sum_of_fintype] at hsum1
    rw [finsum_eq_sum_of_fintype, sum_indicator_ne_eq_sum_sub, hsum1]

/-- Complement identity $P_{\mathrm{DQML}} = 1 - P_{\mathrm{DQML,succ}}$. -/
theorem dqmlErrorProb_eq_one_sub_dqmlSuccessProb
    {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ} (hP : IsPauliErrorPMF P) :
    dqmlErrorProb Hx Hz P = 1 - dqmlSuccessProb Hx Hz P := by
  rw [dqmlErrorProb_eq_sum_sub_max Hx Hz hP, dqmlSuccessProb_def]
  exact sum_syndromeProb_mul_one_sub Hx Hz hP _

/-- Per-syndrome identity for $P_{\mathrm{S}}$:
$P_{\mathrm{S}} = \sum_{s} \Pr(S = s)(1 - \sum_{C} \Pr(E\mathcal{S} = C \mid S = s)^2)$. -/
theorem samplingErrorProb_eq_sum_sub_sq {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    (hP : IsPauliErrorPMF P) :
    samplingErrorProb Hx Hz P =
      ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s *
        (1 - ∑ᶠ C : StabilizerCoset Hx Hz, samplingCosetPosterior Hx Hz P s C ^ 2) := by
  classical
  rw [samplingErrorProb_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : syndromeProb Hx Hz P s = 0
  · simp [hs]
  · have hpos : 0 < syndromeProb Hx Hz P s :=
      lt_of_le_of_ne (syndromeProb_nonneg Hx Hz hP s) (Ne.symm hs)
    congr 1
    have hsum1 := sum_samplingCosetPosterior Hx Hz P hpos
    rw [finsum_eq_sum_of_fintype] at hsum1 ⊢
    simp only [finsum_eq_sum_of_fintype]
    have hinner : ∀ C : StabilizerCoset Hx Hz,
        (∑ C' : StabilizerCoset Hx Hz,
          Set.indicator {C' | C ≠ C'} (samplingCosetPosterior Hx Hz P s) C') =
        1 - samplingCosetPosterior Hx Hz P s C := fun C ↦ by
      have hcomm : (∑ C' : StabilizerCoset Hx Hz,
          Set.indicator {C' | C ≠ C'} (samplingCosetPosterior Hx Hz P s) C') =
        ∑ C' : StabilizerCoset Hx Hz,
          Set.indicator {C' | C' ≠ C} (samplingCosetPosterior Hx Hz P s) C' :=
        Finset.sum_congr rfl fun C' _ ↦ by
          by_cases h : C = C' <;> simp [Set.indicator, h, Ne.symm]
      rw [hcomm, sum_indicator_ne_eq_sum_sub, hsum1]
    simp_rw [hinner]
    have hsub : (∑ C : StabilizerCoset Hx Hz,
        samplingCosetPosterior Hx Hz P s C * (1 - samplingCosetPosterior Hx Hz P s C)) =
      (∑ C : StabilizerCoset Hx Hz, samplingCosetPosterior Hx Hz P s C) -
      ∑ C : StabilizerCoset Hx Hz, samplingCosetPosterior Hx Hz P s C ^ 2 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun C _ ↦ by ring
    rw [hsub, hsum1]

/-- Complement identity $P_{\mathrm{S}} = 1 - P_{\mathrm{S,succ}}$. -/
theorem samplingErrorProb_eq_one_sub_samplingSuccessProb
    {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ} (hP : IsPauliErrorPMF P) :
    samplingErrorProb Hx Hz P = 1 - samplingSuccessProb Hx Hz P := by
  rw [samplingErrorProb_eq_sum_sub_sq Hx Hz hP, samplingSuccessProb_def]
  exact sum_syndromeProb_mul_one_sub Hx Hz hP _

/-- Pointwise lower bound for any finite probability distribution:
$1 - \max_k p_k \le 1 - \sum_k p_k^2$. -/
theorem one_sub_sum_sq_ge_one_sub_max {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) :
    1 - Finset.univ.sup' Finset.univ_nonempty p ≤ 1 - ∑ k, p k ^ 2 := by
  have hle : ∑ k, p k ^ 2 ≤ Finset.univ.sup' Finset.univ_nonempty p :=
    calc ∑ k, p k ^ 2 = ∑ k, p k * p k := Finset.sum_congr rfl fun k _ ↦ sq (p k)
      _ ≤ ∑ k, p k * Finset.univ.sup' Finset.univ_nonempty p :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' p (Finset.mem_univ k)) (hp k)
      _ = (∑ k, p k) * Finset.univ.sup' Finset.univ_nonempty p := (Finset.sum_mul ..).symm
      _ = Finset.univ.sup' Finset.univ_nonempty p := by rw [hsum, one_mul]
  linarith

/-- Pointwise upper bound for any finite real family:
$1 - \sum_k p_k^2 \le 1 - (\max_k p_k)^2$. -/
theorem one_sub_sum_sq_le_one_sub_max_sq {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ) :
    1 - ∑ k, p k ^ 2 ≤ 1 - (Finset.univ.sup' Finset.univ_nonempty p) ^ 2 := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  rw [hk₀]
  have hle : p k₀ ^ 2 ≤ ∑ k, p k ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (p k)) (Finset.mem_univ k₀)
  linarith

/-- Lower bound of Theorem 1: $P_{\mathrm{DQML}} \le P_{\mathrm{S}}$. -/
theorem dqmlErrorProb_le_samplingErrorProb {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    (hP : IsPauliErrorPMF P) :
    dqmlErrorProb Hx Hz P ≤ samplingErrorProb Hx Hz P := by
  classical
  rw [dqmlErrorProb_eq_sum_sub_max Hx Hz hP, samplingErrorProb_eq_sum_sub_sq Hx Hz hP]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : syndromeProb Hx Hz P s = 0
  · simp [hs]
  · have hpos : 0 < syndromeProb Hx Hz P s :=
      lt_of_le_of_ne (syndromeProb_nonneg Hx Hz hP s) (Ne.symm hs)
    have hsum1 := sum_samplingCosetPosterior Hx Hz P hpos
    rw [finsum_eq_sum_of_fintype] at hsum1 ⊢
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    rw [← sup'_eq_of_isMax (dqmlCosetDecoder_spec Hx Hz P s)]
    exact one_sub_sum_sq_ge_one_sub_max (samplingCosetPosterior_nonneg Hx Hz hP s) hsum1

/-- Sharp quadratic upper bound on the sampling decoder error probability:
$P_{\mathrm{S}} \le 1 - (1 - P_{\mathrm{DQML}})^2 = 2 P_{\mathrm{DQML}} - P_{\mathrm{DQML}}^2$.
-/
theorem samplingErrorProb_le_one_sub_sq {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    (hP : IsPauliErrorPMF P) :
    samplingErrorProb Hx Hz P ≤ 1 - (1 - dqmlErrorProb Hx Hz P) ^ 2 := by
  classical
  set a : (Fin m → ZMod 2) → ℝ :=
    fun s ↦ samplingCosetPosterior Hx Hz P s (dqmlCosetDecoder Hx Hz P s)
  set M : ℝ := dqmlSuccessProb Hx Hz P
  have hstep1 : samplingErrorProb Hx Hz P ≤
      1 - ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s * a s ^ 2 := by
    rw [← sum_syndromeProb_mul_one_sub Hx Hz hP (fun s ↦ a s ^ 2),
      samplingErrorProb_eq_sum_sub_sq Hx Hz hP]
    refine Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left ?_ (syndromeProb_nonneg Hx Hz hP s)
    rw [finsum_eq_sum_of_fintype]
    simpa only [a, sup'_eq_of_isMax (dqmlCosetDecoder_spec Hx Hz P s)] using
      one_sub_sum_sq_le_one_sub_max_sq (samplingCosetPosterior Hx Hz P s)
  have hvar : 0 ≤ ∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s * (a s - M) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (syndromeProb_nonneg Hx Hz hP s) (sq_nonneg _)
  have hexpand : (∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s * (a s - M) ^ 2) =
      (∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s * a s ^ 2) - M ^ 2 := by
    have hsplit : (∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s * (a s - M) ^ 2) =
        (∑ s : Fin m → ZMod 2, syndromeProb Hx Hz P s * a s ^ 2) -
        (∑ s : Fin m → ZMod 2, (2 * M) * (syndromeProb Hx Hz P s * a s)) +
        (∑ s : Fin m → ZMod 2, M ^ 2 * syndromeProb Hx Hz P s) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum, sum_syndromeProb_eq_one Hx Hz hP]
    change (∑ s, syndromeProb Hx Hz P s * a s ^ 2) - 2 * M * M + M ^ 2 * 1 = _
    ring
  have hM : 1 - dqmlErrorProb Hx Hz P = M := by
    rw [dqmlErrorProb_eq_one_sub_dqmlSuccessProb Hx Hz hP]; ring
  rw [hM]; linarith

/-- Upper bound of Theorem 1: $P_{\mathrm{S}} \le 2 P_{\mathrm{DQML}}$. -/
theorem samplingErrorProb_le_two_mul_dqmlErrorProb
    {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ} (hP : IsPauliErrorPMF P) :
    samplingErrorProb Hx Hz P ≤ 2 * dqmlErrorProb Hx Hz P := by
  have hquad := samplingErrorProb_le_one_sub_sq Hx Hz hP
  have hsq : 0 ≤ dqmlErrorProb Hx Hz P ^ 2 := sq_nonneg _
  linarith

/-- Theorem 1 (DQML vs. sampling, Eq. (30)): for any stabilizer matrix `(Hx, Hz)` and any Pauli
error distribution satisfying `IsPauliErrorPMF`,
$P_{\mathrm{DQML}} \le P_{\mathrm{S}} \le 2 \cdot P_{\mathrm{DQML}}$. -/
theorem theorem_dqml_vs_sampling {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ}
    (hP : IsPauliErrorPMF P) :
    dqmlErrorProb Hx Hz P ≤ samplingErrorProb Hx Hz P ∧
      samplingErrorProb Hx Hz P ≤ 2 * dqmlErrorProb Hx Hz P :=
  ⟨dqmlErrorProb_le_samplingErrorProb Hx Hz hP,
    samplingErrorProb_le_two_mul_dqmlErrorProb Hx Hz hP⟩

private lemma dqmlErrorProb_mem_Ioo_of_exists_lt
    {P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ} (hP : IsPauliErrorPMF P)
    {s : Fin m → ZMod 2} {C₁ C₂ : StabilizerCoset Hx Hz}
    (hs : 0 < syndromeProb Hx Hz P s) (hC₁ : 0 < samplingCosetPosterior Hx Hz P s C₁)
    (hC₁₂ : samplingCosetPosterior Hx Hz P s C₁ < samplingCosetPosterior Hx Hz P s C₂) :
    0 < dqmlErrorProb Hx Hz P ∧ dqmlErrorProb Hx Hz P < 1 := by
  classical
  have hlt_max : samplingCosetPosterior Hx Hz P s C₁ <
      samplingCosetPosterior Hx Hz P s (dqmlCosetDecoder Hx Hz P s) :=
    lt_of_lt_of_le hC₁₂ (dqmlCosetDecoder_spec Hx Hz P s C₂)
  have hne_max : C₁ ≠ dqmlCosetDecoder Hx Hz P s :=
    fun h ↦ (ne_of_lt hlt_max) (congr_arg (samplingCosetPosterior Hx Hz P s) h)
  have hpos : 0 < dqmlErrorProb Hx Hz P := by
    rw [dqmlErrorProb_def, cosetDecoderErrorProb_def]
    simp only [finsum_eq_sum_of_fintype, Set.indicator, Set.mem_ofPred_eq]
    refine Finset.sum_pos' (fun s' _ ↦ ?_) ⟨s, Finset.mem_univ s, ?_⟩
    · refine mul_nonneg (syndromeProb_nonneg Hx Hz hP s') (Finset.sum_nonneg fun C _ ↦ ?_)
      split_ifs; exacts [samplingCosetPosterior_nonneg Hx Hz hP s' C, le_rfl]
    · refine mul_pos hs (Finset.sum_pos' (fun C _ ↦ ?_) ⟨C₁, Finset.mem_univ C₁, ?_⟩)
      · split_ifs; exacts [samplingCosetPosterior_nonneg Hx Hz hP s C, le_rfl]
      · simp [hne_max, hC₁]
  have hsucc : 0 < dqmlSuccessProb Hx Hz P := by
    rw [dqmlSuccessProb_def]
    refine Finset.sum_pos' (fun s' _ ↦ ?_) ⟨s, Finset.mem_univ s, ?_⟩
    · exact mul_nonneg (syndromeProb_nonneg Hx Hz hP s')
        (samplingCosetPosterior_nonneg Hx Hz hP s' _)
    · exact mul_pos hs (lt_trans hC₁ hlt_max)
  rw [dqmlErrorProb_eq_one_sub_dqmlSuccessProb Hx Hz hP] at *
  exact ⟨hpos, by linarith⟩

end DQMLVsSampling

/-! ### 4. Concrete 3-Qubit Repetition Witness and Appendix A Erratum Refutation -/

section ConcreteWitness

/-- $X$-block $H_x = 0$ of the 3-qubit repetition stabilizer code. -/
def threeQubitRepHx : Matrix (Fin 2) (Fin 3) (ZMod 2) := 0

/-- $Z$-block $H_z = \begin{bmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \end{bmatrix}$ of the 3-qubit
repetition stabilizer code ($Z_1 Z_2$ and $Z_2 Z_3$). -/
def threeQubitRepHz : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 1]

/-- Independent bit-flip Pauli error distribution on 3 qubits with flip probability $p = 1/4$. -/
def threeQubitRepPMF (e : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) : ℝ :=
  if e.2 = 0 then ∏ i : Fin 3, if e.1 i = 1 then (1 / 4 : ℝ) else 3 / 4 else 0

theorem threeQubitRepHx_def : threeQubitRepHx = (0 : Matrix (Fin 2) (Fin 3) (ZMod 2)) := by rfl
theorem threeQubitRepHz_def : threeQubitRepHz = !![1, 1, 0; 0, 1, 1] := by rfl
theorem threeQubitRepPMF_def (e : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    threeQubitRepPMF e =
      if e.2 = 0 then ∏ i : Fin 3, if e.1 i = 1 then (1 / 4 : ℝ) else 3 / 4 else 0 := by rfl

@[simp, grind =]
theorem threeQubitRepPMF_snd_zero (x : Fin 3 → ZMod 2) :
    threeQubitRepPMF (x, 0) = ∏ i : Fin 3, if x i = 1 then (1 / 4 : ℝ) else 3 / 4 := by
  simp [threeQubitRepPMF_def]

/-- The 3-qubit repetition stabilizer code satisfies $H \Lambda H^T = 0$. -/
theorem symplecticCommuteCondition_threeQubitRep :
    symplecticCommuteCondition threeQubitRepHx threeQubitRepHz := by
  rw [symplecticCommuteCondition_iff_mul_transpose_add_eq_zero, threeQubitRepHx_def]; simp

/-- The 3-qubit bit-flip distribution `threeQubitRepPMF` satisfies `IsPauliErrorPMF`. -/
theorem isPauliErrorPMF_threeQubitRepPMF : IsPauliErrorPMF threeQubitRepPMF := by
  refine ⟨fun e ↦ ?_, ?_⟩
  · rw [threeQubitRepPMF_def]
    split_ifs
    · exact Finset.prod_nonneg fun i _ ↦ by split_ifs <;> norm_num
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    have hsum : (∑ x : Fin 3 → ZMod 2, ∑ z : Fin 3 → ZMod 2, threeQubitRepPMF (x, z)) =
        ∑ x : Fin 3 → ZMod 2, ∏ i : Fin 3, if x i = 1 then (1 / 4 : ℝ) else 3 / 4 :=
      Finset.sum_congr rfl fun x _ ↦ by simp [threeQubitRepPMF_def]
    rw [hsum, ← Fintype.prod_sum (fun (_ : Fin 3) (b : ZMod 2) ↦
      if b = 1 then (1 / 4 : ℝ) else 3 / 4)]
    have hbit : (∑ b : ZMod 2, if b = 1 then (1 / 4 : ℝ) else 3 / 4) = 1 := by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]; norm_num
    rw [Finset.prod_eq_one fun _ _ ↦ hbit]

private lemma fst_eq_zero_of_mem_stabilizerSubspace_zero_left {m n : ℕ}
    (Hz : Matrix (Fin m) (Fin n) (ZMod 2)) {u : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (hu : u ∈ stabilizerSubspace (0 : Matrix (Fin m) (Fin n) (ZMod 2)) Hz) : u.1 = 0 := by
  rw [stabilizerSubspace_def] at hu
  refine Submodule.span_induction ?_ rfl (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
    (fun _ _ _ hx ↦ by simp [hx]) hu
  rintro _ ⟨j, rfl⟩; rw [stabilizerRow_fst]; ext k; simp

private lemma cosetProb_threeQubitRep_mk (x : Fin 3 → ZMod 2) :
    cosetProb threeQubitRepHx threeQubitRepHz threeQubitRepPMF
      (QuotientAddGroup.mk (x, 0)) = threeQubitRepPMF (x, 0) := by
  classical
  rw [cosetProb_def]
  have hsingle :
      (∑ e : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2),
        Set.indicator {e | (QuotientAddGroup.mk e :
            StabilizerCoset threeQubitRepHx threeQubitRepHz) = QuotientAddGroup.mk (x, 0)}
          threeQubitRepPMF e) =
      ∑ e : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2),
        if e = (x, 0) then threeQubitRepPMF (x, 0) else 0 := by
    refine Finset.sum_congr rfl fun ⟨ex, ez⟩ _ ↦ ?_
    by_cases hez : ez = 0
    · subst hez
      by_cases hex : ex = x
      · subst hex; simp [Set.indicator]
      · have hne : (QuotientAddGroup.mk (ex, (0 : Fin 3 → ZMod 2)) :
            StabilizerCoset threeQubitRepHx threeQubitRepHz) ≠ QuotientAddGroup.mk (x, 0) := by
          intro hmk
          have hfst := fst_eq_zero_of_mem_stabilizerSubspace_zero_left threeQubitRepHz
            (QuotientAddGroup.eq.mp hmk)
          simp only [Prod.fst_add, Prod.fst_neg, neg_add_eq_zero] at hfst
          exact hex hfst
        simp [Set.indicator, hne, hex]
    · have hne_pair : (ex, ez) ≠ (x, (0 : Fin 3 → ZMod 2)) :=
        fun h ↦ hez (congr_arg Prod.snd h)
      simp [Set.indicator, threeQubitRepPMF_def, hez, hne_pair]
  rw [hsingle]; simp

/-- Non-vacuity witness on the 3-qubit repetition code: `symplecticCommuteCondition`,
`IsPauliErrorPMF`, and $0 < P_{\mathrm{DQML}} < 1$ hold simultaneously. -/
theorem threeQubitRep_nonvacuous :
    symplecticCommuteCondition threeQubitRepHx threeQubitRepHz ∧
      IsPauliErrorPMF threeQubitRepPMF ∧
      0 < dqmlErrorProb threeQubitRepHx threeQubitRepHz threeQubitRepPMF ∧
      dqmlErrorProb threeQubitRepHx threeQubitRepHz threeQubitRepPMF < 1 := by
  have hComm := symplecticCommuteCondition_threeQubitRep
  have hP := isPauliErrorPMF_threeQubitRepPMF
  have hsyn1 : pauliSyndrome threeQubitRepHx threeQubitRepHz (![1, 1, 1], 0) = 0 := by
    rw [pauliSyndrome_eq_add_mulVec, threeQubitRepHx_def, threeQubitRepHz_def]
    ext j; fin_cases j <;> decide
  have hsyn2 : pauliSyndrome threeQubitRepHx threeQubitRepHz (0, 0) = 0 :=
    pauliSyndrome_zero _ _
  have hpmf1 : threeQubitRepPMF (![1, 1, 1], 0) = 1 / 64 := by
    rw [threeQubitRepPMF_snd_zero, Fin.prod_univ_three]; norm_num
  have hpmf2 : threeQubitRepPMF (0, 0) = 27 / 64 := by
    rw [threeQubitRepPMF_snd_zero, Fin.prod_univ_three]; norm_num
  have hs_pos : 0 < syndromeProb threeQubitRepHx threeQubitRepHz threeQubitRepPMF 0 := by
    have hle := le_syndromeProb_pauliSyndrome threeQubitRepHx threeQubitRepHz hP (0, 0)
    rw [hsyn2, hpmf2] at hle; linarith
  have hpost (x : Fin 3 → ZMod 2)
      (hsyn : pauliSyndrome threeQubitRepHx threeQubitRepHz (x, 0) = 0) :
      samplingCosetPosterior threeQubitRepHx threeQubitRepHz threeQubitRepPMF 0
        (QuotientAddGroup.mk (x, 0)) =
      threeQubitRepPMF (x, 0) /
        syndromeProb threeQubitRepHx threeQubitRepHz threeQubitRepPMF 0 := by
    rw [samplingCosetPosterior_eq_div _ _ hComm, cosetSyndrome_mk, hsyn,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), cosetProb_threeQubitRep_mk]
  have hC₁ : 0 < samplingCosetPosterior threeQubitRepHx threeQubitRepHz threeQubitRepPMF 0
      (QuotientAddGroup.mk (![1, 1, 1], 0)) := by
    rw [hpost _ hsyn1, hpmf1]; exact div_pos (by norm_num) hs_pos
  have hC₁₂ :
      samplingCosetPosterior threeQubitRepHx threeQubitRepHz threeQubitRepPMF 0
        (QuotientAddGroup.mk (![1, 1, 1], 0)) <
      samplingCosetPosterior threeQubitRepHx threeQubitRepHz threeQubitRepPMF 0
        (QuotientAddGroup.mk (0, 0)) := by
    rw [hpost _ hsyn1, hpost _ hsyn2, hpmf1, hpmf2]
    exact div_lt_div_of_pos_right (by norm_num) hs_pos
  obtain ⟨hpos, hlt⟩ := dqmlErrorProb_mem_Ioo_of_exists_lt
    threeQubitRepHx threeQubitRepHz hP hs_pos hC₁ hC₁₂
  exact ⟨hComm, hP, hpos, hlt⟩

/-- Counterexample refuting the literal display-typo bound in Appendix A, Equation (45)
(`main.tex:1934–1957`, line 1955), $P_{\mathrm{S}} \le 1 - (1 - P_{\mathrm{DQML}}^2) =
P_{\mathrm{DQML}}^2$, on the 3-qubit repetition code, contrasted with the sharp repair
$P_{\mathrm{S}} \le 1 - (1 - P_{\mathrm{DQML}})^2$ proved in `samplingErrorProb_le_one_sub_sq`. -/
theorem appendixA_eq45_literal_false :
    ∃ (Hx Hz : Matrix (Fin 2) (Fin 3) (ZMod 2))
      (P : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) → ℝ),
      symplecticCommuteCondition Hx Hz ∧ IsPauliErrorPMF P ∧
        ¬ (samplingErrorProb Hx Hz P ≤ 1 - (1 - (dqmlErrorProb Hx Hz P) ^ 2)) := by
  refine ⟨threeQubitRepHx, threeQubitRepHz, threeQubitRepPMF, ?_⟩
  obtain ⟨hComm, hP, hpos, hlt⟩ := threeQubitRep_nonvacuous
  refine ⟨hComm, hP, fun hbad ↦ ?_⟩
  have hle := dqmlErrorProb_le_samplingErrorProb threeQubitRepHx threeQubitRepHz hP
  have hsq : dqmlErrorProb threeQubitRepHx threeQubitRepHz threeQubitRepPMF ^ 2 <
      dqmlErrorProb threeQubitRepHx threeQubitRepHz threeQubitRepPMF := by nlinarith
  linarith

end ConcreteWitness

end Papers.arxiv_2312_10950
end
end
