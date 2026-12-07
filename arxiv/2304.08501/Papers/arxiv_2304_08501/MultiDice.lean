module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Michael Hartglass, Daniel
   Ostrov, Byron Walden, "A Fair Shake: How close can the sum of $n$-sided dice be to a uniform
   distribution?", arXiv:2304.08501 (v2), https://arxiv.org/abs/2304.08501v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08501.Defs
public import Papers.arxiv_2304_08501.OptimalTwoDice

/-!
# Section 5 Candidate Multiple-Dice Family, $m = 3, n = 5$ Example, and Open Questions

This module formalizes Section 5 of Asgarli, Hartglass, Ostrov, and
Walden (`arXiv:2304.08501v2`):

- **Minimizers for $m$ $n$-sided dice**: `IsMultiDiceMinimizer m n w`.
- **First Open Question (`FirstOpenQuestion`)**: whether every minimizer $w$ of
  `multiDiceUniformDist m n` consists of symmetric dice (`IsSymmetricDie n (w k)` for all $k$),
  together with its proof for $m = 2, n \ge 2$ (`firstOpenQuestion_two`).
- **Candidate symmetric multiple-dice family**: `candidateMultiInteriorDie m n`,
  `candidateMultiEndpointDie n`, and `candidateMultiDice m n`, assigning
  $\frac{m}{(n-2)(2m-1)+2m}$ to the extreme faces $1, n$ and $\frac{2m-1}{(n-2)(2m-1)+2m}$ to
  interior faces on the first die, and $\frac{1}{2}$ to the extreme faces $1, n$ on the remaining
  $m - 1$ dice. We prove that these are symmetric probability distributions for $m \ge 1, n \ge 2$
  and agree with `optimalInteriorDie` and `optimalEndpointDie` when $m = 2$.
- **Benchmark for $m = 3, n = 5$**: verification of the explicit weight vectors
  $(\frac{3}{21}, \frac{5}{21}, \frac{5}{21}, \frac{5}{21}, \frac{3}{21})$ and
  $(\frac{1}{2}, 0, 0, 0, \frac{1}{2})$ and exact distance $D = \frac{9}{728}$.
- **Second Open Question (`SecondOpenQuestion`)**: whether `multiDiceUniformDist m n w` is
  minimized if and only if one die equals `candidateMultiInteriorDie m n` and the remaining
  $m - 1$ dice equal `candidateMultiEndpointDie n`, together with its proof for $m = 2, n \ge 2$
  (`secondOpenQuestion_two`).

## Main declarations

- `Papers.arxiv_2304_08501.IsMultiDiceMinimizer`
- `Papers.arxiv_2304_08501.FirstOpenQuestion`
- `Papers.arxiv_2304_08501.firstOpenQuestion_two`
- `Papers.arxiv_2304_08501.candidateMultiInteriorDie`
- `Papers.arxiv_2304_08501.candidateMultiEndpointDie`
- `Papers.arxiv_2304_08501.candidateMultiDice`
- `Papers.arxiv_2304_08501.candidateMultiDice_three_five`
- `Papers.arxiv_2304_08501.multiDiceUniformDist_candidate_three_five`
- `Papers.arxiv_2304_08501.SecondOpenQuestion`
- `Papers.arxiv_2304_08501.secondOpenQuestion_two`
- `Papers.arxiv_2304_08501.isMultiDiceMinimizer_candidateMultiDice_two`

## Source correspondence

- `main.tex`:
  - Section 5 (, First open question): `IsMultiDiceMinimizer`,
    `FirstOpenQuestion`, `firstOpenQuestion_two`.
  - Section 5 (Second open question and $m = 3, n = 5$ example): `candidateMultiInteriorDie`,
    `candidateMultiEndpointDie`, `candidateMultiDice`, `candidateMultiDice_three_five`,
    `multiDiceUniformDist_candidate_three_five`, `SecondOpenQuestion`, `secondOpenQuestion_two`,
    `isMultiDiceMinimizer_candidateMultiDice_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_08501

open scoped BigOperators Polynomial

section FirstOpenQuestion

/-- A tuple of $m$ $n$-sided probability dice `w : Fin m → Fin n → ℝ` minimizes
`multiDiceUniformDist m n` if `w k` is a probability distribution for each $k$ and
`multiDiceUniformDist m n w ≤ multiDiceUniformDist m n w'` for every other tuple of $m$
probability dice `w'`. -/
def IsMultiDiceMinimizer (m n : ℕ) (w : Fin m → Fin n → ℝ) : Prop :=
  (∀ k : Fin m, ProbabilityTheory.IsProbDist (w k)) ∧
    ∀ w' : Fin m → Fin n → ℝ, (∀ k : Fin m, ProbabilityTheory.IsProbDist (w' k)) →
      multiDiceUniformDist m n w ≤ multiDiceUniformDist m n w'

/-- Unfolding formula for `IsMultiDiceMinimizer`. -/
lemma isMultiDiceMinimizer_def (m n : ℕ) (w : Fin m → Fin n → ℝ) :
    IsMultiDiceMinimizer m n w =
      ((∀ k : Fin m, ProbabilityTheory.IsProbDist (w k)) ∧
        ∀ w' : Fin m → Fin n → ℝ, (∀ k : Fin m, ProbabilityTheory.IsProbDist (w' k)) →
          multiDiceUniformDist m n w ≤ multiDiceUniformDist m n w') :=
  rfl

/-- Characterization of `IsMultiDiceMinimizer`. -/
@[simp, grind =]
lemma isMultiDiceMinimizer_iff (m n : ℕ) {w : Fin m → Fin n → ℝ} :
    IsMultiDiceMinimizer m n w ↔
      (∀ k : Fin m, ProbabilityTheory.IsProbDist (w k)) ∧
        ∀ w' : Fin m → Fin n → ℝ, (∀ k : Fin m, ProbabilityTheory.IsProbDist (w' k)) →
          multiDiceUniformDist m n w ≤ multiDiceUniformDist m n w' :=
  Iff.rfl

/-- First open question of Section 5: for $m$ $n$-sided dice, every minimizer `w` of
`multiDiceUniformDist m n` consists exclusively of symmetric dice. -/
def FirstOpenQuestion (m n : ℕ) : Prop :=
  ∀ w : Fin m → Fin n → ℝ, IsMultiDiceMinimizer m n w → ∀ k : Fin m, IsSymmetricDie n (w k)

/-- Unfolding formula for `FirstOpenQuestion`. -/
lemma firstOpenQuestion_def (m n : ℕ) :
    FirstOpenQuestion m n =
      ∀ w : Fin m → Fin n → ℝ, IsMultiDiceMinimizer m n w → ∀ k : Fin m, IsSymmetricDie n (w k) :=
  rfl

/-- Characterization of `FirstOpenQuestion`. -/
@[simp, grind =]
lemma firstOpenQuestion_iff (m n : ℕ) :
    FirstOpenQuestion m n ↔
      ∀ w : Fin m → Fin n → ℝ, IsMultiDiceMinimizer m n w → ∀ k : Fin m, IsSymmetricDie n (w k) :=
  Iff.rfl

/-- For $m = 2$ and $n \ge 2$, `FirstOpenQuestion 2 n` holds as a direct consequence of
Theorem 1. -/
theorem firstOpenQuestion_two {n : ℕ} (hn : 2 ≤ n) : FirstOpenQuestion 2 n := by
  intro w hw k
  rcases hw with ⟨hprob, hmin⟩
  have hw_eq : w = ![w 0, w 1] := by
    ext j i
    fin_cases j <;> rfl
  have hmin2 :
      ∀ p' q' : Fin n → ℝ, ProbabilityTheory.IsProbDist p' → ProbabilityTheory.IsProbDist q' →
        twoDiceUniformDist n (w 0) (w 1) ≤ twoDiceUniformDist n p' q' := by
    intro p' q' hp' hq'
    have hprob' :
        ∀ j : Fin 2, ProbabilityTheory.IsProbDist ((![p', q'] : Fin 2 → Fin n → ℝ) j) := by
      intro j
      fin_cases j
      · exact hp'
      · exact hq'
    have hle := hmin ![p', q'] hprob'
    rw [hw_eq, multiDiceUniformDist_two (by omega), multiDiceUniformDist_two (by omega)] at hle
    exact hle
  rcases (twoDiceUniformDist_isMin_iff hn (hprob 0) (hprob 1)).mp hmin2 with
    ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
  · fin_cases k <;> dsimp
    · rw [hp_eq]
      exact isSymmetricDie_optimalEndpointDie n
    · rw [hq_eq]
      exact isSymmetricDie_optimalInteriorDie n
  · fin_cases k <;> dsimp
    · rw [hp_eq]
      exact isSymmetricDie_optimalInteriorDie n
    · rw [hq_eq]
      exact isSymmetricDie_optimalEndpointDie n

end FirstOpenQuestion

section CandidateFamily

/-- The candidate interior-weighted $n$-sided die for $m$ dice from Section 5, assigning
$\frac{m}{(n-2)(2m-1)+2m}$ to the extreme faces $1, n$ (indices $0$ and $n - 1$) and
$\frac{2m-1}{(n-2)(2m-1)+2m}$ to all interior faces. -/
noncomputable def candidateMultiInteriorDie (m n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 ∨ i.val = n - 1 then
    (m : ℝ) / (((n : ℝ) - 2) * (2 * (m : ℝ) - 1) + 2 * (m : ℝ))
  else
    (2 * (m : ℝ) - 1) / (((n : ℝ) - 2) * (2 * (m : ℝ) - 1) + 2 * (m : ℝ))

/-- Unfolding formula for `candidateMultiInteriorDie`. -/
lemma candidateMultiInteriorDie_def (m n : ℕ) :
    candidateMultiInteriorDie m n = fun i : Fin n ↦
      if i.val = 0 ∨ i.val = n - 1 then
        (m : ℝ) / (((n : ℝ) - 2) * (2 * (m : ℝ) - 1) + 2 * (m : ℝ))
      else
        (2 * (m : ℝ) - 1) / (((n : ℝ) - 2) * (2 * (m : ℝ) - 1) + 2 * (m : ℝ)) :=
  rfl

/-- Pointwise evaluation of `candidateMultiInteriorDie`. -/
@[simp, grind =]
lemma candidateMultiInteriorDie_apply (m n : ℕ) (i : Fin n) :
    candidateMultiInteriorDie m n i =
      if i.val = 0 ∨ i.val = n - 1 then
        (m : ℝ) / (((n : ℝ) - 2) * (2 * (m : ℝ) - 1) + 2 * (m : ℝ))
      else
        (2 * (m : ℝ) - 1) / (((n : ℝ) - 2) * (2 * (m : ℝ) - 1) + 2 * (m : ℝ)) :=
  rfl

/-- The candidate endpoint-concentrated $n$-sided die from Section 5, assigning $\frac{1}{2}$ to
the extreme faces $1, n$ and $0$ to all interior faces. -/
noncomputable def candidateMultiEndpointDie (n : ℕ) : Fin n → ℝ :=
  optimalEndpointDie n

/-- Unfolding formula for `candidateMultiEndpointDie`. -/
lemma candidateMultiEndpointDie_def (n : ℕ) :
    candidateMultiEndpointDie n = optimalEndpointDie n :=
  rfl

/-- Pointwise evaluation of `candidateMultiEndpointDie`. -/
@[simp, grind =]
lemma candidateMultiEndpointDie_apply (n : ℕ) (i : Fin n) :
    candidateMultiEndpointDie n i = if i.val = 0 ∨ i.val = n - 1 then 1 / 2 else 0 :=
  rfl

/-- The candidate $m$-tuple of $n$-sided dice from Section 5, placing `candidateMultiInteriorDie`
on die $0$ and `candidateMultiEndpointDie` on dice $1, \dots, m - 1$. -/
noncomputable def candidateMultiDice (m n : ℕ) (k : Fin m) : Fin n → ℝ :=
  if k.val = 0 then candidateMultiInteriorDie m n else candidateMultiEndpointDie n

/-- Unfolding formula for `candidateMultiDice`. -/
lemma candidateMultiDice_def (m n : ℕ) :
    candidateMultiDice m n = fun k : Fin m ↦
      if k.val = 0 then candidateMultiInteriorDie m n else candidateMultiEndpointDie n :=
  rfl

/-- Pointwise evaluation of `candidateMultiDice`. -/
@[simp, grind =]
lemma candidateMultiDice_apply (m n : ℕ) (k : Fin m) :
    candidateMultiDice m n k =
      if k.val = 0 then candidateMultiInteriorDie m n else candidateMultiEndpointDie n :=
  rfl

/-- For $m = 2$, `candidateMultiInteriorDie 2 n` equals `optimalInteriorDie n`. -/
lemma candidateMultiInteriorDie_two (n : ℕ) :
    candidateMultiInteriorDie 2 n = optimalInteriorDie n := by
  ext i
  simp only [candidateMultiInteriorDie_apply, optimalInteriorDie_apply, Nat.cast_ofNat]
  have hden : ((n : ℝ) - 2) * (2 * 2 - 1) + 2 * 2 = 3 * (n : ℝ) - 2 := by ring
  rw [hden]
  split_ifs <;> ring

private lemma filter_interior_eq_erase' {n : ℕ} (hn : 2 ≤ n) :
    Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2) =
      (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨n - 1, by omega⟩ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hv := congrArg Fin.val h
      dsimp at hv
      omega
    · have hv := congrArg Fin.val h
      dsimp at hv
      omega
  · rintro ⟨h1, h2⟩
    have hv1 : i.val ≠ n - 1 := fun h ↦ h1 (Fin.ext h)
    have hv2 : i.val ≠ 0 := fun h ↦ h2 (Fin.ext h)
    omega

private lemma card_interior_filter' {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2)).card = n - 2 := by
  have hlast_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ _⟩
  rw [filter_interior_eq_erase' hn, Finset.card_erase_of_mem hlast_mem,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- For $m \ge 1$ and $n \ge 2$, `candidateMultiInteriorDie m n` is a probability distribution. -/
lemma isProbDist_candidateMultiInteriorDie {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ProbabilityTheory.IsProbDist (candidateMultiInteriorDie m n) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    linarith
  have hn2_nn : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hden_pos : (0 : ℝ) < ((n : ℝ) - 2) * (2 * (m : ℝ) - 1) + 2 * (m : ℝ) := by
    nlinarith
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [candidateMultiInteriorDie_apply]
    split_ifs <;> positivity
  · let i0 : Fin n := ⟨0, by omega⟩
    let iN : Fin n := ⟨n - 1, by omega⟩
    have hlast_ne : iN ≠ i0 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [i0, iN] at hv
      omega
    have hlast_mem : iN ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) _ hlast_mem]
    have hfilter :
        (Finset.univ.erase i0).erase iN =
          Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2) :=
      (filter_interior_eq_erase' hn).symm
    rw [hfilter]
    have hinter :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
          candidateMultiInteriorDie m n i =
        ((n : ℝ) - 2) *
          ((2 * (m : ℝ) - 1) / (((n : ℝ) - 2) * (2 * (m : ℝ) - 1) + 2 * (m : ℝ))) := by
      have hcongr :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
            candidateMultiInteriorDie m n i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
            ((2 * (m : ℝ) - 1) / (((n : ℝ) - 2) * (2 * (m : ℝ) - 1) + 2 * (m : ℝ))) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hi2⟩
        rw [candidateMultiInteriorDie_apply, ite_eq_right_iff.mpr (by omega)]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_interior_filter' hn, Nat.cast_sub hn]
      push_cast
      rfl
    have h0 :
        candidateMultiInteriorDie m n i0 =
          (m : ℝ) / (((n : ℝ) - 2) * (2 * (m : ℝ) - 1) + 2 * (m : ℝ)) := by
      simp [i0]
    have hN :
        candidateMultiInteriorDie m n iN =
          (m : ℝ) / (((n : ℝ) - 2) * (2 * (m : ℝ) - 1) + 2 * (m : ℝ)) := by
      simp [iN]
    rw [h0, hN, hinter, mul_div_assoc', ← add_div, ← add_div,
      div_eq_one_iff_eq hden_pos.ne']
    ring

/-- For $m \ge 1$ and $n \ge 2$, every die in `candidateMultiDice m n` is a probability
distribution. -/
lemma isProbDist_candidateMultiDice {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (k : Fin m) :
    ProbabilityTheory.IsProbDist (candidateMultiDice m n k) := by
  rw [candidateMultiDice_apply]
  split_ifs
  · exact isProbDist_candidateMultiInteriorDie hm hn
  · exact isProbDist_optimalEndpointDie hn

private lemma rev_endpoint_iff' (n : ℕ) (i : Fin n) :
    ((Fin.rev i).val = 0 ∨ (Fin.rev i).val = n - 1) ↔ (i.val = 0 ∨ i.val = n - 1) := by
  have hlt : i.val < n := i.isLt
  have hrev : (Fin.rev i).val = n - 1 - i.val := by
    rw [Fin.val_rev]
    omega
  rw [hrev]
  omega

/-- `candidateMultiInteriorDie m n` is symmetric for all $m, n$. -/
lemma isSymmetricDie_candidateMultiInteriorDie (m n : ℕ) :
    IsSymmetricDie n (candidateMultiInteriorDie m n) := by
  rw [isSymmetricDie_iff]
  intro i
  simp only [candidateMultiInteriorDie_apply, rev_endpoint_iff']

/-- Every die in `candidateMultiDice m n` is symmetric for all $m, n$. -/
lemma isSymmetricDie_candidateMultiDice (m n : ℕ) (k : Fin m) :
    IsSymmetricDie n (candidateMultiDice m n k) := by
  rw [candidateMultiDice_apply]
  split_ifs
  · exact isSymmetricDie_candidateMultiInteriorDie m n
  · exact isSymmetricDie_optimalEndpointDie n

/-- Explicit vectors for the $m = 3, n = 5$ candidate example in Section 5:
$p = (\frac{3}{21}, \frac{5}{21}, \frac{5}{21}, \frac{5}{21}, \frac{3}{21})$ and
$q = r = (\frac{1}{2}, 0, 0, 0, \frac{1}{2})$. -/
lemma candidateMultiDice_three_five :
    candidateMultiDice 3 5 0 = ![3 / 21, 5 / 21, 5 / 21, 5 / 21, 3 / 21] ∧
      candidateMultiDice 3 5 1 = ![1 / 2, 0, 0, 0, 1 / 2] ∧
      candidateMultiDice 3 5 2 = ![1 / 2, 0, 0, 0, 1 / 2] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [candidateMultiDice_apply, candidateMultiInteriorDie_apply] <;> norm_num
  · ext i
    fin_cases i <;> simp [candidateMultiDice_apply, candidateMultiEndpointDie_apply]
  · ext i
    fin_cases i <;> simp [candidateMultiDice_apply, candidateMultiEndpointDie_apply]

/-- For $m = 3$ and $n = 5$, the candidate three-dice configuration achieves
$D = \frac{9}{728}$. -/
theorem multiDiceUniformDist_candidate_three_five :
    multiDiceUniformDist 3 5 (candidateMultiDice 3 5) = 9 / 728 := by
  have hp0 : diePoly 5 (candidateMultiInteriorDie 3 5) =
      Polynomial.C (3 / 21) + Polynomial.C (5 / 21) * Polynomial.X +
        Polynomial.C (5 / 21) * Polynomial.X ^ 2 + Polynomial.C (5 / 21) * Polynomial.X ^ 3 +
        Polynomial.C (3 / 21) * Polynomial.X ^ 4 := by
    rw [diePoly_def, Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one, pow_one,
      candidateMultiInteriorDie_apply, Fin.isValue, Nat.cast_ofNat]
    norm_num
  have hp1 : diePoly 5 (candidateMultiEndpointDie 5) =
      Polynomial.C (1 / 2) + Polynomial.C (1 / 2) * Polynomial.X ^ 4 := by
    rw [diePoly_def, Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one,
      candidateMultiEndpointDie_apply, Fin.isValue]
    norm_num
  let targetPoly : ℝ[X] :=
    Polynomial.C (3 / 84) + Polynomial.C (5 / 84) * Polynomial.X +
      Polynomial.C (5 / 84) * Polynomial.X ^ 2 + Polynomial.C (5 / 84) * Polynomial.X ^ 3 +
      Polynomial.C (9 / 84) * Polynomial.X ^ 4 + Polynomial.C (10 / 84) * Polynomial.X ^ 5 +
      Polynomial.C (10 / 84) * Polynomial.X ^ 6 + Polynomial.C (10 / 84) * Polynomial.X ^ 7 +
      Polynomial.C (9 / 84) * Polynomial.X ^ 8 + Polynomial.C (5 / 84) * Polynomial.X ^ 9 +
      Polynomial.C (5 / 84) * Polynomial.X ^ 10 + Polynomial.C (5 / 84) * Polynomial.X ^ 11 +
      Polynomial.C (3 / 84) * Polynomial.X ^ 12
  have hprod : ∏ k : Fin 3, diePoly 5 (candidateMultiDice 3 5 k) = targetPoly := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    have htarget :
        targetPoly =
          (Polynomial.C (3 / 21) + Polynomial.C (5 / 21) * Polynomial.X +
              Polynomial.C (5 / 21) * Polynomial.X ^ 2 + Polynomial.C (5 / 21) * Polynomial.X ^ 3 +
              Polynomial.C (3 / 21) * Polynomial.X ^ 4) *
            ((Polynomial.C (1 / 2) + Polynomial.C (1 / 2) * Polynomial.X ^ 4) *
              (Polynomial.C (1 / 2) + Polynomial.C (1 / 2) * Polynomial.X ^ 4)) := by
      dsimp [targetPoly]
      have hnum :
          Polynomial.C (3 / 84 : ℝ) = Polynomial.C ((3 / 21) * ((1 / 2) * (1 / 2))) ∧
          Polynomial.C (5 / 84 : ℝ) = Polynomial.C ((5 / 21) * ((1 / 2) * (1 / 2))) ∧
          Polynomial.C (9 / 84 : ℝ) =
            Polynomial.C ((3 / 21) * ((1 / 2) * (1 / 2)) +
              (3 / 21) * ((1 / 2) * (1 / 2) + (1 / 2) * (1 / 2))) ∧
          Polynomial.C (10 / 84 : ℝ) =
            Polynomial.C ((5 / 21) * ((1 / 2) * (1 / 2) + (1 / 2) * (1 / 2))) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
      rw [hnum.1, hnum.2.1, hnum.2.2.1, hnum.2.2.2]
      simp only [map_add, map_mul]
      ring
    rw [htarget]
    dsimp [targetPoly]
    rw [hp0, hp1]
  have hcoeff : ∀ s : ℕ,
      multiDiceSumWeight 3 5 (candidateMultiDice 3 5) (3 + s) = targetPoly.coeff s := by
    intro s
    rw [← coeff_prod_diePoly, hprod]
  rw [multiDiceUniformDist_def]
  have hIcc : Finset.Icc 3 15 = (Finset.range 13).image (fun s ↦ 3 + s) := by decide
  have hinj : Set.InjOn (fun s : ℕ ↦ 3 + s) (Finset.range 13) := by
    intro a _ b _ h
    dsimp at h
    omega
  rw [show 3 * 5 = 15 by norm_num, hIcc, Finset.sum_image hinj]
  simp only [hcoeff]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  dsimp [targetPoly]
  simp only [Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X]
  norm_num

end CandidateFamily

section SecondOpenQuestion

/-- Second open question of Section 5: for $m$ $n$-sided dice, `w` minimizes
`multiDiceUniformDist m n` if and only if there exists a distinguished die index
$k_0 : \mathrm{Fin}\,m$ such that `w k₀ = candidateMultiInteriorDie m n` and
`w k = candidateMultiEndpointDie n` for all $k \ne k_0$. -/
def SecondOpenQuestion (m n : ℕ) : Prop :=
  ∀ w : Fin m → Fin n → ℝ,
    IsMultiDiceMinimizer m n w ↔
      ∃ k₀ : Fin m,
        w k₀ = candidateMultiInteriorDie m n ∧
          ∀ k : Fin m, k ≠ k₀ → w k = candidateMultiEndpointDie n

/-- Unfolding formula for `SecondOpenQuestion`. -/
lemma secondOpenQuestion_def (m n : ℕ) :
    SecondOpenQuestion m n =
      ∀ w : Fin m → Fin n → ℝ,
        IsMultiDiceMinimizer m n w ↔
          ∃ k₀ : Fin m,
            w k₀ = candidateMultiInteriorDie m n ∧
              ∀ k : Fin m, k ≠ k₀ → w k = candidateMultiEndpointDie n :=
  rfl

/-- Characterization of `SecondOpenQuestion`. -/
@[simp, grind =]
lemma secondOpenQuestion_iff (m n : ℕ) :
    SecondOpenQuestion m n ↔
      ∀ w : Fin m → Fin n → ℝ,
        IsMultiDiceMinimizer m n w ↔
          ∃ k₀ : Fin m,
            w k₀ = candidateMultiInteriorDie m n ∧
              ∀ k : Fin m, k ≠ k₀ → w k = candidateMultiEndpointDie n :=
  Iff.rfl

/-- For $m = 2$ and $n \ge 2$, `SecondOpenQuestion 2 n` holds by Theorem 1. -/
theorem secondOpenQuestion_two {n : ℕ} (hn : 2 ≤ n) : SecondOpenQuestion 2 n := by
  intro w
  have hw_eq : w = ![w 0, w 1] := by
    ext j i
    fin_cases j <;> rfl
  constructor
  · rintro ⟨hprob, hmin⟩
    have hmin2 :
        ∀ p' q' : Fin n → ℝ, ProbabilityTheory.IsProbDist p' → ProbabilityTheory.IsProbDist q' →
          twoDiceUniformDist n (w 0) (w 1) ≤ twoDiceUniformDist n p' q' := by
      intro p' q' hp' hq'
      have hprob' :
          ∀ j : Fin 2, ProbabilityTheory.IsProbDist ((![p', q'] : Fin 2 → Fin n → ℝ) j) := by
        intro j
        fin_cases j
        · exact hp'
        · exact hq'
      have hle := hmin ![p', q'] hprob'
      rw [hw_eq, multiDiceUniformDist_two (by omega), multiDiceUniformDist_two (by omega)] at hle
      exact hle
    rcases (twoDiceUniformDist_isMin_iff hn (hprob 0) (hprob 1)).mp hmin2 with
      ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
    · refine ⟨1, ?_, ?_⟩
      · rw [hq_eq, candidateMultiInteriorDie_two]
      · intro k hk
        fin_cases k <;> dsimp at hk ⊢
        · exact hp_eq
        · exact absurd rfl hk
    · refine ⟨0, ?_, ?_⟩
      · rw [hp_eq, candidateMultiInteriorDie_two]
      · intro k hk
        fin_cases k <;> dsimp at hk ⊢
        · exact absurd rfl hk
        · exact hq_eq
  · rintro ⟨k₀, hk₀, hrest⟩
    have hcases :
        (w 0 = optimalEndpointDie n ∧ w 1 = optimalInteriorDie n) ∨
          (w 0 = optimalInteriorDie n ∧ w 1 = optimalEndpointDie n) := by
      fin_cases k₀ <;> dsimp at hk₀ hrest
      · right
        refine ⟨?_, ?_⟩
        · rw [hk₀, candidateMultiInteriorDie_two]
        · exact hrest 1 (by decide)
      · left
        refine ⟨?_, ?_⟩
        · exact hrest 0 (by decide)
        · rw [hk₀, candidateMultiInteriorDie_two]
    have hprob : ∀ j : Fin 2, ProbabilityTheory.IsProbDist (w j) := by
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        (intro j; fin_cases j <;> dsimp)
      · rw [h0]; exact isProbDist_optimalEndpointDie hn
      · rw [h1]; exact isProbDist_optimalInteriorDie hn
      · rw [h0]; exact isProbDist_optimalInteriorDie hn
      · rw [h1]; exact isProbDist_optimalEndpointDie hn
    refine ⟨hprob, ?_⟩
    intro w' hprob'
    have hw'_eq : w' = ![w' 0, w' 1] := by
      ext j i
      fin_cases j <;> rfl
    rw [hw_eq, hw'_eq, multiDiceUniformDist_two (by omega), multiDiceUniformDist_two (by omega)]
    exact ((twoDiceUniformDist_isMin_iff hn (hprob 0) (hprob 1)).mpr hcases)
      (w' 0) (w' 1) (hprob' 0) (hprob' 1)

/-- For $n \ge 2$, the candidate pair `candidateMultiDice 2 n` is a minimizer of
`multiDiceUniformDist 2 n`, witnessing non-vacuity of `IsMultiDiceMinimizer`. -/
theorem isMultiDiceMinimizer_candidateMultiDice_two {n : ℕ} (hn : 2 ≤ n) :
    IsMultiDiceMinimizer 2 n (candidateMultiDice 2 n) := by
  refine (secondOpenQuestion_two hn (candidateMultiDice 2 n)).mpr ⟨0, ?_, ?_⟩
  · simp
  · intro k hk
    have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [candidateMultiDice_apply, hk0]

end SecondOpenQuestion

end Papers.arxiv_2304_08501
