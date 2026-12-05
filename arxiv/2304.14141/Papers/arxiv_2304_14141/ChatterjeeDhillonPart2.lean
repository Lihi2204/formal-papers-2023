module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "On subset sums of
   $\mathbb{Z}_n^{\times}$ which are equally distributed modulo $n$", arXiv:2304.14141 (v1),
   https://arxiv.org/abs/2304.14141, DOI: https://doi.org/10.1007/s00013-023-01853-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14141.ChatterjeeDhillonPart2Groups

/-!
# Theorem 2.2, Part 2: Complete Repaired Characterization and Source-Errata Disproofs

This module combines the analytic characterization of `ChatterjeeDhillonPart2Analytic.lean` with
the group-theoretic and quadratic-reciprocity infrastructure of `ChatterjeeDhillonPart2Groups.lean`
to prove the full repaired biconditional for **Theorem 2.2, Part 2** (`\label{part 5}`,
`main.tex:102-110`, citing Chatterjee–Dhillon 2020) and to formally disprove the two literal source
errata in `arXiv:2304.14141v1`:

1. **Literal Condition (Ia) erratum (`main.tex:105`)**: when $p_1 \equiv p_2 \equiv 3 \pmod{4}$,
   the paper literally requires both $p_1 \bmod p_2^{a_2}$ and $p_2 \bmod p_1^{a_1}$ to be
   semi-primitive roots, which is impossible by quadratic reciprocity
   (`not_both_isSemiPrimitiveRootMod_of_mod_four_eq_three`), refuting the literal biconditional at
   $q = 21 = 3 \cdot 7$ (`not_theorem_2_2_part2_literal`).
2. **Literal Condition (II) erratum (`main.tex:107`)**: the paper requires $(p_i - 1)/2$ to be
   pairwise coprime rather than $\varphi(p_i^{a_i})/2$. At $q = 3^2 \cdot 7 \cdot 23 = 1449$,
   literal Condition (II) holds (`chatterjeeDhillonCondII_Literal_1449`), whereas
   $L_2(1449) \cup \{\pi\}$ is $\overline{\mathbb{Q}}$-linearly dependent
   (`not_linearIndependent_cyclotomicLogFamily2_1449`).
3. **Full Repaired Theorem 2.2, Part 2 (`theorem_2_2_part2_repaired`)**: for every odd integer
   $q \ge 3$ with at least two distinct prime factors, $L_2(q) \cup \{\pi\}$ is
   $\overline{\mathbb{Q}}$-linearly independent if and only if
   `ChatterjeeDhillonPart2RepairedCond q` holds.

## Main declarations

- `Papers.arxiv_2304_14141.not_both_isSemiPrimitiveRootMod_of_mod_four_eq_three`
- `Papers.arxiv_2304_14141.allPrimeComplementsGenerated_iff_chatterjeeDhillonPart2RepairedCond`
- `Papers.arxiv_2304_14141.theorem_2_2_part2_repaired`
- `Papers.arxiv_2304_14141.chatterjeeDhillonCondI_Repaired_21`
- `Papers.arxiv_2304_14141.linearIndependent_cyclotomicLogFamily2_21`
- `Papers.arxiv_2304_14141.not_theorem_2_2_part2_literal`
- `Papers.arxiv_2304_14141.chatterjeeDhillonCondII_Literal_1449`
- `Papers.arxiv_2304_14141.not_linearIndependent_cyclotomicLogFamily2_1449`
- `Papers.arxiv_2304_14141.theorem_2_2_part2_hypotheses_nonempty`

## Source correspondence

- `main.tex` (`arXiv:2304.14141v1`), lines 102–110
  (Theorem 2.2, Part 2).
-/

public section

open PaperLib

namespace Papers.arxiv_2304_14141

/-! ### 1. Group-Theoretic Classification and Repaired Theorem 2.2, Part 2 -/

section ClassificationAndMainTheorem

/-- **Quadratic-reciprocity obstruction to literal Condition (Ia) (`main.tex:105`)**:
for distinct primes $p_1 \equiv p_2 \equiv 3 \pmod{4}$ and exponents $a_1, a_2 \ge 1$, it is
impossible for both $p_1$ to be a semi-primitive root modulo $p_2^{a_2}$ and $p_2$ to be a
semi-primitive root modulo $p_1^{a_1}$. -/
theorem not_both_isSemiPrimitiveRootMod_of_mod_four_eq_three {p₁ p₂ a₁ a₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hp₁3 : p₁ % 4 = 3) (hp₂3 : p₂ % 4 = 3) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    ¬ (ZMod.IsSemiPrimitiveRootMod (p₁ : ℤ) (p₂ ^ a₂) ∧
       ZMod.IsSemiPrimitiveRootMod (p₂ : ℤ) (p₁ ^ a₁)) := by
  rintro ⟨h1, h2⟩
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Fact p₂.Prime := ⟨hp₂⟩
  have hcop12 : p₁.Coprime (p₂ ^ a₂) := ((Nat.coprime_primes hp₁ hp₂).mpr hne).pow_right a₂
  have hcop21 : p₂.Coprime (p₁ ^ a₁) := ((Nat.coprime_primes hp₂ hp₁).mpr hne.symm).pow_right a₁
  have hl1 : legendreSym p₂ (p₁ : ℤ) = 1 :=
    legendreSym_of_isSemiPrimitiveRootMod (by omega) ha₂ hcop12 h1
  have hl2 : legendreSym p₁ (p₂ : ℤ) = 1 :=
    legendreSym_of_isSemiPrimitiveRootMod (by omega) ha₁ hcop21 h2
  have hqr := legendreSym.quadratic_reciprocity_three_mod_four hp₁3 hp₂3
  rw [hl1, hl2] at hqr
  omega

private lemma not_both_isPrimitiveRootMod_of_mod_four_eq_three {p₁ p₂ a₁ a₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hp₁3 : p₁ % 4 = 3) (hp₂3 : p₂ % 4 = 3) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    ¬ (IsPrimitiveRootMod p₁ (p₂ ^ a₂) ∧ IsPrimitiveRootMod p₂ (p₁ ^ a₁)) := by
  rintro ⟨h1, h2⟩
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Fact p₂.Prime := ⟨hp₂⟩
  have hcop12 : p₁.Coprime (p₂ ^ a₂) := ((Nat.coprime_primes hp₁ hp₂).mpr hne).pow_right a₂
  have hcop21 : p₂.Coprime (p₁ ^ a₁) := ((Nat.coprime_primes hp₂ hp₁).mpr hne.symm).pow_right a₁
  have hl1 : legendreSym p₂ (p₁ : ℤ) = -1 :=
    legendreSym_of_isPrimitiveRootMod (by omega) ha₂ hcop12 h1
  have hl2 : legendreSym p₁ (p₂ : ℤ) = -1 :=
    legendreSym_of_isPrimitiveRootMod (by omega) ha₁ hcop21 h2
  have hqr := legendreSym.quadratic_reciprocity_three_mod_four hp₁3 hp₂3
  rw [hl1, hl2] at hqr
  omega

private lemma factor_two_primes_eq {q p₁ p₂ : ℕ} (hq : q ≠ 0) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (hpf : q.primeFactors = {p₁, p₂}) :
    q = p₁ ^ q.factorization p₁ * p₂ ^ q.factorization p₂ := by
  apply Nat.factorization_inj hq (mul_pos (pow_pos hp₁.pos _) (pow_pos hp₂.pos _)).ne'
  rw [Nat.factorization_mul (pow_pos hp₁.pos _).ne' (pow_pos hp₂.pos _).ne',
    Nat.factorization_pow, Nat.factorization_pow, hp₁.factorization, hp₂.factorization]
  ext p
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases h1 : p₁ = p
  · subst h1; simp [hne.symm]
  · by_cases h2 : p₂ = p
    · subst h2; simp [h1]
    · simp only [h1, h2, ↓reduceIte, add_zero]
      have hnot : p ∉ q.primeFactors := by rw [hpf]; simp [Ne.symm h1, Ne.symm h2]
      by_contra hne0
      exact hnot (Nat.support_factorization q ▸ Finsupp.mem_support_iff.mpr hne0)

private lemma factor_three_primes_eq {q p₁ p₂ p₃ : ℕ} (hq : q ≠ 0)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) (hpf : q.primeFactors = {p₁, p₂, p₃}) :
    q = p₁ ^ q.factorization p₁ * p₂ ^ q.factorization p₂ * p₃ ^ q.factorization p₃ := by
  have hr_ne : p₁ ^ q.factorization p₁ * p₂ ^ q.factorization p₂ * p₃ ^ q.factorization p₃ ≠ 0 :=
    (mul_pos (mul_pos (pow_pos hp₁.pos _) (pow_pos hp₂.pos _)) (pow_pos hp₃.pos _)).ne'
  apply Nat.factorization_inj hq hr_ne
  rw [Nat.factorization_mul (mul_pos (pow_pos hp₁.pos _) (pow_pos hp₂.pos _)).ne'
        (pow_pos hp₃.pos _).ne',
    Nat.factorization_mul (pow_pos hp₁.pos _).ne' (pow_pos hp₂.pos _).ne',
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    hp₁.factorization, hp₂.factorization, hp₃.factorization]
  ext p
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases h1 : p₁ = p
  · subst h1; simp [h12.symm, h13.symm]
  · by_cases h2 : p₂ = p
    · subst h2; simp [h1, h23.symm]
    · by_cases h3 : p₃ = p
      · subst h3; simp [h1, h2]
      · simp only [h1, h2, h3, ↓reduceIte, add_zero]
        have hnot : p ∉ q.primeFactors := by
          rw [hpf]; simp [Ne.symm h1, Ne.symm h2, Ne.symm h3]
        by_contra hne0
        exact hnot (Nat.support_factorization q ▸ Finsupp.mem_support_iff.mpr hne0)

/-- Group-theoretic equivalence: for any odd integer $q \ge 3$ with at least two distinct prime
factors, `AllPrimeComplementsGenerated q` holds if and only if
`ChatterjeeDhillonPart2RepairedCond q` holds. -/
theorem allPrimeComplementsGenerated_iff_chatterjeeDhillonPart2RepairedCond {q : ℕ} (hq : 3 ≤ q)
    (hodd : Odd q) (hcard : 2 ≤ q.primeFactors.card) :
    AllPrimeComplementsGenerated q ↔ ChatterjeeDhillonPart2RepairedCond q := by
  rw [chatterjeeDhillonPart2RepairedCond_def, chatterjeeDhillonCondI_Repaired_def,
    chatterjeeDhillonCondII_Repaired_def]
  constructor
  · intro hgen
    have hle3 : q.primeFactors.card ≤ 3 :=
      primeFactors_card_le_three_of_allPrimeComplementsGenerated hq hodd hgen
    rw [allPrimeComplementsGenerated_def] at hgen
    have hcases : q.primeFactors.card = 2 ∨ q.primeFactors.card = 3 := by omega
    rcases hcases with hcard2 | hcard3
    · left
      rw [Finset.card_eq_two] at hcard2
      rcases hcard2 with ⟨p₁, p₂, h12, hpf⟩
      have hp₁_mem : p₁ ∈ q.primeFactors := hpf ▸ Finset.mem_insert_self p₁ {p₂}
      have hp₂_mem : p₂ ∈ q.primeFactors :=
        hpf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
      have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_mem
      have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂_mem
      have hp₁q : p₁ ∣ q := Nat.dvd_of_mem_primeFactors hp₁_mem
      have hp₂q : p₂ ∣ q := Nat.dvd_of_mem_primeFactors hp₂_mem
      have hp₁2 : p₁ ≠ 2 := fun h ↦ Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h ▸ hp₁q))
      have hp₂2 : p₂ ≠ 2 := fun h ↦ Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h ▸ hp₂q))
      let a₁ : ℕ := q.factorization p₁
      let a₂ : ℕ := q.factorization p₂
      have ha₁ : 1 ≤ a₁ := (hp₁.dvd_iff_one_le_factorization (by omega)).mp hp₁q
      have ha₂ : 1 ≤ a₂ := (hp₂.dvd_iff_one_le_factorization (by omega)).mp hp₂q
      have hq_eq : q = p₁ ^ a₁ * p₂ ^ a₂ := factor_two_primes_eq (by omega) hp₁ hp₂ h12 hpf
      have hcop12 : p₁.Coprime (p₂ ^ a₂) := ((Nat.coprime_primes hp₁ hp₂).mpr h12).pow_right a₂
      have hcop21 : p₂.Coprime (p₁ ^ a₁) := ((Nat.coprime_primes hp₂ hp₁).mpr h12.symm).pow_right a₁
      have htop1 := hgen p₁ a₁ (p₂ ^ a₂) hp₁ ha₁ hcop12.symm (by rw [hq_eq, mul_comm])
      have htop2 := hgen p₂ a₂ (p₁ ^ a₁) hp₂ ha₂ hcop21.symm hq_eq
      have hc1 := (closure_primePow_eq_top_iff hp₂ hp₂2 ha₂ hcop12).mp htop1
      have hc2 := (closure_primePow_eq_top_iff hp₁ hp₁2 ha₁ hcop21).mp htop2
      refine ⟨p₁, p₂, a₁, a₂, hp₁, hp₂, hp₁2, hp₂2, h12, ha₁, ha₂, hq_eq, ?_⟩
      by_cases h33 : p₁ % 4 = 3 ∧ p₂ % 4 = 3
      · left
        refine ⟨h33.1, h33.2, ?_⟩
        rcases hc1 with h1p | ⟨_, h1s⟩ <;> rcases hc2 with h2p | ⟨_, h2s⟩
        · exact absurd ⟨h1p, h2p⟩
            (not_both_isPrimitiveRootMod_of_mod_four_eq_three hp₁ hp₂ h12 h33.1 h33.2 ha₁ ha₂)
        · exact Or.inl ⟨h1p, h2s⟩
        · exact Or.inr ⟨h1s, h2p⟩
        · exact absurd ⟨h1s, h2s⟩
            (not_both_isSemiPrimitiveRootMod_of_mod_four_eq_three hp₁ hp₂ h12 h33.1 h33.2 ha₁ ha₂)
      · right
        have hp₁_mod : p₁ % 4 = 1 ∨ p₁ % 4 = 3 := by
          have := Nat.odd_iff.mp (hp₁.odd_of_ne_two hp₁2); omega
        have hp₂_mod : p₂ % 4 = 1 ∨ p₂ % 4 = 3 := by
          have := Nat.odd_iff.mp (hp₂.odd_of_ne_two hp₂2); omega
        have : Fact p₁.Prime := ⟨hp₁⟩
        have : Fact p₂.Prime := ⟨hp₂⟩
        have h1p : IsPrimitiveRootMod p₁ (p₂ ^ a₂) := by
          rcases hc1 with h1 | ⟨hp2_3, h1s⟩
          · exact h1
          · exfalso
            have hp1_1 : p₁ % 4 = 1 := by omega
            have h2p : IsPrimitiveRootMod p₂ (p₁ ^ a₁) := by
              rcases hc2 with h2 | ⟨hp1_3, _⟩
              · exact h2
              · omega
            have hl1 := legendreSym_of_isSemiPrimitiveRootMod hp₂2 ha₂ hcop12 h1s
            have hl2 := legendreSym_of_isPrimitiveRootMod hp₁2 ha₁ hcop21 h2p
            have hqr := legendreSym.quadratic_reciprocity_one_mod_four hp1_1 hp₂2
            rw [hl1, hl2] at hqr; omega
        have h2p : IsPrimitiveRootMod p₂ (p₁ ^ a₁) := by
          rcases hc2 with h2 | ⟨hp1_3, h2s⟩
          · exact h2
          · exfalso
            have hp2_1 : p₂ % 4 = 1 := by omega
            have hl1 := legendreSym_of_isPrimitiveRootMod hp₂2 ha₂ hcop12 h1p
            have hl2 := legendreSym_of_isSemiPrimitiveRootMod hp₁2 ha₁ hcop21 h2s
            have hqr := legendreSym.quadratic_reciprocity_one_mod_four hp2_1 hp₁2
            rw [hl1, hl2] at hqr; omega
        exact ⟨h33, h1p, h2p⟩
    · right
      rw [Finset.card_eq_three] at hcard3
      rcases hcard3 with ⟨p₁, p₂, p₃, h12, h13, h23, hpf⟩
      have hp₁_mem : p₁ ∈ q.primeFactors := hpf ▸ Finset.mem_insert_self p₁ {p₂, p₃}
      have hp₂_mem : p₂ ∈ q.primeFactors :=
        hpf ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ {p₃})
      have hp₃_mem : p₃ ∈ q.primeFactors :=
        hpf ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₃))
      have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_mem
      have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂_mem
      have hp₃ : p₃.Prime := Nat.prime_of_mem_primeFactors hp₃_mem
      have hp₁q : p₁ ∣ q := Nat.dvd_of_mem_primeFactors hp₁_mem
      have hp₂q : p₂ ∣ q := Nat.dvd_of_mem_primeFactors hp₂_mem
      have hp₃q : p₃ ∣ q := Nat.dvd_of_mem_primeFactors hp₃_mem
      have hp₁2 : p₁ ≠ 2 := fun h ↦ Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h ▸ hp₁q))
      have hp₂2 : p₂ ≠ 2 := fun h ↦ Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h ▸ hp₂q))
      have hp₃2 : p₃ ≠ 2 := fun h ↦ Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h ▸ hp₃q))
      let a₁ : ℕ := q.factorization p₁
      let a₂ : ℕ := q.factorization p₂
      let a₃ : ℕ := q.factorization p₃
      have ha₁ : 1 ≤ a₁ := (hp₁.dvd_iff_one_le_factorization (by omega)).mp hp₁q
      have ha₂ : 1 ≤ a₂ := (hp₂.dvd_iff_one_le_factorization (by omega)).mp hp₂q
      have ha₃ : 1 ≤ a₃ := (hp₃.dvd_iff_one_le_factorization (by omega)).mp hp₃q
      have hq_eq : q = p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃ :=
        factor_three_primes_eq (by omega) hp₁ hp₂ hp₃ h12 h13 h23 hpf
      have hcop_pow (r s b c : ℕ) (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) :
          (r ^ b).Coprime (s ^ c) := ((Nat.coprime_primes hr hs).mpr hne).pow b c
      have hcop12 : (p₁ ^ a₁).Coprime (p₂ ^ a₂) := hcop_pow p₁ p₂ a₁ a₂ hp₁ hp₂ h12
      have hcop23 : (p₂ ^ a₂).Coprime (p₃ ^ a₃) := hcop_pow p₂ p₃ a₂ a₃ hp₂ hp₃ h23
      have hcop13 : (p₁ ^ a₁).Coprime (p₃ ^ a₃) := hcop_pow p₁ p₃ a₁ a₃ hp₁ hp₃ h13
      have hc1_2 : p₁.Coprime (p₂ ^ a₂) := ((Nat.coprime_primes hp₁ hp₂).mpr h12).pow_right a₂
      have hc1_3 : p₁.Coprime (p₃ ^ a₃) := ((Nat.coprime_primes hp₁ hp₃).mpr h13).pow_right a₃
      have hc2_1 : p₂.Coprime (p₁ ^ a₁) := ((Nat.coprime_primes hp₂ hp₁).mpr h12.symm).pow_right a₁
      have hc2_3 : p₂.Coprime (p₃ ^ a₃) := ((Nat.coprime_primes hp₂ hp₃).mpr h23).pow_right a₃
      have hc3_1 : p₃.Coprime (p₁ ^ a₁) := ((Nat.coprime_primes hp₃ hp₁).mpr h13.symm).pow_right a₁
      have hc3_2 : p₃.Coprime (p₂ ^ a₂) := ((Nat.coprime_primes hp₃ hp₂).mpr h23.symm).pow_right a₂
      have hgen1 : Subgroup.closure
          ({((-1 : (ZMod (p₂ ^ a₂))ˣ), (-1 : (ZMod (p₃ ^ a₃))ˣ)),
            (ZMod.unitOfCoprime p₁ hc1_2, ZMod.unitOfCoprime p₁ hc1_3)} : Set _) = ⊤ :=
        (unitsProdEquiv_closure_top_iff hcop23 (hc1_2.mul_right hc1_3)).mp
          (hgen p₁ a₁ (p₂ ^ a₂ * p₃ ^ a₃) hp₁ ha₁ (hc1_2.mul_right hc1_3).symm
            (by rw [hq_eq]; ring))
      have hgen2 : Subgroup.closure
          ({((-1 : (ZMod (p₁ ^ a₁))ˣ), (-1 : (ZMod (p₃ ^ a₃))ˣ)),
            (ZMod.unitOfCoprime p₂ hc2_1, ZMod.unitOfCoprime p₂ hc2_3)} : Set _) = ⊤ :=
        (unitsProdEquiv_closure_top_iff hcop13 (hc2_1.mul_right hc2_3)).mp
          (hgen p₂ a₂ (p₁ ^ a₁ * p₃ ^ a₃) hp₂ ha₂ (hc2_1.mul_right hc2_3).symm
            (by rw [hq_eq]; ring))
      have hgen3 : Subgroup.closure
          ({((-1 : (ZMod (p₁ ^ a₁))ˣ), (-1 : (ZMod (p₂ ^ a₂))ˣ)),
            (ZMod.unitOfCoprime p₃ hc3_1, ZMod.unitOfCoprime p₃ hc3_2)} : Set _) = ⊤ :=
        (unitsProdEquiv_closure_top_iff hcop12 (hc3_1.mul_right hc3_2)).mp
          (hgen p₃ a₃ (p₁ ^ a₁ * p₂ ^ a₂) hp₃ ha₃ (hc3_1.mul_right hc3_2).symm hq_eq)
      obtain ⟨hcop_m23, h1_p2_1, h1_p3_1, h1_33⟩ :=
        closure_prod_primePow_imp hp₂ hp₂2 ha₂ hp₃ hp₃2 ha₃ hc1_2 hc1_3 hgen1
      obtain ⟨hcop_m13, h2_p1_1, h2_p3_1, h2_33⟩ :=
        closure_prod_primePow_imp hp₁ hp₁2 ha₁ hp₃ hp₃2 ha₃ hc2_1 hc2_3 hgen2
      obtain ⟨hcop_m12, h3_p1_1, h3_p2_1, h3_33⟩ :=
        closure_prod_primePow_imp hp₁ hp₁2 ha₁ hp₂ hp₂2 ha₂ hc3_1 hc3_2 hgen3
      have hnot_one_mod_four (r s t ar as at_ : ℕ)
          (hr : r.Prime) (hr2 : r ≠ 2) (har : 1 ≤ ar)
          (hs : s.Prime) (hs2 : s ≠ 2) (has : 1 ≤ as)
          (ht : t.Prime) (ht2 : t ≠ 2) (hat : 1 ≤ at_)
          (hrs : r ≠ s) (hrt : r ≠ t) (hr1 : r % 4 = 1)
          (hcop_rs : ((r ^ ar).totient / 2).Coprime ((s ^ as).totient / 2))
          (hcop_rt : ((r ^ ar).totient / 2).Coprime ((t ^ at_).totient / 2))
          (hs_prim : IsPrimitiveRootMod s (r ^ ar))
          (ht_prim : IsPrimitiveRootMod t (r ^ ar))
          (hr_st : s % 4 = 3 → t % 4 = 3 →
            (IsPrimitiveRootMod r (s ^ as) ∧
              ZMod.IsSemiPrimitiveRootMod (r : ℤ) (t ^ at_)) ∨
            (ZMod.IsSemiPrimitiveRootMod (r : ℤ) (s ^ as) ∧
              IsPrimitiveRootMod r (t ^ at_))) : False := by
        have hmr_ev : Even ((r ^ ar).totient / 2) := Nat.not_odd_iff_even.mp fun h ↦ by
          have := (totient_prime_pow_div_two_odd_iff hr hr2 har).mp h; omega
        have hms_odd : Odd ((s ^ as).totient / 2) := by
          by_contra h
          have hms_ev := Nat.not_odd_iff_even.mp h
          have h2 : 2 ∣ Nat.gcd ((r ^ ar).totient / 2) ((s ^ as).totient / 2) :=
            Nat.dvd_gcd (even_iff_two_dvd.mp hmr_ev) (even_iff_two_dvd.mp hms_ev)
          rw [hcop_rs.gcd_eq_one] at h2; omega
        have hmt_odd : Odd ((t ^ at_).totient / 2) := by
          by_contra h
          have hmt_ev := Nat.not_odd_iff_even.mp h
          have h2 : 2 ∣ Nat.gcd ((r ^ ar).totient / 2) ((t ^ at_).totient / 2) :=
            Nat.dvd_gcd (even_iff_two_dvd.mp hmr_ev) (even_iff_two_dvd.mp hmt_ev)
          rw [hcop_rt.gcd_eq_one] at h2; omega
        have hs3 : s % 4 = 3 := (totient_prime_pow_div_two_odd_iff hs hs2 has).mp hms_odd
        have ht3 : t % 4 = 3 := (totient_prime_pow_div_two_odd_iff ht ht2 hat).mp hmt_odd
        have : Fact r.Prime := ⟨hr⟩
        have : Fact s.Prime := ⟨hs⟩
        have : Fact t.Prime := ⟨ht⟩
        have hsr : legendreSym r (s : ℤ) = -1 := legendreSym_of_isPrimitiveRootMod hr2 har
          (((Nat.coprime_primes hs hr).mpr hrs.symm).pow_right ar) hs_prim
        have htr : legendreSym r (t : ℤ) = -1 := legendreSym_of_isPrimitiveRootMod hr2 har
          (((Nat.coprime_primes ht hr).mpr hrt.symm).pow_right ar) ht_prim
        have hrs_leg : legendreSym s (r : ℤ) = -1 := by
          rw [legendreSym.quadratic_reciprocity_one_mod_four hr1 hs2, hsr]
        have hrt_leg : legendreSym t (r : ℤ) = -1 := by
          rw [legendreSym.quadratic_reciprocity_one_mod_four hr1 ht2, htr]
        rcases hr_st hs3 ht3 with ⟨_, hsemi⟩ | ⟨hsemi, _⟩
        · have h1 := legendreSym_of_isSemiPrimitiveRootMod ht2 hat
            (((Nat.coprime_primes hr ht).mpr hrt).pow_right at_) hsemi
          rw [h1] at hrt_leg; omega
        · have h1 := legendreSym_of_isSemiPrimitiveRootMod hs2 has
            (((Nat.coprime_primes hr hs).mpr hrs).pow_right as) hsemi
          rw [h1] at hrs_leg; omega
      have hp₁3 : p₁ % 4 = 3 := by
        have hmod := Nat.odd_iff.mp (hp₁.odd_of_ne_two hp₁2)
        by_contra hne3
        have hp1_1 : p₁ % 4 = 1 := by omega
        exact hnot_one_mod_four p₁ p₂ p₃ a₁ a₂ a₃ hp₁ hp₁2 ha₁ hp₂ hp₂2 ha₂ hp₃ hp₃2 ha₃ h12 h13
          hp1_1 hcop_m12 hcop_m13 (h2_p1_1 hp1_1) (h3_p1_1 hp1_1) h1_33
      have hp₂3 : p₂ % 4 = 3 := by
        have hmod := Nat.odd_iff.mp (hp₂.odd_of_ne_two hp₂2)
        by_contra hne3
        have hp2_1 : p₂ % 4 = 1 := by omega
        exact hnot_one_mod_four p₂ p₁ p₃ a₂ a₁ a₃ hp₂ hp₂2 ha₂ hp₁ hp₁2 ha₁ hp₃ hp₃2 ha₃ h12.symm
          h23 hp2_1 hcop_m12.symm hcop_m23 (h1_p2_1 hp2_1) (h3_p2_1 hp2_1) h2_33
      have hp₃3 : p₃ % 4 = 3 := by
        have hmod := Nat.odd_iff.mp (hp₃.odd_of_ne_two hp₃2)
        by_contra hne3
        have hp3_1 : p₃ % 4 = 1 := by omega
        exact hnot_one_mod_four p₃ p₁ p₂ a₃ a₁ a₂ hp₃ hp₃2 ha₃ hp₁ hp₁2 ha₁ hp₂ hp₂2 ha₂ h13.symm
          h23.symm hp3_1 hcop_m13.symm hcop_m23.symm (h1_p3_1 hp3_1) (h2_p3_1 hp3_1) h3_33
      rcases h1_33 hp₂3 hp₃3 with ⟨h1p2, h1s3⟩ | ⟨h1s2, h1p3⟩
      · have h2s1 : ZMod.IsSemiPrimitiveRootMod (p₂ : ℤ) (p₁ ^ a₁) ∧
            IsPrimitiveRootMod p₂ (p₃ ^ a₃) := by
          rcases h2_33 hp₁3 hp₃3 with ⟨h2p1, _⟩ | ⟨h2s1, h2p3⟩
          · exact absurd ⟨h1p2, h2p1⟩
              (not_both_isPrimitiveRootMod_of_mod_four_eq_three hp₁ hp₂ h12 hp₁3 hp₂3 ha₁ ha₂)
          · exact ⟨h2s1, h2p3⟩
        have h3p1 : IsPrimitiveRootMod p₃ (p₁ ^ a₁) ∧
            ZMod.IsSemiPrimitiveRootMod (p₃ : ℤ) (p₂ ^ a₂) := by
          rcases h3_33 hp₁3 hp₂3 with ⟨h3p1, h3s2⟩ | ⟨h3s1, _⟩
          · exact ⟨h3p1, h3s2⟩
          · exact absurd ⟨h1s3, h3s1⟩
              (not_both_isSemiPrimitiveRootMod_of_mod_four_eq_three hp₁ hp₃ h13 hp₁3 hp₃3 ha₁ ha₃)
        exact ⟨p₁, p₂, p₃, a₁, a₂, a₃, hp₁, hp₂, hp₃, h12, h23, h13, hp₁3, hp₂3, hp₃3,
          ha₁, ha₂, ha₃, hq_eq, hcop_m12, hcop_m23, hcop_m13,
          h1p2, h2s1.2, h3p1.1, h1s3, h2s1.1, h3p1.2⟩
      · have h3s1 : ZMod.IsSemiPrimitiveRootMod (p₃ : ℤ) (p₁ ^ a₁) ∧
            IsPrimitiveRootMod p₃ (p₂ ^ a₂) := by
          rcases h3_33 hp₁3 hp₂3 with ⟨h3p1, _⟩ | ⟨h3s1, h3p2⟩
          · exact absurd ⟨h1p3, h3p1⟩
              (not_both_isPrimitiveRootMod_of_mod_four_eq_three hp₁ hp₃ h13 hp₁3 hp₃3 ha₁ ha₃)
          · exact ⟨h3s1, h3p2⟩
        have h2p1 : IsPrimitiveRootMod p₂ (p₁ ^ a₁) ∧
            ZMod.IsSemiPrimitiveRootMod (p₂ : ℤ) (p₃ ^ a₃) := by
          rcases h2_33 hp₁3 hp₃3 with ⟨h2p1, h2s3⟩ | ⟨h2s1, _⟩
          · exact ⟨h2p1, h2s3⟩
          · exact absurd ⟨h1s2, h2s1⟩
              (not_both_isSemiPrimitiveRootMod_of_mod_four_eq_three hp₁ hp₂ h12 hp₁3 hp₂3 ha₁ ha₂)
        exact ⟨p₁, p₃, p₂, a₁, a₃, a₂, hp₁, hp₃, hp₂, h13, h23.symm, h12, hp₁3, hp₃3, hp₂3,
          ha₁, ha₃, ha₂, by rw [hq_eq]; ring, hcop_m13, hcop_m23.symm, hcop_m12,
          h1p3, h3s1.2, h2p1.1, h1s2, h3s1.1, h2p1.2⟩
  · rw [allPrimeComplementsGenerated_def]
    rintro (hI | hII)
    · rcases hI with ⟨p₁, p₂, a₁, a₂, hp₁, hp₂, hp₁2, hp₂2, h12, ha₁, ha₂, hq_eq, hcond⟩
      intro p a d hp ha hcop hd_eq
      have hp_dvd : p ∣ p₁ ^ a₁ * p₂ ^ a₂ := by
        rw [← hq_eq, hd_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) d
      have hp_eq : p = p₁ ∨ p = p₂ := by
        rcases hp.dvd_mul.mp hp_dvd with h1 | h2
        · left; exact (Nat.prime_dvd_prime_iff_eq hp hp₁).mp (hp.dvd_of_dvd_pow h1)
        · right; exact (Nat.prime_dvd_prime_iff_eq hp hp₂).mp (hp.dvd_of_dvd_pow h2)
      have hpa_eq : ∀ r s ar as : ℕ, r.Prime → s.Prime → r ≠ s → 1 ≤ ar → 1 ≤ as →
          d * r ^ a = r ^ ar * s ^ as → d.Coprime r → a = ar ∧ d = s ^ as := by
        intro r s ar as hr hs hrs har has heq hcr
        have ha_eq : a = ar := by
          have hv := congrArg (fun n ↦ n.factorization r) heq
          have hd_ne : d ≠ 0 := fun h0 ↦ by
            rw [h0, zero_mul] at heq
            exact (mul_pos (pow_pos hr.pos ar) (pow_pos hs.pos as)).ne' heq.symm
          rw [Nat.factorization_mul hd_ne (pow_pos hr.pos a).ne',
            Nat.factorization_mul (pow_pos hr.pos ar).ne' (pow_pos hs.pos as).ne',
            Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
            Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
            hr.factorization_self, hs.factorization, Finsupp.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hrs.symm),
            Nat.factorization_eq_zero_of_not_dvd
              (fun h ↦ hr.not_dvd_one (hcr ▸ Nat.dvd_gcd h dvd_rfl))] at hv
          simpa using hv
        subst ha_eq
        have hd_eq' : d = s ^ as := by
          have : d * r ^ a = s ^ as * r ^ a := by rw [heq, mul_comm]
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hr.pos a) this
        exact ⟨rfl, hd_eq'⟩
      rcases hp_eq with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := hpa_eq p p₂ a₁ a₂ hp hp₂ h12 ha₁ ha₂ (hd_eq.symm.trans hq_eq) hcop
        rw [closure_primePow_eq_top_iff hp₂ hp₂2 ha₂ hcop.symm]
        rcases hcond with ⟨_, hp2_3, ⟨h1p, _⟩ | ⟨h1s, _⟩⟩ | ⟨_, h1p, _⟩
        · exact Or.inl h1p
        · exact Or.inr ⟨hp2_3, h1s⟩
        · exact Or.inl h1p
      · obtain ⟨rfl, rfl⟩ := hpa_eq p p₁ a₂ a₁ hp hp₁ h12.symm ha₂ ha₁
          (by rw [← hd_eq, hq_eq, mul_comm]) hcop
        rw [closure_primePow_eq_top_iff hp₁ hp₁2 ha₁ hcop.symm]
        rcases hcond with ⟨hp1_3, _, ⟨_, h2s⟩ | ⟨_, h2p⟩⟩ | ⟨_, _, h2p⟩
        · exact Or.inr ⟨hp1_3, h2s⟩
        · exact Or.inl h2p
        · exact Or.inl h2p
    · rcases hII with ⟨p₁, p₂, p₃, a₁, a₂, a₃, hp₁, hp₂, hp₃, h12, h23, h13,
        hp₁3, hp₂3, hp₃3, ha₁, ha₂, ha₃, hq_eq, hcop_m12, hcop_m23, hcop_m13,
        h1p2, h2p3, h3p1, h1s3, h2s1, h3s2⟩
      intro p a d hp ha hcop hd_eq
      have hp_dvd : p ∣ p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃ := by
        rw [← hq_eq, hd_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) d
      have hp_eq : p = p₁ ∨ p = p₂ ∨ p = p₃ := by
        rcases hp.dvd_mul.mp hp_dvd with h12' | h3
        · rcases hp.dvd_mul.mp h12' with h1 | h2
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp₁).mp (hp.dvd_of_dvd_pow h1))
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp₂).mp (hp.dvd_of_dvd_pow h2)))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hp₃).mp (hp.dvd_of_dvd_pow h3)))
      have hpa_eq : ∀ r s t ar as at_ : ℕ, r.Prime → s.Prime → t.Prime →
          r ≠ s → r ≠ t → 1 ≤ ar → 1 ≤ as → 1 ≤ at_ →
          d * r ^ a = r ^ ar * (s ^ as * t ^ at_) → d.Coprime r →
          a = ar ∧ d = s ^ as * t ^ at_ := by
        intro r s t ar as at_ hr hs ht hrs hrt har has hat heq hcr
        have hd_ne : d ≠ 0 := fun h0 ↦ by
          rw [h0, zero_mul] at heq
          exact (mul_pos (pow_pos hr.pos ar)
            (mul_pos (pow_pos hs.pos as) (pow_pos ht.pos at_))).ne' heq.symm
        have ha_eq : a = ar := by
          have hv := congrArg (fun n ↦ n.factorization r) heq
          rw [Nat.factorization_mul hd_ne (pow_pos hr.pos a).ne',
            Nat.factorization_mul (pow_pos hr.pos ar).ne'
              (mul_pos (pow_pos hs.pos as) (pow_pos ht.pos at_)).ne',
            Nat.factorization_mul (pow_pos hs.pos as).ne' (pow_pos ht.pos at_).ne',
            Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
            Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
            Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
            Finsupp.smul_apply, Finsupp.smul_apply,
            hr.factorization_self, hs.factorization, ht.factorization,
            Finsupp.single_apply, Finsupp.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hrs.symm),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hrt.symm),
            Nat.factorization_eq_zero_of_not_dvd
              (fun h ↦ hr.not_dvd_one (hcr ▸ Nat.dvd_gcd h dvd_rfl))] at hv
          simpa using hv
        subst ha_eq
        have hd_eq' : d = s ^ as * t ^ at_ :=
          Nat.eq_of_mul_eq_mul_right (pow_pos hr.pos a) (by rw [heq, mul_comm])
        exact ⟨rfl, hd_eq'⟩
      rcases hp_eq with rfl | rfl | rfl
      · obtain ⟨rfl, rfl⟩ := hpa_eq p p₂ p₃ a₁ a₂ a₃ hp hp₂ hp₃ h12 h13 ha₁ ha₂ ha₃
          (by rw [← hd_eq, hq_eq, mul_assoc]) hcop
        have hcop23 : (p₂ ^ a₂).Coprime (p₃ ^ a₃) :=
          ((Nat.coprime_primes hp₂ hp₃).mpr h23).pow a₂ a₃
        rw [unitsProdEquiv_closure_top_iff hcop23 hcop.symm]
        exact closure_prod_primePow_of_three_mod_four hp₂ ha₂ hp₂3 hp₃ ha₃ hp₃3 _ _ hcop_m23
          h1p2 h1s3
      · obtain ⟨rfl, rfl⟩ := hpa_eq p p₃ p₁ a₂ a₃ a₁ hp hp₃ hp₁ h23 h12.symm ha₂ ha₃ ha₁
          (by rw [← hd_eq, hq_eq]; ring) hcop
        have hcop31 : (p₃ ^ a₃).Coprime (p₁ ^ a₁) :=
          ((Nat.coprime_primes hp₃ hp₁).mpr h13.symm).pow a₃ a₁
        rw [unitsProdEquiv_closure_top_iff hcop31 hcop.symm]
        exact closure_prod_primePow_of_three_mod_four hp₃ ha₃ hp₃3 hp₁ ha₁ hp₁3 _ _ hcop_m13.symm
          h2p3 h2s1
      · obtain ⟨rfl, rfl⟩ := hpa_eq p p₁ p₂ a₃ a₁ a₂ hp hp₁ hp₂ h13.symm h23.symm ha₃ ha₁ ha₂
          (by rw [← hd_eq, hq_eq]; ring) hcop
        have hcop12 : (p₁ ^ a₁).Coprime (p₂ ^ a₂) :=
          ((Nat.coprime_primes hp₁ hp₂).mpr h12).pow a₁ a₂
        rw [unitsProdEquiv_closure_top_iff hcop12 hcop.symm]
        exact closure_prod_primePow_of_three_mod_four hp₁ ha₁ hp₁3 hp₂ ha₂ hp₂3 _ _ hcop_m12
          h3p1 h3s2

/-- **Repaired Theorem 2.2, Part 2 (`\label{part 5}`, `main.tex:102-110`)**:
for every odd integer $q \ge 3$ with at least two distinct prime divisors, the family
$L_2(q) \cup \{\pi\}$ is linearly independent over $\overline{\mathbb{Q}}$ if and only if
`ChatterjeeDhillonPart2RepairedCond q` holds. -/
theorem theorem_2_2_part2_repaired {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (hcard : 2 ≤ q.primeFactors.card) :
    LinearIndependent (integralClosure ℚ ℂ) (cyclotomicLogFamily2 q) ↔
      ChatterjeeDhillonPart2RepairedCond q :=
  (linearIndependent_cyclotomicLogFamily2_iff_rat q).trans
    ((linearIndependent_rat_cyclotomicLogVal2_iff_allPrimeComplementsGenerated hq hodd).trans
      (allPrimeComplementsGenerated_iff_chatterjeeDhillonPart2RepairedCond hq hodd hcard))

end ClassificationAndMainTheorem

/-! ### 2. Source-Errata Disproofs for Literal Theorem 2.2, Part 2 ($q = 21$ and $q = 1449$) -/

section SourceErrataDisproofs

private lemma orderOf_natCast_eq_of_pow {a n k : ℕ} (hk : 0 < k)
    (hpow : (a : ZMod n) ^ k = 1)
    (hmin : ∀ m : ℕ, m < k → 0 < m → (a : ZMod n) ^ m ≠ 1) :
    orderOf (a : ZMod n) = k :=
  (orderOf_eq_iff hk).mpr ⟨hpow, hmin⟩

private lemma primeFactors_21 : (21 : ℕ).primeFactors = {3, 7} := by
  rw [show (21 : ℕ) = 3 * 7 by rfl, Nat.primeFactors_mul (by omega) (by omega),
    (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 7).primeFactors]
  rfl

private lemma primeFactors_1449 : (1449 : ℕ).primeFactors = {3, 7, 23} := by
  rw [show (1449 : ℕ) = 3 ^ 2 * 7 * 23 by rfl,
    Nat.primeFactors_mul (by omega) (by omega), Nat.primeFactors_mul (by omega) (by omega),
    Nat.primeFactors_pow 3 (by omega),
    (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 7).primeFactors,
    (by decide : Nat.Prime 23).primeFactors]
  rfl

private lemma isPrimitiveRootMod_three_seven : IsPrimitiveRootMod 3 7 := by
  rw [isPrimitiveRootMod_iff]
  refine ⟨by decide, ?_⟩
  rw [show (7 : ℕ).totient = 6 by decide]
  exact orderOf_natCast_eq_of_pow (by omega) (by decide)
    (fun m hm h0 ↦ by interval_cases m <;> decide)

private lemma isSemiPrimitiveRootMod_seven_three : ZMod.IsSemiPrimitiveRootMod (7 : ℤ) 3 := by
  rw [ZMod.isSemiPrimitiveRootMod_iff_orderOf_eq (by omega), Int.cast_ofNat]
  refine ⟨by decide, ?_⟩
  rw [show (3 : ℕ).totient / 2 = 1 by decide]
  exact orderOf_natCast_eq_of_pow (by omega) (by decide) (fun m hm h0 ↦ by omega)

/-- $q = 21 = 3 \cdot 7$ satisfies the repaired Condition `(Ia)` of Theorem 2.2, Part 2. -/
theorem chatterjeeDhillonCondI_Repaired_21 : ChatterjeeDhillonCondI_Repaired 21 := by
  rw [chatterjeeDhillonCondI_Repaired_def]
  refine ⟨3, 7, 1, 1, by decide, by decide, by decide, by decide, by decide, le_refl 1, le_refl 1,
    by decide, Or.inl ⟨by decide, by decide, Or.inl ⟨?_, ?_⟩⟩⟩
  · simpa using isPrimitiveRootMod_three_seven
  · simpa using isSemiPrimitiveRootMod_seven_three

/-- $L_2(21) \cup \{\pi\}$ is linearly independent over $\overline{\mathbb{Q}}$. -/
theorem linearIndependent_cyclotomicLogFamily2_21 :
    LinearIndependent (integralClosure ℚ ℂ) (cyclotomicLogFamily2 21) := by
  have hcard : 2 ≤ (21 : ℕ).primeFactors.card := by rw [primeFactors_21]; decide
  exact (theorem_2_2_part2_repaired (by omega) (by decide) hcard).mpr
    ((chatterjeeDhillonPart2RepairedCond_def 21).mpr (Or.inl chatterjeeDhillonCondI_Repaired_21))

private lemma not_chatterjeeDhillonPart2LiteralCond_21 :
    ¬ ChatterjeeDhillonPart2LiteralCond 21 := by
  rw [chatterjeeDhillonPart2LiteralCond_def, chatterjeeDhillonCondI_Literal_def,
    chatterjeeDhillonCondII_Literal_def]
  rintro (hI | hII)
  · rcases hI with ⟨p₁, p₂, a₁, a₂, hp₁, hp₂, _, _, hne, ha₁, ha₂, hq, hcond⟩
    have hpf1 : p₁ ∈ (21 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp₁,
        hq ▸ dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) _, by omega⟩
    have hpf2 : p₂ ∈ (21 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp₂,
        hq ▸ dvd_mul_of_dvd_right (dvd_pow_self p₂ (by omega)) _, by omega⟩
    rw [primeFactors_21] at hpf1 hpf2
    have h1_cases : p₁ = 3 ∨ p₁ = 7 := by simpa using hpf1
    have h2_cases : p₂ = 3 ∨ p₂ = 7 := by simpa using hpf2
    have hmod3 : p₁ % 4 = 3 ∧ p₂ % 4 = 3 := by
      rcases h1_cases with rfl | rfl <;> rcases h2_cases with rfl | rfl <;> omega
    rcases hcond with ⟨_, _, h1s, h2s⟩ | ⟨hnot, _, _⟩
    · exact not_both_isSemiPrimitiveRootMod_of_mod_four_eq_three hp₁ hp₂ hne
        hmod3.1 hmod3.2 ha₁ ha₂ ⟨h1s, h2s⟩
    · exact hnot hmod3
  · rcases hII with ⟨p₁, p₂, p₃, a₁, a₂, a₃, hp₁, hp₂, hp₃, _, _, _, _, _, _,
      ha₁, ha₂, ha₃, hq, _⟩
    have hp₁3 : 3 ≤ p₁ := by have := hp₁.two_le; omega
    have hp₂3 : 3 ≤ p₂ := by have := hp₂.two_le; omega
    have hp₃3 : 3 ≤ p₃ := by have := hp₃.two_le; omega
    have hge1 : p₁ ≤ p₁ ^ a₁ := le_self_pow₀ hp₁.one_le (by omega)
    have hge2 : p₂ ≤ p₂ ^ a₂ := le_self_pow₀ hp₂.one_le (by omega)
    have hge3 : p₃ ≤ p₃ ^ a₃ := le_self_pow₀ hp₃.one_le (by omega)
    have h27 : 27 ≤ p₁ * p₂ * p₃ := by
      calc 27 = 3 * 3 * 3 := rfl
        _ ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul (Nat.mul_le_mul hp₁3 hp₂3) hp₃3
    have hprod : p₁ * p₂ * p₃ ≤ 21 := by
      calc p₁ * p₂ * p₃ ≤ p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃ :=
            Nat.mul_le_mul (Nat.mul_le_mul hge1 hge2) hge3
        _ = 21 := hq.symm
    omega

/-- **Source-erratum disproof for literal Theorem 2.2, Part 2 (`\label{part 5}`, `main.tex:105`)**:
the literal biconditional fails at $q = 21 = 3 \cdot 7$, where $L_2(21) \cup \{\pi\}$ is
$\overline{\mathbb{Q}}$-linearly independent yet `ChatterjeeDhillonPart2LiteralCond 21` is false. -/
theorem not_theorem_2_2_part2_literal :
    ¬ (∀ q : ℕ, 3 ≤ q → Odd q → 2 ≤ q.primeFactors.card →
      (LinearIndependent (integralClosure ℚ ℂ) (cyclotomicLogFamily2 q) ↔
        ChatterjeeDhillonPart2LiteralCond q)) := by
  intro hall
  have hcard : 2 ≤ (21 : ℕ).primeFactors.card := by rw [primeFactors_21]; decide
  exact not_chatterjeeDhillonPart2LiteralCond_21
    ((hall 21 (by omega) (by decide) hcard).mp linearIndependent_cyclotomicLogFamily2_21)

/-- **Source-erratum witness for literal Condition (II) (`main.tex:107`)**:
$q = 3^2 \cdot 7 \cdot 23 = 1449$ satisfies the literal Condition (II) using pairwise coprimality of
$(p_i - 1)/2 \in \{1, 3, 11\}$ and all six primitive / semi-primitive root conditions (IIa). -/
theorem chatterjeeDhillonCondII_Literal_1449 : ChatterjeeDhillonCondII_Literal 1449 := by
  rw [chatterjeeDhillonCondII_Literal_def]
  refine ⟨3, 7, 23, 2, 1, 1, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by omega, le_refl 1, le_refl 1, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using isPrimitiveRootMod_three_seven
  · rw [pow_one, isPrimitiveRootMod_iff]
    refine ⟨by decide, ?_⟩
    rw [show (23 : ℕ).totient = 22 by decide]
    exact orderOf_natCast_eq_of_pow (by omega) (by decide)
      (fun m hm h0 ↦ by interval_cases m <;> decide)
  · rw [show (3 : ℕ) ^ 2 = 9 by rfl, isPrimitiveRootMod_iff]
    refine ⟨by decide, ?_⟩
    rw [show (9 : ℕ).totient = 6 by decide]
    exact orderOf_natCast_eq_of_pow (by omega) (by decide)
      (fun m hm h0 ↦ by interval_cases m <;> decide)
  · rw [pow_one, ZMod.isSemiPrimitiveRootMod_iff_orderOf_eq (by omega), Int.cast_natCast]
    refine ⟨by decide, ?_⟩
    rw [show (23 : ℕ).totient / 2 = 11 by decide]
    exact orderOf_natCast_eq_of_pow (by omega) (by decide)
      (fun m hm h0 ↦ by interval_cases m <;> decide)
  · rw [show (3 : ℕ) ^ 2 = 9 by rfl, ZMod.isSemiPrimitiveRootMod_iff_orderOf_eq (by omega),
      Int.cast_natCast]
    refine ⟨by decide, ?_⟩
    rw [show (9 : ℕ).totient / 2 = 3 by decide]
    exact orderOf_natCast_eq_of_pow (by omega) (by decide)
      (fun m hm h0 ↦ by interval_cases m <;> decide)
  · rw [pow_one, ZMod.isSemiPrimitiveRootMod_iff_orderOf_eq (by omega), Int.cast_natCast]
    refine ⟨by decide, ?_⟩
    rw [show (7 : ℕ).totient / 2 = 3 by decide]
    exact orderOf_natCast_eq_of_pow (by omega) (by decide)
      (fun m hm h0 ↦ by interval_cases m <;> decide)

/-- **Source-erratum disproof for literal Condition (II) (`main.tex:107`)**:
although $q = 3^2 \cdot 7 \cdot 23 = 1449$ satisfies `ChatterjeeDhillonCondII_Literal 1449`,
$\gcd(\varphi(3^2)/2, \varphi(7)/2) = \gcd(3, 3) = 3 \ne 1$, so $L_2(1449) \cup \{\pi\}$ is
$\overline{\mathbb{Q}}$-linearly dependent. -/
theorem not_linearIndependent_cyclotomicLogFamily2_1449 :
    ¬ LinearIndependent (integralClosure ℚ ℂ) (cyclotomicLogFamily2 1449) := by
  intro hli
  have hcard : 2 ≤ (1449 : ℕ).primeFactors.card := by rw [primeFactors_1449]; decide
  have hrep := (theorem_2_2_part2_repaired (by omega) (by decide) hcard).mp hli
  rw [chatterjeeDhillonPart2RepairedCond_def, chatterjeeDhillonCondI_Repaired_def,
    chatterjeeDhillonCondII_Repaired_def] at hrep
  rcases hrep with hI | hII
  · rcases hI with ⟨p₁, p₂, a₁, a₂, hp₁, hp₂, _, _, _, ha₁, ha₂, hq, _⟩
    have hpf_le : (1449 : ℕ).primeFactors ⊆ {p₁, p₂} := by
      intro p hp
      have hdvd : p ∣ p₁ ^ a₁ * p₂ ^ a₂ := hq ▸ Nat.dvd_of_mem_primeFactors hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      rcases hpr.dvd_mul.mp hdvd with h1 | h2
      · simp [(Nat.prime_dvd_prime_iff_eq hpr hp₁).mp (hpr.dvd_of_dvd_pow h1)]
      · simp [(Nat.prime_dvd_prime_iff_eq hpr hp₂).mp (hpr.dvd_of_dvd_pow h2)]
    have hle := Finset.card_le_card hpf_le
    rw [primeFactors_1449] at hle
    have : ({p₁, p₂} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have : ({3, 7, 23} : Finset ℕ).card = 3 := by decide
    omega
  · rcases hII with ⟨p₁, p₂, p₃, a₁, a₂, a₃, hp₁, hp₂, hp₃, h12, h23, h13, _, _, _,
      ha₁, ha₂, ha₃, hq, hcop12, hcop23, hcop13, _⟩
    have hmem_pf (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hdvd : p ^ a ∣ 1449) :
        p = 3 ∨ p = 7 ∨ p = 23 := by
      have hp_mem : p ∈ (1449 : ℕ).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by omega)).trans hdvd, by omega⟩
      rw [primeFactors_1449] at hp_mem; simpa using hp_mem
    have h1_mem := hmem_pf p₁ a₁ hp₁ ha₁
      (by rw [hq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have h2_mem := hmem_pf p₂ a₂ hp₂ ha₂
      (by rw [hq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have h3_mem := hmem_pf p₃ a₃ hp₃ ha₃ (by rw [hq]; exact dvd_mul_left _ _)
    have hmax_of (r s t ar as at_ : ℕ) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
        (hrs : r ≠ s) (hrt : r ≠ t) (heq : 1449 = r ^ ar * s ^ as * t ^ at_) :
        ar = (1449 : ℕ).factorization r := by
      have hv := congrArg (fun n ↦ n.factorization r) heq
      rw [Nat.factorization_mul (mul_pos (pow_pos hr.pos ar) (pow_pos hs.pos as)).ne'
            (pow_pos ht.pos at_).ne',
          Nat.factorization_mul (pow_pos hr.pos ar).ne' (pow_pos hs.pos as).ne',
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
          hr.factorization_self, hs.factorization, ht.factorization,
          Finsupp.single_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hrs.symm),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hrt.symm)] at hv
      simpa using hv.symm
    have ha1_eq := hmax_of p₁ p₂ p₃ a₁ a₂ a₃ hp₁ hp₂ hp₃ h12 h13 hq
    have ha2_eq := hmax_of p₂ p₁ p₃ a₂ a₁ a₃ hp₂ hp₁ hp₃ h12.symm h23 (by rw [hq]; ring)
    have ha3_eq := hmax_of p₃ p₁ p₂ a₃ a₁ a₂ hp₃ hp₁ hp₂ h13.symm h23.symm (by rw [hq]; ring)
    have hf3 : (1449 : ℕ).factorization 3 = 2 := by
      have h1 : 3 ^ 2 ∣ 1449 := by decide
      have h2 : ¬ 3 ^ 3 ∣ 1449 := by decide
      have hle := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega)).mp h1
      have hlt : ¬ (3 ≤ (1449 : ℕ).factorization 3) := fun h ↦
        h2 (((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega)).mpr h)
      omega
    have hf7 : (1449 : ℕ).factorization 7 = 1 := by
      have h1 : 7 ^ 1 ∣ 1449 := by decide
      have h2 : ¬ 7 ^ 2 ∣ 1449 := by decide
      have hle := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization (by omega)).mp h1
      have hlt : ¬ (2 ≤ (1449 : ℕ).factorization 7) := fun h ↦
        h2 (((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization (by omega)).mpr h)
      omega
    have hnot_cop37 : ¬ ((3 ^ 2).totient / 2).Coprime ((7 ^ 1).totient / 2) := by decide
    rcases h1_mem with rfl | rfl | rfl <;>
      rcases h2_mem with rfl | rfl | rfl <;>
      rcases h3_mem with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl h12
      | exact absurd rfl h23
      | exact absurd rfl h13
      | (rw [ha1_eq, ha2_eq, hf3, hf7] at hcop12; exact hnot_cop37 hcop12)
      | (rw [ha2_eq, ha3_eq, hf3, hf7] at hcop23; exact hnot_cop37 hcop23)
      | (rw [ha1_eq, ha3_eq, hf3, hf7] at hcop13; exact hnot_cop37 hcop13)

/-- Non-vacuity witness for the hypotheses of Theorem 2.2, Part 2: $q = 21$ is an odd integer
$\ge 3$ with at least two distinct prime factors satisfying `ChatterjeeDhillonPart2RepairedCond`. -/
theorem theorem_2_2_part2_hypotheses_nonempty :
    ∃ q : ℕ, 3 ≤ q ∧ Odd q ∧ 2 ≤ q.primeFactors.card ∧ ChatterjeeDhillonPart2RepairedCond q := by
  refine ⟨21, by omega, by decide, ?_,
    (chatterjeeDhillonPart2RepairedCond_def 21).mpr (Or.inl chatterjeeDhillonCondI_Repaired_21)⟩
  rw [primeFactors_21]; decide

end SourceErrataDisproofs

end Papers.arxiv_2304_14141
