module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Tamilvanan, Subramani
   Muthukrishnan, "A new characterization for the Lucas-Carmichael Integers and sums of base-$p$
   digits", arXiv:2311.08012, https://arxiv.org/abs/2311.08012. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sridhar Tamilvanan and Subramani Muthukrishnan,
"A new characterization for the Lucas-Carmichael integers and sums of base-p digits",
arXiv:2311.08012 (v1), https://arxiv.org/abs/2311.08012.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2311_08012/README.md.
-/

public import PaperLib.NumberTheory.CarmichaelNumber.DigitSum
public import PaperLib.NumberTheory.Prime.PrimeTuples.Basic
public import Papers.arxiv_2311_08012.Characterization
public import Papers.arxiv_2311_08012.Structure

import Mathlib.Tactic.Ring

/-!
# Base-(p+2) Digit Sums and Conditional Infinitude Families

This module formalizes the base-`(p + 2)` polynomial expansions, digit-sum corollaries, and
conditional infinitude theorems (assuming `PrimeTuples.PrimeKTuplesConjecture`) from Section 4 of
S. Tamilvanan and S. Muthukrishnan, *A new characterization for the Lucas-Carmichael integers and
sums of base-p digits* (`arXiv:2311.08012v1`). Every theorem in this file is proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Three-factor family `U_3'(m) = (6m - 1)(12m - 1)(18m - 1)` (`lines 326–375`)**:
  - `Papers.arxiv_2311_08012.U3'`, `Papers.arxiv_2311_08012.U3'_def`:
    polynomial `U_3'(m)`.
  - `Papers.arxiv_2311_08012.lemma0_7`:
    base-`(p + 2)`, base-`(q + 2)`, and base-`(r + 2)` expansions of `U_3'(m) + 2`.
  - `Papers.arxiv_2311_08012.cor4_1`:
    exact base-`(x + 2)` digit sums of `U_3'(m) + 2` for `m ≥ 8`.
  - `Papers.arxiv_2311_08012.isAdmissibleLinearTuple_U3'`,
    `Papers.arxiv_2311_08012.primeKTuplesConjecture_implies_infinite_degree_two_three_primes`
    (Theorem 4.1): conditional infinitude of Lucas–Carmichael integers of degree `2` with `3`
    prime factors.
- **Five-factor family `U_5'(m)` (`lines 444–472`)**:
  - `Papers.arxiv_2311_08012.lemma0_8`,
    `Papers.arxiv_2311_08012.cor4_2`:
    base-`(p_i + 2)` polynomial expansions and digit sums of `U_5'(m) + 2` for `1 ≤ m` with
    `156816 ∣ m`.
  - `Papers.arxiv_2311_08012.isAdmissibleLinearTuple_U5'_dilated`,
    `Papers.arxiv_2311_08012.primeKTuplesConjecture_implies_infinite_degree_four_five_primes`
    (Theorem 4.4): conditional infinitude of Lucas–Carmichael integers of degree `4` with `5`
    prime factors.
- **Seven-factor family `U_7'(m)` (`lines 481–526`)**:
  - `Papers.arxiv_2311_08012.lemma0_9`,
    `Papers.arxiv_2311_08012.lemma0_9_q_coeff_counterexample`,
    `Papers.arxiv_2311_08012.cor4_3`:
    repaired base-`(p_i + 2)` polynomial expansions (correcting `- 1644` to `- 1633` on
    `(q + 2) ^ 6` at `line 489`) and digit sums of `U_7'(m) + 2` for `1 ≤ m` with `373248 ∣ m`.
  - `Papers.arxiv_2311_08012.isAdmissibleLinearTuple_U7'_dilated`,
    `Papers.arxiv_2311_08012.primeKTuplesConjecture_implies_infinite_degree_four_seven_primes`
    (Theorem 4.5): conditional infinitude of Lucas–Carmichael integers of degree `4` with `7`
    prime factors.
-/

public section

open PaperLib

namespace Papers.arxiv_2311_08012

/-! ### Private Helpers -/

private lemma digitSum_of_vec {b n k : ℕ} (hb : 2 ≤ b) (c : Fin k → ℤ)
    (hc : ∀ i, 0 ≤ c i ∧ c i < (b : ℤ))
    (hn : (n : ℤ) = ∑ i : Fin k, c i * (b : ℤ) ^ (i : ℕ)) :
    (Nat.digitSum b n : ℤ) = ∑ i : Fin k, c i :=
  Nat.digitSum_of_int_poly_sum hb c hn hc

private lemma squarefree_fin_prod' {k : ℕ} (f : Fin k → ℕ) (hp : ∀ i, (f i).Prime)
    (hinj : Function.Injective f) : Squarefree (∏ i : Fin k, f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Nat.squarefree_mul_iff]
    refine ⟨?_, (hp 0).squarefree,
      ih (fun i ↦ f i.succ) (fun i ↦ hp i.succ) (hinj.comp (Fin.succ_injective k))⟩
    refine Nat.Coprime.prod_right fun i _ ↦ ?_
    exact (Nat.coprime_primes (hp 0) (hp i.succ)).mpr
      (fun h ↦ Fin.succ_ne_zero i (hinj h).symm)

private lemma primeFactors_fin_prod {k : ℕ} (f : Fin k → ℕ) (hp : ∀ i, (f i).Prime)
    (hinj : Function.Injective f) :
    (∏ i : Fin k, f i).primeFactors = Finset.univ.image f ∧
      (∏ i : Fin k, f i).primeFactors.card = k := by
  have hprod_img : ∏ i : Fin k, f i = ∏ p ∈ Finset.univ.image f, p :=
    (Finset.prod_image (g := f) (f := id) (fun i _ j _ hij ↦ hinj hij)).symm
  have hpf : (∏ i : Fin k, f i).primeFactors = Finset.univ.image f := by
    rw [hprod_img, Nat.primeFactors_prod (fun p hp' ↦ by
      rcases Finset.mem_image.mp hp' with ⟨i, -, rfl⟩
      exact hp i)]
  exact ⟨hpf, by
    rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩

/-! ### 1. Three-Factor Family `U_3'(m)` and Theorem 4.1 -/

/-- The three-factor Chernick-type polynomial
`U_3'(m) = (6 * m - 1) * (12 * m - 1) * (18 * m - 1)` from Lemma 4.3 (`line 328`). -/
@[expose]
def U3' (m : ℕ) : ℕ :=
  (6 * m - 1) * (12 * m - 1) * (18 * m - 1)

/-- Definitional unfolding of `U3'`. -/
lemma U3'_def (m : ℕ) :
    U3' m = (6 * m - 1) * (12 * m - 1) * (18 * m - 1) :=
  rfl

/-- **Lemma 4.3 (`\label{lemma0.7}`, `lines 326–355`)**: for every positive integer `m`, with
`p = 6 * m - 1`, `q = 12 * m - 1`, `r = 18 * m - 1`, and `n = U3' m`, `n + 2` satisfies the
base-`(p + 2)`, base-`(q + 2)`, and base-`(r + 2)` polynomial expansions of the paper. -/
theorem lemma0_7 {m : ℕ} (hm : 1 ≤ m) :
    let p := 6 * m - 1
    let q := 12 * m - 1
    let r := 18 * m - 1
    let n := U3' m
    ((n + 2 : ℤ) =
        5 * (p + 2 : ℤ) ^ 3 + ((p : ℤ) - 27) * (p + 2 : ℤ) ^ 2 +
          45 * (p + 2 : ℤ) + ((p : ℤ) - 20)) ∧
    ((n + 2 : ℤ) =
        (9 * (m : ℤ) - 5) * (q + 2 : ℤ) ^ 2 + (9 * (m : ℤ) + 11) * (q + 2 : ℤ) +
          (6 * (m : ℤ) - 5)) ∧
    ((n + 2 : ℤ) =
        (4 * (m : ℤ) - 2) * (r + 2 : ℤ) ^ 2 + (6 * (m : ℤ) + 5) * (r + 2 : ℤ) +
          (8 * (m : ℤ) - 2)) := by
  dsimp only
  rw [U3'_def]
  have hp_le : 1 ≤ 6 * m := by omega
  have hq_le : 1 ≤ 12 * m := by omega
  have hr_le : 1 ≤ 18 * m := by omega
  zify [hp_le, hq_le, hr_le]
  refine ⟨by ring, by ring, by ring⟩

/-- **Corollary 4.1 (`\label{cor4.1}`, `lines 357–370`)**: for every `m ≥ 8`, with
`p = 6 * m - 1`, `q = 12 * m - 1`, `r = 18 * m - 1`, and `n = U3' m`,
`Nat.digitSum (p + 2) (n + 2) = 2 * p + 3`, `Nat.digitSum (q + 2) (n + 2) = 2 * q + 3`, and
`Nat.digitSum (r + 2) (n + 2) = r + 2`. -/
theorem cor4_1 {m : ℕ} (hm : 8 ≤ m) :
    let p := 6 * m - 1
    let q := 12 * m - 1
    let r := 18 * m - 1
    let n := U3' m
    Nat.digitSum (p + 2) (n + 2) = 2 * p + 3 ∧
      Nat.digitSum (q + 2) (n + 2) = 2 * q + 3 ∧
      Nat.digitSum (r + 2) (n + 2) = r + 2 := by
  obtain ⟨hp_id, hq_id, hr_id⟩ := lemma0_7 (by omega : 1 ≤ m)
  set p := 6 * m - 1
  set q := 12 * m - 1
  set r := 18 * m - 1
  set n := U3' m
  have hp_ge : 47 ≤ p := by omega
  have hq_ge : 95 ≤ q := by omega
  have hr_ge : 143 ≤ r := by omega
  have hds_p : Nat.digitSum (p + 2) (n + 2) = 2 * p + 3 := by
    let c : Fin 4 → ℤ := ![(p : ℤ) - 20, 45, (p : ℤ) - 27, 5]
    have hZ := digitSum_of_vec (b := p + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by simp [c, Fin.sum_univ_succ]; linear_combination hp_id)
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  have hds_q : Nat.digitSum (q + 2) (n + 2) = 2 * q + 3 := by
    let c : Fin 3 → ℤ := ![6 * (m : ℤ) - 5, 9 * (m : ℤ) + 11, 9 * (m : ℤ) - 5]
    have hZ := digitSum_of_vec (b := q + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by simp [c, Fin.sum_univ_succ]; linear_combination hq_id)
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  have hds_r : Nat.digitSum (r + 2) (n + 2) = r + 2 := by
    let c : Fin 3 → ℤ := ![8 * (m : ℤ) - 2, 6 * (m : ℤ) + 5, 4 * (m : ℤ) - 2]
    have hZ := digitSum_of_vec (b := r + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by simp [c, Fin.sum_univ_succ]; linear_combination hr_id)
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  exact ⟨hds_p, hds_q, hds_r⟩

/-- The linear triple `(6 * m - 1, 12 * m - 1, 18 * m - 1)` is admissible in the sense of the
prime `k`-tuples conjecture. -/
theorem isAdmissibleLinearTuple_U3' :
    PrimeTuples.IsAdmissibleLinearTuple ![6, 12, 18] ![-1, -1, -1] := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · refine PrimeTuples.hasNoFixedPrimeDivisor_linearTuplePoly_of_coprime_const
      ![6, 12, 18] ![-1, -1, -1] fun p hp hdvd ↦ ?_
    simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ] at hdvd
    have h1 : (p : ℤ) ∣ 1 := dvd_trans hdvd ⟨-1, by ring⟩
    exact absurd (Int.natCast_dvd.mp h1) hp.not_dvd_one

/-- **Theorem 4.1 (`lines 372–375`)**: assuming `PrimeTuples.PrimeKTuplesConjecture`, there are
infinitely many Lucas–Carmichael integers of degree `2` with exactly three prime factors. -/
theorem primeKTuplesConjecture_implies_infinite_degree_two_three_primes
    (hPKT : PrimeTuples.PrimeKTuplesConjecture) :
    {n : ℕ | IsLucasCarmichael n ∧ lucasCarmichaelDegree n = 2 ∧
      n.primeFactors.card = 3}.Infinite := by
  have hinf := hPKT.infinite_of_isAdmissibleLinearTuple isAdmissibleLinearTuple_U3'
  have hinf8 := hinf.sdiff (Set.finite_lt_nat 8)
  have himg := hinf8.image (f := U3') fun m₁ hm₁ m₂ hm₂ heq ↦ by
    have hm₁8 : 8 ≤ m₁ := not_lt.mp hm₁.2
    have hm₂8 : 8 ≤ m₂ := not_lt.mp hm₂.2
    rw [U3'_def, U3'_def] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 6 * m₁ - 1 < 6 * m₂ - 1 := by omega
      have h2 : 12 * m₁ - 1 < 12 * m₂ - 1 := by omega
      have h3 : 18 * m₁ - 1 < 18 * m₂ - 1 := by omega
      have hprod_lt : (6 * m₁ - 1) * (12 * m₁ - 1) * (18 * m₁ - 1) <
          (6 * m₂ - 1) * (12 * m₂ - 1) * (18 * m₂ - 1) := by gcongr
      omega
    · have h1 : 6 * m₂ - 1 < 6 * m₁ - 1 := by omega
      have h2 : 12 * m₂ - 1 < 12 * m₁ - 1 := by omega
      have h3 : 18 * m₂ - 1 < 18 * m₁ - 1 := by omega
      have hprod_lt : (6 * m₂ - 1) * (12 * m₂ - 1) * (18 * m₂ - 1) <
          (6 * m₁ - 1) * (12 * m₁ - 1) * (18 * m₁ - 1) := by gcongr
      omega
  refine himg.mono ?_
  rintro n ⟨m, ⟨⟨_, hm_prime⟩, hm_not_lt⟩, rfl⟩
  have hm8 : 8 ≤ m := not_lt.mp hm_not_lt
  let f : Fin 3 → ℕ := fun i ↦ ![6, 12, 18] i * m - 1
  have hf_prime : ∀ i : Fin 3, (f i).Prime := by
    intro i
    have hi := ((PrimeTuples.pos_and_prime_iff_pos_and_natAbs_prime _).mp (hm_prime i)).2
    convert hi using 2
    fin_cases i <;> dsimp [f] <;> omega
  have hf_lt : ∀ i j : Fin 3, i < j → f i < f j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [f] <;> omega
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hf_lt i j hlt).ne
    · rfl
    · exact absurd hij.symm (hf_lt j i hgt).ne
  have hU_eq : U3' m = ∏ i : Fin 3, f i := by
    rw [U3'_def, Fin.prod_univ_three]
    dsimp [f]
  have hsf : Squarefree (U3' m) := hU_eq ▸ squarefree_fin_prod' f hf_prime hf_inj
  obtain ⟨hpf, hcard⟩ := primeFactors_fin_prod f hf_prime hf_inj
  rw [← hU_eq] at hpf hcard
  have hU_gt1 : 1 < U3' m := by
    rw [hU_eq, Fin.prod_univ_three]
    have h0 := (hf_prime 0).two_le
    have h1 := (hf_prime 1).two_le
    have h2 := (hf_prime 2).two_le
    calc
      1 < 2 * 2 * 2 := by norm_num
      _ ≤ f 0 * f 1 * f 2 := by gcongr
  have hnot_prime : ¬ (U3' m).Prime := fun hpU ↦ by
    have h1 : (U3' m).primeFactors.card = 1 := by rw [hpU.primeFactors, Finset.card_singleton]
    omega
  have h_alg : ((U3' m + 1 : ℕ) : ℤ) =
      (36 * (m : ℤ)) * (36 * (m : ℤ) ^ 2 - 11 * (m : ℤ) + 1) := by
    rw [U3'_def]
    zify [show 1 ≤ 6 * m by omega, show 1 ≤ 12 * m by omega, show 1 ≤ 18 * m by omega]
    ring
  have hlc : IsLucasCarmichael (U3' m) := by
    refine ⟨hU_gt1, hnot_prime, hsf, fun d hd hdd ↦ ?_⟩
    have hd_mem : d ∈ (U3' m).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hd, hdd, by omega⟩
    rw [hpf, Finset.mem_image] at hd_mem
    obtain ⟨i, -, rfl⟩ := hd_mem
    rw [← Int.natCast_dvd_natCast, h_alg]
    fin_cases i
    · have hf0 : ((f ⟨0, by decide⟩ + 1 : ℕ) : ℤ) = 6 * (m : ℤ) := by dsimp [f]; omega
      rw [hf0]
      exact ⟨6 * (36 * (m : ℤ) ^ 2 - 11 * (m : ℤ) + 1), by ring⟩
    · have hf1 : ((f ⟨1, by decide⟩ + 1 : ℕ) : ℤ) = 12 * (m : ℤ) := by dsimp [f]; omega
      rw [hf1]
      exact ⟨3 * (36 * (m : ℤ) ^ 2 - 11 * (m : ℤ) + 1), by ring⟩
    · have hf2 : ((f ⟨2, by decide⟩ + 1 : ℕ) : ℤ) = 18 * (m : ℤ) := by dsimp [f]; omega
      rw [hf2]
      exact ⟨2 * (36 * (m : ℤ) ^ 2 - 11 * (m : ℤ) + 1), by ring⟩
  obtain ⟨hds_p, hds_q, hds_r⟩ := cor4_1 hm8
  have hdeg : lucasCarmichaelDegree (U3' m) = 2 := by
    rw [lucasCarmichaelDegree_def, hpf, Finset.sup_image]
    have hval : ∀ i : Fin 3, (Nat.digitSum (f i + 2) (U3' m + 2) - 1) / (f i + 1) ≤ 2 := by
      intro i
      fin_cases i
      · dsimp [f]
        rw [hds_p, show 2 * (6 * m - 1) + 3 - 1 = (6 * m - 1 + 1) * 2 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
      · dsimp [f]
        rw [hds_q, show 2 * (12 * m - 1) + 3 - 1 = (12 * m - 1 + 1) * 2 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
      · dsimp [f]
        rw [hds_r, show 18 * m - 1 + 2 - 1 = 18 * m - 1 + 1 by omega, Nat.div_self (by omega)]
        omega
    apply le_antisymm (Finset.sup_le fun i _ ↦ hval i)
    have hq0 : (Nat.digitSum (f 0 + 2) (U3' m + 2) - 1) / (f 0 + 1) = 2 := by
      dsimp [f]
      rw [hds_p, show 2 * (6 * m - 1) + 3 - 1 = (6 * m - 1 + 1) * 2 by omega,
        Nat.mul_div_cancel_left _ (by omega)]
    calc
      2 = (Nat.digitSum (f 0 + 2) (U3' m + 2) - 1) / (f 0 + 1) := hq0.symm
      _ ≤ Finset.univ.sup (fun i : Fin 3 ↦
            (Nat.digitSum (f i + 2) (U3' m + 2) - 1) / (f i + 1)) :=
        Finset.le_sup
          (f := fun i : Fin 3 ↦ (Nat.digitSum (f i + 2) (U3' m + 2) - 1) / (f i + 1))
          (Finset.mem_univ (0 : Fin 3))
  exact ⟨hlc, hdeg, hcard⟩

/-! ### 2. Five-Factor Family `U_5'(m)` and Theorem 4.4 -/

/-- **Lemma 4.4 (`\label{lemma0.8}`, `lines 444–463`)**: for every `m : ℕ`, with
`p = 1188 * m + 5`, `q = 1584 * m + 7`, `r = 3564 * m + 17`, `s = 4752 * m + 23`,
`t = 8712 * m + 43`, and `n = U5' m`, `n + 2` satisfies the five base-`(x + 2)` polynomial
expansions of the paper over `ℚ`. -/
theorem lemma0_8 (m : ℕ) :
    let p := 1188 * m + 5
    let q := 1584 * m + 7
    let r := 3564 * m + 17
    let s := 4752 * m + 23
    let t := 8712 * m + 43
    let n := U5' m
    ((n + 2 : ℚ) =
        117 * (p + 2 : ℚ) ^ 5 + (396 * (m : ℚ) - 875) * (p + 2 : ℚ) ^ 4 +
          (1056 * (m : ℚ) + 2593) * (p + 2 : ℚ) ^ 3 + (660 * (m : ℚ) - 3771) * (p + 2 : ℚ) ^ 2 +
          (132 * (m : ℚ) + 2724) * (p + 2 : ℚ) + (132 * (m : ℚ) - 775)) ∧
    ((n + 2 : ℚ) =
        27 * (q + 2 : ℚ) ^ 5 + ((2117016 / 1584 : ℚ) * (m : ℚ) - 224) * (q + 2 : ℚ) ^ 4 +
          ((1724976 / 1584 : ℚ) * (m : ℚ) + 758) * (q + 2 : ℚ) ^ 3 +
          ((2273832 / 1584 : ℚ) * (m : ℚ) - 1199) * (q + 2 : ℚ) ^ 2 +
          (1287 * (m : ℚ) + 958) * (q + 2 : ℚ) + (1188 * (m : ℚ) - 287)) ∧
    ((n + 2 : ℚ) =
        ((6133248 / 3564 : ℚ) * (m : ℚ) + 3) * (r + 2 : ℚ) ^ 4 +
          ((2317392 / 3564 : ℚ) * (m : ℚ) + 32) * (r + 2 : ℚ) ^ 3 +
          ((574992 / 3564 : ℚ) * (m : ℚ) - 65) * (r + 2 : ℚ) ^ 2 +
          ((4373424 / 3564 : ℚ) * (m : ℚ) + 78) * (r + 2 : ℚ) +
          ((12005136 / 3564 : ℚ) * (m : ℚ) - 11)) ∧
    ((n + 2 : ℚ) =
        ((2587464 / 4752 : ℚ) * (m : ℚ) + 1) * (s + 2 : ℚ) ^ 4 +
          ((3606768 / 4752 : ℚ) * (m : ℚ) + 13) * (s + 2 : ℚ) ^ 3 +
          ((14662296 / 4752 : ℚ) * (m : ℚ) - 10) * (s + 2 : ℚ) ^ 2 +
          (1023 * (m : ℚ) + 38) * (s + 2 : ℚ) + (4092 * (m : ℚ) + 7)) ∧
    ((n + 2 : ℚ) =
        ((419904 / 8712 : ℚ) * (m : ℚ)) * (t + 2 : ℚ) ^ 4 +
          ((9191232 / 8712 : ℚ) * (m : ℚ) + 6) * (t + 2 : ℚ) ^ 3 +
          ((41885424 / 8712 : ℚ) * (m : ℚ) + 20) * (t + 2 : ℚ) ^ 2 +
          ((31403376 / 8712 : ℚ) * (m : ℚ) + 26) * (t + 2 : ℚ) +
          ((68897952 / 8712 : ℚ) * (m : ℚ) + 37)) := by
  dsimp only
  rw [U5'_def]
  push_cast
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **Corollary 4.2 (`\label{cor4.2}`, `lines 465–467`)**: for every positive integer `m` with
`156816 ∣ m`, with `p = 1188 * m + 5`, `q = 1584 * m + 7`, `r = 3564 * m + 17`,
`s = 4752 * m + 23`, `t = 8712 * m + 43`, and `n = U5' m`,
`Nat.digitSum (p + 2) (n + 2) = 2 * p + 3`, `Nat.digitSum (q + 2) (n + 2) = 4 * q + 5`,
`Nat.digitSum (r + 2) (n + 2) = 2 * r + 3`, `Nat.digitSum (s + 2) (n + 2) = 2 * s + 3`, and
`Nat.digitSum (t + 2) (n + 2) = 2 * t + 3`. -/
theorem cor4_2 {m : ℕ} (hm_pos : 1 ≤ m) (hdvd : 156816 ∣ m) :
    let p := 1188 * m + 5
    let q := 1584 * m + 7
    let r := 3564 * m + 17
    let s := 4752 * m + 23
    let t := 8712 * m + 43
    let n := U5' m
    Nat.digitSum (p + 2) (n + 2) = 2 * p + 3 ∧
      Nat.digitSum (q + 2) (n + 2) = 4 * q + 5 ∧
      Nat.digitSum (r + 2) (n + 2) = 2 * r + 3 ∧
      Nat.digitSum (s + 2) (n + 2) = 2 * s + 3 ∧
      Nat.digitSum (t + 2) (n + 2) = 2 * t + 3 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨hp_id, hq_id, hr_id, hs_id, ht_id⟩ := lemma0_8 (156816 * k)
  set p := 1188 * (156816 * k) + 5
  set q := 1584 * (156816 * k) + 7
  set r := 3564 * (156816 * k) + 17
  set s := 4752 * (156816 * k) + 23
  set t := 8712 * (156816 * k) + 43
  set n := U5' (156816 * k)
  have hds_p : Nat.digitSum (p + 2) (n + 2) = 2 * p + 3 := by
    let c : Fin 6 → ℤ :=
      ![132 * (156816 * (k : ℤ)) - 775, 132 * (156816 * (k : ℤ)) + 2724,
        660 * (156816 * (k : ℤ)) - 3771, 1056 * (156816 * (k : ℤ)) + 2593,
        396 * (156816 * (k : ℤ)) - 875, 117]
    have hZ := digitSum_of_vec (b := p + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by
        exact_mod_cast (show (n + 2 : ℚ) = ∑ i : Fin 6, (c i : ℚ) * (p + 2 : ℚ) ^ (i : ℕ) by
          simp [c, Fin.sum_univ_succ]
          simp only [Nat.cast_mul, Nat.cast_ofNat] at hp_id ⊢
          linear_combination hp_id))
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  have hds_q : Nat.digitSum (q + 2) (n + 2) = 4 * q + 5 := by
    let c : Fin 6 → ℤ :=
      ![1188 * (156816 * (k : ℤ)) - 287, 1287 * (156816 * (k : ℤ)) + 958,
        225109368 * (k : ℤ) - 1199, 170772624 * (k : ℤ) + 758,
        209584584 * (k : ℤ) - 224, 27]
    have hZ := digitSum_of_vec (b := q + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by
        exact_mod_cast (show (n + 2 : ℚ) = ∑ i : Fin 6, (c i : ℚ) * (q + 2 : ℚ) ^ (i : ℕ) by
          simp [c, Fin.sum_univ_succ]
          simp only [Nat.cast_mul, Nat.cast_ofNat] at hq_id ⊢
          linear_combination hq_id))
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  have hds_r : Nat.digitSum (r + 2) (n + 2) = 2 * r + 3 := by
    let c : Fin 5 → ℤ :=
      ![528225984 * (k : ℤ) - 11, 192430656 * (k : ℤ) + 78,
        25299648 * (k : ℤ) - 65, 101965248 * (k : ℤ) + 32,
        269862912 * (k : ℤ) + 3]
    have hZ := digitSum_of_vec (b := r + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by
        exact_mod_cast (show (n + 2 : ℚ) = ∑ i : Fin 5, (c i : ℚ) * (r + 2 : ℚ) ^ (i : ℕ) by
          simp [c, Fin.sum_univ_succ]
          simp only [Nat.cast_mul, Nat.cast_ofNat] at hr_id ⊢
          linear_combination hr_id))
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  have hds_s : Nat.digitSum (s + 2) (n + 2) = 2 * s + 3 := by
    let c : Fin 5 → ℤ :=
      ![4092 * (156816 * (k : ℤ)) + 7, 1023 * (156816 * (k : ℤ)) + 38,
        483855768 * (k : ℤ) - 10, 119023344 * (k : ℤ) + 13,
        85386312 * (k : ℤ) + 1]
    have hZ := digitSum_of_vec (b := s + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by
        exact_mod_cast (show (n + 2 : ℚ) = ∑ i : Fin 5, (c i : ℚ) * (s + 2 : ℚ) ^ (i : ℕ) by
          simp [c, Fin.sum_univ_succ]
          simp only [Nat.cast_mul, Nat.cast_ofNat] at hs_id ⊢
          linear_combination hs_id))
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  have hds_t : Nat.digitSum (t + 2) (n + 2) = 2 * t + 3 := by
    let c : Fin 5 → ℤ :=
      ![1240163136 * (k : ℤ) + 37, 565260768 * (k : ℤ) + 26,
        753937632 * (k : ℤ) + 20, 165442176 * (k : ℤ) + 6,
        7558272 * (k : ℤ)]
    have hZ := digitSum_of_vec (b := t + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by
        exact_mod_cast (show (n + 2 : ℚ) = ∑ i : Fin 5, (c i : ℚ) * (t + 2 : ℚ) ^ (i : ℕ) by
          simp [c, Fin.sum_univ_succ]
          simp only [Nat.cast_mul, Nat.cast_ofNat] at ht_id ⊢
          linear_combination ht_id))
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  exact ⟨hds_p, hds_q, hds_r, hds_s, hds_t⟩

/-- The `156816`-dilated five-form tuple `(156816 * a_i * k + b_i)` corresponding to `U_5'(m)`
with `156816 ∣ m` is admissible. -/
theorem isAdmissibleLinearTuple_U5'_dilated :
    PrimeTuples.IsAdmissibleLinearTuple
      (fun i : Fin 5 ↦ 156816 * ![1188, 1584, 3564, 4752, 8712] i) ![5, 7, 17, 23, 43] := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · refine PrimeTuples.hasNoFixedPrimeDivisor_linearTuplePoly_of_coprime_const
      _ ![5, 7, 17, 23, 43] fun p hp hdvd ↦ ?_
    simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ] at hdvd
    have hp_nat : p ∣ 5 * (7 * (17 * (23 * 43))) := by
      have h : ((p : ℕ) : ℤ) ∣ ((5 * (7 * (17 * (23 * 43))) : ℕ) : ℤ) := by
        simpa [mul_assoc] using hdvd
      exact Int.natCast_dvd_natCast.mp h
    rcases hp.dvd_mul.mp hp_nat with h5 | hrest
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
      refine ⟨3, by norm_num, ?_⟩
      simp [Fin.prod_univ_five]
    · rcases hp.dvd_mul.mp hrest with h7 | hrest
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7
        refine ⟨4, by norm_num, ?_⟩
        simp [Fin.prod_univ_five]
      · rcases hp.dvd_mul.mp hrest with h17 | hrest
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h17
          refine ⟨1, by norm_num, ?_⟩
          simp [Fin.prod_univ_five]
        · rcases hp.dvd_mul.mp hrest with h23 | h43
          · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23)).mp h23
            refine ⟨1, by norm_num, ?_⟩
            simp [Fin.prod_univ_five]
          · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp h43
            refine ⟨1, by norm_num, ?_⟩
            simp [Fin.prod_univ_five]

/-- **Theorem 4.4 (`lines 469–472`)**: assuming `PrimeTuples.PrimeKTuplesConjecture`, there are
infinitely many Lucas–Carmichael integers of degree `4` with exactly five prime factors. -/
theorem primeKTuplesConjecture_implies_infinite_degree_four_five_primes
    (hPKT : PrimeTuples.PrimeKTuplesConjecture) :
    {n : ℕ | IsLucasCarmichael n ∧ lucasCarmichaelDegree n = 4 ∧
      n.primeFactors.card = 5}.Infinite := by
  have hinf := hPKT.infinite_dvd_of_isAdmissibleLinearTuple (by norm_num : 0 < 156816)
    isAdmissibleLinearTuple_U5'_dilated
  have himg := hinf.image (f := U5') fun m₁ _ m₂ _ heq ↦ by
    rw [U5'_def, U5'_def] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1188 * m₁ + 5 < 1188 * m₂ + 5 := by omega
      have h2 : 1584 * m₁ + 7 < 1584 * m₂ + 7 := by omega
      have h3 : 3564 * m₁ + 17 < 3564 * m₂ + 17 := by omega
      have h4 : 4752 * m₁ + 23 < 4752 * m₂ + 23 := by omega
      have h5 : 8712 * m₁ + 43 < 8712 * m₂ + 43 := by omega
      have hprod_lt : (1188 * m₁ + 5) * (1584 * m₁ + 7) * (3564 * m₁ + 17) *
          (4752 * m₁ + 23) * (8712 * m₁ + 43) <
          (1188 * m₂ + 5) * (1584 * m₂ + 7) * (3564 * m₂ + 17) *
          (4752 * m₂ + 23) * (8712 * m₂ + 43) := by gcongr
      omega
    · have h1 : 1188 * m₂ + 5 < 1188 * m₁ + 5 := by omega
      have h2 : 1584 * m₂ + 7 < 1584 * m₁ + 7 := by omega
      have h3 : 3564 * m₂ + 17 < 3564 * m₁ + 17 := by omega
      have h4 : 4752 * m₂ + 23 < 4752 * m₁ + 23 := by omega
      have h5 : 8712 * m₂ + 43 < 8712 * m₁ + 43 := by omega
      have hprod_lt : (1188 * m₂ + 5) * (1584 * m₂ + 7) * (3564 * m₂ + 17) *
          (4752 * m₂ + 23) * (8712 * m₂ + 43) <
          (1188 * m₁ + 5) * (1584 * m₁ + 7) * (3564 * m₁ + 17) *
          (4752 * m₁ + 23) * (8712 * m₁ + 43) := by gcongr
      omega
  refine himg.mono ?_
  rintro n ⟨m, ⟨hm1, hdvd, hm_prime⟩, rfl⟩
  let f : Fin 5 → ℕ := fun i ↦ ![1188, 1584, 3564, 4752, 8712] i * m + ![5, 7, 17, 23, 43] i
  have hf_prime : ∀ i : Fin 5, (f i).Prime := by
    intro i
    have hi := ((PrimeTuples.pos_and_prime_iff_pos_and_natAbs_prime _).mp (hm_prime i)).2
    convert hi using 2
    fin_cases i <;> dsimp [f] <;> omega
  have hf_lt : ∀ i j : Fin 5, i < j → f i < f j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [f] <;> omega
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hf_lt i j hlt).ne
    · rfl
    · exact absurd hij.symm (hf_lt j i hgt).ne
  have hU_eq : U5' m = ∏ i : Fin 5, f i := by
    rw [U5'_def, Fin.prod_univ_five]
    dsimp [f]
  have hsf : Squarefree (U5' m) := hU_eq ▸ squarefree_fin_prod' f hf_prime hf_inj
  obtain ⟨hpf, hcard⟩ := primeFactors_fin_prod f hf_prime hf_inj
  rw [← hU_eq] at hpf hcard
  have hU_gt1 : 1 < U5' m := by
    rw [hU_eq, Fin.prod_univ_five]
    have h0 := (hf_prime 0).two_le
    have h1 := (hf_prime 1).two_le
    have h2 := (hf_prime 2).two_le
    have h3 := (hf_prime 3).two_le
    have h4 := (hf_prime 4).two_le
    calc
      1 < 2 * 2 * 2 * 2 * 2 := by norm_num
      _ ≤ f 0 * f 1 * f 2 * f 3 * f 4 := by gcongr
  have hnot_prime : ¬ (U5' m).Prime := fun hpU ↦ by
    have h1 : (U5' m).primeFactors.card = 1 := by rw [hpU.primeFactors, Finset.card_singleton]
    omega
  obtain ⟨hm0, hm1', hm2, hm3, hm4⟩ := U5'_modEq m
  have hlc : IsLucasCarmichael (U5' m) := by
    refine ⟨hU_gt1, hnot_prime, hsf, fun q hq hqd ↦ ?_⟩
    have hq_mem : q ∈ (U5' m).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩
    rw [hpf, Finset.mem_image] at hq_mem
    obtain ⟨i, -, rfl⟩ := hq_mem
    fin_cases i
    · simpa [f] using hm0
    · simpa [f] using hm1'
    · simpa [f] using hm2
    · simpa [f] using hm3
    · simpa [f] using hm4
  obtain ⟨hds_p, hds_q, hds_r, hds_s, hds_t⟩ := cor4_2 hm1 hdvd
  have hdeg : lucasCarmichaelDegree (U5' m) = 4 := by
    rw [lucasCarmichaelDegree_def, hpf, Finset.sup_image]
    have hval : ∀ i : Fin 5, (Nat.digitSum (f i + 2) (U5' m + 2) - 1) / (f i + 1) ≤ 4 := by
      intro i
      fin_cases i
      · dsimp [f]
        rw [hds_p, show 2 * (1188 * m + 5) + 3 - 1 = (1188 * m + 5 + 1) * 2 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
        omega
      · dsimp [f]
        rw [hds_q, show 4 * (1584 * m + 7) + 5 - 1 = (1584 * m + 7 + 1) * 4 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
      · dsimp [f]
        rw [hds_r, show 2 * (3564 * m + 17) + 3 - 1 = (3564 * m + 17 + 1) * 2 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
        omega
      · dsimp [f]
        rw [hds_s, show 2 * (4752 * m + 23) + 3 - 1 = (4752 * m + 23 + 1) * 2 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
        omega
      · dsimp [f]
        rw [hds_t, show 2 * (8712 * m + 43) + 3 - 1 = (8712 * m + 43 + 1) * 2 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
        omega
    apply le_antisymm (Finset.sup_le fun i _ ↦ hval i)
    have hq1 : (Nat.digitSum (f 1 + 2) (U5' m + 2) - 1) / (f 1 + 1) = 4 := by
      dsimp [f]
      rw [hds_q, show 4 * (1584 * m + 7) + 5 - 1 = (1584 * m + 7 + 1) * 4 by omega,
        Nat.mul_div_cancel_left _ (by omega)]
    calc
      4 = (Nat.digitSum (f 1 + 2) (U5' m + 2) - 1) / (f 1 + 1) := hq1.symm
      _ ≤ Finset.univ.sup (fun i : Fin 5 ↦
            (Nat.digitSum (f i + 2) (U5' m + 2) - 1) / (f i + 1)) :=
        Finset.le_sup
          (f := fun i : Fin 5 ↦ (Nat.digitSum (f i + 2) (U5' m + 2) - 1) / (f i + 1))
          (Finset.mem_univ (1 : Fin 5))
  exact ⟨hlc, hdeg, hcard⟩

/-! ### 3. Seven-Factor Family `U_7'(m)` and Theorem 4.5 -/

/-- **Lemma 4.5 (repaired, `lines 481–518`)**: for every `m : ℕ`, with
`p = 1728 * m + 7`, `q = 2592 * m + 11`, `r = 3888 * m + 17`, `s = 5184 * m + 23`,
`t = 6912 * m + 31`, `u = 11664 * m + 53`, `v = 15552 * m + 71`, and `n = U7' m`, `n + 2`
satisfies the seven base-`(x + 2)` polynomial expansions over `ℚ` (with the `(q + 2) ^ 6`
coefficient corrected from `2592 * m - 1644` to `2592 * m - 1633`). -/
theorem lemma0_9 (m : ℕ) :
    let p := 1728 * m + 7
    let q := 2592 * m + 11
    let r := 3888 * m + 17
    let s := 5184 * m + 23
    let t := 6912 * m + 31
    let u := 11664 * m + 53
    let v := 15552 * m + 71
    let n := U7' m
    ((n + 2 : ℚ) =
        2460 * (p + 2 : ℚ) ^ 7 + (648 * (m : ℚ) - 24487) * (p + 2 : ℚ) ^ 6 +
          (918 * (m : ℚ) + 103732) * (p + 2 : ℚ) ^ 5 +
          (1512 * (m : ℚ) - 242426) * (p + 2 : ℚ) ^ 4 +
          (1026 * (m : ℚ) + 337790) * (p + 2 : ℚ) ^ 3 +
          (432 * (m : ℚ) - 280653) * (p + 2 : ℚ) ^ 2 +
          (1512 * (m : ℚ) + 128798) * (p + 2 : ℚ) + (864 * (m : ℚ) - 25181)) ∧
    ((n + 2 : ℚ) =
        143 * (q + 2 : ℚ) ^ 7 + (2592 * (m : ℚ) - 1633) * (q + 2 : ℚ) ^ 6 +
          7965 * (q + 2 : ℚ) ^ 5 + (1728 * (m : ℚ) - 21163) * (q + 2 : ℚ) ^ 4 +
          (720 * (m : ℚ) + 33401) * (q + 2 : ℚ) ^ 3 + (216 * (m : ℚ) - 31287) * (q + 2 : ℚ) ^ 2 +
          (2088 * (m : ℚ) + 16136) * (q + 2 : ℚ) + (432 * (m : ℚ) - 3525)) ∧
    ((n + 2 : ℚ) =
        8 * (r + 2 : ℚ) ^ 7 + (1664 * (m : ℚ) - 107) * (r + 2 : ℚ) ^ 6 +
          ((1456 / 3 : ℚ) * (m : ℚ) + 662) * (r + 2 : ℚ) ^ 5 +
          ((944 / 3 : ℚ) * (m : ℚ) - 2064) * (r + 2 : ℚ) ^ 4 +
          ((11152 / 3 : ℚ) * (m : ℚ) + 3829) * (r + 2 : ℚ) ^ 3 +
          ((3776 / 3 : ℚ) * (m : ℚ) - 4148) * (r + 2 : ℚ) ^ 2 +
          ((3376 / 3 : ℚ) * (m : ℚ) + 2482) * (r + 2 : ℚ) +
          ((9296 / 3 : ℚ) * (m : ℚ) - 607)) ∧
    ((n + 2 : ℚ) =
        (s + 2 : ℚ) ^ 7 + (648 * (m : ℚ) - 15) * (s + 2 : ℚ) ^ 6 +
          (1458 * (m : ℚ) + 125) * (s + 2 : ℚ) ^ 5 + (1404 * (m : ℚ) - 419) * (s + 2 : ℚ) ^ 4 +
          (4086 * (m : ℚ) + 915) * (s + 2 : ℚ) ^ 3 + (4212 * (m : ℚ) - 1090) * (s + 2 : ℚ) ^ 2 +
          (2016 * (m : ℚ) + 758) * (s + 2 : ℚ) + (1728 * (m : ℚ) - 202)) ∧
    ((n + 2 : ℚ) =
        ((531441 / 512 : ℚ) * (m : ℚ) + 2) * (t + 2 : ℚ) ^ 6 +
          ((460701 / 512 : ℚ) * (m : ℚ) + 26) * (t + 2 : ℚ) ^ 5 +
          ((312795 / 128 : ℚ) * (m : ℚ) - 82) * (t + 2 : ℚ) ^ 4 +
          ((1532709 / 256 : ℚ) * (m : ℚ) + 256) * (t + 2 : ℚ) ^ 3 +
          ((811161 / 512 : ℚ) * (m : ℚ) - 319) * (t + 2 : ℚ) ^ 2 +
          ((1590921 / 512 : ℚ) * (m : ℚ) + 267) * (t + 2 : ℚ) +
          ((1453005 / 256 : ℚ) * (m : ℚ) - 53)) ∧
    ((n + 2 : ℚ) =
        ((32768 / 729 : ℚ) * (m : ℚ)) * (u + 2 : ℚ) ^ 6 +
          ((919552 / 729 : ℚ) * (m : ℚ) + 7) * (u + 2 : ℚ) ^ 5 +
          ((793744 / 729 : ℚ) * (m : ℚ) - 2) * (u + 2 : ℚ) ^ 4 +
          ((1154864 / 243 : ℚ) * (m : ℚ) + 45) * (u + 2 : ℚ) ^ 3 +
          ((1404608 / 729 : ℚ) * (m : ℚ) - 36) * (u + 2 : ℚ) ^ 2 +
          ((5584880 / 729 : ℚ) * (m : ℚ) + 82) * (u + 2 : ℚ) +
          ((4805968 / 729 : ℚ) * (m : ℚ) + 13)) ∧
    ((n + 2 : ℚ) =
        (8 * (m : ℚ)) * (v + 2 : ℚ) ^ 6 + ((946 / 3 : ℚ) * (m : ℚ) + 1) * (v + 2 : ℚ) ^ 5 +
          ((33416 / 3 : ℚ) * (m : ℚ) + 50) * (v + 2 : ℚ) ^ 4 +
          ((26998 / 3 : ℚ) * (m : ℚ) + 49) * (v + 2 : ℚ) ^ 3 +
          ((13664 / 3 : ℚ) * (m : ℚ) + 4) * (v + 2 : ℚ) ^ 2 +
          ((31096 / 3 : ℚ) * (m : ℚ) + 69) * (v + 2 : ℚ) +
          ((33824 / 3 : ℚ) * (m : ℚ) + 44)) := by
  dsimp only
  rw [U7'_def]
  push_cast
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Source-errata counterexample for Lemma 4.5 (`\label{lemma0.9}`, `line 489`): at `m = 0`
(`q = 11`), `U7' 0 + 2 = 3512071873`, whereas the printed base-`(q + 2)` formula with
`2592 * m - 1644` evaluates to `3458976974 ≠ 3512071873`. -/
theorem lemma0_9_q_coeff_counterexample :
    let q : ℤ := 11
    (U7' 0 + 2 : ℤ) ≠
      143 * (q + 2) ^ 7 + (-1644) * (q + 2) ^ 6 + 7965 * (q + 2) ^ 5 +
        (-21163) * (q + 2) ^ 4 + 33401 * (q + 2) ^ 3 + (-31287) * (q + 2) ^ 2 +
        16136 * (q + 2) + (-3525) := by
  rw [U7'_def]
  norm_num

/-- **Corollary 4.3 (`\label{cor4.3}`, `lines 519–521`)**: for every positive integer `m` with
`373248 ∣ m`, with `p = 1728 * m + 7`, `q = 2592 * m + 11`, `r = 3888 * m + 17`,
`s = 5184 * m + 23`, `t = 6912 * m + 31`, `u = 11664 * m + 53`, `v = 15552 * m + 71`, and
`n = U7' m`, `Nat.digitSum (p + 2) (n + 2) = 4 * p + 5`,
`Nat.digitSum (q + 2) (n + 2) = 3 * q + 4`, `Nat.digitSum (r + 2) (n + 2) = 3 * r + 4`,
`Nat.digitSum (s + 2) (n + 2) = 3 * s + 4`, `Nat.digitSum (t + 2) (n + 2) = 3 * t + 4`,
`Nat.digitSum (u + 2) (n + 2) = 2 * u + 3`, and `Nat.digitSum (v + 2) (n + 2) = 3 * v + 4`. -/
theorem cor4_3 {m : ℕ} (hm_pos : 1 ≤ m) (hdvd : 373248 ∣ m) :
    let p := 1728 * m + 7
    let q := 2592 * m + 11
    let r := 3888 * m + 17
    let s := 5184 * m + 23
    let t := 6912 * m + 31
    let u := 11664 * m + 53
    let v := 15552 * m + 71
    let n := U7' m
    Nat.digitSum (p + 2) (n + 2) = 4 * p + 5 ∧
      Nat.digitSum (q + 2) (n + 2) = 3 * q + 4 ∧
      Nat.digitSum (r + 2) (n + 2) = 3 * r + 4 ∧
      Nat.digitSum (s + 2) (n + 2) = 3 * s + 4 ∧
      Nat.digitSum (t + 2) (n + 2) = 3 * t + 4 ∧
      Nat.digitSum (u + 2) (n + 2) = 2 * u + 3 ∧
      Nat.digitSum (v + 2) (n + 2) = 3 * v + 4 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨hp_id, hq_id, hr_id, hs_id, ht_id, hu_id, hv_id⟩ := lemma0_9 (373248 * k)
  set p := 1728 * (373248 * k) + 7
  set q := 2592 * (373248 * k) + 11
  set r := 3888 * (373248 * k) + 17
  set s := 5184 * (373248 * k) + 23
  set t := 6912 * (373248 * k) + 31
  set u := 11664 * (373248 * k) + 53
  set v := 15552 * (373248 * k) + 71
  set n := U7' (373248 * k)
  have hds_p : Nat.digitSum (p + 2) (n + 2) = 4 * p + 5 := by
    let c : Fin 8 → ℤ :=
      ![864 * (373248 * (k : ℤ)) - 25181, 1512 * (373248 * (k : ℤ)) + 128798,
        432 * (373248 * (k : ℤ)) - 280653, 1026 * (373248 * (k : ℤ)) + 337790,
        1512 * (373248 * (k : ℤ)) - 242426, 918 * (373248 * (k : ℤ)) + 103732,
        648 * (373248 * (k : ℤ)) - 24487, 2460]
    have hZ := digitSum_of_vec (b := p + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by
        exact_mod_cast (show (n + 2 : ℚ) = ∑ i : Fin 8, (c i : ℚ) * (p + 2 : ℚ) ^ (i : ℕ) by
          simp [c, Fin.sum_univ_succ]
          simp only [Nat.cast_mul, Nat.cast_ofNat] at hp_id ⊢
          linear_combination hp_id))
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  have hds_q : Nat.digitSum (q + 2) (n + 2) = 3 * q + 4 := by
    let c : Fin 8 → ℤ :=
      ![432 * (373248 * (k : ℤ)) - 3525, 2088 * (373248 * (k : ℤ)) + 16136,
        216 * (373248 * (k : ℤ)) - 31287, 720 * (373248 * (k : ℤ)) + 33401,
        1728 * (373248 * (k : ℤ)) - 21163, 7965,
        2592 * (373248 * (k : ℤ)) - 1633, 143]
    have hZ := digitSum_of_vec (b := q + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by
        exact_mod_cast (show (n + 2 : ℚ) = ∑ i : Fin 8, (c i : ℚ) * (q + 2 : ℚ) ^ (i : ℕ) by
          simp [c, Fin.sum_univ_succ]
          simp only [Nat.cast_mul, Nat.cast_ofNat] at hq_id ⊢
          linear_combination hq_id))
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  have hds_r : Nat.digitSum (r + 2) (n + 2) = 3 * r + 4 := by
    let c : Fin 8 → ℤ :=
      ![1156571136 * (k : ℤ) - 607, 420028416 * (k : ℤ) + 2482,
        469794816 * (k : ℤ) - 4148, 1387487232 * (k : ℤ) + 3829,
        117448704 * (k : ℤ) - 2064, 181149696 * (k : ℤ) + 662,
        1664 * (373248 * (k : ℤ)) - 107, 8]
    have hZ := digitSum_of_vec (b := r + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by
        exact_mod_cast (show (n + 2 : ℚ) = ∑ i : Fin 8, (c i : ℚ) * (r + 2 : ℚ) ^ (i : ℕ) by
          simp [c, Fin.sum_univ_succ]
          simp only [Nat.cast_mul, Nat.cast_ofNat] at hr_id ⊢
          linear_combination hr_id))
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  have hds_s : Nat.digitSum (s + 2) (n + 2) = 3 * s + 4 := by
    let c : Fin 8 → ℤ :=
      ![1728 * (373248 * (k : ℤ)) - 202, 2016 * (373248 * (k : ℤ)) + 758,
        4212 * (373248 * (k : ℤ)) - 1090, 4086 * (373248 * (k : ℤ)) + 915,
        1404 * (373248 * (k : ℤ)) - 419, 1458 * (373248 * (k : ℤ)) + 125,
        648 * (373248 * (k : ℤ)) - 15, 1]
    have hZ := digitSum_of_vec (b := s + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by
        exact_mod_cast (show (n + 2 : ℚ) = ∑ i : Fin 8, (c i : ℚ) * (s + 2 : ℚ) ^ (i : ℕ) by
          simp [c, Fin.sum_univ_succ]
          simp only [Nat.cast_mul, Nat.cast_ofNat] at hs_id ⊢
          linear_combination hs_id))
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  have hds_t : Nat.digitSum (t + 2) (n + 2) = 3 * t + 4 := by
    let c : Fin 7 → ℤ :=
      ![2118481290 * (k : ℤ) - 53, 1159781409 * (k : ℤ) + 267,
        591336369 * (k : ℤ) - 319, 2234689722 * (k : ℤ) + 256,
        912110220 * (k : ℤ) - 82, 335851029 * (k : ℤ) + 26,
        387420489 * (k : ℤ) + 2]
    have hZ := digitSum_of_vec (b := t + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by
        exact_mod_cast (show (n + 2 : ℚ) = ∑ i : Fin 7, (c i : ℚ) * (t + 2 : ℚ) ^ (i : ℕ) by
          simp [c, Fin.sum_univ_succ]
          simp only [Nat.cast_mul, Nat.cast_ofNat] at ht_id ⊢
          linear_combination ht_id))
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  have hds_u : Nat.digitSum (u + 2) (n + 2) = 2 * u + 3 := by
    let c : Fin 7 → ℤ :=
      ![2460655616 * (k : ℤ) + 13, 2859458560 * (k : ℤ) + 82,
        719159296 * (k : ℤ) - 36, 1773871104 * (k : ℤ) + 45,
        406396928 * (k : ℤ) - 2, 470810624 * (k : ℤ) + 7,
        16777216 * (k : ℤ)]
    have hZ := digitSum_of_vec (b := u + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by
        exact_mod_cast (show (n + 2 : ℚ) = ∑ i : Fin 7, (c i : ℚ) * (u + 2 : ℚ) ^ (i : ℕ) by
          simp [c, Fin.sum_univ_succ]
          simp only [Nat.cast_mul, Nat.cast_ofNat] at hu_id ⊢
          linear_combination hu_id))
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  have hds_v : Nat.digitSum (v + 2) (n + 2) = 3 * v + 4 := by
    let c : Fin 7 → ℤ :=
      ![4208246784 * (k : ℤ) + 44, 3868839936 * (k : ℤ) + 69,
        1700020224 * (k : ℤ) + 4, 3358983168 * (k : ℤ) + 49,
        4157485056 * (k : ℤ) + 50, 117697536 * (k : ℤ) + 1,
        8 * (373248 * (k : ℤ))]
    have hZ := digitSum_of_vec (b := v + 2) (n := n + 2) (by omega) c
      (fun i ↦ by fin_cases i <;> dsimp [c] <;> omega)
      (by
        exact_mod_cast (show (n + 2 : ℚ) = ∑ i : Fin 7, (c i : ℚ) * (v + 2 : ℚ) ^ (i : ℕ) by
          simp [c, Fin.sum_univ_succ]
          simp only [Nat.cast_mul, Nat.cast_ofNat] at hv_id ⊢
          linear_combination hv_id))
    simp [c, Fin.sum_univ_succ] at hZ
    omega
  exact ⟨hds_p, hds_q, hds_r, hds_s, hds_t, hds_u, hds_v⟩

/-- The `373248`-dilated seven-form tuple `(373248 * a_i * k + b_i)` corresponding to `U_7'(m)`
with `373248 ∣ m` is admissible. -/
theorem isAdmissibleLinearTuple_U7'_dilated :
    PrimeTuples.IsAdmissibleLinearTuple
      (fun i : Fin 7 ↦ 373248 * ![1728, 2592, 3888, 5184, 6912, 11664, 15552] i)
      ![7, 11, 17, 23, 31, 53, 71] := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · refine PrimeTuples.hasNoFixedPrimeDivisor_linearTuplePoly_of_coprime_const
      _ ![7, 11, 17, 23, 31, 53, 71] fun p hp hdvd ↦ ?_
    simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ] at hdvd
    have hp_nat : p ∣ 7 * (11 * (17 * (23 * (31 * (53 * 71))))) := by
      have h : ((p : ℕ) : ℤ) ∣ ((7 * (11 * (17 * (23 * (31 * (53 * 71))))) : ℕ) : ℤ) := by
        simpa [mul_assoc] using hdvd
      exact Int.natCast_dvd_natCast.mp h
    rcases hp.dvd_mul.mp hp_nat with h7 | hrest
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7
      refine ⟨1, by norm_num, ?_⟩
      simp [Fin.prod_univ_seven]
    · rcases hp.dvd_mul.mp hrest with h11 | hrest
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h11
        refine ⟨2, by norm_num, ?_⟩
        simp [Fin.prod_univ_seven]
      · rcases hp.dvd_mul.mp hrest with h17 | hrest
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h17
          refine ⟨1, by norm_num, ?_⟩
          simp [Fin.prod_univ_seven]
        · rcases hp.dvd_mul.mp hrest with h23 | hrest
          · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23)).mp h23
            refine ⟨1, by norm_num, ?_⟩
            simp [Fin.prod_univ_seven]
          · rcases hp.dvd_mul.mp hrest with h31 | hrest
            · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 31)).mp h31
              refine ⟨1, by norm_num, ?_⟩
              simp [Fin.prod_univ_seven]
            · rcases hp.dvd_mul.mp hrest with h53 | h71
              · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53)).mp h53
                refine ⟨1, by norm_num, ?_⟩
                simp [Fin.prod_univ_seven]
              · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 71)).mp h71
                refine ⟨2, by norm_num, ?_⟩
                simp [Fin.prod_univ_seven]

/-- **Theorem 4.5 (`lines 523–526`)**: assuming `PrimeTuples.PrimeKTuplesConjecture`, there are
infinitely many Lucas–Carmichael integers of degree `4` with exactly seven prime factors. -/
theorem primeKTuplesConjecture_implies_infinite_degree_four_seven_primes
    (hPKT : PrimeTuples.PrimeKTuplesConjecture) :
    {n : ℕ | IsLucasCarmichael n ∧ lucasCarmichaelDegree n = 4 ∧
      n.primeFactors.card = 7}.Infinite := by
  have hinf := hPKT.infinite_dvd_of_isAdmissibleLinearTuple (by norm_num : 0 < 373248)
    isAdmissibleLinearTuple_U7'_dilated
  have himg := hinf.image (f := U7') fun m₁ _ m₂ _ heq ↦ by
    rw [U7'_def, U7'_def] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1728 * m₁ + 7 < 1728 * m₂ + 7 := by omega
      have h2 : 2592 * m₁ + 11 < 2592 * m₂ + 11 := by omega
      have h3 : 3888 * m₁ + 17 < 3888 * m₂ + 17 := by omega
      have h4 : 5184 * m₁ + 23 < 5184 * m₂ + 23 := by omega
      have h5 : 6912 * m₁ + 31 < 6912 * m₂ + 31 := by omega
      have h6 : 11664 * m₁ + 53 < 11664 * m₂ + 53 := by omega
      have h7 : 15552 * m₁ + 71 < 15552 * m₂ + 71 := by omega
      have hprod_lt : (1728 * m₁ + 7) * (2592 * m₁ + 11) * (3888 * m₁ + 17) *
          (5184 * m₁ + 23) * (6912 * m₁ + 31) * (11664 * m₁ + 53) * (15552 * m₁ + 71) <
          (1728 * m₂ + 7) * (2592 * m₂ + 11) * (3888 * m₂ + 17) *
          (5184 * m₂ + 23) * (6912 * m₂ + 31) * (11664 * m₂ + 53) * (15552 * m₂ + 71) := by gcongr
      exact absurd heq hprod_lt.ne
    · have h1 : 1728 * m₂ + 7 < 1728 * m₁ + 7 := by omega
      have h2 : 2592 * m₂ + 11 < 2592 * m₁ + 11 := by omega
      have h3 : 3888 * m₂ + 17 < 3888 * m₁ + 17 := by omega
      have h4 : 5184 * m₂ + 23 < 5184 * m₁ + 23 := by omega
      have h5 : 6912 * m₂ + 31 < 6912 * m₁ + 31 := by omega
      have h6 : 11664 * m₂ + 53 < 11664 * m₁ + 53 := by omega
      have h7 : 15552 * m₂ + 71 < 15552 * m₁ + 71 := by omega
      have hprod_lt : (1728 * m₂ + 7) * (2592 * m₂ + 11) * (3888 * m₂ + 17) *
          (5184 * m₂ + 23) * (6912 * m₂ + 31) * (11664 * m₂ + 53) * (15552 * m₂ + 71) <
          (1728 * m₁ + 7) * (2592 * m₁ + 11) * (3888 * m₁ + 17) *
          (5184 * m₁ + 23) * (6912 * m₁ + 31) * (11664 * m₁ + 53) * (15552 * m₁ + 71) := by gcongr
      exact absurd heq.symm hprod_lt.ne
  refine himg.mono ?_
  rintro n ⟨m, ⟨hm1, hdvd, hm_prime⟩, rfl⟩
  let f : Fin 7 → ℕ :=
    fun i ↦ ![1728, 2592, 3888, 5184, 6912, 11664, 15552] i * m + ![7, 11, 17, 23, 31, 53, 71] i
  have hf_prime : ∀ i : Fin 7, (f i).Prime := by
    intro i
    have hi := ((PrimeTuples.pos_and_prime_iff_pos_and_natAbs_prime _).mp (hm_prime i)).2
    convert hi using 2
    fin_cases i <;> dsimp [f] <;> omega
  have hf_lt : ∀ i j : Fin 7, i < j → f i < f j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [f] <;> omega
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hf_lt i j hlt).ne
    · rfl
    · exact absurd hij.symm (hf_lt j i hgt).ne
  have hU_eq : U7' m = ∏ i : Fin 7, f i := by
    rw [U7'_def, Fin.prod_univ_seven]
    dsimp [f]
  have hsf : Squarefree (U7' m) := hU_eq ▸ squarefree_fin_prod' f hf_prime hf_inj
  obtain ⟨hpf, hcard⟩ := primeFactors_fin_prod f hf_prime hf_inj
  rw [← hU_eq] at hpf hcard
  have hU_gt1 : 1 < U7' m := by
    rw [hU_eq, Fin.prod_univ_seven]
    have h0 := (hf_prime 0).two_le
    have h1 := (hf_prime 1).two_le
    have h2 := (hf_prime 2).two_le
    have h3 := (hf_prime 3).two_le
    have h4 := (hf_prime 4).two_le
    have h5 := (hf_prime 5).two_le
    have h6 := (hf_prime 6).two_le
    calc
      1 < 2 * 2 * 2 * 2 * 2 * 2 * 2 := by norm_num
      _ ≤ f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 := by gcongr
  have hnot_prime : ¬ (U7' m).Prime := fun hpU ↦ by
    have h1 : (U7' m).primeFactors.card = 1 := by rw [hpU.primeFactors, Finset.card_singleton]
    omega
  obtain ⟨hm0, hm1', hm2, hm3, hm4, hm5, hm6⟩ := U7'_modEq m
  have hlc : IsLucasCarmichael (U7' m) := by
    refine ⟨hU_gt1, hnot_prime, hsf, fun q hq hqd ↦ ?_⟩
    have hq_mem : q ∈ (U7' m).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩
    rw [hpf, Finset.mem_image] at hq_mem
    obtain ⟨i, -, rfl⟩ := hq_mem
    fin_cases i
    · simpa [f] using hm0
    · simpa [f] using hm1'
    · simpa [f] using hm2
    · simpa [f] using hm3
    · simpa [f] using hm4
    · simpa [f] using hm5
    · simpa [f] using hm6
  obtain ⟨hds_p, hds_q, hds_r, hds_s, hds_t, hds_u, hds_v⟩ := cor4_3 hm1 hdvd
  have hdeg : lucasCarmichaelDegree (U7' m) = 4 := by
    rw [lucasCarmichaelDegree_def, hpf, Finset.sup_image]
    have hval : ∀ i : Fin 7, (Nat.digitSum (f i + 2) (U7' m + 2) - 1) / (f i + 1) ≤ 4 := by
      intro i
      fin_cases i
      · dsimp [f]
        rw [hds_p, show 4 * (1728 * m + 7) + 5 - 1 = (1728 * m + 7 + 1) * 4 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
      · dsimp [f]
        rw [hds_q, show 3 * (2592 * m + 11) + 4 - 1 = (2592 * m + 11 + 1) * 3 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
        omega
      · dsimp [f]
        rw [hds_r, show 3 * (3888 * m + 17) + 4 - 1 = (3888 * m + 17 + 1) * 3 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
        omega
      · dsimp [f]
        rw [hds_s, show 3 * (5184 * m + 23) + 4 - 1 = (5184 * m + 23 + 1) * 3 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
        omega
      · dsimp [f]
        rw [hds_t, show 3 * (6912 * m + 31) + 4 - 1 = (6912 * m + 31 + 1) * 3 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
        omega
      · dsimp [f]
        rw [hds_u, show 2 * (11664 * m + 53) + 3 - 1 = (11664 * m + 53 + 1) * 2 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
        omega
      · dsimp [f]
        rw [hds_v, show 3 * (15552 * m + 71) + 4 - 1 = (15552 * m + 71 + 1) * 3 by omega,
          Nat.mul_div_cancel_left _ (by omega)]
        omega
    apply le_antisymm (Finset.sup_le fun i _ ↦ hval i)
    have hq0 : (Nat.digitSum (f 0 + 2) (U7' m + 2) - 1) / (f 0 + 1) = 4 := by
      dsimp [f]
      rw [hds_p, show 4 * (1728 * m + 7) + 5 - 1 = (1728 * m + 7 + 1) * 4 by omega,
        Nat.mul_div_cancel_left _ (by omega)]
    calc
      4 = (Nat.digitSum (f 0 + 2) (U7' m + 2) - 1) / (f 0 + 1) := hq0.symm
      _ ≤ Finset.univ.sup (fun i : Fin 7 ↦
            (Nat.digitSum (f i + 2) (U7' m + 2) - 1) / (f i + 1)) :=
        Finset.le_sup
          (f := fun i : Fin 7 ↦ (Nat.digitSum (f i + 2) (U7' m + 2) - 1) / (f i + 1))
          (Finset.mem_univ (0 : Fin 7))
  exact ⟨hlc, hdeg, hcard⟩

end Papers.arxiv_2311_08012
