module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Sauermann, Dmitrii Zakharov, "On the
   Erd\H{o}s--Ginzburg--Ziv Problem in large dimension", arXiv:2302.14737,
   https://arxiv.org/abs/2302.14737. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2302_14737.EgzConstant
public import Papers.arxiv_2302_14737.TechnicalTheorem

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Polynomial Exponential Base Bounds for the Erdős–Ginzburg–Ziv Problem in Large Dimension

This module formalizes the main results on zero-sum-free subsets of `Fin n → ZMod p` and the
Erdős–Ginzburg–Ziv constant in high dimension, together with concrete intended-domain witnesses,
following Sauermann and Zakharov (*On the Erdős–Ginzburg–Ziv Problem in large dimension*,
`arXiv:2302.14737v1`) under standard Lean axioms (plus the allowlisted Borenstein–Croot pillar
`Finset.borenstein_croot_higher_bsg`):

1. **Zero-Sum-Free Subsets of `𝔽_p^n`**:
   - `thm_main_ge_one`, `thm_main`, and `thm_main_finset` deduce from `thm_technical` (at
     `c = 1 / ε` when `0 < ε < 1`, and directly from `#A ≤ p ^ n` when `1 ≤ ε`) that for every
     `ε > 0`, there exists `C > 0` (with `1 ≤ C` in `thm_main_ge_one`) such that for every prime
     `p`, there exists `D > 0` (with `1 ≤ D` in `thm_main_ge_one`) bounding `#A ≤ D * (C * p ^ ε)^n`
     for every `n` and every subset `A ⊆ Fin n → ZMod p` containing no `p` distinct vectors summing
     to `0`.
2. **Erdős–Ginzburg–Ziv Constants for General Composite Moduli `m ≥ 2`**:
   - `thm_egz_integer_m` combines `thm_main_ge_one`, the prime sequence-to-subset reduction
     `egzConstant_le_of_zeroSum_subset_bound`, and the Fox–Sauermann prime-factor reduction
     `egzConstant_lt_mul_sum_primeFactors` to prove that for every `ε > 0`, there exists `C > 0`
     such that for every integer `m ≥ 2`, there exists `D > 0` satisfying
     `(egzConstant m n : ℝ) ≤ D * (C * (m : ℝ) ^ ε) ^ n` for all dimensions `n`.
   - `thm_lattice_egz_integer_m` transfers this bound to the integer-lattice centroid constant
     `latticeEgzConstant m n` on `Fin n → ℤ` for `n ≥ 1` via `latticeEgzConstant_eq_egzConstant`.
3. **Concrete Intended-Domain Witnesses**:
   - `unitSquareZMod3`: the `4`-element `{0, 1}²` cap-set configuration in `Fin 2 → ZMod 3`, with
     `#unitSquareZMod3 = 4` and `¬ ContainsZeroSumSubset unitSquareZMod3 3`.
   - `twoByFourZMod5`: the `8`-element `{0, 1} × {0, 1, 2, 3}` configuration in `Fin 2 → ZMod 5`
     exceeding the modulus `p = 5`, with `#twoByFourZMod5 = 8` and
     `¬ ContainsZeroSumSubset twoByFourZMod5 5`.
   - `exists_intended_domain_witness_thm_technical`: joint non-vacuity of `thm_technical` for every
     `c > 1`, exhibiting `(ℓ, C, p₀)` from `thm_technical`, a prime `p ≥ max p₀ 3`, the associated
     constant `D ≥ 1`, a dimension `n ≥ 2`, and `A : Finset (Fin n → ZMod p)` simultaneously
     satisfying `D * C ^ n ≤ #A`, `#(ℓ • A) ≤ (#A) ^ c`, and `ContainsZeroSumSubset A p`.
   - `composite_latticeEgzConstant_six_two` and
     `composite_latticeEgzConstant_six_two_le_thirty_one`: concrete composite-modulus (`m = 6`,
     `n = 2`) lattice-centroid equivalence and two-sided quantitative bounds.

## Main declarations

* `Papers.arxiv_2302_14737.thm_main_ge_one`,
  `Papers.arxiv_2302_14737.thm_main`,
  `Papers.arxiv_2302_14737.thm_main_finset`:
  `D * (C * p ^ ε) ^ n` upper bound on subsets of `Fin n → ZMod p` without `p` distinct elements
  summing to `0`.
* `Papers.arxiv_2302_14737.thm_egz_integer_m`,
  `Papers.arxiv_2302_14737.thm_lattice_egz_integer_m`:
  `D * (C * m ^ ε) ^ n` upper bound on the modular and integer-lattice Erdős–Ginzburg–Ziv constants
  for all `m ≥ 2`.
* `Papers.arxiv_2302_14737.unitSquareZMod3`,
  `Papers.arxiv_2302_14737.unitSquareZMod3_def`,
  `Papers.arxiv_2302_14737.mem_unitSquareZMod3_iff`,
  `Papers.arxiv_2302_14737.card_unitSquareZMod3`,
  `Papers.arxiv_2302_14737.not_containsZeroSumSubset_unitSquareZMod3`:
  planar cap-set zero-sum-free witness in `Fin 2 → ZMod 3`.
* `Papers.arxiv_2302_14737.twoByFourZMod5`,
  `Papers.arxiv_2302_14737.twoByFourZMod5_def`,
  `Papers.arxiv_2302_14737.mem_twoByFourZMod5_iff`,
  `Papers.arxiv_2302_14737.card_twoByFourZMod5`,
  `Papers.arxiv_2302_14737.not_containsZeroSumSubset_twoByFourZMod5`:
  cardinality-`8` zero-sum-free witness in `Fin 2 → ZMod 5`.
* `Papers.arxiv_2302_14737.exists_intended_domain_witness_thm_technical`:
  joint intended-domain witness for the hypotheses and conclusion of `thm_technical`.
* `Papers.arxiv_2302_14737.composite_latticeEgzConstant_six_two`,
  `Papers.arxiv_2302_14737.composite_latticeEgzConstant_six_two_le_thirty_one`:
  composite-modulus (`m = 6`, `n = 2`) lattice-centroid benchmark bounds.

## Source correspondence

Corresponds to Section 1 and Section 2.1 of `main.tex`
(`arXiv:2302.14737v1`):
* Section 1 and Section 2.1 (deduction from `\label{thm-main}`):
  `thm_egz_integer_m` and `thm_lattice_egz_integer_m`.
* Section 1 and Section 2.1 (deduction from `\label{thm-technical}`):
  `thm_main_ge_one`, `thm_main`, and `thm_main_finset`.
* Section 1 (cap-set specialization `p = 3` and lattice-centroid formulation) and Section 2.1
  (`\label{thm-technical}` intended-domain witnesses): `unitSquareZMod3`, `twoByFourZMod5`,
  `exists_intended_domain_witness_thm_technical`, and `composite_latticeEgzConstant_six_two`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2302_14737

/-! ### 1. Cardinality Helpers in `Fin n → ZMod p` -/

private lemma card_finset_pi_zmod_le {p n : ℕ} (hp : 1 ≤ p) (S : Finset (Fin n → ZMod p)) :
    #S ≤ p ^ n := by
  have : NeZero p := ⟨by omega⟩
  calc
    #S ≤ #(Finset.univ : Finset (Fin n → ZMod p)) := S.card_le_univ
    _ = p ^ n := by simp [Fintype.card_pi, ZMod.card]

private lemma card_finset_pi_zmod_le_real {p n : ℕ} (hp : 1 ≤ p) (S : Finset (Fin n → ZMod p)) :
    (#S : ℝ) ≤ (p : ℝ) ^ n := by
  exact_mod_cast card_finset_pi_zmod_le hp S

private lemma pi_sum_apply_zmod {ι : Type*} {n m : ℕ} (s : Finset ι) (f : ι → Fin n → ZMod m)
    (j : Fin n) : (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, Pi.add_apply, ih, sum_insert ha]

/-! ### 2. Upper Bounds on Zero-Sum-Free Subsets of `Fin n → ZMod p` -/

/-- Strengthened upper bound on zero-sum-free subsets of `Fin n → ZMod p` with `1 ≤ C` and `1 ≤ D`:
for every `ε > 0`, there exists `C ≥ 1` such that for every prime `p`, there exists `D ≥ 1` such
that every subset `A ⊆ Fin n → ZMod p` containing no `p` distinct elements summing to `0` satisfies
`(#A : ℝ) ≤ D * (C * (p : ℝ) ^ ε) ^ n`. -/
theorem thm_main_ge_one {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p : ℕ}, p.Prime →
      ∃ D : ℝ, 1 ≤ D ∧ ∀ {n : ℕ} (A : Finset (Fin n → ZMod p)),
        ¬ ContainsZeroSumSubset A p →
        (#A : ℝ) ≤ D * (C * (p : ℝ) ^ ε) ^ n := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨1, le_rfl, fun {p} hp ↦ ⟨1, le_rfl, fun {n} A _hno ↦ ?_⟩⟩
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hp_rpow : (p : ℝ) ≤ (p : ℝ) ^ ε := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp1 hε1
    calc
      (#A : ℝ) ≤ (p : ℝ) ^ n := card_finset_pi_zmod_le_real hp.one_le A
      _ ≤ ((p : ℝ) ^ ε) ^ n := pow_le_pow_left₀ (by positivity) hp_rpow n
      _ = 1 * (1 * (p : ℝ) ^ ε) ^ n := by ring
  · let c : ℝ := 1 / ε
    have hc : 1 < c := one_lt_one_div hε hε1
    obtain ⟨ℓ, _hℓ1, C_c, hCc1, p₀, htech⟩ := thm_technical hc
    let C : ℝ := max (C_c + 1) (p₀ : ℝ)
    have hCc_le : C_c ≤ C := (by linarith : C_c ≤ C_c + 1).trans (le_max_left _ _)
    have hC1 : 1 ≤ C := hCc1.trans hCc_le
    have hp₀_le_C : (p₀ : ℝ) ≤ C := le_max_right _ _
    refine ⟨C, hC1, fun {p} hp ↦ ?_⟩
    have hp1_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hpε_ge_one : (1 : ℝ) ≤ (p : ℝ) ^ ε := Real.one_le_rpow hp1_real hε.le
    rcases lt_or_ge (p : ℝ) C with hpC | hpC
    · refine ⟨1, le_rfl, fun {n} A _hno ↦ ?_⟩
      have hp_le_base : (p : ℝ) ≤ C * (p : ℝ) ^ ε := by
        calc
          (p : ℝ) = (p : ℝ) * 1 := (mul_one _).symm
          _ ≤ C * (p : ℝ) ^ ε := mul_le_mul hpC.le hpε_ge_one zero_le_one (by positivity)
      calc
        (#A : ℝ) ≤ (p : ℝ) ^ n := card_finset_pi_zmod_le_real hp.one_le A
        _ ≤ (C * (p : ℝ) ^ ε) ^ n := pow_le_pow_left₀ (by positivity) hp_le_base n
        _ = 1 * (C * (p : ℝ) ^ ε) ^ n := (one_mul _).symm
    · have hp₀_p : p₀ ≤ p := by exact_mod_cast hp₀_le_C.trans hpC
      obtain ⟨D, hD1, hDtech⟩ := htech hp hp₀_p
      refine ⟨D, hD1, fun {n} A hno ↦ ?_⟩
      by_contra hgt
      have hlt : D * (C * (p : ℝ) ^ ε) ^ n < (#A : ℝ) := lt_of_not_ge hgt
      have hA_low : D * C_c ^ n ≤ (#A : ℝ) := by
        have hCc_base : C_c ≤ C * (p : ℝ) ^ ε := by
          calc
            C_c = C_c * 1 := (mul_one _).symm
            _ ≤ C * (p : ℝ) ^ ε := mul_le_mul hCc_le hpε_ge_one zero_le_one (by positivity)
        have hpow_le : C_c ^ n ≤ (C * (p : ℝ) ^ ε) ^ n :=
          pow_le_pow_left₀ (by positivity) hCc_base n
        exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hlt.le
      have hDC_ge_one : 1 ≤ D * C ^ n := one_le_mul_of_one_le_of_one_le hD1 (one_le_pow₀ hC1)
      have hpε_pow_le_A : ((p : ℝ) ^ ε) ^ n ≤ (#A : ℝ) := by
        calc
          ((p : ℝ) ^ ε) ^ n = 1 * ((p : ℝ) ^ ε) ^ n := (one_mul _).symm
          _ ≤ (D * C ^ n) * ((p : ℝ) ^ ε) ^ n :=
            mul_le_mul_of_nonneg_right hDC_ge_one (by positivity)
          _ = D * (C * (p : ℝ) ^ ε) ^ n := by rw [mul_pow]; ring
          _ ≤ (#A : ℝ) := hlt.le
      have hpn_eq_rpow : (p : ℝ) ^ n = (((p : ℝ) ^ ε) ^ n) ^ c := by
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
        have hexp : ε * (n : ℝ) * c = (n : ℝ) := by
          dsimp only [c]
          field_simp [hε.ne']
        rw [← Real.rpow_natCast ((p : ℝ) ^ ε) n, ← Real.rpow_mul hp0 ε (n : ℝ),
          ← Real.rpow_mul hp0 (ε * (n : ℝ)) c, hexp, Real.rpow_natCast]
      have hA_sum : (#(ℓ • A) : ℝ) ≤ (#A : ℝ) ^ c := by
        calc
          (#(ℓ • A) : ℝ) ≤ (p : ℝ) ^ n := card_finset_pi_zmod_le_real hp.one_le (ℓ • A)
          _ = (((p : ℝ) ^ ε) ^ n) ^ c := hpn_eq_rpow
          _ ≤ (#A : ℝ) ^ c := Real.rpow_le_rpow (by positivity) hpε_pow_le_A (by positivity)
      exact hno (hDtech A hA_low hA_sum)

/-- For every `ε > 0`, there exists a constant `C > 0` depending only on `ε` such that for every
prime `p`, there exists a constant `D > 0` depending only on `ε` and `p` such that for every
dimension `n` and every subset `A ⊆ Fin n → ZMod p` containing no `p` distinct vectors summing to
`0`, `(#A : ℝ) ≤ D * (C * (p : ℝ) ^ ε) ^ n`. -/
theorem thm_main {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ}, p.Prime →
      ∃ D : ℝ, 0 < D ∧ ∀ {n : ℕ} (A : Finset (Fin n → ZMod p)),
        ¬ ContainsZeroSumSubset A p →
        (#A : ℝ) ≤ D * (C * (p : ℝ) ^ ε) ^ n := by
  obtain ⟨C, hC1, hmain⟩ := thm_main_ge_one hε
  refine ⟨C, by linarith, fun {p} hp ↦ ?_⟩
  obtain ⟨D, hD1, hD⟩ := hmain hp
  exact ⟨D, by linarith, hD⟩

/-- `Finset`-subset formulation of `thm_main`: for every `ε > 0`, there exists `C > 0` such that
for every prime `p`, there exists `D > 0` such that for every `n` and every subset
`A ⊆ Fin n → ZMod p` whose `p`-element subsets all have nonzero sum,
`(#A : ℝ) ≤ D * (C * (p : ℝ) ^ ε) ^ n`. -/
theorem thm_main_finset {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ}, p.Prime →
      ∃ D : ℝ, 0 < D ∧ ∀ {n : ℕ} (A : Finset (Fin n → ZMod p)),
        (∀ B ⊆ A, #B = p → ∑ v ∈ B, v ≠ 0) →
        (#A : ℝ) ≤ D * (C * (p : ℝ) ^ ε) ^ n := by
  obtain ⟨C, hC, hmain⟩ := thm_main hε
  refine ⟨C, hC, fun {p} hp ↦ ?_⟩
  obtain ⟨D, hD, hD_bound⟩ := hmain hp
  refine ⟨D, hD, fun {n} A hfree ↦ hD_bound A fun hzero ↦ ?_⟩
  obtain ⟨B, hBA, hBcard, hBsum⟩ := containsZeroSumSubset_iff_exists_finset.mp hzero
  exact hfree B hBA hBcard hBsum

/-! ### 3. Upper Bounds on the Erdős–Ginzburg–Ziv Constant for General `m ≥ 2` -/

private lemma egzConstant_prime_div_sub_one_le {C ε D : ℝ} (hC1 : 1 ≤ C) (hε : 0 < ε) (hD1 : 1 ≤ D)
    {p : ℕ} (hp : p.Prime)
    (hA_bound : ∀ {n : ℕ} (A : Finset (Fin n → ZMod p)),
      ¬ ContainsZeroSumSubset A p → (#A : ℝ) ≤ D * (C * (p : ℝ) ^ ε) ^ n)
    (n : ℕ) :
    (egzConstant p n : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ (D + 1) * (C * (p : ℝ) ^ ε) ^ n := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have : 0 < p - 1 := by omega
    positivity
  have hp1_ge_one : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    have : 1 ≤ p - 1 := by omega
    exact_mod_cast this
  have hpε_ge_one : (1 : ℝ) ≤ (p : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast hp.one_le) hε.le
  have hbase_ge_one : 1 ≤ (C * (p : ℝ) ^ ε) ^ n :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC1 hpε_ge_one)
  let B_real : ℝ := D * (C * (p : ℝ) ^ ε) ^ n
  have hB_nonneg : 0 ≤ B_real := by positivity
  let M : ℕ := ⌊B_real⌋₊
  have hegz_nat : egzConstant p n ≤ (p - 1) * M + 1 := by
    refine egzConstant_le_of_zeroSum_subset_bound hp.one_le fun A hfree ↦ ?_
    have hno : ¬ ContainsZeroSumSubset A p := fun hzero ↦ by
      obtain ⟨B, hBA, hBcard, hBsum⟩ := containsZeroSumSubset_iff_exists_finset.mp hzero
      exact hfree B hBA hBcard hBsum
    exact Nat.le_floor (hA_bound A hno)
  have hegz_real : (egzConstant p n : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (M : ℝ) + 1 := by
    exact_mod_cast hegz_nat
  have hM_le : (M : ℝ) ≤ B_real := Nat.floor_le hB_nonneg
  have hone_le : 1 ≤ ((p - 1 : ℕ) : ℝ) * (C * (p : ℝ) ^ ε) ^ n :=
    one_le_mul_of_one_le_of_one_le hp1_ge_one hbase_ge_one
  have hnum_le :
      (egzConstant p n : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * ((D + 1) * (C * (p : ℝ) ^ ε) ^ n) := by
    calc
      (egzConstant p n : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (M : ℝ) + 1 := hegz_real
      _ ≤ ((p - 1 : ℕ) : ℝ) * B_real + ((p - 1 : ℕ) : ℝ) * (C * (p : ℝ) ^ ε) ^ n :=
        add_le_add (mul_le_mul_of_nonneg_left hM_le hp1_pos.le) hone_le
      _ = ((p - 1 : ℕ) : ℝ) * ((D + 1) * (C * (p : ℝ) ^ ε) ^ n) := by
        dsimp only [B_real]
        ring
  exact (div_le_iff₀ hp1_pos).mpr (by linarith)

private lemma exists_sum_prime_subset_bound {C ε : ℝ} (hC1 : 1 ≤ C) (hε : 0 < ε)
    {m : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ m)
    (hprime : ∀ {p : ℕ}, p.Prime →
      ∃ D : ℝ, 1 ≤ D ∧ ∀ {n : ℕ} (A : Finset (Fin n → ZMod p)),
        ¬ ContainsZeroSumSubset A p → (#A : ℝ) ≤ D * (C * (p : ℝ) ^ ε) ^ n) :
    ∃ E : ℝ, (#S : ℝ) ≤ E ∧ ∀ n : ℕ,
      ∑ p ∈ S, (egzConstant p n : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ E * (C * (m : ℝ) ^ ε) ^ n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, fun n ↦ by simp⟩
  | insert p S hpS ih =>
    have hp_spec := hS p (mem_insert_self p S)
    have hp : p.Prime := hp_spec.1
    have hpm : p ≤ m := hp_spec.2
    obtain ⟨D_p, hDp1, hDp_bound⟩ := hprime hp
    obtain ⟨E_S, hES_card, hES_bound⟩ := ih fun q hq ↦ hS q (mem_insert_of_mem hq)
    refine ⟨(D_p + 1) + E_S, ?_, fun n ↦ ?_⟩
    · rw [card_insert_of_notMem hpS]
      push_cast
      linarith
    · rw [sum_insert hpS]
      have hp_term := egzConstant_prime_div_sub_one_le hC1 hε hDp1 hp hDp_bound n
      have hpow_mono : (C * (p : ℝ) ^ ε) ^ n ≤ (C * (m : ℝ) ^ ε) ^ n := by
        have hp_le_m_rpow : (p : ℝ) ^ ε ≤ (m : ℝ) ^ ε :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpm) hε.le
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hp_le_m_rpow (by positivity)) n
      calc
        (egzConstant p n : ℝ) / ((p - 1 : ℕ) : ℝ) +
            ∑ q ∈ S, (egzConstant q n : ℝ) / ((q - 1 : ℕ) : ℝ)
          ≤ (D_p + 1) * (C * (p : ℝ) ^ ε) ^ n + E_S * (C * (m : ℝ) ^ ε) ^ n :=
            add_le_add hp_term (hES_bound n)
        _ ≤ (D_p + 1) * (C * (m : ℝ) ^ ε) ^ n + E_S * (C * (m : ℝ) ^ ε) ^ n :=
            add_le_add (mul_le_mul_of_nonneg_left hpow_mono (by positivity)) le_rfl
        _ = ((D_p + 1) + E_S) * (C * (m : ℝ) ^ ε) ^ n := by ring

/-- For every `ε > 0`, there exists a constant `C > 0` depending only on `ε` such that for every
integer `m ≥ 2`, there exists a constant `D > 0` depending only on `ε` and `m` such that
`(egzConstant m n : ℝ) ≤ D * (C * (m : ℝ) ^ ε) ^ n` for all dimensions `n`. -/
theorem thm_egz_integer_m {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 2 ≤ m →
      ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
        (egzConstant m n : ℝ) ≤ D * (C * (m : ℝ) ^ ε) ^ n := by
  obtain ⟨C, hC1, hmain⟩ := thm_main_ge_one hε
  refine ⟨C, by linarith, fun {m} hm ↦ ?_⟩
  have hS : ∀ p ∈ m.primeFactors, p.Prime ∧ p ≤ m := fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
  obtain ⟨E, hE_card, hE_bound⟩ := exists_sum_prime_subset_bound hC1 hε m.primeFactors hS hmain
  have hminFac_mem : m.minFac ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩
  have hcard_pos : (1 : ℝ) ≤ (#m.primeFactors : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨m.minFac, hminFac_mem⟩
  have hE_pos : 0 < E := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  refine ⟨(m : ℝ) * E, mul_pos hm_pos hE_pos, fun n ↦ ?_⟩
  have hlt := egzConstant_lt_mul_sum_primeFactors hm n
  have hsum_le :
      (m : ℝ) * ∑ p ∈ m.primeFactors, (egzConstant p n : ℝ) / ((p - 1 : ℕ) : ℝ) ≤
        ((m : ℝ) * E) * (C * (m : ℝ) ^ ε) ^ n := by
    calc
      (m : ℝ) * ∑ p ∈ m.primeFactors, (egzConstant p n : ℝ) / ((p - 1 : ℕ) : ℝ)
        ≤ (m : ℝ) * (E * (C * (m : ℝ) ^ ε) ^ n) :=
          mul_le_mul_of_nonneg_left (hE_bound n) hm_pos.le
      _ = ((m : ℝ) * E) * (C * (m : ℝ) ^ ε) ^ n := (mul_assoc _ _ _).symm
  exact hlt.le.trans hsum_le

/-- Integer-lattice centroid formulation of `thm_egz_integer_m`: for every `ε > 0`, there exists
`C > 0` such that for every integer `m ≥ 2`, there exists `D > 0` such that for every positive
dimension `n ≥ 1`, `(latticeEgzConstant m n : ℝ) ≤ D * (C * (m : ℝ) ^ ε) ^ n`. -/
theorem thm_lattice_egz_integer_m {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 2 ≤ m →
      ∃ D : ℝ, 0 < D ∧ ∀ {n : ℕ}, 1 ≤ n →
        (latticeEgzConstant m n : ℝ) ≤ D * (C * (m : ℝ) ^ ε) ^ n := by
  obtain ⟨C, hC, hegz⟩ := thm_egz_integer_m hε
  refine ⟨C, hC, fun {m} hm ↦ ?_⟩
  obtain ⟨D, hD, hD_bound⟩ := hegz hm
  refine ⟨D, hD, fun {n} hn ↦ ?_⟩
  rw [latticeEgzConstant_eq_egzConstant (by omega : 1 ≤ m) hn]
  exact hD_bound n

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- The `4`-element `{0, 1}²` cap-set configuration in `Fin 2 → ZMod 3`. -/
def unitSquareZMod3 : Finset (Fin 2 → ZMod 3) :=
  {![0, 0], ![0, 1], ![1, 0], ![1, 1]}

/-- Definitional unfolding of `unitSquareZMod3`. -/
theorem unitSquareZMod3_def :
    unitSquareZMod3 = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
  rfl

/-- Membership characterization for `unitSquareZMod3`. -/
@[simp, grind =]
theorem mem_unitSquareZMod3_iff {v : Fin 2 → ZMod 3} :
    v ∈ unitSquareZMod3 ↔ v = ![0, 0] ∨ v = ![0, 1] ∨ v = ![1, 0] ∨ v = ![1, 1] := by
  simp only [unitSquareZMod3_def, mem_insert, mem_singleton]

/-- `unitSquareZMod3` has cardinality `4`. -/
@[simp]
theorem card_unitSquareZMod3 : #unitSquareZMod3 = 4 := by
  decide

/-- `unitSquareZMod3` contains no `3` distinct vectors summing to `0` in `Fin 2 → ZMod 3`. -/
theorem not_containsZeroSumSubset_unitSquareZMod3 :
    ¬ ContainsZeroSumSubset unitSquareZMod3 3 := by
  intro hzero
  obtain ⟨B, hBsub, hBcard, hBsum⟩ := containsZeroSumSubset_iff_exists_finset.mp hzero
  have hsdiff_card : #(unitSquareZMod3 \ B) = 1 := by
    rw [card_sdiff_of_subset hBsub, card_unitSquareZMod3, hBcard]
  obtain ⟨u, hu_eq⟩ := card_eq_one.mp hsdiff_card
  have hu_mem : u ∈ unitSquareZMod3 :=
    (mem_sdiff.mp (hu_eq ▸ mem_singleton_self u)).1
  have htotal : ∑ v ∈ unitSquareZMod3, v = u := by
    have hsplit := (sum_sdiff hBsub (f := fun v : Fin 2 → ZMod 3 ↦ v)).symm
    rw [hu_eq, sum_singleton, hBsum, add_zero] at hsplit
    exact hsplit
  have htotal0 : (∑ v ∈ unitSquareZMod3, v) 0 = 2 := by decide
  have hu0 : u 0 = 2 := htotal ▸ htotal0
  have hu_cases : u 0 = 0 ∨ u 0 = 1 := by
    rcases mem_unitSquareZMod3_iff.mp hu_mem with rfl | rfl | rfl | rfl <;> simp
  rcases hu_cases with h0 | h1
  · exact absurd (hu0.symm.trans h0) (by decide)
  · exact absurd (hu0.symm.trans h1) (by decide)

/-- The `8`-element `{0, 1} × {0, 1, 2, 3}` subset of `Fin 2 → ZMod 5`. -/
def twoByFourZMod5 : Finset (Fin 2 → ZMod 5) :=
  Finset.univ.filter fun v ↦
    v 0 ∈ ({0, 1} : Finset (ZMod 5)) ∧ v 1 ∈ ({0, 1, 2, 3} : Finset (ZMod 5))

/-- Definitional unfolding of `twoByFourZMod5`. -/
theorem twoByFourZMod5_def :
    twoByFourZMod5 =
      (Finset.univ.filter fun v ↦
        v 0 ∈ ({0, 1} : Finset (ZMod 5)) ∧ v 1 ∈ ({0, 1, 2, 3} : Finset (ZMod 5))) := by
  rfl

/-- Membership characterization for `twoByFourZMod5`. -/
@[simp, grind =]
theorem mem_twoByFourZMod5_iff {v : Fin 2 → ZMod 5} :
    v ∈ twoByFourZMod5 ↔
      v 0 ∈ ({0, 1} : Finset (ZMod 5)) ∧ v 1 ∈ ({0, 1, 2, 3} : Finset (ZMod 5)) := by
  simp only [twoByFourZMod5_def, mem_filter, mem_univ, true_and]

/-- `twoByFourZMod5` has cardinality `8` (strictly larger than the modulus `p = 5`). -/
@[simp]
theorem card_twoByFourZMod5 : #twoByFourZMod5 = 8 := by
  let S₀ : Finset (ZMod 5) := {0, 1}
  let S₁ : Finset (ZMod 5) := {0, 1, 2, 3}
  let emb : ZMod 5 × ZMod 5 ↪ (Fin 2 → ZMod 5) :=
    ⟨fun q ↦ ![q.1, q.2], fun q₁ q₂ h ↦ Prod.ext (congrFun h 0) (congrFun h 1)⟩
  have heq : twoByFourZMod5 = (S₀ ×ˢ S₁).map emb := by
    ext v
    simp only [mem_twoByFourZMod5_iff, mem_map, mem_product, S₀, S₁, emb]
    refine ⟨fun hv ↦ ⟨(v 0, v 1), hv, ?_⟩, fun ⟨⟨_, _⟩, hab, h⟩ ↦ h ▸ hab⟩
    ext i
    fin_cases i <;> rfl
  have hS₀ : #S₀ = 2 := by decide
  have hS₁ : #S₁ = 4 := by decide
  rw [heq, card_map, card_product, hS₀, hS₁]

private lemma card_le_four_of_subset_twoByFourZMod5_const_first {S : Finset (Fin 2 → ZMod 5)}
    (hS : S ⊆ twoByFourZMod5) (a : ZMod 5) (hconst : ∀ v ∈ S, v 0 = a) : #S ≤ 4 := by
  have hinj : Set.InjOn (fun v : Fin 2 → ZMod 5 ↦ v 1) S := by
    intro u hu w hw huw
    ext i
    fin_cases i
    · exact (hconst u hu).trans (hconst w hw).symm
    · exact huw
  have himg : S.image (fun v : Fin 2 → ZMod 5 ↦ v 1) ⊆ ({0, 1, 2, 3} : Finset (ZMod 5)) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact (mem_twoByFourZMod5_iff.mp (hS hv)).2
  have h4 : #({0, 1, 2, 3} : Finset (ZMod 5)) = 4 := by decide
  calc
    #S = #(S.image fun v : Fin 2 → ZMod 5 ↦ v 1) := (card_image_of_injOn hinj).symm
    _ ≤ #({0, 1, 2, 3} : Finset (ZMod 5)) := card_le_card himg
    _ = 4 := h4

/-- `twoByFourZMod5` contains no `5` distinct vectors summing to `0` in `Fin 2 → ZMod 5`. -/
theorem not_containsZeroSumSubset_twoByFourZMod5 :
    ¬ ContainsZeroSumSubset twoByFourZMod5 5 := by
  intro hzero
  obtain ⟨B, hBsub, hBcard, hBsum⟩ := containsZeroSumSubset_iff_exists_finset.mp hzero
  let B₁ : Finset (Fin 2 → ZMod 5) := {v ∈ B | v 0 = 1}
  have hB₁_sub : B₁ ⊆ B := filter_subset _ B
  let B₀ : Finset (Fin 2 → ZMod 5) := B \ B₁
  have hpart : #B₀ + #B₁ = 5 := by
    dsimp only [B₀]
    rw [card_sdiff_add_card_eq_card hB₁_sub, hBcard]
  have hv0_of_mem_B₀ : ∀ v ∈ B₀, v 0 = 0 := by
    intro v hv
    have hvB : v ∈ B := (mem_sdiff.mp hv).1
    have hvne1 : v 0 ≠ 1 := fun h1 ↦ (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvB, h1⟩)
    have hv01 : v 0 ∈ ({0, 1} : Finset (ZMod 5)) := (mem_twoByFourZMod5_iff.mp (hBsub hvB)).1
    simp only [mem_insert, mem_singleton] at hv01
    exact hv01.resolve_right hvne1
  have hB₀_le : #B₀ ≤ 4 :=
    card_le_four_of_subset_twoByFourZMod5_const_first ((sdiff_subset).trans hBsub) 0 hv0_of_mem_B₀
  have hB₁_le : #B₁ ≤ 4 :=
    card_le_four_of_subset_twoByFourZMod5_const_first (hB₁_sub.trans hBsub) 1
      fun v hv ↦ (mem_filter.mp hv).2
  have hsum_coord0 : (#B₁ : ZMod 5) = 0 := by
    have h0 : ∑ v ∈ B, v 0 = 0 := by
      have hc := congrFun hBsum 0
      rw [pi_sum_apply_zmod, Pi.zero_apply] at hc
      exact hc
    have hsplit := sum_sdiff hB₁_sub (f := fun v : Fin 2 → ZMod 5 ↦ v 0)
    have hsum1 : ∑ v ∈ B₁, v 0 = (#B₁ : ZMod 5) := by
      calc
        ∑ v ∈ B₁, v 0 = ∑ _v ∈ B₁, (1 : ZMod 5) :=
          sum_congr rfl fun v hv ↦ (mem_filter.mp hv).2
        _ = (#B₁ : ZMod 5) := by simp
    have hsum0 : ∑ v ∈ B₀, v 0 = 0 := sum_eq_zero hv0_of_mem_B₀
    dsimp only [B₀] at hsum0
    rw [hsum0, hsum1, zero_add, h0] at hsplit
    exact hsplit
  have hdvd : 5 ∣ #B₁ := (ZMod.natCast_eq_zero_iff #B₁ 5).mp hsum_coord0
  omega

private lemma one_add_nat_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have hsq : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
    nlinarith

/-- Joint intended-domain non-vacuity for `thm_technical`: for every `c > 1`, there exist
`(ℓ, C, p₀)` satisfying the full universal conclusion of `thm_technical`, together with an odd
prime `p ≥ max p₀ 3`, the associated constant `D ≥ 1` satisfying the full `(n, A)` implication at
`p`, a dimension `n ≥ 2`, and a subset `A : Finset (Fin n → ZMod p)` simultaneously satisfying
`D * C ^ n ≤ (#A : ℝ)`, `(#(ℓ • A) : ℝ) ≤ (#A : ℝ) ^ c`, and `ContainsZeroSumSubset A p`. -/
theorem exists_intended_domain_witness_thm_technical {c : ℝ} (hc : 1 < c) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ p₀ : ℕ,
      (∀ {p : ℕ}, p.Prime → p₀ ≤ p →
        ∃ D : ℝ, 1 ≤ D ∧ ∀ {n : ℕ} (A : Finset (Fin n → ZMod p)),
          D * C ^ n ≤ (#A : ℝ) →
          (#(ℓ • A) : ℝ) ≤ (#A : ℝ) ^ c →
          ContainsZeroSumSubset A p) ∧
      ∃ p : ℕ, p.Prime ∧ max p₀ 3 ≤ p ∧
        ∃ D : ℝ, 1 ≤ D ∧
          (∀ {n : ℕ} (A : Finset (Fin n → ZMod p)),
            D * C ^ n ≤ (#A : ℝ) →
            (#(ℓ • A) : ℝ) ≤ (#A : ℝ) ^ c →
            ContainsZeroSumSubset A p) ∧
          ∃ n : ℕ, 2 ≤ n ∧ ∃ A : Finset (Fin n → ZMod p),
            D * C ^ n ≤ (#A : ℝ) ∧
            (#(ℓ • A) : ℝ) ≤ (#A : ℝ) ^ c ∧
            ContainsZeroSumSubset A p := by
  obtain ⟨ℓ, hℓ1, C, hC1, p₀, htech⟩ := thm_technical hc
  refine ⟨ℓ, hℓ1, C, hC1, p₀, htech, ?_⟩
  obtain ⟨p, hp_bound, hp_prime⟩ := Nat.exists_infinite_primes (max (max p₀ 3) (⌈C⌉₊ + 1))
  have hp_max : max p₀ 3 ≤ p := (le_max_left _ _).trans hp_bound
  have hp₀ : p₀ ≤ p := (le_max_left _ _).trans hp_max
  have hp_ceil : ⌈C⌉₊ + 1 ≤ p := (le_max_right _ _).trans hp_bound
  have hp_gt_C : C + 1 ≤ (p : ℝ) := by
    have hceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    have hp_cast : (⌈C⌉₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_ceil
    linarith
  obtain ⟨D, hD1, hD_spec⟩ := htech hp_prime hp₀
  refine ⟨p, hp_prime, hp_max, D, hD1, hD_spec, ?_⟩
  have hC_pos : 0 < C := by linarith
  let δ : ℝ := (p : ℝ) / C - 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hdiv : 1 < (p : ℝ) / C := (one_lt_div hC_pos).mpr (by linarith)
    linarith
  let n : ℕ := max 2 ⌈D / δ⌉₊
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn_ceil : ⌈D / δ⌉₊ ≤ n := le_max_right _ _
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  let A : Finset (Fin n → ZMod p) := Finset.univ
  have hA_card : #A = p ^ n := by
    simp [A, Fintype.card_pi, ZMod.card]
  have hA_real : (#A : ℝ) = (p : ℝ) ^ n := by
    exact_mod_cast hA_card
  have hD_le_pow : D * C ^ n ≤ (#A : ℝ) := by
    have hD_le_bernoulli : D ≤ 1 + (n : ℝ) * δ := by
      have hceil_le : D / δ ≤ (⌈D / δ⌉₊ : ℝ) := Nat.le_ceil (D / δ)
      have hn_real : (⌈D / δ⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ceil
      have hmul : D ≤ (n : ℝ) * δ := by
        calc
          D = (D / δ) * δ := (div_mul_cancel₀ D hδ_pos.ne').symm
          _ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right (hceil_le.trans hn_real) hδ_pos.le
      linarith
    have hpow_ratio : D ≤ ((p : ℝ) / C) ^ n := by
      have h1δ : 1 + δ = (p : ℝ) / C := by dsimp only [δ]; ring
      exact hD_le_bernoulli.trans (h1δ ▸ one_add_nat_mul_le_pow hδ_pos.le n)
    rw [div_pow] at hpow_ratio
    rw [hA_real]
    exact (le_div_iff₀ (pow_pos hC_pos n)).mp hpow_ratio
  have hsumset_le : (#(ℓ • A) : ℝ) ≤ (#A : ℝ) ^ c := by
    have hcard_le : (#(ℓ • A) : ℝ) ≤ (#A : ℝ) := by
      rw [hA_real]
      exact card_finset_pi_zmod_le_real hp_prime.one_le (ℓ • A)
    have hA_ge_one : (1 : ℝ) ≤ (#A : ℝ) :=
      (one_le_mul_of_one_le_of_one_le hD1 (one_le_pow₀ hC1)).trans hD_le_pow
    have hrpow_ge : (#A : ℝ) ≤ (#A : ℝ) ^ c := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA_ge_one hc.le
    exact hcard_le.trans hrpow_ge
  exact ⟨n, hn2, A, hD_le_pow, hsumset_le, hD_spec A hD_le_pow hsumset_le⟩

/-- Concrete composite-modulus (`m = 6`, `n = 2`) benchmark for the integer-lattice centroid
Erdős–Ginzburg–Ziv constant: `latticeEgzConstant 6 2 = egzConstant 6 2` and
`6 ≤ latticeEgzConstant 6 2 ≤ 216`. -/
theorem composite_latticeEgzConstant_six_two :
    latticeEgzConstant 6 2 = egzConstant 6 2 ∧
      6 ≤ latticeEgzConstant 6 2 ∧
      latticeEgzConstant 6 2 ≤ 216 := by
  have heq : latticeEgzConstant 6 2 = egzConstant 6 2 :=
    latticeEgzConstant_eq_egzConstant (by omega) (by omega)
  have hlow : 6 ≤ egzConstant 6 2 := le_egzConstant 6 2
  have hhigh : egzConstant 6 2 ≤ 216 := by
    simpa using egzConstant_le_mul_pow (by omega : 1 ≤ 6) 2
  exact ⟨heq, heq ▸ hlow, heq ▸ hhigh⟩

/-- Refined composite-modulus (`m = 6`, `n = 2`) upper bound via the Fox–Sauermann multiplicative
inequality at `6 = 3 * 2` and Harborth's exact value `egzConstant 2 2 = 5`:
`latticeEgzConstant 6 2 ≤ 31`. -/
theorem composite_latticeEgzConstant_six_two_le_thirty_one :
    latticeEgzConstant 6 2 ≤ 31 := by
  rw [latticeEgzConstant_eq_egzConstant (by omega) (by omega)]
  have hmul : egzConstant (3 * 2) 2 - 1 ≤ (egzConstant 2 2 - 1) * 3 + (egzConstant 3 2 - 1) :=
    egzConstant_mul_sub_one_le (by omega) (by omega) 2
  have h2 : egzConstant 2 2 = 5 := by
    simpa using egzConstant_two 2
  have h3 : egzConstant 3 2 ≤ 19 := by
    simpa using egzConstant_le_pigeonhole (by omega : 1 ≤ 3) 2
  have h6 : 6 ≤ egzConstant 6 2 := le_egzConstant 6 2
  change egzConstant 6 2 - 1 ≤ _ at hmul
  omega

end Papers.arxiv_2302_14737
