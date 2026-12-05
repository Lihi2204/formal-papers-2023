module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prit Pritam Paikaray, Sanghamitra Beuria,
   Nigam Chandra Parida, "Numerical Approximation of Stochastic Volterra-Fredholm Integral
   Equation using Walsh Function", arXiv:2305.16678, https://arxiv.org/abs/2305.16678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16678.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Walsh Function and Block Pulse Properties

This module proves the core structural properties of the Walsh and Block Pulse systems from
Sections 2–3 of Paikaray, Beuria, and Parida (`arXiv:2305.16678`):

* Dyadic-interval bit evaluations of Rademacher and Walsh functions (`rademacher_on_dyadicIoo`,
  `walsh_on_dyadicIoo`, `walsh_const_on_dyadicIoo`, `walsh_mul_on_dyadicIoo`).
* Section 2 Orthonormality (`integral_walsh_mul_walsh`) and Completeness / Parseval's identity
  (`hasSum_sq_walshCoeff`) in `L²([0, 1))`.
* Section 3 Block Pulse Function properties: disjointness, partition of unity, orthogonality,
  and vector identities `Φ(t) Φ(t)ᵀ X = diag(X) Φ(t)` and `Φ(t)ᵀ A Φ(t) = diag(A)ᵀ Φ(t)`.
* Section 3 Theorem 3.2 (`walshVec_eq_walshMatrix_mulVec_bpfVec`), symmetry `T_Wᵀ = T_W`
  (`walshMatrix_transpose`), orthogonality `T_W T_Wᵀ = m I` (`walshMatrix_mul_transpose`),
  and inverse relation `Φ(t) = (1/m) T_W W(t)`.
* Section 2 Equations (2)–(3) matrix forms (`walshApprox_eq_dotProduct`,
  `walshApprox2D_eq_quadForm`) and dyadic-cell average formulas (`walshApprox_eq_dyadic_avg`,
  `walshApprox2D_eq_dyadic_avg`).
-/

public section

noncomputable section

open MeasureTheory Finset Matrix Set Filter
open scoped Topology

namespace Papers.arxiv_2305_16678

private lemma nat_xor_eq_zero_iff (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun p ↦ ?_
    have hp := congrArg (fun n ↦ n.testBit p) h
    simp only [Nat.testBit_xor, Nat.zero_testBit, bne_eq_false_iff_eq] at hp
    exact hp
  · rintro rfl; exact Nat.xor_self a

/-! ### Dyadic intervals and bit evaluations of Rademacher and Walsh functions -/

lemma dyadicMidpoint_mem_Ioo {m j : ℕ} (hm : 0 < m) :
    dyadicMidpoint m j ∈ Ioo ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [dyadicMidpoint_def, Set.mem_Ioo]
  constructor
  · rw [div_lt_div_iff₀ hm' (by positivity)]
    push_cast; linarith
  · rw [div_lt_div_iff₀ (by positivity) hm']
    push_cast; linarith

lemma rademacher_on_dyadicIoo {p k j : ℕ} (hp1 : 1 ≤ p) (hpk : p ≤ k) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    rademacher p t = if j.testBit (k - p) then -1 else 1 := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp1
  rw [rademacher_succ]
  set d : ℕ := k - (p' + 1)
  have hkd : k = (p' + 1) + d := by omega
  set q : ℕ := j / 2 ^ d
  set r : ℕ := j % 2 ^ d
  have hdiv : q * 2 ^ d + r = j := by
    rw [mul_comm]; exact Nat.div_add_mod j (2 ^ d)
  have hr_lt : r < 2 ^ d := Nat.mod_lt j (by positivity)
  have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have h1 : (j : ℝ) < ((2 ^ k : ℕ) : ℝ) * t := by
    have := (div_lt_iff₀ hpow_pos).mp ht.1; linarith
  have h2 : ((2 ^ k : ℕ) : ℝ) * t < ((j + 1 : ℕ) : ℝ) := by
    have := (lt_div_iff₀ hpow_pos).mp ht.2; linarith
  have hpow_eq : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (p' + 1) * ((2 ^ d : ℕ) : ℝ) := by
    rw [hkd, pow_add]; push_cast; ring
  have hd_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
  have hq_lt : (q : ℝ) < (2 : ℝ) ^ (p' + 1) * t := by
    have hqj : (q : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤ (j : ℝ) := by
      have : q * 2 ^ d ≤ j := by omega
      exact_mod_cast this
    have hmul : (q : ℝ) * ((2 ^ d : ℕ) : ℝ) <
        ((2 : ℝ) ^ (p' + 1) * t) * ((2 ^ d : ℕ) : ℝ) := by
      calc (q : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤ (j : ℝ) := hqj
        _ < ((2 ^ k : ℕ) : ℝ) * t := h1
        _ = ((2 : ℝ) ^ (p' + 1) * t) * ((2 ^ d : ℕ) : ℝ) := by rw [hpow_eq]; ring
    exact lt_of_mul_lt_mul_right hmul hd_pos.le
  have hlt_q1 : (2 : ℝ) ^ (p' + 1) * t < (q : ℝ) + 1 := by
    have hjq : ((j + 1 : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * ((2 ^ d : ℕ) : ℝ) := by
      have : j + 1 ≤ (q + 1) * 2 ^ d := by rw [add_mul, one_mul]; omega
      exact_mod_cast this
    have hmul : ((2 : ℝ) ^ (p' + 1) * t) * ((2 ^ d : ℕ) : ℝ) <
        ((q : ℝ) + 1) * ((2 ^ d : ℕ) : ℝ) := by
      calc ((2 : ℝ) ^ (p' + 1) * t) * ((2 ^ d : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) * t := by
            rw [hpow_eq]; ring
        _ < ((j + 1 : ℕ) : ℝ) := h2
        _ ≤ ((q + 1 : ℕ) : ℝ) * ((2 ^ d : ℕ) : ℝ) := hjq
        _ = ((q : ℝ) + 1) * ((2 ^ d : ℕ) : ℝ) := by push_cast; ring
    exact lt_of_mul_lt_mul_right hmul hd_pos.le
  set u : ℝ := (2 : ℝ) ^ (p' + 1) * Real.pi * t - (q : ℝ) * Real.pi
  have hu_pos : 0 < u := by
    dsimp only [u]
    have := mul_lt_mul_of_pos_right hq_lt Real.pi_pos
    linarith
  have hu_lt : u < Real.pi := by
    dsimp only [u]
    have := mul_lt_mul_of_pos_right hlt_q1 Real.pi_pos
    linarith
  have hsin_u : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt
  have hsin_eq : Real.sin ((2 : ℝ) ^ (p' + 1) * Real.pi * t) = (-1 : ℝ) ^ q * Real.sin u := by
    have harg : (2 : ℝ) ^ (p' + 1) * Real.pi * t = u + (q : ℤ) * Real.pi := by
      dsimp only [u]; push_cast; ring
    rw [harg, Real.sin_add_int_mul_pi]
    have hz : ((-1 : ℝ) ^ (q : ℤ)) = (-1 : ℝ) ^ q := zpow_natCast (-1 : ℝ) q
    rw [hz]
  rw [hsin_eq]
  have hbit : j.testBit d = decide (q % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    change (q % 2 != 0) = decide (q % 2 = 1)
    rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1 <;> simp [*]
  rw [hbit]
  rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
  · have heven : Even q := Nat.even_iff.mpr hq0
    rw [hq0]; simp [heven.neg_one_pow, signReal_of_pos hsin_u]
  · have hodd : Odd q := Nat.odd_iff.mpr hq1
    rw [hq1]; simp [hodd.neg_one_pow, signReal_of_neg (neg_lt_zero.mpr hsin_u)]

lemma walsh_eq_prod_range {n k : ℕ} (hn : n < 2 ^ k) (t : ℝ) :
    walsh n t = ∏ p ∈ Finset.range k, if n.testBit p then rademacher (p + 1) t else 1 := by
  rw [walsh_def]
  have h1 : ∀ p ≥ k, n.testBit p = false := fun p hp ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hp))
  have h2 : ∀ p ≥ Nat.log2 n + 1, n.testBit p = false := fun p hp ↦ by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · apply Nat.testBit_lt_two_pow
      have hlog : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt hn0).mp (Nat.lt_succ_self _)
      exact lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by norm_num) hp)
  have hle : Nat.log2 n + 1 ≤ max (Nat.log2 n + 1) k := le_max_left _ _
  have hle' : k ≤ max (Nat.log2 n + 1) k := le_max_right _ _
  have eq1 :
      ∏ p ∈ Finset.range (Nat.log2 n + 1),
        (if n.testBit p then rademacher (p + 1) t else 1) =
      ∏ p ∈ Finset.range (max (Nat.log2 n + 1) k),
        (if n.testBit p then rademacher (p + 1) t else 1) := by
    apply Finset.prod_subset (Finset.range_mono hle)
    intro p _ hp
    simp only [Finset.mem_range, not_lt] at hp
    simp [h2 p hp]
  have eq2 :
      ∏ p ∈ Finset.range k, (if n.testBit p then rademacher (p + 1) t else 1) =
      ∏ p ∈ Finset.range (max (Nat.log2 n + 1) k),
        (if n.testBit p then rademacher (p + 1) t else 1) := by
    apply Finset.prod_subset (Finset.range_mono hle')
    intro p _ hp
    simp only [Finset.mem_range, not_lt] at hp
    simp [h1 p hp]
  exact eq1.trans eq2.symm

/-- Explicit bit-pairing formula for `walsh n t` on an open dyadic subinterval
`(j / 2^k, (j + 1) / 2^k)` whenever `n < 2^k`. -/
lemma walsh_on_dyadicIoo {n k j : ℕ} (hn : n < 2 ^ k) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    walsh n t =
      ∏ p ∈ Finset.range k, if (n.testBit p && j.testBit (k - 1 - p)) then (-1 : ℝ) else 1 := by
  rw [walsh_eq_prod_range hn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_range] at hp
  have hr := rademacher_on_dyadicIoo (p := p + 1) (k := k) (j := j) (by omega) (by omega) ht
  have hsub : k - (p + 1) = k - 1 - p := by omega
  rw [hr, hsub]
  cases n.testBit p <;> cases j.testBit (k - 1 - p) <;> simp

/-- For `n < 2^k`, `walsh n` is constant on every open dyadic subinterval
`(j / 2^k, (j + 1) / 2^k)`, equal to its value at the midpoint `η_j`. -/
lemma walsh_const_on_dyadicIoo {n k j : ℕ} (hn : n < 2 ^ k) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    walsh n t = walsh n (dyadicMidpoint (2 ^ k) j) := by
  rw [walsh_on_dyadicIoo hn ht,
    walsh_on_dyadicIoo hn (dyadicMidpoint_mem_Ioo (m := 2 ^ k) (j := j) (by positivity))]

lemma walsh_mul_on_dyadicIoo {i l k j : ℕ} (hi : i < 2 ^ k) (hl : l < 2 ^ k) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    walsh i t * walsh l t = walsh (i ^^^ l) t := by
  have hxor : i ^^^ l < 2 ^ k := Nat.xor_lt_two_pow hi hl
  rw [walsh_on_dyadicIoo hi ht, walsh_on_dyadicIoo hl ht, walsh_on_dyadicIoo hxor ht,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Nat.testBit_xor]
  cases i.testBit p <;> cases l.testBit p <;> cases j.testBit (k - 1 - p) <;> norm_num

lemma walsh_sq_on_dyadicIoo {i k j : ℕ} (hi : i < 2 ^ k) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    walsh i t * walsh i t = 1 := by
  rw [walsh_mul_on_dyadicIoo hi hi ht, Nat.xor_self, walsh_zero]

lemma walsh_midpoint_sq {i k j : ℕ} (hi : i < 2 ^ k) :
    walsh i (dyadicMidpoint (2 ^ k) j) * walsh i (dyadicMidpoint (2 ^ k) j) = 1 :=
  walsh_sq_on_dyadicIoo hi (dyadicMidpoint_mem_Ioo (by positivity))

lemma walsh_midpoint_mul {i l k j : ℕ} (hi : i < 2 ^ k) (hl : l < 2 ^ k) :
    walsh i (dyadicMidpoint (2 ^ k) j) * walsh l (dyadicMidpoint (2 ^ k) j) =
      walsh (i ^^^ l) (dyadicMidpoint (2 ^ k) j) :=
  walsh_mul_on_dyadicIoo hi hl (dyadicMidpoint_mem_Ioo (by positivity))

/-- Sum of `walsh n` over all `2^k` dyadic midpoints: equals `2^k` for `n = 0` and `0` for
`0 < n < 2^k`. -/
lemma sum_walsh_midpoint {n k : ℕ} (hn : n < 2 ^ k) :
    ∑ j ∈ Finset.range (2 ^ k), walsh n (dyadicMidpoint (2 ^ k) j) =
      if n = 0 then (2 ^ k : ℝ) else 0 := by
  split_ifs with hn0
  · subst hn0; simp
  · have hbit : ∃ p < k, n.testBit p = true := by
      refine ⟨Nat.log2 n, ?_, ?_⟩
      · have hle : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
        by_contra h
        push Not at h
        have : 2 ^ k ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by norm_num) h
        omega
      · rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
        have h1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
        have h2 : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt hn0).mp (Nat.lt_succ_self _)
        have hdiv : n / 2 ^ Nat.log2 n = 1 := by
          rw [pow_succ] at h2
          have : 1 ≤ n / 2 ^ Nat.log2 n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
          have : n / 2 ^ Nat.log2 n < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
          omega
        simp [hdiv]
    obtain ⟨p₀, hp₀k, hp₀⟩ := hbit
    set b : ℕ := k - 1 - p₀
    have hbk : b < k := by omega
    have hneg : ∀ j < 2 ^ k,
        walsh n (dyadicMidpoint (2 ^ k) (j ^^^ 2 ^ b)) = -walsh n (dyadicMidpoint (2 ^ k) j) := by
      intro j _
      rw [walsh_on_dyadicIoo hn (dyadicMidpoint_mem_Ioo (by positivity)),
        walsh_on_dyadicIoo hn (dyadicMidpoint_mem_Ioo (by positivity))]
      have hp₀_mem : p₀ ∈ Finset.range k := Finset.mem_range.mpr hp₀k
      rw [← Finset.mul_prod_erase _ _ hp₀_mem, ← Finset.mul_prod_erase _ _ hp₀_mem]
      have hrest :
          ∏ p ∈ (Finset.range k).erase p₀,
            (if (n.testBit p && (j ^^^ 2 ^ b).testBit (k - 1 - p)) then (-1 : ℝ) else 1) =
          ∏ p ∈ (Finset.range k).erase p₀,
            (if (n.testBit p && j.testBit (k - 1 - p)) then (-1 : ℝ) else 1) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hne : p ≠ p₀ := Finset.ne_of_mem_erase hp
        have hpk : p < k := Finset.mem_range.mp (Finset.mem_of_mem_erase hp)
        have hne' : b ≠ k - 1 - p := by omega
        rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false hne']
        simp
      rw [hrest]
      have hflip : (j ^^^ 2 ^ b).testBit (k - 1 - p₀) = !j.testBit (k - 1 - p₀) := by
        have heq : k - 1 - p₀ = b := rfl
        rw [heq, Nat.testBit_xor, Nat.testBit_two_pow_self]
        cases j.testBit b <;> rfl
      rw [hp₀, hflip]
      cases j.testBit (k - 1 - p₀) <;> simp
    have hsum :
        ∑ j ∈ Finset.range (2 ^ k), walsh n (dyadicMidpoint (2 ^ k) (j ^^^ 2 ^ b)) =
        ∑ j ∈ Finset.range (2 ^ k), walsh n (dyadicMidpoint (2 ^ k) j) := by
      refine Finset.sum_bij (fun j _ ↦ j ^^^ 2 ^ b) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj ⊢
        exact Nat.xor_lt_two_pow hj (Nat.pow_lt_pow_right (by norm_num) hbk)
      · intro j₁ _ j₂ _ h
        have := congrArg (· ^^^ 2 ^ b) h
        simpa [Nat.xor_assoc, Nat.xor_self] using this
      · intro j hj
        refine ⟨j ^^^ 2 ^ b, ?_, by simp [Nat.xor_assoc, Nat.xor_self]⟩
        rw [Finset.mem_range] at hj ⊢
        exact Nat.xor_lt_two_pow hj (Nat.pow_lt_pow_right (by norm_num) hbk)
      · intro _ _; rfl
    have hsum_neg :
        ∑ j ∈ Finset.range (2 ^ k), walsh n (dyadicMidpoint (2 ^ k) (j ^^^ 2 ^ b)) =
        -(∑ j ∈ Finset.range (2 ^ k), walsh n (dyadicMidpoint (2 ^ k) j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ hneg j (Finset.mem_range.mp hj)
    linarith

/-! ### Section 3: Walsh operational matrix `T_W` symmetry and orthogonality -/

/-- Symmetry of the Walsh operational matrix `T_Wᵀ = T_W` (`main.tex:187`). -/
theorem walshMatrix_transpose (k : ℕ) : (walshMatrix k)ᵀ = walshMatrix k := by
  ext i j
  simp only [Matrix.transpose_apply, walshMatrix_apply]
  rw [walsh_on_dyadicIoo j.2 (dyadicMidpoint_mem_Ioo (by positivity)),
    walsh_on_dyadicIoo i.2 (dyadicMidpoint_mem_Ioo (by positivity))]
  refine Finset.prod_bij (fun p _ ↦ k - 1 - p) ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_range] at hp ⊢; omega
  · intro p₁ hp₁ p₂ hp₂ h; rw [Finset.mem_range] at hp₁ hp₂; omega
  · intro q hq; rw [Finset.mem_range] at hq
    exact ⟨k - 1 - q, Finset.mem_range.mpr (by omega), by omega⟩
  · intro p hp
    rw [Finset.mem_range] at hp
    have hsub : k - 1 - (k - 1 - p) = p := by omega
    rw [hsub, Bool.and_comm]

/-- Orthogonality of the Walsh operational matrix `T_W T_Wᵀ = m I` (`m = 2^k`, `main.tex:187`). -/
theorem walshMatrix_mul_transpose (k : ℕ) :
    walshMatrix k * (walshMatrix k)ᵀ =
      ((2 ^ k : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) := by
  ext i l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, walshMatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hsum :
      ∑ j : Fin (2 ^ k), walsh i.1 (dyadicMidpoint (2 ^ k) j.1) *
          walsh l.1 (dyadicMidpoint (2 ^ k) j.1) =
      ∑ j ∈ Finset.range (2 ^ k), walsh (i.1 ^^^ l.1) (dyadicMidpoint (2 ^ k) j) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ walsh i.1 (dyadicMidpoint (2 ^ k) j) *
      walsh l.1 (dyadicMidpoint (2 ^ k) j))]
    refine Finset.sum_congr rfl fun j _ ↦ walsh_midpoint_mul i.2 l.2
  rw [hsum, sum_walsh_midpoint (Nat.xor_lt_two_pow i.2 l.2)]
  have hiff : i.1 ^^^ l.1 = 0 ↔ i = l := by
    rw [nat_xor_eq_zero_iff, Fin.ext_iff]
  by_cases hil : i = l
  · subst hil
    simp [Nat.xor_self]
  · have hne : i.1 ^^^ l.1 ≠ 0 := mt hiff.mp hil
    simp [hil, hne]

lemma walshMatrix_mul_self (k : ℕ) :
    walshMatrix k * walshMatrix k =
      ((2 ^ k : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) := by
  conv_lhs => rhs; rw [← walshMatrix_transpose k]
  exact walshMatrix_mul_transpose k

/-! ### Section 3: Block Pulse Function properties and Theorem 3.2 -/

lemma blockPulse_eq_one_of_mem {m i : ℕ} {t : ℝ}
    (ht : t ∈ Ico ((i : ℝ) / (m : ℝ)) (((i + 1 : ℕ) : ℝ) / (m : ℝ))) :
    blockPulse m i t = 1 := by
  rw [blockPulse_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

lemma blockPulse_eq_zero_of_notMem {m i : ℕ} {t : ℝ}
    (ht : t ∉ Ico ((i : ℝ) / (m : ℝ)) (((i + 1 : ℕ) : ℝ) / (m : ℝ))) :
    blockPulse m i t = 0 := by
  rw [blockPulse_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ht

lemma blockPulse_eq_zero_of_ne {m i j : ℕ} (hm : 0 < m) (hij : i ≠ j) {t : ℝ}
    (ht : t ∈ Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ))) :
    blockPulse m i t = 0 := by
  apply blockPulse_eq_zero_of_notMem
  intro hi
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rcases lt_or_gt_of_ne hij with h | h
  · have hle : ((i + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (j : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) hm'.le
    linarith [hi.2, ht.1]
  · have hle : ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (i : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) hm'.le
    linarith [ht.2, hi.1]

/-- Disjointness of Block Pulse Functions (`main.tex:143`): `φ_i(t) φ_j(t) = 0` for `i ≠ j`. -/
theorem blockPulse_mul_of_ne {m i j : ℕ} (hij : i ≠ j) (t : ℝ) :
    blockPulse m i t * blockPulse m j t = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · by_cases hj : t ∈ Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ))
    · rw [blockPulse_eq_zero_of_ne hm hij hj, zero_mul]
    · rw [blockPulse_eq_zero_of_notMem hj, mul_zero]

lemma blockPulse_mul_self (m i : ℕ) (t : ℝ) :
    blockPulse m i t * blockPulse m i t = blockPulse m i t := by
  rw [blockPulse_def]; split_ifs <;> norm_num

/-- Partition of unity for Block Pulse Functions on `[0, 1)` (`main.tex:143`). -/
theorem sum_blockPulse_eq_one {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∑ i ∈ Finset.range m, blockPulse m i t = 1 := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set j : ℕ := ⌊t * (m : ℝ)⌋₊
  have hj_lt : j < m := by
    have htm : t * (m : ℝ) < (m : ℝ) := by nlinarith [ht.2]
    exact (Nat.floor_lt (mul_nonneg ht.1 hm'.le)).mpr htm
  have hj_mem : t ∈ Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    constructor
    · rw [div_le_iff₀ hm']
      exact Nat.floor_le (mul_nonneg ht.1 hm'.le)
    · rw [lt_div_iff₀ hm']
      push_cast
      exact Nat.lt_floor_add_one (t * (m : ℝ))
  rw [Finset.sum_eq_single j]
  · exact blockPulse_eq_one_of_mem hj_mem
  · intro i _ hij; exact blockPulse_eq_zero_of_ne hm hij hj_mem
  · intro h; exact absurd (Finset.mem_range.mpr hj_lt) h

/-- First BPF vector identity (`main.tex:146`): `Φ(t) Φ(t)ᵀ X = diag(X) Φ(t)`. -/
theorem bpfVec_outer_mulVec (m : ℕ) (X : Fin m → ℝ) (t : ℝ) :
    (Matrix.of fun i j ↦ bpfVec m t i * bpfVec m t j) *ᵥ X =
      Matrix.diagonal X *ᵥ bpfVec m t := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, bpfVec_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · rw [blockPulse_mul_self]; ring
  · intro j _ hji
    rw [blockPulse_mul_of_ne (fun h ↦ hji (Fin.ext h.symm)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Second BPF vector identity (`main.tex:146`): `Φ(t)ᵀ A Φ(t) = diag(A)ᵀ Φ(t)`. -/
theorem bpfVec_quadForm (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    dotProduct (bpfVec m t) (A *ᵥ bpfVec m t) = dotProduct (Matrix.diag A) (bpfVec m t) := by
  simp only [dotProduct, Matrix.mulVec, bpfVec_apply, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [mul_left_comm, blockPulse_mul_self]
  · intro j _ hji
    have hmul : blockPulse m i t * (A i j * blockPulse m j t) =
        A i j * (blockPulse m i t * blockPulse m j t) := by ring
    rw [hmul, blockPulse_mul_of_ne (fun h ↦ hji (Fin.ext h.symm)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Orthogonality of Block Pulse Functions (`main.tex:143`):
`∫₀¹ φ_i(t) φ_j(t) dt = (1 / m) δ_{ij}` for `i, j < m`. -/
theorem integral_blockPulse_mul {m i j : ℕ} (hi : i < m) (hj : j < m) :
    ∫ t in (0 : ℝ)..1, blockPulse m i t * blockPulse m j t =
      if i = j then (1 : ℝ) / (m : ℝ) else 0 := by
  split_ifs with hij
  · subst hij
    have hm : 0 < m := Nat.zero_lt_of_lt hi
    have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hcongr : (fun t ↦ blockPulse m i t * blockPulse m i t) =
        (Ico ((i : ℝ) / (m : ℝ)) (((i + 1 : ℕ) : ℝ) / (m : ℝ))).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      rw [blockPulse_mul_self, blockPulse_def, Set.indicator_apply]
      rfl
    have hle : (i : ℝ) / (m : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hm'.le
    have h0 : (0 : ℝ) ≤ (i : ℝ) / (m : ℝ) := by positivity
    have h1 : ((i + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm']; exact_mod_cast hi
    rw [hcongr, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← integral_Ico_eq_integral_Ioc, setIntegral_indicator measurableSet_Ico,
      Set.inter_eq_self_of_subset_right (Set.Ico_subset_Ico h0 h1),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    push_cast
    field_simp
    ring
  · simp [blockPulse_mul_of_ne hij]

/-- **Theorem 3.2** (`main.tex:174-176`): for `m = 2^k` and any sample points
`η_j ∈ (j/m, (j+1)/m)`, the transformation matrix `T_W = [w_i(η_j)]` equals the canonical
midpoint matrix `walshMatrix k`. -/
theorem walshMatrixAt_eq_walshMatrix (k : ℕ) (η : Fin (2 ^ k) → ℝ)
    (hη : ∀ j : Fin (2 ^ k),
      η j ∈ Ioo ((j.1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    walshMatrixAt (2 ^ k) η = walshMatrix k := by
  ext i j
  simp only [walshMatrixAt_apply, walshMatrix_apply]
  exact walsh_const_on_dyadicIoo i.2 (hη j)

/-- **Theorem 3.2** (`main.tex:174-176`): on every open dyadic subinterval
`(j / 2^k, (j + 1) / 2^k)` (`j < 2^k`), the Walsh vector satisfies `W(t) = T_W Φ(t)`. -/
theorem walshVec_eq_walshMatrix_mulVec_bpfVec (k : ℕ) {j : ℕ} (hj : j < 2 ^ k) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    walshVec (2 ^ k) t = walshMatrix k *ᵥ bpfVec (2 ^ k) t := by
  ext i
  simp only [walshVec_apply, Matrix.mulVec, dotProduct, walshMatrix_apply, bpfVec_apply]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · rw [blockPulse_eq_one_of_mem ⟨ht.1.le, ht.2⟩, mul_one]
    exact walsh_const_on_dyadicIoo i.2 ht
  · intro l _ hlj
    rw [blockPulse_eq_zero_of_ne (by positivity) (fun h ↦ hlj (Fin.ext h)) ⟨ht.1.le, ht.2⟩,
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Inverse relation (`main.tex:187`): on every open dyadic subinterval `(j / 2^k, (j + 1) / 2^k)`
(`j < 2^k`), `Φ(t) = (1 / m) T_W W(t)` (`m = 2^k`). -/
theorem bpfVec_eq_inv_smul_walshMatrix_mulVec_walshVec (k : ℕ) {j : ℕ} (hj : j < 2 ^ k) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    bpfVec (2 ^ k) t = ((2 ^ k : ℝ)⁻¹) • (walshMatrix k *ᵥ walshVec (2 ^ k) t) := by
  rw [walshVec_eq_walshMatrix_mulVec_bpfVec k hj ht, Matrix.mulVec_mulVec, walshMatrix_mul_self,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have hinv : ((2 ^ k : ℝ)⁻¹) * ((2 ^ k : ℕ) : ℝ) = 1 := by
    push_cast; exact inv_mul_cancel₀ (by positivity)
  rw [hinv, one_smul]

/-! ### Interval integration splitting and Orthonormality (Section 2) -/

/-- Splitting `∫₀¹ g(t) dt` across the `m` uniform subintervals `[j/m, (j+1)/m]`. -/
lemma intervalIntegral_unit_eq_sum_dyadic {m : ℕ} (hm : 0 < m) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ t in (0 : ℝ)..1, g t =
      ∑ j ∈ Finset.range m, ∫ t in ((j : ℝ) / (m : ℝ))..(((j + 1 : ℕ) : ℝ) / (m : ℝ)), g t := by
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ ↦ (j : ℝ) / (m : ℝ)) (n := m) (f := g) (μ := volume) (fun j hj ↦ by
      apply hg.mono_set
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),
        Set.uIcc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j)
          (by positivity))]
      intro x hx
      refine ⟨le_trans (by positivity) hx.1, le_trans hx.2 ?_⟩
      rw [div_le_one (Nat.cast_pos.mpr hm)]
      exact_mod_cast hj)
  have h0 : ((0 : ℕ) : ℝ) / (m : ℝ) = 0 := by rw [Nat.cast_zero, zero_div]
  have h1 : (m : ℝ) / (m : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hm.ne')
  rw [h0, h1] at hsplit
  exact hsplit.symm

/-- Measurability and integrability of `walsh n` on `[0, 1]`. -/
lemma measurable_signReal : Measurable signReal := by
  have h : signReal = fun x ↦ if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0 :=
    funext signReal_def
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

lemma measurable_rademacher (i : ℕ) : Measurable (rademacher i) := by
  rcases i with _ | i
  · have h : rademacher 0 = fun _ ↦ 1 := funext rademacher_zero
    rw [h]; exact measurable_const
  · have h : rademacher (i + 1) =
        fun t ↦ signReal (Real.sin ((2 : ℝ) ^ (i + 1) * Real.pi * t)) :=
      funext (rademacher_succ i)
    rw [h]
    exact measurable_signReal.comp (Real.continuous_sin.measurable.comp
      (measurable_const.mul measurable_id))

lemma measurable_walsh (n : ℕ) : Measurable (walsh n) := by
  have h : walsh n = fun t ↦
      ∏ p ∈ Finset.range (Nat.log2 n + 1), if n.testBit p then rademacher (p + 1) t else 1 :=
    funext (walsh_def n)
  rw [h]
  refine Finset.measurable_prod _ fun p _ ↦ ?_
  split_ifs
  · exact measurable_rademacher (p + 1)
  · exact measurable_const

lemma intervalIntegrable_walsh (n : ℕ) (a b : ℝ) : IntervalIntegrable (walsh n) volume a b := by
  have h1 : IntegrableOn (walsh n) (Ioc a b) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (measurable_walsh n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by simpa using abs_walsh_le_one n t)
  have h2 : IntegrableOn (walsh n) (Ioc b a) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (measurable_walsh n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by simpa using abs_walsh_le_one n t)
  exact ⟨h1, h2⟩

lemma intervalIntegrable_walsh_mul (i j : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ walsh i t * walsh j t) volume a b := by
  have hbdd : ∀ t, ‖walsh i t * walsh j t‖ ≤ (1 : ℝ) := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    calc |walsh i t| * |walsh j t| ≤ 1 * 1 :=
          mul_le_mul (abs_walsh_le_one i t) (abs_walsh_le_one j t) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hm : Measurable (fun t ↦ walsh i t * walsh j t) :=
    (measurable_walsh i).mul (measurable_walsh j)
  exact ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall hbdd),
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall hbdd)⟩

lemma intervalIntegrable_mul_walsh {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (n : ℕ) : IntervalIntegrable (fun t ↦ f t * walsh n t) volume a b := by
  have hle : ∀ t, ‖f t * walsh n t‖ ≤ ‖f t‖ := fun t ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_walsh_le_one n t)
  exact ⟨hf.1.norm.mono'
      (hf.1.aestronglyMeasurable.mul (measurable_walsh n).aestronglyMeasurable)
      (Filter.Eventually.of_forall hle),
    hf.2.norm.mono'
      (hf.2.aestronglyMeasurable.mul (measurable_walsh n).aestronglyMeasurable)
      (Filter.Eventually.of_forall hle)⟩

lemma integral_walsh_on_dyadic {n k j : ℕ} (hn : n < 2 ^ k) :
    ∫ t in ((j : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
      walsh n t = ((2 ^ k : ℝ)⁻¹) * walsh n (dyadicMidpoint (2 ^ k) j) := by
  have hle : (j : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  have hcongr : Set.EqOn (walsh n) (fun _ ↦ walsh n (dyadicMidpoint (2 ^ k) j))
      (Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :=
    fun t ht ↦ walsh_const_on_dyadicIoo hn ht
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul]
  congr 1
  push_cast
  field_simp
  ring

/-- **Orthonormality of Walsh Functions** (`main.tex:90-95`):
`∫₀¹ w_i(t) w_j(t) dt = 1` if `i = j` and `0` otherwise. -/
theorem integral_walsh_mul_walsh (i j : ℕ) :
    ∫ t in (0 : ℝ)..1, walsh i t * walsh j t = if i = j then 1 else 0 := by
  set k : ℕ := max (Nat.log2 i + 1) (Nat.log2 j + 1)
  have hi : i < 2 ^ k := by
    by_cases h0 : i = 0
    · subst h0; positivity
    · exact lt_of_lt_of_le ((Nat.log2_lt h0).mp (Nat.lt_succ_self _))
        (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hj : j < 2 ^ k := by
    by_cases h0 : j = 0
    · subst h0; positivity
    · exact lt_of_lt_of_le ((Nat.log2_lt h0).mp (Nat.lt_succ_self _))
        (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  rw [intervalIntegral_unit_eq_sum_dyadic (m := 2 ^ k) (by positivity)
    (intervalIntegrable_walsh_mul i j 0 1)]
  have hterm : ∀ l ∈ Finset.range (2 ^ k),
      ∫ t in ((l : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((l + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
        walsh i t * walsh j t =
      ((2 ^ k : ℝ)⁻¹) * walsh (i ^^^ j) (dyadicMidpoint (2 ^ k) l) := by
    intro l _
    have hle : (l : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ l) (by positivity)
    have h1 :
        ∫ t in ((l : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((l + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
          walsh i t * walsh j t =
        ∫ t in ((l : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((l + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
          walsh (i ^^^ j) t := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ walsh_mul_on_dyadicIoo hi hj ht
    rw [h1, integral_walsh_on_dyadic (Nat.xor_lt_two_pow hi hj)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_walsh_midpoint (Nat.xor_lt_two_pow hi hj)]
  have hiff : i ^^^ j = 0 ↔ i = j := nat_xor_eq_zero_iff i j
  by_cases hij : i = j
  · subst hij
    simp only [Nat.xor_self, ↓reduceIte]
    exact inv_mul_cancel₀ (by positivity)
  · have hne : i ^^^ j ≠ 0 := mt hiff.mp hij
    simp [hij, hne]

/-! ### Matrix forms (Equations (2)–(3)) and dyadic-cell averages -/

lemma walshCoeff_eq_walshMatrix_mulVec {k : ℕ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (i : Fin (2 ^ k)) :
    walshCoeff f i.1 = (walshMatrix k *ᵥ bpfSubintVec (2 ^ k) f) i := by
  rw [walshCoeff_def]
  have hint := intervalIntegrable_mul_walsh hf i.1
  rw [intervalIntegral_unit_eq_sum_dyadic (m := 2 ^ k) (by positivity) hint]
  simp only [Matrix.mulVec, dotProduct, walshMatrix_apply, bpfSubintVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    walsh i.1 (dyadicMidpoint (2 ^ k) j) *
      ∫ s in ((j : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)), f s)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : (j : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hcongr : Set.EqOn (fun t ↦ f t * walsh i.1 t)
      (fun t ↦ walsh i.1 (dyadicMidpoint (2 ^ k) j) * f t)
      (Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) := fun t ht ↦ by
    dsimp only
    rw [walsh_const_on_dyadicIoo i.2 ht, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]

/-- **Equation (2)** (`main.tex:107-115`): matrix form of the `m`-term Walsh approximation
`f_m(t) = Fᵀ T_W W(t)` (`m = 2^k`). -/
theorem walshApprox_eq_dotProduct {k : ℕ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (t : ℝ) :
    walshApprox (2 ^ k) f t =
      dotProduct (bpfSubintVec (2 ^ k) f) (walshMatrix k *ᵥ walshVec (2 ^ k) t) := by
  rw [walshApprox_def, ← Fin.sum_univ_eq_sum_range (fun i ↦ walshCoeff f i * walsh i t)]
  have h1 : ∑ i : Fin (2 ^ k), walshCoeff f i.1 * walsh i.1 t =
      dotProduct (walshMatrix k *ᵥ bpfSubintVec (2 ^ k) f) (walshVec (2 ^ k) t) := by
    simp only [dotProduct, walshVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [walshCoeff_eq_walshMatrix_mulVec hf i]
  rw [h1, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm,
    ← Matrix.mulVec_transpose, walshMatrix_transpose]

/-- Dyadic-cell average identity: on `(j / 2^k, (j + 1) / 2^k)` (`j < 2^k`), the `2^k`-term
Walsh approximation equals the subinterval average `2^k ∫_{j/2^k}^{(j+1)/2^k} f(s) ds`. -/
theorem walshApprox_eq_dyadic_avg {k j : ℕ} (hj : j < 2 ^ k) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    walshApprox (2 ^ k) f t =
      ((2 ^ k : ℕ) : ℝ) *
        ∫ s in ((j : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)), f s := by
  rw [walshApprox_eq_dotProduct hf t, walshVec_eq_walshMatrix_mulVec_bpfVec k hj ht,
    Matrix.mulVec_mulVec, walshMatrix_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, bpfSubintVec_apply, bpfVec_apply]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · rw [blockPulse_eq_one_of_mem ⟨ht.1.le, ht.2⟩, mul_one]
  · intro l _ hlj
    rw [blockPulse_eq_zero_of_ne (by positivity) (fun h ↦ hlj (Fin.ext h)) ⟨ht.1.le, ht.2⟩,
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
      have : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
          Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | @insert b t hb iht =>
          intro hft
          simp only [Finset.sum_insert hb]
          exact (hft b (Finset.mem_insert_self b t)).add
            (iht fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))
      exact this s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

lemma walshCoeff2D_eq_walshMatrix_mul {k : ℕ} {K : ℝ → ℝ → ℝ}
    (hK_inner : ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun t ↦ K s t) volume 0 1)
    (hK_outer : ∀ j : ℕ, j < 2 ^ k → IntervalIntegrable
      (fun s ↦ ∫ t in ((j : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
        K s t) volume 0 1)
    (i l : Fin (2 ^ k)) :
    walshCoeff2D K i.1 l.1 =
      (walshMatrix k * bpfSubintMatrix (2 ^ k) K * walshMatrix k) i l := by
  rw [walshCoeff2D_def]
  have hinner : ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..1, K s t * walsh i.1 s * walsh l.1 t) =
        ∑ b : Fin (2 ^ k), walsh l.1 (dyadicMidpoint (2 ^ k) b.1) *
          (walsh i.1 s *
            ∫ t in ((b.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((b.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
              K s t) := by
    intro s hs
    have hrew : (fun t ↦ K s t * walsh i.1 s * walsh l.1 t) =
        fun t ↦ walsh i.1 s * (K s t * walsh l.1 t) := funext fun t ↦ by ring
    rw [hrew, intervalIntegral.integral_const_mul]
    have hcoeff := walshCoeff_eq_walshMatrix_mulVec (k := k) (hK_inner s hs) l
    rw [walshCoeff_def] at hcoeff
    rw [hcoeff]
    simp only [Matrix.mulVec, dotProduct, walshMatrix_apply, bpfSubintVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have houter_congr :
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, K s t * walsh i.1 s * walsh l.1 t) =
      ∫ s in (0 : ℝ)..1, ∑ b : Fin (2 ^ k), walsh l.1 (dyadicMidpoint (2 ^ k) b.1) *
        (walsh i.1 s *
          ∫ t in ((b.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((b.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
            K s t) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    exact hinner s hs
  rw [houter_congr, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_finset_sum_real]
  · simp only [Matrix.mul_apply, walshMatrix_apply, bpfSubintMatrix_apply]
    have hterm : ∀ b : Fin (2 ^ k),
        (∫ s in Ioc (0 : ℝ) 1, walsh l.1 (dyadicMidpoint (2 ^ k) b.1) *
          (walsh i.1 s *
            ∫ t in ((b.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((b.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
              K s t)) =
        (∑ a : Fin (2 ^ k), walsh i.1 (dyadicMidpoint (2 ^ k) a.1) *
          ∫ s in ((a.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((a.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
            ∫ t in ((b.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((b.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
              K s t) * walsh l.1 (dyadicMidpoint (2 ^ k) b.1) := by
      intro b
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_const_mul, mul_comm]
      congr 1
      have hcomm :
          (fun s ↦ walsh i.1 s *
            ∫ t in ((b.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((b.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
              K s t) =
          fun s ↦
            (∫ t in ((b.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((b.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
              K s t) * walsh i.1 s := funext fun s ↦ mul_comm _ _
      rw [hcomm]
      have hc := walshCoeff_eq_walshMatrix_mulVec (k := k) (hK_outer b.1 b.2) i
      rw [walshCoeff_def] at hc
      simpa [Matrix.mulVec, dotProduct, walshMatrix_apply, bpfSubintVec_apply] using hc
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hterm b]
    congr 1
    have hsym := congrFun (congrFun (walshMatrix_transpose k) b) l
    simpa [Matrix.transpose_apply, walshMatrix_apply] using hsym
  · intro b _
    have hmul := (intervalIntegrable_mul_walsh (hK_outer b.1 b.2) i.1).1
    have hmul' : IntegrableOn (fun s ↦ walsh i.1 s *
        ∫ t in ((b.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((b.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
          K s t) (Ioc 0 1) volume := by
      simpa [mul_comm] using hmul
    exact hmul'.const_mul _

/-- **Equation (3)** (`main.tex:122-125`): matrix quadratic form of the 2D Walsh approximation
`k_m(s, t) = W(s)ᵀ T_W K T_W W(t) = W(t)ᵀ T_W Kᵀ T_W W(s)` (`m = 2^k`). -/
theorem walshApprox2D_eq_quadForm {k : ℕ} {K : ℝ → ℝ → ℝ}
    (hK_inner : ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun t ↦ K s t) volume 0 1)
    (hK_outer : ∀ j : ℕ, j < 2 ^ k → IntervalIntegrable
      (fun s ↦ ∫ t in ((j : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
        K s t) volume 0 1)
    (s t : ℝ) :
    walshApprox2D (2 ^ k) K s t =
      dotProduct (walshVec (2 ^ k) s)
        ((walshMatrix k * bpfSubintMatrix (2 ^ k) K * walshMatrix k) *ᵥ walshVec (2 ^ k) t) ∧
    walshApprox2D (2 ^ k) K s t =
      dotProduct (walshVec (2 ^ k) t)
        ((walshMatrix k * (bpfSubintMatrix (2 ^ k) K)ᵀ * walshMatrix k) *ᵥ walshVec (2 ^ k) s) := by
  have h1 : walshApprox2D (2 ^ k) K s t =
      dotProduct (walshVec (2 ^ k) s)
        ((walshMatrix k * bpfSubintMatrix (2 ^ k) K * walshMatrix k) *ᵥ walshVec (2 ^ k) t) := by
    rw [walshApprox2D_def, ← Fin.sum_univ_eq_sum_range]
    simp only [dotProduct, Matrix.mulVec, walshVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [walshCoeff2D_eq_walshMatrix_mul hK_inner hK_outer i l]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
  congr 2
  simp only [Matrix.transpose_mul, walshMatrix_transpose, Matrix.mul_assoc]

/-- 2D dyadic-cell average identity: on `(a/2^k, (a+1)/2^k) × (b/2^k, (b+1)/2^k)`, the 2D Walsh
approximation `k_m(x, y)` equals
`(2^k)² ∫_{a/2^k}^{(a+1)/2^k} ∫_{b/2^k}^{(b+1)/2^k} k(s, t) dt ds`. -/
theorem walshApprox2D_eq_dyadic_avg {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    {K : ℝ → ℝ → ℝ}
    (hK_inner : ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun t ↦ K s t) volume 0 1)
    (hK_outer : ∀ j : ℕ, j < 2 ^ k → IntervalIntegrable
      (fun s ↦ ∫ t in ((j : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
        K s t) volume 0 1)
    {x y : ℝ}
    (hx : x ∈ Ioo ((a : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((a + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)))
    (hy : y ∈ Ioo ((b : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((b + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    walshApprox2D (2 ^ k) K x y =
      (((2 ^ k : ℕ) : ℝ) ^ 2) *
        ∫ s in ((a : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((a + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
          ∫ t in ((b : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((b + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
            K s t := by
  rw [(walshApprox2D_eq_quadForm hK_inner hK_outer x y).1,
    walshVec_eq_walshMatrix_mulVec_bpfVec k ha hx,
    walshVec_eq_walshMatrix_mulVec_bpfVec k hb hy]
  have hmul :
      (walshMatrix k * bpfSubintMatrix (2 ^ k) K * walshMatrix k) *ᵥ
        (walshMatrix k *ᵥ bpfVec (2 ^ k) y) =
      ((2 ^ k : ℕ) : ℝ) •
        (walshMatrix k *ᵥ (bpfSubintMatrix (2 ^ k) K *ᵥ bpfVec (2 ^ k) y)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, walshMatrix_mul_self,
      Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  rw [hmul, dotProduct_smul, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.mulVec_transpose, walshMatrix_transpose, walshMatrix_mul_self,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
  congr 1
  simp only [dotProduct, Matrix.mulVec, bpfVec_apply, bpfSubintMatrix_apply]
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · rw [blockPulse_eq_one_of_mem ⟨hx.1.le, hx.2⟩, one_mul, Finset.sum_eq_single ⟨b, hb⟩]
    · rw [blockPulse_eq_one_of_mem ⟨hy.1.le, hy.2⟩, mul_one]
    · intro l _ hlb
      rw [blockPulse_eq_zero_of_ne (by positivity) (fun h ↦ hlb (Fin.ext h)) ⟨hy.1.le, hy.2⟩,
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hla
    rw [blockPulse_eq_zero_of_ne (by positivity) (fun h ↦ hla (Fin.ext h)) ⟨hx.1.le, hx.2⟩,
      zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Section 2 Completeness: Parseval's identity in `L²([0, 1))` -/

private def walshL2 (i : ℕ) : Lp ℝ 2 (volume.restrict (Ico (0 : ℝ) 1)) :=
  (MemLp.of_bound (measurable_walsh i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun t ↦ by simpa using abs_walsh_le_one i t)).toLp (walsh i)

private lemma inner_walshL2 (f : Lp ℝ 2 (volume.restrict (Ico (0 : ℝ) 1))) (i : ℕ) :
    inner ℝ f (walshL2 i) = walshCoeff (fun t ↦ f t) i := by
  rw [L2.inner_def, walshCoeff_def, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Ico_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [(MemLp.coeFn_toLp (MemLp.of_bound (measurable_walsh i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun t ↦ by simpa using abs_walsh_le_one i t)))] with t ht
  simp only [walshL2, RCLike.inner_apply, conj_trivial]
  rw [ht, mul_comm]

private lemma orthonormal_walshL2 : Orthonormal ℝ walshL2 := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_walshL2, walshCoeff_def, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Ico_eq_integral_Ioc]
  have hcongr : ∫ t in Ico (0 : ℝ) 1, (walshL2 i : ℝ → ℝ) t * walsh j t =
      ∫ t in Ico (0 : ℝ) 1, walsh i t * walsh j t := by
    refine integral_congr_ae ?_
    filter_upwards [(MemLp.coeFn_toLp (MemLp.of_bound (measurable_walsh i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ by simpa using abs_walsh_le_one i t)))] with t ht
    simp only [walshL2] at ht ⊢
    rw [ht]
  rw [hcongr, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact integral_walsh_mul_walsh i j

/-- **Completeness of Walsh Functions (Parseval's Identity)** (`main.tex:96-101`):
for every `f ∈ L²([0, 1))`, `∑_{i=0}^∞ f_i² = ∫₀¹ f(t)² dt` where `f_i = ∫₀¹ f(t) w_i(t) dt`. -/
theorem hasSum_sq_walshCoeff {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) 1))) :
    HasSum (fun i ↦ (walshCoeff f i) ^ 2) (∫ t in Ico (0 : ℝ) 1, (f t) ^ 2) := by
  have hdense : (Submodule.span ℝ (Set.range walshL2)).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro g hg
    have hcoeff0 : ∀ i : ℕ, walshCoeff (fun t ↦ g t) i = 0 := fun i ↦ by
      rw [← inner_walshL2, real_inner_comm]
      have hmem : walshL2 i ∈ (Submodule.span ℝ (Set.range walshL2)).topologicalClosure :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
      exact (Submodule.mem_orthogonal _ _).mp hg (walshL2 i) hmem
    have hg_Ico : IntegrableOn (fun t ↦ (g : ℝ → ℝ) t) (Ico (0 : ℝ) 1) volume :=
      (Lp.memLp g).integrable one_le_two
    have hg_Icc : IntegrableOn (fun t ↦ (g : ℝ → ℝ) t) (Icc (0 : ℝ) 1) volume :=
      hg_Ico.congr_set_ae Ico_ae_eq_Icc.symm
    have hg_int : IntervalIntegrable (fun t ↦ (g : ℝ → ℝ) t) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hg_Ico.congr_set_ae Ico_ae_eq_Ioc.symm
    have hdyadic : ∀ (k j : ℕ), j < 2 ^ k →
        ∫ s in ((j : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
          (g : ℝ → ℝ) s = 0 := by
      intro k j hj
      have hW0 : walshApprox (2 ^ k) (fun t ↦ g t) (dyadicMidpoint (2 ^ k) j) = 0 := by
        rw [walshApprox_def]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoeff0 i, zero_mul]
      rw [walshApprox_eq_dyadic_avg hj hg_int (dyadicMidpoint_mem_Ioo (by positivity))] at hW0
      exact (mul_eq_zero.mp hW0).resolve_left (by positivity)
    have hprim_dyadic : ∀ (k j : ℕ), j ≤ 2 ^ k →
        ∫ s in (0 : ℝ)..((j : ℝ) / ((2 ^ k : ℕ) : ℝ)), (g : ℝ → ℝ) s = 0 := by
      intro k j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep :
            ∫ s in (0 : ℝ)..(((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)), (g : ℝ → ℝ) s =
            (∫ s in (0 : ℝ)..((j : ℝ) / ((2 ^ k : ℕ) : ℝ)), (g : ℝ → ℝ) s) +
              ∫ s in ((j : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
                (g : ℝ → ℝ) s := by
          symm
          apply intervalIntegral.integral_add_adjacent_intervals
          · apply hg_int.mono_set
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIcc_of_le (by positivity)]
            intro x hx
            refine ⟨hx.1, le_trans hx.2 ?_⟩
            rw [div_le_one (by positivity)]; exact_mod_cast (Nat.le_of_succ_le hj)
          · apply hg_int.mono_set
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),
              Set.uIcc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j)
                (by positivity))]
            intro x hx
            refine ⟨le_trans (by positivity) hx.1, le_trans hx.2 ?_⟩
            rw [div_le_one (by positivity)]; exact_mod_cast hj
        rw [hstep, ih (Nat.le_of_succ_le hj), hdyadic k j (Nat.lt_of_succ_le hj), add_zero]
    have hprim_all : ∀ x ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..x, (g : ℝ → ℝ) s = 0 := by
      intro x hx
      have hcont : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..y, (g : ℝ → ℝ) s) (Icc (0 : ℝ) 1) := by
        have h' := intervalIntegral.continuousOn_primitive_interval
          (a := (0 : ℝ)) (b := 1) (μ := volume)
          (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])
        rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h'
      have htend : Tendsto
          (fun k : ℕ ↦ ((⌊x * ((2 ^ k : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))
          atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
        refine ⟨k₀, fun k hk ↦ ?_⟩
        rw [Real.dist_eq]
        have hpow : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        have h1 : ((⌊x * ((2 ^ k : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ x :=
          (div_le_iff₀ hpow).mpr (Nat.floor_le (mul_nonneg hx.1 hpow.le))
        have h2 : x - ((⌊x * ((2 ^ k : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) <
            1 / ((2 ^ k : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one (x * ((2 ^ k : ℕ) : ℝ))
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpow]
          linarith
        rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
        have h2k_gt : (k : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_two_pow_self (n := k)
        have hinv : 1 / ((2 ^ k : ℕ) : ℝ) < ε := by
          rw [div_lt_iff₀ hpow]
          have : 1 / ε < ((2 ^ k : ℕ) : ℝ) :=
            lt_trans hk₀ (lt_of_le_of_lt (Nat.cast_le.mpr hk) h2k_gt)
          have := (div_lt_iff₀ hε).mp this
          linarith
        exact lt_trans h2 hinv
      have hmem : ∀ k : ℕ,
          ((⌊x * ((2 ^ k : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun k ↦ by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by positivity)]
        have : x * ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by nlinarith [hx.2]
        exact le_trans (Nat.floor_le (mul_nonneg hx.1 (by positivity))) this
      have hval : ∀ k : ℕ,
          ∫ s in (0 : ℝ)..(((⌊x * ((2 ^ k : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
            (g : ℝ → ℝ) s = 0 := fun k ↦ by
        apply hprim_dyadic k ⌊x * ((2 ^ k : ℕ) : ℝ)⌋₊
        exact Nat.floor_le_of_le (by nlinarith [hx.2])
      have hlim := (hcont x hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
          (Filter.Eventually.of_forall hmem))
      have hlim0 : Tendsto (fun k : ℕ ↦
          ∫ s in (0 : ℝ)..(((⌊x * ((2 ^ k : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
            (g : ℝ → ℝ) s) atTop (𝓝 0) := by
        simp_rw [hval]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim hlim0
    set fn : ℝ → ℝ := fun t ↦ (g : ℝ → ℝ) t
    set h : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator fn
    have hg_Ioc : IntegrableOn fn (Ioc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hg_int
    have hh_int : Integrable h volume := hg_Ioc.integrable_indicator measurableSet_Ioc
    have hh_Iic : ∀ x : ℝ, ∫ s in Iic x, h s = 0 := by
      intro x
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_comm, Set.Ioc_inter_Iic]
      by_cases hx0 : x ≤ 0
      · rw [Set.Ioc_eq_empty (not_lt.mpr (min_le_of_right_le hx0)), setIntegral_empty]
      · push Not at hx0
        have hmin0 : 0 ≤ min 1 x := le_min zero_le_one hx0.le
        rw [← intervalIntegral.integral_of_le hmin0]
        exact hprim_all (min 1 x) ⟨hmin0, min_le_left 1 x⟩
    have hh_all : ∀ s : Set ℝ, MeasurableSet s → ∫ t in s, h t = 0 := by
      intro s hs
      refine MeasurableSpace.induction_on_inter (borel_eq_generateFrom_Iic ℝ)
        isPiSystem_Iic ?_ ?_ ?_ ?_ s hs
      · simp
      · rintro t ⟨x, rfl⟩; exact hh_Iic x
      · intro t ht hzero
        have huniv : ∫ x, h x = 0 := by
          rw [integral_indicator measurableSet_Ioc,
            ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact hprim_all 1 ⟨by norm_num, le_rfl⟩
        have hadd := integral_add_compl ht hh_int
        linarith
      · intro f' hdisj hmeas hzero
        rw [integral_iUnion hmeas hdisj hh_int.integrableOn]
        simp [hzero]
    have hae0 : h =ᵐ[volume] 0 :=
      hh_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hh_all s hs
    have hg0_Ioc : fn =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (0 : ℝ → ℝ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hae0] with t ht htmem
      simpa [h, Set.indicator_of_mem htmem] using ht
    have hg0 : fn =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] (0 : ℝ → ℝ) := by
      rw [Filter.EventuallyEq, Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact hg0_Ioc
    exact Lp.ext (hg0.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ico (0 : ℝ) 1))).symm)
  set b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ico (0 : ℝ) 1))) :=
    HilbertBasis.mk orthonormal_walshL2 hdense.ge
  have hparseval := b.hasSum_inner_mul_inner (hf.toLp f) (hf.toLp f)
  have hnorm : inner ℝ (hf.toLp f) (hf.toLp f) = ∫ t in Ico (0 : ℝ) 1, (f t) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with t ht
    simp [ht, sq]
  rw [hnorm] at hparseval
  refine hparseval.congr_fun fun i ↦ ?_
  rw [HilbertBasis.coe_mk, real_inner_comm (hf.toLp f) (walshL2 i), ← sq, inner_walshL2,
    walshCoeff_def, walshCoeff_def,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

end Papers.arxiv_2305_16678

end
