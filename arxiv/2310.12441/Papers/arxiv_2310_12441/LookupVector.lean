module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengfa Liu, Hongbo Li, "Large-Plaintext
   Functional Bootstrapping in FHE with Small Bootstrapping Keys", arXiv:2310.12441 (v1),
   https://arxiv.org/abs/2310.12441. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12441.TestVector

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standard Test Polynomial Vectors and Modular-Ring Coefficient Look-Up

Explicit basis-vector and double-sum expansions for test polynomial vectors under nega-cyclicity,
the canonical `BootMMPM` test vector `stdTestRingVec` / `stdTestPolyVec`, and the general
modular-ring matrix-power action and constant-term look-up theorems over any `CommRing R` from
Section 3 of `arXiv:2310.12441v1`. All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_12441.mmpmRepMatrix_neg_mulVec_single_zero`,
  `Papers.arxiv_2310_12441.testPolyVec_zero_eq_sum_negacyclic`: explicit monomial-basis
  expansion of `Φ(-i) e_0` and repaired `(a, b)` double-sum expansion of `v_0` under
  nega-cyclicity.
- `Papers.arxiv_2310_12441.stdTestRingVec`, `Papers.arxiv_2310_12441.stdTestPolyVec`,
  `Papers.arxiv_2310_12441.testPolyVec_stdBootRep_zero_eq_stdTestPolyVec`: canonical
  `BootMMPM` test polynomial vector over `NegacyclicRing R N` and `NegacyclicField N`.
- `Papers.arxiv_2310_12441.mmpmRepMatrix_stdBootRep_mulVec_stdTestPolyVec_eq_sum`: repaired
  signed-exponent intermediate sum under `stdBootRep`.
- `Papers.arxiv_2310_12441.stdBootRingMatrix_natPow_mulVec_stdTestRingVec`,
  `Papers.arxiv_2310_12441.stdBootRingMatrix_pow_mulVec_stdTestRingVec`,
  `Papers.arxiv_2310_12441.negacyclicCoeff_stdBootRingMatrix_pow_mulVec_stdTestRingVec`,
  `Papers.arxiv_2310_12441.negacyclicCoeff_stdBootRingMatrix_pow_mulVec_of_isNegacyclic`:
  matrix-power action and constant-term look-up over any `CommRing R` and for `IsNegacyclic`.

## Source correspondence

- `Large-Plaintext.tex:1327-1391`.

## Formalization Notes

- Compiled minor omissions in `\label{equ:test-gene}` (`Large-Plaintext.tex:1341-1348`, requiring
  nega-cyclicity `v_{Nr + l} = -v_l`) and line 1378 of `\label{equ:ex}`
  (`Large-Plaintext.tex:1378`, omitting the `-1` borrow when `b < d`) are documented with
  genuine-carrier counterexamples (`counterexample_example2_test_gene_without_negacyclic`,
  `counterexample_example2_equ_ex_line1378`) and sharp repairs; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_12441

open Matrix

private lemma mulVec_sum {R m n ι : Type*} [CommSemiring R] [Fintype n]
    (A : Matrix m n R) (s : Finset ι) (g : ι → n → R) :
    A.mulVec (∑ i ∈ s, g i) = ∑ i ∈ s, A.mulVec (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Matrix.mulVec_add, ih, Finset.sum_insert hx]

private lemma zmod_add_self_half (N r : ℕ) :
    ((N * r : ℕ) : ZMod (2 * N * r)) + ((N * r : ℕ) : ZMod (2 * N * r)) = 0 := by
  rw [← Nat.cast_add, show N * r + N * r = 2 * N * r by ring, ZMod.natCast_self]

/-! ### 1. Explicit Double-Sum Expansion and Standard Test Polynomial Vector -/

/-- When `-i = a * r + b` in `ZMod (2 * N * r)`, `Φ(-i) e_0` equals
`x ^ (a * ∑_t u_t + ∑_{t ∈ Fin b} u_{b - t}) • e_b`. -/
theorem mmpmRepMatrix_neg_mulVec_single_zero {N r : ℕ} [Fact (IsPowerOfTwo N)] (hr : 0 < r)
    (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r)
    (u : Fin r → Fin (2 * N)) (hΦ : mmpmRepMatrix Φ 1 = cyclicMonomialMatrix N u)
    {i : ZMod (2 * N * r)} (a : ℕ) (b : Fin r)
    (hi : -i = (((a * r + (b : ℕ) : ℕ) : ZMod (2 * N * r)))) :
    (mmpmRepMatrix Φ (-i)).mulVec (Pi.single ⟨0, hr⟩ (1 : NegacyclicField N)) =
      ((negacyclicGen ℚ N) ^
          (a * ∑ t : Fin r, (u t : ℕ) +
            ∑ t : Fin (b : ℕ), (u ⟨(b : ℕ) - (t : ℕ), by omega⟩ : ℕ))) •
        Pi.single b (1 : NegacyclicField N) := by
  rw [hi, mmpmRepMatrix_natCast, hΦ]
  exact cyclicMonomialMatrix_pow_mulVec_single_zero N hr u a b

/-- Genuine-carrier counterexample showing the `(a, b)` double-sum identity for `testPolyVec` at
`0` fails without nega-cyclicity `v_{Nr + l} = -v_l` (`N = 2`, `r = 1`, `Φ = stdBootRep 2 1`,
`v = Pi.single 3 1`). -/
theorem counterexample_example2_test_gene_without_negacyclic :
    let _ : Fact (IsPowerOfTwo 2) := ⟨isPowerOfTwo_two⟩
    let v : ZMod (2 * 2 * 1) → ℚ := Pi.single 3 1
    let u := stdBootExponents 2 1
    testPolyVec Nat.zero_lt_one (stdBootRep 2 1) v 0 ≠
      ∑ a : Fin 2, ∑ b : Fin 1,
        v (-(((a : ℕ) * 1 + (b : ℕ) : ℕ) : ZMod (2 * 2 * 1))) •
          (((negacyclicGen ℚ 2) ^
              ((a : ℕ) * ∑ t : Fin 1, (u t : ℕ) +
                ∑ t : Fin (b : ℕ), (u ⟨(b : ℕ) - (t : ℕ), by omega⟩ : ℕ))) •
            Pi.single b (1 : NegacyclicField 2)) := by
  intro _ v u heq
  have h0 := congrFun heq 0
  have hv0 : v 0 = 0 := by decide
  have hv1 : v 1 = 0 := by decide
  have hlhs : testPolyVec Nat.zero_lt_one (stdBootRep 2 1) v 0 0 = 0 := by
    rw [testPolyVec_def, Fin.sum_univ_two]
    simp [hv0, hv1]
  rw [hlhs, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one] at h0
  have hv0' : v (-(((0 : ℕ) * 1 + 0 : ℕ) : ZMod (2 * 2 * 1))) = 0 := by decide
  have hv1' : v (-(((1 : ℕ) * 1 + 0 : ℕ) : ZMod (2 * 2 * 1))) = 1 := by decide
  have hu0 : (u 0 : ℕ) = 1 := by dsimp [u]; rw [stdBootExponents_def]; rfl
  simp only [Fin.val_zero, Fin.val_one, hv0', hv1', zero_smul, one_smul, zero_add,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_one, hu0, mul_one, pow_one,
    Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at h0
  exact negacyclicFieldGen_pow_ne_zero 2 1 (by simpa using h0.symm)

/-- Under nega-cyclicity `v_{Nr + l} = -v_l`, `testPolyVec hr Φ v 0` equals the `(a, b)` double
sum over `Fin N × Fin r`. -/
theorem testPolyVec_zero_eq_sum_negacyclic {N r : ℕ} [hN : Fact (IsPowerOfTwo N)] (hr : 0 < r)
    (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r)
    (u : Fin r → Fin (2 * N)) (hΦ : mmpmRepMatrix Φ 1 = cyclicMonomialMatrix N u)
    (hu : orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) = 2 * N)
    {v : ZMod (2 * N * r) → ℚ}
    (hv : ∀ l : Fin (N * r), v ((N * r : ℕ) + (l : ℕ)) = -v (l : ℕ)) :
    testPolyVec hr Φ v 0 =
      ∑ a : Fin N, ∑ b : Fin r,
        v (-(((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) •
          (((negacyclicGen ℚ N) ^
              ((a : ℕ) * ∑ t : Fin r, (u t : ℕ) +
                ∑ t : Fin (b : ℕ), (u ⟨(b : ℕ) - (t : ℕ), by omega⟩ : ℕ))) •
            Pi.single b (1 : NegacyclicField N)) := by
  have hNr : 0 < N * r := Nat.mul_pos hN.out.pos hr
  let e0 : Fin r → NegacyclicField N := Pi.single ⟨0, hr⟩ 1
  let prodEquiv : Fin N × Fin r ≃ Fin (N * r) :=
    { toFun := fun ⟨a, b⟩ ↦ ⟨(a : ℕ) * r + (b : ℕ), by nlinarith [a.isLt, b.isLt]⟩
      invFun := fun m ↦ (⟨(m : ℕ) / r, (Nat.div_lt_iff_lt_mul hr).mpr m.isLt⟩,
        ⟨(m : ℕ) % r, Nat.mod_lt _ hr⟩)
      left_inv := fun ⟨a, b⟩ ↦ by
        ext <;> dsimp
        · rw [mul_comm (a : ℕ) r, Nat.mul_add_div hr, Nat.div_eq_of_lt b.isLt, add_zero]
        · rw [mul_comm (a : ℕ) r, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      right_inv := fun m ↦ by ext; dsimp; rw [mul_comm, Nat.div_add_mod] }
  have hrhs : (∑ a : Fin N, ∑ b : Fin r,
      v (-(((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) •
        (((negacyclicGen ℚ N) ^
            ((a : ℕ) * ∑ t : Fin r, (u t : ℕ) +
              ∑ t : Fin (b : ℕ), (u ⟨(b : ℕ) - (t : ℕ), by omega⟩ : ℕ))) •
          Pi.single b (1 : NegacyclicField N))) =
      ∑ m : Fin (N * r),
        v (-((m : ℕ) : ZMod (2 * N * r))) •
          (mmpmRepMatrix Φ ((m : ℕ) : ZMod (2 * N * r))).mulVec e0 := by
    rw [← Finset.sum_product']
    refine Fintype.sum_equiv prodEquiv _ _ fun ⟨a, b⟩ ↦ ?_
    dsimp [prodEquiv, e0]
    rw [mmpmRepMatrix_natCast, hΦ, cyclicMonomialMatrix_pow_mulVec_single_zero N hr u (a : ℕ) b]
  rw [hrhs, testPolyVec_def]
  let σ : Fin (N * r) ≃ Fin (N * r) :=
    { toFun := fun m ↦ if hm : (m : ℕ) = 0 then ⟨0, hNr⟩
        else ⟨N * r - (m : ℕ), by have := m.isLt; omega⟩
      invFun := fun m ↦ if hm : (m : ℕ) = 0 then ⟨0, hNr⟩
        else ⟨N * r - (m : ℕ), by have := m.isLt; omega⟩
      left_inv := fun m ↦ by
        ext; dsimp
        by_cases hm0 : (m : ℕ) = 0
        · simp [hm0]
        · have hpos : N * r - (m : ℕ) ≠ 0 := by have := m.isLt; omega
          simp [hm0, hpos]; have := m.isLt; omega
      right_inv := fun m ↦ by
        ext; dsimp
        by_cases hm0 : (m : ℕ) = 0
        · simp [hm0]
        · have hpos : N * r - (m : ℕ) ≠ 0 := by have := m.isLt; omega
          simp [hm0, hpos]; have := m.isLt; omega }
  refine (Fintype.sum_equiv σ _ _ fun m ↦ ?_).symm
  dsimp [σ]
  by_cases hm0 : (m : ℕ) = 0
  · simp [hm0, e0]
  · simp only [hm0, ↓reduceDIte]
    have hm_lt := m.isLt
    have hsub_cast : ((N * r - (m : ℕ) : ℕ) : ZMod (2 * N * r)) =
        ((N * r : ℕ) : ZMod (2 * N * r)) - ((m : ℕ) : ZMod (2 * N * r)) := Nat.cast_sub hm_lt.le
    have hcast_v : -((m : ℕ) : ZMod (2 * N * r)) =
        ((N * r : ℕ) : ZMod (2 * N * r)) + ((N * r - (m : ℕ) : ℕ) : ZMod (2 * N * r)) := by
      rw [hsub_cast]; linear_combination -zmod_add_self_half N r
    have hv_m : v (-((m : ℕ) : ZMod (2 * N * r))) =
        -v ((N * r - (m : ℕ) : ℕ) : ZMod (2 * N * r)) := by
      rw [hcast_v]; exact hv ⟨N * r - (m : ℕ), by omega⟩
    have hcast_m : (0 : ZMod (2 * N * r)) - ((N * r - (m : ℕ) : ℕ) : ZMod (2 * N * r)) =
        ((N * r : ℕ) : ZMod (2 * N * r)) + ((m : ℕ) : ZMod (2 * N * r)) := by
      rw [hsub_cast]; linear_combination -zmod_add_self_half N r
    rw [hv_m, hcast_m, mmpmRepMatrix_add, mmpmRepMatrix_half_eq_neg_one Φ u hΦ hu, neg_one_mul,
      Matrix.neg_mulVec, smul_neg, neg_smul]

/-- Standard `BootMMPM` test polynomial vector over `NegacyclicRing R N`, polymorphic over any
`CommRing R`. -/
noncomputable def stdTestRingVec (R : Type*) [CommRing R] (N r : ℕ)
    (f : ZMod (2 * N * r) → R) : Fin r → NegacyclicRing R N :=
  fun b ↦ ∑ a : Fin N,
    f (-(((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) • (negacyclicGen R N) ^ (a : ℕ)

theorem stdTestRingVec_def (R : Type*) [CommRing R] (N r : ℕ)
    (f : ZMod (2 * N * r) → R) :
    stdTestRingVec R N r f =
      fun b : Fin r ↦ ∑ a : Fin N,
        f (-(((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) •
          (negacyclicGen R N) ^ (a : ℕ) := by rfl

@[simp]
theorem stdTestRingVec_apply (R : Type*) [CommRing R] (N r : ℕ)
    (f : ZMod (2 * N * r) → R) (b : Fin r) :
    stdTestRingVec R N r f b =
      ∑ a : Fin N,
        f (-(((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) •
          (negacyclicGen R N) ^ (a : ℕ) := by rfl

/-- Standard-basis expansion of `stdTestRingVec R N r f`. -/
theorem stdTestRingVec_eq_sum_single (R : Type*) [CommRing R] (N r : ℕ)
    (f : ZMod (2 * N * r) → R) :
    stdTestRingVec R N r f =
      ∑ b : Fin r, ∑ a : Fin N,
        f (-(((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) •
          (((negacyclicGen R N) ^ (a : ℕ)) • Pi.single b (1 : NegacyclicRing R N)) := by
  ext k
  simp only [stdTestRingVec_apply, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single k]
  · simp [Pi.single_eq_same]
  · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Standard `BootMMPM` test polynomial vector over `NegacyclicField N`. -/
noncomputable def stdTestPolyVec (N r : ℕ) (f : ZMod (2 * N * r) → ℚ) :
    Fin r → NegacyclicField N :=
  stdTestRingVec ℚ N r f

theorem stdTestPolyVec_def (N r : ℕ) (f : ZMod (2 * N * r) → ℚ) :
    stdTestPolyVec N r f = stdTestRingVec ℚ N r f := by rfl

@[simp]
theorem stdTestPolyVec_apply (N r : ℕ) (f : ZMod (2 * N * r) → ℚ) (b : Fin r) :
    stdTestPolyVec N r f b =
      ∑ a : Fin N,
        f (-(((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) •
          (negacyclicGen ℚ N) ^ (a : ℕ) := by rfl

private lemma sum_stdBootExponents (N : ℕ) [Fact (IsPowerOfTwo N)] {r : ℕ} (hr : 0 < r) :
    ∑ t : Fin r, (stdBootExponents N r t : ℕ) = 1 := by
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · simp [stdBootExponents_def]
  · intro t _ ht
    have hne : (t : ℕ) ≠ 0 := fun h ↦ ht (Fin.ext h)
    simp [stdBootExponents_def, hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- For `Φ = stdBootRep N r` and any nega-cyclic `f : ZMod (2 * N * r) → ℚ`, `testPolyVec` at `0`
coincides with `stdTestPolyVec N r f`. -/
theorem testPolyVec_stdBootRep_zero_eq_stdTestPolyVec {N r : ℕ} [Fact (IsPowerOfTwo N)]
    (hr : 0 < r) {f : ZMod (2 * N * r) → ℚ}
    (hf : ∀ l : Fin (N * r), f ((N * r : ℕ) + (l : ℕ)) = -f (l : ℕ)) :
    testPolyVec hr (stdBootRep N r) f 0 = stdTestPolyVec N r f ∧
      stdTestPolyVec N r f =
        ∑ b : Fin r, ∑ a : Fin N,
          f (-(((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) •
            (((negacyclicGen ℚ N) ^ (a : ℕ)) • Pi.single b (1 : NegacyclicField N)) := by
  have hu_ord : orderOf ((negacyclicGen ℚ N) ^ (∑ t : Fin r, (stdBootExponents N r t : ℕ))) =
      2 * N := by rw [sum_stdBootExponents N hr, pow_one, orderOf_negacyclicFieldGen]
  have hexp := testPolyVec_zero_eq_sum_negacyclic hr (stdBootRep N r) (stdBootExponents N r)
    ((mmpmRepMatrix_stdBootRep_one N r).trans (stdBootMatrix_def N r)) hu_ord hf
  have hsub_zero : ∀ b : Fin r,
      ∑ t : Fin (b : ℕ), (stdBootExponents N r ⟨(b : ℕ) - (t : ℕ), by omega⟩ : ℕ) = 0 :=
    fun b ↦ Finset.sum_eq_zero fun t _ ↦ by
      have hpos : (b : ℕ) - (t : ℕ) ≠ 0 := by have := t.isLt; omega
      simp [stdBootExponents_def, hpos]
  have hsum := stdTestRingVec_eq_sum_single ℚ N r f
  refine ⟨?_, hsum⟩
  rw [hexp, Finset.sum_comm, stdTestPolyVec_def, hsum]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_stdBootExponents N hr, hsub_zero b, mul_one, add_zero]

/-- Genuine-carrier counterexample refuting the unborrowed exponent `x ^ (a - c)` that omits `-1`
when `b < d` (`N = 2`, `r = 2`, `c = 0`, `d = 1`, `m = 7`). -/
theorem counterexample_example2_equ_ex_line1378 :
    let _ : Fact (IsPowerOfTwo 2) := ⟨isPowerOfTwo_two⟩
    let f : ZMod 8 → ℚ := fun z ↦ if z = 0 then 1 else if z = 4 then -1 else 0
    (∀ l : Fin (2 * 2), f ((2 * 2 : ℕ) + (l : ℕ)) = -f (l : ℕ)) ∧
      (mmpmRepMatrix (stdBootRep 2 2) (7 : ZMod 8)).mulVec (stdTestPolyVec 2 2 f) ≠
        ∑ b : Fin 2, ∑ a : Fin 2,
          f (-(((a : ℕ) * 2 + (b : ℕ) : ℕ) : ZMod 8)) •
            (((negacyclicGen ℚ 2) ^ ((a : ℤ) - (0 : ℤ))) •
              Pi.single (⟨((b : ℕ) + 2 - 1) % 2, by omega⟩ : Fin 2) (1 : NegacyclicField 2)) := by
  have : Fact (IsPowerOfTwo 2) := ⟨isPowerOfTwo_two⟩
  refine ⟨fun l ↦ by fin_cases l <;> decide, fun heq ↦ ?_⟩
  let f : ZMod 8 → ℚ := fun z ↦ if z = 0 then 1 else if z = 4 then -1 else 0
  have hf0 : f (-(((0 : ℕ) * 2 + 0 : ℕ) : ZMod 8)) = 1 := by decide
  have hf2 : f (-(((1 : ℕ) * 2 + 0 : ℕ) : ZMod 8)) = 0 := by decide
  have hf1 : f (-(((0 : ℕ) * 2 + 1 : ℕ) : ZMod 8)) = 0 := by decide
  have hf3 : f (-(((1 : ℕ) * 2 + 1 : ℕ) : ZMod 8)) = 0 := by decide
  have hf_0 : f 0 = 1 := by decide
  have hf_n2 : f (-2) = 0 := by decide
  have hf_n1 : f (-1) = 0 := by decide
  have hf_n3 : f (-3) = 0 := by decide
  have hv_test : stdTestPolyVec 2 2 f = Pi.single 0 1 := by
    ext b
    fin_cases b
    · rw [stdTestPolyVec_apply, Fin.sum_univ_two]; simp [hf_0, hf_n2]
    · rw [stdTestPolyVec_apply, Fin.sum_univ_two]; simp [hf_n1, hf_n3]
  have hlhs : (mmpmRepMatrix (stdBootRep 2 2) (7 : ZMod 8)).mulVec (stdTestPolyVec 2 2 f) 1 =
      -(negacyclicGen ℚ 2) := by
    have h7 : ((7 : ℕ) : ZMod 8) = (7 : ZMod 8) := rfl
    rw [← h7, mmpmRepMatrix_natCast, mmpmRepMatrix_stdBootRep_one, hv_test,
      show (7 : ℕ) = 3 * 2 + 1 by rfl, stdBootMatrix_pow_mulVec 2 2 3 (by decide : 1 < 2)]
    simp only [Pi.mul_apply, Fin.val_one, lt_self_iff_false, ↓reduceIte, ↓reduceDIte, Nat.sub_self]
    have hp0 : (Pi.single (M := fun _ : Fin 2 ↦ NegacyclicField 2) 0 1) ⟨0, by omega⟩ = 1 := rfl
    rw [hp0, mul_one, show (3 : ℕ) = 1 + 2 by rfl, negacyclicGen_pow_add_dim, pow_one]
  have hrhs : (∑ b : Fin 2, ∑ a : Fin 2,
      f (-(((a : ℕ) * 2 + (b : ℕ) : ℕ) : ZMod 8)) •
        (((negacyclicGen ℚ 2) ^ ((a : ℤ) - (0 : ℤ))) •
          Pi.single (⟨((b : ℕ) + 2 - 1) % 2, by omega⟩ : Fin 2)
            (1 : NegacyclicField 2))) 1 = 1 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hf0, hf2, hf1, hf3, zero_smul, one_smul, add_zero,
      sub_zero]
    simp
  have h1 := congrFun heq 1
  rw [hlhs, hrhs] at h1
  have hc0 := congrArg (fun x ↦ negacyclicCoeff (by decide : 0 < 2) x ⟨0, by decide⟩) h1
  have hgen : negacyclicGen ℚ 2 = (negacyclicGen ℚ 2) ^ ((⟨1, by decide⟩ : Fin 2) : ℕ) := by simp
  rw [negacyclicCoeff_neg, hgen, negacyclicCoeff_gen_pow, negacyclicCoeff_one] at hc0
  norm_num at hc0

/-- Repaired intermediate double sum: for `m = -d - c * r` (`c : Fin (2 * N)`, `d : Fin r`),
`Φ(m) v_test` has signed exponent `a - c - 1` when `b < d` and `a - c` when `d ≤ b`. -/
theorem mmpmRepMatrix_stdBootRep_mulVec_stdTestPolyVec_eq_sum {N r : ℕ}
    [Fact (IsPowerOfTwo N)] (hr : 0 < r) (f : ZMod (2 * N * r) → ℚ)
    (c : Fin (2 * N)) (d : Fin r) {m : ZMod (2 * N * r)}
    (hm : m = -((d : ℕ) : ZMod (2 * N * r)) -
      ((c : ℕ) : ZMod (2 * N * r)) * (r : ZMod (2 * N * r))) :
    (mmpmRepMatrix (stdBootRep N r) m).mulVec (stdTestPolyVec N r f) =
      ∑ b : Fin r, ∑ a : Fin N,
        f (-(((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) •
          (((negacyclicGen ℚ N) ^
              (if (b : ℕ) < (d : ℕ) then ((a : ℤ) - (c : ℤ) - 1) else ((a : ℤ) - (c : ℤ)))) •
            Pi.single (⟨((b : ℕ) + r - (d : ℕ)) % r, Nat.mod_lt _ hr⟩ : Fin r)
              (1 : NegacyclicField N)) := by
  have hm' : m = -(((c : ℕ) * r + (d : ℕ) : ℕ) : ZMod (2 * N * r)) := by
    rw [hm, Nat.cast_add, Nat.cast_mul]; ring
  set A := mmpmRepMatrix (stdBootRep N r) m
  rw [stdTestPolyVec_def, stdTestRingVec_eq_sum_single, mulVec_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mulVec_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mulVec_smul]; congr 1
  set k : Fin r := ⟨((b : ℕ) + r - (d : ℕ)) % r, Nat.mod_lt _ hr⟩
  set z : ℤ := if (b : ℕ) < (d : ℕ) then ((a : ℤ) - (c : ℤ) - 1) else ((a : ℤ) - (c : ℤ))
  suffices hinv :
      (mmpmRepMatrix (stdBootRep N r) (((c : ℕ) * r + (d : ℕ) : ℕ) : ZMod (2 * N * r))).mulVec
        (((negacyclicGen ℚ N) ^ z) • Pi.single k (1 : NegacyclicField N)) =
      ((negacyclicGen ℚ N) ^ (a : ℕ)) • Pi.single b (1 : NegacyclicField N) by
    calc A.mulVec (((negacyclicGen ℚ N) ^ (a : ℕ)) • Pi.single b 1)
        = A.mulVec ((mmpmRepMatrix (stdBootRep N r)
            (((c : ℕ) * r + (d : ℕ) : ℕ) : ZMod (2 * N * r))).mulVec
            (((negacyclicGen ℚ N) ^ z) • Pi.single k 1)) := by rw [hinv]
      _ = (((negacyclicGen ℚ N) ^ z) • Pi.single k 1) := by
          dsimp [A]
          rw [hm', Matrix.mulVec_mulVec, ← mmpmRepMatrix_add, neg_add_cancel,
            mmpmRepMatrix_zero, Matrix.one_mulVec]
  rw [mmpmRepMatrix_natCast, mmpmRepMatrix_stdBootRep_one,
    stdBootMatrix_pow_mulVec N r (c : ℕ) d.isLt]
  have hx0 : negacyclicGen ℚ N ≠ 0 := by simpa using negacyclicFieldGen_pow_ne_zero N 1
  ext i
  simp only [Pi.mul_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hb_lt := b.isLt; have hd_lt := d.isLt; have hi_lt := i.isLt
  by_cases hbd : (b : ℕ) < (d : ℕ)
  · have hk_val : (k : ℕ) = (b : ℕ) + r - (d : ℕ) := Nat.mod_eq_of_lt (by omega)
    have hz_eq : z = (a : ℤ) - (c : ℤ) - 1 := by simp [z, hbd]
    by_cases hi : (i : ℕ) < (d : ℕ)
    · have hiff : (⟨(i : ℕ) + (r - (d : ℕ)), by omega⟩ : Fin r) = k ↔ i = b := by
        simp only [Fin.ext_iff, hk_val]; omega
      simp only [hi, ↓reduceIte, ↓reduceDIte, hiff]
      split_ifs with hib
      · rw [hz_eq, ← zpow_natCast (negacyclicGen ℚ N) ((c : ℕ) + 1), ← zpow_add₀ hx0,
          ← zpow_natCast]
        congr 1; push_cast; ring
      · simp
    · have hne : (⟨(i : ℕ) - (d : ℕ), by omega⟩ : Fin r) ≠ k := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; rw [hk_val] at hv; omega
      have hib : i ≠ b := by intro h; subst h; exact hi hbd
      simp [hi, hne, hib]
  · have hk_val : (k : ℕ) = (b : ℕ) - (d : ℕ) := by
      dsimp [k]
      rw [show (b : ℕ) + r - (d : ℕ) = ((b : ℕ) - (d : ℕ)) + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hz_eq : z = (a : ℤ) - (c : ℤ) := by simp [z, hbd]
    by_cases hi : (i : ℕ) < (d : ℕ)
    · have hne : (⟨(i : ℕ) + (r - (d : ℕ)), by omega⟩ : Fin r) ≠ k := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; rw [hk_val] at hv; omega
      have hib : i ≠ b := by intro h; subst h; omega
      simp [hi, hne, hib]
    · have hiff : (⟨(i : ℕ) - (d : ℕ), by omega⟩ : Fin r) = k ↔ i = b := by
        simp only [Fin.ext_iff, hk_val]; omega
      simp only [hi, ↓reduceIte, ↓reduceDIte, hiff]
      split_ifs with hib
      · rw [hz_eq, ← zpow_natCast (negacyclicGen ℚ N) (c : ℕ), ← zpow_add₀ hx0, ← zpow_natCast]
        congr 1; ring
      · simp

/-! ### 2. Modular-Ring Action and Constant-Term Look-Up -/

private lemma negacyclic_shift_all {R : Type*} [AddGroup R] {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    {f : ZMod (2 * N * r) → R}
    (hf : ∀ l : Fin (N * r), f ((N * r : ℕ) + (l : ℕ)) = -f (l : ℕ))
    (x : ZMod (2 * N * r)) :
    f (x + ((N * r : ℕ) : ZMod (2 * N * r))) = -f x := by
  have hNr : 0 < N * r := Nat.mul_pos hN hr
  have h2Nr : 2 * N * r = 2 * (N * r) := by ring
  have : NeZero (2 * N * r) := ⟨by omega⟩
  have hlt := x.val_lt
  by_cases hx : x.val < N * r
  · let l : Fin (N * r) := ⟨x.val, hx⟩
    have hxeq : x = ((l : ℕ) : ZMod (2 * N * r)) := (ZMod.natCast_zmod_val x).symm
    rw [hxeq, add_comm]; exact hf l
  · let l : Fin (N * r) := ⟨x.val - N * r, by omega⟩
    have hxeq : x = ((N * r : ℕ) : ZMod (2 * N * r)) + ((l : ℕ) : ZMod (2 * N * r)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      dsimp [l]; rw [← Nat.cast_add, show N * r + (x.val - N * r) = x.val by omega]
    have hxadd : x + ((N * r : ℕ) : ZMod (2 * N * r)) = ((l : ℕ) : ZMod (2 * N * r)) := by
      rw [hxeq]; linear_combination zmod_add_self_half N r
    rw [hxadd, hxeq, hf l, neg_neg]

private noncomputable def shiftedTestRingVec (R : Type*) [CommRing R] (N r : ℕ)
    (f : ZMod (2 * N * r) → R) (m : ZMod (2 * N * r)) : Fin r → NegacyclicRing R N :=
  fun b ↦ ∑ a : Fin N,
    f (m - (((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) • (negacyclicGen R N) ^ (a : ℕ)

private lemma stdBootRingMatrix_mulVec_shiftedTestRingVec (R : Type*) [CommRing R] {N r : ℕ}
    (hN : 0 < N) {f : ZMod (2 * N * r) → R}
    (hf : ∀ l : Fin (N * r), f ((N * r : ℕ) + (l : ℕ)) = -f (l : ℕ))
    (m : ZMod (2 * N * r)) :
    (stdBootRingMatrix R N r).mulVec (shiftedTestRingVec R N r f m) =
      shiftedTestRingVec R N r f (m + 1) := by
  ext b
  have hr : 0 < r := b.pos; have hb_lt := b.isLt
  have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (cyclicPredPerm r b)]
  · rw [stdBootRingMatrix_apply]; simp only [↓reduceIte]
    by_cases hb0 : (b : ℕ) = 0
    · have hpred : cyclicPredPerm r b = ⟨r - 1, by omega⟩ := by
        ext; rw [cyclicPredPerm_apply, hb0, zero_add, Nat.mod_eq_of_lt (by omega)]
      simp only [hb0, ↓reduceIte, hpred, shiftedTestRingVec, add_zero, Finset.mul_sum]
      refine Fintype.sum_equiv (cyclicPredPerm N).symm _ _ fun a ↦ ?_
      have ha_lt := a.isLt
      rw [Algebra.mul_smul_comm, ← pow_succ']
      by_cases hlast : (a : ℕ) + 1 = N
      · have hsymm : (((cyclicPredPerm N).symm a : Fin N) : ℕ) = 0 := by
          rw [cyclicPredPerm_symm_apply, hlast, Nat.mod_self]
        rw [hsymm, hlast, zero_mul, Nat.cast_zero, sub_zero, pow_zero,
          negacyclicGen_pow_eq_neg_one, smul_neg]
        have hnr : (a : ℕ) * r + (r - 1) + 1 = N * r := by
          calc (a : ℕ) * r + (r - 1) + 1 = (a : ℕ) * r + ((r - 1) + 1) := by ring
            _ = ((a : ℕ) + 1) * r := by rw [hr1]; ring
            _ = N * r := by rw [hlast]
        have hcast : (((a : ℕ) * r + (r - 1) : ℕ) : ZMod (2 * N * r)) + 1 =
            ((N * r : ℕ) : ZMod (2 * N * r)) := by
          rw [← hnr, Nat.cast_add ((a : ℕ) * r + (r - 1)) 1, Nat.cast_one]
        have harg : m - (((a : ℕ) * r + (r - 1) : ℕ) : ZMod (2 * N * r)) =
            (m + 1) + ((N * r : ℕ) : ZMod (2 * N * r)) := by
          linear_combination -hcast - zmod_add_self_half N r
        rw [harg, negacyclic_shift_all hN hr hf (m + 1), neg_smul, neg_neg]
      · have hsymm : (((cyclicPredPerm N).symm a : Fin N) : ℕ) = (a : ℕ) + 1 := by
          rw [cyclicPredPerm_symm_apply, Nat.mod_eq_of_lt (by omega)]
        rw [hsymm]; congr 2
        have hsub : (a : ℕ) * r + (r - 1) + 1 = ((a : ℕ) + 1) * r := by
          calc (a : ℕ) * r + (r - 1) + 1 = (a : ℕ) * r + ((r - 1) + 1) := by ring
            _ = ((a : ℕ) + 1) * r := by rw [hr1]; ring
        have hcast : (((a : ℕ) * r + (r - 1) : ℕ) : ZMod (2 * N * r)) + 1 =
            ((((a : ℕ) + 1) * r : ℕ) : ZMod (2 * N * r)) := by
          rw [← hsub, Nat.cast_add ((a : ℕ) * r + (r - 1)) 1, Nat.cast_one]
        linear_combination -hcast
    · have hpred : cyclicPredPerm r b = ⟨(b : ℕ) - 1, by omega⟩ := by
        ext
        rw [cyclicPredPerm_apply, show (b : ℕ) + r - 1 = ((b : ℕ) - 1) + r by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hb0, ↓reduceIte, one_mul, hpred, shiftedTestRingVec]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 2
      have hsub : (a : ℕ) * r + ((b : ℕ) - 1) + 1 = (a : ℕ) * r + (b : ℕ) := by omega
      have hcast : (((a : ℕ) * r + ((b : ℕ) - 1) : ℕ) : ZMod (2 * N * r)) + 1 =
          (((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r)) := by
        rw [← hsub, Nat.cast_add ((a : ℕ) * r + ((b : ℕ) - 1)) 1, Nat.cast_one]
      linear_combination -hcast
  · intro j _ hj; simp [stdBootRingMatrix_apply, hj.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Natural-power action of `stdBootRingMatrix R N r ^ k` on `stdTestRingVec R N r f` over any
`CommRing R`. -/
theorem stdBootRingMatrix_natPow_mulVec_stdTestRingVec (R : Type*) [CommRing R] {N r : ℕ}
    (hN : 0 < N) {f : ZMod (2 * N * r) → R}
    (hf : ∀ l : Fin (N * r), f ((N * r : ℕ) + (l : ℕ)) = -f (l : ℕ))
    (k : ℕ) (b : Fin r) :
    (stdBootRingMatrix R N r ^ k).mulVec (stdTestRingVec R N r f) b =
      ∑ a : Fin N,
        f ((k : ZMod (2 * N * r)) - (((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) •
          (negacyclicGen R N) ^ (a : ℕ) := by
  have hbase : stdTestRingVec R N r f = shiftedTestRingVec R N r f 0 := by
    ext j; simp [shiftedTestRingVec]
  suffices hall : ∀ n : ℕ,
      (stdBootRingMatrix R N r ^ n).mulVec (shiftedTestRingVec R N r f 0) =
        shiftedTestRingVec R N r f (n : ZMod (2 * N * r)) by
    rw [hbase, hall k]; rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih,
      stdBootRingMatrix_mulVec_shiftedTestRingVec R hN hf, Nat.cast_succ]

/-- Matrix-power action `(stdBootRingMatrix R N r ^ m.val) *ᵥ stdTestRingVec R N r f` over any
`CommRing R`. -/
theorem stdBootRingMatrix_pow_mulVec_stdTestRingVec (R : Type*) [CommRing R] {N r : ℕ}
    (hN : 0 < N) {f : ZMod (2 * N * r) → R}
    (hf : ∀ l : Fin (N * r), f ((N * r : ℕ) + (l : ℕ)) = -f (l : ℕ))
    (m : ZMod (2 * N * r)) (b : Fin r) :
    (stdBootRingMatrix R N r ^ m.val).mulVec (stdTestRingVec R N r f) b =
      ∑ a : Fin N,
        f (m - (((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) •
          (negacyclicGen R N) ^ (a : ℕ) := by
  have : NeZero (2 * N * r) := ⟨by linarith [Nat.mul_pos hN b.pos]⟩
  rw [stdBootRingMatrix_natPow_mulVec_stdTestRingVec R hN hf m.val b, ZMod.natCast_zmod_val]

/-- Modular-ring constant-term look-up over any `CommRing R`: for every nega-cyclic
`f : ZMod (2 * N * r) → R` and `m : ZMod (2 * N * r)`, the constant term of coordinate `0` of
`(stdBootRingMatrix R N r ^ m.val) *ᵥ stdTestRingVec R N r f` equals `f m`. -/
theorem negacyclicCoeff_stdBootRingMatrix_pow_mulVec_stdTestRingVec (R : Type*) [CommRing R]
    {N r : ℕ} (hN : 0 < N) (hr : 0 < r) {f : ZMod (2 * N * r) → R}
    (hf : ∀ l : Fin (N * r), f ((N * r : ℕ) + (l : ℕ)) = -f (l : ℕ))
    (m : ZMod (2 * N * r)) :
    negacyclicCoeff hN
      ((stdBootRingMatrix R N r ^ m.val).mulVec (stdTestRingVec R N r f) ⟨0, hr⟩)
      ⟨0, hN⟩ = f m := by
  rw [stdBootRingMatrix_pow_mulVec_stdTestRingVec R hN hf m ⟨0, hr⟩, negacyclicCoeff_sum,
    Finset.sum_eq_single ⟨0, hN⟩]
  · simp
  · intro a _ ha
    rw [negacyclicCoeff_smul, negacyclicCoeff_gen_pow]; simp [ha]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Constant-term look-up specialized to `IsNegacyclic` (`f : ZMod (2 * N * r) → ZMod t'`). -/
theorem negacyclicCoeff_stdBootRingMatrix_pow_mulVec_of_isNegacyclic {N r t' : ℕ}
    (hN : 0 < N) (hr : 0 < r) {f : ZMod (2 * N * r) → ZMod t'} (hf : IsNegacyclic f)
    (m : ZMod (2 * N * r)) :
    negacyclicCoeff hN
      ((stdBootRingMatrix (ZMod t') N r ^ m.val).mulVec (stdTestRingVec (ZMod t') N r f) ⟨0, hr⟩)
      ⟨0, hN⟩ = f m := by
  refine negacyclicCoeff_stdBootRingMatrix_pow_mulVec_stdTestRingVec (ZMod t') hN hr
    (fun l ↦ ?_) m
  have hdiv : 2 * N * r / 2 = N * r := by
    rw [mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
  let l' : Fin (2 * N * r / 2) := ⟨(l : ℕ), by rw [hdiv]; exact l.isLt⟩
  have h := isNegacyclic_iff.mp hf l'
  dsimp [l'] at h
  rwa [hdiv, add_comm] at h

end Papers.arxiv_2310_12441
