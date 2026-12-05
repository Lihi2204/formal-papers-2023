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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2310_12441.Basic

import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical BootMMPM Representation, Linear Independence, and Test Polynomial Vectors

Concrete cyclic-block representations, `ℚ`-linear independence of indicator orbits, and test
polynomial vector look-up theory from Section 3 of `arXiv:2310.12441v1`. All proofs hold under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_12441.stdBootRep`, `Papers.arxiv_2310_12441.orderOf_stdBootMatrix`,
  `Papers.arxiv_2310_12441.ap14PermMatrix`, `Papers.arxiv_2310_12441.stdBootMatrix_pow_apply`,
  `Papers.arxiv_2310_12441.stdBootMatrix_pow_mulVec`,
  `Papers.arxiv_2310_12441.stdBootRingMatrix_pow_mulVec`: canonical `BootMMPM` representation,
  order `2 * N * r`, FHEW/TFHE and AP14 specializations, block powers, and Hadamard action.
- `Papers.arxiv_2310_12441.mmpmRepMatrix_half_eq_neg_one`,
  `Papers.arxiv_2310_12441.mmpmRepMatrix_mulVec_single_zero_mem_mmiv`,
  `Papers.arxiv_2310_12441.mmpmRepMatrix_mulVec_single_zero_linearIndependent`: half-period
  negation and `ℚ`-linear independence of `N * r` consecutive orbit vectors in `MMIV_r`.
- `Papers.arxiv_2310_12441.testPolyVec`,
  `Papers.arxiv_2310_12441.testPolyVec_zero_unique_term`,
  `Papers.arxiv_2310_12441.negacyclicCoeff_mmpmRepMatrix_mulVec_testPolyVec_zero`: test
  polynomial vectors and constant-term look-up for nega-cyclic coefficient tables.

## Source correspondence

- `Large-Plaintext.tex:1031-1073, 1243-1326`.

## Formalization Notes

- Compiled minor index swap between `b` and `r - b` in `\label{equ-hadam}`
  (`Large-Plaintext.tex:1058-1072`) is documented with `counterexample_example1_equ_hadam` and
  sharp repair `stdBootMatrix_pow_mulVec`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_12441

open Matrix

/-! ### 1. Canonical `BootMMPM` Representation, Block Powers, and Hadamard Action -/

private lemma smul_one_pow {S : Type*} [CommRing S] (r : ℕ) (c : S) (k : ℕ) :
    (c • (1 : Matrix (Fin r) (Fin r) S)) ^ k = (c ^ k) • (1 : Matrix (Fin r) (Fin r) S) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]

private lemma mulVec_sum {R m n ι : Type*} [CommSemiring R] [Fintype n]
    (A : Matrix m n R) (s : Finset ι) (g : ι → n → R) :
    A.mulVec (∑ i ∈ s, g i) = ∑ i ∈ s, A.mulVec (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Matrix.mulVec_add, ih, Finset.sum_insert hx]

private lemma stdBootRingMatrix_pow_le (R : Type*) [CommRing R] (N r : ℕ) {b : ℕ} (hb : b ≤ r)
    (i j : Fin r) :
    (stdBootRingMatrix R N r ^ b) i j =
      if (i : ℕ) < b ∧ (j : ℕ) = (i : ℕ) + (r - b) then negacyclicGen R N
      else if b ≤ (i : ℕ) ∧ (j : ℕ) = (i : ℕ) - b then 1 else 0 := by
  have hr : 0 < r := i.pos
  induction b generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ b ih =>
    have hblt : b < r := Nat.lt_of_succ_le hb
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single (cyclicPredPerm r i)]
    · rw [stdBootRingMatrix_apply, ih hblt.le]; simp only [↓reduceIte]
      have hi := i.isLt
      by_cases hi0 : (i : ℕ) = 0
      · have hpred : (cyclicPredPerm r i : ℕ) = r - 1 := by
          rw [cyclicPredPerm_apply, hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hpred]; simp only [hi0, ↓reduceIte]
        split_ifs <;> first | exact mul_one _ | exact mul_zero _ | (exfalso; omega)
      · have hpred : (cyclicPredPerm r i : ℕ) = (i : ℕ) - 1 := by
          rw [cyclicPredPerm_apply, show (i : ℕ) + r - 1 = ((i : ℕ) - 1) + r by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hpred]; simp only [hi0, ↓reduceIte, one_mul]
        split_ifs <;> first | rfl | omega
    · intro k _ hk; simp [stdBootRingMatrix_apply, hk.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Full-cycle power `stdBootRingMatrix R N r ^ r = x • I_r` over any `CommRing R`. -/
theorem stdBootRingMatrix_pow_dim (R : Type*) [CommRing R] (N r : ℕ) :
    stdBootRingMatrix R N r ^ r =
      (negacyclicGen R N) • (1 : Matrix (Fin r) (Fin r) (NegacyclicRing R N)) := by
  ext i j; rw [stdBootRingMatrix_pow_le R N r le_rfl]
  simp [i.isLt, not_le.mpr i.isLt, Matrix.one_apply, Fin.ext_iff, eq_comm]

/-- Periodicity `stdBootRingMatrix R N r ^ (2 * N * r) = I_r` over any `CommRing R`. -/
theorem stdBootRingMatrix_pow_two_mul_dim (R : Type*) [CommRing R] (N r : ℕ) :
    stdBootRingMatrix R N r ^ (2 * N * r) = 1 := by
  rw [mul_comm (2 * N) r, pow_mul, stdBootRingMatrix_pow_dim, smul_one_pow,
    negacyclicGen_pow_two_mul, one_smul]

/-- Block-matrix power formula for `stdBootRingMatrix R N r ^ (a * r + b)` when `b < r`. -/
theorem stdBootRingMatrix_pow_apply (R : Type*) [CommRing R] (N r a : ℕ) {b : ℕ} (hb : b < r)
    (i j : Fin r) :
    (stdBootRingMatrix R N r ^ (a * r + b)) i j =
      if (i : ℕ) < b ∧ (j : ℕ) = (i : ℕ) + (r - b) then (negacyclicGen R N) ^ (a + 1)
      else if b ≤ (i : ℕ) ∧ (j : ℕ) = (i : ℕ) - b then (negacyclicGen R N) ^ a else 0 := by
  rw [pow_add, mul_comm a r, pow_mul, stdBootRingMatrix_pow_dim, smul_one_pow,
    Matrix.smul_mul, one_mul, Matrix.smul_apply, stdBootRingMatrix_pow_le R N r hb.le, smul_eq_mul]
  split_ifs <;> simp [pow_succ]

/-- `stdBootMatrix N r` coincides with `stdBootRingMatrix ℚ N r`. -/
theorem stdBootMatrix_eq_stdBootRingMatrix (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    stdBootMatrix N r = stdBootRingMatrix ℚ N r := by
  ext i j
  rw [stdBootMatrix_def, cyclicMonomialMatrix_apply, stdBootExponents_def, stdBootRingMatrix_apply]
  split_ifs <;> simp

/-- Full-cycle power `stdBootMatrix N r ^ r = x • I_r`. -/
theorem stdBootMatrix_pow_dim (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    stdBootMatrix N r ^ r =
      (negacyclicGen ℚ N) • (1 : Matrix (Fin r) (Fin r) (NegacyclicField N)) := by
  rw [stdBootMatrix_eq_stdBootRingMatrix, stdBootRingMatrix_pow_dim]

/-- Periodicity `stdBootMatrix N r ^ (2 * N * r) = 1`. -/
theorem stdBootMatrix_pow_two_mul_dim (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    stdBootMatrix N r ^ (2 * N * r) = 1 := by
  rw [stdBootMatrix_eq_stdBootRingMatrix, stdBootRingMatrix_pow_two_mul_dim]

/-- Block-matrix power formula for `stdBootMatrix N r ^ (a * r + b)` when `b < r`. -/
theorem stdBootMatrix_pow_apply (N r a : ℕ) [Fact (IsPowerOfTwo N)] {b : ℕ} (hb : b < r)
    (i j : Fin r) :
    (stdBootMatrix N r ^ (a * r + b)) i j =
      if (i : ℕ) < b ∧ (j : ℕ) = (i : ℕ) + (r - b) then (negacyclicGen ℚ N) ^ (a + 1)
      else if b ≤ (i : ℕ) ∧ (j : ℕ) = (i : ℕ) - b then (negacyclicGen ℚ N) ^ a else 0 := by
  rw [stdBootMatrix_eq_stdBootRingMatrix, stdBootRingMatrix_pow_apply ℚ N r a hb]

private noncomputable def stdBootSubgroupElem (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    mmpmSubgroup N r :=
  ⟨mmpmGL N (stdBootExponents N r) (cyclicPredPerm r).symm,
    mem_mmpmSubgroup_iff.mpr ((isMMPMMatrix_iff_exists_mmpmMatrix N r _).mpr
      ⟨_, _, mmpmGL_val N (stdBootExponents N r) (cyclicPredPerm r).symm⟩)⟩

private lemma stdBootSubgroupElem_pow_two_mul_dim (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    (stdBootSubgroupElem N r) ^ (2 * N * r) = 1 := by
  apply Subtype.ext; apply Units.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one, Units.val_pow_eq_pow_val, Units.val_one]
  dsimp [stdBootSubgroupElem]; rw [mmpmGL_val, ← cyclicMonomialMatrix_def, ← stdBootMatrix_def]
  exact stdBootMatrix_pow_two_mul_dim N r

/-- Canonical `BootMMPM` group representation `Φ : ℤ_{2Nr} →* MMPM_r` sending `1` to
`stdBootMatrix N r`. -/
noncomputable def stdBootRep (N r : ℕ) [hN : Fact (IsPowerOfTwo N)] :
    Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r :=
  if hr : 0 < r then
    { toFun := fun x ↦ (stdBootSubgroupElem N r) ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have : NeZero (2 * N * r) := ⟨by linarith [Nat.mul_pos hN.out.pos hr]⟩
        simp only [toAdd_mul, ZMod.val_add]
        conv_rhs =>
          rw [← pow_add, ← Nat.div_add_mod ((Multiplicative.toAdd x).val +
            (Multiplicative.toAdd y).val) (2 * N * r)]
        rw [pow_add, pow_mul, stdBootSubgroupElem_pow_two_mul_dim, one_pow, one_mul] }
  else 1

@[simp]
theorem mmpmRepMatrix_stdBootRep_one (N r : ℕ) [hN : Fact (IsPowerOfTwo N)] :
    mmpmRepMatrix (stdBootRep N r) 1 = stdBootMatrix N r := by
  by_cases hr : 0 < r
  · have : Fact (1 < 2 * N * r) := ⟨by nlinarith [hN.out.one_le]⟩
    rw [mmpmRepMatrix_def]; unfold stdBootRep
    simp only [hr, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ZMod.val_one, pow_one]
    dsimp [stdBootSubgroupElem]; rw [mmpmGL_val, ← cyclicMonomialMatrix_def, ← stdBootMatrix_def]
  · have hr0 : r = 0 := by omega
    subst hr0; ext i; exact Fin.elim0 i

/-- Evaluating `stdBootRep N r` at `(a * r + b : ZMod (2 * N * r))` gives the two-band block
monomial matrix. -/
theorem mmpmRepMatrix_stdBootRep_apply (N r : ℕ) [Fact (IsPowerOfTwo N)]
    (a : Fin (2 * N)) (b : Fin r) (i j : Fin r) :
    mmpmRepMatrix (stdBootRep N r) (((a : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r)) i j =
      if (i : ℕ) < (b : ℕ) ∧ (j : ℕ) = (i : ℕ) + (r - (b : ℕ)) then
        (negacyclicGen ℚ N) ^ ((a : ℕ) + 1)
      else if (b : ℕ) ≤ (i : ℕ) ∧ (j : ℕ) = (i : ℕ) - (b : ℕ) then
        (negacyclicGen ℚ N) ^ (a : ℕ) else 0 := by
  rw [mmpmRepMatrix_natCast, mmpmRepMatrix_stdBootRep_one]
  exact stdBootMatrix_pow_apply N r (a : ℕ) b.isLt i j

/-- Multiplicative order `orderOf (stdBootMatrix N r) = 2 * N * r` for `0 < r`. -/
theorem orderOf_stdBootMatrix (N : ℕ) [hN : Fact (IsPowerOfTwo N)] {r : ℕ} (hr : 0 < r) :
    orderOf (stdBootMatrix N r) = 2 * N * r := by
  have h2Nr : 0 < 2 * N * r := Nat.mul_pos (by linarith [hN.out.pos]) hr
  have hdvd : orderOf (stdBootMatrix N r) ∣ 2 * N * r :=
    orderOf_dvd_of_pow_eq_one (stdBootMatrix_pow_two_mul_dim N r)
  set d := orderOf (stdBootMatrix N r) with hd_def
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd h2Nr
  let a := d / r; let b := d % r
  have hb : b < r := Nat.mod_lt d hr
  have hdiv : a * r + b = d := by dsimp [a, b]; rw [mul_comm, Nat.div_add_mod]
  have hentry := congrArg (fun M ↦ M ⟨0, hr⟩ ⟨0, hr⟩) (pow_orderOf_eq_one (stdBootMatrix N r))
  rw [← hd_def, ← hdiv, stdBootMatrix_pow_apply N r a hb, Matrix.one_apply_eq] at hentry
  have hb0 : b = 0 := by
    by_contra hne
    have hlt : 0 < b := by omega
    have hsub : 0 ≠ r - b := by omega
    simp [hlt, hsub, hne] at hentry
  rw [hb0, add_zero] at hdiv
  simp only [hb0, lt_self_iff_false, false_and, le_refl, Nat.sub_zero, and_true,
    ↓reduceIte] at hentry
  have ha_dvd : 2 * N ∣ a := orderOf_negacyclicFieldGen N ▸ orderOf_dvd_of_pow_eq_one hentry
  have ha_le : 2 * N ≤ a := Nat.le_of_dvd (by nlinarith) ha_dvd
  have hd_le : d ≤ 2 * N * r := Nat.le_of_dvd h2Nr hdvd
  nlinarith

/-- Dimension-`1` specialization `stdBootMatrix N 1 0 0 = x`. -/
@[simp] theorem stdBootMatrix_dim_one_apply (N : ℕ) [Fact (IsPowerOfTwo N)] :
    stdBootMatrix N 1 0 0 = negacyclicGen ℚ N := by
  rw [stdBootMatrix_eq_stdBootRingMatrix, stdBootRingMatrix_apply]
  simp [Subsingleton.elim (cyclicPredPerm 1 0) 0]

/-- Dimension-`1` power specialization `(stdBootMatrix N 1 ^ c) 0 0 = x ^ c`. -/
theorem stdBootMatrix_dim_one_pow_apply (N c : ℕ) [Fact (IsPowerOfTwo N)] :
    (stdBootMatrix N 1 ^ c) 0 0 = (negacyclicGen ℚ N) ^ c := by
  have hc : c * 1 + 0 = c := by ring
  rw [← hc, stdBootMatrix_pow_apply N 1 c Nat.zero_lt_one]; simp

/-- Cyclic permutation matrix `[0, 1; I_{r - 1}, 0]` of order `r`. -/
def ap14PermMatrix (R : Type*) [CommRing R] (r : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ if cyclicPredPerm r i = j then 1 else 0

theorem ap14PermMatrix_def (R : Type*) [CommRing R] (r : ℕ) :
    ap14PermMatrix R r = Matrix.of fun i j ↦ if cyclicPredPerm r i = j then 1 else 0 := by rfl

@[simp] theorem ap14PermMatrix_apply (R : Type*) [CommRing R] (r : ℕ) (i j : Fin r) :
    ap14PermMatrix R r i j = if cyclicPredPerm r i = j then 1 else 0 := by rfl

/-- Setting all exponents to `0` (`x ^ 0 = 1`) recovers `ap14PermMatrix`. -/
theorem cyclicMonomialMatrix_zero_eq_ap14PermMatrix (N r : ℕ) [hN : Fact (IsPowerOfTwo N)] :
    cyclicMonomialMatrix N (fun _ : Fin r ↦ ⟨0, by linarith [hN.out.pos]⟩) =
      ap14PermMatrix (NegacyclicField N) r := by
  ext i j; simp [cyclicMonomialMatrix_apply, ap14PermMatrix_apply]

/-- Action of `ap14PermMatrix` permutes coordinates by `cyclicPredPerm r`. -/
theorem ap14PermMatrix_mulVec (R : Type*) [CommRing R] (r : ℕ) (v : Fin r → R) :
    (ap14PermMatrix R r).mulVec v = v ∘ cyclicPredPerm r := by
  ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (cyclicPredPerm r i)]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Genuine-carrier counterexample refuting the literal vector formula that swaps `b` and `r - b`:
for `N = 2`, `r = 3`, `a = 0`, `b = 1`, and `v = Pi.single 2 1`, `(stdBootMatrix 2 3 *ᵥ v) 0 = x`
whereas the swapped formula evaluates to `x * v 1 = 0`. -/
theorem counterexample_example1_equ_hadam :
    let _ : Fact (IsPowerOfTwo 2) := ⟨isPowerOfTwo_two⟩
    let v : Fin 3 → NegacyclicField 2 := Pi.single 2 1
    (stdBootMatrix 2 3 ^ (0 * 3 + 1)).mulVec v 0 = negacyclicGen ℚ 2 ∧
      (negacyclicGen ℚ 2) ^ (0 + 1) * v 1 = 0 ∧
      (stdBootMatrix 2 3 ^ (0 * 3 + 1)).mulVec v ≠
        fun i : Fin 3 ↦
          if hi : (i : ℕ) < 3 - 1 then
            (negacyclicGen ℚ 2) ^ (0 + 1) * v ⟨1 + (i : ℕ), by omega⟩
          else (negacyclicGen ℚ 2) ^ 0 * v ⟨(i : ℕ) - (3 - 1), by omega⟩ := by
  have : Fact (IsPowerOfTwo 2) := ⟨isPowerOfTwo_two⟩
  dsimp only
  let v : Fin 3 → NegacyclicField 2 := Pi.single 2 1
  have hv1 : v 1 = 0 := Pi.single_eq_of_ne (by decide) 1
  have hrow0 : (stdBootMatrix 2 3 ^ (0 * 3 + 1)).mulVec v 0 = negacyclicGen ℚ 2 := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (2 : Fin 3)]
    · rw [stdBootMatrix_pow_apply 2 3 0 (by decide : 1 < 3)]; simp [v]
    · intro j _ hj; fin_cases j <;> simp [v] at hj ⊢
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨hrow0, by simp, fun hfun ↦ ?_⟩
  have h0 := congrFun hfun 0; rw [hrow0] at h0
  change negacyclicGen ℚ 2 = (negacyclicGen ℚ 2) ^ 1 * v 1 at h0
  rw [hv1, mul_zero] at h0
  exact negacyclicFieldGen_pow_ne_zero 2 1 (by simpa using h0)

/-- Repaired matrix-vector action of `stdBootRingMatrix R N r ^ (a * r + b)` over any
`NegacyclicRing R N`. -/
theorem stdBootRingMatrix_pow_mulVec (R : Type*) [CommRing R] (N r a : ℕ) {b : ℕ} (hb : b < r)
    (v : Fin r → NegacyclicRing R N) :
    (stdBootRingMatrix R N r ^ (a * r + b)).mulVec v =
      fun i : Fin r ↦
        if hi : (i : ℕ) < b then (negacyclicGen R N) ^ (a + 1) * v ⟨(i : ℕ) + (r - b), by omega⟩
        else (negacyclicGen R N) ^ a * v ⟨(i : ℕ) - b, by omega⟩ := by
  ext i; rw [Matrix.mulVec, dotProduct]
  have hi_lt := i.isLt
  by_cases hi : (i : ℕ) < b
  · simp only [hi, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨(i : ℕ) + (r - b), by omega⟩]
    · rw [stdBootRingMatrix_pow_apply R N r a hb]; simp [hi]
    · intro j _ hj; rw [stdBootRingMatrix_pow_apply R N r a hb]
      have hne : (j : ℕ) ≠ (i : ℕ) + (r - b) := fun h ↦ hj (Fin.ext h)
      have hnle : ¬ (b ≤ (i : ℕ)) := by omega
      simp [hi, hne, hnle]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hi, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨(i : ℕ) - b, by omega⟩]
    · rw [stdBootRingMatrix_pow_apply R N r a hb]
      have hle : b ≤ (i : ℕ) := by omega
      simp [hi, hle]
    · intro j _ hj; rw [stdBootRingMatrix_pow_apply R N r a hb]
      have hne : (j : ℕ) ≠ (i : ℕ) - b := fun h ↦ hj (Fin.ext h)
      simp [hi, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Repaired matrix-vector and Hadamard-product formula for `stdBootMatrix N r ^ (a * r + b)`. -/
theorem stdBootMatrix_pow_mulVec (N r a : ℕ) [Fact (IsPowerOfTwo N)] {b : ℕ} (hb : b < r)
    (v : Fin r → NegacyclicField N) :
    (stdBootMatrix N r ^ (a * r + b)).mulVec v =
      (fun i : Fin r ↦
          if (i : ℕ) < b then (negacyclicGen ℚ N) ^ (a + 1) else (negacyclicGen ℚ N) ^ a) *
        (fun i : Fin r ↦
          if hi : (i : ℕ) < b then v ⟨(i : ℕ) + (r - b), by omega⟩
          else v ⟨(i : ℕ) - b, by omega⟩) := by
  rw [stdBootMatrix_eq_stdBootRingMatrix, stdBootRingMatrix_pow_mulVec ℚ N r a hb]
  ext i; simp only [Pi.mul_apply]; split_ifs <;> rfl

/-! ### 2. Half-Period Negation and `ℚ`-Linear Independence -/

private lemma cyclicPredPerm_iterate_sub {r : ℕ} (b : Fin r) (t : Fin (b : ℕ)) :
    (cyclicPredPerm r)^[(t : ℕ)] b = ⟨(b : ℕ) - (t : ℕ), by omega⟩ := by
  ext; rw [cyclicPredPerm_iterate_val]
  let b0 : ℕ := (b : ℕ); let t0 : ℕ := (t : ℕ)
  have hb : b0 < r := b.isLt; have ht : t0 < b0 := t.isLt
  have hr1 : r - 1 + 1 = r := by omega
  have hb0 : b0 = (b0 - t0) + t0 := by omega
  have heq : b0 + t0 * (r - 1) = (b0 - t0) + t0 * r := by
    calc b0 + t0 * (r - 1) = (b0 - t0) + t0 * (r - 1 + 1) := by (conv_lhs => rw [hb0]); ring
      _ = (b0 - t0) + t0 * r := by rw [hr1]
  change (b0 + t0 * (r - 1)) % r = b0 - t0
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private lemma cyclicPredPerm_iterate_eq_zero_iff {r : ℕ} (hr : 0 < r) (b i : Fin r) :
    (cyclicPredPerm r)^[(b : ℕ)] i = ⟨0, hr⟩ ↔ i = b := by
  constructor
  · intro h
    have hval := congrArg Fin.val h; rw [cyclicPredPerm_iterate_val] at hval; dsimp at hval
    let b0 : ℕ := (b : ℕ); let i0 : ℕ := (i : ℕ)
    have hb : b0 < r := b.isLt; have hi : i0 < r := i.isLt
    have hr1 : r - 1 + 1 = r := by omega
    have hsub : i0 + r = (i0 + r - b0) + b0 := by omega
    have heq : i0 + b0 * (r - 1) + r = (i0 + r - b0) + b0 * r := by
      calc i0 + b0 * (r - 1) + r = (i0 + r) + b0 * (r - 1) := by ring
        _ = (i0 + r - b0) + b0 * (r - 1 + 1) := by (conv_lhs => rw [hsub]); ring
        _ = (i0 + r - b0) + b0 * r := by rw [hr1]
    have hmod : (i0 + b0 * (r - 1)) % r = (i0 + r - b0) % r := by
      rw [← Nat.add_mod_right (i0 + b0 * (r - 1)) r, heq, Nat.add_mul_mod_self_right]
    change (i0 + b0 * (r - 1)) % r = 0 at hval; rw [hmod] at hval; ext; change i0 = b0
    by_cases hib : i0 < b0
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [show i0 + r - b0 = (i0 - b0) + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rintro rfl; ext; rw [cyclicPredPerm_iterate_val]
    have hi := i.isLt; have hr1 : 1 + (r - 1) = r := by omega
    calc ((i : ℕ) + (i : ℕ) * (r - 1)) % r = ((i : ℕ) * (1 + (r - 1))) % r := by ring_nf
      _ = ((i : ℕ) * r) % r := by rw [hr1]
      _ = 0 := Nat.mul_mod_left _ _

/-- Action of `cyclicMonomialMatrix N u ^ (a * r + b)` on the first standard basis vector `e_0`. -/
theorem cyclicMonomialMatrix_pow_mulVec_single_zero (N : ℕ) {r : ℕ} (hr : 0 < r)
    (u : Fin r → Fin (2 * N)) (a : ℕ) (b : Fin r) :
    (cyclicMonomialMatrix N u ^ (a * r + (b : ℕ))).mulVec
        (Pi.single ⟨0, hr⟩ (1 : NegacyclicField N)) =
      ((negacyclicGen ℚ N) ^
          (a * ∑ t : Fin r, (u t : ℕ) +
            ∑ t : Fin (b : ℕ), (u ⟨(b : ℕ) - (t : ℕ), by omega⟩ : ℕ))) •
        Pi.single b (1 : NegacyclicField N) := by
  rw [pow_add, mul_comm a r, pow_mul, cyclicMonomialMatrix_pow_dim, smul_one_pow,
    Matrix.smul_mul, one_mul]; ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Pi.single_apply]
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · simp only [↓reduceIte, mul_one, cyclicMonomialMatrix_pow,
      cyclicPredPerm_iterate_eq_zero_iff hr b i]
    by_cases hib : i = b
    · subst hib; rw [← pow_mul, mul_comm (∑ k : Fin r, (u k : ℕ)) a]
      simp only [↓reduceIte, mul_one, ← pow_add]
      congr 1; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [cyclicPredPerm_iterate_sub]
    · simp [hib]
  · intro j _ hj; simp [hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma mmpmRepMatrix_eq_pow_val {N r : ℕ} [hN : Fact (IsPowerOfTwo N)] (hr : 0 < r)
    (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r) (k : ZMod (2 * N * r)) :
    mmpmRepMatrix Φ k = (mmpmRepMatrix Φ 1) ^ k.val := by
  have : NeZero (2 * N * r) := ⟨Nat.ne_of_gt (Nat.mul_pos (by linarith [hN.out.pos]) hr)⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  exact mmpmRepMatrix_natCast Φ k.val

private lemma gen_pow_div_mod_dim (N : ℕ) (E : ℕ) :
    (negacyclicGen ℚ N) ^ E = ((-1 : ℚ) ^ (E / N)) • (negacyclicGen ℚ N) ^ (E % N) := by
  conv_lhs => rw [← Nat.div_add_mod E N]
  rw [pow_add, pow_mul, negacyclicGen_pow_eq_neg_one, Algebra.smul_def, map_pow, map_neg, map_one]

private lemma neg_one_pow_or (k : ℕ) : (-1 : ℚ) ^ k = 1 ∨ (-1 : ℚ) ^ k = -1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih => rcases ih with h | h <;> simp [pow_succ, h]

/-- If `Φ(1) = cyclicMonomialMatrix N u` with `orderOf (x ^ (∑_i u_i)) = 2 * N`, then
`Φ(N * r) = -I_r`. -/
theorem mmpmRepMatrix_half_eq_neg_one {N r : ℕ} [hN : Fact (IsPowerOfTwo N)]
    (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r) (u : Fin r → Fin (2 * N))
    (hΦ : mmpmRepMatrix Φ 1 = cyclicMonomialMatrix N u)
    (hu : orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) = 2 * N) :
    mmpmRepMatrix Φ ((N * r : ℕ) : ZMod (2 * N * r)) = -1 := by
  rw [mmpmRepMatrix_natCast, hΦ, mul_comm N r, pow_mul, cyclicMonomialMatrix_pow_dim, smul_one_pow]
  set y : NegacyclicField N := (negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))
  have hsq : (y ^ N) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm N 2, ← pow_mul, pow_mul' (negacyclicGen ℚ N),
      negacyclicGen_pow_two_mul, one_pow]
  rcases sq_eq_one_iff.mp hsq with h1 | hneg1
  · exfalso; have hdvd := orderOf_dvd_of_pow_eq_one h1; rw [hu] at hdvd
    linarith [Nat.le_of_dvd hN.out.pos hdvd, hN.out.pos]
  · rw [hneg1, neg_one_smul]

/-- Every orbit vector `Φ(k + i) e_0` belongs to `MMIV N r`. -/
theorem mmpmRepMatrix_mulVec_single_zero_mem_mmiv {N r : ℕ} [hN : Fact (IsPowerOfTwo N)]
    (hr : 0 < r) (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r)
    (u : Fin r → Fin (2 * N)) (hΦ : mmpmRepMatrix Φ 1 = cyclicMonomialMatrix N u)
    (k : ZMod (2 * N * r)) (i : Fin (N * r)) :
    (mmpmRepMatrix Φ (k + ((i : ℕ) : ZMod (2 * N * r)))).mulVec
        (Pi.single ⟨0, hr⟩ (1 : NegacyclicField N)) ∈ MMIV N r := by
  set m := (k + ((i : ℕ) : ZMod (2 * N * r))).val
  rw [mmpmRepMatrix_eq_pow_val hr Φ, hΦ]
  have hm : (m / r) * r + m % r = m := by rw [mul_comm, Nat.div_add_mod]
  let b : Fin r := ⟨m % r, Nat.mod_lt m hr⟩
  set E := (m / r) * ∑ t : Fin r, (u t : ℕ) +
    ∑ t : Fin (b : ℕ), (u ⟨(b : ℕ) - (t : ℕ), by omega⟩ : ℕ)
  change (cyclicMonomialMatrix N u ^ m).mulVec _ ∈ MMIV N r
  rw [← hm, cyclicMonomialMatrix_pow_mulVec_single_zero N hr u (m / r) b, mem_mmiv_iff]
  exact ⟨⟨E % (2 * N), Nat.mod_lt E (by linarith [hN.out.pos])⟩, b,
    by simp [E, negacyclicGen_pow_mod_two_mul]⟩

private lemma stdMonomialBasis_linearIndependent (N r : ℕ) [hN : Fact (IsPowerOfTwo N)] :
    LinearIndependent ℚ (fun p : Fin r × Fin N ↦
      ((negacyclicGen ℚ N) ^ (p.2 : ℕ)) • Pi.single p.1 (1 : NegacyclicField N)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg ⟨b, a⟩
  have heval := congrArg (fun f : Fin r → NegacyclicField N ↦
    negacyclicCoeff hN.out.pos (f b) a) hg
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, negacyclicCoeff_sum,
    negacyclicCoeff_zero] at heval
  rw [Finset.sum_eq_single (b, a)] at heval
  · simp only [Pi.single_eq_same, smul_eq_mul, mul_one, negacyclicCoeff_smul,
      negacyclicCoeff_gen_pow, ↓reduceIte] at heval; exact heval
  · rintro ⟨b', a'⟩ _ hne
    by_cases hbb : b' = b
    · subst hbb; have haa : a' ≠ a := fun h ↦ hne (Prod.ext rfl h)
      simp [Pi.single_eq_same, negacyclicCoeff_smul, negacyclicCoeff_gen_pow, haa]
    · simp [Pi.single_eq_of_ne (Ne.symm hbb)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma cyclicMonomialMatrix_pow_ne_pm_single_zero {N r : ℕ} [hN : Fact (IsPowerOfTwo N)]
    (hr : 0 < r) (u : Fin r → Fin (2 * N))
    (hu : orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) = 2 * N)
    {d : ℕ} (hd_pos : 0 < d) (hd_lt : d < N * r) (c : ℚ) (hc : c = 1 ∨ c = -1) :
    (cyclicMonomialMatrix N u ^ d).mulVec (Pi.single ⟨0, hr⟩ (1 : NegacyclicField N)) ≠
      c • Pi.single ⟨0, hr⟩ (1 : NegacyclicField N) := by
  intro heq
  let m := d / r; let b : Fin r := ⟨d % r, Nat.mod_lt d hr⟩
  have hdiv : m * r + (b : ℕ) = d := by dsimp [m, b]; rw [mul_comm, Nat.div_add_mod]
  rw [← hdiv, cyclicMonomialMatrix_pow_mulVec_single_zero N hr u m b] at heq
  have hc_ne : (c : NegacyclicField N) ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hb0 : (b : ℕ) = 0 := by
    by_contra hne; have h0 := congrFun heq ⟨0, hr⟩
    have hb_ne : (⟨0, hr⟩ : Fin r) ≠ b := fun h ↦ hne (congrArg Fin.val h).symm
    simp only [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hb_ne, smul_zero] at h0
    rw [Algebra.smul_def, mul_one] at h0; exact hc_ne h0.symm
  have hd_eq : d = m * r := by omega
  have hm_pos : 0 < m := by nlinarith
  have hm_lt : m < N := by nlinarith
  have h0 := congrFun heq ⟨0, hr⟩; rw [show b = ⟨0, hr⟩ from Fin.ext hb0] at h0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one] at h0
  rw [Algebra.smul_def, mul_one, mul_comm m, pow_mul] at h0
  set y : NegacyclicField N := (negacyclicGen ℚ N) ^ (∑ t : Fin r, (u t : ℕ))
  have hsq : y ^ (2 * m) = 1 := by
    rw [mul_comm 2 m, pow_mul, h0]; rcases hc with rfl | rfl <;> norm_num
  have hdvd := orderOf_dvd_of_pow_eq_one hsq; rw [hu] at hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd; omega

/-- For every `k ∈ ZMod (2 * N * r)`, the `N * r` vectors `i ↦ Φ(k + i) e_0` (`i ∈ Fin (N * r)`)
are `ℚ`-linearly independent. -/
theorem mmpmRepMatrix_mulVec_single_zero_linearIndependent {N r : ℕ} [hN : Fact (IsPowerOfTwo N)]
    (hr : 0 < r) (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r)
    (u : Fin r → Fin (2 * N)) (hΦ : mmpmRepMatrix Φ 1 = cyclicMonomialMatrix N u)
    (hu : orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) = 2 * N)
    (k : ZMod (2 * N * r)) :
    LinearIndependent ℚ (fun i : Fin (N * r) ↦
      (mmpmRepMatrix Φ (k + ((i : ℕ) : ZMod (2 * N * r)))).mulVec
        (Pi.single ⟨0, hr⟩ (1 : NegacyclicField N))) := by
  let e0 : Fin r → NegacyclicField N := Pi.single ⟨0, hr⟩ 1
  let B := fun p : Fin r × Fin N ↦
    ((negacyclicGen ℚ N) ^ (p.2 : ℕ)) • Pi.single p.1 (1 : NegacyclicField N)
  have hdecomp : ∀ i : Fin (N * r), ∃ (p : Fin r × Fin N) (s : ℚ),
      (s = 1 ∨ s = -1) ∧
        (mmpmRepMatrix Φ (k + ((i : ℕ) : ZMod (2 * N * r)))).mulVec e0 = s • B p := by
    intro i; set m := (k + ((i : ℕ) : ZMod (2 * N * r))).val
    let b : Fin r := ⟨m % r, Nat.mod_lt m hr⟩
    have hm : (m / r) * r + (b : ℕ) = m := by dsimp [b]; rw [mul_comm, Nat.div_add_mod]
    set E := (m / r) * ∑ t : Fin r, (u t : ℕ) +
      ∑ t : Fin (b : ℕ), (u ⟨(b : ℕ) - (t : ℕ), by omega⟩ : ℕ)
    let a : Fin N := ⟨E % N, Nat.mod_lt E hN.out.pos⟩
    refine ⟨(b, a), (-1 : ℚ) ^ (E / N), neg_one_pow_or (E / N), ?_⟩
    rw [mmpmRepMatrix_eq_pow_val hr Φ, hΦ]; change (cyclicMonomialMatrix N u ^ m).mulVec e0 = _
    rw [← hm, cyclicMonomialMatrix_pow_mulVec_single_zero N hr u (m / r) b, gen_pow_div_mod_dim N E]
    ext j; simp [B, a, Algebra.smul_def, mul_assoc]
  choose p s hs hw using hdecomp
  have hp_inj : Function.Injective p := by
    intro i₁ i₂ hp_eq; by_contra hne
    suffices hlt_absurd : ∀ a b : Fin (N * r), (a : ℕ) < (b : ℕ) → p a ≠ p b by
      rcases lt_trichotomy (i₁ : ℕ) (i₂ : ℕ) with hlt | heq | hgt
      · exact hlt_absurd i₁ i₂ hlt hp_eq
      · exact hne (Fin.ext heq)
      · exact hlt_absurd i₂ i₁ hgt hp_eq.symm
    intro a b hab hpab
    let c : ℚ := s b * s a
    have hc : c = 1 ∨ c = -1 := by
      rcases hs a with ha | ha <;> rcases hs b with hb | hb <;> simp [c, ha, hb]
    have hrel : (mmpmRepMatrix Φ (k + ((b : ℕ) : ZMod (2 * N * r)))).mulVec e0 =
        c • (mmpmRepMatrix Φ (k + ((a : ℕ) : ZMod (2 * N * r)))).mulVec e0 := by
      rw [hw b, hw a, hpab, smul_smul]
      have hsa : s a * s a = 1 := by rcases hs a with h | h <;> simp [h]
      rw [mul_assoc, hsa, mul_one]
    have hact := congrArg
      (Matrix.mulVec (mmpmRepMatrix Φ (-(k + ((a : ℕ) : ZMod (2 * N * r)))))) hrel
    have hlin : (mmpmRepMatrix Φ (-(k + ((a : ℕ) : ZMod (2 * N * r))))).mulVec
        (c • (mmpmRepMatrix Φ (k + ((a : ℕ) : ZMod (2 * N * r)))).mulVec e0) = c • e0 := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← mmpmRepMatrix_add, neg_add_cancel,
        mmpmRepMatrix_zero, Matrix.one_mulVec]
    have hlhs : (mmpmRepMatrix Φ (-(k + ((a : ℕ) : ZMod (2 * N * r))))).mulVec
        ((mmpmRepMatrix Φ (k + ((b : ℕ) : ZMod (2 * N * r)))).mulVec e0) =
        (cyclicMonomialMatrix N u ^ ((b : ℕ) - (a : ℕ))).mulVec e0 := by
      rw [Matrix.mulVec_mulVec, ← mmpmRepMatrix_add]
      have hdiff : -(k + ((a : ℕ) : ZMod (2 * N * r))) + (k + ((b : ℕ) : ZMod (2 * N * r))) =
          (((b : ℕ) - (a : ℕ) : ℕ) : ZMod (2 * N * r)) := by rw [Nat.cast_sub hab.le]; ring
      rw [hdiff, mmpmRepMatrix_natCast, hΦ]
    rw [hlhs, hlin] at hact
    exact cyclicMonomialMatrix_pow_ne_pm_single_zero hr u hu (by omega)
      (by have := b.isLt; omega) c hc hact
  have hB_indep := (stdMonomialBasis_linearIndependent N r).comp p hp_inj
  rw [Fintype.linearIndependent_iff] at hB_indep ⊢; intro g hg i
  have hg' : ∑ j : Fin (N * r), (g j * s j) • B (p j) = 0 := by
    rw [← hg]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hw j, mul_smul]
  have hgs := hB_indep (fun j ↦ g j * s j) hg' i
  have hs_ne : s i ≠ 0 := by rcases hs i with h | h <;> norm_num [h]
  exact (mul_eq_zero.mp hgs).resolve_right hs_ne

/-! ### 3. Test Polynomial Vectors and Coefficient Look-Up -/

/-- Test polynomial vector `v_k = ∑_{i ∈ Fin (N * r)} v_i Φ(k - i) e_0`. -/
noncomputable def testPolyVec {N r : ℕ} [Fact (IsPowerOfTwo N)] (hr : 0 < r)
    (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r)
    (v : ZMod (2 * N * r) → ℚ) (k : ZMod (2 * N * r)) : Fin r → NegacyclicField N :=
  ∑ i : Fin (N * r),
    v (i : ℕ) • (mmpmRepMatrix Φ (k - ((i : ℕ) : ZMod (2 * N * r)))).mulVec
      (Pi.single ⟨0, hr⟩ (1 : NegacyclicField N))

theorem testPolyVec_def {N r : ℕ} [Fact (IsPowerOfTwo N)] (hr : 0 < r)
    (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r)
    (v : ZMod (2 * N * r) → ℚ) (k : ZMod (2 * N * r)) :
    testPolyVec hr Φ v k =
      ∑ i : Fin (N * r),
        v (i : ℕ) • (mmpmRepMatrix Φ (k - ((i : ℕ) : ZMod (2 * N * r)))).mulVec
          (Pi.single ⟨0, hr⟩ (1 : NegacyclicField N)) := by rfl

/-- The `N * r` spanning vectors `i ↦ Φ(k - i) e_0` are `ℚ`-linearly independent. -/
theorem mmpmRepMatrix_sub_mulVec_single_zero_linearIndependent {N r : ℕ}
    [hN : Fact (IsPowerOfTwo N)] (hr : 0 < r)
    (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r)
    (u : Fin r → Fin (2 * N)) (hΦ : mmpmRepMatrix Φ 1 = cyclicMonomialMatrix N u)
    (hu : orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) = 2 * N)
    (k : ZMod (2 * N * r)) :
    LinearIndependent ℚ (fun i : Fin (N * r) ↦
      (mmpmRepMatrix Φ (k - ((i : ℕ) : ZMod (2 * N * r)))).mulVec
        (Pi.single ⟨0, hr⟩ (1 : NegacyclicField N))) := by
  have hNr : 0 < N * r := Nat.mul_pos hN.out.pos hr
  let rev : Fin (N * r) ≃ Fin (N * r) :=
    { toFun := fun i ↦ ⟨N * r - 1 - (i : ℕ), by omega⟩
      invFun := fun i ↦ ⟨N * r - 1 - (i : ℕ), by omega⟩
      left_inv := fun i ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  let k' : ZMod (2 * N * r) := k - ((N * r - 1 : ℕ) : ZMod (2 * N * r))
  have hbase := (mmpmRepMatrix_mulVec_single_zero_linearIndependent hr Φ u hΦ hu k').comp
    rev rev.injective
  have hfun : (fun i : Fin (N * r) ↦
      (mmpmRepMatrix Φ (k' + ((rev i : ℕ) : ZMod (2 * N * r)))).mulVec
        (Pi.single ⟨0, hr⟩ (1 : NegacyclicField N))) =
      (fun i : Fin (N * r) ↦
        (mmpmRepMatrix Φ (k - ((i : ℕ) : ZMod (2 * N * r)))).mulVec
          (Pi.single ⟨0, hr⟩ (1 : NegacyclicField N))) := by
    funext i; dsimp [rev, k']; congr 2
    have hi : (i : ℕ) ≤ N * r - 1 := by have := i.isLt; omega
    rw [Nat.cast_sub hi]; ring
  exact hfun ▸ hbase

/-- Half-period negation `v_{k + Nr} = -v_k` for test polynomial vectors. -/
theorem testPolyVec_add_half {N r : ℕ} [Fact (IsPowerOfTwo N)] (hr : 0 < r)
    (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r)
    (u : Fin r → Fin (2 * N)) (hΦ : mmpmRepMatrix Φ 1 = cyclicMonomialMatrix N u)
    (hu : orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) = 2 * N)
    (v : ZMod (2 * N * r) → ℚ) (k : ZMod (2 * N * r)) :
    testPolyVec hr Φ v (k + ((N * r : ℕ) : ZMod (2 * N * r))) = -testPolyVec hr Φ v k := by
  rw [testPolyVec_def, testPolyVec_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hshift : k + ((N * r : ℕ) : ZMod (2 * N * r)) - ((i : ℕ) : ZMod (2 * N * r)) =
      ((N * r : ℕ) : ZMod (2 * N * r)) + (k - ((i : ℕ) : ZMod (2 * N * r))) := by ring
  rw [hshift, mmpmRepMatrix_add, mmpmRepMatrix_half_eq_neg_one Φ u hΦ hu, neg_one_mul,
    Matrix.neg_mulVec, smul_neg]

/-- Representation equivariance `Φ(l) v_k = v_{k + l}`. -/
theorem mmpmRepMatrix_mulVec_testPolyVec {N r : ℕ} [Fact (IsPowerOfTwo N)] (hr : 0 < r)
    (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r)
    (v : ZMod (2 * N * r) → ℚ) (k l : ZMod (2 * N * r)) :
    (mmpmRepMatrix Φ l).mulVec (testPolyVec hr Φ v k) = testPolyVec hr Φ v (k + l) := by
  rw [testPolyVec_def, testPolyVec_def, mulVec_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← mmpmRepMatrix_add]; congr 2; ring

/-- When `v` is nega-cyclic (`v_{Nr + l} = -v_l`), for every `i ∈ ZMod (2 * N * r)` there is a
unique `l ∈ Fin (N * r)` whose basis vector `Φ(-l) e_0` in `v_0` equals `± Φ(-i) e_0`, its
summand in `v_0` equals `v_i Φ(-i) e_0`, and `Φ(i)` maps `v_i Φ(-i) e_0` to `v_i e_0`. -/
theorem testPolyVec_zero_unique_term {N r : ℕ} [hN : Fact (IsPowerOfTwo N)] (hr : 0 < r)
    (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r)
    (u : Fin r → Fin (2 * N)) (hΦ : mmpmRepMatrix Φ 1 = cyclicMonomialMatrix N u)
    (hu : orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) = 2 * N)
    {v : ZMod (2 * N * r) → ℚ} (hv : ∀ l : Fin (N * r), v ((N * r : ℕ) + (l : ℕ)) = -v (l : ℕ))
    (i : ZMod (2 * N * r)) :
    let e0 : Fin r → NegacyclicField N := Pi.single ⟨0, hr⟩ 1
    (∃! l : Fin (N * r),
        ((mmpmRepMatrix Φ (0 - ((l : ℕ) : ZMod (2 * N * r)))).mulVec e0 =
            (mmpmRepMatrix Φ (-i)).mulVec e0 ∨
          (mmpmRepMatrix Φ (0 - ((l : ℕ) : ZMod (2 * N * r)))).mulVec e0 =
            -(mmpmRepMatrix Φ (-i)).mulVec e0) ∧
        v (l : ℕ) • (mmpmRepMatrix Φ (0 - ((l : ℕ) : ZMod (2 * N * r)))).mulVec e0 =
          v i • (mmpmRepMatrix Φ (-i)).mulVec e0) ∧
      (mmpmRepMatrix Φ i).mulVec (v i • (mmpmRepMatrix Φ (-i)).mulVec e0) = v i • e0 := by
  intro e0
  have hNr : 0 < N * r := Nat.mul_pos hN.out.pos hr
  have h2Nr : 2 * N * r = 2 * (N * r) := by ring
  have : NeZero (2 * N * r) := ⟨by omega⟩
  let l₀ : Fin (N * r) := ⟨i.val % (N * r), Nat.mod_lt _ hNr⟩
  have hl₀_prop :
      ((mmpmRepMatrix Φ (0 - ((l₀ : ℕ) : ZMod (2 * N * r)))).mulVec e0 =
          (mmpmRepMatrix Φ (-i)).mulVec e0 ∨
        (mmpmRepMatrix Φ (0 - ((l₀ : ℕ) : ZMod (2 * N * r)))).mulVec e0 =
          -(mmpmRepMatrix Φ (-i)).mulVec e0) ∧
      v (l₀ : ℕ) • (mmpmRepMatrix Φ (0 - ((l₀ : ℕ) : ZMod (2 * N * r)))).mulVec e0 =
        v i • (mmpmRepMatrix Φ (-i)).mulVec e0 := by
    have hival := i.val_lt
    by_cases hlt : i.val < N * r
    · have hcast : ((l₀ : ℕ) : ZMod (2 * N * r)) = i := by
        dsimp [l₀]; rw [Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]
      simp [hcast]
    · have hl₀_eq : (l₀ : ℕ) = i.val - N * r := by
        dsimp [l₀]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hi_decomp : i = ((N * r : ℕ) : ZMod (2 * N * r)) + ((l₀ : ℕ) : ZMod (2 * N * r)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val i]
        rw [hl₀_eq, ← Nat.cast_add, show N * r + (i.val - N * r) = i.val by omega]
      have hneg_l₀ : 0 - ((l₀ : ℕ) : ZMod (2 * N * r)) =
          ((N * r : ℕ) : ZMod (2 * N * r)) + (-i) := by rw [hi_decomp]; ring
      have hmat : (mmpmRepMatrix Φ (0 - ((l₀ : ℕ) : ZMod (2 * N * r)))).mulVec e0 =
          -(mmpmRepMatrix Φ (-i)).mulVec e0 := by
        rw [hneg_l₀, mmpmRepMatrix_add, mmpmRepMatrix_half_eq_neg_one Φ u hΦ hu, neg_one_mul,
          Matrix.neg_mulVec]
      refine ⟨Or.inr hmat, ?_⟩; rw [hmat, hi_decomp, hv l₀, smul_neg, neg_smul]
  refine ⟨⟨l₀, hl₀_prop, fun l hl ↦ ?_⟩, ?_⟩
  · by_contra hne
    have hind := Fintype.linearIndependent_iff.mp
      (mmpmRepMatrix_sub_mulVec_single_zero_linearIndependent hr Φ u hΦ hu 0)
    have hrel : ∃ s : ℚ, (s = 1 ∨ s = -1) ∧
        (mmpmRepMatrix Φ (0 - ((l : ℕ) : ZMod (2 * N * r)))).mulVec e0 =
          s • (mmpmRepMatrix Φ (0 - ((l₀ : ℕ) : ZMod (2 * N * r)))).mulVec e0 := by
      rcases hl.1 with h1 | h1 <;> rcases hl₀_prop.1 with h2 | h2
      · exact ⟨1, Or.inl rfl, by rw [h1, h2, one_smul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h1, h2, neg_one_smul, neg_neg]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h1, h2, neg_one_smul]⟩
      · exact ⟨1, Or.inl rfl, by rw [h1, h2, one_smul]⟩
    rcases hrel with ⟨s, _, hs_eq⟩
    let g : Fin (N * r) → ℚ := fun m ↦ if m = l then 1 else if m = l₀ then -s else 0
    have hg0 : ∑ m : Fin (N * r),
        g m • (mmpmRepMatrix Φ (0 - ((m : ℕ) : ZMod (2 * N * r)))).mulVec e0 = 0 := by
      classical
      rw [Finset.sum_eq_add l l₀ hne]
      · simp only [g, ↓reduceIte, Ne.symm hne, one_smul, neg_smul]; rw [hs_eq, add_neg_cancel]
      · rintro m _ ⟨hml, hml₀⟩; simp [g, hml, hml₀]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h1 : g l = 0 := hind g hg0 l; simp [g] at h1
  · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← mmpmRepMatrix_add, add_neg_cancel,
      mmpmRepMatrix_zero, Matrix.one_mulVec]

/-- When `v` is nega-cyclic, for every `i ∈ ZMod (2 * N * r)`, the constant term of coordinate `0`
of `Φ(i) v_0` equals `v_i`. -/
theorem negacyclicCoeff_mmpmRepMatrix_mulVec_testPolyVec_zero {N r : ℕ}
    [hN : Fact (IsPowerOfTwo N)] (hr : 0 < r)
    (Φ : Multiplicative (ZMod (2 * N * r)) →* mmpmSubgroup N r)
    (u : Fin r → Fin (2 * N)) (hΦ : mmpmRepMatrix Φ 1 = cyclicMonomialMatrix N u)
    (hu : orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) = 2 * N)
    {v : ZMod (2 * N * r) → ℚ} (hv : ∀ l : Fin (N * r), v ((N * r : ℕ) + (l : ℕ)) = -v (l : ℕ))
    (i : ZMod (2 * N * r)) :
    negacyclicCoeff hN.out.pos
      ((mmpmRepMatrix Φ i).mulVec (testPolyVec hr Φ v 0) ⟨0, hr⟩) ⟨0, hN.out.pos⟩ = v i := by
  have hNr : 0 < N * r := Nat.mul_pos hN.out.pos hr
  have : NeZero (2 * N * r) := ⟨by linarith⟩
  rcases testPolyVec_zero_unique_term hr Φ u hΦ hu hv i with ⟨⟨l₀, hl₀, hl₀_uniq⟩, htrans⟩
  rw [mmpmRepMatrix_mulVec_testPolyVec, zero_add, testPolyVec_def]
  simp only [Finset.sum_apply, negacyclicCoeff_sum]; rw [Finset.sum_eq_single l₀]
  · have hterm : v (l₀ : ℕ) • (mmpmRepMatrix Φ (i - ((l₀ : ℕ) : ZMod (2 * N * r)))).mulVec
        (Pi.single ⟨0, hr⟩ (1 : NegacyclicField N)) =
        v i • Pi.single ⟨0, hr⟩ (1 : NegacyclicField N) := by
      calc v (l₀ : ℕ) •
            (mmpmRepMatrix Φ (i - ((l₀ : ℕ) : ZMod (2 * N * r)))).mulVec (Pi.single ⟨0, hr⟩ 1)
          = (mmpmRepMatrix Φ i).mulVec (v (l₀ : ℕ) •
              (mmpmRepMatrix Φ (0 - ((l₀ : ℕ) : ZMod (2 * N * r)))).mulVec
                (Pi.single ⟨0, hr⟩ 1)) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← mmpmRepMatrix_add]; congr 3; ring
        _ = (mmpmRepMatrix Φ i).mulVec
              (v i • (mmpmRepMatrix Φ (-i)).mulVec (Pi.single ⟨0, hr⟩ 1)) := by rw [hl₀.2]
        _ = v i • Pi.single ⟨0, hr⟩ 1 := htrans
    rw [congrFun hterm ⟨0, hr⟩]
    simp only [Pi.smul_apply, Pi.single_eq_same, negacyclicCoeff_smul, negacyclicCoeff_one,
      ↓reduceIte, mul_one]
  · intro m _ hm_ne; simp only [Pi.smul_apply, negacyclicCoeff_smul]
    suffices hc0 : negacyclicCoeff hN.out.pos
        ((mmpmRepMatrix Φ (i - ((m : ℕ) : ZMod (2 * N * r)))).mulVec
          (Pi.single ⟨0, hr⟩ (1 : NegacyclicField N)) ⟨0, hr⟩) ⟨0, hN.out.pos⟩ = 0 by
      rw [hc0, mul_zero]
    set z := i - ((m : ℕ) : ZMod (2 * N * r))
    have hz_ne_zero : z ≠ 0 := fun hz0 ↦ hm_ne (hl₀_uniq m
      ⟨Or.inl (by simp [sub_eq_zero.mp hz0]), by simp [sub_eq_zero.mp hz0]⟩)
    have hz_ne_half : z ≠ ((N * r : ℕ) : ZMod (2 * N * r)) := fun hzh ↦ by
      have hi_eq : i = ((N * r : ℕ) : ZMod (2 * N * r)) + ((m : ℕ) : ZMod (2 * N * r)) := by
        dsimp [z] at hzh; linear_combination hzh
      have hneg_m : 0 - ((m : ℕ) : ZMod (2 * N * r)) =
          ((N * r : ℕ) : ZMod (2 * N * r)) + (-i) := by rw [hi_eq]; ring
      have hmat : (mmpmRepMatrix Φ (0 - ((m : ℕ) : ZMod (2 * N * r)))).mulVec
          (Pi.single ⟨0, hr⟩ 1) = -(mmpmRepMatrix Φ (-i)).mulVec (Pi.single ⟨0, hr⟩ 1) := by
        rw [hneg_m, mmpmRepMatrix_add, mmpmRepMatrix_half_eq_neg_one Φ u hΦ hu, neg_one_mul,
          Matrix.neg_mulVec]
      refine hm_ne (hl₀_uniq m ⟨Or.inr hmat, ?_⟩); rw [hmat, hi_eq, hv m, smul_neg, neg_smul]
    rw [mmpmRepMatrix_eq_pow_val hr Φ z, hΦ]
    let a := z.val / r; let b : Fin r := ⟨z.val % r, Nat.mod_lt _ hr⟩
    have hz_div : a * r + (b : ℕ) = z.val := by dsimp [a, b]; rw [mul_comm, Nat.div_add_mod]
    rw [← hz_div, cyclicMonomialMatrix_pow_mulVec_single_zero N hr u a b]
    by_cases hb0 : (b : ℕ) = 0
    · rw [show b = ⟨0, hr⟩ from Fin.ext hb0]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one]
      have hz_lt : z.val < 2 * N * r := z.val_lt
      have hz_pos : 0 < z.val := by
        by_contra h0; have hz0 : z.val = 0 := by omega
        exact hz_ne_zero (by rw [← ZMod.natCast_zmod_val z, hz0, Nat.cast_zero])
      have hz_ne_Nr : z.val ≠ N * r := fun hval ↦
        hz_ne_half (by rw [← ZMod.natCast_zmod_val z, hval])
      have hz_eq : z.val = a * r := by omega
      have ha_pos : 0 < a := by nlinarith
      have ha_lt : a < 2 * N := by nlinarith
      have ha_ne : a ≠ N := fun haN ↦ hz_ne_Nr (by rw [hz_eq, haN])
      set E := a * ∑ t : Fin r, (u t : ℕ)
      have hE_mod_ne_zero : E % N ≠ 0 := fun hE0 ↦ by
        rcases Nat.dvd_of_mod_eq_zero hE0 with ⟨q, hq⟩
        set y : NegacyclicField N := (negacyclicGen ℚ N) ^ (∑ t : Fin r, (u t : ℕ))
        have hsq : y ^ (2 * a) = 1 := by
          calc y ^ (2 * a) = (negacyclicGen ℚ N) ^ (2 * E) := by
                dsimp [y, E]; rw [← pow_mul]; congr 1; ring
            _ = ((negacyclicGen ℚ N) ^ (2 * N)) ^ q := by rw [← pow_mul]; congr 1; rw [hq]; ring
            _ = 1 := by rw [negacyclicGen_pow_two_mul, one_pow]
        have hdvd := orderOf_dvd_of_pow_eq_one hsq; rw [hu] at hdvd
        rcases (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd with ⟨k, hk⟩
        have hk_pos : 0 < k := by nlinarith
        have hk_lt : k < 2 := by nlinarith [hN.out.pos]
        exact ha_ne (by nlinarith)
      rw [gen_pow_div_mod_dim N E, negacyclicCoeff_smul]
      let rN : Fin N := ⟨E % N, Nat.mod_lt E hN.out.pos⟩
      have hrN_ne : rN ≠ ⟨0, hN.out.pos⟩ := fun h ↦ hE_mod_ne_zero (congrArg Fin.val h)
      change _ * negacyclicCoeff hN.out.pos ((negacyclicGen ℚ N) ^ (rN : ℕ)) ⟨0, hN.out.pos⟩ = 0
      rw [negacyclicCoeff_gen_pow]; simp [hrN_ne]
    · simp [Pi.single_eq_of_ne
        (show (⟨0, hr⟩ : Fin r) ≠ b from fun h ↦ hb0 (congrArg Fin.val h).symm)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

end Papers.arxiv_2310_12441
