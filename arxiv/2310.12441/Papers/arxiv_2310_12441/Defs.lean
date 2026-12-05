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

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negacyclic Quotient Rings, Cyclotomic Fields, and Nega-Cyclic Functions

Foundational algebraic definitions for `arXiv:2310.12441v1`: power-of-two negacyclic polynomial
quotient rings and cyclotomic fields on canonical `AdjoinRoot` carriers, generator order `2 * N`,
canonical coefficient extraction and modular reduction, infinity norms, and nega-cyclic functions
and extensions. All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_12441.IsPowerOfTwo`, `Papers.arxiv_2310_12441.NegacyclicRing`,
  `Papers.arxiv_2310_12441.NegacyclicIntRing`, `Papers.arxiv_2310_12441.NegacyclicModRing`,
  `Papers.arxiv_2310_12441.NegacyclicField`, `Papers.arxiv_2310_12441.negacyclicGen`,
  `Papers.arxiv_2310_12441.monic_X_pow_add_one`,
  `Papers.arxiv_2310_12441.negacyclicCoeff`: negacyclic quotient rings, cyclotomic field
  irreducibility and generator order `2 * N`, and canonical coefficient vectors.
- `Papers.arxiv_2310_12441.negacyclicModHom`, `Papers.arxiv_2310_12441.negacyclicInfNorm`:
  canonical reduction `ℛ_M →+* ℛ_{M, p}` and centered infinity norm on `ℛ_{M, q}`.
- `Papers.arxiv_2310_12441.IsNegacyclic`, `Papers.arxiv_2310_12441.IsNegacyclicExtension`:
  nega-cyclic functions and error-tolerant nega-cyclic extensions.

## Source correspondence

- `Large-Plaintext.tex:415-465, 844-847` (Section 2 items (1)-(7) and Section 3 field `𝔽`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream source notes.
-/

public section

namespace Papers.arxiv_2310_12441

open Polynomial

/-! ### 1. Power-of-Two Negacyclic Quotient Rings and Cyclotomic Field -/

/-- A natural number `N` is a power of two (`N = 2 ^ k` for some `k : ℕ`). -/
def IsPowerOfTwo (N : ℕ) : Prop :=
  ∃ k : ℕ, N = 2 ^ k

theorem isPowerOfTwo_def (N : ℕ) : IsPowerOfTwo N = ∃ k : ℕ, N = 2 ^ k := by rfl

theorem isPowerOfTwo_iff {N : ℕ} : IsPowerOfTwo N ↔ ∃ k : ℕ, N = 2 ^ k := by rfl

/-- Every power of two is strictly positive. -/
theorem IsPowerOfTwo.pos {N : ℕ} (hN : IsPowerOfTwo N) : 0 < N := by
  rcases hN with ⟨k, rfl⟩
  positivity

/-- Every power of two is at least `1`. -/
theorem IsPowerOfTwo.one_le {N : ℕ} (hN : IsPowerOfTwo N) : 1 ≤ N :=
  hN.pos

@[simp]
theorem isPowerOfTwo_pow_two (k : ℕ) : IsPowerOfTwo (2 ^ k) := ⟨k, rfl⟩

@[simp]
theorem isPowerOfTwo_one : IsPowerOfTwo 1 := ⟨0, by norm_num⟩

@[simp]
theorem isPowerOfTwo_two : IsPowerOfTwo 2 := ⟨1, by norm_num⟩

/-- Negacyclic polynomial quotient ring `R[X] / (X ^ M + 1)` on canonical `AdjoinRoot`. -/
abbrev NegacyclicRing (R : Type*) [CommRing R] (M : ℕ) : Type _ :=
  AdjoinRoot (X ^ M + 1 : R[X])

/-- Integer negacyclic ring `ℛ_M = ℤ[X] / (X ^ M + 1)`. -/
abbrev NegacyclicIntRing (M : ℕ) : Type :=
  NegacyclicRing ℤ M

/-- Modular negacyclic ring `ℛ_{M, p} = (ZMod p)[X] / (X ^ M + 1)`. -/
abbrev NegacyclicModRing (M p : ℕ) : Type :=
  NegacyclicRing (ZMod p) M

/-- Rational negacyclic ring `𝔽 = ℚ[X] / (X ^ N + 1)`. -/
abbrev NegacyclicField (N : ℕ) : Type :=
  NegacyclicRing ℚ N

/-- Canonical generator `x` (`AdjoinRoot.root`) in `NegacyclicRing R M = R[X] / (X ^ M + 1)`. -/
noncomputable def negacyclicGen (R : Type*) [CommRing R] (M : ℕ) : NegacyclicRing R M :=
  AdjoinRoot.root (X ^ M + 1 : R[X])

theorem negacyclicGen_def (R : Type*) [CommRing R] (M : ℕ) :
    negacyclicGen R M = AdjoinRoot.root (X ^ M + 1 : R[X]) := by rfl

@[simp]
theorem negacyclicGen_pow_eq_neg_one (R : Type*) [CommRing R] (M : ℕ) :
    (negacyclicGen R M) ^ M = -1 := by
  rw [negacyclicGen_def]
  have h := AdjoinRoot.eval₂_root (X ^ M + 1 : R[X])
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

@[simp]
theorem negacyclicGen_pow_two_mul (R : Type*) [CommRing R] (M : ℕ) :
    (negacyclicGen R M) ^ (2 * M) = 1 := by
  rw [mul_comm, pow_mul, negacyclicGen_pow_eq_neg_one, neg_one_sq]

theorem negacyclicGen_pow_add_dim (R : Type*) [CommRing R] (M k : ℕ) :
    (negacyclicGen R M) ^ (k + M) = -(negacyclicGen R M) ^ k := by
  rw [pow_add, negacyclicGen_pow_eq_neg_one, mul_neg_one]

/-- Reducing an exponent modulo `2 * M` preserves powers of `negacyclicGen R M`. -/
theorem negacyclicGen_pow_mod_two_mul (R : Type*) [CommRing R] (M a : ℕ) :
    (negacyclicGen R M) ^ (a % (2 * M)) = (negacyclicGen R M) ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a (2 * M)]
  rw [pow_add, pow_mul, negacyclicGen_pow_two_mul, one_pow, one_mul]

/-- When `N = 2 ^ k`, the cyclotomic polynomial `Φ_{2N}` equals `X ^ N + 1`. -/
theorem cyclotomic_two_mul_eq_X_pow_add_one {N : ℕ} (hN : IsPowerOfTwo N)
    (R : Type*) [CommRing R] :
    Polynomial.cyclotomic (2 * N) R = X ^ N + 1 := by
  rcases hN with ⟨k, rfl⟩
  have hk : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
  rw [hk, Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [Finset.sum_range_succ, add_comm]

/-- For a power of two `N`, `X ^ N + 1` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_add_one_rat {N : ℕ} (hN : IsPowerOfTwo N) :
    Irreducible (X ^ N + 1 : ℚ[X]) := by
  rw [← cyclotomic_two_mul_eq_X_pow_add_one hN ℚ]
  exact Polynomial.cyclotomic.irreducible_rat (by linarith [hN.pos])

/-- Scoped irreducibility witness equipping `NegacyclicField N` with its canonical `Field`
structure whenever `[Fact (IsPowerOfTwo N)]` holds. -/
scoped instance instFactIrreducibleNegacyclicField {N : ℕ} [hN : Fact (IsPowerOfTwo N)] :
    Fact (Irreducible (X ^ N + 1 : ℚ[X])) :=
  ⟨irreducible_X_pow_add_one_rat hN.out⟩

/-- Every power of `negacyclicGen ℚ N` is nonzero in `NegacyclicField N`. -/
theorem negacyclicFieldGen_pow_ne_zero (N : ℕ) [hN : Fact (IsPowerOfTwo N)] (k : ℕ) :
    (negacyclicGen ℚ N) ^ k ≠ 0 := by
  intro hk0
  have hmod : (negacyclicGen ℚ N) ^ (k % (2 * N)) = 0 := by
    rwa [negacyclicGen_pow_mod_two_mul]
  have hlt : k % (2 * N) < 2 * N := Nat.mod_lt k (by linarith [hN.out.pos])
  have hsum : k % (2 * N) + (2 * N - k % (2 * N)) = 2 * N := by omega
  have h1 : (1 : NegacyclicField N) = 0 := by
    calc (1 : NegacyclicField N)
        = (negacyclicGen ℚ N) ^ (2 * N) := (negacyclicGen_pow_two_mul ℚ N).symm
      _ = (negacyclicGen ℚ N) ^ (k % (2 * N)) *
            (negacyclicGen ℚ N) ^ (2 * N - k % (2 * N)) := by rw [← pow_add, hsum]
      _ = 0 := by rw [hmod, zero_mul]
  exact one_ne_zero h1

/-- In `NegacyclicField N` (`N = 2 ^ k`), the generator `x` has multiplicative order `2 * N`. -/
theorem orderOf_negacyclicFieldGen (N : ℕ) [hN : Fact (IsPowerOfTwo N)] :
    orderOf (negacyclicGen ℚ N) = 2 * N := by
  rcases hN.out with ⟨k, rfl⟩
  have hpow : (negacyclicGen ℚ (2 ^ k)) ^ (2 * 2 ^ k) = 1 :=
    negacyclicGen_pow_two_mul ℚ (2 ^ k)
  have hne : (negacyclicGen ℚ (2 ^ k)) ^ (2 ^ k) ≠ 1 := by
    rw [negacyclicGen_pow_eq_neg_one]
    norm_num
  have hdvd : orderOf (negacyclicGen ℚ (2 ^ k)) ∣ 2 ^ (k + 1) := by
    have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hk]
    exact orderOf_dvd_of_pow_eq_one hpow
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, hjle, hjeq⟩
  have hj : j = k + 1 := by
    by_contra hlt
    have hjle' : j ≤ k := Nat.lt_succ_iff.mp (lt_of_le_of_ne hjle hlt)
    have hdvdk : orderOf (negacyclicGen ℚ (2 ^ k)) ∣ 2 ^ k := by
      rw [hjeq]
      exact pow_dvd_pow 2 hjle'
    exact hne (orderOf_dvd_iff_pow_eq_one.mp hdvdk)
  rw [hjeq, hj]
  ring

/-- Equal powers of `x` in `NegacyclicField N` (`N = 2 ^ k`) correspond to exponents congruent
modulo `2 * N`. -/
theorem negacyclicFieldGen_pow_eq_iff (N : ℕ) [hN : Fact (IsPowerOfTwo N)] {a b : ℕ} :
    (negacyclicGen ℚ N) ^ a = (negacyclicGen ℚ N) ^ b ↔ a ≡ b [MOD 2 * N] := by
  constructor
  · intro hab
    rw [← negacyclicGen_pow_mod_two_mul ℚ N a, ← negacyclicGen_pow_mod_two_mul ℚ N b] at hab
    have ha : a % (2 * N) < 2 * N := Nat.mod_lt a (by linarith [hN.out.pos])
    have hb : b % (2 * N) < 2 * N := Nat.mod_lt b (by linarith [hN.out.pos])
    change a % (2 * N) = b % (2 * N)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (negacyclicGen ℚ N) ^ (b % (2 * N) - a % (2 * N)) = 1 := by
        apply mul_left_cancel₀ (negacyclicFieldGen_pow_ne_zero N (a % (2 * N)))
        rw [← pow_add, show a % (2 * N) + (b % (2 * N) - a % (2 * N)) = b % (2 * N) by omega,
          mul_one, hab]
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [orderOf_negacyclicFieldGen N] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have h1 : (negacyclicGen ℚ N) ^ (a % (2 * N) - b % (2 * N)) = 1 := by
        apply mul_left_cancel₀ (negacyclicFieldGen_pow_ne_zero N (b % (2 * N)))
        rw [← pow_add, show b % (2 * N) + (a % (2 * N) - b % (2 * N)) = a % (2 * N) by omega,
          mul_one, hab.symm]
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [orderOf_negacyclicFieldGen N] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  · intro hmod
    rw [← negacyclicGen_pow_mod_two_mul ℚ N a, ← negacyclicGen_pow_mod_two_mul ℚ N b]
    exact congrArg _ hmod

/-- Monicity of `X ^ M + 1` for `M > 0`. -/
theorem monic_X_pow_add_one (R : Type*) [CommRing R] {M : ℕ} (hM : 0 < M) :
    (X ^ M + 1 : R[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : R) hM.ne'

/-- Canonical `j`-th coefficient (`0 ≤ j < M`) of `a ∈ R[X] / (X ^ M + 1)` via remainder
modulo the monic polynomial `X ^ M + 1`. -/
noncomputable def negacyclicCoeff {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M)
    (a : NegacyclicRing R M) (j : Fin M) : R :=
  (AdjoinRoot.modByMonicHom (monic_X_pow_add_one R hM) a).coeff (j : ℕ)

theorem negacyclicCoeff_def {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M)
    (a : NegacyclicRing R M) (j : Fin M) :
    negacyclicCoeff hM a j =
      (AdjoinRoot.modByMonicHom (monic_X_pow_add_one R hM) a).coeff (j : ℕ) := by rfl

@[simp]
theorem negacyclicCoeff_zero {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M) (j : Fin M) :
    negacyclicCoeff hM (0 : NegacyclicRing R M) j = 0 := by
  simp [negacyclicCoeff_def]

@[simp]
theorem negacyclicCoeff_add {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M)
    (a b : NegacyclicRing R M) (j : Fin M) :
    negacyclicCoeff hM (a + b) j = negacyclicCoeff hM a j + negacyclicCoeff hM b j := by
  simp [negacyclicCoeff_def]

@[simp]
theorem negacyclicCoeff_neg {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M)
    (a : NegacyclicRing R M) (j : Fin M) :
    negacyclicCoeff hM (-a) j = -negacyclicCoeff hM a j := by
  simp [negacyclicCoeff_def]

@[simp]
theorem negacyclicCoeff_sub {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M)
    (a b : NegacyclicRing R M) (j : Fin M) :
    negacyclicCoeff hM (a - b) j = negacyclicCoeff hM a j - negacyclicCoeff hM b j := by
  simp [negacyclicCoeff_def]

@[simp]
theorem negacyclicCoeff_smul {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M)
    (r : R) (a : NegacyclicRing R M) (j : Fin M) :
    negacyclicCoeff hM (r • a) j = r * negacyclicCoeff hM a j := by
  simp [negacyclicCoeff_def]

@[simp]
theorem negacyclicCoeff_sum {R ι : Type*} [CommRing R] {M : ℕ} (hM : 0 < M)
    (s : Finset ι) (f : ι → NegacyclicRing R M) (j : Fin M) :
    negacyclicCoeff hM (∑ i ∈ s, f i) j = ∑ i ∈ s, negacyclicCoeff hM (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, negacyclicCoeff_add, ih, Finset.sum_insert ha]

private lemma subsingleton_negacyclicRing {R : Type*} [CommRing R] [Subsingleton R] (M : ℕ) :
    Subsingleton (NegacyclicRing R M) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_zero (AdjoinRoot.of (X ^ M + 1 : R[X])),
    ← map_one (AdjoinRoot.of (X ^ M + 1 : R[X])), Subsingleton.elim (0 : R) 1]

/-- Coefficients of powers `x ^ i` (`0 ≤ i < M`) form the standard basis of
`NegacyclicRing R M`. -/
@[simp]
theorem negacyclicCoeff_gen_pow {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M)
    (i j : Fin M) :
    negacyclicCoeff hM ((negacyclicGen R M) ^ (i : ℕ)) j = if i = j then 1 else 0 := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  · rw [negacyclicCoeff_def, negacyclicGen_def, ← AdjoinRoot.mk_X, ← map_pow,
      AdjoinRoot.modByMonicHom_mk]
    have hmon := monic_X_pow_add_one R hM
    have hdeg : ((X : R[X]) ^ (i : ℕ)).degree < (X ^ M + 1 : R[X]).degree := by
      have h1 : (X ^ M + 1 : R[X]) = X ^ M + C 1 := by simp
      rw [degree_X_pow, degree_eq_natDegree hmon.ne_zero, h1, natDegree_X_pow_add_C]
      exact WithBot.coe_lt_coe.mpr i.isLt
    rw [(modByMonic_eq_self_iff hmon).mpr hdeg, coeff_X_pow]
    simp [Fin.ext_iff, eq_comm]

/-- Every element of `NegacyclicRing R M` expands uniquely in powers `1, x, ..., x ^ (M - 1)`. -/
theorem sum_negacyclicCoeff_smul_gen_pow {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M)
    (a : NegacyclicRing R M) :
    ∑ j : Fin M, negacyclicCoeff hM a j • (negacyclicGen R M) ^ (j : ℕ) = a := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · have := subsingleton_negacyclicRing (R := R) M
    exact Subsingleton.elim _ _
  · rcases AdjoinRoot.mk_surjective a with ⟨q, rfl⟩
    have hmon := monic_X_pow_add_one R hM
    let p := q %ₘ (X ^ M + 1 : R[X])
    have hp_eq : AdjoinRoot.modByMonicHom hmon (AdjoinRoot.mk (X ^ M + 1 : R[X]) q) = p :=
      AdjoinRoot.modByMonicHom_mk hmon q
    have hp_mk : AdjoinRoot.mk (X ^ M + 1 : R[X]) p = AdjoinRoot.mk (X ^ M + 1 : R[X]) q := by
      rw [← hp_eq]
      exact AdjoinRoot.mk_leftInverse hmon _
    have hdeg : p.degree < (M : WithBot ℕ) := by
      have hlt := Polynomial.degree_modByMonic_lt q hmon
      have h1 : (X ^ M + 1 : R[X]) = X ^ M + C 1 := by simp
      rwa [degree_eq_natDegree hmon.ne_zero, h1, natDegree_X_pow_add_C] at hlt
    have hpeq : p = ∑ j : Fin M, C (p.coeff (j : ℕ)) * X ^ (j : ℕ) := by
      ext k
      change (Polynomial.lcoeff R k) p = (Polynomial.lcoeff R k) _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hk : k < M
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro b _ hb
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hb
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg
            (WithBot.coe_le_coe.mpr (not_lt.mp hk)))
        · intro b _
          have hbk : k ≠ (b : ℕ) := by have := b.isLt; omega
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hbk
    conv_rhs => rw [← hp_mk, hpeq, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [negacyclicCoeff_def, hp_eq, negacyclicGen_def, map_mul, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]
    rfl

@[simp]
theorem negacyclicCoeff_one {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M) (j : Fin M) :
    negacyclicCoeff hM (1 : NegacyclicRing R M) j = if (j : ℕ) = 0 then 1 else 0 := by
  have h1 : (1 : NegacyclicRing R M) = (negacyclicGen R M) ^ ((⟨0, hM⟩ : Fin M) : ℕ) := by simp
  rw [h1, negacyclicCoeff_gen_pow]
  simp [Fin.ext_iff, eq_comm]

/-- Extensionality on `NegacyclicRing R M` via its `M` canonical coefficients. -/
theorem negacyclicRing_ext {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M)
    {a b : NegacyclicRing R M}
    (h : ∀ j : Fin M, negacyclicCoeff hM a j = negacyclicCoeff hM b j) :
    a = b := by
  rw [← sum_negacyclicCoeff_smul_gen_pow hM a, ← sum_negacyclicCoeff_smul_gen_pow hM b]
  simp [h]

/-- Canonical reduction homomorphism `ℛ_M →+* ℛ_{M, p}` induced by `ℤ →+* ZMod p`. -/
noncomputable def negacyclicModHom (M p : ℕ) :
    NegacyclicIntRing M →+* NegacyclicModRing M p :=
  AdjoinRoot.lift (AdjoinRoot.of (X ^ M + 1 : (ZMod p)[X]) |>.comp (Int.castRingHom (ZMod p)))
    (negacyclicGen (ZMod p) M) (by
      simp only [eval₂_add, eval₂_X_pow, eval₂_one, negacyclicGen_pow_eq_neg_one, neg_add_cancel])

@[simp]
theorem negacyclicModHom_gen (M p : ℕ) :
    negacyclicModHom M p (negacyclicGen ℤ M) = negacyclicGen (ZMod p) M := by
  simp [negacyclicModHom, negacyclicGen_def]

theorem negacyclicModHom_intCast (M p : ℕ) (z : ℤ) :
    negacyclicModHom M p (z : NegacyclicIntRing M) = (z : NegacyclicModRing M p) := by
  simp

/-- Reduction `ℛ_M →+* ℛ_{M, p}` commutes with coefficient extraction. -/
@[simp]
theorem negacyclicCoeff_modHom {M : ℕ} (hM : 0 < M) (p : ℕ)
    (a : NegacyclicIntRing M) (j : Fin M) :
    negacyclicCoeff hM (negacyclicModHom M p a) j =
      ((negacyclicCoeff hM a j : ℤ) : ZMod p) := by
  conv_lhs => rw [← sum_negacyclicCoeff_smul_gen_pow hM a]
  simp only [zsmul_eq_mul, map_sum, map_mul, map_pow, negacyclicModHom_intCast,
    negacyclicModHom_gen, negacyclicCoeff_sum]
  rw [Finset.sum_eq_single j]
  · rw [← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul (ZMod p), negacyclicCoeff_smul,
      negacyclicCoeff_gen_pow]
    simp
  · intro i _ hi
    rw [← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul (ZMod p), negacyclicCoeff_smul,
      negacyclicCoeff_gen_pow]
    simp [hi]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Infinity norm `‖e‖_∞ = max_{j ∈ Fin M} |(e_j).valMinAbs|` on `NegacyclicModRing M q`. -/
noncomputable def negacyclicInfNorm {M : ℕ} (hM : 0 < M) {q : ℕ}
    (e : NegacyclicModRing M q) : ℕ :=
  Finset.univ.sup (fun j : Fin M ↦ (negacyclicCoeff hM e j).valMinAbs.natAbs)

theorem negacyclicInfNorm_def {M : ℕ} (hM : 0 < M) {q : ℕ}
    (e : NegacyclicModRing M q) :
    negacyclicInfNorm hM e =
      Finset.univ.sup (fun j : Fin M ↦ (negacyclicCoeff hM e j).valMinAbs.natAbs) := by rfl

/-! ### 2. Nega-Cyclic Functions and Extensions -/

/-- A function `f : ZMod t → ZMod t'` (for even `t`) is nega-cyclic if shifting by `t / 2`
negates the output (`Large-Plaintext.tex:452-456`). -/
def IsNegacyclic {t t' : ℕ} (f : ZMod t → ZMod t') : Prop :=
  ∀ k : Fin (t / 2), f ((k : ℕ) + (t / 2 : ℕ)) = -f (k : ℕ)

theorem isNegacyclic_def {t t' : ℕ} (f : ZMod t → ZMod t') :
    IsNegacyclic f = ∀ k : Fin (t / 2), f ((k : ℕ) + (t / 2 : ℕ)) = -f (k : ℕ) := by rfl

@[simp]
theorem isNegacyclic_iff {t t' : ℕ} {f : ZMod t → ZMod t'} :
    IsNegacyclic f ↔ ∀ k : Fin (t / 2), f ((k : ℕ) + (t / 2 : ℕ)) = -f (k : ℕ) := by rfl

/-- A function `f' : ZMod M2 → ZMod t'` is a nega-cyclic extension of `f : ZMod t → ZMod t'`
if `f'` is nega-cyclic and recovers `f m` on `m * ⌊M2 / t⌋ + e` whenever `2 * |e| < ⌊M2 / t⌋`
(`Large-Plaintext.tex:457-465`). -/
def IsNegacyclicExtension {t M2 t' : ℕ} (f : ZMod t → ZMod t')
    (f' : ZMod M2 → ZMod t') : Prop :=
  IsNegacyclic f' ∧
    ∀ (m : ZMod t) (e : ℤ), 2 * |e| < (M2 / t : ℤ) →
      f' ((m.val * (M2 / t) : ℕ) + (e : ZMod M2)) = f m

theorem isNegacyclicExtension_def {t M2 t' : ℕ} (f : ZMod t → ZMod t')
    (f' : ZMod M2 → ZMod t') :
    IsNegacyclicExtension f f' =
      (IsNegacyclic f' ∧
        ∀ (m : ZMod t) (e : ℤ), 2 * |e| < (M2 / t : ℤ) →
          f' ((m.val * (M2 / t) : ℕ) + (e : ZMod M2)) = f m) := by rfl

@[simp]
theorem isNegacyclicExtension_iff {t M2 t' : ℕ} {f : ZMod t → ZMod t'}
    {f' : ZMod M2 → ZMod t'} :
    IsNegacyclicExtension f f' ↔
      IsNegacyclic f' ∧
        ∀ (m : ZMod t) (e : ℤ), 2 * |e| < (M2 / t : ℤ) →
          f' ((m.val * (M2 / t) : ℕ) + (e : ZMod M2)) = f m := by rfl

end Papers.arxiv_2310_12441
