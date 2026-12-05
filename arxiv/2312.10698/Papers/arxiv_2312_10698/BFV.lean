module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Yan, George Shao, Dennis Song, Mason
   Song, Yaochu Jin, "HE-DKSAP: Privacy-Preserving Stealth Address Protocol via Additively
   Homomorphic Encryption", arXiv:2312.10698, https://arxiv.org/abs/2312.10698. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Homomorphic.Basic
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FHE, LWE/RLWE, BFV Scheme, and Correctness Proof (`arXiv:2312.10698`, §§III.D, V.B, VI.A)

This module formalizes Section III.D (Definition 5, LWE/RLWE, and the BFV scheme,
`main.tex` lines 395–443), Section V.B (FHE-DKSAP with BFV,
lines 600–631), and Section VI.A (Proof of Correctness, lines 636–648):

* **Definition 5 (FHE scheme, lines 397–405)**: typed `FHEScheme` interface (`keyGen`, `encrypt`,
  `decrypt`, `evaluate`) with `FHEScheme.Correct`, bridged to `Cslib.Crypto.Homomorphic.Scheme`.
* **Section III.D.1 (LWE and RLWE, lines 406–422)**: direct links to `Cslib.Crypto.LWE`,
  `Cslib.Crypto.DecisionLWE`, `Cslib.Crypto.PrimeLWE.DecisionLWE`, `Cslib.Negacyclic`, and
  `Cslib.Crypto.ModuleLWE` over `R_q = ℤ_q[X] / (X^n + 1)`.
* **Sections III.D.2 & V.B (BFV scheme over `Negacyclic ℤ n` and `Negacyclic (ZMod q) n`,
  lines 423–442, 600–631)**: public keys, ciphertexts, additive homomorphism, exact phase
  cancellation `s * ct₀ + ct₁ = -e * u + e₀ * s + e₁ + Δ • m`, a compiling counterexample to
  the literal swapped public-key ordering in Equations (8)–(9) / (15)–(18), and the equivalent
  Fan–Vercauteren ordering.
* **Section VI.A (Proof of Correctness, lines 639–648)**: exact real-to-integer rounding theorem
  when `‖e'‖_∞ < q / (2 * t) - t`, modular recovery modulo `t`, exact integer recovery without
  wraparound, and a concrete non-degenerate polynomial witness.
-/

public section

namespace Papers.arxiv_2312_10698

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Section III.D: Fully Homomorphic Encryption Interface (Definition 5) -/

/-- **Definition 5 (Fully homomorphic encryption scheme)** (`main.tex`, lines 397–405):
a tuple `(KeyGen, Encrypt, Decrypt, Evaluate)` over key spaces `(SK, PK, EVK)`, plaintext
space `M`, ciphertext space `C`, and a class `Fn` of functions `M^k → M`. -/
@[ext] structure FHEScheme (SK PK EVK M C Fn : Type*) where
  /-- Key generation taking the security parameter `λ` and producing `(sk, pk, evk)`. -/
  keyGen : ℕ → ProbComp (SK × PK × EVK)
  /-- Probabilistic encryption of a message `m : M` under `pk`. -/
  encrypt : ℕ → PK → M → ProbComp C
  /-- Decryption of a ciphertext `ct : C` under `sk`. -/
  decrypt : ℕ → SK → C → M
  /-- Homomorphic evaluation of a function description `f : Fn` on a list of ciphertexts. -/
  evaluate : ℕ → EVK → Fn → List C → ProbComp C
  /-- Plaintext semantics of a function description `f : Fn` on a list of messages. -/
  evalPlain : Fn → List M → M

namespace FHEScheme

/-- Correctness of an `FHEScheme` (`main.tex`, Definition 5, lines 402–403):
fresh encryptions decrypt to their messages, and homomorphic evaluation of `f` on fresh
ciphertexts encrypting `ms` decrypts to `evalPlain f ms`. -/
def Correct {SK PK EVK M C Fn : Type*} (E : FHEScheme SK PK EVK M C Fn) : Prop :=
  (∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support →
    ∀ m c, c ∈ (ProbComp.eval (E.encrypt n keys.2.1 m)).support →
      E.decrypt n keys.1 c = m) ∧
  (∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support →
    ∀ f ms cs,
      List.Forall₂ (fun m c => c ∈ (ProbComp.eval (E.encrypt n keys.2.1 m)).support) ms cs →
      ∀ c', c' ∈ (ProbComp.eval (E.evaluate n keys.2.2 f cs)).support →
        E.decrypt n keys.1 c' = E.evalPlain f ms)

/-- Bridge from `CslibFrontier`'s Boolean-circuit `Cslib.Crypto.Homomorphic.Scheme` to
`FHEScheme` (with evaluation key equal to the public key). -/
@[expose] noncomputable def ofCslibHomomorphic (E : Homomorphic.Scheme) :
    FHEScheme (List Bool) (List Bool) (List Bool) Bool (List Bool)
      (Σ k : ℕ, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature k 1) where
  keyGen n := do
    let (pk, sk) ← E.keyGen n
    return (sk, pk, pk)
  encrypt := E.encrypt
  decrypt := E.decrypt
  evaluate := E.evaluate
  evalPlain f ms :=
    f.2.eval Cslib.Circuits.Boolean.interpretation (Cslib.BitString.ofList f.1 ms) 0

/-- A correct `Cslib.Crypto.Homomorphic.Scheme` satisfies the encryption-decryption clause
of `FHEScheme.Correct`. -/
theorem decrypt_encrypt_ofCslibHomomorphic {E : Homomorphic.Scheme} (hE : E.Correct)
    {n : ℕ} {keys : List Bool × List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval ((ofCslibHomomorphic E).keyGen n)).support)
    {m : Bool} {c : List Bool}
    (hc : c ∈ (ProbComp.eval ((ofCslibHomomorphic E).encrypt n keys.2.1 m)).support) :
    (ofCslibHomomorphic E).decrypt n keys.1 c = m := by
  simp only [ofCslibHomomorphic, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨⟨pk, sk⟩, hpks, rfl⟩ := hkeys
  exact hE.decrypt_encrypt n (pk, sk) hpks m c hc

end FHEScheme

/-! ### Section III.D.1: LWE and RLWE Bridges -/

/-- The paper's decision LWE assumption (`main.tex`, Section III.D.1, Equations (5)–(7),
lines 406–418) recalled from `CslibFrontier` at modulus `2 ^ w κ`. -/
abbrev LWEAssumption := Cslib.Crypto.DecisionLWE

/-- The paper's prime-modulus decision LWE assumption (`main.tex`, Section III.D.1,
Equations (5)–(7)) recalled from `CslibFrontier`. -/
abbrev PrimeLWEAssumption := Cslib.Crypto.PrimeLWE.DecisionLWE

/-- The negacyclic polynomial ring `R_q = ℤ_q[X] / ⟨X^n + 1⟩` (`main.tex`, Section III.D.1,
line 421) recalled from `CslibFrontier`. -/
abbrev RLWERing (q n : ℕ) : Type := Negacyclic (ZMod q) n

/-- The integer negacyclic polynomial ring `R = ℤ[X] / (X^n + 1)` (`main.tex`, Section III.D.2,
line 426). -/
abbrev IntNegacyclicRing (n : ℕ) : Type := Negacyclic ℤ n

/-- The decision RLWE assumption over `R_q = ℤ_q[X] / (X^n + 1)` (`main.tex`, line 421),
instantiated as rank-`1` `DecisionModuleLWEWith` from `CslibFrontier`. -/
abbrev RLWEAssumption (m n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (n κ) → ZMod (q κ)))
    (error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))) : Prop :=
  Cslib.Crypto.DecisionModuleLWEWith m (fun _ => 1) n q secret error

/-! ### Sections III.D.2 and V.B: The BFV Scheme over `Negacyclic` Rings -/

/-- Coefficientwise ring homomorphism `R = ℤ[X]/(X^n+1) → R_q = ℤ_q[X]/(X^n+1)`. -/
@[expose] def negacyclicIntCast (n q : ℕ) : Negacyclic ℤ n →+* Negacyclic (ZMod q) n where
  toFun p := Negacyclic.ofCoeffs fun i => (p.coeffs i : ZMod q)
  map_one' := by
    ext i
    simp only [Negacyclic.coeffs_one]
    split_ifs <;> simp
  map_mul' a b := by
    ext i
    simp only [Negacyclic.coeffs_mul]
    have h := congrFun (map_negacyclicMul (Int.castRingHom (ZMod q)) a.coeffs b.coeffs) i
    simpa only [Function.comp_def, Int.coe_castRingHom] using h
  map_zero' := by
    ext i
    simp
  map_add' a b := by
    ext i
    simp

/-- Coefficient formula for `negacyclicIntCast`. -/
@[simp] theorem negacyclicIntCast_coeffs (n q : ℕ) (p : Negacyclic ℤ n) (i : Fin n) :
    (negacyclicIntCast n q p).coeffs i = (p.coeffs i : ZMod q) :=
  rfl

/-- Scalar-multiplication compatibility for `negacyclicIntCast`. -/
theorem negacyclicIntCast_nsmul (n q c : ℕ) (p : Negacyclic ℤ n) :
    negacyclicIntCast n q (c • p) = c • negacyclicIntCast n q p := by
  ext i
  simp

/-- The BFV message scaling factor `Δ = ⌊q / t⌋` (`main.tex`, Section III.D.2, line 432). -/
@[expose] def bfvDelta (q t : ℕ) : ℕ := q / t

/-- The fractional part `ε = q / t - Δ` (`main.tex`, Section VI.A, line 640). -/
@[expose] noncomputable def bfvEpsilon (q t : ℕ) : ℝ :=
  (q : ℝ) / (t : ℝ) - (bfvDelta q t : ℝ)

/-- `0 ≤ ε` whenever `0 < t` (`main.tex`, Section VI.A, line 640). -/
theorem bfvEpsilon_nonneg {q t : ℕ} (ht : 0 < t) : 0 ≤ bfvEpsilon q t := by
  unfold bfvEpsilon bfvDelta
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [sub_nonneg, le_div_iff₀ htR]
  exact_mod_cast Nat.div_mul_le_self q t

/-- `ε < 1` whenever `0 < t` (`main.tex`, Section VI.A, line 640: `ε = q / t - Δ < 1`). -/
theorem bfvEpsilon_lt_one {q t : ℕ} (ht : 0 < t) : bfvEpsilon q t < 1 := by
  unfold bfvEpsilon bfvDelta
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hlt : q < (q / t + 1) * t := by
    have hmod := Nat.mod_lt q ht
    have hdiv := Nat.div_add_mod q t
    nlinarith
  have hltR : (q : ℝ) < ((q / t : ℕ) + 1 : ℝ) * (t : ℝ) := by exact_mod_cast hlt
  have hdivR : (q : ℝ) / (t : ℝ) < (q / t : ℕ) + 1 := (div_lt_iff₀ htR).mpr hltR
  linarith

/-- Exact decomposition `(Δ : ℝ) = q / t - ε` (`main.tex`, Section VI.A, line 642). -/
theorem bfvDelta_eq_div_sub_epsilon (q t : ℕ) :
    (bfvDelta q t : ℝ) = (q : ℝ) / (t : ℝ) - bfvEpsilon q t := by
  unfold bfvEpsilon
  ring

/-- A BFV public key `(pk₀, pk₁) ∈ R_q × R_q` (`main.tex`, Section III.D.2, line 427). -/
@[ext] structure BFVPublicKey (n q : ℕ) where
  /-- First polynomial component `pk[0]`. -/
  pk₀ : Negacyclic (ZMod q) n
  /-- Second polynomial component `pk[1]`. -/
  pk₁ : Negacyclic (ZMod q) n

/-- A BFV ciphertext `(ct₀, ct₁) ∈ R_q × R_q` (`main.tex`, Equation (8), line 430). -/
@[ext] structure BFVCiphertext (n q : ℕ) where
  /-- First ciphertext polynomial `ct[0]`. -/
  ct₀ : Negacyclic (ZMod q) n
  /-- Second ciphertext polynomial `ct[1]`. -/
  ct₁ : Negacyclic (ZMod q) n

/-- Componentwise homomorphic addition of BFV ciphertexts (`main.tex`, Equation (17),
lines 620–625). -/
@[expose] def bfvAdd {n q : ℕ} (c₁ c₂ : BFVCiphertext n q) : BFVCiphertext n q where
  ct₀ := c₁.ct₀ + c₂.ct₀
  ct₁ := c₁.ct₁ + c₂.ct₁

/-- Repaired BFV public key generation `pk = (a, -(a * s + e))` matching Equations (8)–(9) and
the Section VI.A correctness identity `s * C[0] + C[1] = -e * u + e₀ * s + e₁ + Δ * m`
(`main.tex`, lines 430, 437, 640). -/
@[expose] def bfvKeyGen {n q : ℕ} (a s e : Negacyclic (ZMod q) n) : BFVPublicKey n q where
  pk₀ := a
  pk₁ := -(a * s + e)

/-- Component form of `bfvKeyGen`. -/
theorem bfvKeyGen_eq_mk {n q : ℕ} (a s e : Negacyclic (ZMod q) n) :
    bfvKeyGen a s e = ⟨a, -(a * s + e)⟩ :=
  rfl

/-- BFV encryption `ct = (pk[0] * u + e₀, pk[1] * u + e₁ + Δ • m)`
(`main.tex`, Equation (8), line 430). -/
@[expose] def bfvEncrypt {n q : ℕ} (t : ℕ) (pk : BFVPublicKey n q)
    (u e₀ e₁ m : Negacyclic (ZMod q) n) : BFVCiphertext n q where
  ct₀ := pk.pk₀ * u + e₀
  ct₁ := pk.pk₁ * u + e₁ + bfvDelta q t • m

/-- Component form of `bfvEncrypt`. -/
theorem bfvEncrypt_eq_mk {n q : ℕ} (t : ℕ) (pk : BFVPublicKey n q)
    (u e₀ e₁ m : Negacyclic (ZMod q) n) :
    bfvEncrypt t pk u e₀ e₁ m = ⟨pk.pk₀ * u + e₀, pk.pk₁ * u + e₁ + bfvDelta q t • m⟩ :=
  rfl

/-- BFV linear decryption phase `s * ct[0] + ct[1]` in `R_q`
(`main.tex`, Equation (9), line 437; Equation (18), line 628; Section VI.A, line 640). -/
@[expose] def bfvDecryptPhase {n q : ℕ} (s : Negacyclic (ZMod q) n)
    (ct : BFVCiphertext n q) : Negacyclic (ZMod q) n :=
  s * ct.ct₀ + ct.ct₁

/-- **BFV single-ciphertext phase identity** (`main.tex`, Section III.D.2 & Section VI.A):
`s * ct[0] + ct[1] = -(e * u) + e₀ * s + e₁ + Δ • m` in `R_q`. -/
theorem bfvDecryptPhase_encrypt {n q : ℕ} (t : ℕ)
    (a s e u e₀ e₁ m : Negacyclic (ZMod q) n) :
    bfvDecryptPhase s (bfvEncrypt t (bfvKeyGen a s e) u e₀ e₁ m) =
      -(e * u) + e₀ * s + e₁ + bfvDelta q t • m := by
  simp only [bfvDecryptPhase, bfvEncrypt, bfvKeyGen]
  ring

/-- **BFV additive-homomorphism phase identity** (`main.tex`, Section V.B Equations (16)–(18)
and Section VI.A line 640):
`s * (C₁ + C₂)[0] + (C₁ + C₂)[1]` equals
`-e * (u₁ + u₂) + (e₁₀ + e₂₀) * s + (e₁₁ + e₂₁) + Δ • (m₁ + m₂)`. -/
theorem bfvDecryptPhase_add {n q : ℕ} (t : ℕ)
    (a s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ m₁ m₂ : Negacyclic (ZMod q) n) :
    bfvDecryptPhase s
        (bfvAdd (bfvEncrypt t (bfvKeyGen a s e) u₁ e₁₀ e₁₁ m₁)
          (bfvEncrypt t (bfvKeyGen a s e) u₂ e₂₀ e₂₁ m₂)) =
      -(e * (u₁ + u₂)) + (e₁₀ + e₂₀) * s + (e₁₁ + e₂₁) + bfvDelta q t • (m₁ + m₂) := by
  simp only [bfvDecryptPhase, bfvAdd, bfvEncrypt, bfvKeyGen, smul_add]
  ring

/-- Literal public-key ordering `pk = (-(a * s + e), a)` as written in Section III.D.2 line 427
and Equation (15) line 607. -/
@[expose] def bfvKeyGenLiteral {n q : ℕ} (a s e : Negacyclic (ZMod q) n) : BFVPublicKey n q where
  pk₀ := -(a * s + e)
  pk₁ := a

/-- **Counterexample to the literal ordering of Equations (8)–(9) with line 427**
(`main.tex`, lines 427, 430, 437): with `pk = (-(a * s + e), a)`,
`ct = (pk[0] * u + e₀, pk[1] * u + e₁ + Δ • m)`, and `s * ct[0] + ct[1]`, the `a * u` term fails
to cancel even with zero noise `e = e₀ = e₁ = 0` and zero message `m = 0`. -/
theorem bfv_literal_ordering_counterexample :
    ∃ (a s u : Negacyclic (ZMod 17) 1),
      bfvDecryptPhase s (bfvEncrypt 3 (bfvKeyGenLiteral a s 0) u 0 0 0) ≠ 0 := by
  refine ⟨1, 2, 1, ?_⟩
  intro h
  have h0 := congrArg (fun p : Negacyclic (ZMod 17) 1 => p.coeffs 0) h
  simp only [bfvDecryptPhase, bfvEncrypt, bfvKeyGenLiteral, Negacyclic.coeffs_add,
    Negacyclic.coeffs_mul, Negacyclic.coeffs_neg, Negacyclic.coeffs_zero,
    Pi.add_apply, Pi.zero_apply, smul_zero, add_zero, Negacyclic.negacyclicMul_one,
    Negacyclic.one_negacyclicMul] at h0
  revert h0
  decide

/-- Standard Fan–Vercauteren ciphertext encryption with `pk = (-(a * s + e), a)`, placing
`Δ • m` in the first component (`main.tex`, Equation (17), lines 622–623). -/
@[expose] def bfvFVEncrypt {n q : ℕ} (t : ℕ) (pk : BFVPublicKey n q)
    (u e₀ e₁ m : Negacyclic (ZMod q) n) : BFVCiphertext n q where
  ct₀ := pk.pk₀ * u + e₁ + bfvDelta q t • m
  ct₁ := pk.pk₁ * u + e₀

/-- Standard Fan–Vercauteren linear decryption phase `ct[0] + ct[1] * s` in `R_q`. -/
@[expose] def bfvFVDecryptPhase {n q : ℕ} (s : Negacyclic (ZMod q) n)
    (ct : BFVCiphertext n q) : Negacyclic (ZMod q) n :=
  ct.ct₀ + ct.ct₁ * s

/-- Exact phase cancellation under the Fan–Vercauteren ordering with `bfvKeyGenLiteral`. -/
theorem bfvFVDecryptPhase_add {n q : ℕ} (t : ℕ)
    (a s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ m₁ m₂ : Negacyclic (ZMod q) n) :
    bfvFVDecryptPhase s
        (bfvAdd (bfvFVEncrypt t (bfvKeyGenLiteral a s e) u₁ e₁₀ e₁₁ m₁)
          (bfvFVEncrypt t (bfvKeyGenLiteral a s e) u₂ e₂₀ e₂₁ m₂)) =
      -(e * (u₁ + u₂)) + (e₁₀ + e₂₀) * s + (e₁₁ + e₂₁) + bfvDelta q t • (m₁ + m₂) := by
  simp only [bfvFVDecryptPhase, bfvAdd, bfvFVEncrypt, bfvKeyGenLiteral, smul_add]
  ring

/-! ### Section VI.A: BFV Rounding and FHE-DKSAP Correctness Proof -/

/-- BFV coefficientwise scale-and-round map `v ↦ ⌊t * v / q⌉` (`main.tex`, Section VI.A,
line 642). -/
@[expose] noncomputable def bfvRoundCoeff (q t : ℕ) (v : ℤ) : ℤ :=
  round (((t : ℝ) * (v : ℝ)) / (q : ℝ))

/-- Core error-margin inequality of Section VI.A (`main.tex`, lines 640–645):
for `0 < t`, `0 < q`, `|m| ≤ t`, and `|e'| ≤ q / (2 * t) - t`, the fractional perturbation
`|(t / q) * (e' - ε * m)|` is strictly less than `1 / 2`. -/
theorem bfv_rounding_error_lt_half {q t : ℕ} (ht : 0 < t) (hq : 0 < q)
    {m e' : ℤ} (hm : |m| ≤ (t : ℤ))
    (he : |(e' : ℝ)| ≤ (q : ℝ) / (2 * (t : ℝ)) - (t : ℝ)) :
    |((t : ℝ) / (q : ℝ)) * ((e' : ℝ) - bfvEpsilon q t * (m : ℝ))| < 1 / 2 := by
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hε0 : 0 ≤ bfvEpsilon q t := bfvEpsilon_nonneg ht
  have hε1 : bfvEpsilon q t < 1 := bfvEpsilon_lt_one ht
  have hmR : |(m : ℝ)| ≤ (t : ℝ) := by exact_mod_cast hm
  have hεm : bfvEpsilon q t * |(m : ℝ)| < (t : ℝ) := by
    by_cases hm0 : (m : ℝ) = 0
    · simp [hm0, htR]
    · have hmpos : 0 < |(m : ℝ)| := abs_pos.mpr hm0
      calc bfvEpsilon q t * |(m : ℝ)|
          < 1 * |(m : ℝ)| := mul_lt_mul_of_pos_right hε1 hmpos
        _ = |(m : ℝ)| := one_mul _
        _ ≤ (t : ℝ) := hmR
  have hnum : |(e' : ℝ) - bfvEpsilon q t * (m : ℝ)| < (q : ℝ) / (2 * (t : ℝ)) := by
    calc |(e' : ℝ) - bfvEpsilon q t * (m : ℝ)|
        ≤ |(e' : ℝ)| + |bfvEpsilon q t * (m : ℝ)| := abs_sub _ _
      _ = |(e' : ℝ)| + bfvEpsilon q t * |(m : ℝ)| := by rw [abs_mul, abs_of_nonneg hε0]
      _ < ((q : ℝ) / (2 * (t : ℝ)) - (t : ℝ)) + (t : ℝ) := add_lt_add_of_le_of_lt he hεm
      _ = (q : ℝ) / (2 * (t : ℝ)) := sub_add_cancel _ _
  rw [abs_mul, abs_of_pos (div_pos htR hqR)]
  calc ((t : ℝ) / (q : ℝ)) * |(e' : ℝ) - bfvEpsilon q t * (m : ℝ)|
      < ((t : ℝ) / (q : ℝ)) * ((q : ℝ) / (2 * (t : ℝ))) :=
        mul_lt_mul_of_pos_left hnum (div_pos htR hqR)
    _ = 1 / 2 := by field_simp

/-- **Section VI.A Rounding Theorem (exact integer form)** (`main.tex`, lines 639–648):
if `0 < t`, `0 < q`, `|m| ≤ t`, and `|e'| ≤ q / (2 * t) - t`, then
`⌊t * (Δ * m + e') / q⌉ = m`. -/
theorem bfv_rounding_correct {q t : ℕ} (ht : 0 < t) (hq : 0 < q)
    {m e' : ℤ} (hm : |m| ≤ (t : ℤ))
    (he : |(e' : ℝ)| ≤ (q : ℝ) / (2 * (t : ℝ)) - (t : ℝ)) :
    bfvRoundCoeff q t ((bfvDelta q t : ℤ) * m + e') = m := by
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have herr := bfv_rounding_error_lt_half ht hq hm he
  have hval : ((t : ℝ) * (((bfvDelta q t : ℤ) * m + e' : ℤ) : ℝ)) / (q : ℝ) =
      (m : ℝ) + ((t : ℝ) / (q : ℝ)) * ((e' : ℝ) - bfvEpsilon q t * (m : ℝ)) := by
    push_cast
    rw [bfvDelta_eq_div_sub_epsilon]
    field_simp
    ring
  rw [bfvRoundCoeff, round_eq_iff, hval, Set.mem_Ico]
  have habs := abs_lt.mp herr
  constructor <;> linarith

/-- **Section VI.A Rounding Theorem (modulo `q` representative form)**:
for any integer lift `v' : ℤ` satisfying `(v' : ZMod q) = ((Δ * m + e' : ℤ) : ZMod q)`,
rounding `t * v' / q` recovers `m` modulo `t`. -/
theorem bfv_rounding_mod_correct {q t : ℕ} (ht : 0 < t) (hq : 0 < q)
    {m e' v' : ℤ} (hm : |m| ≤ (t : ℤ))
    (he : |(e' : ℝ)| ≤ (q : ℝ) / (2 * (t : ℝ)) - (t : ℝ))
    (hmod : (v' : ZMod q) = (((bfvDelta q t : ℤ) * m + e' : ℤ) : ZMod q)) :
    (bfvRoundCoeff q t v' : ZMod t) = (m : ZMod t) := by
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hdvd : (q : ℤ) ∣ v' - ((bfvDelta q t : ℤ) * m + e') := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hv' : v' = (bfvDelta q t : ℤ) * m + e' + (q : ℤ) * k := by linarith
  have herr := bfv_rounding_error_lt_half ht hq hm he
  have hround : bfvRoundCoeff q t v' = m + (t : ℤ) * k := by
    have hval : ((t : ℝ) * (v' : ℝ)) / (q : ℝ) =
        ((m + (t : ℤ) * k : ℤ) : ℝ) +
          ((t : ℝ) / (q : ℝ)) * ((e' : ℝ) - bfvEpsilon q t * (m : ℝ)) := by
      rw [hv']
      push_cast
      rw [bfvDelta_eq_div_sub_epsilon]
      field_simp
      ring
    rw [bfvRoundCoeff, round_eq_iff, hval, Set.mem_Ico]
    have habs := abs_lt.mp herr
    constructor <;> linarith
  rw [hround]
  push_cast
  simp

/-- BFV polynomial noise `e' = -e * (u₁ + u₂) + (e₁₀ + e₂₀) * s + (e₁₁ + e₂₁)` accumulated by
homomorphic addition of two fresh BFV ciphertexts (`main.tex`, Section VI.A, line 640). -/
@[expose] def bfvAddNoise {n : ℕ} (s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ : Negacyclic ℤ n) :
    Negacyclic ℤ n :=
  -(e * (u₁ + u₂)) + (e₁₀ + e₂₀) * s + (e₁₁ + e₂₁)

/-- BFV full decryption of a ciphertext `ct` via a chosen integer lift `lift : ZMod q → ℤ`
(e.g. `ZMod.valMinAbs` or `(ZMod.val · : ℤ)`), scaling by `t / q` and rounding coefficientwise
(`main.tex`, Section VI.A, lines 639–648). -/
@[expose] noncomputable def bfvDecryptPoly {n q : ℕ} (t : ℕ) (lift : ZMod q → ℤ)
    (s : Negacyclic (ZMod q) n) (ct : BFVCiphertext n q) : Negacyclic ℤ n :=
  Negacyclic.ofCoeffs fun i => bfvRoundCoeff q t (lift ((bfvDecryptPhase s ct).coeffs i))

/-- **Section VI.A Proof (Correctness of FHE-DKSAP with BFV, modular polynomial form)**
(`main.tex`, lines 639–648):
given any valid integer lift `lift : ZMod q → ℤ` (satisfying `(lift z : ZMod q) = z`), if the
sum of plaintexts `sk₁ + sk₂` has coefficients bounded by `t` and the combined BFV noise
`e' = -e * (u₁ + u₂) + (e₁₀ + e₂₀) * s + (e₁₁ + e₂₁)` satisfies `‖e'‖_∞ < q / (2 * t) - t`,
then decrypting `C₁ + C₂` recovers `sk₁ + sk₂` coefficientwise modulo `t`. -/
theorem bfv_homomorphic_add_correct {n q t : ℕ} (ht : 0 < t) (hq : 0 < q)
    (lift : ZMod q → ℤ) (hlift : ∀ z : ZMod q, (lift z : ZMod q) = z)
    (a s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ sk₁ sk₂ : Negacyclic ℤ n)
    (hmsg : ∀ i : Fin n, |(sk₁ + sk₂).coeffs i| ≤ (t : ℤ))
    (hnoise : ∀ i : Fin n,
      |((bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i : ℝ)| <
        (q : ℝ) / (2 * (t : ℝ)) - (t : ℝ)) :
    let cast := negacyclicIntCast n q
    let pk := bfvKeyGen (cast a) (cast s) (cast e)
    let c₁ := bfvEncrypt t pk (cast u₁) (cast e₁₀) (cast e₁₁) (cast sk₁)
    let c₂ := bfvEncrypt t pk (cast u₂) (cast e₂₀) (cast e₂₁) (cast sk₂)
    ∀ i : Fin n,
      ((bfvDecryptPoly t lift (cast s) (bfvAdd c₁ c₂)).coeffs i : ZMod t) =
        ((sk₁ + sk₂).coeffs i : ZMod t) := by
  intro cast pk c₁ c₂ i
  have hphase : bfvDecryptPhase (cast s) (bfvAdd c₁ c₂) =
      cast (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ + bfvDelta q t • (sk₁ + sk₂)) := by
    simp only [c₁, c₂, pk, bfvDecryptPhase_add]
    simp only [cast, bfvAddNoise, map_add, map_neg, map_mul, negacyclicIntCast_nsmul]
  have hmod : (lift ((bfvDecryptPhase (cast s) (bfvAdd c₁ c₂)).coeffs i) : ZMod q) =
      (((bfvDelta q t : ℤ) * (sk₁ + sk₂).coeffs i +
        (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i : ℤ) : ZMod q) := by
    rw [hlift, hphase, negacyclicIntCast_coeffs]
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul]
    push_cast
    ring
  simpa only [bfvDecryptPoly, Negacyclic.coeffs_ofCoeffs] using
    bfv_rounding_mod_correct ht hq (hmsg i) (le_of_lt (hnoise i)) hmod

/-- **Section VI.A Proof (Correctness of FHE-DKSAP with BFV, exact integer recovery)**
(`main.tex`, lines 639–648):
when in addition `Δ * (sk₁ + sk₂)_i + e'_i ∈ [0, q)` (no wraparound modulo `q` under unsigned
lift `ZMod.val`), decrypting `C₁ + C₂` recovers `sk₁ + sk₂` identically in `Negacyclic ℤ n`. -/
theorem bfv_homomorphic_add_exact {n q t : ℕ} (ht : 0 < t) (hq : 0 < q)
    (a s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ sk₁ sk₂ : Negacyclic ℤ n)
    (hmsg : ∀ i : Fin n, |(sk₁ + sk₂).coeffs i| ≤ (t : ℤ))
    (hnoise : ∀ i : Fin n,
      |((bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i : ℝ)| <
        (q : ℝ) / (2 * (t : ℝ)) - (t : ℝ))
    (hnowrap : ∀ i : Fin n,
      0 ≤ (bfvDelta q t : ℤ) * (sk₁ + sk₂).coeffs i +
            (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i ∧
      (bfvDelta q t : ℤ) * (sk₁ + sk₂).coeffs i +
            (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i < (q : ℤ)) :
    let cast := negacyclicIntCast n q
    let pk := bfvKeyGen (cast a) (cast s) (cast e)
    let c₁ := bfvEncrypt t pk (cast u₁) (cast e₁₀) (cast e₁₁) (cast sk₁)
    let c₂ := bfvEncrypt t pk (cast u₂) (cast e₂₀) (cast e₂₁) (cast sk₂)
    bfvDecryptPoly t (fun z => (z.val : ℤ)) (cast s) (bfvAdd c₁ c₂) = sk₁ + sk₂ := by
  intro cast pk c₁ c₂
  have : NeZero q := ⟨by omega⟩
  ext i
  have hphase : bfvDecryptPhase (cast s) (bfvAdd c₁ c₂) =
      cast (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ + bfvDelta q t • (sk₁ + sk₂)) := by
    simp only [c₁, c₂, pk, bfvDecryptPhase_add]
    simp only [cast, bfvAddNoise, map_add, map_neg, map_mul, negacyclicIntCast_nsmul]
  let raw : ℤ := (bfvDelta q t : ℤ) * (sk₁ + sk₂).coeffs i +
    (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i
  have hraw0 : 0 ≤ raw := (hnowrap i).1
  have hrawq : raw < (q : ℤ) := (hnowrap i).2
  have hcoeff : (bfvDecryptPhase (cast s) (bfvAdd c₁ c₂)).coeffs i = (raw.toNat : ZMod q) := by
    rw [hphase, negacyclicIntCast_coeffs, ← Int.cast_natCast, Int.toNat_of_nonneg hraw0]
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply, raw]
    rw [nsmul_eq_mul]
    push_cast
    ring
  have hval : ((bfvDecryptPhase (cast s) (bfvAdd c₁ c₂)).coeffs i).val = raw.toNat := by
    rw [hcoeff, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  simp only [bfvDecryptPoly, Negacyclic.coeffs_ofCoeffs, hval, Int.toNat_of_nonneg hraw0]
  exact bfv_rounding_correct ht hq (hmsg i) (le_of_lt (hnoise i))

/-- Non-degenerate witness for `bfv_homomorphic_add_exact` and `bfv_homomorphic_add_correct`
with `n = 2`, `t = 3`, `q = 100`, and nonzero polynomials `a, s, e, u₁, u₂, e₁₀, e₁₁, e₂₀, e₂₁`,
`sk₁, sk₂` in `Negacyclic ℤ 2`. -/
theorem bfv_homomorphic_add_nonvacuity :
    ∃ (a s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ sk₁ sk₂ : Negacyclic ℤ 2),
      a ≠ 0 ∧ s ≠ 0 ∧ e ≠ 0 ∧ sk₁ ≠ 0 ∧ sk₂ ≠ 0 ∧
      (∀ i : Fin 2, |(sk₁ + sk₂).coeffs i| ≤ (3 : ℤ)) ∧
      (∀ i : Fin 2,
        |((bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i : ℝ)| <
          (100 : ℝ) / (2 * (3 : ℝ)) - (3 : ℝ)) ∧
      let cast := negacyclicIntCast 2 100
      let pk := bfvKeyGen (cast a) (cast s) (cast e)
      let c₁ := bfvEncrypt 3 pk (cast u₁) (cast e₁₀) (cast e₁₁) (cast sk₁)
      let c₂ := bfvEncrypt 3 pk (cast u₂) (cast e₂₀) (cast e₂₁) (cast sk₂)
      bfvDecryptPoly 3 (fun z => (z.val : ℤ)) (cast s) (bfvAdd c₁ c₂) = sk₁ + sk₂ := by
  let a : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![17, 23]
  let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let u₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let u₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let e₁₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let e₁₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 1]
  let e₂₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
  let e₂₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let sk₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
  let sk₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 1]
  have hmsg : ∀ i : Fin 2, |(sk₁ + sk₂).coeffs i| ≤ (3 : ℤ) := by
    intro i; fin_cases i <;> decide
  have hnoiseZ : ∀ i : Fin 2, |(bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i| ≤ 2 := by
    intro i; fin_cases i <;> decide
  have hnoise : ∀ i : Fin 2,
      |((bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i : ℝ)| <
        (100 : ℝ) / (2 * (3 : ℝ)) - (3 : ℝ) := by
    intro i
    have hi : |((bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i : ℝ)| ≤ 2 := by
      exact_mod_cast hnoiseZ i
    linarith
  have hnowrap : ∀ i : Fin 2,
      0 ≤ (bfvDelta 100 3 : ℤ) * (sk₁ + sk₂).coeffs i +
            (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i ∧
      (bfvDelta 100 3 : ℤ) * (sk₁ + sk₂).coeffs i +
            (bfvAddNoise s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁).coeffs i < (100 : ℤ) := by
    intro i; fin_cases i <;> decide
  refine ⟨a, s, e, u₁, u₂, e₁₀, e₁₁, e₂₀, e₂₁, sk₁, sk₂,
    by decide, by decide, by decide, by decide, by decide, hmsg, hnoise, ?_⟩
  exact bfv_homomorphic_add_exact (by decide) (by decide)
    a s e u₁ u₂ e₁₀ e₁₁ e₂₀ e₂₁ sk₁ sk₂ hmsg hnoise hnowrap

end Papers.arxiv_2312_10698
