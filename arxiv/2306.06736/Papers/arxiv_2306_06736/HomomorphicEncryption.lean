module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Drucker, Itamar Zimerman, "Efficient
   Skip Connections Realization for Secure Inference on Encrypted Data", arXiv:2306.06736,
   https://arxiv.org/abs/2306.06736, DOI: https://doi.org/10.1007/978-3-031-34671-2_5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Homomorphic Encryption Schemes (Exact, Circuit-Homomorphic, Approximate / CKKS, and SIMD)

Formalizes the homomorphic encryption definitions and correctness equations from Section 2
(`main.tex:358-367`) of Drucker and Zimerman (`arXiv:2306.06736`):

- Exact ring-homomorphic encryption (`ExactHEScheme`): encryption `enc : R₁ → R₂` and decryption
  `dec : R₂ → R₁` satisfying `dec (enc x) = x`, `dec (enc x + enc y) = x + y`, and
  `dec (enc x * enc y) = x * y`.
- Circuit-homomorphic encryption (`CircuitHEScheme`): when `dec : R₂ →+* R₁` is a ring
  homomorphism with right inverse `enc`, decryption forms a `Cslib.Circuits.Homomorphism` for
  arbitrary arithmetic circuits (`CslibFrontier.Computability.Circuit.Arithmetic`), so
  homomorphic evaluation of any arithmetic circuit decrypts to the cleartext circuit evaluation.
- Approximate homomorphic encryption (`ApproxHEScheme`, CKKS): ordered-ring (generalizing `ℝ`)
  approximate correctness `|x - dec (enc x)| ≤ eps` for fresh, added, and multiplied ciphertexts
  (`main.tex:360`).
- Slot-wise SIMD packing (`simd`, `eval_circuit_decrypt_simd`, `main.tex:367`).
- Non-degenerate concrete witnesses (`polynomialMaskScheme` over `ℤ[X]` and
  `polynomialNoiseApproxScheme` over `ℝ[X]`) proving joint satisfiability on genuinely
  non-trivial carriers.
-/

public section

namespace Papers.arxiv_2306_06736

open Cslib.Circuits

universe u v

/-- An exact homomorphic encryption scheme between a plaintext ring `R₁` and a ciphertext ring
`R₂`, matching Section 2 (`main.tex:359-360`) of `arXiv:2306.06736`. -/
@[ext]
structure ExactHEScheme (R₁ : Type u) (R₂ : Type v) [Ring R₁] [Ring R₂] where
  /-- Encryption map `Enc : R₁ → R₂`. -/
  enc : R₁ → R₂
  /-- Decryption map `Dec : R₂ → R₁`. -/
  dec : R₂ → R₁
  /-- Fresh encryption correctness: `Dec(Enc(x)) = x`. -/
  dec_enc : ∀ x : R₁, dec (enc x) = x
  /-- Homomorphic addition correctness: `Dec(Enc(x) ⊕ Enc(y)) = x + y`. -/
  dec_add : ∀ x y : R₁, dec (enc x + enc y) = x + y
  /-- Homomorphic multiplication correctness: `Dec(Enc(x) ⊙ Enc(y)) = x * y`. -/
  dec_mul : ∀ x y : R₁, dec (enc x * enc y) = x * y

/-- A circuit-homomorphic encryption scheme whose decryption `dec : R₂ →+* R₁` is a ring
homomorphism with right inverse `enc : R₁ → R₂`. This supports arbitrary-depth arithmetic circuit
evaluation via `Cslib.Circuits.Circuit.map_eval`. -/
@[ext]
structure CircuitHEScheme (R₁ : Type u) (R₂ : Type v) [Ring R₁] [Ring R₂] where
  /-- Encryption map `Enc : R₁ → R₂`. -/
  enc : R₁ → R₂
  /-- Ring-homomorphic decryption map `Dec : R₂ →+* R₁`. -/
  dec : R₂ →+* R₁
  /-- Fresh encryption correctness: `Dec(Enc(x)) = x`. -/
  dec_enc : ∀ x : R₁, dec (enc x) = x

namespace CircuitHEScheme

variable {R₁ : Type u} {R₂ : Type v} [Ring R₁] [Ring R₂]

/-- Every `CircuitHEScheme` induces an `ExactHEScheme` satisfying the three Section 2 equations. -/
def toExactHEScheme (S : CircuitHEScheme R₁ R₂) : ExactHEScheme R₁ R₂ where
  enc := S.enc
  dec := S.dec
  dec_enc := S.dec_enc
  dec_add x y := by rw [map_add, S.dec_enc, S.dec_enc]
  dec_mul x y := by rw [map_mul, S.dec_enc, S.dec_enc]

/-- Decryption `S.dec` is a `Cslib.Circuits.Homomorphism` from the encrypted arithmetic
interpretation `arithInterpretationWith R₁ S.enc` to the plaintext `arithInterpretation R₁`. -/
def toCircuitHom (S : CircuitHEScheme R₁ R₂) :
    Homomorphism (arithInterpretationWith R₁ S.enc) (arithInterpretation R₁) where
  map := S.dec
  homomorphic op input := by
    cases op with
    | add =>
      simp only [arithInterpretationWith_add, arithInterpretation, Function.comp_apply, map_add]
    | mul =>
      simp only [arithInterpretationWith_mul, arithInterpretation, Function.comp_apply, map_mul]
    | const c =>
      simp only [arithInterpretationWith_const, arithInterpretation, id_eq, S.dec_enc]

/-- Evaluating any arithmetic circuit `c` over encrypted inputs and decrypting every output wire
recovers the cleartext circuit evaluation `c.eval (arithInterpretation R₁) x`. -/
theorem eval_circuit_decrypt (S : CircuitHEScheme R₁ R₂) {n m : ℕ}
    (c : Circuit (arithSignature R₁) n m) (x : Fin n → R₁) :
    S.dec ∘ c.eval (arithInterpretationWith R₁ S.enc) (S.enc ∘ x) =
      c.eval (arithInterpretation R₁) x := by
  have hmap := c.map_eval S.toCircuitHom (S.enc ∘ x)
  have hcomp : S.toCircuitHom.map ∘ (S.enc ∘ x) = x := by
    funext i
    exact S.dec_enc (x i)
  rw [hcomp] at hmap
  exact hmap

/-- Pointwise output form of `eval_circuit_decrypt`. -/
theorem eval_circuit_decrypt_apply (S : CircuitHEScheme R₁ R₂) {n m : ℕ}
    (c : Circuit (arithSignature R₁) n m) (x : Fin n → R₁) (j : Fin m) :
    S.dec (c.eval (arithInterpretationWith R₁ S.enc) (S.enc ∘ x) j) =
      c.eval (arithInterpretation R₁) x j :=
  congrFun (S.eval_circuit_decrypt c x) j

/-- Slot-wise SIMD packing of `s` plaintext slots into a single packed ciphertext vector
(`main.tex:367`, "HE Packing"). -/
def simd (S : CircuitHEScheme R₁ R₂) (s : ℕ) :
    CircuitHEScheme (Fin s → R₁) (Fin s → R₂) where
  enc v i := S.enc (v i)
  dec := RingHom.pi fun i ↦ S.dec.comp (Pi.evalRingHom (fun _ : Fin s ↦ R₂) i)
  dec_enc v := by
    funext i
    exact S.dec_enc (v i)

/-- Homomorphic evaluation of an arithmetic circuit over packed SIMD ciphertexts decrypts
slot-by-slot to the plaintext vector evaluation. -/
theorem eval_circuit_decrypt_simd (S : CircuitHEScheme R₁ R₂) (s : ℕ) {n m : ℕ}
    (c : Circuit (arithSignature (Fin s → R₁)) n m) (x : Fin n → Fin s → R₁) (j : Fin m)
    (slot : Fin s) :
    S.dec (c.eval (arithInterpretationWith (Fin s → R₁) (S.simd s).enc)
        ((S.simd s).enc ∘ x) j slot) =
      c.eval (arithInterpretation (Fin s → R₁)) x j slot :=
  congrFun ((S.simd s).eval_circuit_decrypt_apply c x j) slot

end CircuitHEScheme

/-- An approximately correct homomorphic encryption scheme (modeling CKKS from Section 2,
`main.tex:360`): over a linearly ordered ring `R₁` (e.g. `ℝ`), for a key-determined error
tolerance `eps > 0`, fresh decryption, homomorphic addition, and homomorphic multiplication are
accurate within `eps`. -/
@[ext]
structure ApproxHEScheme (R₁ : Type u) (R₂ : Type v) [Ring R₁] [LinearOrder R₁]
    [IsStrictOrderedRing R₁] [Ring R₂] where
  /-- Encryption map `Enc : R₁ → R₂`. -/
  enc : R₁ → R₂
  /-- Decryption map `Dec : R₂ → R₁`. -/
  dec : R₂ → R₁
  /-- Approximation error bound `ε > 0`. -/
  eps : R₁
  /-- Positivity of the approximation bound `ε > 0`. -/
  eps_pos : 0 < eps
  /-- Approximate decryption correctness: `|x - Dec(Enc(x))| ≤ ε`. -/
  dec_enc_approx : ∀ x : R₁, |x - dec (enc x)| ≤ eps
  /-- Approximate homomorphic addition: `|(x + y) - Dec(Enc(x) ⊕ Enc(y))| ≤ ε`. -/
  dec_add_approx : ∀ x y : R₁, |(x + y) - dec (enc x + enc y)| ≤ eps
  /-- Approximate homomorphic multiplication: `|(x * y) - Dec(Enc(x) ⊙ Enc(y))| ≤ ε`. -/
  dec_mul_approx : ∀ x y : R₁, |(x * y) - dec (enc x * enc y)| ≤ eps

namespace ApproxHEScheme

/-- Every exact HE scheme over a linearly ordered ring satisfies approximate HE correctness for any
`ε > 0`. -/
def ofExact {R₁ : Type u} {R₂ : Type v} [Ring R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [Ring R₂] (S : ExactHEScheme R₁ R₂) (eps : R₁) (heps : 0 < eps) :
    ApproxHEScheme R₁ R₂ where
  enc := S.enc
  dec := S.dec
  eps := eps
  eps_pos := heps
  dec_enc_approx x := by rw [S.dec_enc, sub_self, abs_zero]; exact le_of_lt heps
  dec_add_approx x y := by rw [S.dec_add, sub_self, abs_zero]; exact le_of_lt heps
  dec_mul_approx x y := by rw [S.dec_mul, sub_self, abs_zero]; exact le_of_lt heps

end ApproxHEScheme

/-- Concrete non-trivial exact circuit-homomorphic encryption scheme: plaintexts in `R` are
masked in `Polynomial R` as `C x + X` and decrypted by evaluation at `0`. Because `enc` adds the
indeterminate mask `X`, `enc` itself is not a ring homomorphism, yet `dec` decrypts every
arithmetic circuit exactly. -/
noncomputable def polynomialMaskScheme (R : Type u) [CommRing R] :
    CircuitHEScheme R (Polynomial R) where
  enc x := Polynomial.C x + Polynomial.X
  dec := Polynomial.evalRingHom 0
  dec_enc x := by
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, add_zero]

/-- Non-vacuity witness for `CircuitHEScheme` and `ExactHEScheme`: over `ℤ`, `polynomialMaskScheme`
is non-trivial (`enc (1 + 1) ≠ enc 1 + enc 1`) while decrypting homomorphic sums and products
exactly. -/
theorem polynomialMaskScheme_nonvacuous :
    let S := polynomialMaskScheme ℤ
    S.enc (1 + 1) ≠ S.enc 1 + S.enc 1 ∧
      S.toExactHEScheme.dec (S.toExactHEScheme.enc 3 * S.toExactHEScheme.enc 5) = 15 := by
  refine ⟨?_, ?_⟩
  · intro h
    have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) h
    simp only [polynomialMaskScheme, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_X] at hcoeff
    norm_num at hcoeff
  · exact (polynomialMaskScheme ℤ).toExactHEScheme.dec_mul 3 5

/-- Concrete strictly approximate (non-exact) HE scheme over `ℝ` with ciphertexts in `Polynomial ℝ`
and nonzero decryption error `δ` (`0 < δ ≤ ε`). -/
noncomputable def polynomialNoiseApproxScheme (δ ε : ℝ) (hδ : 0 < δ) (hδε : δ ≤ ε) :
    ApproxHEScheme ℝ (Polynomial ℝ) where
  enc x := Polynomial.C x + Polynomial.X
  dec p := Polynomial.eval 0 p + δ
  eps := ε
  eps_pos := lt_of_lt_of_le hδ hδε
  dec_enc_approx x := by
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, add_zero]
    have hsub : x - (x + δ) = -δ := by ring
    rw [hsub, abs_neg, abs_of_pos hδ]
    exact hδε
  dec_add_approx x y := by
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, add_zero]
    have hsub : x + y - (x + y + δ) = -δ := by ring
    rw [hsub, abs_neg, abs_of_pos hδ]
    exact hδε
  dec_mul_approx x y := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      add_zero]
    have hsub : x * y - (x * y + δ) = -δ := by ring
    rw [hsub, abs_neg, abs_of_pos hδ]
    exact hδε

/-- Non-vacuity witness for `ApproxHEScheme`: `polynomialNoiseApproxScheme` with `δ = 1/100` and
`ε = 1/10` is genuinely approximate (`dec (enc 0) ≠ 0`) and satisfies all approximate HE bounds. -/
theorem polynomialNoiseApproxScheme_nonvacuous :
    ∃ S : ApproxHEScheme ℝ (Polynomial ℝ),
      S.dec (S.enc 0) ≠ 0 ∧ |(2 : ℝ) * 3 - S.dec (S.enc 2 * S.enc 3)| ≤ S.eps := by
  have hδ : (0 : ℝ) < 1 / 100 := by norm_num
  have hδε : (1 / 100 : ℝ) ≤ 1 / 10 := by norm_num
  refine ⟨polynomialNoiseApproxScheme (1 / 100) (1 / 10) hδ hδε, ?_, ?_⟩
  · simp only [polynomialNoiseApproxScheme, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, add_zero, zero_add, ne_eq]
    norm_num
  · exact (polynomialNoiseApproxScheme (1 / 100) (1 / 10) hδ hδε).dec_mul_approx 2 3

end Papers.arxiv_2306_06736
