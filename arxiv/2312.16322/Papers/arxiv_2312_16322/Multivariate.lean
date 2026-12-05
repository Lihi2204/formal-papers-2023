module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikas Srivastava, Paresh Baidya, Sihem
   Mesnager, Debasish Roy, Sumit Kumar Debnath, "Blockchain-Envisioned Post-Quantum Secure
   Sanitizable Signature for Audit Logs Management", arXiv:2312.16322,
   https://arxiv.org/abs/2312.16322. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.UOV.Field
public import CslibFrontier.Foundations.LinearAlgebra.MultivariateQuadratic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multivariate Quadratic Systems, Generic Multivariate Signatures, and Efficiency Bounds

This module formalizes the multivariate polynomial preliminaries and efficiency counts of
`arXiv:2312.16322` (Srivastava, Baidya, Mesnager, Roy, Debnath, *Blockchain-Envisioned
Post-Quantum Secure Sanitizable Signature for Audit Logs Management*):

* **Section 2.2, Definition 1** (`main.tex:118-120`): the Multivariate Quadratic (`MQ`) problem
  for a system of `k` quadratic polynomials in `n` variables over a field `F`
  (`MQSystem`, `MQSystem.IsSolution`), bridged to `Cslib.MultivariateQuadraticMap`.
* **Section 2.1** (`main.tex:101-112`): generic multivariate signature key pairs
  (`MultivariateKeyPair`) with public map `P = S₁ ∘ F ∘ S₂`, trapdoor signing
  `x = S₂⁻¹ (F⁻¹ (S₁⁻¹ y))`, verification `P x = y`, correctness (`verify_sign`), quadratic degree
  preservation (`publicMap_eq_eval_publicSystem`), and exact reduction of verification to solving
  the shifted `MQ` system (`verify_eq_true_iff_mqSolution`).
* **Section 6, Table 1 & UOV instantiation** (`main.tex:467-490`): exact monomial count
  `(n + 2) * (n + 1) / 2` for inhomogeneous degree-`≤ 2` polynomials in `n` variables, public-key
  size `m * (n + 2) * (n + 1) / 2` field elements (`publicKey_fieldElement_count`), private-key
  linear-part size `n ^ 2 + m ^ 2 + C` (`privateKey_linear_fieldElement_count`), signature size
  `2 * n` field elements (`signature_fieldElement_count`), and the concrete `GF(16)`
  (`Cslib.Crypto.UOV.F16`) UOV parameter specialization `(n = 160, m = 64)`.

## Main definitions

* `Papers.arxiv_2312_16322.MQSystem`: a system of `k` polynomials of total degree `≤ 2` in `n`
  variables over a field `F`.
* `Papers.arxiv_2312_16322.MQSystem.IsSolution`: solution predicate for Definition 1.
* `Papers.arxiv_2312_16322.MultivariateKeyPair`: trapdoor multivariate key pair `(S₁, F, S₂)`
  with signing and verification operations.
* `Papers.arxiv_2312_16322.degreeLeTwoMonomials`: finite set of exponent vectors of total degree
  at most `2` in `n` variables.

## Main results

* `Papers.arxiv_2312_16322.MultivariateKeyPair.verify_sign`: correctness of the generic
  multivariate signature scheme.
* `Papers.arxiv_2312_16322.MultivariateKeyPair.publicMap_eq_eval_publicSystem`: `S₁ ∘ F ∘ S₂`
  is represented by an `MQSystem`.
* `Papers.arxiv_2312_16322.card_degreeLeTwoMonomials`,
  `Papers.arxiv_2312_16322.publicKey_fieldElement_count`,
  `Papers.arxiv_2312_16322.signature_fieldElement_count`: exact Section 6 / Table 1 counts.
-/

public section

namespace Papers.arxiv_2312_16322

open MvPolynomial
open scoped BigOperators

/-! ### Section 2.2: The Multivariate Quadratic (MQ) Problem (Definition 1) -/

/-- **Definition 1 (`main.tex:118-120`)**: a system `R = (r₁, …, r_k)` of `k` quadratic
polynomials in `n` variables over a field `F`, where each `r_i ∈ F[δ₁, …, δ_n]` has total degree
at most `2`. -/
@[ext]
structure MQSystem (F : Type*) [Field F] (n k : ℕ) where
  /-- The `k` multivariate quadratic polynomials `r_{(1)}, …, r_{(k)}`. -/
  eqs : Fin k → MvPolynomial (Fin n) F
  /-- Each polynomial in the system has total degree at most `2`. -/
  totalDegree_le : ∀ i, (eqs i).totalDegree ≤ 2

namespace MQSystem

variable {F : Type*} [Field F] {n k : ℕ}

/-- Evaluate an `MQSystem` at a point `x ∈ F^n`. -/
noncomputable def eval (R : MQSystem F n k) (x : Fin n → F) : Fin k → F :=
  fun i ↦ MvPolynomial.eval x (R.eqs i)

/-- **MQ Problem solution predicate (Definition 1, `main.tex:118-120`)**: `x ∈ F^n` solves `R`
when `r_{(i)}(x) = 0` for all `i ∈ Fin k`. -/
def IsSolution (R : MQSystem F n k) (x : Fin n → F) : Prop :=
  ∀ i, MvPolynomial.eval x (R.eqs i) = 0

theorem isSolution_iff_eval_eq_zero (R : MQSystem F n k) (x : Fin n → F) :
    R.IsSolution x ↔ R.eval x = 0 := by
  simp only [IsSolution, eval, funext_iff, Pi.zero_apply]

/-- Shift an `MQSystem` by subtracting a target vector `y ∈ F^k`, encoding the equation
`R(x) = y` as the `MQ` instance `R(x) - y = 0`. -/
noncomputable def shift (R : MQSystem F n k) (y : Fin k → F) : MQSystem F n k where
  eqs i := R.eqs i - C (y i)
  totalDegree_le i :=
    (MvPolynomial.totalDegree_sub_C_le _ _).trans (R.totalDegree_le i)

@[simp]
theorem shift_eval (R : MQSystem F n k) (y : Fin k → F) (x : Fin n → F) :
    (R.shift y).eval x = R.eval x - y := by
  ext i
  simp [shift, eval]

theorem isSolution_shift_iff (R : MQSystem F n k) (y : Fin k → F) (x : Fin n → F) :
    (R.shift y).IsSolution x ↔ R.eval x = y := by
  rw [isSolution_iff_eval_eq_zero, shift_eval, sub_eq_zero]

/-- Convert a matrix-presented homogeneous `Cslib.MultivariateQuadraticMap` into an `MQSystem`
whose evaluation agrees pointwise. -/
noncomputable def ofMatrices (A : Fin k → Matrix (Fin n) (Fin n) F) : MQSystem F n k where
  eqs l := ∑ i : Fin n, ∑ j : Fin n, C (A l i j) * X i * X j
  totalDegree_le l := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    calc
      (C (A l i j) * X i * X j).totalDegree
          ≤ (C (A l i j) * X i).totalDegree + (X j : MvPolynomial (Fin n) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ ((C (A l i j) : MvPolynomial (Fin n) F).totalDegree +
            (X i : MvPolynomial (Fin n) F).totalDegree) +
            (X j : MvPolynomial (Fin n) F).totalDegree :=
        Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
      _ = 2 := by
        simp

theorem eval_ofMatrices (A : Fin k → Matrix (Fin n) (Fin n) F) (x : Fin n → F) :
    (ofMatrices A).eval x = Cslib.MultivariateQuadraticMap.ofMatrices A x := by
  ext l
  simp only [eval, ofMatrices, Cslib.MultivariateQuadraticMap.ofMatrices_apply,
    map_sum, map_mul, eval_C, eval_X, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end MQSystem

/-! ### Section 2.1: Generic Multivariate Signature Scheme -/

private theorem totalDegree_aeval_linear_le {F : Type*} [Field F] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) F) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial (Fin n) F) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.aeval_monomial]
  have hprod :
      (d.prod fun i e ↦ (f i) ^ e).totalDegree ≤ ∑ i ∈ d.support, d i := by
    rw [Finsupp.prod]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      ((f i) ^ (d i)).totalDegree ≤ d i * (f i).totalDegree :=
        MvPolynomial.totalDegree_pow _ _
      _ ≤ d i * 1 := Nat.mul_le_mul_left _ (hf i)
      _ = d i := Nat.mul_one _
  calc
    (algebraMap F (MvPolynomial (Fin n) F) (p.coeff d) *
        (d.prod fun i e ↦ (f i) ^ e)).totalDegree
        ≤ (C (p.coeff d)).totalDegree +
            (d.prod fun i e ↦ (f i) ^ e).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ d.support, d i := by
      simpa using hprod
    _ = d.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hd

private theorem eval_aeval_eq {F : Type*} [Field F] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) F) (x : Fin n → F) (p : MvPolynomial (Fin n) F) :
    MvPolynomial.eval x (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, hp]

/-- **Section 2.1 (`main.tex:101-112`)**: a key pair of a generic multivariate signature scheme
over a field `F`, consisting of a quadratic central map `F : F^n → F^m` with trapdoor preimage
finder, and two invertible affine transformations `S₁ : F^m ≃ F^m` and `S₂ : F^n ≃ F^n`. -/
structure MultivariateKeyPair (F : Type*) [Field F] (n m : ℕ) where
  /-- Invertible outer affine map `S₁ : F^m ≃ F^m`. -/
  affineOut : (Fin m → F) ≃ᵃ[F] (Fin m → F)
  /-- Central quadratic map `F : F^n → F^m`. -/
  centralSystem : MQSystem F n m
  /-- Invertible inner affine map `S₂ : F^n ≃ F^n`. -/
  affineIn : (Fin n → F) ≃ᵃ[F] (Fin n → F)
  /-- Trapdoor preimage finder `F⁻¹ : F^m → Option F^n`. -/
  invertCentral : (Fin m → F) → Option (Fin n → F)
  /-- Soundness of the trapdoor preimage finder: every returned preimage evaluates to `y`. -/
  invertCentral_spec : ∀ y x, invertCentral y = some x → centralSystem.eval x = y

namespace MultivariateKeyPair

variable {F : Type*} [Field F] {n m : ℕ}

/-- The public key map `P = S₁ ∘ F ∘ S₂ : F^n → F^m` (`main.tex:107`). -/
noncomputable def publicMap (kp : MultivariateKeyPair F n m) (x : Fin n → F) : Fin m → F :=
  kp.affineOut (kp.centralSystem.eval (kp.affineIn x))

/-- Signing algorithm `Sig(y, sec_k)` (`main.tex:109`): recursively computes
`x₀ = S₁⁻¹(y)`, `x₁ = F⁻¹(x₀)`, and `x = S₂⁻¹(x₁)`. -/
def sign (kp : MultivariateKeyPair F n m) (y : Fin m → F) : Option (Fin n → F) :=
  (kp.invertCentral (kp.affineOut.symm y)).map kp.affineIn.symm

/-- Verification predicate `Ver(x, y, pub_k)` (`main.tex:111`): accepts iff `P(x) = y`. -/
noncomputable def verify [DecidableEq F] (kp : MultivariateKeyPair F n m)
    (y : Fin m → F) (x : Fin n → F) : Bool :=
  decide (kp.publicMap x = y)

/-- **Correctness of the generic multivariate signature scheme (`main.tex:109-111`)**:
every signature `x` returned by `sign` on message `y` satisfies `P(x) = y`. -/
theorem publicMap_sign (kp : MultivariateKeyPair F n m) {y : Fin m → F} {x : Fin n → F}
    (hx : kp.sign y = some x) : kp.publicMap x = y := by
  simp only [sign, Option.map_eq_some_iff] at hx
  obtain ⟨x₁, hx₁, rfl⟩ := hx
  simp only [publicMap, AffineEquiv.apply_symm_apply]
  rw [kp.invertCentral_spec _ _ hx₁, AffineEquiv.apply_symm_apply]

/-- Boolean verification correctness of the generic multivariate signature scheme. -/
theorem verify_sign [DecidableEq F] (kp : MultivariateKeyPair F n m)
    {y : Fin m → F} {x : Fin n → F} (hx : kp.sign y = some x) :
    kp.verify y x = true := by
  simp [verify, kp.publicMap_sign hx]

private noncomputable def affineCoordPoly {d : ℕ}
    (T : (Fin d → F) ≃ᵃ[F] (Fin d → F)) (i : Fin d) : MvPolynomial (Fin d) F :=
  C (T 0 i) + ∑ j : Fin d, C (T.linear (Pi.single j 1) i) * X j

private theorem eval_affineCoordPoly {d : ℕ}
    (T : (Fin d → F) ≃ᵃ[F] (Fin d → F)) (i : Fin d) (x : Fin d → F) :
    MvPolynomial.eval x (affineCoordPoly T i) = T x i := by
  classical
  have hT : T x = T.linear x + T 0 := by
    have h := T.map_vadd (0 : Fin d → F) x
    simpa [vadd_eq_add, add_comm] using h
  have hx : x = ∑ j : Fin d, x j • Pi.single j (1 : F) := by
    ext k
    simp [Pi.single_apply]
  have hlin : T.linear x i = ∑ j : Fin d, T.linear (Pi.single j 1) i * x j := by
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, Finset.sum_apply, mul_comm]
  simp only [affineCoordPoly, map_add, map_sum, map_mul, eval_C, eval_X, hT, Pi.add_apply, hlin]
  ring

private theorem totalDegree_affineCoordPoly_le {d : ℕ}
    (T : (Fin d → F) ≃ᵃ[F] (Fin d → F)) (i : Fin d) :
    (affineCoordPoly T i).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  calc
    (C (T.linear (Pi.single j 1) i) * X j).totalDegree
        ≤ (C (T.linear (Pi.single j 1) i) : MvPolynomial (Fin d) F).totalDegree +
            (X j : MvPolynomial (Fin d) F).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = 1 := by simp

/-- The explicit `MQSystem` representing the public key map `P = S₁ ∘ F ∘ S₂`. -/
noncomputable def publicSystem (kp : MultivariateKeyPair F n m) : MQSystem F n m where
  eqs i :=
    C (kp.affineOut 0 i) +
      ∑ j : Fin m,
        C (kp.affineOut.linear (Pi.single j 1) i) *
          MvPolynomial.aeval (affineCoordPoly kp.affineIn) (kp.centralSystem.eqs j)
  totalDegree_le i := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    calc
      (C (kp.affineOut.linear (Pi.single j 1) i) *
          MvPolynomial.aeval (affineCoordPoly kp.affineIn) (kp.centralSystem.eqs j)).totalDegree
          ≤ (C (kp.affineOut.linear (Pi.single j 1) i) : MvPolynomial (Fin n) F).totalDegree +
              (MvPolynomial.aeval (affineCoordPoly kp.affineIn)
                (kp.centralSystem.eqs j)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + (kp.centralSystem.eqs j).totalDegree := by
        gcongr
        · simp
        · exact totalDegree_aeval_linear_le _ (totalDegree_affineCoordPoly_le kp.affineIn) _
      _ ≤ 2 := by
        simpa using kp.centralSystem.totalDegree_le j

/-- The public key map `P = S₁ ∘ F ∘ S₂` agrees pointwise with its `MQSystem` presentation. -/
theorem publicMap_eq_eval_publicSystem (kp : MultivariateKeyPair F n m) (x : Fin n → F) :
    kp.publicMap x = kp.publicSystem.eval x := by
  classical
  ext i
  have hOut : kp.affineOut (kp.centralSystem.eval (kp.affineIn x)) =
      kp.affineOut.linear (kp.centralSystem.eval (kp.affineIn x)) + kp.affineOut 0 := by
    have h := kp.affineOut.map_vadd (0 : Fin m → F) (kp.centralSystem.eval (kp.affineIn x))
    simpa [vadd_eq_add, add_comm] using h
  have hdecomp : kp.centralSystem.eval (kp.affineIn x) =
      ∑ j : Fin m, kp.centralSystem.eval (kp.affineIn x) j • Pi.single j (1 : F) := by
    ext k
    simp [Pi.single_apply]
  have hlin : kp.affineOut.linear (kp.centralSystem.eval (kp.affineIn x)) i =
      ∑ j : Fin m, kp.affineOut.linear (Pi.single j 1) i *
        kp.centralSystem.eval (kp.affineIn x) j := by
    conv_lhs => rw [hdecomp]
    simp [map_sum, map_smul, Finset.sum_apply, mul_comm]
  have haeval : ∀ j,
      MvPolynomial.eval x (MvPolynomial.aeval (affineCoordPoly kp.affineIn)
        (kp.centralSystem.eqs j)) = kp.centralSystem.eval (kp.affineIn x) j := by
    intro j
    rw [eval_aeval_eq]
    have hfun : (fun k ↦ MvPolynomial.eval x (affineCoordPoly kp.affineIn k)) =
        kp.affineIn x := by
      funext k
      exact eval_affineCoordPoly kp.affineIn k x
    simp [MQSystem.eval, hfun]
  simp only [publicMap, publicSystem, MQSystem.eval, hOut, Pi.add_apply, hlin, map_add,
    map_sum, map_mul, eval_C, haeval]
  ring

/-- Signature verification `Ver(x, y, pub_k) = true` is equivalent to `x` solving the shifted
`MQ` system `P(x) - y = 0`. -/
theorem verify_eq_true_iff_mqSolution [DecidableEq F] (kp : MultivariateKeyPair F n m)
    (y : Fin m → F) (x : Fin n → F) :
    kp.verify y x = true ↔ (kp.publicSystem.shift y).IsSolution x := by
  rw [verify, decide_eq_true_eq, kp.publicMap_eq_eval_publicSystem,
    MQSystem.isSolution_shift_iff]

end MultivariateKeyPair

/-! ### Section 6: Efficiency Analysis (Table 1 and UOV Parameters) -/

/-- The finite set of monomials of total degree at most `2` in `n` variables, represented by
unordered pairs of indices in `Option (Fin n)` via `Sym2 (Option (Fin n))`:
* `s(none, none)` represents the constant monomial `1` (degree `0`),
* `s(none, some i)` represents the linear monomial `x_i` (degree `1`),
* `s(some i, some j)` represents the quadratic monomial `x_i x_j` (degree `2`). -/
def degreeLeTwoMonomials (n : ℕ) : Finset (Sym2 (Option (Fin n))) :=
  Finset.univ

/-- An inhomogeneous degree-`≤ 2` polynomial in `n` variables has exactly
`(n + 2) * (n + 1) / 2` monomials (`main.tex:467`). -/
theorem card_degreeLeTwoMonomials (n : ℕ) :
    (degreeLeTwoMonomials n).card = (n + 2) * (n + 1) / 2 := by
  have hcard : Fintype.card (Option (Fin n)) = n + 1 := by simp
  rw [degreeLeTwoMonomials, Finset.card_univ, Sym2.card, hcard, Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]

/-- **Table 1 (`main.tex:467, 477, 479`)**: the number of `F_q` elements in a public key of `m`
inhomogeneous quadratic polynomials in `n` variables is `m * (n + 2) * (n + 1) / 2`. -/
theorem publicKey_fieldElement_count (m n : ℕ) :
    m * (degreeLeTwoMonomials n).card = m * (n + 2) * (n + 1) / 2 := by
  rw [card_degreeLeTwoMonomials]
  have heven : 2 ∣ (n + 2) * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
  have hmul : m * ((n + 2) * (n + 1) / 2) = m * ((n + 2) * (n + 1)) / 2 :=
    (Nat.mul_div_assoc m heven).symm
  rw [hmul, Nat.mul_assoc]

/-- **Table 1 (`main.tex:467, 481-482`)**: a `Mul-SAN` signature pair `(σ₁, σ₂) ∈ F_q^n × F_q^n`
contains `2 * n` field elements (for both the signer's signature and the sanitized signature). -/
theorem signature_fieldElement_count (n : ℕ) :
    Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
  simp [two_mul]

/-- **Table 1 (`main.tex:467, 478, 480`)**: the linear parts `(S_lin, T_lin)` of the two secret
affine transformations together with `C` central-map elements occupy `n ^ 2 + m ^ 2 + C` field
elements. -/
theorem privateKey_linear_fieldElement_count (n m C : ℕ) :
    Fintype.card (Fin n × Fin n) + Fintype.card (Fin m × Fin m) + C = n ^ 2 + m ^ 2 + C := by
  simp [sq]

/-- Concrete Section 6 UOV instantiation check (`main.tex:489-490`): over `GF(16)`
(`Cslib.Crypto.UOV.F16`) with `(n = 160, m = 64)`, the field has cardinality `16`, the public key
contains `834624` field elements, and a signature pair contains `320` field elements. -/
theorem uov_f16_instantiation_counts :
    Fintype.card Cslib.Crypto.UOV.F16 = 16 ∧
      64 * (degreeLeTwoMonomials 160).card = 834624 ∧
      Fintype.card (Fin 160 ⊕ Fin 160) = 320 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Fintype.card_congr Cslib.Crypto.UOV.f16EquivNibble).trans (Fintype.card_fin 16)
  · rw [publicKey_fieldElement_count]
  · rw [signature_fieldElement_count]

/-! ### Non-Degenerate Intended-Domain Witness over `GF(16)` -/

/-- A concrete, genuinely quadratic (degree `2`) triangular central map on `GF(16)^2 → GF(16)^2`
with exact trapdoor inversion: `F(x₀, x₁) = (x₀, x₁ + x₀²)`. -/
noncomputable def triangularQuadraticWitness :
    MultivariateKeyPair Cslib.Crypto.UOV.F16 2 2 where
  affineOut := AffineEquiv.refl Cslib.Crypto.UOV.F16 (Fin 2 → Cslib.Crypto.UOV.F16)
  centralSystem :=
    { eqs := fun i ↦ if i = 0 then X 0 else X 1 + X 0 * X 0
      totalDegree_le := fun i ↦ by
        fin_cases i
        · simp
        · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
          calc
            (X 0 * X 0 : MvPolynomial (Fin 2) Cslib.Crypto.UOV.F16).totalDegree
                ≤ (X 0 : MvPolynomial (Fin 2) Cslib.Crypto.UOV.F16).totalDegree +
                    (X 0 : MvPolynomial (Fin 2) Cslib.Crypto.UOV.F16).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
            _ = 2 := by simp }
  affineIn := AffineEquiv.refl Cslib.Crypto.UOV.F16 (Fin 2 → Cslib.Crypto.UOV.F16)
  invertCentral y := some ![y 0, y 1 - y 0 * y 0]
  invertCentral_spec y x hx := by
    have hxeq : x = ![y 0, y 1 - y 0 * y 0] := (Option.some.inj hx).symm
    subst hxeq
    ext i
    fin_cases i <;> simp [MQSystem.eval]

/-- Non-vacuity witness: `triangularQuadraticWitness` over `GF(16)` is genuinely quadratic, signs
a nonzero target vector `y`, and its signature verifies and solves the shifted `MQ` system. -/
theorem triangularQuadraticWitness_nonvacuous :
    let y : Fin 2 → Cslib.Crypto.UOV.F16 := ![1, 0]
    ∃ x, triangularQuadraticWitness.sign y = some x ∧
      triangularQuadraticWitness.verify y x = true ∧
      (triangularQuadraticWitness.publicSystem.shift y).IsSolution x := by
  intro y
  refine ⟨![y 0, y 1 - y 0 * y 0], rfl, ?_, ?_⟩
  · exact triangularQuadraticWitness.verify_sign rfl
  · exact (triangularQuadraticWitness.verify_eq_true_iff_mqSolution y _).mp
      (triangularQuadraticWitness.verify_sign rfl)

end Papers.arxiv_2312_16322

end
