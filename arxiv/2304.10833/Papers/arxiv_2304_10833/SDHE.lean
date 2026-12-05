module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Selvaraj, S. M. Udhaya Sankar, D.
   Dhinakaran, T. P. Anish, "Outsourced Analysis of Encrypted Graphs in the Cloud with Privacy
   Protection", arXiv:2304.10833, https://arxiv.org/abs/2304.10833, DOI:
   https://doi.org/10.14445/23488379/IJEEE-V10I1P105. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2304_10833.ASHE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-2 Somewhat Homomorphic Encryption (SDHE) and Catalano–Fiore Expansion

Formalizes the algebraic degree-2 somewhat homomorphic encryption (SDHE / SHE) properties from
Section 2 (`paper.md:37`) and Section 3.2 (`paper.md:84-88`) of *Outsourced Analysis of Encrypted
Graphs in the Cloud with Privacy Protection* (`arXiv:2304.10833`):

* Arithmetic expressions `ArithExpr`, their multiplicative depth `mulDepth`, canonical translation
  into `MvPolynomial`, and the degree bound `totalDegree ≤ 2 ^ mulDepth`.
* The paper's two Section 3.2 examples (`paper.md:86`):
  `(n₁ + n₂)(n₃ + n₄) + (n₅ + n₆)(n₇ + n₈)` has multiplicative depth `1` (total degree `≤ 2`),
  whereas `n₁ * n₂ * n₃` has multiplicative depth `2` and total degree `3`, provably outside
  multiplicative depth `≤ 1` over any nontrivial commutative semiring.
* Two-level degree-2 homomorphic evaluation (`Degree2SHE`) and universal correctness for all
  expressions with `mulDepth ≤ 1`.
* Concrete instantiation via the Catalano–Fiore (2015) degree-2 transform built on
  `CslibFrontier`'s Paillier cryptosystem, proving exact correctness of encrypted-by-encrypted
  matrix-vector multiplication and its exact `k ^ 2` quadratic-ciphertext expansion
  (`paper.md:88`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2304_10833.ArithExpr`: arithmetic expressions with semantic evaluation `eval`,
  multiplicative depth `mulDepth`, and multivariate polynomial translation `toMvPolynomial`.
* `Papers.arxiv_2304_10833.sdheExampleExpr`, `tripleProductExpr`: the depth-1 and depth-2
  examples from Section 3.2 (`paper.md:86`).
* `Papers.arxiv_2304_10833.Degree2SHE`: two-level degree-2 somewhat homomorphic encryption
  interface with universal `evalDepthOne` evaluator.
* `Papers.arxiv_2304_10833.CatalanoFioreLevel1`, `CatalanoFioreLevel2`, `catalanoFioreSHE`:
  concrete Catalano–Fiore degree-2 construction over Paillier.
* `Papers.arxiv_2304_10833.cfDotProduct`, `cfMulVec`: encrypted-by-encrypted dot product and
  matrix-vector multiplication in Catalano–Fiore over Paillier.

## Main results

* `Papers.arxiv_2304_10833.totalDegree_toMvPolynomial_le_two_pow_mulDepth`:
  `e.toMvPolynomial.totalDegree ≤ 2 ^ e.mulDepth`.
* `Papers.arxiv_2304_10833.sdheExampleExpr_mulDepth`,
  `tripleProductExpr_mulDepth`, `tripleProduct_not_mulDepth_le_one`: exact depth-1 vs. depth-2
  separation for the Section 3.2 examples (`paper.md:86`).
* `Papers.arxiv_2304_10833.Degree2SHE.dec₂_evalDepthOne`: universal correctness of degree-2
  homomorphic evaluation for every `mulDepth ≤ 1` expression.
* `Papers.arxiv_2304_10833.cfDec₂_cfMulVec`, `cfMulVec_totalQuadTerms_eq_sq`: correctness and
  exact `k ^ 2` ciphertext-pair expansion of encrypted `k × k` matrix times encrypted `k`-vector
  multiplication (`paper.md:88`).
-/

public section

namespace Papers.arxiv_2304_10833

open Cslib Cslib.Crypto
open scoped Matrix

universe u v

/-! ### Arithmetic Expressions, Multiplicative Depth, and Multivariate Polynomials -/

/-- Arithmetic expression tree over variables `ι` and constants `R`. -/
inductive ArithExpr (ι : Type u) (R : Type v) : Type (max u v)
  | var (i : ι)
  | const (r : R)
  | add (e₁ e₂ : ArithExpr ι R)
  | mul (e₁ e₂ : ArithExpr ι R)

namespace ArithExpr

/-- Semantic evaluation of an arithmetic expression at an assignment `x : ι → R`. -/
@[expose] def eval {ι : Type u} {R : Type v} [Semiring R] (x : ι → R) : ArithExpr ι R → R
  | var i => x i
  | const r => r
  | add e₁ e₂ => eval x e₁ + eval x e₂
  | mul e₁ e₂ => eval x e₁ * eval x e₂

/-- Multiplicative depth of an arithmetic expression: maximum number of multiplications along any
root-to-leaf path (Section 3.2, `paper.md:86`). -/
@[expose] def mulDepth {ι : Type u} {R : Type v} : ArithExpr ι R → ℕ
  | var _ => 0
  | const _ => 0
  | add e₁ e₂ => max e₁.mulDepth e₂.mulDepth
  | mul e₁ e₂ => max e₁.mulDepth e₂.mulDepth + 1

/-- Canonical translation of an arithmetic expression into `MvPolynomial ι R`. -/
@[expose] noncomputable def toMvPolynomial {ι : Type u} {R : Type v} [CommSemiring R] :
    ArithExpr ι R → MvPolynomial ι R
  | var i => MvPolynomial.X i
  | const r => MvPolynomial.C r
  | add e₁ e₂ => e₁.toMvPolynomial + e₂.toMvPolynomial
  | mul e₁ e₂ => e₁.toMvPolynomial * e₂.toMvPolynomial

/-- Semantic faithfulness of `toMvPolynomial`: polynomial evaluation agrees with `eval`. -/
@[simp] theorem eval_toMvPolynomial {ι : Type u} {R : Type v} [CommSemiring R]
    (x : ι → R) (e : ArithExpr ι R) :
    MvPolynomial.eval x e.toMvPolynomial = e.eval x := by
  induction e with
  | var i => simp only [toMvPolynomial, eval, MvPolynomial.eval_X]
  | const r => simp only [toMvPolynomial, eval, MvPolynomial.eval_C]
  | add e₁ e₂ ih₁ ih₂ => simp only [toMvPolynomial, eval, map_add, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp only [toMvPolynomial, eval, map_mul, ih₁, ih₂]

/-- Every arithmetic expression of multiplicative depth `d` denotes a multivariate polynomial of
total degree at most `2 ^ d`. -/
theorem totalDegree_toMvPolynomial_le_two_pow_mulDepth {ι : Type u} {R : Type v} [CommSemiring R]
    (e : ArithExpr ι R) :
    e.toMvPolynomial.totalDegree ≤ 2 ^ e.mulDepth := by
  induction e with
  | var i =>
    simp only [toMvPolynomial, mulDepth, pow_zero]
    rcases subsingleton_or_nontrivial R with hR | hR
    · rw [Subsingleton.elim (MvPolynomial.X i) (0 : MvPolynomial ι R),
        MvPolynomial.totalDegree_zero]
      exact Nat.zero_le 1
    · rw [MvPolynomial.totalDegree_X]
  | const r =>
    simp only [toMvPolynomial, mulDepth, pow_zero, MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [toMvPolynomial, mulDepth]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans ih₁ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    · exact le_trans ih₂ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [toMvPolynomial, mulDepth]
    have h1 : e₁.toMvPolynomial.totalDegree ≤ 2 ^ max e₁.mulDepth e₂.mulDepth :=
      le_trans ih₁ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have h2 : e₂.toMvPolynomial.totalDegree ≤ 2 ^ max e₁.mulDepth e₂.mulDepth :=
      le_trans ih₂ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    calc
      (e₁.toMvPolynomial * e₂.toMvPolynomial).totalDegree
          ≤ e₁.toMvPolynomial.totalDegree + e₂.toMvPolynomial.totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 ^ max e₁.mulDepth e₂.mulDepth + 2 ^ max e₁.mulDepth e₂.mulDepth :=
            Nat.add_le_add h1 h2
      _ = 2 ^ (max e₁.mulDepth e₂.mulDepth + 1) := by ring

/-- Every expression of multiplicative depth at most `1` computes a degree-at-most-2 polynomial. -/
theorem totalDegree_toMvPolynomial_le_two_of_mulDepth_le_one {ι : Type u} {R : Type v}
    [CommSemiring R] {e : ArithExpr ι R} (h : e.mulDepth ≤ 1) :
    e.toMvPolynomial.totalDegree ≤ 2 :=
  le_trans e.totalDegree_toMvPolynomial_le_two_pow_mulDepth
    (le_trans (Nat.pow_le_pow_right (by omega) h) (by decide))

end ArithExpr

/-! ### Section 3.2 Examples: Depth-1 vs. Depth-2 Separation (`paper.md:86`) -/

/-- The Section 3.2 degree-2 example (`paper.md:86`):
`(n₁ + n₂)(n₃ + n₄) + (n₅ + n₆)(n₇ + n₈)`. -/
@[expose] def sdheExampleExpr {R : Type v} : ArithExpr (Fin 8) R :=
  .add (.mul (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
    (.mul (.add (.var 4) (.var 5)) (.add (.var 6) (.var 7)))

/-- Evaluation of `sdheExampleExpr` matches `(n₀ + n₁)(n₂ + n₃) + (n₄ + n₅)(n₆ + n₇)`. -/
theorem sdheExampleExpr_eval {R : Type v} [Semiring R] (n : Fin 8 → R) :
    sdheExampleExpr.eval n = (n 0 + n 1) * (n 2 + n 3) + (n 4 + n 5) * (n 6 + n 7) :=
  rfl

/-- `sdheExampleExpr` requires multiplicative depth exactly `1` (Section 3.2, `paper.md:86`). -/
theorem sdheExampleExpr_mulDepth {R : Type v} :
    (sdheExampleExpr (R := R)).mulDepth = 1 :=
  rfl

/-- `sdheExampleExpr` denotes a polynomial of total degree at most `2`. -/
theorem sdheExampleExpr_totalDegree_le_two {R : Type v} [CommSemiring R] :
    (sdheExampleExpr (R := R)).toMvPolynomial.totalDegree ≤ 2 :=
  ArithExpr.totalDegree_toMvPolynomial_le_two_of_mulDepth_le_one sdheExampleExpr_mulDepth.le

/-- The Section 3.2 depth-2 comparison expression (`paper.md:86`): `n₁ * n₂ * n₃`. -/
@[expose] def tripleProductExpr {R : Type v} : ArithExpr (Fin 3) R :=
  .mul (.var 0) (.mul (.var 1) (.var 2))

/-- Evaluation of `tripleProductExpr` matches `n₀ * (n₁ * n₂)`. -/
theorem tripleProductExpr_eval {R : Type v} [Semiring R] (n : Fin 3 → R) :
    tripleProductExpr.eval n = n 0 * (n 1 * n 2) :=
  rfl

/-- `tripleProductExpr` has multiplicative depth `2` (Section 3.2, `paper.md:86`). -/
theorem tripleProductExpr_mulDepth {R : Type v} :
    (tripleProductExpr (R := R)).mulDepth = 2 :=
  rfl

/-- Over any nontrivial commutative semiring, the monomial `X 0 * (X 1 * X 2)` has total degree
exactly `3`. -/
theorem totalDegree_tripleProduct_eq_three {R : Type v} [CommSemiring R] [Nontrivial R] :
    (tripleProductExpr (R := R)).toMvPolynomial.totalDegree = 3 := by
  have hmon : (tripleProductExpr (R := R)).toMvPolynomial =
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 3) 1 + (Finsupp.single 1 1 + Finsupp.single 2 1)) (1 : R) := by
    simp only [tripleProductExpr, ArithExpr.toMvPolynomial, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmon, MvPolynomial.totalDegree_monomial _ one_ne_zero]
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  rfl

/-- Degree-2 separation (Section 3.2, `paper.md:86`): over any nontrivial commutative semiring `R`,
no expression of multiplicative depth `≤ 1` represents the triple product `X 0 * (X 1 * X 2)`. -/
theorem tripleProduct_not_mulDepth_le_one {R : Type v} [CommSemiring R] [Nontrivial R]
    (e : ArithExpr (Fin 3) R) (hdepth : e.mulDepth ≤ 1) :
    e.toMvPolynomial ≠ (tripleProductExpr (R := R)).toMvPolynomial := by
  intro heq
  have hle : e.toMvPolynomial.totalDegree ≤ 2 :=
    ArithExpr.totalDegree_toMvPolynomial_le_two_of_mulDepth_le_one hdepth
  rw [heq, totalDegree_tripleProduct_eq_three] at hle
  omega

/-! ### Two-Level Degree-2 Somewhat Homomorphic Encryption (`Degree2SHE`) -/

/-- A two-level degree-2 somewhat homomorphic encryption interface over a commutative semiring `R`:
level-1 ciphertexts `C₁` support arbitrary additions and a single multiplication into level-2
ciphertexts `C₂`, which in turn support arbitrary additions (Section 3.2, `paper.md:86`). -/
structure Degree2SHE (R : Type u) [CommSemiring R] where
  /-- Level-1 ciphertext carrier (fresh and additively combined ciphertexts). -/
  C₁ : Type v
  /-- Level-2 ciphertext carrier (after up to one homomorphic multiplication). -/
  C₂ : Type v
  /-- Validity predicate coupling a level-1 ciphertext to its plaintext. -/
  valid₁ : C₁ → R → Prop
  /-- Validity predicate coupling a level-2 ciphertext to its plaintext. -/
  valid₂ : C₂ → R → Prop
  /-- Level-1 decryption map. -/
  dec₁ : C₁ → R
  /-- Level-2 decryption map. -/
  dec₂ : C₂ → R
  /-- Trivial level-1 encoding of a plaintext constant. -/
  const₁ : R → C₁
  /-- Level-1 homomorphic addition. -/
  add₁ : C₁ → C₁ → C₁
  /-- Lifting a level-1 ciphertext into level-2 without multiplication. -/
  lift : C₁ → C₂
  /-- Level-2 homomorphic addition. -/
  add₂ : C₂ → C₂ → C₂
  /-- Single-level homomorphic multiplication from `C₁ × C₁` into `C₂`. -/
  mul : C₁ → C₁ → C₂
  /-- Level-1 decryption correctness on valid ciphertexts. -/
  dec₁_of_valid : ∀ {c m}, valid₁ c m → dec₁ c = m
  /-- Level-2 decryption correctness on valid ciphertexts. -/
  dec₂_of_valid : ∀ {c m}, valid₂ c m → dec₂ c = m
  /-- Plaintext constants produce valid level-1 ciphertexts. -/
  valid_const₁ : ∀ r, valid₁ (const₁ r) r
  /-- Level-1 homomorphic addition preserves validity. -/
  valid_add₁ : ∀ {c₁ c₂ m₁ m₂}, valid₁ c₁ m₁ → valid₁ c₂ m₂ → valid₁ (add₁ c₁ c₂) (m₁ + m₂)
  /-- Lifting preserves validity. -/
  valid_lift : ∀ {c m}, valid₁ c m → valid₂ (lift c) m
  /-- Level-2 homomorphic addition preserves validity. -/
  valid_add₂ : ∀ {c₁ c₂ m₁ m₂}, valid₂ c₁ m₁ → valid₂ c₂ m₂ → valid₂ (add₂ c₁ c₂) (m₁ + m₂)
  /-- Level-1 multiplication into level-2 preserves validity. -/
  valid_mul : ∀ {c₁ c₂ m₁ m₂}, valid₁ c₁ m₁ → valid₁ c₂ m₂ → valid₂ (mul c₁ c₂) (m₁ * m₂)

namespace Degree2SHE

/-- Homomorphic level-1 evaluator for linear (`mulDepth = 0`) arithmetic expressions. -/
@[expose] def evalLinear {R : Type u} [CommSemiring R] (S : Degree2SHE.{u, v} R) {ι : Type*}
    (c : ι → S.C₁) : ArithExpr ι R → S.C₁
  | .var i => c i
  | .const r => S.const₁ r
  | .add e₁ e₂ => S.add₁ (S.evalLinear c e₁) (S.evalLinear c e₂)
  | .mul _ _ => S.const₁ 0

/-- Homomorphic level-2 evaluator for arbitrary arithmetic expressions of multiplicative depth
at most `1`. -/
@[expose] def evalDepthOne {R : Type u} [CommSemiring R] (S : Degree2SHE.{u, v} R) {ι : Type*}
    (c : ι → S.C₁) : ArithExpr ι R → S.C₂
  | .var i => S.lift (c i)
  | .const r => S.lift (S.const₁ r)
  | .add e₁ e₂ => S.add₂ (S.evalDepthOne c e₁) (S.evalDepthOne c e₂)
  | .mul e₁ e₂ => S.mul (S.evalLinear c e₁) (S.evalLinear c e₂)

/-- Validity of `evalLinear` on every `mulDepth = 0` expression. -/
theorem valid_evalLinear {R : Type u} [CommSemiring R] (S : Degree2SHE.{u, v} R) {ι : Type*}
    {x : ι → R} {c : ι → S.C₁} (hc : ∀ i, S.valid₁ (c i) (x i))
    {e : ArithExpr ι R} (hd : e.mulDepth = 0) :
    S.valid₁ (S.evalLinear c e) (e.eval x) := by
  induction e with
  | var i => exact hc i
  | const r => exact S.valid_const₁ r
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [ArithExpr.mulDepth, Nat.max_eq_zero_iff] at hd
    exact S.valid_add₁ (ih₁ hd.1) (ih₂ hd.2)
  | mul _ _ =>
    simp only [ArithExpr.mulDepth, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hd

/-- Validity of `evalDepthOne` on every `mulDepth ≤ 1` expression. -/
theorem valid_evalDepthOne {R : Type u} [CommSemiring R] (S : Degree2SHE.{u, v} R) {ι : Type*}
    {x : ι → R} {c : ι → S.C₁} (hc : ∀ i, S.valid₁ (c i) (x i))
    {e : ArithExpr ι R} (hd : e.mulDepth ≤ 1) :
    S.valid₂ (S.evalDepthOne c e) (e.eval x) := by
  induction e with
  | var i => exact S.valid_lift (hc i)
  | const r => exact S.valid_lift (S.valid_const₁ r)
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [ArithExpr.mulDepth, max_le_iff] at hd
    exact S.valid_add₂ (ih₁ hd.1) (ih₂ hd.2)
  | mul e₁ e₂ =>
    have h1 : e₁.mulDepth = 0 := by
      simp only [ArithExpr.mulDepth] at hd
      omega
    have h2 : e₂.mulDepth = 0 := by
      simp only [ArithExpr.mulDepth] at hd
      omega
    exact S.valid_mul (S.valid_evalLinear hc h1) (S.valid_evalLinear hc h2)

/-- Universal correctness of degree-2 homomorphic evaluation: for every expression `e` of
multiplicative depth at most `1`, decrypting `S.evalDepthOne c e` recovers `e.eval x`
(Section 3.2, `paper.md:86`). -/
theorem dec₂_evalDepthOne {R : Type u} [CommSemiring R] (S : Degree2SHE.{u, v} R) {ι : Type*}
    {x : ι → R} {c : ι → S.C₁} (hc : ∀ i, S.valid₁ (c i) (x i))
    {e : ArithExpr ι R} (hd : e.mulDepth ≤ 1) :
    S.dec₂ (S.evalDepthOne c e) = e.eval x :=
  S.dec₂_of_valid (S.valid_evalDepthOne hc hd)

/-- Correctness on the exact Section 3.2 example `(n₀ + n₁)(n₂ + n₃) + (n₄ + n₅)(n₆ + n₇)`
(`paper.md:86`). -/
theorem dec₂_sdheExampleExpr {R : Type u} [CommSemiring R] (S : Degree2SHE.{u, v} R)
    {x : Fin 8 → R} {c : Fin 8 → S.C₁} (hc : ∀ i, S.valid₁ (c i) (x i)) :
    S.dec₂ (S.evalDepthOne c sdheExampleExpr) =
      (x 0 + x 1) * (x 2 + x 3) + (x 4 + x 5) * (x 6 + x 7) :=
  S.dec₂_evalDepthOne hc sdheExampleExpr_mulDepth.le

end Degree2SHE

/-! ### Concrete Catalano–Fiore (2015) Degree-2 Construction over Paillier -/

section CatalanoFiore

variable {N : ℕ} [NeZero N]

/-- Catalano–Fiore level-1 ciphertext over Paillier (Section 2, `paper.md:37`; Section 3.2,
`paper.md:86-88`): a masked plaintext `mask = m - b` paired with a Paillier encryption `cipher`
of the mask `b`. -/
@[ext] structure CatalanoFioreLevel1 (N : ℕ) where
  /-- Masked plaintext residue `α = m - b ∈ ZMod N`. -/
  mask : ZMod N
  /-- Paillier encryption of the random mask `b ∈ ZMod N`. -/
  cipher : (ZMod (N ^ 2))ˣ

/-- Catalano–Fiore level-2 ciphertext over Paillier: a plaintext constant `constTerm`, a linear
Paillier ciphertext `linCipher`, and a list `quadTerms` of cross-term ciphertext pairs whose
decrypted products are summed. -/
@[ext] structure CatalanoFioreLevel2 (N : ℕ) where
  /-- Plaintext constant term `β ∈ ZMod N`. -/
  constTerm : ZMod N
  /-- Linear Paillier ciphertext encrypting the cross-linear terms. -/
  linCipher : (ZMod (N ^ 2))ˣ
  /-- Quadratic cross-term pairs `(u, v)` whose decrypted values are multiplied and summed. -/
  quadTerms : List ((ZMod (N ^ 2))ˣ × (ZMod (N ^ 2))ˣ)

/-- Catalano–Fiore level-1 decryption: `α + Dec(c)`. -/
@[expose] def cfDec₁ (c : CatalanoFioreLevel1 N) : ZMod N :=
  c.mask + paillierDecrypt N N.totient c.cipher

/-- Catalano–Fiore level-2 decryption: `β + Dec(c_lin) + ∑ (u, v) ∈ quadTerms, Dec(u) * Dec(v)`. -/
@[expose] def cfDec₂ (c : CatalanoFioreLevel2 N) : ZMod N :=
  c.constTerm + paillierDecrypt N N.totient c.linCipher +
    (c.quadTerms.map fun p ↦
      paillierDecrypt N N.totient p.1 * paillierDecrypt N N.totient p.2).sum

/-- Level-1 validity: `c.cipher` is a valid Paillier encryption of `m - c.mask`. -/
def cfValid₁ (c : CatalanoFioreLevel1 N) (m : ZMod N) : Prop :=
  c.cipher ∈ (ProbComp.eval (paillierEncrypt N (m - c.mask))).support

/-- Characterization of Catalano–Fiore level-1 validity. -/
theorem cfValid₁_iff {c : CatalanoFioreLevel1 N} {m : ZMod N} :
    cfValid₁ c m ↔ c.cipher ∈ (ProbComp.eval (paillierEncrypt N (m - c.mask))).support :=
  Iff.rfl

/-- Level-2 validity: `c.linCipher` and every pair in `c.quadTerms` are valid Paillier
encryptions whose algebraic combination equals `m`. -/
def cfValid₂ (c : CatalanoFioreLevel2 N) (m : ZMod N) : Prop :=
  ∃ (b : ZMod N) (qs : List (ZMod N × ZMod N)),
    c.linCipher ∈ (ProbComp.eval (paillierEncrypt N b)).support ∧
      List.Forall₂
        (fun p q ↦
          p.1 ∈ (ProbComp.eval (paillierEncrypt N q.1)).support ∧
            p.2 ∈ (ProbComp.eval (paillierEncrypt N q.2)).support)
        c.quadTerms qs ∧
      c.constTerm + b + (qs.map fun q ↦ q.1 * q.2).sum = m

/-- Trivial level-1 encoding of a plaintext constant `r` with zero mask. -/
@[expose] def cfConst₁ (r : ZMod N) : CatalanoFioreLevel1 N :=
  ⟨r, 1⟩

/-- Level-1 homomorphic addition `(α₁ + α₂, c₁ * c₂)`. -/
@[expose] def cfAdd₁ (c₁ c₂ : CatalanoFioreLevel1 N) : CatalanoFioreLevel1 N :=
  ⟨c₁.mask + c₂.mask, c₁.cipher * c₂.cipher⟩

/-- Lifting a level-1 ciphertext into level-2 with an empty quadratic pair list. -/
@[expose] def cfLift (c : CatalanoFioreLevel1 N) : CatalanoFioreLevel2 N :=
  ⟨c.mask, c.cipher, []⟩

/-- Level-2 homomorphic addition concatenating quadratic cross-term lists. -/
@[expose] def cfAdd₂ (c₁ c₂ : CatalanoFioreLevel2 N) : CatalanoFioreLevel2 N :=
  ⟨c₁.constTerm + c₂.constTerm, c₁.linCipher * c₂.linCipher, c₁.quadTerms ++ c₂.quadTerms⟩

/-- Catalano–Fiore degree-2 homomorphic multiplication of two level-1 ciphertexts:
`m₁ * m₂ = α₁ * α₂ + (α₁ * b₂ + α₂ * b₁) + b₁ * b₂`. -/
@[expose] def cfMul (c₁ c₂ : CatalanoFioreLevel1 N) : CatalanoFioreLevel2 N :=
  ⟨c₁.mask * c₂.mask, c₂.cipher ^ c₁.mask.val * c₁.cipher ^ c₂.mask.val,
    [(c₁.cipher, c₂.cipher)]⟩

private theorem forall₂_append_list {α β : Type*} {r : α → β → Prop} {l₁ l₂ : List α}
    {m₁ m₂ : List β} (h₁ : List.Forall₂ r l₁ m₁) (h₂ : List.Forall₂ r l₂ m₂) :
    List.Forall₂ r (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hp _ ih => exact List.Forall₂.cons hp ih

private theorem cf_quadSum_eq (hcop : N.Coprime N.totient)
    {ps : List ((ZMod (N ^ 2))ˣ × (ZMod (N ^ 2))ˣ)} {qs : List (ZMod N × ZMod N)}
    (h : List.Forall₂
      (fun p q ↦
        p.1 ∈ (ProbComp.eval (paillierEncrypt N q.1)).support ∧
          p.2 ∈ (ProbComp.eval (paillierEncrypt N q.2)).support)
      ps qs) :
    (ps.map fun p ↦ paillierDecrypt N N.totient p.1 * paillierDecrypt N N.totient p.2).sum =
      (qs.map fun q ↦ q.1 * q.2).sum := by
  induction h with
  | nil => rfl
  | cons hp _ ih =>
    simp only [List.map_cons, List.sum_cons, paillierDecrypt_of_mem_support hcop hp.1,
      paillierDecrypt_of_mem_support hcop hp.2, ih]

/-- Concrete Catalano–Fiore (2015) degree-2 somewhat homomorphic encryption scheme instantiated
over `CslibFrontier`'s Paillier cryptosystem (Section 2, `paper.md:37`; Section 3.2,
`paper.md:86-88`). -/
@[expose] def catalanoFioreSHE (hcop : N.Coprime N.totient) :
    Degree2SHE (ZMod N) where
  C₁ := CatalanoFioreLevel1 N
  C₂ := CatalanoFioreLevel2 N
  valid₁ := cfValid₁
  valid₂ := cfValid₂
  dec₁ := cfDec₁
  dec₂ := cfDec₂
  const₁ := cfConst₁
  add₁ := cfAdd₁
  lift := cfLift
  add₂ := cfAdd₂
  mul := cfMul
  dec₁_of_valid := by
    intro c m hc
    rw [cfDec₁, paillierDecrypt_of_mem_support hcop hc, add_sub_cancel]
  dec₂_of_valid := by
    intro c m ⟨b, qs, hb, hqs, hsum⟩
    rw [cfDec₂, paillierDecrypt_of_mem_support hcop hb, cf_quadSum_eq hcop hqs, hsum]
  valid_const₁ := by
    intro r
    rw [cfValid₁, cfConst₁, sub_self]
    exact paillier_one_mem_support
  valid_add₁ := by
    intro c₁ c₂ m₁ m₂ h₁ h₂
    rw [cfValid₁, cfAdd₁]
    have hsub : m₁ + m₂ - (c₁.mask + c₂.mask) = (m₁ - c₁.mask) + (m₂ - c₂.mask) := by ring
    rw [hsub]
    exact paillier_additive_hom_mem_support h₁ h₂
  valid_lift := by
    intro c m hc
    refine ⟨m - c.mask, [], hc, List.Forall₂.nil, ?_⟩
    simp only [cfLift, List.map_nil, List.sum_nil, add_zero, add_sub_cancel]
  valid_add₂ := by
    intro c₁ c₂ m₁ m₂ ⟨b₁, qs₁, hb₁, hqs₁, hs₁⟩ ⟨b₂, qs₂, hb₂, hqs₂, hs₂⟩
    refine ⟨b₁ + b₂, qs₁ ++ qs₂, paillier_additive_hom_mem_support hb₁ hb₂,
      forall₂_append_list hqs₁ hqs₂, ?_⟩
    simp only [cfAdd₂, List.map_append, List.sum_append]
    rw [← hs₁, ← hs₂]
    ring
  valid_mul := by
    intro c₁ c₂ m₁ m₂ h₁ h₂
    refine ⟨c₁.mask * (m₂ - c₂.mask) + c₂.mask * (m₁ - c₁.mask),
      [(m₁ - c₁.mask, m₂ - c₂.mask)], ?_, ?_, ?_⟩
    · have hp₁ : c₂.cipher ^ c₁.mask.val ∈
          (ProbComp.eval (paillierEncrypt N (c₁.mask * (m₂ - c₂.mask)))).support := by
        simpa only [ZMod.natCast_zmod_val] using paillier_pow_mem_support h₂ c₁.mask.val
      have hp₂ : c₁.cipher ^ c₂.mask.val ∈
          (ProbComp.eval (paillierEncrypt N (c₂.mask * (m₁ - c₁.mask)))).support := by
        simpa only [ZMod.natCast_zmod_val] using paillier_pow_mem_support h₁ c₂.mask.val
      exact paillier_additive_hom_mem_support hp₁ hp₂
    · exact List.Forall₂.cons ⟨h₁, h₂⟩ List.Forall₂.nil
    · simp only [cfMul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring

/-! ### Encrypted-by-Encrypted MVM and Exact `k ^ 2` Ciphertext Expansion (`paper.md:88`) -/

/-- Encrypted-by-encrypted dot product in Catalano–Fiore over Paillier: sums `cfMul (u j) (v j)`
over `j : Fin k`. -/
@[expose] def cfDotProduct {k : ℕ} (u v : Fin k → CatalanoFioreLevel1 N) :
    CatalanoFioreLevel2 N :=
  (List.finRange k).foldr (fun j acc ↦ cfAdd₂ (cfMul (u j) (v j)) acc) (cfLift (cfConst₁ 0))

/-- Encrypted-by-encrypted matrix-vector multiplication in Catalano–Fiore over Paillier. -/
@[expose] def cfMulVec {k : ℕ} (C : Matrix (Fin k) (Fin k) (CatalanoFioreLevel1 N))
    (v : Fin k → CatalanoFioreLevel1 N) : Fin k → CatalanoFioreLevel2 N :=
  fun i ↦ cfDotProduct (C i) v

private theorem cfValid₂_foldr_add {k : ℕ} (hcop : N.Coprime N.totient)
    {a b : Fin k → ZMod N} {u v : Fin k → CatalanoFioreLevel1 N}
    (hu : ∀ j, cfValid₁ (u j) (a j)) (hv : ∀ j, cfValid₁ (v j) (b j))
    (L : List (Fin k)) :
    cfValid₂
      (L.foldr (fun j acc ↦ cfAdd₂ (cfMul (u j) (v j)) acc) (cfLift (cfConst₁ 0)))
      (L.map fun j ↦ a j * b j).sum := by
  induction L with
  | nil =>
    dsimp only [List.foldr_nil, List.map_nil, List.sum_nil]
    exact (catalanoFioreSHE (N := N) hcop).valid_lift
      ((catalanoFioreSHE (N := N) hcop).valid_const₁ 0)
  | cons j js ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (catalanoFioreSHE (N := N) hcop).valid_add₂
      ((catalanoFioreSHE (N := N) hcop).valid_mul (hu j) (hv j)) ih

/-- Validity of Catalano–Fiore encrypted-by-encrypted dot product. -/
theorem cfValid₂_cfDotProduct (hcop : N.Coprime N.totient) {k : ℕ}
    {a b : Fin k → ZMod N} {u v : Fin k → CatalanoFioreLevel1 N}
    (hu : ∀ j, cfValid₁ (u j) (a j)) (hv : ∀ j, cfValid₁ (v j) (b j)) :
    cfValid₂ (cfDotProduct u v) (dotProduct a b) := by
  have hsum : ((List.finRange k).map fun j ↦ a j * b j).sum = dotProduct a b := by
    rw [dotProduct, ← Fin.sum_univ_def]
  rw [← hsum, cfDotProduct]
  exact cfValid₂_foldr_add hcop hu hv (List.finRange k)

/-- Correctness of Catalano–Fiore encrypted-by-encrypted matrix-vector multiplication: both the
`k × k` matrix `C` and the `k`-vector `v` are encrypted, yet level-2 decryption recovers `A *ᵥ x`
(Section 3.2, `paper.md:88`). -/
theorem cfDec₂_cfMulVec (hcop : N.Coprime N.totient) {k : ℕ}
    {A : Matrix (Fin k) (Fin k) (ZMod N)} {x : Fin k → ZMod N}
    {C : Matrix (Fin k) (Fin k) (CatalanoFioreLevel1 N)}
    {v : Fin k → CatalanoFioreLevel1 N}
    (hC : ∀ i j, cfValid₁ (C i j) (A i j)) (hv : ∀ j, cfValid₁ (v j) (x j)) :
    (fun i ↦ cfDec₂ (cfMulVec C v i)) = A *ᵥ x := by
  funext i
  exact (catalanoFioreSHE (N := N) hcop).dec₂_of_valid
    (cfValid₂_cfDotProduct hcop (fun j ↦ hC i j) hv)

end CatalanoFiore

section CatalanoFioreSize

variable {N : ℕ}

private theorem quadTerms_length_foldr_add {k : ℕ} (u v : Fin k → CatalanoFioreLevel1 N)
    (L : List (Fin k)) :
    (L.foldr (fun j acc ↦ cfAdd₂ (cfMul (u j) (v j)) acc)
      (cfLift (cfConst₁ 0))).quadTerms.length = L.length := by
  induction L with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldr_cons, cfAdd₂, cfMul, List.length_append, List.length_cons, List.length_nil, ih,
      List.length_cons]
    omega

/-- Each output component of `cfMulVec` carries exactly `k` quadratic ciphertext pairs. -/
theorem cfMulVec_entry_quadTerms_length {k : ℕ}
    (C : Matrix (Fin k) (Fin k) (CatalanoFioreLevel1 N))
    (v : Fin k → CatalanoFioreLevel1 N) (i : Fin k) :
    (cfMulVec C v i).quadTerms.length = k := by
  rw [cfMulVec, cfDotProduct, quadTerms_length_foldr_add, List.length_finRange]

/-- Exact `k ^ 2` quadratic ciphertext-pair expansion of Catalano–Fiore encrypted matrix-vector
multiplication (Section 3.2, `paper.md:88`: multiplying an encrypted `N × N` matrix with an
encrypted `N`-vector produces `O(N ^ 2)` ciphertext components). -/
theorem cfMulVec_totalQuadTerms_eq_sq {k : ℕ}
    (C : Matrix (Fin k) (Fin k) (CatalanoFioreLevel1 N))
    (v : Fin k → CatalanoFioreLevel1 N) :
    ∑ i : Fin k, (cfMulVec C v i).quadTerms.length = k ^ 2 := by
  simp only [cfMulVec_entry_quadTerms_length, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, sq]

end CatalanoFioreSize

end Papers.arxiv_2304_10833
