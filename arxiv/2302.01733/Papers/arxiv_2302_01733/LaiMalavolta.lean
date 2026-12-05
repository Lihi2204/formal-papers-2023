module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Cao, Hong Yen Tran, Son Hoang Dau,
   Xun Yi, Emanuele Viterbo, Chen Feng, Yu-Chih Huang, Jingge Zhu, Stanislav Kruglik, Han Mao
   Kiah, "Committed Private Information Retrieval", arXiv:2302.01733,
   https://arxiv.org/abs/2302.01733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2302_01733.PIR

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Prime.Basic

/-!
# Lai–Malavolta Linear Map Commitment (Section 3.1, Algorithm 1)

This module formalizes the prime-order bilinear group abstraction, the polynomial inner-product
identity, and Algorithm 1 (the Lai–Malavolta linear map commitment scheme) from Section 3.1
(`subsec:LMC`, `main.tex:546-600`) of Quang Cao et al., *"Committed Private Information
Retrieval"* (`arXiv:2302.01733`).

## Main definitions

* `Papers.arxiv_2302_01733.BilinearGroup`: prime-order Type-III bilinear group
  $(p, \mathbb{G}_1, \mathbb{G}_2, \mathbb{G}_T, G_1, G_2, e)$ with non-degenerate bilinear
  pairing (`main.tex:558`, `593-598`), and canonical instance `BilinearGroup.std`.
* `Papers.arxiv_2302_01733.lmPolyC` and `Papers.arxiv_2302_01733.lmPolyX`: the polynomials
  $f_{\mathbf{c}}(z) = \sum_{j=1}^n c_j z^{n+1-j}$ and $f_{\mathbf{x}}(z) = \sum_{j=1}^n x_j z^j$
  (`main.tex:548`).
* `Papers.arxiv_2302_01733.LMPublicParams`, `Papers.arxiv_2302_01733.lmSetup`,
  `Papers.arxiv_2302_01733.lmCommit`, `Papers.arxiv_2302_01733.lmWitnessGen`,
  `Papers.arxiv_2302_01733.lmVerify`, and `Papers.arxiv_2302_01733.laiMalavoltaLMC`:
  Algorithm 1 (`main.tex:551-600`).
* `Papers.arxiv_2302_01733.lmWitnessGenLiteral`: the literal exponent formula from
  `main.tex:573` ($n + 1 + j - j'$ instead of $n + 1 + j' - j$).

## Main results

* `Papers.arxiv_2302_01733.coeff_mul_lmPolyC_lmPolyX`: the coefficient of $z^{n+1}$ in
  $f_{\mathbf{c}}(z) f_{\mathbf{x}}(z)$ equals $\mathbf{c} \cdot \mathbf{x}$ (`main.tex:548`).
* `Papers.arxiv_2302_01733.laiMalavoltaLMC_isCorrect`: unconditional correctness of the
  repaired Lai–Malavolta LMC over any prime-order bilinear group.
* `Papers.arxiv_2302_01733.laiMalavolta_literal_witnessGen_not_correct`: compiling
  counterexample showing that the literal witness exponent $n + 1 + j - j'$ in `main.tex:573`
  fails Algorithm 1 verification at $p = 7, n = 2, \alpha = 2, \mathbf{x} = (1, 0),
  \mathbf{c} = (0, 1)$.
* `Papers.arxiv_2302_01733.lmVerify_iff_exponent`: exact exponent-level equivalence for
  Algorithm 1 verification.
* `Papers.arxiv_2302_01733.lm_two_openings_to_functionBinding` and
  `Papers.arxiv_2302_01733.lm_committed_forgery_to_functionBinding`: algebraic reductions from
  conflicting openings or committed-vector forgeries to Definition 10 (`def:binding`).
-/

public section

namespace Papers.arxiv_2302_01733

open Polynomial
open Cslib.Probability

/-! ### Prime-Order Bilinear Groups (`main.tex:593-598`) -/

/-- A prime-order bilinear group $(p, \mathbb{G}_1, \mathbb{G}_2, \mathbb{G}_T, G_1, G_2, e)$
as specified in Section 3.1 (`main.tex:558`, `593-598`). -/
structure BilinearGroup (p : ℕ) where
  /-- Primality of the group order `p`. -/
  prime : p.Prime
  /-- First source group $\mathbb{G}_1$. -/
  G₁ : Type*
  /-- Second source group $\mathbb{G}_2$. -/
  G₂ : Type*
  /-- Target group $\mathbb{G}_T$. -/
  G_T : Type*
  /-- Group structure on $\mathbb{G}_1$. -/
  instG₁ : CommGroup G₁
  /-- Group structure on $\mathbb{G}_2$. -/
  instG₂ : CommGroup G₂
  /-- Group structure on $\mathbb{G}_T$. -/
  instGT : CommGroup G_T
  /-- Decidable equality on $\mathbb{G}_T$ (used by verification). -/
  instDecEqGT : DecidableEq G_T
  /-- Every element of $\mathbb{G}_1$ has order dividing $p$. -/
  pow_p_G₁ : ∀ a : G₁, a ^ p = 1
  /-- Every element of $\mathbb{G}_2$ has order dividing $p$. -/
  pow_p_G₂ : ∀ b : G₂, b ^ p = 1
  /-- Every element of $\mathbb{G}_T$ has order dividing $p$. -/
  pow_p_GT : ∀ t : G_T, t ^ p = 1
  /-- Generator $G_1$ of $\mathbb{G}_1$. -/
  g₁ : G₁
  /-- Generator $G_2$ of $\mathbb{G}_2$. -/
  g₂ : G₂
  /-- Every element of $\mathbb{G}_1$ is a power of $G_1$. -/
  g₁_generates : ∀ a : G₁, ∃ k : ZMod p, g₁ ^ k.val = a
  /-- Every element of $\mathbb{G}_2$ is a power of $G_2$. -/
  g₂_generates : ∀ b : G₂, ∃ k : ZMod p, g₂ ^ k.val = b
  /-- Bilinear pairing $e : \mathbb{G}_1 \times \mathbb{G}_2 \to \mathbb{G}_T$. -/
  pairing : G₁ → G₂ → G_T
  /-- Multiplicativity of `pairing` in the first argument. -/
  pairing_mul_left : ∀ a₁ a₂ b, pairing (a₁ * a₂) b = pairing a₁ b * pairing a₂ b
  /-- Multiplicativity of `pairing` in the second argument. -/
  pairing_mul_right : ∀ a b₁ b₂, pairing a (b₁ * b₂) = pairing a b₁ * pairing a b₂
  /-- Non-degeneracy: $e(G_1, G_2) \ne 1_{\mathbb{G}_T}$. -/
  pairing_ne_one : pairing g₁ g₂ ≠ 1

attribute [scoped instance] BilinearGroup.instG₁ BilinearGroup.instG₂ BilinearGroup.instGT
  BilinearGroup.instDecEqGT

namespace BilinearGroup

/-- Auxiliary power law for a `p`-torsion element of a commutative group. -/
private theorem pow_mod_eq {G : Type*} [CommGroup G] {p : ℕ} {a : G} (hp : a ^ p = 1) (k : ℕ) :
    a ^ (k % p) = a ^ k := by
  have hdiv := Nat.div_add_mod k p
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hp, one_pow, one_mul]

/-- Power in a `p`-torsion group by an exponent in `ZMod p`. -/
@[expose] def powZMod {G : Type*} [CommGroup G] {p : ℕ} (a : G) (x : ZMod p) : G :=
  a ^ x.val

/-- Raising any group element to the `0` exponent in `ZMod p` gives `1`. -/
theorem powZMod_zero {G : Type*} [CommGroup G] {p : ℕ} (a : G) :
    powZMod a (0 : ZMod p) = 1 := by
  simp [powZMod]

/-- Raising any group element to `1 : ZMod p` (for `1 < p`) leaves it unchanged. -/
theorem powZMod_one {G : Type*} [CommGroup G] {p : ℕ} (hp : 1 < p) (a : G) :
    powZMod a (1 : ZMod p) = a := by
  have : Fact (1 < p) := ⟨hp⟩
  simp [powZMod, ZMod.val_one]

/-- Exponent addition law in a `p`-torsion group. -/
theorem powZMod_add {G : Type*} [CommGroup G] {p : ℕ} [NeZero p]
    {a : G} (hp : a ^ p = 1) (x y : ZMod p) :
    powZMod a (x + y) = powZMod a x * powZMod a y := by
  simp only [powZMod, ZMod.val_add, pow_mod_eq hp, pow_add]

/-- Exponent multiplication law in a `p`-torsion group. -/
theorem powZMod_mul {G : Type*} [CommGroup G] {p : ℕ}
    {a : G} (hp : a ^ p = 1) (x y : ZMod p) :
    powZMod (powZMod a x) y = powZMod a (x * y) := by
  simp only [powZMod, ZMod.val_mul, pow_mod_eq hp, ← pow_mul]

/-- Exponent negation law in a `p`-torsion group. -/
theorem powZMod_neg {G : Type*} [CommGroup G] {p : ℕ} [NeZero p]
    {a : G} (hp : a ^ p = 1) (x : ZMod p) :
    powZMod a (-x) = (powZMod a x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← powZMod_add hp, neg_add_cancel, powZMod_zero]

/-- Finite product of `ZMod p`-powers collapses to a single power by the sum of exponents. -/
theorem powZMod_finset_sum {G ι : Type*} [CommGroup G] {p : ℕ} [NeZero p]
    {a : G} (hp : a ^ p = 1) (s : Finset ι) (f : ι → ZMod p) :
    ∏ i ∈ s, powZMod a (f i) = powZMod a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [powZMod_zero]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, powZMod_add hp, ih]

/-- For prime `p`, exponentiation of any non-identity `p`-torsion element is injective on
`ZMod p`. -/
theorem powZMod_injective {G : Type*} [CommGroup G] {p : ℕ} (hp_prime : p.Prime)
    {a : G} (hp : a ^ p = 1) (ha : a ≠ 1) :
    Function.Injective (powZMod (p := p) a) := by
  have : Fact p.Prime := ⟨hp_prime⟩
  intro x y hxy
  by_contra hne
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
  have h1 : powZMod a (x - y) = 1 := by
    rw [sub_eq_add_neg, powZMod_add hp, powZMod_neg hp, hxy, mul_inv_cancel]
  have h2 : a = 1 := by
    calc a = powZMod a 1 := (powZMod_one hp_prime.one_lt a).symm
      _ = powZMod a ((x - y) * (x - y)⁻¹) := by rw [mul_inv_cancel₀ hd]
      _ = powZMod (powZMod a (x - y)) (x - y)⁻¹ := (powZMod_mul hp _ _).symm
      _ = powZMod (1 : G) (x - y)⁻¹ := by rw [h1]
      _ = 1 := by simp [powZMod]
  exact ha h2

/-- Pairing with identity in the first argument yields `1`. -/
theorem pairing_one_left {p : ℕ} (bg : BilinearGroup p) (b : bg.G₂) :
    bg.pairing 1 b = 1 := by
  have h := bg.pairing_mul_left 1 1 b
  rw [one_mul] at h
  simpa using congrArg (· * (bg.pairing 1 b)⁻¹) h.symm

/-- Pairing with identity in the second argument yields `1`. -/
theorem pairing_one_right {p : ℕ} (bg : BilinearGroup p) (a : bg.G₁) :
    bg.pairing a 1 = 1 := by
  have h := bg.pairing_mul_right a 1 1
  rw [one_mul] at h
  simpa using congrArg (· * (bg.pairing a 1)⁻¹) h.symm

/-- Natural-number power linearity in the first argument of a pairing. -/
theorem pairing_pow_left {p : ℕ} (bg : BilinearGroup p) (a : bg.G₁) (b : bg.G₂) (k : ℕ) :
    bg.pairing (a ^ k) b = bg.pairing a b ^ k := by
  induction k with
  | zero => simp [pairing_one_left]
  | succ k ih => rw [pow_succ, bg.pairing_mul_left, ih, pow_succ]

/-- Natural-number power linearity in the second argument of a pairing. -/
theorem pairing_pow_right {p : ℕ} (bg : BilinearGroup p) (a : bg.G₁) (b : bg.G₂) (k : ℕ) :
    bg.pairing a (b ^ k) = bg.pairing a b ^ k := by
  induction k with
  | zero => simp [pairing_one_right]
  | succ k ih => rw [pow_succ, bg.pairing_mul_right, ih, pow_succ]

/-- Pairing respects inversion in the second argument. -/
theorem pairing_inv_right {p : ℕ} (bg : BilinearGroup p) (a : bg.G₁) (b : bg.G₂) :
    bg.pairing a b⁻¹ = (bg.pairing a b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← bg.pairing_mul_right, inv_mul_cancel, bg.pairing_one_right]

/-- Bilinearity of `pairing` on `ZMod p`-powers: $e(A^x, B^y) = e(A, B)^{xy}$
(`main.tex:597`). -/
theorem pairing_powZMod {p : ℕ} (bg : BilinearGroup p) (a : bg.G₁) (b : bg.G₂)
    (x y : ZMod p) :
    bg.pairing (powZMod a x) (powZMod b y) = powZMod (bg.pairing a b) (x * y) := by
  have : NeZero p := ⟨bg.prime.ne_zero⟩
  calc bg.pairing (powZMod a x) (powZMod b y)
      = bg.pairing a (powZMod b y) ^ x.val := bg.pairing_pow_left a (powZMod b y) x.val
    _ = (bg.pairing a b ^ y.val) ^ x.val := by rw [powZMod, bg.pairing_pow_right]
    _ = powZMod (powZMod (bg.pairing a b) y) x := rfl
    _ = powZMod (bg.pairing a b) (y * x) := powZMod_mul (bg.pow_p_GT _) y x
    _ = powZMod (bg.pairing a b) (x * y) := by rw [mul_comm]

/-- Pairing distributes over finite products in the second argument. -/
theorem pairing_prod_right {p : ℕ} {ι : Type*} (bg : BilinearGroup p)
    (a : bg.G₁) (s : Finset ι) (f : ι → bg.G₂) :
    bg.pairing a (∏ i ∈ s, f i) = ∏ i ∈ s, bg.pairing a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairing_one_right]
  | insert i s hi ih => rw [Finset.prod_insert hi, bg.pairing_mul_right, ih, Finset.prod_insert hi]

/-- Canonical non-degenerate prime-order bilinear group on `Multiplicative (ZMod p)` for any
prime `p`. -/
@[expose] def std (p : ℕ) (hp : p.Prime) : BilinearGroup p where
  prime := hp
  G₁ := Multiplicative (ZMod p)
  G₂ := Multiplicative (ZMod p)
  G_T := Multiplicative (ZMod p)
  instG₁ := inferInstance
  instG₂ := inferInstance
  instGT := inferInstance
  instDecEqGT := inferInstance
  pow_p_G₁ a := by
    have : NeZero p := ⟨hp.ne_zero⟩
    change Multiplicative.ofAdd (p • Multiplicative.toAdd a) = Multiplicative.ofAdd 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  pow_p_G₂ b := by
    have : NeZero p := ⟨hp.ne_zero⟩
    change Multiplicative.ofAdd (p • Multiplicative.toAdd b) = Multiplicative.ofAdd 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  pow_p_GT t := by
    have : NeZero p := ⟨hp.ne_zero⟩
    change Multiplicative.ofAdd (p • Multiplicative.toAdd t) = Multiplicative.ofAdd 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  g₁ := Multiplicative.ofAdd (1 : ZMod p)
  g₂ := Multiplicative.ofAdd (1 : ZMod p)
  g₁_generates a := by
    have : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨Multiplicative.toAdd a, ?_⟩
    change Multiplicative.ofAdd ((Multiplicative.toAdd a).val • (1 : ZMod p)) = a
    simp
  g₂_generates b := by
    have : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨Multiplicative.toAdd b, ?_⟩
    change Multiplicative.ofAdd ((Multiplicative.toAdd b).val • (1 : ZMod p)) = b
    simp
  pairing a b := Multiplicative.ofAdd (Multiplicative.toAdd a * Multiplicative.toAdd b)
  pairing_mul_left a₁ a₂ b := by
    change Multiplicative.ofAdd ((Multiplicative.toAdd a₁ + Multiplicative.toAdd a₂) *
      Multiplicative.toAdd b) =
      Multiplicative.ofAdd (Multiplicative.toAdd a₁ * Multiplicative.toAdd b +
        Multiplicative.toAdd a₂ * Multiplicative.toAdd b)
    rw [add_mul]
  pairing_mul_right a b₁ b₂ := by
    change Multiplicative.ofAdd (Multiplicative.toAdd a *
      (Multiplicative.toAdd b₁ + Multiplicative.toAdd b₂)) =
      Multiplicative.ofAdd (Multiplicative.toAdd a * Multiplicative.toAdd b₁ +
        Multiplicative.toAdd a * Multiplicative.toAdd b₂)
    rw [mul_add]
  pairing_ne_one := by
    have : Fact p.Prime := ⟨hp⟩
    change Multiplicative.ofAdd ((1 : ZMod p) * 1) ≠ Multiplicative.ofAdd 0
    rw [mul_one]
    intro h
    exact one_ne_zero (Multiplicative.ofAdd.injective h)

end BilinearGroup

/-! ### Polynomial Inner-Product Identity (`main.tex:548`) -/

/-- The polynomial $f_{\mathbf{c}}(z) = \sum_{j=1}^n c_j z^{n+1-j}$ (0-indexed over `Fin n`:
$\sum_{j=0}^{n-1} c_j z^{n - j}$) (`main.tex:548`). -/
noncomputable def lmPolyC {R : Type*} [CommSemiring R] {n : ℕ} (c : Fin n → R) : R[X] :=
  ∑ j : Fin n, C (c j) * X ^ (n - j.val)

/-- The polynomial $f_{\mathbf{x}}(z) = \sum_{j=1}^n x_j z^j$ (0-indexed over `Fin n`:
$\sum_{j=0}^{n-1} x_j z^{j + 1}$) (`main.tex:548`). -/
noncomputable def lmPolyX {R : Type*} [CommSemiring R] {n : ℕ} (x : Fin n → R) : R[X] :=
  ∑ j : Fin n, C (x j) * X ^ (j.val + 1)

/-- Degree bound for `lmPolyC`: `natDegree ≤ n`. -/
theorem natDegree_lmPolyC_le {R : Type*} [CommSemiring R] {n : ℕ} (c : Fin n → R) :
    (lmPolyC c).natDegree ≤ n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le (c j) (n - j.val)).trans (Nat.sub_le n j.val)

/-- Degree bound for `lmPolyX`: `natDegree ≤ n`. -/
theorem natDegree_lmPolyX_le {R : Type*} [CommSemiring R] {n : ℕ} (x : Fin n → R) :
    (lmPolyX x).natDegree ≤ n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le (x j) (j.val + 1)).trans (Nat.succ_le_of_lt j.isLt)

/-- Exact expansion of $f_{\mathbf{c}}(z) \cdot f_{\mathbf{x}}(z)$ into its $z^{n+1}$ inner-product
term and off-diagonal cross terms (`main.tex:548`). -/
theorem lmPolyC_mul_lmPolyX_eq {R : Type*} [CommSemiring R] {n : ℕ}
    (c x : Fin n → R) :
    lmPolyC c * lmPolyX x =
      C (∑ j : Fin n, c j * x j) * X ^ (n + 1) +
      ∑ j : Fin n, ∑ j' ∈ Finset.univ.erase j,
        C (c j * x j') * X ^ (n + 1 + j'.val - j.val) := by
  unfold lmPolyC lmPolyX
  rw [Finset.sum_mul]
  have hterm (j : Fin n) :
      C (c j) * X ^ (n - j.val) * (∑ j' : Fin n, C (x j') * X ^ (j'.val + 1)) =
        C (c j * x j) * X ^ (n + 1) +
        ∑ j' ∈ Finset.univ.erase j, C (c j * x j') * X ^ (n + 1 + j'.val - j.val) := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    · have hexp : n - j.val + (j.val + 1) = n + 1 := by omega
      rw [mul_mul_mul_comm, ← pow_add, hexp, ← map_mul]
    · refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hexp : n - j.val + (j'.val + 1) = n + 1 + j'.val - j.val := by omega
      rw [mul_mul_mul_comm, ← pow_add, hexp, ← map_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum]

/-- **Polynomial inner-product identity** (`main.tex:548`): the coefficient of $z^{n+1}$ in
$f_{\mathbf{c}}(z) f_{\mathbf{x}}(z)$ equals $\sum_{j=1}^n c_j x_j$. -/
theorem coeff_mul_lmPolyC_lmPolyX {R : Type*} [CommSemiring R] {n : ℕ}
    (c x : Fin n → R) :
    (lmPolyC c * lmPolyX x).coeff (n + 1) = ∑ j : Fin n, c j * x j := by
  rw [lmPolyC_mul_lmPolyX_eq, coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl]
  have hzero :
      (∑ j : Fin n, ∑ j' ∈ Finset.univ.erase j,
        C (c j * x j') * X ^ (n + 1 + j'.val - j.val)).coeff (n + 1) = 0 := by
    simp only [Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun j' hj' ↦ ?_
    have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
    have hne_exp : n + 1 ≠ n + 1 + j'.val - j.val := by
      have : j'.val ≠ j.val := fun h ↦ hne (Fin.ext h)
      omega
    exact ite_eq_right hne_exp
  rw [hzero, add_zero]

/-- For any polynomial `P` of degree at most `n`, the coefficient of $X^{n+1}$ in
`P * lmPolyC c` equals the inner product of `c` with the degree-$1\dots n$ coefficients of `P`
(the constant term `P.coeff 0` contributes only to degrees $\le n$). -/
theorem coeff_mul_lmPolyC_of_natDegree_le {R : Type*} [CommSemiring R] {n : ℕ}
    {P : R[X]} (_hP : P.natDegree ≤ n) (c : Fin n → R) :
    (P * lmPolyC c).coeff (n + 1) = ∑ j : Fin n, c j * P.coeff (j.val + 1) := by
  unfold lmPolyC
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, mul_comm P (C (c j)), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  have hle : n - j.val ≤ n + 1 := by omega
  have hsub : n + 1 - (n - j.val) = j.val + 1 := by omega
  rw [ite_eq_left hle, hsub]

/-- Evaluation of `lmPolyC` at `α`. -/
theorem eval_lmPolyC {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) (α : R) :
    (lmPolyC c).eval α = ∑ j : Fin n, c j * α ^ (n - j.val) := by
  simp [lmPolyC, Polynomial.eval_finsetSum]

/-- Evaluation of `lmPolyX` at `α`. -/
theorem eval_lmPolyX {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (α : R) :
    (lmPolyX x).eval α = ∑ j : Fin n, x j * α ^ (j.val + 1) := by
  simp [lmPolyX, Polynomial.eval_finsetSum]

/-! ### Algorithm 1: Lai–Malavolta Linear Map Commitment (`main.tex:551-600`) -/

/-- Public parameters of the Lai–Malavolta LMC (`main.tex:560`):
$\{G_1^{\alpha^j}\}_{j \in [n]}$ and $\{G_2^{\alpha^j}\}_{j \in [2n] \setminus \{n+1\}}$. -/
structure LMPublicParams {p : ℕ} (bg : BilinearGroup p) (n : ℕ) where
  /-- Powers $G_1^{\alpha^{j+1}}$ for `j : Fin n`. -/
  g1Pow : Fin n → bg.G₁
  /-- Powers $G_2^{\alpha^{k+1}}$ for `k : Fin (2 * n)` with `k + 1 ≠ n + 1`. -/
  g2Pow : (k : Fin (2 * n)) → k.val + 1 ≠ n + 1 → bg.G₂

/-- Deterministic setup of Algorithm 1 given secret trapdoor `α : ZMod p` (`main.tex:559-560`). -/
@[expose] def lmSetupDet {p : ℕ} (bg : BilinearGroup p) (n : ℕ) (α : ZMod p) :
    LMPublicParams bg n where
  g1Pow j := BilinearGroup.powZMod bg.g₁ (α ^ (j.val + 1))
  g2Pow k _ := BilinearGroup.powZMod bg.g₂ (α ^ (k.val + 1))

/-- Randomized `Setup` of Algorithm 1 sampling $\alpha \leftarrow \mathbb{Z}_p$ uniformly
(`main.tex:553-561`). -/
noncomputable def lmSetup {p : ℕ} (bg : BilinearGroup p) (n : ℕ) :
    PMF (LMPublicParams bg n) :=
  let _ : NeZero p := ⟨bg.prime.ne_zero⟩
  (PMF.uniformOfFintype (ZMod p)).map (lmSetupDet bg n)

/-- Every trapdoor `α : ZMod p` produces public parameters in the support of `lmSetup`. -/
theorem lmSetupDet_mem_lmSetup_support {p : ℕ} (bg : BilinearGroup p) (n : ℕ) (α : ZMod p) :
    lmSetupDet bg n α ∈ (lmSetup bg n).support := by
  have : NeZero p := ⟨bg.prime.ne_zero⟩
  simp only [lmSetup, _root_.PMF.mem_support_map_iff]
  exact ⟨α, PMF.mem_support_uniformOfFintype α, rfl⟩

/-- `CommitmentGen` of Algorithm 1 (`main.tex:563-567`):
$C = \prod_{j \in [n]} (G_1^{\alpha^j})^{x_j}$. -/
@[expose] def lmCommit {p : ℕ} (bg : BilinearGroup p) {n : ℕ}
    (pp : LMPublicParams bg n) (x : Fin n → ZMod p) : bg.G₁ :=
  ∏ j : Fin n, BilinearGroup.powZMod (pp.g1Pow j) (x j)

/-- Exponent-form characterization of `lmCommit` under `lmSetupDet`. -/
theorem lmCommit_lmSetupDet {p : ℕ} (bg : BilinearGroup p) {n : ℕ}
    (α : ZMod p) (x : Fin n → ZMod p) :
    lmCommit bg (lmSetupDet bg n α) x =
      BilinearGroup.powZMod bg.g₁ ((lmPolyX x).eval α) := by
  have : NeZero p := ⟨bg.prime.ne_zero⟩
  unfold lmCommit lmSetupDet
  simp only [BilinearGroup.powZMod_mul (bg.pow_p_G₁ _),
    BilinearGroup.powZMod_finset_sum (bg.pow_p_G₁ _), eval_lmPolyX]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Repaired `WitnessGen` of Algorithm 1 (`main.tex:569-574` with exponent $n + 1 + j' - j$,
matching $f_{\mathbf{c}}(z) f_{\mathbf{x}}(z)$):
$w = \prod_{j \in [n]} \prod_{j' \in [n] \setminus \{j\}}
(G_2^{\alpha^{n+1+j'-j}})^{c_j x_{j'}}$. -/
@[expose] def lmWitnessGen {p : ℕ} (bg : BilinearGroup p) {n : ℕ}
    (pp : LMPublicParams bg n) (x c : Fin n → ZMod p) : bg.G₂ :=
  ∏ j : Fin n, ∏ j' ∈ (Finset.univ.erase j).attach,
    BilinearGroup.powZMod
      (pp.g2Pow ⟨n + j'.1.val - j.val, by have := j.isLt; have := j'.1.isLt; omega⟩
        (by
          dsimp only
          have hne : j'.1 ≠ j := (Finset.mem_erase.mp j'.2).1
          have hval : j'.1.val ≠ j.val := fun h ↦ hne (Fin.ext h)
          have := j.isLt; have := j'.1.isLt; omega))
      (c j * x j'.1)

/-- Literal `WitnessGen` as written in `main.tex:573`, with transposed exponent $n + 1 + j - j'$:
$w = \prod_{j \in [n]} \prod_{j' \in [n] \setminus \{j\}}
(G_2^{\alpha^{n+1+j-j'}})^{c_j x_{j'}}$.

See `laiMalavolta_literal_witnessGen_not_correct` for a counterexample demonstrating that this
transposed exponent fails Algorithm 1 verification. -/
@[expose] def lmWitnessGenLiteral {p : ℕ} (bg : BilinearGroup p) {n : ℕ}
    (pp : LMPublicParams bg n) (x c : Fin n → ZMod p) : bg.G₂ :=
  ∏ j : Fin n, ∏ j' ∈ (Finset.univ.erase j).attach,
    BilinearGroup.powZMod
      (pp.g2Pow ⟨n + j.val - j'.1.val, by have := j.isLt; have := j'.1.isLt; omega⟩
        (by
          dsimp only
          have hne : j'.1 ≠ j := (Finset.mem_erase.mp j'.2).1
          have hval : j'.1.val ≠ j.val := fun h ↦ hne (Fin.ext h)
          have := j.isLt; have := j'.1.isLt; omega))
      (c j * x j'.1)

/-- `Verify` of Algorithm 1 (`main.tex:576-585`): checks the pairing identity
$e(C, \prod_{j=1}^n (G_2^{\alpha^{n+1-j}})^{c_j}) =
e((G_1^{\alpha})^y, G_2^{\alpha^n}) \cdot e(G_1, w)$. -/
@[expose] def lmVerify {p : ℕ} (bg : BilinearGroup p) {n : ℕ} (hn : 1 ≤ n)
    (pp : LMPublicParams bg n) (com : bg.G₁) (c : Fin n → ZMod p)
    (y : ZMod p) (w : bg.G₂) : Bool :=
  let g2c : bg.G₂ :=
    ∏ j : Fin n, BilinearGroup.powZMod
      (pp.g2Pow ⟨n - 1 - j.val, by have := j.isLt; omega⟩
        (by dsimp only; have := j.isLt; omega))
      (c j)
  let g1a : bg.G₁ := pp.g1Pow ⟨0, hn⟩
  let g2an : bg.G₂ := pp.g2Pow ⟨n - 1, by omega⟩ (by dsimp only; omega)
  decide (bg.pairing com g2c =
    bg.pairing (BilinearGroup.powZMod g1a y) g2an * bg.pairing bg.g₁ w)

/-- Exponent-form characterization of `lmWitnessGen` under `lmSetupDet`. -/
theorem lmWitnessGen_lmSetupDet {p : ℕ} (bg : BilinearGroup p) {n : ℕ}
    (α : ZMod p) (x c : Fin n → ZMod p) :
    lmWitnessGen bg (lmSetupDet bg n α) x c =
      BilinearGroup.powZMod bg.g₂
        (∑ j : Fin n, ∑ j' ∈ Finset.univ.erase j,
          (c j * x j') * α ^ (n + 1 + j'.val - j.val)) := by
  have : NeZero p := ⟨bg.prime.ne_zero⟩
  unfold lmWitnessGen lmSetupDet
  simp only [BilinearGroup.powZMod_mul (bg.pow_p_G₂ _),
    BilinearGroup.powZMod_finset_sum (bg.pow_p_G₂ _)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_attach (Finset.univ.erase j)
    (fun j' ↦ α ^ (n + j'.val - j.val + 1) * (c j * x j'))]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  have hexp : n + j'.val - j.val + 1 = n + 1 + j'.val - j.val := by
    have := j.isLt; omega
  rw [hexp, mul_comm]

/-- Exact exponent-level equivalence for `lmVerify` under `lmSetupDet`:
given $C = G_1^u$ and $w = G_2^v$, verification accepts if and only if
$u \cdot f_{\mathbf{c}}(\alpha) = y \cdot \alpha^{n+1} + v$ in $\mathbb{Z}_p$. -/
theorem lmVerify_iff_exponent {p : ℕ} (bg : BilinearGroup p) {n : ℕ} (hn : 1 ≤ n)
    (α u v y : ZMod p) (c : Fin n → ZMod p) :
    lmVerify bg hn (lmSetupDet bg n α)
      (BilinearGroup.powZMod bg.g₁ u) c y (BilinearGroup.powZMod bg.g₂ v) = true ↔
      u * (lmPolyC c).eval α = y * α ^ (n + 1) + v := by
  have : NeZero p := ⟨bg.prime.ne_zero⟩
  unfold lmVerify lmSetupDet
  simp only [decide_eq_true_eq, BilinearGroup.powZMod_mul (bg.pow_p_G₂ _),
    BilinearGroup.powZMod_finset_sum (bg.pow_p_G₂ _),
    BilinearGroup.powZMod_mul (bg.pow_p_G₁ _)]
  have hg2c :
      (∑ j : Fin n, α ^ (n - 1 - j.val + 1) * c j) = (lmPolyC c).eval α := by
    rw [eval_lmPolyC]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : n - 1 - j.val + 1 = n - j.val := by have := j.isLt; omega
    rw [hexp, mul_comm]
  have h1 : (0 : ℕ) + 1 = 1 := rfl
  have hn1 : n - 1 + 1 = n := by omega
  rw [hg2c, h1, hn1, pow_one, bg.pairing_powZMod, bg.pairing_powZMod]
  have hr2 : bg.pairing bg.g₁ (BilinearGroup.powZMod bg.g₂ v) =
      BilinearGroup.powZMod (bg.pairing bg.g₁ bg.g₂) v := by
    have h1g : bg.g₁ = BilinearGroup.powZMod bg.g₁ (1 : ZMod p) :=
      (BilinearGroup.powZMod_one bg.prime.one_lt bg.g₁).symm
    conv_lhs => rw [h1g]
    rw [bg.pairing_powZMod, one_mul]
  rw [hr2, ← BilinearGroup.powZMod_add (bg.pow_p_GT _)]
  rw [(BilinearGroup.powZMod_injective bg.prime (bg.pow_p_GT _) bg.pairing_ne_one).eq_iff]
  have hexp_rhs : α * y * α ^ n = y * α ^ (n + 1) := by
    rw [pow_succ']
    ring
  rw [hexp_rhs]

/-- The Lai–Malavolta LMC scheme packaged as an `LMCScheme` over `ZMod p` (Algorithm 1,
`main.tex:551-600`). -/
@[expose] noncomputable def laiMalavoltaLMC {p : ℕ} (bg : BilinearGroup p) (n : ℕ) (hn : 1 ≤ n) :
    LMCScheme (ZMod p) n (LMPublicParams bg n) bg.G₁ bg.G₂ where
  setup := lmSetup bg n
  commitmentGen pp x := lmCommit bg pp x
  witnessGen pp x c _ := lmWitnessGen bg pp x c
  verify pp com c y w := lmVerify bg hn pp com c y w

/-- Verification projection for `laiMalavoltaLMC`. -/
theorem laiMalavoltaLMC_verify {p : ℕ} (bg : BilinearGroup p) (n : ℕ) (hn : 1 ≤ n)
    (pp : LMPublicParams bg n) (com : bg.G₁) (c : Fin n → ZMod p) (y : ZMod p) (w : bg.G₂) :
    (laiMalavoltaLMC bg n hn).verify pp com c y w = lmVerify bg hn pp com c y w := rfl

/-- **Correctness of Algorithm 1 (Lai–Malavolta LMC)**: over any prime-order bilinear group `bg`
and dimension `n ≥ 1`, honest commitments and repaired witnesses always verify. -/
theorem laiMalavoltaLMC_isCorrect {p : ℕ} (bg : BilinearGroup p) (n : ℕ) (hn : 1 ≤ n) :
    (laiMalavoltaLMC bg n hn).IsCorrect := by
  intro pp hpp x c
  simp only [laiMalavoltaLMC, lmSetup, _root_.PMF.mem_support_map_iff] at hpp
  obtain ⟨α, _, rfl⟩ := hpp
  dsimp only [laiMalavoltaLMC]
  rw [lmCommit_lmSetupDet, lmWitnessGen_lmSetupDet, lmVerify_iff_exponent]
  have hpoly := congrArg (eval α) (lmPolyC_mul_lmPolyX_eq c x)
  simp only [eval_mul, eval_add, eval_C, eval_pow, eval_X, Polynomial.eval_finsetSum] at hpoly
  rw [mul_comm]
  exact hpoly

/-- **Source-note counterexample (`main.tex:573`)**: the literal `WitnessGen` formula in
Algorithm 1 (`main.tex:573`) uses exponent $n + 1 + j - j'$ instead of $n + 1 + j' - j$.
On the canonical bilinear group of order $p = 7$ with $n = 2$, $\alpha = 2$,
$\mathbf{x} = (1, 0)$, and $\mathbf{c} = (0, 1)$ (so $\mathbf{c} \cdot \mathbf{x} = 0$),
the literal formula yields $e(G_1, G_2)^2 \ne e(G_1, G_2)^4$ and fails verification. -/
theorem laiMalavolta_literal_witnessGen_not_correct :
    let bg := BilinearGroup.std 7 (by decide)
    let pp := lmSetupDet bg 2 (2 : ZMod 7)
    let x : Fin 2 → ZMod 7 := ![1, 0]
    let c : Fin 2 → ZMod 7 := ![0, 1]
    lmVerify bg (by omega) pp (lmCommit bg pp x) c (∑ j : Fin 2, c j * x j)
      (lmWitnessGenLiteral bg pp x c) = false := by
  decide

/-! ### Algebraic Reductions to Function Binding (`def:binding`) -/

/-- Any two distinct openings `(y₁, w₁)` and `(y₂, w₂)` verifying against the same commitment
`com` and coefficient vector `c` in Lai–Malavolta LMC produce a function-binding forgery for
`(1, 0, y₂ - y₁, w₂ * w₁⁻¹)` satisfying Definition 10 (`def:binding`). -/
theorem lm_two_openings_to_functionBinding {p : ℕ} (bg : BilinearGroup p) {n : ℕ} (hn : 1 ≤ n)
    (pp : LMPublicParams bg n) (com : bg.G₁) (c : Fin n → ZMod p)
    {y₁ y₂ : ZMod p} {w₁ w₂ : bg.G₂}
    (hv₁ : lmVerify bg hn pp com c y₁ w₁ = true)
    (hv₂ : lmVerify bg hn pp com c y₂ w₂ = true)
    (hne : y₁ ≠ y₂) :
    (laiMalavoltaLMC bg n hn).FunctionBindingWin pp 1 0 (y₂ - y₁) (w₂ * w₁⁻¹) := by
  have : Fact p.Prime := ⟨bg.prime⟩
  refine ⟨?_, ?_⟩
  · dsimp only [laiMalavoltaLMC]
    unfold lmVerify at hv₁ hv₂ ⊢
    simp only [decide_eq_true_eq] at hv₁ hv₂ ⊢
    rw [bg.pairing_one_left]
    have heq :
        bg.pairing (BilinearGroup.powZMod (pp.g1Pow ⟨0, hn⟩) y₂)
            (pp.g2Pow ⟨n - 1, by omega⟩ (by dsimp only; omega)) * bg.pairing bg.g₁ w₂ =
        bg.pairing (BilinearGroup.powZMod (pp.g1Pow ⟨0, hn⟩) y₁)
            (pp.g2Pow ⟨n - 1, by omega⟩ (by dsimp only; omega)) * bg.pairing bg.g₁ w₁ :=
      hv₂.symm.trans hv₁
    have hsub :
        BilinearGroup.powZMod (pp.g1Pow ⟨0, hn⟩) (y₂ - y₁) =
          BilinearGroup.powZMod (pp.g1Pow ⟨0, hn⟩) y₂ *
            (BilinearGroup.powZMod (pp.g1Pow ⟨0, hn⟩) y₁)⁻¹ := by
      rw [sub_eq_add_neg, BilinearGroup.powZMod_add (bg.pow_p_G₁ _),
        BilinearGroup.powZMod_neg (bg.pow_p_G₁ _)]
    have hinv_left : ∀ a : bg.G₁, ∀ b : bg.G₂, bg.pairing a⁻¹ b = (bg.pairing a b)⁻¹ := by
      intro a b
      apply eq_inv_of_mul_eq_one_left
      rw [← bg.pairing_mul_left, inv_mul_cancel, bg.pairing_one_left]
    rw [hsub, bg.pairing_mul_left, hinv_left, bg.pairing_mul_right, bg.pairing_inv_right]
    symm
    calc bg.pairing (BilinearGroup.powZMod (pp.g1Pow ⟨0, hn⟩) y₂)
            (pp.g2Pow ⟨n - 1, by omega⟩ (by dsimp only; omega)) *
          (bg.pairing (BilinearGroup.powZMod (pp.g1Pow ⟨0, hn⟩) y₁)
            (pp.g2Pow ⟨n - 1, by omega⟩ (by dsimp only; omega)))⁻¹ *
          (bg.pairing bg.g₁ w₂ * (bg.pairing bg.g₁ w₁)⁻¹)
        = (bg.pairing (BilinearGroup.powZMod (pp.g1Pow ⟨0, hn⟩) y₂)
            (pp.g2Pow ⟨n - 1, by omega⟩ (by dsimp only; omega)) * bg.pairing bg.g₁ w₂) *
          (bg.pairing (BilinearGroup.powZMod (pp.g1Pow ⟨0, hn⟩) y₁)
            (pp.g2Pow ⟨n - 1, by omega⟩ (by dsimp only; omega)) * bg.pairing bg.g₁ w₁)⁻¹ := by
          rw [mul_inv, mul_mul_mul_comm]
      _ = 1 := by rw [heq, mul_inv_cancel]
  · rw [not_exists_dotProduct_eq_iff]
    exact ⟨rfl, sub_ne_zero.mpr hne.symm⟩

/-- Any wrong opening `(c, y, w)` verifying against an honest commitment `lmCommit pp x`
(with `y ≠ c · x`) directly yields a Definition 10 function-binding forgery. -/
theorem lm_committed_forgery_to_functionBinding {p : ℕ} (bg : BilinearGroup p)
    {n : ℕ} (hn : 1 ≤ n) (α : ZMod p) (x c : Fin n → ZMod p)
    {y : ZMod p} {w : bg.G₂}
    (hv : lmVerify bg hn (lmSetupDet bg n α) (lmCommit bg (lmSetupDet bg n α) x) c y w = true)
    (hne : y ≠ ∑ j : Fin n, c j * x j) :
    (laiMalavoltaLMC bg n hn).FunctionBindingWin (lmSetupDet bg n α) 1 0
      (y - ∑ j : Fin n, c j * x j) (w * (lmWitnessGen bg (lmSetupDet bg n α) x c)⁻¹) := by
  have : NeZero p := ⟨bg.prime.ne_zero⟩
  have hpp : lmSetupDet bg n α ∈ (laiMalavoltaLMC bg n hn).setup.support := by
    simp only [laiMalavoltaLMC, lmSetup, _root_.PMF.mem_support_map_iff]
    exact ⟨α, PMF.mem_support_uniformOfFintype α, rfl⟩
  have hhon := laiMalavoltaLMC_isCorrect bg n hn (lmSetupDet bg n α) hpp x c
  exact lm_two_openings_to_functionBinding bg hn (lmSetupDet bg n α)
    (lmCommit bg (lmSetupDet bg n α) x) c hhon hv hne.symm

end Papers.arxiv_2302_01733
