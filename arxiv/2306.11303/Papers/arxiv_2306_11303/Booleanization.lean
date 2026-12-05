module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Ilia Ilmer, Alexey
   Ovchinnikov, Vladimir Shpilrain, "BASS: Boolean Automorphisms Signature Scheme",
   arXiv:2306.11303 (v1), https://arxiv.org/abs/2306.11303v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.BooleanInterpolation
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Booleanization of the Multivariate Polynomial Algebra and the Recursive Set $\mathbb{G}$

This module formalizes the foundational algebraic objects of the BASS digital signature scheme
(`arXiv:2306.11303v1`, Sections 2, 3.1, and 3.2) on the canonical shared carriers
`MvPolynomial.BooleanPolynomialRing ℤ n` (`PaperLib.RingTheory.MvPolynomial.BooleanRing`) and
`MvPolynomial.BooleanPolynomialRing.equivFunBool` / `equivFinFun`
(`PaperLib.RingTheory.MvPolynomial.BooleanInterpolation`):
- the Boolean $n$-cube $B^n = \{0, 1\}^n$ represented canonically by `Fin n → Bool` (with its
  $\{0, 1\}^n \subseteq \mathbb{Z}^n$ embedding `boolToRing ℤ` and equivalence
  `booleanTupleEquivBool`);
- the Booleanization ideal $I_n = \langle x_i^2 - x_i \mid i = 1, \ldots, n \rangle$
  (`booleanIdeal n := MvPolynomial.fieldEqIdeal ℤ n`) and factor algebra
  $B(K) = \mathbb{Z}[x_1, \ldots, x_n] / I_n$
  (`Booleanization n := MvPolynomial.BooleanPolynomialRing ℤ n`);
- the canonical ring isomorphisms $B(K) \simeq_{+\ast} ((\mathrm{Fin}\ n \to \mathrm{Bool}) \to
  \mathbb{Z})$ (`booleanizationRingEquiv`) and $B(K) \simeq_{+\ast} (\mathrm{Fin}\ (2^n) \to
  \mathbb{Z})$ (`booleanizationFinRingEquiv`), plus the evaluation formula
  $\varphi(P) = P(\varphi(x_1), \ldots, \varphi(x_n))$ (Section 2, line 95);
- square-free monomials, their degree bound $\le n$, and $t$-sparse polynomials with $\pm 1$
  coefficients (Section 3.1);
- the recursive set $\mathbb{G} \subseteq \mathbb{Z}[x_1, \ldots, x_n]$ (`GSet n`), membership of
  all non-constant monomials and $(1 - \text{monomial})$ polynomials (Section 2, line 97), the
  strict positive-degree invariant $\deg(P) \ge 1$ (`one_le_totalDegree_of_mem_GSet`), $\{0, 1\}$-
  valued evaluation on Boolean tuples, idempotence $h^2 - h \in I_n$, functional completeness for
  $n \ge 1$, and the $r$-step offline sampling procedure avoiding a subset $X$ of variables
  (Section 3.2).

## Main declarations

- `Papers.arxiv_2306_11303.booleanIdeal`, `Papers.arxiv_2306_11303.Booleanization`,
  `Papers.arxiv_2306_11303.toBooleanization`: canonical Booleanization ideal, quotient ring, and
  quotient map.
- `Papers.arxiv_2306_11303.booleanizationRingEquiv`,
  `Papers.arxiv_2306_11303.booleanizationFinRingEquiv`: canonical ring isomorphisms
  $B(K) \simeq_{+\ast} ((\mathrm{Fin}\ n \to \mathrm{Bool}) \to \mathbb{Z}) \simeq_{+\ast}
  (\mathrm{Fin}\ (2^n) \to \mathbb{Z})$.
- `Papers.arxiv_2306_11303.aut_toBooleanization_eq_aeval`:
  $\varphi(P) = P(\varphi(x_1), \ldots, \varphi(x_n))$ for any $\varphi \in \mathrm{Aut}(B(K))$.
- `Papers.arxiv_2306_11303.IsSquareFreeMonomial`,
  `Papers.arxiv_2306_11303.monomialDegree_le_of_isSquareFreeMonomial`,
  `Papers.arxiv_2306_11303.IsTSparsePolynomial`: Section 3.1 monomials and $t$-sparse
  polynomials.
- `Papers.arxiv_2306_11303.GSet`, `Papers.arxiv_2306_11303.monomial_mem_GSet`,
  `Papers.arxiv_2306_11303.one_le_totalDegree_of_mem_GSet`,
  `Papers.arxiv_2306_11303.eval_mem_zero_one_of_mem_GSet`,
  `Papers.arxiv_2306_11303.sq_sub_self_mem_booleanIdeal_of_mem_GSet`,
  `Papers.arxiv_2306_11303.exists_mem_GSet_inducing_booleanFunction`,
  `Papers.arxiv_2306_11303.gSampleIter`: Section 3.2 recursive set $\mathbb{G}$ and offline
  sampling procedure.

## Source correspondence

- Section 2 (`\label{description}`, lines 83–98): `booleanIdeal`, `Booleanization`,
  `booleanizationRingEquiv`, `booleanizationFinRingEquiv`, `aut_toBooleanization_eq_aeval`,
  `monomial_mem_GSet`, `one_sub_monomial_mem_GSet`.
- Section 3.1 (`\label{polynomial}`, lines 175–186): `monomialDegree`, `IsSquareFreeMonomial`,
  `monomialDegree_le_of_isSquareFreeMonomial`, `IsTSparsePolynomial`,
  `totalDegree_le_of_isTSparsePolynomial`.
- Section 3.2 (`\label{G}`, lines 189–215): `InGSet`, `GSet`, `one_le_totalDegree_of_mem_GSet`,
  `one_notMem_GSet`, `eval_mem_zero_one_of_mem_GSet`, `sq_sub_self_mem_booleanIdeal_of_mem_GSet`,
  `exists_mem_GSet_inducing_booleanFunction`, `gSampleStep`, `gSampleIter`,
  `gSampleIter_mem_GSet`, `gSampleIter_vars_disjoint`, `totalDegree_gSampleIter_le`.

## Formalization Notes

See `README.md#formalization-notes` for the syntactic degree-$\ge 1$ property of $\mathbb{G}$
(`one_le_totalDegree_of_mem_GSet`, `one_notMem_GSet`) and its consequence for Proposition 1(b) at
$n = 1$.
-/

public section

namespace Papers.arxiv_2306_11303

open MvPolynomial
open MvPolynomial.BooleanPolynomialRing
open PaperLib.MvPolynomial.BooleanPolynomialRing

/-! ### Canonical Carriers: Boolean Cube, Booleanization Ideal, and Factor Algebra $B(K)$ -/

/-- The Booleanization ideal $I_n = \langle x_i^2 - x_i \mid 1 \le i \le n \rangle$ in
$K = \mathbb{Z}[x_1, \ldots, x_n]$ (Section 2, line 83), realized via the canonical
`MvPolynomial.fieldEqIdeal ℤ n`. -/
noncomputable abbrev booleanIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n) ℤ) :=
  MvPolynomial.fieldEqIdeal ℤ n

/-- The factor algebra $B(K) = \mathbb{Z}[x_1, \ldots, x_n] / \langle x_i^2 - x_i \rangle$
(Section 2, line 83), realized via the canonical `MvPolynomial.BooleanPolynomialRing ℤ n`. -/
abbrev Booleanization (n : ℕ) : Type :=
  MvPolynomial.BooleanPolynomialRing ℤ n

/-- The canonical quotient ring homomorphism $\mathbb{Z}[x_1, \ldots, x_n] \to B(K)$. -/
noncomputable abbrev toBooleanization {n : ℕ} : MvPolynomial (Fin n) ℤ →+* Booleanization n :=
  MvPolynomial.BooleanPolynomialRing.mk ℤ n

/-- The $i$-th Boolean relation generator $x_i^2 - x_i \in \mathbb{Z}[x_1, \ldots, x_n]$. -/
noncomputable def booleanGenerator {n : ℕ} (i : Fin n) : MvPolynomial (Fin n) ℤ :=
  X i ^ 2 - X i

lemma booleanGenerator_def {n : ℕ} (i : Fin n) :
    booleanGenerator i = (X i : MvPolynomial (Fin n) ℤ) ^ 2 - X i := by
  unfold booleanGenerator
  rfl

/-- An integer $n$-tuple $x : \mathrm{Fin}\ n \to \mathbb{Z}$ is a Boolean tuple if every
coordinate $x_i$ equals $0$ or $1$. -/
def IsBooleanTuple {n : ℕ} (x : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, x i = 0 ∨ x i = 1

theorem isBooleanTuple_def {n : ℕ} (x : Fin n → ℤ) :
    IsBooleanTuple x ↔ ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
  unfold IsBooleanTuple
  rfl

/-- Every embedded Boolean tuple `boolToRing ℤ b` has coordinates in $\{0, 1\}$. -/
theorem isBooleanTuple_boolToRing {n : ℕ} (b : Fin n → Bool) :
    IsBooleanTuple (boolToRing ℤ b) := by
  intro i
  rw [boolToRing_apply]
  cases b i <;> simp

/-- Canonical equivalence between $\{0, 1\}^n \subseteq \mathbb{Z}^n$ and `Fin n → Bool`. -/
def booleanTupleEquivBool (n : ℕ) :
    {x : Fin n → ℤ // IsBooleanTuple x} ≃ (Fin n → Bool) where
  toFun x i := decide (x.1 i = 1)
  invFun b := ⟨boolToRing ℤ b, isBooleanTuple_boolToRing b⟩
  left_inv x := by
    ext i
    dsimp only
    rw [boolToRing_apply]
    rcases x.2 i with h0 | h1
    · simp [h0]
    · simp [h1]
  right_inv b := by
    ext i
    simp only [boolToRing_apply]
    cases b i <;> simp

/-- The canonical ring isomorphism $B(K) \simeq_{+\ast} ((\mathrm{Fin}\ n \to \mathrm{Bool}) \to
\mathbb{Z})$ between the Booleanization factor algebra and the direct sum of $2^n$ copies of
$\mathbb{Z}$ indexed by the Boolean $n$-cube (Section 2, line 83). -/
noncomputable abbrev booleanizationRingEquiv (n : ℕ) :
    Booleanization n ≃+* ((Fin n → Bool) → ℤ) :=
  PaperLib.MvPolynomial.BooleanPolynomialRing.equivFunBool ℤ n

/-- The canonical ring isomorphism $B(K) \simeq_{+\ast} (\mathrm{Fin}\ (2^n) \to \mathbb{Z})$
between the Booleanization factor algebra and the direct sum of $2^n$ copies of $\mathbb{Z}$
(Section 2, line 83). -/
noncomputable abbrev booleanizationFinRingEquiv (n : ℕ) :
    Booleanization n ≃+* (Fin (2 ^ n) → ℤ) :=
  PaperLib.MvPolynomial.BooleanPolynomialRing.equivFinFun ℤ n

/-- The image of a polynomial $P \in \mathbb{Z}[x_1, \ldots, x_n]$ under an automorphism
$\varphi \in \mathrm{Aut}(B(K))$ is obtained by substituting $y_i = \varphi(\bar{x}_i)$ into $P$
(Section 2, line 95: $\varphi(P_i) = P_i(y_1, \ldots, y_n)$). -/
theorem aut_toBooleanization_eq_aeval {n : ℕ} (φ : RingAut (Booleanization n))
    (P : MvPolynomial (Fin n) ℤ) :
    φ (toBooleanization P) = aeval (fun i : Fin n ↦ φ (toBooleanization (X i))) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, mk_C, eq_intCast]
    exact map_intCast φ a
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, hp]

/-! ### Section 3.1: Square-Free Monomials and $t$-Sparse Polynomials -/

/-- The total degree $\sum_{i=1}^n m_i$ of a monomial exponent vector
$m : \mathrm{Fin}\ n \to_0 \mathbb{N}$. -/
def monomialDegree {n : ℕ} (m : Fin n →₀ ℕ) : ℕ :=
  m.sum (fun _ e ↦ e)

theorem monomialDegree_def {n : ℕ} (m : Fin n →₀ ℕ) :
    monomialDegree m = m.sum (fun _ e ↦ e) := by
  unfold monomialDegree
  rfl

theorem monomialDegree_eq_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    monomialDegree m = ∑ i : Fin n, m i := by
  rw [monomialDegree_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

@[simp]
theorem monomialDegree_single {n : ℕ} (i : Fin n) (k : ℕ) :
    monomialDegree (Finsupp.single i k) = k := by
  simp [monomialDegree_def]

/-- A multi-index $m : \mathrm{Fin}\ n \to_0 \mathbb{N}$ is a square-free monomial exponent if no
variable $x_j$ occurs with exponent higher than $1$ (Section 3, line 173). -/
def IsSquareFreeMonomial {n : ℕ} (m : Fin n →₀ ℕ) : Prop :=
  ∀ i : Fin n, m i ≤ 1

theorem isSquareFreeMonomial_def {n : ℕ} (m : Fin n →₀ ℕ) :
    IsSquareFreeMonomial m ↔ ∀ i : Fin n, m i ≤ 1 := by
  unfold IsSquareFreeMonomial
  rfl

/-- The degree of a square-free monomial in $n$ variables cannot exceed $n$ (Section 3.1,
line 179). -/
theorem monomialDegree_le_of_isSquareFreeMonomial {n : ℕ} {m : Fin n →₀ ℕ}
    (hm : IsSquareFreeMonomial m) :
    monomialDegree m ≤ n := by
  rw [monomialDegree_eq_sum]
  calc
    (∑ i : Fin n, m i) ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ ↦ hm i)
    _ = n := by simp

/-- The square-free multilinear monomial $\prod_{i \in s} x_i$ associated to a subset
$s \subseteq \mathrm{Fin}\ n$ of variables (Section 3.1, Step 2). -/
noncomputable def squareFreeMonomialOfFinset {n : ℕ} (s : Finset (Fin n)) :
    MvPolynomial (Fin n) ℤ :=
  ∏ i ∈ s, X i

lemma squareFreeMonomialOfFinset_def {n : ℕ} (s : Finset (Fin n)) :
    squareFreeMonomialOfFinset s = ∏ i ∈ s, (X i : MvPolynomial (Fin n) ℤ) := by
  unfold squareFreeMonomialOfFinset
  rfl

/-- A polynomial $P \in \mathbb{Z}[x_1, \ldots, x_n]$ is a $t$-sparse polynomial with degree bound
$b$ as generated in Section 3.1 if it is a linear combination of $t$ distinct square-free
monomials of degree between $1$ and $b$ with coefficients in $\{-1, 1\}$. -/
def IsTSparsePolynomial {n : ℕ} (t b : ℕ) (P : MvPolynomial (Fin n) ℤ) : Prop :=
  P.support.card = t ∧
    ∀ m ∈ P.support,
      IsSquareFreeMonomial m ∧ 1 ≤ monomialDegree m ∧ monomialDegree m ≤ b ∧
        (P.coeff m = 1 ∨ P.coeff m = -1)

theorem isTSparsePolynomial_def {n : ℕ} (t b : ℕ) (P : MvPolynomial (Fin n) ℤ) :
    IsTSparsePolynomial t b P ↔
      P.support.card = t ∧
        ∀ m ∈ P.support,
          IsSquareFreeMonomial m ∧ 1 ≤ monomialDegree m ∧ monomialDegree m ≤ b ∧
            (P.coeff m = 1 ∨ P.coeff m = -1) := by
  unfold IsTSparsePolynomial
  rfl

/-- Every $t$-sparse polynomial generated by the procedure of Section 3.1 has total degree at
most $\min(b, n)$. -/
theorem totalDegree_le_of_isTSparsePolynomial {n t b : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : IsTSparsePolynomial t b P) :
    P.totalDegree ≤ min b n := by
  rw [totalDegree]
  refine Finset.sup_le (fun m hm ↦ ?_)
  rcases hP.2 m hm with ⟨hsf, _, hle_b, _⟩
  exact le_min hle_b (monomialDegree_le_of_isSquareFreeMonomial hsf)

/-! ### Section 3.2: The Recursive Set $\mathbb{G}$ of Boolean-Valued Polynomials -/

/-- Inductive membership predicate for the recursive set $\mathbb{G} \subseteq
\mathbb{Z}[x_1, \ldots, x_n]$ defined in Section 3.2 (line 192): all variables
$x_1, \ldots, x_n$ belong to $\mathbb{G}$; if $P \in \mathbb{G}$ then $1 - P \in \mathbb{G}$; and
if $P_1, P_2 \in \mathbb{G}$ then $P_1 P_2 \in \mathbb{G}$. -/
inductive InGSet {n : ℕ} : MvPolynomial (Fin n) ℤ → Prop
  | var (i : Fin n) : InGSet (X i)
  | one_sub {P : MvPolynomial (Fin n) ℤ} : InGSet P → InGSet (1 - P)
  | mul {P₁ P₂ : MvPolynomial (Fin n) ℤ} : InGSet P₁ → InGSet P₂ → InGSet (P₁ * P₂)

/-- The recursive set $\mathbb{G} \subseteq \mathbb{Z}[x_1, \ldots, x_n]$ of Boolean-valued
polynomials (Section 3.2, line 191). -/
def GSet (n : ℕ) : Set (MvPolynomial (Fin n) ℤ) :=
  {P | InGSet P}

theorem mem_GSet_iff {n : ℕ} {P : MvPolynomial (Fin n) ℤ} :
    P ∈ GSet n ↔ InGSet P := by
  unfold GSet
  rfl

/-- Every variable $x_i$ belongs to $\mathbb{G}$. -/
@[simp]
theorem X_mem_GSet {n : ℕ} (i : Fin n) : (X i : MvPolynomial (Fin n) ℤ) ∈ GSet n :=
  InGSet.var i

/-- If $P \in \mathbb{G}$, then $1 - P \in \mathbb{G}$. -/
theorem one_sub_mem_GSet {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : P ∈ GSet n) :
    1 - P ∈ GSet n :=
  InGSet.one_sub hP

/-- If $P_1, P_2 \in \mathbb{G}$, then $P_1 P_2 \in \mathbb{G}$. -/
theorem mul_mem_GSet {n : ℕ} {P₁ P₂ : MvPolynomial (Fin n) ℤ}
    (h₁ : P₁ ∈ GSet n) (h₂ : P₂ ∈ GSet n) :
    P₁ * P₂ ∈ GSet n :=
  InGSet.mul h₁ h₂

/-- For every variable $x_i$, $1 - x_i$ belongs to $\mathbb{G}$. -/
@[simp]
theorem one_sub_X_mem_GSet {n : ℕ} (i : Fin n) : 1 - (X i : MvPolynomial (Fin n) ℤ) ∈ GSet n :=
  InGSet.one_sub (InGSet.var i)

/-- Every coordinate literal $\ell_{b, i}(x_i)$ belongs to $\mathbb{G}$. -/
theorem literalPoly_mem_GSet {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    literalPoly ℤ b i ∈ GSet n := by
  rw [literalPoly_eq_ite]
  cases b i
  · exact one_sub_X_mem_GSet i
  · exact X_mem_GSet i

/-- A product over a nonempty finite set of polynomials in $\mathbb{G}$ belongs to $\mathbb{G}$. -/
theorem prod_mem_GSet_of_nonempty {n : ℕ} {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → MvPolynomial (Fin n) ℤ} (hf : ∀ i ∈ s, f i ∈ GSet n) :
    (∏ i ∈ s, f i) ∈ GSet n := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [Finset.prod_cons]
    exact mul_mem_GSet (hf a (Finset.mem_cons_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

/-- Every positive integer power of a polynomial in $\mathbb{G}$ belongs to $\mathbb{G}$. -/
theorem pow_mem_GSet_of_pos {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : P ∈ GSet n)
    {k : ℕ} (hk : 0 < k) :
    P ^ k ∈ GSet n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  clear hk
  induction m with
  | zero => simpa using hP
  | succ m ih =>
    rw [pow_succ]
    exact mul_mem_GSet ih hP

/-- Every non-constant square-free monomial $\prod_{i \in s} x_i$ ($s \ne \emptyset$) belongs to
$\mathbb{G}$ (Section 2, line 97). -/
theorem prod_vars_mem_GSet {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) :
    squareFreeMonomialOfFinset s ∈ GSet n := by
  rw [squareFreeMonomialOfFinset_def]
  exact prod_mem_GSet_of_nonempty hs (fun i _ ↦ X_mem_GSet i)

/-- Every polynomial of the form $1 - \prod_{i \in s} x_i$ ($s \ne \emptyset$) belongs to
$\mathbb{G}$ (Section 2, line 97). -/
theorem one_sub_prod_vars_mem_GSet {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) :
    1 - squareFreeMonomialOfFinset s ∈ GSet n :=
  one_sub_mem_GSet (prod_vars_mem_GSet hs)

/-- Every non-constant monomial $\prod_i x_i^{d_i}$ ($d \ne 0$, not necessarily square-free)
belongs to $\mathbb{G}$ (Section 2, line 97). -/
theorem monomial_mem_GSet {n : ℕ} {d : Fin n →₀ ℕ} (hd : d ≠ 0) :
    monomial d (1 : ℤ) ∈ GSet n := by
  have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
  have hprod : monomial d (1 : ℤ) = ∏ i ∈ d.support, (X i : MvPolynomial (Fin n) ℤ) ^ d i := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod]
  rw [hprod]
  refine prod_mem_GSet_of_nonempty hne (fun i hi ↦ ?_)
  exact pow_mem_GSet_of_pos (X_mem_GSet i) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))

/-- Every polynomial of the form $1 - \mathrm{monomial}\ d\ 1$ ($d \ne 0$) belongs to $\mathbb{G}$
(Section 2, line 97). -/
theorem one_sub_monomial_mem_GSet {n : ℕ} {d : Fin n →₀ ℕ} (hd : d ≠ 0) :
    1 - monomial d (1 : ℤ) ∈ GSet n :=
  one_sub_mem_GSet (monomial_mem_GSet hd)

/-- For $n \ge 1$, every minterm polynomial $\mathrm{mintermPoly}\ \mathbb{Z}\ b$ belongs to
$\mathbb{G}$. -/
theorem mintermPoly_mem_GSet {n : ℕ} (hn : 0 < n) (b : Fin n → Bool) :
    mintermPoly ℤ b ∈ GSet n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [mintermPoly_eq_prod]
  exact prod_mem_GSet_of_nonempty Finset.univ_nonempty (fun i _ ↦ literalPoly_mem_GSet b i)

/-- Every polynomial in the recursive set $\mathbb{G}$ has positive degree in at least one
variable. -/
theorem exists_pos_degreeOf_of_mem_GSet {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : P ∈ GSet n) :
    ∃ i : Fin n, 0 < P.degreeOf i := by
  induction hP with
  | var i =>
    exact ⟨i, by simp⟩
  | @one_sub P _ ih =>
    rcases ih with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [degreeOf_eq_sup] at hi ⊢
    rcases Finset.exists_mem_eq_sup P.support
      (by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [hemp] at hi)
      (fun m ↦ m i) with ⟨m, hm, hm_eq⟩
    have hmi_pos : 0 < m i := hm_eq ▸ hi
    have hm_ne_zero : m ≠ 0 := by
      intro h0
      subst h0
      simp at hmi_pos
    have hm_supp : m ∈ (1 - P).support := by
      rw [mem_support_iff, coeff_sub, coeff_one, ite_eq_right hm_ne_zero.symm, zero_sub,
        neg_ne_zero]
      exact mem_support_iff.mp hm
    exact lt_of_lt_of_le hmi_pos (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s i) hm_supp)
  | @mul P₁ P₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨i, hi⟩
    rcases ih₂ with ⟨j, hj⟩
    have hP₁ : P₁ ≠ 0 := by
      intro h0
      subst h0
      simp at hi
    have hP₂ : P₂ ≠ 0 := by
      intro h0
      subst h0
      simp at hj
    refine ⟨i, ?_⟩
    rw [degreeOf_mul_eq hP₁ hP₂]
    omega

/-- Every polynomial in $\mathbb{G}$ has nonempty variable set (`P.vars.Nonempty`). -/
theorem vars_nonempty_of_mem_GSet {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : P ∈ GSet n) :
    P.vars.Nonempty := by
  rcases exists_pos_degreeOf_of_mem_GSet hP with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [degreeOf_eq_sup] at hi
  rcases Finset.exists_mem_eq_sup P.support
    (by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hi)
    (fun m ↦ m i) with ⟨m, hm, hm_eq⟩
  rw [mem_vars_iff_mem_support]
  exact ⟨m, hm, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (hm_eq ▸ hi))⟩

/-- Every polynomial in $\mathbb{G}$ has total degree at least $1$. -/
theorem one_le_totalDegree_of_mem_GSet {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : P ∈ GSet n) :
    1 ≤ P.totalDegree := by
  rcases exists_pos_degreeOf_of_mem_GSet hP with ⟨i, hi⟩
  exact Nat.succ_le_of_lt (lt_of_lt_of_le hi (degreeOf_le_totalDegree P i))

/-- Syntactically, the constant polynomial $1$ does not belong to the recursive set $\mathbb{G}$
(though for $n \ge 1$ it is represented in $B(K)$ by $1 - x_0(1 - x_0) \in \mathbb{G}_n$). -/
theorem one_notMem_GSet (n : ℕ) : (1 : MvPolynomial (Fin n) ℤ) ∉ GSet n := by
  intro h1
  have hdeg := one_le_totalDegree_of_mem_GSet h1
  simp at hdeg

/-- Every polynomial $P \in \mathbb{G}$ evaluates to $0$ or $1$ on every Boolean $n$-tuple
(Section 3.2, line 197). -/
theorem eval_mem_zero_one_of_mem_GSet {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : P ∈ GSet n)
    (b : Fin n → Bool) :
    MvPolynomial.eval (boolToRing ℤ b) P = 0 ∨ MvPolynomial.eval (boolToRing ℤ b) P = 1 := by
  induction hP with
  | var i =>
    simpa using isBooleanTuple_boolToRing b i
  | one_sub _ ih =>
    rcases ih with h0 | h1
    · right; simp [h0]
    · left; simp [h1]
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with h0 | h1
    · left; simp [h0]
    · rcases ih₂ with k0 | k1
      · left; simp [h1, k0]
      · right; simp [h1, k1]

/-- For every polynomial $h \in \mathbb{G}$ and every Boolean tuple $b$, $(h(b))^2 = h(b)$. -/
@[simp]
theorem eval_sq_of_mem_GSet {n : ℕ} {h : MvPolynomial (Fin n) ℤ} (hh : h ∈ GSet n)
    (b : Fin n → Bool) :
    MvPolynomial.eval (boolToRing ℤ b) h ^ 2 = MvPolynomial.eval (boolToRing ℤ b) h := by
  rcases eval_mem_zero_one_of_mem_GSet hh b with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For every polynomial $h \in \mathbb{G}$, $h^2 - h$ belongs to the Booleanization ideal
$\langle x_i^2 - x_i \rangle$ (Appendix, proof of part (a), line 543). -/
theorem sq_sub_self_mem_booleanIdeal_of_mem_GSet {n : ℕ} {h : MvPolynomial (Fin n) ℤ}
    (hh : h ∈ GSet n) :
    h ^ 2 - h ∈ booleanIdeal n := by
  rw [mem_fieldEqIdeal_iff_eval_bool_eq_zero]
  intro b
  simp [eval_sq_of_mem_GSet hh b]

/-- In the Booleanization $B(K)$, every polynomial $h \in \mathbb{G}$ is idempotent:
$\bar{h}^2 = \bar{h}$. -/
theorem toBooleanization_sq_of_mem_GSet {n : ℕ} {h : MvPolynomial (Fin n) ℤ} (hh : h ∈ GSet n) :
    toBooleanization h ^ 2 = toBooleanization h := by
  rw [← map_pow, mk_eq_iff]
  exact sq_sub_self_mem_booleanIdeal_of_mem_GSet hh

/-- De Morgan disjunction of two polynomials in $\mathbb{G}$:
$1 - (1 - P_1)(1 - P_2) \in \mathbb{G}$. -/
noncomputable def gOr {n : ℕ} (P₁ P₂ : MvPolynomial (Fin n) ℤ) : MvPolynomial (Fin n) ℤ :=
  1 - (1 - P₁) * (1 - P₂)

theorem gOr_mem_GSet {n : ℕ} {P₁ P₂ : MvPolynomial (Fin n) ℤ}
    (h₁ : P₁ ∈ GSet n) (h₂ : P₂ ∈ GSet n) :
    gOr P₁ P₂ ∈ GSet n := by
  unfold gOr
  exact one_sub_mem_GSet (mul_mem_GSet (one_sub_mem_GSet h₁) (one_sub_mem_GSet h₂))

theorem eval_gOr {n : ℕ} (P₁ P₂ : MvPolynomial (Fin n) ℤ) (b : Fin n → Bool) :
    MvPolynomial.eval (boolToRing ℤ b) (gOr P₁ P₂) =
      MvPolynomial.eval (boolToRing ℤ b) P₁ + MvPolynomial.eval (boolToRing ℤ b) P₂ -
        MvPolynomial.eval (boolToRing ℤ b) P₁ * MvPolynomial.eval (boolToRing ℤ b) P₂ := by
  unfold gOr
  simp only [map_sub, map_one, map_mul]
  ring

/-- Functional completeness of $\mathbb{G}$ (Section 3.2, line 197): for $n \ge 1$, every
$n$-variable Boolean function $f : (\mathrm{Fin}\ n \to \mathrm{Bool}) \to \mathbb{Z}$ taking
values in $\{0, 1\}$ is induced by a polynomial $P \in \mathbb{G}$. -/
theorem exists_mem_GSet_inducing_booleanFunction {n : ℕ} (hn : 0 < n)
    (f : (Fin n → Bool) → ℤ) (hf : ∀ b : Fin n → Bool, f b = 0 ∨ f b = 1) :
    ∃ P ∈ GSet n, ∀ b : Fin n → Bool, MvPolynomial.eval (boolToRing ℤ b) P = f b := by
  let S : Finset (Fin n → Bool) := Finset.univ.filter (fun b ↦ f b = 1)
  suffices ∀ T : Finset (Fin n → Bool),
      ∃ P ∈ GSet n,
        ∀ b : Fin n → Bool, MvPolynomial.eval (boolToRing ℤ b) P = if b ∈ T then 1 else 0 by
    rcases this S with ⟨P, hPG, hP⟩
    refine ⟨P, hPG, fun b ↦ ?_⟩
    rw [hP b]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hf b with h0 | h1
    · simp [h0]
    · simp [h1]
  intro T
  induction T using Finset.cons_induction with
  | empty =>
    let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨X i₀ * (1 - X i₀), mul_mem_GSet (X_mem_GSet i₀) (one_sub_X_mem_GSet i₀),
      fun b ↦ ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte, map_mul, map_sub, map_one, eval_X,
      boolToRing_apply]
    cases b i₀ <;> simp
  | cons u s hus ih =>
    rcases ih with ⟨P, hPG, hP⟩
    refine ⟨gOr (mintermPoly ℤ u) P, gOr_mem_GSet (mintermPoly_mem_GSet hn u) hPG, fun b ↦ ?_⟩
    rw [eval_gOr, eval_mintermPoly, hP b]
    by_cases hbu : b = u
    · simp [hbu]
    · by_cases hbs : b ∈ s <;> simp [hbu, hbs]

/-! ### Section 3.2: Offline Sampling Procedure for $\mathbb{G}$ Avoiding a Variable Subset $X$ -/

/-- One multiplicative step of the Section 3.2 sampling procedure (Steps 2–3, lines 206–212):
optionally replace the current polynomial $M$ by $1 - M$, then multiply by $x_i$ or $1 - x_i$. -/
noncomputable def gSampleStep {n : ℕ} (flipFirst : Bool) (i : Fin n) (flipVar : Bool)
    (M : MvPolynomial (Fin n) ℤ) : MvPolynomial (Fin n) ℤ :=
  (if flipFirst then 1 - M else M) * (if flipVar then 1 - X i else X i)

/-- The Section 3.2 sampling step preserves membership in $\mathbb{G}$. -/
theorem gSampleStep_mem_GSet {n : ℕ} (flipFirst : Bool) (i : Fin n) (flipVar : Bool)
    {M : MvPolynomial (Fin n) ℤ} (hM : M ∈ GSet n) :
    gSampleStep flipFirst i flipVar M ∈ GSet n := by
  unfold gSampleStep
  refine mul_mem_GSet ?_ ?_
  · split_ifs
    · exact one_sub_mem_GSet hM
    · exact hM
  · split_ifs
    · exact one_sub_X_mem_GSet i
    · exact X_mem_GSet i

/-- Subtracting a polynomial from $1$ does not introduce any new variables. -/
theorem vars_one_sub_subset {n : ℕ} (M : MvPolynomial (Fin n) ℤ) :
    (1 - M).vars ⊆ M.vars := by
  refine (vars_sub_subset (p := (1 : MvPolynomial (Fin n) ℤ)) (q := M)).trans ?_
  simp

/-- Subtracting a polynomial from $1$ does not increase its total degree. -/
theorem totalDegree_one_sub_le {n : ℕ} (M : MvPolynomial (Fin n) ℤ) :
    (1 - M).totalDegree ≤ M.totalDegree := by
  refine (totalDegree_sub (1 : MvPolynomial (Fin n) ℤ) M).trans ?_
  simp

/-- If $M$ does not depend on any variable in $X \subseteq \mathrm{Fin}\ n$ and $i \notin X$,
then the Section 3.2 sampling step produces a polynomial whose variables are also disjoint from
$X$ (Section 3.2, lines 199–210). -/
theorem gSampleStep_vars_disjoint {n : ℕ} (Xset : Finset (Fin n)) (flipFirst : Bool)
    {i : Fin n} (hi : i ∉ Xset) (flipVar : Bool) {M : MvPolynomial (Fin n) ℤ}
    (hM : Disjoint M.vars Xset) :
    Disjoint (gSampleStep flipFirst i flipVar M).vars Xset := by
  unfold gSampleStep
  refine Disjoint.mono_left (vars_mul _ _) ?_
  rw [Finset.disjoint_union_left]
  constructor
  · split_ifs
    · exact Disjoint.mono_left (vars_one_sub_subset M) hM
    · exact hM
  · split_ifs
    · refine Disjoint.mono_left (vars_one_sub_subset (X i)) ?_
      simp [hi]
    · simp [hi]

/-- Each Section 3.2 sampling step increases the total degree by at most $1$. -/
theorem totalDegree_gSampleStep_le {n : ℕ} (flipFirst : Bool) (i : Fin n) (flipVar : Bool)
    (M : MvPolynomial (Fin n) ℤ) :
    (gSampleStep flipFirst i flipVar M).totalDegree ≤ M.totalDegree + 1 := by
  unfold gSampleStep
  refine (totalDegree_mul _ _).trans ?_
  refine Nat.add_le_add ?_ ?_
  · split_ifs
    · exact totalDegree_one_sub_le M
    · exact le_rfl
  · split_ifs
    · exact (totalDegree_one_sub_le (X i)).trans (by simp)
    · simp

/-- Full $r$-step iterated sampling procedure of Section 3.2 (Step 4, line 212): given an initial
polynomial $M$ and $r$ triples `(flipFirst, i, flipVar)`, apply `gSampleStep` $r$ times. -/
noncomputable def gSampleIter {n : ℕ} :
    List (Bool × Fin n × Bool) → MvPolynomial (Fin n) ℤ → MvPolynomial (Fin n) ℤ
  | [], M => M
  | (flipFirst, i, flipVar) :: rest, M =>
      gSampleIter rest (gSampleStep flipFirst i flipVar M)

/-- The $r$-step iterated sampling procedure stays inside $\mathbb{G}$. -/
theorem gSampleIter_mem_GSet {n : ℕ} (steps : List (Bool × Fin n × Bool))
    {M : MvPolynomial (Fin n) ℤ} (hM : M ∈ GSet n) :
    gSampleIter steps M ∈ GSet n := by
  induction steps generalizing M with
  | nil => exact hM
  | cons s rest ih =>
    rcases s with ⟨flipFirst, i, flipVar⟩
    exact ih (gSampleStep_mem_GSet flipFirst i flipVar hM)

/-- If all chosen variables in `steps` avoid `Xset` and `M` avoids `Xset`, then `gSampleIter`
produces a polynomial avoiding `Xset`. -/
theorem gSampleIter_vars_disjoint {n : ℕ} (Xset : Finset (Fin n))
    (steps : List (Bool × Fin n × Bool))
    (hsteps : ∀ s ∈ steps, s.2.1 ∉ Xset)
    {M : MvPolynomial (Fin n) ℤ} (hM : Disjoint M.vars Xset) :
    Disjoint (gSampleIter steps M).vars Xset := by
  induction steps generalizing M with
  | nil => exact hM
  | cons s rest ih =>
    rcases s with ⟨flipFirst, i, flipVar⟩
    have hi : i ∉ Xset := hsteps (flipFirst, i, flipVar) (by simp)
    have hrest : ∀ t ∈ rest, t.2.1 ∉ Xset :=
      fun t ht ↦ hsteps t (List.mem_cons_of_mem _ ht)
    exact ih hrest (gSampleStep_vars_disjoint Xset flipFirst hi flipVar hM)

/-- Applying $r$ iterations of Section 3.2 Steps 2–3 increases the total degree by at most $r$
(so with suggested seed degree $d = 2$ and $r = 1$, the output degree is at most $3$). -/
theorem totalDegree_gSampleIter_le {n : ℕ} (steps : List (Bool × Fin n × Bool))
    (M : MvPolynomial (Fin n) ℤ) :
    (gSampleIter steps M).totalDegree ≤ M.totalDegree + steps.length := by
  induction steps generalizing M with
  | nil => simp [gSampleIter]
  | cons s rest ih =>
    rcases s with ⟨flipFirst, i, flipVar⟩
    calc
      (gSampleIter ((flipFirst, i, flipVar) :: rest) M).totalDegree
        = (gSampleIter rest (gSampleStep flipFirst i flipVar M)).totalDegree := rfl
      _ ≤ (gSampleStep flipFirst i flipVar M).totalDegree + rest.length := ih _
      _ ≤ (M.totalDegree + 1) + rest.length :=
          Nat.add_le_add_right (totalDegree_gSampleStep_le flipFirst i flipVar M) _
      _ = M.totalDegree + ((flipFirst, i, flipVar) :: rest).length := by
          simp only [List.length_cons]
          omega

end Papers.arxiv_2306_11303
