module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yagub N. Aliyev, "On integer linear combinations of terms of rational cycles for the
generalized 3x+1 problem", arXiv:2307.11990v5, https://arxiv.org/abs/2307.11990 (published in
Notes on Number Theory and Discrete Mathematics 31(3), 658-666 (2025), DOI
10.7546/nntdm.2025.31.3.658-666). Original paper copyright (c) 2023 Yagub N. Aliyev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic

/-!
# Generalized Collatz Rational Cycles and Unit-Term Lemmas (`arXiv:2307.11990v5`, Section 2)

Formalization of the affine step maps $B_i(x) = (p_i x + k_i) / q$, their cyclic compositions
$B_i \circ B_{i+1} \circ \dots \circ B_{i+n-1}$, the explicit rational fixed points $x_i$, the
associated unit terms $U_i = q^i / (q^n - p_0 p_1 \cdots p_{n-1})$, and the preliminary
integrality lemmas from Section 2 of Yagub N. Aliyev, *"On integer linear combinations of terms
of rational cycles for the generalized 3x+1 problem"* (`arXiv:2307.11990v5`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2307_11990`:

- `step`, `compFrom`, `cyclicComp`:
  affine step maps $B_i$, iterated forward compositions, and length-$n$ cyclic compositions.
- `fragProd`, `mulProd`, `denom`:
  fragment products $p_i \cdots p_{i+b-1}$, full cycle product $p_0 \cdots p_{n-1}$, and cycle
  denominator $q^n - p_0 \cdots p_{n-1}$ with coprimality and nonvanishing lemmas.
- `cycleNum`, `cycleTerm`:
  explicit rational cycle numerators and fixed points $x_i$, recurrence identities, closed-form
  iterated composition `compFrom_eq_linear`, uniqueness of the fixed point
  `cyclicComp_eq_self_iff`, and denominator divisibility `cycleTerm_den_dvd_denom`.
- `unitTerm`, `cycleTerm_eq_sum_unitTerm`, `exists_int_linearComb_unitTerm_iff`:
  unit terms $U_i$, expansion of $x_i$ in terms of $U_r$, and divisibility criterion for
  $\alpha U_0 + \beta U_b \in \mathbb{Z}$.
- `exists_int_unitTerm_totient`, `infinite_nonzero_unitTerm_pairs`, `example_sec2_denom`,
  `example_sec2_not_one_one`, `example_sec2_nine_one`:
  Euler totient construction of infinitely many nontrivial integer linear combinations of
  $U_0, U_b$, together with the concrete $q = 2, n = 4, p = (3, 1, 1, 1)$ example.
- `lemma_2_1`, `lemma_2_1_iff`, `lemma_2_2`:
  duality between $\alpha U_0 + \beta U_b \in \mathbb{Z}$ and
  $(p_0 \cdots p_{n-1}) \beta U_0 + \alpha U_{n-b} \in \mathbb{Z}$ (including its equivalence
  under pairwise coprimality), and shifting to arbitrary indices $i \in \mathbb{N}$.

## Source correspondence

Anchored to `main.tex` (Section 2, lines 135–166, and Section 5,
line 281):

- Affine maps $B_i$ and cyclic compositions $B_i \circ \dots \circ B_{i+n-1}$ (lines 136–142):
  `step`, `compFrom`, `cyclicComp`.
- Rational cycle terms $x_i$ and fixed-point characterization (lines 143–151):
  `fragProd`, `mulProd`, `denom`, `cycleNum`, `cycleTerm`, `cyclicComp_eq_self_iff`.
- Unit terms $U_i$, identity $U_n = (p_0 \cdots p_{n-1}) U_0 + 1$, and expansion of $x_i$
  (lines 151–154): `unitTerm`, `unitTerm_length`, `cycleTerm_eq_sum_unitTerm`.
- Totient construction of infinitely many pairs $(\alpha, \beta)$ and $q = 2, n = 4$ example
  (line 155): `exists_int_linearComb_unitTerm_iff`, `exists_int_unitTerm_totient`,
  `infinite_nonzero_unitTerm_pairs`, `example_sec2_denom`, `example_sec2_not_one_one`,
  `example_sec2_nine_one`.
- First integrality lemma (lines 156–162) and its equivalence remark (Section 5, line 281):
  `lemma_2_1`, `lemma_2_1_iff`.
- Second integrality lemma (lines 163–166): `lemma_2_2`.
-/

public section

namespace Papers.arxiv_2307_11990

/-! ### Private ZMod and arithmetic helpers -/

private lemma intCast_zmod_add_natCast {n : ℕ} (i : ℤ) :
    (((i + (n : ℤ)) : ℤ) : ZMod n) = (i : ZMod n) := by
  simp

private lemma intCast_zmod_eq_of_modEq {n : ℕ} {i j : ℤ} (h : i ≡ j [ZMOD (n : ℤ)]) :
    (i : ZMod n) = (j : ZMod n) :=
  (ZMod.intCast_eq_intCast_iff i j n).2 h

private lemma isCoprime_q_denom_aux {n : ℕ} [NeZero n] {q : ℤ} {p : ZMod n → ℤ}
    (hcop : ∀ j, IsCoprime (p j) q) :
    IsCoprime q (q ^ n - ∏ j : ZMod n, p j) := by
  have hprod : IsCoprime (∏ j : ZMod n, p j) q :=
    IsCoprime.prod_left (fun j _ ↦ hcop j)
  have hqprod : IsCoprime q (∏ j : ZMod n, p j) := hprod.symm
  have hneg : IsCoprime q (-(∏ j : ZMod n, p j)) := hqprod.neg_right
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpow : q ^ n = q * q ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [sub_eq_add_neg, add_comm, hpow]
  exact hneg.add_mul_left_right (q ^ (n - 1))

private lemma exists_int_eq_div_iff {a d : ℤ} (hd : d ≠ 0) :
    (∃ m : ℤ, (m : ℚ) = (a : ℚ) / (d : ℚ)) ↔ d ∣ a := by
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 hd
  constructor
  · rintro ⟨m, hm⟩
    have hmul : (m : ℚ) * (d : ℚ) = (a : ℚ) := by
      rw [hm, div_mul_cancel₀ _ hdQ]
    have hmulZ : m * d = a := by exact_mod_cast hmul
    exact ⟨m, by rw [mul_comm, hmulZ]⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    rw [mul_div_cancel_left₀ _ hdQ]

/-! ### Affine step maps and cyclic compositions -/

section Compositions

variable {n : ℕ}

/-- The affine step map $B_i(x) = (p_i x + k_i) / q$ with index $i \in \mathbb{Z}$ reduced modulo
$n$. -/
@[expose] def step (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) (x : ℚ) : ℚ :=
  ((p (i : ZMod n) : ℚ) * x + (k (i : ZMod n) : ℚ)) / (q : ℚ)

/-- Definitional unfolding of `step`. -/
theorem step_def (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) (x : ℚ) :
    step q p k i x = ((p (i : ZMod n) : ℚ) * x + (k (i : ZMod n) : ℚ)) / (q : ℚ) :=
  rfl

@[simp, grind =]
theorem step_add_natCast (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) (x : ℚ) :
    step q p k (i + (n : ℤ)) x = step q p k i x := by
  simp [step]

/-- Two indices congruent modulo $n$ induce the same affine step map. -/
theorem step_eq_of_modEq (q : ℤ) (p k : ZMod n → ℤ) {i j : ℤ}
    (h : i ≡ j [ZMOD (n : ℤ)]) (x : ℚ) :
    step q p k i x = step q p k j x := by
  simp [step, intCast_zmod_eq_of_modEq h]

/-- The $m$-fold forward composition $B_i \circ B_{i+1} \circ \dots \circ B_{i+m-1}(x)$. -/
@[expose] def compFrom (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) : ℕ → ℚ → ℚ
  | 0, x => x
  | m + 1, x => step q p k i (compFrom q p k (i + 1) m x)

@[simp, grind =]
theorem compFrom_zero (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) (x : ℚ) :
    compFrom q p k i 0 x = x :=
  rfl

@[simp, grind =]
theorem compFrom_succ (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) (m : ℕ) (x : ℚ) :
    compFrom q p k i (m + 1) x = step q p k i (compFrom q p k (i + 1) m x) :=
  rfl

/-- Splitting a forward composition of length $m_1 + m_2$ into consecutive blocks. -/
theorem compFrom_add (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) (m₁ m₂ : ℕ) (x : ℚ) :
    compFrom q p k i (m₁ + m₂) x =
      compFrom q p k i m₁ (compFrom q p k (i + (m₁ : ℤ)) m₂ x) := by
  induction m₁ generalizing i with
  | zero => simp
  | succ m₁ ih =>
    rw [Nat.succ_add, compFrom_succ, compFrom_succ, ih (i + 1)]
    have hidx : i + 1 + (m₁ : ℤ) = i + ((m₁ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx]

@[simp, grind =]
theorem compFrom_add_natCast (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) (m : ℕ) (x : ℚ) :
    compFrom q p k (i + (n : ℤ)) m x = compFrom q p k i m x := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [compFrom_succ, compFrom_succ, step_add_natCast]
    have hidx : i + (n : ℤ) + 1 = (i + 1) + (n : ℤ) := by ring
    rw [hidx, ih (i + 1)]

/-- The length-$n$ cyclic composition $B_i \circ B_{i+1} \circ \dots \circ B_{i+n-1}(x)$. -/
@[expose] def cyclicComp (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) (x : ℚ) : ℚ :=
  compFrom q p k i n x

/-- Definitional unfolding of `cyclicComp`. -/
theorem cyclicComp_def (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) (x : ℚ) :
    cyclicComp q p k i x = compFrom q p k i n x :=
  rfl

@[simp, grind =]
theorem cyclicComp_add_natCast (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) (x : ℚ) :
    cyclicComp q p k (i + (n : ℤ)) x = cyclicComp q p k i x := by
  simp [cyclicComp]

/-- Two indices congruent modulo $n$ induce the same cyclic composition. -/
theorem cyclicComp_eq_of_modEq (q : ℤ) (p k : ZMod n → ℤ) {i j : ℤ}
    (h : i ≡ j [ZMOD (n : ℤ)]) (x : ℚ) :
    cyclicComp q p k i x = cyclicComp q p k j x := by
  have hcomp : ∀ m (a b : ℤ), a ≡ b [ZMOD (n : ℤ)] →
      compFrom q p k a m x = compFrom q p k b m x := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro a b hab
      rw [compFrom_succ, compFrom_succ, step_eq_of_modEq q p k hab]
      rw [ih (a + 1) (b + 1) (hab.add_right 1)]
  exact hcomp n i j h

/-- Conjugation relation $B_i(P_{i+1}(x)) = P_i(B_i(x))$ for the cyclic composition
$P_i = B_i \circ \dots \circ B_{i+n-1}$. -/
theorem step_cyclicComp_succ (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) (x : ℚ) :
    step q p k i (cyclicComp q p k (i + 1) x) = cyclicComp q p k i (step q p k i x) := by
  have h1 : step q p k i (compFrom q p k (i + 1) n x) = compFrom q p k i (n + 1) x := rfl
  rw [cyclicComp_def, cyclicComp_def, h1, compFrom_add q p k i n 1 x, compFrom_succ,
    compFrom_zero, step_add_natCast]

end Compositions

/-! ### Fragment products, full cycle products, and denominators -/

section Products

variable {n : ℕ}

/-- The product $p_i p_{i+1} \cdots p_{i+b-1}$ of $b$ consecutive multipliers starting at $i$,
with indices reduced modulo $n$. -/
@[expose] def fragProd (p : ZMod n → ℤ) (i : ℤ) (b : ℕ) : ℤ :=
  ∏ t ∈ Finset.range b, p ((i + (t : ℤ) : ℤ) : ZMod n)

/-- Definitional unfolding of `fragProd`. -/
theorem fragProd_def (p : ZMod n → ℤ) (i : ℤ) (b : ℕ) :
    fragProd p i b = ∏ t ∈ Finset.range b, p ((i + (t : ℤ) : ℤ) : ZMod n) :=
  rfl

@[simp, grind =]
theorem fragProd_zero (p : ZMod n → ℤ) (i : ℤ) :
    fragProd p i 0 = 1 := by
  simp [fragProd]

@[simp, grind =]
theorem fragProd_one (p : ZMod n → ℤ) (i : ℤ) :
    fragProd p i 1 = p (i : ZMod n) := by
  simp [fragProd]

/-- Right-hand recurrence for `fragProd`: peeling off the final factor $p_{i+b}$. -/
theorem fragProd_succ (p : ZMod n → ℤ) (i : ℤ) (b : ℕ) :
    fragProd p i (b + 1) = fragProd p i b * p ((i + (b : ℤ) : ℤ) : ZMod n) := by
  simp [fragProd, Finset.prod_range_succ]

/-- Left-hand recurrence for `fragProd`: peeling off the leading factor $p_i$. -/
theorem fragProd_succ' (p : ZMod n → ℤ) (i : ℤ) (b : ℕ) :
    fragProd p i (b + 1) = p (i : ZMod n) * fragProd p (i + 1) b := by
  rw [fragProd_def, Finset.prod_range_succ', fragProd_def, mul_comm]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro t _
    have hidx : i + ((t + 1 : ℕ) : ℤ) = i + 1 + (t : ℤ) := by push_cast; ring
    rw [hidx]

/-- Multiplicativity of `fragProd` over adjacent intervals of lengths $a$ and $b$. -/
theorem fragProd_add (p : ZMod n → ℤ) (i : ℤ) (a b : ℕ) :
    fragProd p i (a + b) = fragProd p i a * fragProd p (i + (a : ℤ)) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, fragProd_succ, fragProd_succ, ih, mul_assoc]
    have hidx : i + ((a + b : ℕ) : ℤ) = i + (a : ℤ) + (b : ℤ) := by push_cast; ring
    rw [hidx]

@[simp, grind =]
theorem fragProd_add_natCast (p : ZMod n → ℤ) (i : ℤ) (b : ℕ) :
    fragProd p (i + (n : ℤ)) b = fragProd p i b := by
  rw [fragProd_def, fragProd_def]
  apply Finset.prod_congr rfl
  intro t _
  have hidx : i + (n : ℤ) + (t : ℤ) = (i + (t : ℤ)) + (n : ℤ) := by ring
  rw [hidx, intCast_zmod_add_natCast]

/-- Two starting indices congruent modulo $n$ yield the same fragment product. -/
theorem fragProd_eq_of_modEq (p : ZMod n → ℤ) {i j : ℤ}
    (h : i ≡ j [ZMOD (n : ℤ)]) (b : ℕ) :
    fragProd p i b = fragProd p j b := by
  rw [fragProd_def, fragProd_def]
  apply Finset.prod_congr rfl
  intro t _
  rw [intCast_zmod_eq_of_modEq (h.add_right (t : ℤ))]

/-- The full cycle product $p_0 p_1 \cdots p_{n-1}$. -/
@[expose] def mulProd [NeZero n] (p : ZMod n → ℤ) : ℤ :=
  ∏ j : ZMod n, p j

/-- Definitional unfolding of `mulProd`. -/
theorem mulProd_def [NeZero n] (p : ZMod n → ℤ) :
    mulProd p = ∏ j : ZMod n, p j :=
  rfl

@[simp, grind =]
theorem fragProd_length [NeZero n] (p : ZMod n → ℤ) (i : ℤ) :
    fragProd p i n = mulProd p := by
  rw [fragProd_def, mulProd_def]
  refine Finset.prod_bij (fun (t : ℕ) _ ↦ ((i + (t : ℤ) : ℤ) : ZMod n)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have hsub : ((a : ℤ) : ZMod n) = ((b : ℤ) : ZMod n) := by
      have hab' : (i : ZMod n) + ((a : ℤ) : ZMod n) = (i : ZMod n) + ((b : ℤ) : ZMod n) := by
        simpa [Int.cast_add] using hab
      exact add_left_cancel hab'
    have hnat : (a : ZMod n) = (b : ZMod n) := by simpa using hsub
    have hmod : a ≡ b [MOD n] := (ZMod.natCast_eq_natCast_iff a b n).1 hnat
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  · intro j _
    refine ⟨(j - (i : ZMod n)).val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
    simp [Int.cast_add]
  · intro _ _; rfl

/-- The cycle denominator $q^n - p_0 p_1 \cdots p_{n-1}$. -/
@[expose] def denom [NeZero n] (q : ℤ) (p : ZMod n → ℤ) : ℤ :=
  q ^ n - mulProd p

/-- Definitional unfolding of `denom`. -/
theorem denom_def [NeZero n] (q : ℤ) (p : ZMod n → ℤ) :
    denom q p = q ^ n - mulProd p :=
  rfl

/-- If every multiplier $p_j$ is coprime to $q$, then $q$ is coprime to the cycle denominator
$q^n - p_0 \cdots p_{n-1}$. -/
theorem isCoprime_q_denom [NeZero n] {q : ℤ} {p : ZMod n → ℤ}
    (hcop : ∀ j, IsCoprime (p j) q) :
    IsCoprime q (denom q p) := by
  rw [denom_def, mulProd_def]
  exact isCoprime_q_denom_aux hcop

/-- If every multiplier $p_j$ is coprime to $q$, then the full product $p_0 \cdots p_{n-1}$ is
coprime to the cycle denominator $q^n - p_0 \cdots p_{n-1}$. -/
theorem isCoprime_mulProd_denom [NeZero n] {q : ℤ} {p : ZMod n → ℤ}
    (hcop : ∀ j, IsCoprime (p j) q) :
    IsCoprime (mulProd p) (denom q p) := by
  have hprod : IsCoprime (mulProd p) q := by
    rw [mulProd_def]
    exact IsCoprime.prod_left (fun j _ ↦ hcop j)
  have hpow : IsCoprime (mulProd p) (q ^ n) := hprod.pow_right
  rw [denom_def, sub_eq_add_neg]
  simpa using hpow.add_mul_left_right (-1)

/-- If every multiplier $p_j$ is coprime to $q$, then each individual $p_j$ is coprime to the
cycle denominator $q^n - p_0 \cdots p_{n-1}$. -/
theorem isCoprime_entry_denom [NeZero n] {q : ℤ} {p : ZMod n → ℤ}
    (hcop : ∀ j, IsCoprime (p j) q) (j : ZMod n) :
    IsCoprime (p j) (denom q p) := by
  have hpow : IsCoprime (p j) (q ^ n) := (hcop j).pow_right
  have hdvd : p j ∣ mulProd p := by
    rw [mulProd_def]
    exact Finset.dvd_prod_of_mem p (Finset.mem_univ j)
  rcases hdvd with ⟨c, hc⟩
  rw [denom_def, hc, sub_eq_add_neg]
  have hmul : -(p j * c) = p j * (-c) := by ring
  rw [hmul]
  exact hpow.add_mul_left_right (-c)

/-- If every multiplier $p_j$ is coprime to $q$, then every fragment product $p_i \cdots p_{i+b-1}$
is coprime to the cycle denominator $q^n - p_0 \cdots p_{n-1}$. -/
theorem isCoprime_fragProd_denom [NeZero n] {q : ℤ} {p : ZMod n → ℤ}
    (hcop : ∀ j, IsCoprime (p j) q) (i : ℤ) (b : ℕ) :
    IsCoprime (fragProd p i b) (denom q p) := by
  rw [fragProd_def]
  exact IsCoprime.prod_left (fun t _ ↦ isCoprime_entry_denom hcop _)

/-- When $|q| > 1$ and every $p_j$ is coprime to $q$, the cycle denominator
$q^n - p_0 \cdots p_{n-1}$ is nonzero. -/
theorem denom_ne_zero_of_one_lt_natAbs [NeZero n] {q : ℤ} {p : ZMod n → ℤ}
    (hq : 1 < q.natAbs) (hcop : ∀ j, IsCoprime (p j) q) :
    denom q p ≠ 0 := by
  intro hzero
  have hcop_q : IsCoprime q (denom q p) := isCoprime_q_denom hcop
  rw [hzero, isCoprime_zero_right] at hcop_q
  have hunit : q.natAbs = 1 := Int.isUnit_iff_natAbs_eq.1 hcop_q
  omega

end Products

/-! ### Cycle numerators, rational cycle terms, and fixed-point uniqueness -/

section CycleTerms

variable {n : ℕ}

/-- The numerator of the $i$-th rational cycle term $x_i$:
$\sum_{r=0}^{n-1} (p_i \cdots p_{i+r-1}) k_{i+r} q^{n-1-r}$. -/
@[expose] def cycleNum (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) : ℤ :=
  ∑ r ∈ Finset.range n,
    fragProd p i r * k ((i + (r : ℤ) : ℤ) : ZMod n) * q ^ (n - 1 - r)

/-- Definitional unfolding of `cycleNum`. -/
theorem cycleNum_def (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) :
    cycleNum q p k i =
      ∑ r ∈ Finset.range n,
        fragProd p i r * k ((i + (r : ℤ) : ℤ) : ZMod n) * q ^ (n - 1 - r) :=
  rfl

@[simp, grind =]
theorem cycleNum_add_natCast (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) :
    cycleNum q p k (i + (n : ℤ)) = cycleNum q p k i := by
  rw [cycleNum_def, cycleNum_def]
  apply Finset.sum_congr rfl
  intro r _
  have hidx : i + (n : ℤ) + (r : ℤ) = (i + (r : ℤ)) + (n : ℤ) := by ring
  rw [fragProd_add_natCast, hidx, intCast_zmod_add_natCast]

/-- Two indices congruent modulo $n$ yield the same cycle numerator. -/
theorem cycleNum_eq_of_modEq (q : ℤ) (p k : ZMod n → ℤ) {i j : ℤ}
    (h : i ≡ j [ZMOD (n : ℤ)]) :
    cycleNum q p k i = cycleNum q p k j := by
  rw [cycleNum_def, cycleNum_def]
  apply Finset.sum_congr rfl
  intro r _
  rw [fragProd_eq_of_modEq p h r, intCast_zmod_eq_of_modEq (h.add_right (r : ℤ))]

/-- Fundamental integer recurrence relating consecutive cycle numerators $N_i$ and $N_{i+1}$:
$q N_i - p_i N_{i+1} = k_i (q^n - p_0 \cdots p_{n-1})$. -/
theorem q_mul_cycleNum_sub [NeZero n] (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) :
    q * cycleNum q p k i - p (i : ZMod n) * cycleNum q p k (i + 1) =
      k (i : ZMod n) * denom q p := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [cycleNum_def, cycleNum_def, Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, fragProd_zero, one_mul, Nat.cast_zero, add_zero,
    Nat.sub_self, pow_zero, mul_one]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hsum :
      ∑ r ∈ Finset.range m,
          q * (fragProd p i (r + 1) * k ((i + ((r + 1 : ℕ) : ℤ) : ℤ) : ZMod (m + 1)) *
            q ^ (m - (r + 1))) =
        ∑ r ∈ Finset.range m,
          p (i : ZMod (m + 1)) *
            (fragProd p (i + 1) r * k ((i + 1 + (r : ℤ) : ℤ) : ZMod (m + 1)) *
              q ^ (m - r)) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    rw [fragProd_succ' p i r]
    have hexp : m - (r + 1) + 1 = m - r := by omega
    have hpow : q * q ^ (m - (r + 1)) = q ^ (m - r) := by
      rw [← pow_succ', hexp]
    have hidx : i + ((r + 1 : ℕ) : ℤ) = i + 1 + (r : ℤ) := by push_cast; ring
    rw [hidx]
    calc
      q * (p (i : ZMod (m + 1)) * fragProd p (i + 1) r *
            k ((i + 1 + (r : ℤ) : ℤ) : ZMod (m + 1)) * q ^ (m - (r + 1)))
          = p (i : ZMod (m + 1)) *
              (fragProd p (i + 1) r * k ((i + 1 + (r : ℤ) : ℤ) : ZMod (m + 1)) *
                (q * q ^ (m - (r + 1)))) := by ring
      _ = p (i : ZMod (m + 1)) *
              (fragProd p (i + 1) r * k ((i + 1 + (r : ℤ) : ℤ) : ZMod (m + 1)) *
                q ^ (m - r)) := by rw [hpow]
  rw [hsum]
  have htail_idx : ((i + 1 + (m : ℤ) : ℤ) : ZMod (m + 1)) = (i : ZMod (m + 1)) := by
    have heq : i + 1 + (m : ℤ) = i + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq, intCast_zmod_add_natCast]
  have htail_prod : p (i : ZMod (m + 1)) * fragProd p (i + 1) m = mulProd p := by
    rw [← fragProd_succ' p i m, fragProd_length]
  rw [htail_idx, denom_def, pow_succ']
  calc
    (∑ r ∈ Finset.range m,
          p (i : ZMod (m + 1)) *
            (fragProd p (i + 1) r * k ((i + 1 + (r : ℤ) : ℤ) : ZMod (m + 1)) * q ^ (m - r))) +
        q * (k (i : ZMod (m + 1)) * q ^ m) -
      ((∑ r ∈ Finset.range m,
          p (i : ZMod (m + 1)) *
            (fragProd p (i + 1) r * k ((i + 1 + (r : ℤ) : ℤ) : ZMod (m + 1)) * q ^ (m - r))) +
        p (i : ZMod (m + 1)) * (fragProd p (i + 1) m * k (i : ZMod (m + 1))))
        = k (i : ZMod (m + 1)) * (q * q ^ m - p (i : ZMod (m + 1)) * fragProd p (i + 1) m) := by
          ring
    _ = k (i : ZMod (m + 1)) * (q * q ^ m - mulProd p) := by rw [htail_prod]

/-- The $i$-th rational cycle term $x_i = N_i / (q^n - p_0 \cdots p_{n-1})$. -/
@[expose] def cycleTerm [NeZero n] (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) : ℚ :=
  (cycleNum q p k i : ℚ) / (denom q p : ℚ)

/-- Definitional unfolding of `cycleTerm`. -/
theorem cycleTerm_def [NeZero n] (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) :
    cycleTerm q p k i = (cycleNum q p k i : ℚ) / (denom q p : ℚ) :=
  rfl

@[simp, grind =]
theorem cycleTerm_add_natCast [NeZero n] (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) :
    cycleTerm q p k (i + (n : ℤ)) = cycleTerm q p k i := by
  simp [cycleTerm]

/-- Two indices congruent modulo $n$ yield the same rational cycle term. -/
theorem cycleTerm_eq_of_modEq [NeZero n] (q : ℤ) (p k : ZMod n → ℤ) {i j : ℤ}
    (h : i ≡ j [ZMOD (n : ℤ)]) :
    cycleTerm q p k i = cycleTerm q p k j := by
  simp [cycleTerm, cycleNum_eq_of_modEq q p k h]

/-- Clearing the denominator of `cycleTerm`: $(q^n - p_0 \cdots p_{n-1}) x_i = N_i$. -/
theorem denom_mul_cycleTerm [NeZero n] {q : ℤ} {p k : ZMod n → ℤ}
    (hden : denom q p ≠ 0) (i : ℤ) :
    (denom q p : ℚ) * cycleTerm q p k i = (cycleNum q p k i : ℚ) := by
  have hdQ : (denom q p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hden
  rw [cycleTerm_def, mul_div_cancel₀ _ hdQ]

/-- Rational recurrence $q x_i - p_i x_{i+1} = k_i$. -/
theorem q_mul_cycleTerm_sub [NeZero n] {q : ℤ} {p k : ZMod n → ℤ}
    (hden : denom q p ≠ 0) (i : ℤ) :
    (q : ℚ) * cycleTerm q p k i - (p (i : ZMod n) : ℚ) * cycleTerm q p k (i + 1) =
      (k (i : ZMod n) : ℚ) := by
  have hdQ : (denom q p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hden
  have hrec : (q : ℚ) * (cycleNum q p k i : ℚ) -
      (p (i : ZMod n) : ℚ) * (cycleNum q p k (i + 1) : ℚ) =
      (k (i : ZMod n) : ℚ) * (denom q p : ℚ) := by
    exact_mod_cast q_mul_cycleNum_sub q p k i
  rw [cycleTerm_def, cycleTerm_def]
  field_simp [hdQ]
  linarith

/-- Step relation $B_i(x_{i+1}) = x_i$ for the rational cycle terms. -/
theorem step_cycleTerm_succ [NeZero n] {q : ℤ} {p k : ZMod n → ℤ}
    (hq : q ≠ 0) (hden : denom q p ≠ 0) (i : ℤ) :
    step q p k i (cycleTerm q p k (i + 1)) = cycleTerm q p k i := by
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hrec := q_mul_cycleTerm_sub (k := k) hden i
  rw [step_def]
  field_simp [hqQ]
  linarith

/-- Explicit affine closed form for the $m$-fold forward composition
$B_i \circ B_{i+1} \circ \dots \circ B_{i+m-1}(x)$. -/
theorem compFrom_eq_linear {q : ℤ} {p k : ZMod n → ℤ}
    (hq : q ≠ 0) (i : ℤ) (m : ℕ) (x : ℚ) :
    compFrom q p k i m x =
      ((fragProd p i m : ℚ) * x +
        ∑ r ∈ Finset.range m,
          (fragProd p i r * k ((i + (r : ℤ) : ℤ) : ZMod n) * q ^ (m - 1 - r) : ℚ)) /
        (q : ℚ) ^ m := by
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [compFrom_succ, ih (i + 1), step_def]
    have hqpow : (q : ℚ) ^ m ≠ 0 := pow_ne_zero m hqQ
    have hsum :
        ∑ r ∈ Finset.range (m + 1),
            (fragProd p i r * k ((i + (r : ℤ) : ℤ) : ZMod n) * q ^ (m - r) : ℚ) =
          (p (i : ZMod n) : ℚ) *
            (∑ r ∈ Finset.range m,
              (fragProd p (i + 1) r * k ((i + 1 + (r : ℤ) : ℤ) : ZMod n) *
                q ^ (m - 1 - r) : ℚ)) +
          (k (i : ZMod n) : ℚ) * (q : ℚ) ^ m := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.sub_zero, fragProd_zero, Int.cast_one, one_mul, Nat.cast_zero, add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [fragProd_succ' p i r]
      have hidx : i + ((r + 1 : ℕ) : ℤ) = i + 1 + (r : ℤ) := by push_cast; ring
      have hexp : m - (r + 1) = m - 1 - r := by omega
      rw [hidx, hexp]
      push_cast
      ring
    simp only [Nat.add_sub_cancel]
    rw [hsum, fragProd_succ' p i m]
    push_cast
    field_simp [hqQ, hqpow]
    ring

/-- The rational number $x_i$ is the unique fixed point of the cyclic composition
$B_i \circ B_{i+1} \circ \dots \circ B_{i+n-1}$. -/
theorem cyclicComp_eq_self_iff [NeZero n] {q : ℤ} {p k : ZMod n → ℤ}
    (hq : q ≠ 0) (hden : denom q p ≠ 0) (i : ℤ) (x : ℚ) :
    cyclicComp q p k i x = x ↔ x = cycleTerm q p k i := by
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hqpow : (q : ℚ) ^ n ≠ 0 := pow_ne_zero n hqQ
  have hdQ : (denom q p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hden
  rw [cyclicComp_def, compFrom_eq_linear hq i n x, fragProd_length]
  have hnum :
      ∑ r ∈ Finset.range n,
          (fragProd p i r * k ((i + (r : ℤ) : ℤ) : ZMod n) * q ^ (n - 1 - r) : ℚ) =
        (cycleNum q p k i : ℚ) := by
    rw [cycleNum_def]
    push_cast
    rfl
  rw [hnum, cycleTerm_def]
  have hden_eq : (q : ℚ) ^ n - (mulProd p : ℚ) = (denom q p : ℚ) := by
    rw [denom_def]
    push_cast
    rfl
  constructor
  · intro h
    have hmul : (mulProd p : ℚ) * x + (cycleNum q p k i : ℚ) = x * (q : ℚ) ^ n := by
      exact (div_eq_iff hqpow).1 h
    have hlin : (denom q p : ℚ) * x = (cycleNum q p k i : ℚ) := by
      rw [← hden_eq]
      linarith
    exact eq_div_of_mul_eq hdQ (by linarith)
  · rintro rfl
    rw [div_eq_iff hqpow]
    field_simp [hdQ]
    rw [← hden_eq]
    ring

/-- The reduced denominator of every rational cycle term $x_i$ divides
$q^n - p_0 \cdots p_{n-1}$. -/
theorem cycleTerm_den_dvd_denom [NeZero n] {q : ℤ} {p k : ZMod n → ℤ}
    (hden : denom q p ≠ 0) (i : ℤ) :
    ((cycleTerm q p k i).den : ℤ) ∣ denom q p := by
  have hmul : (denom q p : ℚ) * cycleTerm q p k i = (cycleNum q p k i : ℚ) :=
    denom_mul_cycleTerm hden i
  have hrat : (denom q p : ℚ) * ((cycleTerm q p k i).num : ℚ) =
      (cycleNum q p k i : ℚ) * ((cycleTerm q p k i).den : ℚ) := by
    have h := congrArg (fun z : ℚ ↦ z * ((cycleTerm q p k i).den : ℚ)) hmul
    rw [mul_assoc, Rat.mul_den_eq_num] at h
    exact h
  have hint : denom q p * (cycleTerm q p k i).num =
      cycleNum q p k i * ((cycleTerm q p k i).den : ℤ) := by
    exact_mod_cast hrat
  have hdvd : ((cycleTerm q p k i).den : ℤ) ∣ denom q p * (cycleTerm q p k i).num :=
    ⟨cycleNum q p k i, by linarith⟩
  have hcop : IsCoprime ((cycleTerm q p k i).den : ℤ) (cycleTerm q p k i).num := by
    exact ((Int.isCoprime_iff_nat_coprime).2 (cycleTerm q p k i).reduced.symm)
  exact hcop.dvd_of_dvd_mul_right hdvd

end CycleTerms

/-! ### Unit terms $U_i$ and Section 2 integrality lemmas -/

section UnitTerms

variable {n : ℕ} [NeZero n]

/-- The $i$-th unit term $U_i = q^i / (q^n - p_0 \cdots p_{n-1})$. -/
@[expose] def unitTerm (q : ℤ) (p : ZMod n → ℤ) (i : ℕ) : ℚ :=
  (q : ℚ) ^ i / (denom q p : ℚ)

/-- Definitional unfolding of `unitTerm`. -/
theorem unitTerm_def (q : ℤ) (p : ZMod n → ℤ) (i : ℕ) :
    unitTerm q p i = (q : ℚ) ^ i / (denom q p : ℚ) :=
  rfl

/-- Evaluation of $U_0 = 1 / (q^n - p_0 \cdots p_{n-1})$. -/
theorem unitTerm_zero (q : ℤ) (p : ZMod n → ℤ) :
    unitTerm q p 0 = 1 / (denom q p : ℚ) := by
  simp [unitTerm]

/-- Shifting a unit term index corresponds to multiplying by a power of $q$:
$U_{i+j} = q^i U_j$. -/
theorem unitTerm_add (q : ℤ) (p : ZMod n → ℤ) (i j : ℕ) :
    unitTerm q p (i + j) = (q : ℚ) ^ i * unitTerm q p j := by
  rw [unitTerm_def, unitTerm_def, pow_add, mul_div_assoc]

/-- Identity $U_n = (p_0 \cdots p_{n-1}) U_0 + 1$. -/
theorem unitTerm_length {q : ℤ} {p : ZMod n → ℤ} (hden : denom q p ≠ 0) :
    unitTerm q p n = (mulProd p : ℚ) * unitTerm q p 0 + 1 := by
  have hdQ : (denom q p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hden
  rw [unitTerm_def, unitTerm_zero]
  field_simp [hdQ]
  rw [denom_def]
  push_cast
  ring

/-- Expansion of each rational cycle term $x_i$ as an integer linear combination of the unit terms
$U_{n-1-r}$. -/
theorem cycleTerm_eq_sum_unitTerm (q : ℤ) (p k : ZMod n → ℤ) (i : ℤ) :
    cycleTerm q p k i =
      ∑ r ∈ Finset.range n,
        (fragProd p i r * k ((i + (r : ℤ) : ℤ) : ZMod n) : ℚ) * unitTerm q p (n - 1 - r) := by
  rw [cycleTerm_def, cycleNum_def]
  push_cast
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [unitTerm_def]
  ring

/-- Integrality criterion: $\alpha U_0 + \beta U_b \in \mathbb{Z}$ if and only if
$(q^n - p_0 \cdots p_{n-1}) \mid (\alpha + \beta q^b)$. -/
theorem exists_int_linearComb_unitTerm_iff {q : ℤ} {p : ZMod n → ℤ}
    (hden : denom q p ≠ 0) (α β : ℤ) (b : ℕ) :
    (∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p b) ↔
      denom q p ∣ α + β * q ^ b := by
  have hcomb :
      (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p b =
        ((α + β * q ^ b : ℤ) : ℚ) / (denom q p : ℚ) := by
    rw [unitTerm_zero, unitTerm_def]
    push_cast
    ring
  rw [← exists_int_eq_div_iff hden]
  simp_rw [hcomb]

/-- Euler totient construction: for any integer $c$, setting
$\beta = -c \cdot q^{\varphi(|q^n - p_0 \cdots p_{n-1}|) - 1}$ gives an integer value for
$c U_0 + \beta U_1$ (and $\beta \neq 0$ whenever $c \neq 0$). -/
theorem exists_int_unitTerm_totient {q : ℤ} {p : ZMod n → ℤ}
    (hq : q ≠ 0) (hcop : ∀ j, IsCoprime (p j) q) (hden : denom q p ≠ 0) (c : ℤ) :
    let β : ℤ := -c * q ^ (Nat.totient (denom q p).natAbs - 1)
    (c ≠ 0 → β ≠ 0) ∧
      ∃ m : ℤ, (m : ℚ) = (c : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p 1 := by
  intro β
  refine ⟨?_, ?_⟩
  · intro hc
    exact mul_ne_zero (neg_ne_zero.2 hc) (pow_ne_zero _ hq)
  · rw [exists_int_linearComb_unitTerm_iff hden]
    set D : ℕ := (denom q p).natAbs with hD_def
    have hD_pos : 0 < D := Int.natAbs_pos.2 hden
    have hphi_pos : 1 ≤ Nat.totient D := Nat.totient_pos.2 hD_pos
    have hq_pow : q ^ (Nat.totient D - 1) * q = q ^ Nat.totient D := by
      rw [← pow_succ, Nat.sub_add_cancel hphi_pos]
    have hsum_eq : c + β * q ^ 1 = c * (1 - q ^ Nat.totient D) := by
      dsimp only [β]
      rw [pow_one]
      calc
        c + -c * q ^ (Nat.totient D - 1) * q
            = c - c * (q ^ (Nat.totient D - 1) * q) := by ring
        _ = c - c * q ^ Nat.totient D := by rw [hq_pow]
        _ = c * (1 - q ^ Nat.totient D) := by ring
    rw [hsum_eq]
    have hunit : IsUnit (q : ZMod D) := by
      have hcop_nat : q.natAbs.Coprime D := by
        simpa [hD_def] using Int.isCoprime_iff_nat_coprime.1 (isCoprime_q_denom hcop)
      have hu : IsUnit (q.natAbs : ZMod D) := (ZMod.isUnit_iff_coprime q.natAbs D).2 hcop_nat
      rcases Int.natAbs_eq q with hq_pos | hq_neg
      · rw [hq_pos]
        simpa using hu
      · rw [hq_neg]
        simpa using hu.neg
    have heuler : (q : ZMod D) ^ Nat.totient D = 1 := by
      have _ : NeZero D := ⟨Nat.ne_of_gt hD_pos⟩
      rcases hunit with ⟨u, hu⟩
      rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.pow_totient u, Units.val_one]
    have hzero : ((1 - q ^ Nat.totient D : ℤ) : ZMod D) = 0 := by
      simp [heuler]
    have hdvd_nat : (D : ℤ) ∣ 1 - q ^ Nat.totient D :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (1 - q ^ Nat.totient D) D).1 hzero
    have hdvd_den : denom q p ∣ 1 - q ^ Nat.totient D :=
      Int.natAbs_dvd.1 hdvd_nat
    exact dvd_mul_of_dvd_right hdvd_den c

/-- When $n > 1$, $q \neq 0$, $(p_j, q) = 1$ for all $j$, and $q^n - p_0 \cdots p_{n-1} \neq 0$,
there are infinitely many pairs of nonzero integers $(\alpha, \beta)$ for which there exists
$0 < b < n$ such that $\alpha U_0 + \beta U_b$ is an integer. -/
theorem infinite_nonzero_unitTerm_pairs {q : ℤ} {p : ZMod n → ℤ}
    (hn : 1 < n) (hq : q ≠ 0) (hcop : ∀ j, IsCoprime (p j) q) (hden : denom q p ≠ 0) :
    Set.Infinite
      {pair : ℤ × ℤ |
        pair.1 ≠ 0 ∧ pair.2 ≠ 0 ∧
          ∃ b : ℕ, 0 < b ∧ b < n ∧
            ∃ m : ℤ, (m : ℚ) = (pair.1 : ℚ) * unitTerm q p 0 + (pair.2 : ℚ) * unitTerm q p b} := by
  let f : ℕ → ℤ × ℤ := fun k ↦
    ((k + 1 : ℤ), -(k + 1 : ℤ) * q ^ (Nat.totient (denom q p).natAbs - 1))
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 : (a + 1 : ℤ) = (b + 1 : ℤ) := congrArg Prod.fst hab
    omega
  have hf_mem :
      Set.range f ⊆
        {pair : ℤ × ℤ |
          pair.1 ≠ 0 ∧ pair.2 ≠ 0 ∧
            ∃ b : ℕ, 0 < b ∧ b < n ∧
              ∃ m : ℤ,
                (m : ℚ) = (pair.1 : ℚ) * unitTerm q p 0 + (pair.2 : ℚ) * unitTerm q p b} := by
    rintro _ ⟨k, rfl⟩
    have hc : (k + 1 : ℤ) ≠ 0 := by omega
    obtain ⟨hβ, hm⟩ := exists_int_unitTerm_totient hq hcop hden (k + 1 : ℤ)
    exact ⟨hc, hβ hc, 1, Nat.zero_lt_one, hn, hm⟩
  exact (Set.infinite_range_of_injective hf_inj).mono hf_mem

/-- Concrete Section 2 example: for $q = 2$, $n = 4$, and $p = (3, 1, 1, 1)$, the cycle
denominator is $2^4 - 3 \cdot 1 \cdot 1 \cdot 1 = 13$. -/
theorem example_sec2_denom :
    denom 2 (fun j : ZMod 4 ↦ if j = 0 then 3 else 1) = 13 := by
  rw [denom_def, mulProd_def]
  decide

/-- Concrete Section 2 example: for $q = 2$, $n = 4$, $p = (3, 1, 1, 1)$, and $\alpha = \beta = 1$,
no shift $0 < b < 4$ makes $U_0 + U_b$ an integer. -/
theorem example_sec2_not_one_one :
    ¬ ∃ b : ℕ, 0 < b ∧ b < 4 ∧
      ∃ m : ℤ,
        (m : ℚ) =
          1 * unitTerm 2 (fun j : ZMod 4 ↦ if j = 0 then 3 else 1) 0 +
          1 * unitTerm 2 (fun j : ZMod 4 ↦ if j = 0 then 3 else 1) b := by
  let p : ZMod 4 → ℤ := fun j ↦ if j = 0 then 3 else 1
  have hden13 : denom 2 p = 13 := example_sec2_denom
  have hden : denom 2 p ≠ 0 := by omega
  rintro ⟨b, hb0, hb4, hm⟩
  have hdvd : denom 2 p ∣ (1 : ℤ) + 1 * 2 ^ b := by
    have hm' :
        ∃ m : ℤ, (m : ℚ) = ((1 : ℤ) : ℚ) * unitTerm 2 p 0 + ((1 : ℤ) : ℚ) * unitTerm 2 p b := by
      simpa using hm
    exact (exists_int_linearComb_unitTerm_iff hden 1 1 b).1 hm'
  rw [hden13] at hdvd
  interval_cases b <;> norm_num at hdvd

/-- Concrete Section 2 example: for $q = 2$, $n = 4$, $p = (3, 1, 1, 1)$, and
$(\alpha, \beta) = (9, 1)$, the shift $b = 2$ makes $9 U_0 + U_2$ an integer. -/
theorem example_sec2_nine_one :
    ∃ m : ℤ,
      (m : ℚ) =
        9 * unitTerm 2 (fun j : ZMod 4 ↦ if j = 0 then 3 else 1) 0 +
        1 * unitTerm 2 (fun j : ZMod 4 ↦ if j = 0 then 3 else 1) 2 := by
  let p : ZMod 4 → ℤ := fun j ↦ if j = 0 then 3 else 1
  have hden13 : denom 2 p = 13 := example_sec2_denom
  have hden : denom 2 p ≠ 0 := by omega
  have hiff := (exists_int_linearComb_unitTerm_iff hden 9 1 2).2
  have hdvd : denom 2 p ∣ (9 : ℤ) + 1 * 2 ^ 2 := by
    rw [hden13]
    norm_num
  simpa using hiff hdvd

/-- If $\alpha U_0 + \beta U_b$ is an integer and $b \le n$, then
$(p_0 \cdots p_{n-1}) \beta U_0 + \alpha U_{n-b}$ is also an integer. -/
theorem lemma_2_1 {q : ℤ} {p : ZMod n → ℤ}
    (hden : denom q p ≠ 0) {α β : ℤ} {b : ℕ} (hb : b ≤ n)
    (h : ∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p b) :
    ∃ m : ℤ,
      (m : ℚ) = (mulProd p : ℚ) * (β : ℚ) * unitTerm q p 0 + (α : ℚ) * unitTerm q p (n - b) := by
  have hdvd : denom q p ∣ α + β * q ^ b :=
    (exists_int_linearComb_unitTerm_iff hden α β b).1 h
  rcases hdvd with ⟨m, hm⟩
  have hnb : q ^ b * q ^ (n - b) = q ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hb]
  have hα : α = denom q p * m - β * q ^ b := by linarith
  have htarget : denom q p ∣ mulProd p * β + α * q ^ (n - b) := by
    refine ⟨m * q ^ (n - b) - β, ?_⟩
    rw [hα]
    calc
      mulProd p * β + (denom q p * m - β * q ^ b) * q ^ (n - b)
          = mulProd p * β + denom q p * m * q ^ (n - b) - β * (q ^ b * q ^ (n - b)) := by ring
      _ = mulProd p * β + denom q p * m * q ^ (n - b) - β * q ^ n := by rw [hnb]
      _ = denom q p * (m * q ^ (n - b) - β) := by
        rw [denom_def]
        ring
  have hres := (exists_int_linearComb_unitTerm_iff hden (mulProd p * β) α (n - b)).2 htarget
  simpa [Int.cast_mul, mul_assoc] using hres

/-- Under pairwise coprimality $(p_j, q) = 1$, integrality of $\alpha U_0 + \beta U_b$ is
equivalent to integrality of $(p_0 \cdots p_{n-1}) \beta U_0 + \alpha U_{n-b}$. -/
theorem lemma_2_1_iff {q : ℤ} {p : ZMod n → ℤ}
    (hcop : ∀ j, IsCoprime (p j) q) (hden : denom q p ≠ 0) {α β : ℤ} {b : ℕ} (hb : b ≤ n) :
    (∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p b) ↔
      ∃ m : ℤ,
        (m : ℚ) =
          (mulProd p : ℚ) * (β : ℚ) * unitTerm q p 0 + (α : ℚ) * unitTerm q p (n - b) := by
  constructor
  · exact lemma_2_1 hden hb
  · intro h
    have hnb : n - b ≤ n := Nat.sub_le n b
    have h' := lemma_2_1 hden hnb
      (by simpa [Int.cast_mul, mul_assoc] using h :
        ∃ m : ℤ, (m : ℚ) = ((mulProd p * β : ℤ) : ℚ) * unitTerm q p 0 +
          (α : ℚ) * unitTerm q p (n - b))
    rw [Nat.sub_sub_self hb] at h'
    have hdvd : denom q p ∣ mulProd p * α + (mulProd p * β) * q ^ b := by
      have h'' :
          ∃ m : ℤ,
            (m : ℚ) =
              ((mulProd p * α : ℤ) : ℚ) * unitTerm q p 0 +
              ((mulProd p * β : ℤ) : ℚ) * unitTerm q p b := by
        simpa [Int.cast_mul, mul_assoc] using h'
      exact (exists_int_linearComb_unitTerm_iff hden (mulProd p * α) (mulProd p * β) b).1 h''
    have hfac : mulProd p * α + (mulProd p * β) * q ^ b = mulProd p * (α + β * q ^ b) := by ring
    rw [hfac] at hdvd
    have hdvd' : denom q p ∣ α + β * q ^ b :=
      (isCoprime_mulProd_denom hcop).symm.dvd_of_dvd_mul_left hdvd
    exact (exists_int_linearComb_unitTerm_iff hden α β b).2 hdvd'

/-- If $\alpha U_0 + \beta U_b$ is an integer and $b \le n$, then for every $i \in \mathbb{N}$
both $\alpha U_i + \beta U_{i+b}$ and $(p_0 \cdots p_{n-1}) \beta U_i + \alpha U_{n+i-b}$ are
integers. -/
theorem lemma_2_2 {q : ℤ} {p : ZMod n → ℤ}
    (hden : denom q p ≠ 0) {α β : ℤ} {b : ℕ} (hb : b ≤ n)
    (h : ∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p b) (i : ℕ) :
    (∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p i + (β : ℚ) * unitTerm q p (i + b)) ∧
      (∃ m : ℤ,
        (m : ℚ) =
          (mulProd p : ℚ) * (β : ℚ) * unitTerm q p i + (α : ℚ) * unitTerm q p (n + i - b)) := by
  constructor
  · rcases h with ⟨m, hm⟩
    refine ⟨q ^ i * m, ?_⟩
    push_cast
    rw [hm, unitTerm_add q p i b]
    have hi : unitTerm q p i = (q : ℚ) ^ i * unitTerm q p 0 := by
      simpa using unitTerm_add q p i 0
    rw [hi]
    ring
  · rcases lemma_2_1 hden hb h with ⟨m, hm⟩
    refine ⟨q ^ i * m, ?_⟩
    push_cast
    rw [hm]
    have hi : unitTerm q p i = (q : ℚ) ^ i * unitTerm q p 0 := by
      simpa using unitTerm_add q p i 0
    have hidx : n + i - b = i + (n - b) := by omega
    rw [hidx, unitTerm_add q p i (n - b), hi]
    ring

end UnitTerms

end Papers.arxiv_2307_11990
