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

public import Papers.arxiv_2307_11990.Basic

/-!
# Integer Linear Combinations of Rational Cycle Terms (`arXiv:2307.11990v5`, Section 3)

Formalization of the main integrality theorems for rational cycle terms $x_i$ of generalized
Collatz compositions $B_i \circ B_{i+1} \circ \dots \circ B_{i+n-1}$ from Section 3 of
Yagub N. Aliyev, *"On integer linear combinations of terms of rational cycles for the generalized
3x+1 problem"* (`arXiv:2307.11990v5`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2307_11990`:

- `mainTermCoeff`, `mainTermCoeff_def`:
  piecewise coefficient $M_j$ of $k_j$ in the expansion of
  $\alpha x_i + \beta (p_i \cdots p_{i+b-1}) x_{i+b}$ for $0 \le i < i + b < n$.
- `linearComb_cycleTerm_eq_sum_mainTermCoeff`:
  expansion $\alpha x_i + \beta (p_i \cdots p_{i+b-1}) x_{i+b} = \sum_{j=0}^{n-1} k_j M_j$.
- `exists_int_mainTermCoeff`:
  integrality of each coefficient $M_j$ whenever $\alpha U_0 + \beta U_b \in \mathbb{Z}$.
- `theorem_3_1`:
  integrality of $\alpha x_i + \beta (p_i \cdots p_{i+b-1}) x_{i+b}$ for $0 \le i < i + b < n$.
- `pow_mul_cycleTerm_sub_fragProd_mul_isInt`, `corollary_3_2`:
  integrality of $q^b x_i - (p_i \cdots p_{i+b-1}) x_{i+b}$ and unconditional extension of the
  integrality of $\alpha x_i + \beta (p_i \cdots p_{i+b-1}) x_{i+b}$ to arbitrary $i \in \mathbb{Z}$
  and $b \in \mathbb{N}$.
- `exists_int_unitTerm_zero_add_length_iff`, `remark_b_zero`, `remark_b_length`:
  boundary cases $b = 0$ and $b = n$.
- `corollary_3_4`, `corollary_3_5`:
  invariance of the reduced denominator of $x_i$ across all $i \in \mathbb{Z}$, and propagation of
  integrality from a single cycle term $x_j$ to every $x_i$.

## Source correspondence

Anchored to `main.tex` (Section 3, lines 167–222):

- Piecewise coefficients $M_j$ and main integrality theorem for $0 \le i < i + b < n$
  (lines 168–196): `mainTermCoeff`, `linearComb_cycleTerm_eq_sum_mainTermCoeff`,
  `exists_int_mainTermCoeff`, `theorem_3_1`.
- Arbitrary-index extension (lines 197–209):
  `pow_mul_cycleTerm_sub_fragProd_mul_isInt`, `corollary_3_2`.
- Boundary remark for $b = 0$ and $b = n$ (line 211):
  `exists_int_unitTerm_zero_add_length_iff`, `remark_b_zero`, `remark_b_length`.
- Common reduced denominator and integer-cycle corollaries (lines 214–222):
  `corollary_3_4`, `corollary_3_5`.
-/

@[expose] public section

namespace Papers.arxiv_2307_11990

/-! ### Private arithmetic and sum-splitting helpers -/

private lemma exists_int_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ j ∈ s, ∃ m : ℤ, (m : ℚ) = f j) :
    ∃ m : ℤ, (m : ℚ) = ∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    have ha_int : ∃ m : ℤ, (m : ℚ) = f a := hf a (Finset.mem_insert_self a s)
    have hs_int : ∃ m : ℤ, (m : ℚ) = ∑ j ∈ s, f j :=
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rcases ha_int with ⟨ma, hma⟩
    rcases hs_int with ⟨ms, hms⟩
    refine ⟨ma + ms, ?_⟩
    rw [Finset.sum_insert ha, Int.cast_add, hma, hms]

private lemma sum_range_three_split (a b c : ℕ) (f : ℕ → ℚ) :
    ∑ r ∈ Finset.range (a + b + c), f r =
      (∑ r ∈ Finset.range a, f r) +
      (∑ r ∈ Finset.range b, f (a + r)) +
      (∑ r ∈ Finset.range c, f (a + b + r)) := by
  rw [Finset.sum_range_add, Finset.sum_range_add]

private lemma zmod_intCast_add_natCast_eq {n : ℕ} (a b : ℤ) :
    ((a + (n : ℤ) + b : ℤ) : ZMod n) = ((a + b : ℤ) : ZMod n) := by
  have h : a + (n : ℤ) + b = (a + b) + (n : ℤ) := by ring
  rw [h]
  simp

private lemma den_dvd_of_add_int_mul_eq_int {x y : ℚ} {c : ℤ}
    (h : ∃ m : ℤ, (m : ℚ) = x + (c : ℚ) * y) :
    x.den ∣ y.den := by
  rcases h with ⟨m, hm⟩
  have hx_mul : x * (y.den : ℚ) = ((m * (y.den : ℤ) - c * y.num : ℤ) : ℚ) := by
    have hy : y * (y.den : ℚ) = (y.num : ℚ) := Rat.mul_den_eq_num y
    push_cast
    calc
      x * (y.den : ℚ) = (x + (c : ℚ) * y) * (y.den : ℚ) - (c : ℚ) * (y * (y.den : ℚ)) := by
        ring
      _ = (m : ℚ) * (y.den : ℚ) - (c : ℚ) * (y.num : ℚ) := by rw [← hm, hy]
  have hrat : (x.num : ℚ) * (y.den : ℚ) =
      ((m * (y.den : ℤ) - c * y.num : ℤ) : ℚ) * (x.den : ℚ) := by
    have hx : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    calc
      (x.num : ℚ) * (y.den : ℚ) = x * (x.den : ℚ) * (y.den : ℚ) := by rw [hx]
      _ = (x * (y.den : ℚ)) * (x.den : ℚ) := by ring
      _ = ((m * (y.den : ℤ) - c * y.num : ℤ) : ℚ) * (x.den : ℚ) := by rw [hx_mul]
  have hint : x.num * (y.den : ℤ) = (m * (y.den : ℤ) - c * y.num) * (x.den : ℤ) := by
    exact_mod_cast hrat
  have hdvd : (x.den : ℤ) ∣ x.num * (y.den : ℤ) :=
    ⟨m * (y.den : ℤ) - c * y.num, by rw [hint, mul_comm]⟩
  have hdvd_nat : x.den ∣ x.num.natAbs * y.den := by
    have hnat : (x.den : ℤ).natAbs ∣ (x.num * (y.den : ℤ)).natAbs :=
      Int.natAbs_dvd_natAbs.2 hdvd
    simpa [Int.natAbs_mul] using hnat
  exact x.reduced.symm.dvd_of_dvd_mul_left hdvd_nat

/-! ### Main integrality theorem and arbitrary-index extension -/

section MainResults

variable {n : ℕ} [NeZero n]

/-- Piecewise coefficient $M_j$ of $k_j$ in the expansion of
$\alpha x_i + \beta (p_i \cdots p_{i+b-1}) x_{i+b}$. -/
def mainTermCoeff (q : ℤ) (p : ZMod n → ℤ) (α β : ℤ) (i b j : ℕ) : ℚ :=
  if i ≤ j ∧ j < i + b then
    (fragProd p (i : ℤ) (j - i) : ℚ) *
      ((α : ℚ) * unitTerm q p (n + i - 1 - j) +
        (β : ℚ) * (mulProd p : ℚ) * unitTerm q p (i + b - 1 - j))
  else if j < i then
    (fragProd p (i : ℤ) (n + j - i) : ℚ) *
      ((α : ℚ) * unitTerm q p (i - 1 - j) + (β : ℚ) * unitTerm q p (i + b - 1 - j))
  else
    (fragProd p (i : ℤ) (j - i) : ℚ) *
      ((α : ℚ) * unitTerm q p (n + i - 1 - j) + (β : ℚ) * unitTerm q p (n + i + b - 1 - j))

/-- Definitional unfolding of `mainTermCoeff`. -/
theorem mainTermCoeff_def (q : ℤ) (p : ZMod n → ℤ) (α β : ℤ) (i b j : ℕ) :
    mainTermCoeff q p α β i b j =
      if i ≤ j ∧ j < i + b then
        (fragProd p (i : ℤ) (j - i) : ℚ) *
          ((α : ℚ) * unitTerm q p (n + i - 1 - j) +
            (β : ℚ) * (mulProd p : ℚ) * unitTerm q p (i + b - 1 - j))
      else if j < i then
        (fragProd p (i : ℤ) (n + j - i) : ℚ) *
          ((α : ℚ) * unitTerm q p (i - 1 - j) + (β : ℚ) * unitTerm q p (i + b - 1 - j))
      else
        (fragProd p (i : ℤ) (j - i) : ℚ) *
          ((α : ℚ) * unitTerm q p (n + i - 1 - j) +
            (β : ℚ) * unitTerm q p (n + i + b - 1 - j)) :=
  rfl

/-- Expansion of $\alpha x_i + \beta (p_i \cdots p_{i+b-1}) x_{i+b}$ as
$\sum_{j=0}^{n-1} k_j M_j$ when $0 \le i < i + b < n$. -/
theorem linearComb_cycleTerm_eq_sum_mainTermCoeff {q : ℤ} {p k : ZMod n → ℤ}
    (α β : ℤ) {i b : ℕ} (hi : i < i + b) (hib : i + b < n) :
    (α : ℚ) * cycleTerm q p k (i : ℤ) +
        (β : ℚ) * (fragProd p (i : ℤ) b : ℚ) * cycleTerm q p k ((i : ℤ) + (b : ℤ)) =
      ∑ j ∈ Finset.range n, (k (j : ZMod n) : ℚ) * mainTermCoeff q p α β i b j := by
  rw [cycleTerm_eq_sum_unitTerm, cycleTerm_eq_sum_unitTerm, Finset.mul_sum, Finset.mul_sum]
  let f : ℕ → ℚ := fun r ↦
    (α : ℚ) *
      ((fragProd p (i : ℤ) r * k (((i : ℤ) + (r : ℤ) : ℤ) : ZMod n) : ℚ) *
        unitTerm q p (n - 1 - r))
  let g : ℕ → ℚ := fun r ↦
    (β : ℚ) * (fragProd p (i : ℤ) b : ℚ) *
      ((fragProd p ((i : ℤ) + (b : ℤ)) r *
          k (((i : ℤ) + (b : ℤ) + (r : ℤ) : ℤ) : ZMod n) : ℚ) *
        unitTerm q p (n - 1 - r))
  let h : ℕ → ℚ := fun j ↦ (k (j : ZMod n) : ℚ) * mainTermCoeff q p α β i b j
  change (∑ r ∈ Finset.range n, f r) + (∑ r ∈ Finset.range n, g r) = ∑ j ∈ Finset.range n, h j
  have hn1 : n = b + (n - (i + b)) + i := by omega
  have hn2 : n = (n - (i + b)) + i + b := by omega
  have hn3 : n = i + b + (n - (i + b)) := by omega
  have hsum1 :
      ∑ r ∈ Finset.range n, f r =
        (∑ t ∈ Finset.range b, f t) +
        (∑ t ∈ Finset.range (n - (i + b)), f (b + t)) +
        (∑ t ∈ Finset.range i, f (b + (n - (i + b)) + t)) := by
    conv_lhs => rw [hn1]
    exact sum_range_three_split b (n - (i + b)) i f
  have hsum2 :
      ∑ r ∈ Finset.range n, g r =
        (∑ t ∈ Finset.range (n - (i + b)), g t) +
        (∑ t ∈ Finset.range i, g ((n - (i + b)) + t)) +
        (∑ t ∈ Finset.range b, g ((n - (i + b)) + i + t)) := by
    conv_lhs => rw [hn2]
    exact sum_range_three_split (n - (i + b)) i b g
  have hsum3 :
      ∑ j ∈ Finset.range n, h j =
        (∑ t ∈ Finset.range i, h t) +
        (∑ t ∈ Finset.range b, h (i + t)) +
        (∑ t ∈ Finset.range (n - (i + b)), h (i + b + t)) := by
    conv_lhs => rw [hn3]
    exact sum_range_three_split i b (n - (i + b)) h
  have hpart_lt :
      (∑ t ∈ Finset.range i, f (b + (n - (i + b)) + t)) +
          (∑ t ∈ Finset.range i, g ((n - (i + b)) + t)) =
        ∑ t ∈ Finset.range i, h t := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have hidx1 : b + (n - (i + b)) + t = n + t - i := by omega
    have hidx2 : b + ((n - (i + b)) + t) = n + t - i := by omega
    have hu1 : n - 1 - (b + (n - (i + b)) + t) = i - 1 - t := by omega
    have hu2 : n - 1 - ((n - (i + b)) + t) = i + b - 1 - t := by omega
    have hk1 : (((i : ℤ) + ((b + (n - (i + b)) + t : ℕ) : ℤ) : ℤ) : ZMod n) = (t : ZMod n) := by
      have hcast : (i : ℤ) + ((b + (n - (i + b)) + t : ℕ) : ℤ) = (t : ℤ) + (n : ℤ) + 0 := by
        have hnat : i + (b + (n - (i + b)) + t) = t + n := by omega
        exact_mod_cast hnat
      rw [hcast, zmod_intCast_add_natCast_eq]
      simp
    have hk2 :
        (((i : ℤ) + (b : ℤ) + (((n - (i + b)) + t : ℕ) : ℤ) : ℤ) : ZMod n) = (t : ZMod n) := by
      have hcast :
          (i : ℤ) + (b : ℤ) + (((n - (i + b)) + t : ℕ) : ℤ) = (t : ℤ) + (n : ℤ) + 0 := by
        have hnat : i + b + ((n - (i + b)) + t) = t + n := by omega
        exact_mod_cast hnat
      rw [hcast, zmod_intCast_add_natCast_eq]
      simp
    have hmul_frag :
        (fragProd p (i : ℤ) b : ℚ) * (fragProd p ((i : ℤ) + (b : ℤ)) ((n - (i + b)) + t) : ℚ) =
          (fragProd p (i : ℤ) (n + t - i) : ℚ) := by
      exact_mod_cast (by rw [← fragProd_add, hidx2] :
        fragProd p (i : ℤ) b * fragProd p ((i : ℤ) + (b : ℤ)) ((n - (i + b)) + t) =
          fragProd p (i : ℤ) (n + t - i))
    dsimp only [f, g, h]
    rw [mainTermCoeff_def, hk1, hk2, hu1, hu2, hidx1]
    split_ifs
    · omega
    · rw [mul_assoc (β : ℚ), ← mul_assoc (fragProd p (i : ℤ) b : ℚ),
        ← mul_assoc (fragProd p (i : ℤ) b : ℚ), hmul_frag]
      ring
  have hpart_mid :
      (∑ t ∈ Finset.range b, f t) +
          (∑ t ∈ Finset.range b, g ((n - (i + b)) + i + t)) =
        ∑ t ∈ Finset.range b, h (i + t) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have hsub : i + t - i = t := by omega
    have hu1 : n + i - 1 - (i + t) = n - 1 - t := by omega
    have hu2 : n - 1 - ((n - (i + b)) + i + t) = i + b - 1 - (i + t) := by omega
    have hk1 : (((i : ℤ) + (t : ℤ) : ℤ) : ZMod n) = ((i + t : ℕ) : ZMod n) := by
      push_cast; rfl
    have hk2 :
        (((i : ℤ) + (b : ℤ) + (((n - (i + b)) + i + t : ℕ) : ℤ) : ℤ) : ZMod n) =
          ((i + t : ℕ) : ZMod n) := by
      have hcast :
          (i : ℤ) + (b : ℤ) + (((n - (i + b)) + i + t : ℕ) : ℤ) =
            ((i + t : ℕ) : ℤ) + (n : ℤ) + 0 := by
        have hnat : i + b + ((n - (i + b)) + i + t) = (i + t) + n := by omega
        exact_mod_cast hnat
      rw [hcast, zmod_intCast_add_natCast_eq]
      simp
    have hmul_frag :
        (fragProd p (i : ℤ) b : ℚ) *
            (fragProd p ((i : ℤ) + (b : ℤ)) ((n - (i + b)) + i + t) : ℚ) =
          (mulProd p : ℚ) * (fragProd p (i : ℤ) t : ℚ) := by
      have hlen : b + ((n - (i + b)) + i + t) = n + t := by omega
      exact_mod_cast (by
        rw [← fragProd_add, hlen, fragProd_add, fragProd_length, fragProd_add_natCast] :
        fragProd p (i : ℤ) b * fragProd p ((i : ℤ) + (b : ℤ)) ((n - (i + b)) + i + t) =
          mulProd p * fragProd p (i : ℤ) t)
    dsimp only [f, g, h]
    rw [mainTermCoeff_def, hk1, hk2, hsub, hu1, hu2]
    split_ifs
    · push_cast
      rw [mul_assoc (β : ℚ), ← mul_assoc (fragProd p (i : ℤ) b : ℚ),
        ← mul_assoc (fragProd p (i : ℤ) b : ℚ), hmul_frag]
      ring
    · omega
    · omega
  have hpart_hi :
      (∑ t ∈ Finset.range (n - (i + b)), f (b + t)) +
          (∑ t ∈ Finset.range (n - (i + b)), g t) =
        ∑ t ∈ Finset.range (n - (i + b)), h (i + b + t) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have hsub : i + b + t - i = b + t := by omega
    have hu1 : n + i - 1 - (i + b + t) = n - 1 - (b + t) := by omega
    have hu2 : n + i + b - 1 - (i + b + t) = n - 1 - t := by omega
    have hk1 : (((i : ℤ) + ((b + t : ℕ) : ℤ) : ℤ) : ZMod n) = ((i + b + t : ℕ) : ZMod n) := by
      push_cast; ring_nf
    have hk2 : (((i : ℤ) + (b : ℤ) + (t : ℤ) : ℤ) : ZMod n) = ((i + b + t : ℕ) : ZMod n) := by
      push_cast; rfl
    have hmul_frag :
        (fragProd p (i : ℤ) b : ℚ) * (fragProd p ((i : ℤ) + (b : ℤ)) t : ℚ) =
          (fragProd p (i : ℤ) (b + t) : ℚ) := by
      exact_mod_cast (by rw [← fragProd_add] :
        fragProd p (i : ℤ) b * fragProd p ((i : ℤ) + (b : ℤ)) t = fragProd p (i : ℤ) (b + t))
    dsimp only [f, g, h]
    rw [mainTermCoeff_def, hk1, hk2, hsub, hu1, hu2]
    split_ifs
    · omega
    · omega
    · push_cast
      rw [mul_assoc (β : ℚ), ← mul_assoc (fragProd p (i : ℤ) b : ℚ),
        ← mul_assoc (fragProd p (i : ℤ) b : ℚ), hmul_frag]
      ring
  rw [hsum1, hsum2, hsum3, ← hpart_lt, ← hpart_mid, ← hpart_hi]
  ring

/-- If $\alpha U_0 + \beta U_b$ is an integer and $0 \le i < i + b < n$, then every coefficient
`mainTermCoeff q p α β i b j` ($j < n$) is an integer. -/
theorem exists_int_mainTermCoeff {q : ℤ} {p : ZMod n → ℤ} (hden : denom q p ≠ 0)
    {α β : ℤ} {i b j : ℕ} (hi : i < i + b) (hib : i + b < n) (hj : j < n)
    (h : ∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p b) :
    ∃ m : ℤ, (m : ℚ) = mainTermCoeff q p α β i b j := by
  have hb : b ≤ n := by omega
  rw [mainTermCoeff_def]
  split_ifs with h1 h2
  · have hlem := (lemma_2_2 hden hb h (i + b - 1 - j)).2
    have hidx : n + (i + b - 1 - j) - b = n + i - 1 - j := by omega
    rw [hidx] at hlem
    rcases hlem with ⟨m, hm⟩
    refine ⟨fragProd p (i : ℤ) (j - i) * m, ?_⟩
    push_cast
    rw [hm]
    ring
  · have hlem := (lemma_2_2 hden hb h (i - 1 - j)).1
    have hidx : i - 1 - j + b = i + b - 1 - j := by omega
    rw [hidx] at hlem
    rcases hlem with ⟨m, hm⟩
    refine ⟨fragProd p (i : ℤ) (n + j - i) * m, ?_⟩
    push_cast
    rw [hm]
  · have hlem := (lemma_2_2 hden hb h (n + i - 1 - j)).1
    have hidx : n + i - 1 - j + b = n + i + b - 1 - j := by omega
    rw [hidx] at hlem
    rcases hlem with ⟨m, hm⟩
    refine ⟨fragProd p (i : ℤ) (j - i) * m, ?_⟩
    push_cast
    rw [hm]

/-- If $\alpha U_0 + \beta U_b$ is an integer, then for every $i$ satisfying $0 \le i < i + b < n$,
the linear combination $\alpha x_i + \beta (p_i \cdots p_{i+b-1}) x_{i+b}$ is also an integer. -/
theorem theorem_3_1 {q : ℤ} {p k : ZMod n → ℤ} (hden : denom q p ≠ 0)
    {α β : ℤ} {b : ℕ}
    (h : ∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p b)
    {i : ℕ} (hi : i < i + b) (hib : i + b < n) :
    ∃ m : ℤ, (m : ℚ) =
      (α : ℚ) * cycleTerm q p k (i : ℤ) +
        (β : ℚ) * (fragProd p (i : ℤ) b : ℚ) * cycleTerm q p k ((i : ℤ) + (b : ℤ)) := by
  rw [linearComb_cycleTerm_eq_sum_mainTermCoeff α β hi hib]
  apply exists_int_finset_sum
  intro j hj
  rw [Finset.mem_range] at hj
  rcases exists_int_mainTermCoeff hden hi hib hj h with ⟨mj, hmj⟩
  refine ⟨k (j : ZMod n) * mj, ?_⟩
  push_cast
  rw [hmj]

/-- For every $i \in \mathbb{Z}$ and $b \in \mathbb{N}$, the shifted difference
$q^b x_i - (p_i \cdots p_{i+b-1}) x_{i+b}$ is an integer. -/
theorem pow_mul_cycleTerm_sub_fragProd_mul_isInt {q : ℤ} {p k : ZMod n → ℤ}
    (hden : denom q p ≠ 0) (i : ℤ) (b : ℕ) :
    ∃ m : ℤ, (m : ℚ) =
      (q : ℚ) ^ b * cycleTerm q p k i -
        (fragProd p i b : ℚ) * cycleTerm q p k (i + (b : ℤ)) := by
  induction b with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ b ih =>
    rcases ih with ⟨m, hm⟩
    have hrec := q_mul_cycleTerm_sub (k := k) hden (i + (b : ℤ))
    refine ⟨q * m + fragProd p i b * k ((i + (b : ℤ) : ℤ) : ZMod n), ?_⟩
    have hcast :
        ((q * m + fragProd p i b * k ((i + (b : ℤ) : ℤ) : ZMod n) : ℤ) : ℚ) =
          (q : ℚ) * (m : ℚ) + (fragProd p i b : ℚ) * (k ((i + (b : ℤ) : ℤ) : ZMod n) : ℚ) := by
      push_cast
      rfl
    rw [hcast, hm, ← hrec, fragProd_succ]
    push_cast
    rw [← add_assoc]
    ring

/-- If $\alpha U_0 + \beta U_b$ is an integer, then for every $i \in \mathbb{Z}$ and
$b \in \mathbb{N}$, the linear combination $\alpha x_i + \beta (p_i \cdots p_{i+b-1}) x_{i+b}$
is also an integer. -/
theorem corollary_3_2 {q : ℤ} {p k : ZMod n → ℤ} (hden : denom q p ≠ 0)
    {α β : ℤ} {b : ℕ}
    (h : ∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p b)
    (i : ℤ) :
    ∃ m : ℤ, (m : ℚ) =
      (α : ℚ) * cycleTerm q p k i +
        (β : ℚ) * (fragProd p i b : ℚ) * cycleTerm q p k (i + (b : ℤ)) := by
  have hdvd : denom q p ∣ α + β * q ^ b :=
    (exists_int_linearComb_unitTerm_iff hden α β b).1 h
  rcases hdvd with ⟨d, hd⟩
  rcases pow_mul_cycleTerm_sub_fragProd_mul_isInt (k := k) hden i b with ⟨m, hm⟩
  refine ⟨d * cycleNum q p k i - β * m, ?_⟩
  have hmul : (denom q p : ℚ) * cycleTerm q p k i = (cycleNum q p k i : ℚ) :=
    denom_mul_cycleTerm hden i
  have hhd : (α : ℚ) + (β : ℚ) * (q : ℚ) ^ b = (d : ℚ) * (denom q p : ℚ) := by
    have hZ : α + β * q ^ b = d * denom q p := by rw [hd, mul_comm]
    exact_mod_cast hZ
  push_cast
  rw [hm]
  calc
    (d : ℚ) * (cycleNum q p k i : ℚ) -
        (β : ℚ) * ((q : ℚ) ^ b * cycleTerm q p k i -
          (fragProd p i b : ℚ) * cycleTerm q p k (i + (b : ℤ)))
        = (d : ℚ) * ((denom q p : ℚ) * cycleTerm q p k i) -
            (β : ℚ) * (q : ℚ) ^ b * cycleTerm q p k i +
            (β : ℚ) * (fragProd p i b : ℚ) * cycleTerm q p k (i + (b : ℤ)) := by
          rw [hmul]
          ring
    _ = ((α : ℚ) + (β : ℚ) * (q : ℚ) ^ b) * cycleTerm q p k i -
          (β : ℚ) * (q : ℚ) ^ b * cycleTerm q p k i +
          (β : ℚ) * (fragProd p i b : ℚ) * cycleTerm q p k (i + (b : ℤ)) := by
        rw [← mul_assoc (d : ℚ), ← hhd]
    _ = (α : ℚ) * cycleTerm q p k i +
          (β : ℚ) * (fragProd p i b : ℚ) * cycleTerm q p k (i + (b : ℤ)) := by
        ring

/-! ### Boundary cases ($b = 0$ and $b = n$) and denominator invariance -/

/-- Equivalence between integrality of $\alpha U_0 + \beta U_n$ and integrality of
$(\alpha + \beta (p_0 \cdots p_{n-1})) U_0$. -/
theorem exists_int_unitTerm_zero_add_length_iff {q : ℤ} {p : ZMod n → ℤ}
    (hden : denom q p ≠ 0) (α β : ℤ) :
    (∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p n) ↔
      ∃ m : ℤ, (m : ℚ) = ((α + β * mulProd p : ℤ) : ℚ) * unitTerm q p 0 := by
  have hlen := unitTerm_length hden
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m - β, ?_⟩
    push_cast
    rw [hm, hlen]
    ring
  · rintro ⟨m, hm⟩
    refine ⟨m + β, ?_⟩
    rw [Int.cast_add, hm, hlen]
    push_cast
    ring

/-- Boundary case $b = 0$: if $(\alpha + \beta) U_0$ is an integer, then $(\alpha + \beta) x_i$
is an integer for every $i \in \mathbb{Z}$. -/
theorem remark_b_zero {q : ℤ} {p k : ZMod n → ℤ} (hden : denom q p ≠ 0) {α β : ℤ}
    (h : ∃ m : ℤ, (m : ℚ) = ((α + β : ℤ) : ℚ) * unitTerm q p 0) (i : ℤ) :
    ∃ m : ℤ, (m : ℚ) = ((α + β : ℤ) : ℚ) * cycleTerm q p k i := by
  have h' : ∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p 0 := by
    rcases h with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm]
    push_cast
    ring
  rcases corollary_3_2 (k := k) hden h' i with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [hm]
  simp only [fragProd_zero, Int.cast_one, mul_one, Nat.cast_zero, add_zero]
  push_cast
  ring

/-- Boundary case $b = n$: if $\alpha U_0 + \beta U_n$ is an integer, then
$(\alpha + \beta (p_0 \cdots p_{n-1})) x_i$ is an integer for every $i \in \mathbb{Z}$. -/
theorem remark_b_length {q : ℤ} {p k : ZMod n → ℤ} (hden : denom q p ≠ 0) {α β : ℤ}
    (h : ∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p n) (i : ℤ) :
    ∃ m : ℤ, (m : ℚ) = ((α + β * mulProd p : ℤ) : ℚ) * cycleTerm q p k i := by
  have h0 :
      ∃ m : ℤ, (m : ℚ) = ((α + β * mulProd p : ℤ) : ℚ) * unitTerm q p 0 :=
    (exists_int_unitTerm_zero_add_length_iff hden α β).1 h
  have h0' :
      ∃ m : ℤ, (m : ℚ) = (((α + β * mulProd p) + 0 : ℤ) : ℚ) * unitTerm q p 0 := by
    simpa using h0
  simpa using remark_b_zero (k := k) hden h0' i

/-- When $q \neq 0$, every $p_l$ is coprime to $q$, and $q^n - p_0 \cdots p_{n-1} \neq 0$,
all rational cycle terms $x_i$ share the same reduced denominator. -/
theorem corollary_3_4 {q : ℤ} {p k : ZMod n → ℤ}
    (hq : q ≠ 0) (hcop : ∀ l, IsCoprime (p l) q) (hden : denom q p ≠ 0) (j i : ℤ) :
    (cycleTerm q p k i).den = (cycleTerm q p k j).den := by
  obtain ⟨_, htot⟩ := exists_int_unitTerm_totient hq hcop hden 1
  set β : ℤ := -(1 : ℤ) * q ^ (Nat.totient (denom q p).natAbs - 1)
  have hstep : ∀ r : ℤ, (cycleTerm q p k r).den ∣ (cycleTerm q p k (r + 1)).den := by
    intro r
    have hcor := corollary_3_2 (k := k) hden htot r
    have hadd :
        ∃ m : ℤ,
          (m : ℚ) =
            cycleTerm q p k r + ((β * p (r : ZMod n) : ℤ) : ℚ) * cycleTerm q p k (r + 1) := by
      rcases hcor with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [hm]
      simp only [Int.cast_one, one_mul, fragProd_one, Nat.cast_one]
      push_cast
      ring
    exact den_dvd_of_add_int_mul_eq_int hadd
  have hwalk :
      ∀ (a : ℤ) (t : ℕ), (cycleTerm q p k a).den ∣ (cycleTerm q p k (a + (t : ℤ))).den := by
    intro a t
    induction t generalizing a with
    | zero => simp
    | succ t ih =>
      have h1 : (cycleTerm q p k a).den ∣ (cycleTerm q p k (a + 1)).den := hstep a
      have h2 : (cycleTerm q p k (a + 1)).den ∣ (cycleTerm q p k (a + 1 + (t : ℤ))).den :=
        ih (a + 1)
      have hidx : a + 1 + (t : ℤ) = a + ((t + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hidx] at h2
      exact dvd_trans h1 h2
  have hdvd : ∀ a b : ℤ, (cycleTerm q p k a).den ∣ (cycleTerm q p k b).den := by
    intro a b
    let t : ℕ := ((b - a : ℤ) : ZMod n).val
    have hmod : a + (t : ℤ) ≡ b [ZMOD (n : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have ht : ((t : ℤ) : ZMod n) = ((b - a : ℤ) : ZMod n) := by
        simp [t]
      rw [Int.cast_add, ht]
      push_cast
      ring
    rw [← cycleTerm_eq_of_modEq q p k hmod]
    exact hwalk a t
  exact Nat.dvd_antisymm (hdvd i j) (hdvd j i)

/-- When $q \neq 0$, every $p_l$ is coprime to $q$, and $q^n - p_0 \cdots p_{n-1} \neq 0$,
if one cycle term $x_j$ is an integer, then every cycle term $x_i$ is an integer. -/
theorem corollary_3_5 {q : ℤ} {p k : ZMod n → ℤ}
    (hq : q ≠ 0) (hcop : ∀ l, IsCoprime (p l) q) (hden : denom q p ≠ 0)
    {j : ℤ} (hj : ∃ m : ℤ, (m : ℚ) = cycleTerm q p k j) (i : ℤ) :
    ∃ m : ℤ, (m : ℚ) = cycleTerm q p k i := by
  rcases hj with ⟨mj, hmj⟩
  have hden_j : (cycleTerm q p k j).den = 1 := by
    rw [← hmj]
    exact Rat.den_intCast mj
  have hden_i : (cycleTerm q p k i).den = 1 := by
    rw [corollary_3_4 hq hcop hden j i, hden_j]
  refine ⟨(cycleTerm q p k i).num, ?_⟩
  have hmul : cycleTerm q p k i * ((cycleTerm q p k i).den : ℚ) = ((cycleTerm q p k i).num : ℚ) :=
    Rat.mul_den_eq_num (cycleTerm q p k i)
  rw [hden_i, Nat.cast_one, mul_one] at hmul
  exact hmul.symm

end MainResults

end Papers.arxiv_2307_11990
