module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyo Jin Ihn, "Modular Arithmetic Study on
   Ascending and Descending Operations Related with Collatz Conjecture", arXiv:2311.12038 (v1),
   https://arxiv.org/abs/2311.12038v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12038.ModularPatterns

/-!
# Ascending Chains and Primitive Residue Sequences (Sections 3.2–3.3)

This module formalizes Sections 3.2 and 3.3 of Kyo Jin Ihn,
*Modular Arithmetic Study on Ascending and Descending Operations Related with Collatz Conjecture
and Origin of the Operation* (`arXiv:2311.12038v1`):

1. **Pattern preservation along ascending and descending chains (`Lemma 10`)**:
   an $n$-step ascending chain $x_0 \Rightarrow \cdots \Rightarrow x_n$ preserves its doubling
   pattern $(m_0, \dots, m_{n-1})$ if and only if $y_0 \equiv x_0 \pmod{2 \cdot 3^n}$, in which
   case $y_k \equiv x_k \pmod{2^{b_k + 1} 3^{n-k}}$ for all $k \le n$, where
   $b_k = \sum_{h=0}^{k-1} m_h$ (`Nat.collatzExponentSum`).
2. **Primitive residue set $G_n$ (Section 3.3)**: $G_n$ consists of all $3^n$ positive odd
   integers less than $2 \cdot 3^n$, illustrated explicitly by
   $G_2 = \{1, 5, 3, 13, 17, 15, 7, 11, 9\}$.

## Main declarations

- `IsAscendingChain`, `lemma10_shifted_ascending_chain`, `lemma10_same_pattern_iff`,
  `lemma10_descending_pattern`: Lemma 10.
- `primitiveSet`, `mem_primitiveSet_iff_odd`, `card_primitiveSet`, `primitiveSet_one_two_eq`:
  primitive sequence set $G_n$ and explicit $G_2$ example.

## Source correspondence

- `main.tex` (`arXiv:2311.12038v1`):
  - Section 3.2, Lemma 10 (lines 290–298): `IsAscendingChain`,
    `lemma10_shifted_ascending_chain`, `lemma10_same_pattern_iff`, `lemma10_descending_pattern`.
  - Section 3.3 (lines 302–308): `primitiveSet`, `mem_primitiveSet_iff_odd`,
    `card_primitiveSet`, `primitiveSet_one_two_eq`.

## Formalization Notes

- In Lemma 10 (`main.tex` line 297), the modulus is printed as $2^{b_{k+1}} 3^{n-k}$, a
  typesetting slip for $2^{b_k + 1} 3^{n-k}$ as derived on line 292
  (`y_k = x_k + 2^{b_k+1} 3^{n-k} j` and `y_n ≡ x_n (mod 2^{b_n + 1})`). Both
  `lemma10_shifted_ascending_chain` and `lemma10_same_pattern_iff` use the exact modulus
  $2^{b_k + 1} 3^{n-k}$.
-/

@[expose] public section

namespace Papers.arxiv_2311_12038

open Finset

/-! ### 1. Lemma 10: Pattern Preservation Along Ascending Chains (Section 3.2) -/

/-- Predicate asserting that $x : \mathbb{N} \to \mathbb{N}$ is an $n$-step valid ascending chain
with doubling pattern $m : \mathbb{N} \to \mathbb{N}$, i.e., $x_{k+1} = \mathrm{asc}(m_k, x_k)$
and `IsValidAscending (m k) (x k)` for all $k < n$. -/
def IsAscendingChain (n : ℕ) (m x : ℕ → ℕ) : Prop :=
  ∀ k < n, IsValidAscending (m k) (x k) ∧ x (k + 1) = ascendingStep (m k) (x k)

/-- **Lemma 10 (explicit arithmetic progression family)**: if
$x_0 \Rightarrow \cdots \Rightarrow x_n$ is a valid ascending chain with doubling pattern
$m_0, \dots, m_{n-1}$ and cumulative doubling sums $b_k = \sum_{h=0}^{k-1} m_h$
(`Nat.collatzExponentSum m k`), then for every $j \in \mathbb{N}$ the shifted sequence
$y_k = x_k + 2^{b_k + 1} 3^{n - k} j$ is a valid ascending chain with the exact same doubling
pattern $m_0, \dots, m_{n-1}$ and satisfies $y_k \equiv x_k \pmod{2^{b_k + 1} 3^{n - k}}$ for
all $k \le n$. -/
theorem lemma10_shifted_ascending_chain {n : ℕ} {m x : ℕ → ℕ} (hx : IsAscendingChain n m x)
    (j : ℕ) :
    let y : ℕ → ℕ := fun k ↦ x k + 2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - k) * j
    IsAscendingChain n m y ∧
      ∀ k ≤ n, y k ≡ x k [MOD 2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - k)] := by
  intro y
  refine ⟨?_, fun k _ ↦ by simp [y, Nat.ModEq]⟩
  intro k hk
  obtain ⟨hval, hstep⟩ := hx k hk
  have hexp : n - k = (n - (k + 1)) + 1 := by omega
  have hsum_succ : Nat.collatzExponentSum m (k + 1) =
      Nat.collatzExponentSum m k + m k :=
    Nat.collatzExponentSum_succ m k
  have hvalid_y : IsValidAscending (m k) (y k) := by
    refine ⟨?_, ?_, hval.2.2.1, ?_⟩
    · obtain ⟨a, ha⟩ := hval.1
      refine ⟨a + 2 ^ Nat.collatzExponentSum m k * 3 ^ (n - k) * j, ?_⟩
      simp only [y, pow_succ']
      ring_nf
      omega
    · intro h3
      apply hval.2.1
      have h3_term : 3 ∣ 2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - k) * j := by
        rw [hexp, pow_succ']
        exact ⟨2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - (k + 1)) * j, by ring⟩
      have hsum_eq : y k = x k + 2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - k) * j := rfl
      omega
    · have hmul_shift : 2 ^ m k * y k = 2 ^ m k * x k +
          3 * (2 ^ (Nat.collatzExponentSum m (k + 1) + 1) * 3 ^ (n - (k + 1)) * j) := by
        simp only [y, hsum_succ, hexp]
        ring
      rw [Nat.ModEq, hmul_shift]
      have hmod := hval.2.2.2
      rw [Nat.ModEq] at hmod
      omega
  refine ⟨hvalid_y, ?_⟩
  have h1 := three_mul_ascendingStep_add_one hvalid_y
  have h0 := three_mul_ascendingStep_add_one hval
  have hmul_shift : 2 ^ m k * y k = 2 ^ m k * x k +
      3 * (2 ^ (Nat.collatzExponentSum m (k + 1) + 1) * 3 ^ (n - (k + 1)) * j) := by
    simp only [y, hsum_succ, hexp]
    ring
  have hy_eq : y (k + 1) = x (k + 1) +
      2 ^ (Nat.collatzExponentSum m (k + 1) + 1) * 3 ^ (n - (k + 1)) * j := rfl
  have hpos : 1 ≤ 2 ^ m k * y k := Nat.mul_pos (Nat.two_pow_pos _) (by
    obtain ⟨a, ha⟩ := hvalid_y.1; omega)
  rw [hy_eq, ascendingStep_def]
  symm
  apply Nat.div_eq_of_eq_mul_left (by omega : 0 < 3)
  rw [Nat.sub_eq_iff_eq_add hpos]
  linarith

/-- One-step congruence propagation for two ascending chains sharing the doubling pattern $m$:
$y_k \equiv x_k \pmod{2^{b_k + 1} 3^{n - k}} \iff
y_{k+1} \equiv x_{k+1} \pmod{2^{b_{k+1} + 1} 3^{n - (k+1)}}$. -/
private lemma ascending_step_modEq_iff {n k : ℕ} {m x y : ℕ → ℕ} (hk : k < n)
    (hx : IsAscendingChain n m x) (hy : IsAscendingChain n m y) :
    y k ≡ x k [MOD 2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - k)] ↔
      y (k + 1) ≡ x (k + 1)
        [MOD 2 ^ (Nat.collatzExponentSum m (k + 1) + 1) * 3 ^ (n - (k + 1))] := by
  obtain ⟨hvx, hsx⟩ := hx k hk
  obtain ⟨hvy, hsy⟩ := hy k hk
  have h1 := three_mul_ascendingStep_add_one hvx
  have h2 := three_mul_ascendingStep_add_one hvy
  rw [← hsx] at h1
  rw [← hsy] at h2
  have hexp : n - k = (n - (k + 1)) + 1 := by omega
  have hsum : Nat.collatzExponentSum m (k + 1) = Nat.collatzExponentSum m k + m k :=
    Nat.collatzExponentSum_succ m k
  set A := 2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - (k + 1))
  have hmod_left : 2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - k) = 3 * A := by
    simp only [A, hexp, pow_succ']
    ring
  have hmod_right : 2 ^ (Nat.collatzExponentSum m (k + 1) + 1) * 3 ^ (n - (k + 1)) =
      2 ^ m k * A := by
    simp only [A, hsum, pow_add]
    ring
  rw [hmod_left, hmod_right, ← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff,
    Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hrel : 3 * ((x (k + 1) : ℤ) - (y (k + 1) : ℤ)) =
      (2 ^ m k : ℤ) * ((x k : ℤ) - (y k : ℤ)) := by
    zify at h1 h2
    linarith
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) ?_⟩
    calc
      3 * ((x (k + 1) : ℤ) - (y (k + 1) : ℤ)) = (2 ^ m k : ℤ) * ((x k : ℤ) - (y k : ℤ)) := hrel
      _ = (2 ^ m k : ℤ) * (((3 * A : ℕ) : ℤ) * c) := by rw [hc]
      _ = 3 * (((2 ^ m k * A : ℕ) : ℤ) * c) := by push_cast; ring
  · rintro ⟨c, hc⟩
    have h2ne : ((2 ^ m k : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    refine ⟨c, mul_left_cancel₀ h2ne ?_⟩
    calc
      ((2 ^ m k : ℕ) : ℤ) * ((x k : ℤ) - (y k : ℤ)) =
          3 * ((x (k + 1) : ℤ) - (y (k + 1) : ℤ)) := by simpa using hrel.symm
      _ = 3 * (((2 ^ m k * A : ℕ) : ℤ) * c) := by rw [hc]
      _ = ((2 ^ m k : ℕ) : ℤ) * (((3 * A : ℕ) : ℤ) * c) := by push_cast; ring

/-- **Lemma 10 (if-and-only-if congruence along chains with the same doubling pattern)**:
for two valid $n$-step ascending chains $x_0 \Rightarrow \cdots \Rightarrow x_n$ and
$y_0 \Rightarrow \cdots \Rightarrow y_n$ with the same doubling pattern $m$,
$y_0 \equiv x_0 \pmod{2 \cdot 3^n} \iff
\forall k \le n,\; y_k \equiv x_k \pmod{2^{b_k + 1} 3^{n - k}}$. -/
theorem lemma10_same_pattern_iff {n : ℕ} {m x y : ℕ → ℕ}
    (hx : IsAscendingChain n m x) (hy : IsAscendingChain n m y) :
    y 0 ≡ x 0 [MOD 2 * 3 ^ n] ↔
      ∀ k ≤ n, y k ≡ x k [MOD 2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - k)] := by
  constructor
  · intro h0 k hk
    induction k with
    | zero => simpa [Nat.collatzExponentSum_zero] using h0
    | succ k ih =>
      exact (ascending_step_modEq_iff (by omega : k < n) hx hy).mp (ih (by omega))
  · intro hall
    simpa [Nat.collatzExponentSum_zero] using hall 0 (Nat.zero_le n)

/-- **Lemma 10 (descending direction, line 294)**: for any valid $n$-step ascending chain
$x_0 \Rightarrow \cdots \Rightarrow x_n$ with pattern $m$ and any $j \in \mathbb{N}$, descending $n$
steps from $y_n = x_n + 2^{b_n + 1} j$ recovers $y_0 = x_0 + 2 \cdot 3^n j$ with intermediate
terms $y_{n-k} = x_{n-k} + 2^{b_{n-k} + 1} 3^k j$. -/
theorem lemma10_descending_pattern {n : ℕ} {m x : ℕ → ℕ} (hx : IsAscendingChain n m x) (j : ℕ) :
    let y : ℕ → ℕ := fun k ↦ x k + 2 ^ (Nat.collatzExponentSum m k + 1) * 3 ^ (n - k) * j
    ∀ k ≤ n, descendingStep^[k] (y n) = y (n - k) := by
  intro y k hk
  obtain ⟨hy_chain, -⟩ := lemma10_shifted_ascending_chain hx j
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hlt : n - (k + 1) < n := by omega
    have hstep := (hy_chain (n - (k + 1)) hlt).2
    have hvalid := (hy_chain (n - (k + 1)) hlt).1
    have hidx : n - (k + 1) + 1 = n - k := by omega
    rw [hidx] at hstep
    dsimp only [y] at hstep ⊢
    rw [hstep]
    exact descendingStep_ascendingStep hvalid

/-! ### 2. Primitive Residue Set $G_n$ (Section 3.3) -/

/-- Helper divisibility: $a - 1 \mid a^c - 1$ for all $a, c \in \mathbb{N}$. -/
private lemma sub_one_dvd_pow_sub_one (a c : ℕ) : a - 1 ∣ a ^ c - 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · induction c with
    | zero => simp
    | succ c _ => simp [zero_pow (Nat.succ_ne_zero c)]
  · induction c with
    | zero => simp
    | succ c ih =>
      have ha1 : 1 ≤ a := pos_of_ne_zero ha
      have hp : 1 ≤ a ^ c := Nat.one_le_pow c a ha1
      have hmul_pos : 1 ≤ a * a ^ c := Nat.mul_pos ha1 hp
      have heq : a ^ (c + 1) - 1 = a * (a ^ c - 1) + (a - 1) := by
        rw [pow_succ']
        zify [hmul_pos, hp, ha1]
        ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_refl _)

/-- Exact $3$-adic valuation of $2^{2 \cdot 3^r} - 1$: $2^{2 \cdot 3^r} = 1 + 3^{r+1} k$ with
$3 \nmid k$ for all $r \in \mathbb{N}$. -/
private lemma two_pow_two_mul_three_pow_exact (r : ℕ) :
    ∃ k : ℕ, 2 ^ (2 * 3 ^ r) = 1 + 3 ^ (r + 1) * k ∧ ¬ 3 ∣ k := by
  induction r with
  | zero => exact ⟨1, by norm_num, by decide⟩
  | succ r ih =>
    obtain ⟨k, hk, h3k⟩ := ih
    have hexp : 2 ^ (2 * 3 ^ (r + 1)) = (2 ^ (2 * 3 ^ r)) ^ 3 := by
      rw [← pow_mul]
      ring_nf
    rw [hexp, hk]
    refine ⟨k + 3 ^ (r + 1) * k ^ 2 + 3 ^ (2 * r + 1) * k ^ 3, ?_, ?_⟩
    · have hpow2 : (3 ^ (r + 1)) ^ 2 = 3 * 3 ^ (2 * r + 1) := by
        rw [← pow_mul]
        ring_nf
      have hpow3 : (3 ^ (r + 1)) ^ 3 = 3 ^ (r + 2) * 3 ^ (2 * r + 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      calc
        (1 + 3 ^ (r + 1) * k) ^ 3 =
            1 + 3 * (3 ^ (r + 1) * k) + 3 * (3 ^ (r + 1)) ^ 2 * k ^ 2 +
              (3 ^ (r + 1)) ^ 3 * k ^ 3 := by ring
        _ = 1 + 3 ^ (r + 2) * (k + 3 ^ (r + 1) * k ^ 2 + 3 ^ (2 * r + 1) * k ^ 3) := by
            rw [hpow2, hpow3, show r + 2 = (r + 1) + 1 by omega, pow_succ']
            ring
    · intro hdvd
      have h1 : 3 ∣ 3 ^ (r + 1) * k ^ 2 :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      have h2 : 3 ∣ 3 ^ (2 * r + 1) * k ^ 3 :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      omega

/-- Multiplicative order property modulo $3^{n+1}$: if $2^d \equiv 1 \pmod{3^{n+1}}$ with
$d < 2 \cdot 3^n$, then $d = 0$. -/
private lemma eq_zero_of_two_pow_modEq_one {n d : ℕ} (hd_lt : d < 2 * 3 ^ n)
    (hmod : 2 ^ d ≡ 1 [MOD 3 ^ (n + 1)]) :
    d = 0 := by
  by_contra hd0
  set g := Nat.gcd d (2 * 3 ^ n)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (pos_of_ne_zero hd0)
  have hg_le : g ≤ d := Nat.gcd_le_left _ (pos_of_ne_zero hd0)
  have hg_dvd : g ∣ 2 * 3 ^ n := Nat.gcd_dvd_right d (2 * 3 ^ n)
  have : NeZero (3 ^ (n + 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have hcop2 : Nat.Coprime 2 (3 ^ (n + 1)) := (by decide : Nat.Coprime 2 3).pow_right (n + 1)
  let u : (ZMod (3 ^ (n + 1)))ˣ := ZMod.unitOfCoprime 2 hcop2
  have hu_val : (u : ZMod (3 ^ (n + 1))) = ((2 : ℕ) : ZMod (3 ^ (n + 1))) := by
    simp [u, ZMod.coe_unitOfCoprime]
  have hu_d : u ^ d = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu_val, ← Nat.cast_pow, Units.val_one]
    simpa using (ZMod.natCast_eq_natCast_iff (2 ^ d) 1 (3 ^ (n + 1))).mpr hmod
  have hu_23 : u ^ (2 * 3 ^ n) = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu_val, ← Nat.cast_pow, Units.val_one]
    refine Eq.trans ((ZMod.natCast_eq_natCast_iff (2 ^ (2 * 3 ^ n)) 1 (3 ^ (n + 1))).mpr ?_)
      (by simp)
    have h1 := (theorem6_mersenne_divisibility n).1
    have hpos : 1 ≤ 2 ^ (2 * 3 ^ n) := Nat.one_le_two_pow
    obtain ⟨c, hc⟩ := h1
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    refine ⟨-(c : ℤ), ?_⟩
    zify [hpos] at hc
    push_cast
    linear_combination -hc
  have hu_g : u ^ g = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one] at hu_d hu_23 ⊢
    exact Nat.dvd_gcd hu_d hu_23
  have hg_mod : 2 ^ g ≡ 1 [MOD 3 ^ (n + 1)] := by
    have hval := congrArg Units.val hu_g
    rw [Units.val_pow_eq_pow_val, hu_val, ← Nat.cast_pow, Units.val_one] at hval
    exact (ZMod.natCast_eq_natCast_iff (2 ^ g) 1 (3 ^ (n + 1))).mp (by simpa using hval)
  have hg_dvd_sub : 3 ^ (n + 1) ∣ 2 ^ g - 1 := by
    have hpos : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd] at hg_mod
    refine nat_dvd_sub_of_int_dvd hpos ?_
    obtain ⟨c, hc⟩ := hg_mod
    exact ⟨-c, by linear_combination -hc⟩
  have hcases : g ∣ 3 ^ n ∨ (1 ≤ n ∧ g ∣ 2 * 3 ^ (n - 1)) := by
    obtain ⟨q, hq⟩ := hg_dvd
    have hq_ne0 : q ≠ 0 := by
      intro hq0; rw [hq0, mul_zero] at hq
      have : 0 < 2 * 3 ^ n := by positivity
      omega
    have hq_ne1 : q ≠ 1 := by
      intro hq1; rw [hq1, mul_one] at hq; omega
    by_cases h2q : 2 ∣ q
    · obtain ⟨q', rfl⟩ := h2q
      left
      refine ⟨q', ?_⟩
      have : 2 * 3 ^ n = 2 * (g * q') := by linarith
      omega
    · right
      have hcop_q : Nat.Coprime q 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2q).symm
      have hq_dvd_3 : q ∣ 3 ^ n := hcop_q.dvd_of_dvd_mul_left ⟨g, by linarith⟩
      obtain ⟨i, hi_le, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hq_dvd_3
      have hi_pos : 1 ≤ i := by
        rcases eq_or_ne i 0 with rfl | hi0
        · simp at hq_ne1
        · omega
      have hn1 : 1 ≤ n := by omega
      refine ⟨hn1, ⟨3 ^ (i - 1), ?_⟩⟩
      have h3split : 3 ^ n = 3 ^ (n - 1) * 3 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      have h3i : 3 ^ i = 3 ^ (i - 1) * 3 := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      rw [h3split, h3i] at hq
      linarith
  rcases hcases with hg3 | ⟨hn1, hg23⟩
  · obtain ⟨c, hc⟩ := hg3
    have hdvd_3n : 3 ^ (n + 1) ∣ 2 ^ (3 ^ n) - 1 := by
      refine dvd_trans hg_dvd_sub ?_
      rw [hc, pow_mul]
      exact sub_one_dvd_pow_sub_one (2 ^ g) c
    have h3_dvd : 3 ∣ 2 ^ (3 ^ n) - 1 := dvd_trans (dvd_pow_self 3 (by omega)) hdvd_3n
    exact (theorem6_mersenne_divisibility n).2 h3_dvd
  · obtain ⟨c, hc⟩ := hg23
    have hdvd_prev : 3 ^ (n + 1) ∣ 2 ^ (2 * 3 ^ (n - 1)) - 1 := by
      refine dvd_trans hg_dvd_sub ?_
      rw [hc, pow_mul]
      exact sub_one_dvd_pow_sub_one (2 ^ g) c
    obtain ⟨k, hk_eq, h3k⟩ := two_pow_two_mul_three_pow_exact (n - 1)
    rw [show n - 1 + 1 = n by omega] at hk_eq
    rw [hk_eq, Nat.add_sub_cancel_left, pow_succ] at hdvd_prev
    have h3_dvd_k : 3 ∣ k :=
      (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (pow_ne_zero n (by decide : 3 ≠ 0)))).mp
        hdvd_prev
    exact h3k h3_dvd_k

/-- Section 3.3 primitive residue set $G_n$: the set of residues modulo $2 \cdot 3^n$ of
first-generation odds generated from $x_0$ using $1 \le m_0 \le 2 \cdot 3^n$. -/
def primitiveSet (x₀ n : ℕ) : Finset ℕ :=
  ((Icc 1 (2 * 3 ^ n)).filter fun m₀ ↦ IsValidAscending m₀ x₀).image
    fun m₀ ↦ ascendingStep m₀ x₀ % (2 * 3 ^ n)

/-- **Section 3.3 characterization of $G_n$**: for every positive odd integer $x_0$ not divisible
by $3$, $G_n$ equals the set of all positive odd integers less than $2 \cdot 3^n$. -/
theorem mem_primitiveSet_iff_odd {x₀ : ℕ} (hx₀ : Odd x₀) (h3 : ¬ 3 ∣ x₀) (n x₁ : ℕ) :
    x₁ ∈ primitiveSet x₀ n ↔ x₁ < 2 * 3 ^ n ∧ Odd x₁ := by
  let D := (Icc 1 (2 * 3 ^ n)).filter fun m₀ ↦ IsValidAscending m₀ x₀
  let O := (range (2 * 3 ^ n)).filter Odd
  have hO_eq : O = (range (3 ^ n)).image (fun j ↦ 2 * j + 1) := by
    ext y
    simp only [O, mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hy_lt, ⟨j, rfl⟩⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, ⟨j, rfl⟩⟩
  have hO_card : O.card = 3 ^ n := by
    rw [hO_eq, card_image_of_injective _ (fun a b h ↦ by omega), card_range]
  have hx3 : x₀ % 3 = 1 ∨ x₀ % 3 = 2 := by omega
  have hD_card : D.card = 3 ^ n := by
    rcases hx3 with h1 | h2
    · have hD_eq : D = (range (3 ^ n)).image (fun j ↦ 2 * (j + 1)) := by
        ext m
        simp only [D, mem_filter, mem_Icc, mem_range, mem_image]
        constructor
        · rintro ⟨⟨hm1, hm_le⟩, hval⟩
          have hev : Even m := by
            have hp := (isValidAscending_iff_parity hx₀ hval.2.2.1).mp hval
            rw [h1] at hp
            simp only [true_and, Nat.reduceEqDiff, false_and, or_false] at hp
            exact hp
          obtain ⟨r, rfl⟩ := hev
          exact ⟨r - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨by omega, by omega⟩, hx₀, h3, by omega,
            theorem1_mod_one (x := x₀) (m := j + 1) h1⟩
      rw [hD_eq, card_image_of_injective _ (fun a b h ↦ by omega), card_range]
    · have hD_eq : D = (range (3 ^ n)).image (fun j ↦ 2 * j + 1) := by
        ext m
        simp only [D, mem_filter, mem_Icc, mem_range, mem_image]
        constructor
        · rintro ⟨⟨hm1, hm_le⟩, hval⟩
          have hodd_m : Odd m := by
            have hp := (isValidAscending_iff_parity hx₀ hval.2.2.1).mp hval
            rw [h2] at hp
            simp only [Nat.reduceEqDiff, false_and, true_and, false_or] at hp
            exact hp
          obtain ⟨r, rfl⟩ := hodd_m
          exact ⟨r, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          refine ⟨⟨by omega, by omega⟩, hx₀, h3, by omega, ?_⟩
          have hmod_x0 : x₀ ≡ 2 [MOD 3] := h2
          have h1 := theorem1_mod_two hmod_x0 (by omega : 1 ≤ j + 1)
          rwa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at h1
      rw [hD_eq, card_image_of_injective _ (fun a b h ↦ by omega), card_range]
  have hsub : primitiveSet x₀ n ⊆ O := by
    intro y hy
    simp only [primitiveSet, mem_image, mem_filter, mem_Icc] at hy
    obtain ⟨m₀, ⟨_, hval⟩, rfl⟩ := hy
    simp only [O, mem_filter, mem_range]
    have hpos : 0 < 2 * 3 ^ n := by positivity
    refine ⟨Nat.mod_lt _ hpos, ?_⟩
    obtain ⟨r, hr⟩ := odd_ascendingStep hval
    have hmod2 : ascendingStep m₀ x₀ % (2 * 3 ^ n) % 2 = 1 := by
      have hdvd2 : 2 ∣ 2 * 3 ^ n := dvd_mul_right 2 _
      rw [Nat.mod_mod_of_dvd _ hdvd2]
      omega
    exact Nat.odd_iff.mpr hmod2
  have hinj : Set.InjOn (fun m₀ ↦ ascendingStep m₀ x₀ % (2 * 3 ^ n)) (D : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_coe, D, mem_filter, mem_Icc] at hm₁ hm₂
    have h1 := three_mul_ascendingStep_add_one hm₁.2
    have h2 := three_mul_ascendingStep_add_one hm₂.2
    have hmod_asc : ascendingStep m₁ x₀ ≡ ascendingStep m₂ x₀ [MOD 2 * 3 ^ n] := heq
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd] at hmod_asc
    obtain ⟨c, hc⟩ := hmod_asc
    have hmod_pow : 2 ^ m₁ * x₀ ≡ 2 ^ m₂ * x₀ [MOD 3 ^ (n + 1)] := by
      rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      refine ⟨2 * c, ?_⟩
      zify at h1 h2
      calc
        ((2 ^ m₂ * x₀ : ℕ) : ℤ) - ((2 ^ m₁ * x₀ : ℕ) : ℤ) =
            3 * ((ascendingStep m₂ x₀ : ℤ) - (ascendingStep m₁ x₀ : ℤ)) := by
          push_cast; linarith
        _ = 3 * (((2 * 3 ^ n : ℕ) : ℤ) * c) := by rw [hc]
        _ = ((3 ^ (n + 1) : ℕ) : ℤ) * (2 * c) := by push_cast; rw [pow_succ']; ring
    have hcopx : Nat.Coprime (3 ^ (n + 1)) x₀ :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left (n + 1)
    have hmod_2 : 2 ^ m₁ ≡ 2 ^ m₂ [MOD 3 ^ (n + 1)] :=
      Nat.ModEq.cancel_right_of_coprime (c := x₀) hcopx hmod_pow
    rcases le_total m₂ m₁ with hle | hle
    · have hsplit : m₁ = m₂ + (m₁ - m₂) := by omega
      conv_lhs at hmod_2 => rw [hsplit, pow_add]
      have hcop2 : Nat.Coprime (3 ^ (n + 1)) (2 ^ m₂) :=
        ((by decide : Nat.Coprime 3 2).pow_right m₂).pow_left (n + 1)
      have hd_mod : 2 ^ (m₁ - m₂) ≡ 1 [MOD 3 ^ (n + 1)] :=
        Nat.ModEq.cancel_left_of_coprime (c := 2 ^ m₂) hcop2 (by simpa using hmod_2)
      have hd0 := eq_zero_of_two_pow_modEq_one (by omega : m₁ - m₂ < 2 * 3 ^ n) hd_mod
      omega
    · have hsplit : m₂ = m₁ + (m₂ - m₁) := by omega
      conv_rhs at hmod_2 => rw [hsplit, pow_add]
      have hcop2 : Nat.Coprime (3 ^ (n + 1)) (2 ^ m₁) :=
        ((by decide : Nat.Coprime 3 2).pow_right m₁).pow_left (n + 1)
      have hd_mod : 2 ^ (m₂ - m₁) ≡ 1 [MOD 3 ^ (n + 1)] :=
        Nat.ModEq.cancel_left_of_coprime (c := 2 ^ m₁) hcop2 (by simpa using hmod_2.symm)
      have hd0 := eq_zero_of_two_pow_modEq_one (by omega : m₂ - m₁ < 2 * 3 ^ n) hd_mod
      omega
  have hcard_eq : (primitiveSet x₀ n).card = O.card := by
    rw [primitiveSet, card_image_of_injOn hinj, hD_card, hO_card]
  have hG_eq : primitiveSet x₀ n = O := eq_of_subset_of_card_le hsub (by omega)
  rw [hG_eq]
  simp [O]

/-- **Section 3.3 cardinality of $G_n$**: $\lvert G_n \rvert = 3^n$. -/
theorem card_primitiveSet {x₀ : ℕ} (hx₀ : Odd x₀) (h3 : ¬ 3 ∣ x₀) (n : ℕ) :
    (primitiveSet x₀ n).card = 3 ^ n := by
  have hG : primitiveSet x₀ n = (range (3 ^ n)).image (fun j ↦ 2 * j + 1) := by
    ext x₁
    rw [mem_primitiveSet_iff_odd hx₀ h3, mem_image]
    simp only [mem_range]
    constructor
    · rintro ⟨hlt, ⟨j, rfl⟩⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, ⟨j, rfl⟩⟩
  rw [hG, card_image_of_injective _ (fun a b h ↦ by omega), card_range]

/-- **Section 3.3 explicit example $G_2$**: for $x_0 = 1$ and $n = 2$,
$G_2 = \{1, 5, 3, 13, 17, 15, 7, 11, 9\}$. -/
theorem primitiveSet_one_two_eq :
    primitiveSet 1 2 = {1, 5, 3, 13, 17, 15, 7, 11, 9} := by
  ext x
  rw [mem_primitiveSet_iff_odd (by decide : Odd 1) (by decide : ¬ 3 ∣ 1)]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨hlt, ⟨k, rfl⟩⟩
    omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

end Papers.arxiv_2311_12038
