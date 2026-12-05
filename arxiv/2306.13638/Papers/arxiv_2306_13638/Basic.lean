module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "Some new primality
   criteria based on Lucas sequences", arXiv:2306.13638 (v1), https://arxiv.org/abs/2306.13638.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.LucasLehmer

/-!
# Lucas Sequence Identities, Strong Divisibility, and Fundamental Congruences

Formalizes Sections 1–3 of Konstantinos Gaitanas, *Some new primality criteria based on Lucas
sequences* (`arXiv:2306.13638v1`):

- **Fundamental identities**: algebraic identities for
  `LinearRecurrence.lucasU` and `LinearRecurrence.lucasV` (`U_{m+n} = U_m V_n - Q^n U_{m-n}`,
  `V_n = 2 U_{n+1} - P U_n`, and `V_n^2 - D U_n^2 = 4 Q^n` where `D = P^2 - 4 Q`).
- **Strong divisibility**: for coprime `P, Q : ℤ`, `Int.gcd (U_x) (U_y) = (U_{gcd(x, y)}).natAbs`.
- **Parity-split congruences**: congruences for `U_{k n} / U_k`
  and `U_{k n + 1}` modulo `U_k` split by the parity of `n`.
- **Unified parity-bit congruences**: formulation using `parityBit n`
  (`a(n)` in the paper), together with the law of repetition (`n^i ∣ U_k → n^(i+1) ∣ U_{k n}`)
  and the shifted congruence for `U_{k n + r}` modulo `U_k`.
-/

public section

namespace Papers.arxiv_2306_13638

open LinearRecurrence

/-! ### Parity Indicator Function `a(n)` -/

/-- The parity indicator `a(n)`: `1` if `n` is even and `0` if `n` is odd. -/
def parityBit (n : ℕ) : ℕ :=
  if Even n then 1 else 0

theorem parityBit_zero : parityBit 0 = 1 := by
  simp [parityBit]

theorem parityBit_one : parityBit 1 = 0 := by
  simp [parityBit]

@[simp]
theorem parityBit_of_even {n : ℕ} (hn : Even n) : parityBit n = 1 := by
  simp [parityBit, hn]

@[simp]
theorem parityBit_of_odd {n : ℕ} (hn : Odd n) : parityBit n = 0 := by
  simp [parityBit, Nat.not_even_iff_odd.mpr hn]

theorem parityBit_le_one (n : ℕ) : parityBit n ≤ 1 := by
  unfold parityBit
  split_ifs <;> omega

theorem parityBit_two_mul (n : ℕ) : parityBit (2 * n) = 1 :=
  parityBit_of_even (even_two_mul n)

theorem parityBit_two_mul_add_one (n : ℕ) : parityBit (2 * n + 1) = 0 :=
  parityBit_of_odd (odd_two_mul_add_one n)

/-! ### Section 2: Fundamental Lucas Sequence Identities -/

/-- Companion identity `V_n = 2 U_{n + 1} - P U_n` for Lucas sequences. -/
theorem lucasV_eq_two_mul_lucasU_succ_sub (P Q : ℤ) (n : ℕ) :
    lucasV P Q n = 2 * lucasU P Q (n + 1) - P * lucasU P Q n := by
  have h := two_mul_lucasU_succ P Q n
  linarith

/-- Discriminant identity `V_n^2 - D U_n^2 = 4 Q^n` where `D = P^2 - 4 Q`. -/
theorem lucasV_sq_sub_disc_mul_lucasU_sq (P Q : ℤ) (n : ℕ) :
    lucasV P Q n ^ 2 - (P ^ 2 - 4 * Q) * lucasU P Q n ^ 2 = 4 * Q ^ n :=
  lucasV_sq_sub_discriminant_mul_lucasU_sq P Q n

/-- Addition-subtraction identity `U_{m + n} = U_m V_n - Q^n U_{m - n}` for `n ≤ m`. -/
theorem lucasU_add_eq_sub (P Q : ℤ) {m n : ℕ} (hnm : n ≤ m) :
    lucasU P Q (m + n) = lucasU P Q m * lucasV P Q n - Q ^ n * lucasU P Q (m - n) := by
  have h := lucasU_add_add_mul_sub P Q hnm
  linear_combination h

/-- Subtraction-index recurrence `U_{m + n} = U_{m + 1} U_n - Q U_m U_{n - 1}` for `1 ≤ n`. -/
theorem lucasU_add_of_pos (P Q : ℤ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    lucasU P Q (m + n) =
      lucasU P Q (m + 1) * lucasU P Q n - Q * lucasU P Q m * lucasU P Q (n - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa only [Nat.add_succ, Nat.succ_sub_one] using lucasU_add_one P Q m r

/-- **Binet formula** (Section 1 of `arXiv:2306.13638v1`): in any field `K`, if `α ≠ β` are the
roots of `X^2 - P X + Q` (`α + β = P` and `α * β = Q`), then `U_n(P, Q) = (α^n - β^n) / (α - β)`. -/
theorem lucasU_eq_div_sub_pow {K : Type*} [Field K] {P Q α β : K} (hne : α ≠ β)
    (hsum : α + β = P) (hprod : α * β = Q) (n : ℕ) :
    lucasU P Q n = (α ^ n - β ^ n) / (α - β) := by
  rw [← hsum, ← hprod, eq_div_iff (sub_ne_zero.mpr hne), mul_comm]
  exact sub_mul_lucasU_eq_sub_pow α β n

/-- **Binet companion formula** (Section 1 of `arXiv:2306.13638v1`): in any commutative ring
`R`, if `α + β = P` and `α * β = Q`, then `V_n(P, Q) = α^n + β^n`. -/
theorem lucasV_eq_add_pow_of_roots {R : Type*} [CommRing R] {P Q α β : R}
    (hsum : α + β = P) (hprod : α * β = Q) (n : ℕ) :
    lucasV P Q n = α ^ n + β ^ n := by
  rw [← hsum, ← hprod]
  exact lucasV_eq_add_pow α β n

/-! ### Strong Divisibility for Coprime `(P, Q)` -/

/-- When `P` and `Q` are coprime, `Q` is coprime to `U_n(P, Q)` for every `n ≥ 1`. -/
theorem isCoprime_lucasU_Q {P Q : ℤ} (hPQ : IsCoprime P Q) {n : ℕ} (hn : 1 ≤ n) :
    IsCoprime (lucasU P Q n) Q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    simp only [lucasU_one]
    exact isCoprime_one_left
  | succ m ih =>
    rw [lucasU_add_two]
    obtain ⟨u, v, huv⟩ := hPQ.mul_left (ih (by omega))
    refine ⟨u, v + u * lucasU P Q m, ?_⟩
    linear_combination huv

/-- When `P` and `Q` are coprime, consecutive terms `U_n(P, Q)` and `U_{n + 1}(P, Q)` are
coprime for every `n : ℕ`. -/
theorem isCoprime_lucasU_succ {P Q : ℤ} (hPQ : IsCoprime P Q) (n : ℕ) :
    IsCoprime (lucasU P Q n) (lucasU P Q (n + 1)) := by
  induction n with
  | zero =>
    simp only [lucasU_zero, zero_add, lucasU_one]
    exact isCoprime_zero_left.mpr isUnit_one
  | succ n ih =>
    rw [lucasU_add_two]
    have hQ : IsCoprime Q (lucasU P Q (n + 1)) := (isCoprime_lucasU_Q hPQ (by omega)).symm
    obtain ⟨u, v, huv⟩ := hQ.mul_left ih
    refine ⟨v + u * P, -u, ?_⟩
    linear_combination huv

private lemma int_gcd_sub_mul_right (a b c : ℤ) :
    Int.gcd a (b - c * a) = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · rw [Int.dvd_gcd_iff]
    refine ⟨Int.gcd_dvd_left a (b - c * a), ?_⟩
    have hd1 : (Int.gcd a (b - c * a) : ℤ) ∣ a := Int.gcd_dvd_left _ _
    have hd2 : (Int.gcd a (b - c * a) : ℤ) ∣ b - c * a := Int.gcd_dvd_right _ _
    convert dvd_add hd2 (dvd_mul_of_dvd_right hd1 c) using 1
    ring
  · rw [Int.dvd_gcd_iff]
    refine ⟨Int.gcd_dvd_left a b, ?_⟩
    have hd1 : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left _ _
    have hd2 : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right _ _
    exact dvd_sub hd2 (dvd_mul_of_dvd_right hd1 c)

private lemma int_gcd_mul_left_of_isCoprime {a b c : ℤ} (hab : IsCoprime a b) :
    Int.gcd a (b * c) = Int.gcd a c := by
  apply Nat.dvd_antisymm
  · rw [Int.dvd_gcd_iff]
    refine ⟨Int.gcd_dvd_left a (b * c), ?_⟩
    set g : ℤ := (Int.gcd a (b * c) : ℤ)
    obtain ⟨x, hx⟩ := (Int.gcd_dvd_left a (b * c) : g ∣ a)
    obtain ⟨y, hy⟩ := (Int.gcd_dvd_right a (b * c) : g ∣ b * c)
    obtain ⟨u, v, huv⟩ := hab
    refine ⟨u * x * c + v * y, ?_⟩
    calc c = (u * a + v * b) * c := by rw [huv, one_mul]
      _ = u * a * c + v * (b * c) := by ring
      _ = u * (g * x) * c + v * (g * y) := by
          rw [hx, show v * (b * c) = v * (g * y) by rw [hy]]
      _ = g * (u * x * c + v * y) := by ring
  · rw [Int.dvd_gcd_iff]
    exact ⟨Int.gcd_dvd_left a c, dvd_mul_of_dvd_right (Int.gcd_dvd_right a c) b⟩

private lemma gcd_lucasU_add_self {P Q : ℤ} (hPQ : IsCoprime P Q) (x r : ℕ) :
    Int.gcd (lucasU P Q x) (lucasU P Q (r + x)) = Int.gcd (lucasU P Q x) (lucasU P Q r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [Nat.add_comm r x, lucasU_add_of_pos P Q x hr]
    have hrew : lucasU P Q (x + 1) * lucasU P Q r - Q * lucasU P Q x * lucasU P Q (r - 1) =
        lucasU P Q (x + 1) * lucasU P Q r - (Q * lucasU P Q (r - 1)) * lucasU P Q x := by
      ring
    rw [hrew, int_gcd_sub_mul_right, int_gcd_mul_left_of_isCoprime (isCoprime_lucasU_succ hPQ x)]

private lemma gcd_lucasU_add_mul_self {P Q : ℤ} (hPQ : IsCoprime P Q) (x r : ℕ) :
    ∀ q : ℕ, Int.gcd (lucasU P Q x) (lucasU P Q (r + x * q)) =
      Int.gcd (lucasU P Q x) (lucasU P Q r)
  | 0 => by simp
  | q + 1 => by
    rw [← gcd_lucasU_add_mul_self hPQ x r q, Nat.mul_succ, ← Nat.add_assoc,
      gcd_lucasU_add_self hPQ]

/-- **Strong divisibility property** (Section 2 of `arXiv:2306.13638v1`): for coprime `P, Q : ℤ`,
`Int.gcd (U_x) (U_y) = (U_{gcd(x, y)}).natAbs`. -/
theorem gcd_lucasU {P Q : ℤ} (hPQ : IsCoprime P Q) (x y : ℕ) :
    Int.gcd (lucasU P Q x) (lucasU P Q y) = (lucasU P Q (Nat.gcd x y)).natAbs := by
  induction x, y using Nat.gcd.induction with
  | H0 y =>
    simp
  | H1 x y _ ih =>
    rw [← Nat.gcd_rec x y] at ih
    conv_lhs => rw [← Nat.mod_add_div y x]
    rw [gcd_lucasU_add_mul_self hPQ x (y % x) (y / x), Int.gcd_comm (lucasU P Q x) _]
    exact ih

/-- Divisibility along index divisibility: if `d ∣ n`, then `U_d(P, Q) ∣ U_n(P, Q)`. -/
theorem lucasU_dvd_of_dvd (P Q : ℤ) {d n : ℕ} (hdn : d ∣ n) :
    lucasU P Q d ∣ lucasU P Q n := by
  obtain ⟨k, rfl⟩ := hdn
  exact lucasU_dvd_lucasU_mul P Q d k

/-- If `P` and `Q` are coprime, `d = Nat.gcd n k`, and `U_d ≠ 0`, then `U_n / U_d` and
`U_k / U_d` are coprime integers. -/
theorem isCoprime_lucasU_div_gcd {P Q : ℤ} (hPQ : IsCoprime P Q) (n k : ℕ)
    (hUd : lucasU P Q (Nat.gcd n k) ≠ 0) :
    IsCoprime (lucasU P Q n / lucasU P Q (Nat.gcd n k))
      (lucasU P Q k / lucasU P Q (Nat.gcd n k)) := by
  set d := Nat.gcd n k
  have hdn : lucasU P Q d ∣ lucasU P Q n := lucasU_dvd_of_dvd P Q (Nat.gcd_dvd_left n k)
  have hdk : lucasU P Q d ∣ lucasU P Q k := lucasU_dvd_of_dvd P Q (Nat.gcd_dvd_right n k)
  have hg : Int.gcd (lucasU P Q n) (lucasU P Q k) = (lucasU P Q d).natAbs := gcd_lucasU hPQ n k
  obtain ⟨a, ha⟩ := hdn
  obtain ⟨b, hb⟩ := hdk
  rw [ha, hb, Int.mul_ediv_cancel_left _ hUd, Int.mul_ediv_cancel_left _ hUd]
  have hg' : Int.gcd (lucasU P Q d * a) (lucasU P Q d * b) = (lucasU P Q d).natAbs := by
    rw [← ha, ← hb, hg]
  rw [Int.gcd_mul_left] at hg'
  have hpos : 0 < (lucasU P Q d).natAbs := Int.natAbs_pos.mpr hUd
  have hab1 : Int.gcd a b = 1 := Nat.eq_of_mul_eq_mul_left hpos (hg'.trans (mul_one _).symm)
  exact Int.isCoprime_iff_gcd_eq_one.mpr hab1

/-! ### Section 3: Lemma 3.1, Lemma 3.2, and Corollary 3.3 -/

/-- Exact quotient recurrence (Equation (2) of `arXiv:2306.13638v1`): for `U_k ≠ 0` and `1 ≤ n`,
`U_{k(n+1)} / U_k = (U_{k n} / U_k) * V_k - Q^k * (U_{k(n-1)} / U_k)`. -/
theorem lucasU_mul_succ_div_eq (P Q : ℤ) {k n : ℕ} (hn : 1 ≤ n)
    (hUk : lucasU P Q k ≠ 0) :
    lucasU P Q (k * (n + 1)) / lucasU P Q k =
      (lucasU P Q (k * n) / lucasU P Q k) * lucasV P Q k -
        Q ^ k * (lucasU P Q (k * (n - 1)) / lucasU P Q k) := by
  apply Int.eq_of_mul_eq_mul_left hUk
  have hdvd1 : lucasU P Q k ∣ lucasU P Q (k * (n + 1)) := lucasU_dvd_lucasU_mul P Q k (n + 1)
  have hdvd0 : lucasU P Q k ∣ lucasU P Q (k * n) := lucasU_dvd_lucasU_mul P Q k n
  have hdvd_prev : lucasU P Q k ∣ lucasU P Q (k * (n - 1)) := lucasU_dvd_lucasU_mul P Q k (n - 1)
  rw [Int.mul_ediv_cancel' hdvd1, mul_sub, ← mul_assoc, Int.mul_ediv_cancel' hdvd0,
    mul_left_comm (lucasU P Q k), Int.mul_ediv_cancel' hdvd_prev]
  have hle : k ≤ k * n := Nat.le_mul_of_pos_right k hn
  have hidx1 : k * (n + 1) = k * n + k := by ring
  have hidx2 : k * (n - 1) = k * n - k := by rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hidx1, hidx2]
  exact lucasU_add_eq_sub P Q hle

/-- **Lemma 3.1** of `arXiv:2306.13638v1`: for `U_k ≠ 0`,
- if `n` is odd, `U_{k n} / U_k ≡ n * Q^{k(n-1)/2} [ZMOD U_k]`,
- if `n` is even, `U_{k n} / U_k ≡ n * U_{k+1} * Q^{k(n-2)/2} [ZMOD U_k]`. -/
theorem lucasU_mul_div_modEq (P Q : ℤ) (k : ℕ) (hUk : lucasU P Q k ≠ 0) (n : ℕ) :
    (Odd n →
      lucasU P Q (k * n) / lucasU P Q k ≡ (n : ℤ) * Q ^ (k * (n - 1) / 2) [ZMOD lucasU P Q k]) ∧
    (Even n →
      lucasU P Q (k * n) / lucasU P Q k ≡
        (n : ℤ) * lucasU P Q (k + 1) * Q ^ (k * (n - 2) / 2) [ZMOD lucasU P Q k]) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
    simp
  | one =>
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
    simp [Int.ediv_self hUk]
  | more n ih0 ih1 =>
    have hVk : lucasV P Q k ≡ 2 * lucasU P Q (k + 1) [ZMOD lucasU P Q k] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨P, ?_⟩
      have := lucasV_eq_two_mul_lucasU_succ_sub P Q k
      linarith
    have hVk_sq : lucasV P Q k ^ 2 ≡ 4 * Q ^ k [ZMOD lucasU P Q k] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(P ^ 2 - 4 * Q) * lucasU P Q k, ?_⟩
      have := lucasV_sq_sub_disc_mul_lucasU_sq P Q k
      linarith
    have hrec : lucasU P Q (k * (n + 2)) / lucasU P Q k =
        (lucasU P Q (k * (n + 1)) / lucasU P Q k) * lucasV P Q k -
          Q ^ k * (lucasU P Q (k * n) / lucasU P Q k) := by
      simpa using lucasU_mul_succ_div_eq P Q (by omega : 1 ≤ n + 1) hUk
    refine ⟨fun hodd2 ↦ ?_, fun heven2 ↦ ?_⟩
    · have hodd0 : Odd n := by
        obtain ⟨m, hm⟩ := hodd2
        exact ⟨m - 1, by omega⟩
      have heven1 : Even (n + 1) := by
        obtain ⟨m, hm⟩ := hodd0
        exact ⟨m + 1, by omega⟩
      have hq1 := ih1.2 heven1
      have hq0 := ih0.1 hodd0
      obtain ⟨m, rfl⟩ := hodd0
      have hexp1 : k * (2 * m + 1 + 1 - 2) / 2 = k * m := by
        have : 2 * m + 1 + 1 - 2 = 2 * m := by omega
        rw [this, show k * (2 * m) = 2 * (k * m) by ring, Nat.mul_div_cancel_left _ (by decide)]
      have hexp0 : k * (2 * m + 1 - 1) / 2 = k * m := by
        have : 2 * m + 1 - 1 = 2 * m := by omega
        rw [this, show k * (2 * m) = 2 * (k * m) by ring, Nat.mul_div_cancel_left _ (by decide)]
      have hexp2 : k * (2 * m + 1 + 2 - 1) / 2 = k + k * m := by
        have : 2 * m + 1 + 2 - 1 = 2 * (m + 1) := by omega
        rw [this, show k * (2 * (m + 1)) = 2 * (k + k * m) by ring,
          Nat.mul_div_cancel_left _ (by decide)]
      rw [hexp1] at hq1
      rw [hexp0] at hq0
      rw [hrec, hexp2, pow_add]
      have hmul1 : (lucasU P Q (k * (2 * m + 1 + 1)) / lucasU P Q k) * lucasV P Q k ≡
          ((2 * m + 1 + 1 : ℕ) : ℤ) * lucasU P Q (k + 1) * Q ^ (k * m) * lucasV P Q k
            [ZMOD lucasU P Q k] := hq1.mul_right _
      have hterm1 : ((2 * m + 1 + 1 : ℕ) : ℤ) * lucasU P Q (k + 1) * Q ^ (k * m) * lucasV P Q k ≡
          ((m + 1 : ℤ) * Q ^ (k * m)) * (lucasV P Q k ^ 2) [ZMOD lucasU P Q k] := by
        have hring : ((2 * m + 1 + 1 : ℕ) : ℤ) * lucasU P Q (k + 1) * Q ^ (k * m) * lucasV P Q k =
            ((m + 1 : ℤ) * Q ^ (k * m)) * ((2 * lucasU P Q (k + 1)) * lucasV P Q k) := by
          push_cast; ring
        rw [hring, sq]
        exact (hVk.symm.mul_right (lucasV P Q k)).mul_left _
      have hterm2 : ((m + 1 : ℤ) * Q ^ (k * m)) * (lucasV P Q k ^ 2) ≡
          ((m + 1 : ℤ) * Q ^ (k * m)) * (4 * Q ^ k) [ZMOD lucasU P Q k] :=
        hVk_sq.mul_left _
      have hsub := (hmul1.trans (hterm1.trans hterm2)).sub (hq0.mul_left (Q ^ k))
      have hfinal : ((m + 1 : ℤ) * Q ^ (k * m)) * (4 * Q ^ k) -
          Q ^ k * (((2 * m + 1 : ℕ) : ℤ) * Q ^ (k * m)) =
          ((2 * m + 1 + 2 : ℕ) : ℤ) * (Q ^ k * Q ^ (k * m)) := by
        push_cast; ring
      rwa [hfinal] at hsub
    · have heven0 : Even n := by
        obtain ⟨m, hm⟩ := heven2
        exact ⟨m - 1, by omega⟩
      have hodd1 : Odd (n + 1) := heven0.add_one
      have hq1 := ih1.1 hodd1
      have hq0 := ih0.2 heven0
      obtain ⟨m, rfl⟩ := heven0
      have hexp1 : k * (m + m + 1 - 1) / 2 = k * m := by
        have : m + m + 1 - 1 = 2 * m := by omega
        rw [this, show k * (2 * m) = 2 * (k * m) by ring, Nat.mul_div_cancel_left _ (by decide)]
      rw [hexp1] at hq1
      rcases eq_or_ne m 0 with rfl | hm0
      · dsimp only [Nat.add_zero] at hq0 hq1 ⊢
        simp only [zero_add, tsub_self, Nat.mul_zero, Nat.zero_div, pow_zero, mul_one] at hq0 hq1 ⊢
        rw [hrec]
        have h1 : (lucasU P Q (k * 1) / lucasU P Q k) * lucasV P Q k ≡
            1 * (2 * lucasU P Q (k + 1)) [ZMOD lucasU P Q k] := by
          simpa using hq1.mul hVk
        have hsub := h1.sub (hq0.mul_left (Q ^ k))
        simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, one_mul] at hsub
        simpa only [Nat.add_zero, zero_add, Nat.mul_zero, Nat.cast_ofNat] using hsub
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hr1 : r.succ = r + 1 := rfl
        rw [hr1] at hq0 hq1 ⊢
        have hexp0 : k * (r + 1 + (r + 1) - 2) / 2 = k * r := by
          have : r + 1 + (r + 1) - 2 = 2 * r := by omega
          rw [this, show k * (2 * r) = 2 * (k * r) by ring, Nat.mul_div_cancel_left _ (by decide)]
        have hexp2 : k * (r + 1 + (r + 1) + 2 - 2) / 2 = k + k * r := by
          have : r + 1 + (r + 1) + 2 - 2 = 2 * (r + 1) := by omega
          rw [this, show k * (2 * (r + 1)) = 2 * (k + k * r) by ring,
            Nat.mul_div_cancel_left _ (by decide)]
        rw [hexp0] at hq0
        rw [hrec, hexp2, pow_add]
        have h1 := hq1.mul hVk
        have hsub := h1.sub (hq0.mul_left (Q ^ k))
        have hfinal : ((r + 1 + (r + 1) + 1 : ℕ) : ℤ) * Q ^ (k * (r + 1)) *
              (2 * lucasU P Q (k + 1)) -
            Q ^ k * (((r + 1 + (r + 1) : ℕ) : ℤ) * lucasU P Q (k + 1) * Q ^ (k * r)) =
            ((r + 1 + (r + 1) + 2 : ℕ) : ℤ) * lucasU P Q (k + 1) * (Q ^ k * Q ^ (k * r)) := by
          have hpow : Q ^ (k * (r + 1)) = Q ^ k * Q ^ (k * r) := by
            rw [← pow_add, show k * (r + 1) = k + k * r by ring]
          rw [hpow]
          push_cast
          ring
        rwa [hfinal] at hsub

/-- Step recurrence (Equation (5) of `arXiv:2306.13638v1`): for all `k, n : ℕ`,
`U_{k(n+2)+1} ≡ Q^k * U_{k n + 1} [ZMOD U_k]`. -/
theorem lucasU_mul_add_two_add_one_modEq (P Q : ℤ) (k n : ℕ) :
    lucasU P Q (k * (n + 2) + 1) ≡ Q ^ k * lucasU P Q (k * n + 1) [ZMOD lucasU P Q k] := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.mul_zero, zero_add, lucasU_one, mul_one]
    have hidx : k * 2 + 1 = (k + 1) + k := by ring
    rw [hidx, lucasU_add_eq_sub P Q (by omega : k ≤ k + 1), Nat.add_sub_cancel_left,
      lucasU_one, mul_one, lucasV_eq_two_mul_lucasU_succ_sub P Q k]
    rw [Int.modEq_iff_dvd]
    have hcass := lucasU_sq_sub_mul P Q k
    refine ⟨P * lucasU P Q (k + 1) - 2 * lucasU P Q (k + 2), ?_⟩
    linear_combination -2 * hcass
  · have hle : k + 1 ≤ k * (n + 1) := by
      calc k + 1 ≤ k + k := by omega
        _ = k * 2 := by ring
        _ ≤ k * (n + 1) := Nat.mul_le_mul_left k (by omega)
    have hidx1 : k * (n + 2) + 1 = k * (n + 1) + (k + 1) := by ring
    rw [hidx1, lucasU_add_eq_sub P Q hle]
    have hdvd1 : lucasU P Q k ∣ lucasU P Q (k * (n + 1)) := lucasU_dvd_lucasU_mul P Q k (n + 1)
    have hsub : k * (n + 1) - (k + 1) = k * n - 1 := by
      have : k * (n + 1) = k * n + k := by ring
      omega
    rw [hsub]
    have hstep1 : lucasU P Q (k * (n + 1)) * lucasV P Q (k + 1) -
        Q ^ (k + 1) * lucasU P Q (k * n - 1) ≡
        -Q ^ (k + 1) * lucasU P Q (k * n - 1) [ZMOD lucasU P Q k] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨c, hc⟩ := hdvd1
      exact ⟨-c * lucasV P Q (k + 1), by rw [hc]; ring⟩
    refine hstep1.trans ?_
    rw [Int.modEq_iff_dvd]
    have hkn_pos : 1 ≤ k * n := Nat.mul_pos hk (Nat.one_le_iff_ne_zero.mpr hn0)
    have hrec : lucasU P Q (k * n + 1) =
        P * lucasU P Q (k * n) - Q * lucasU P Q (k * n - 1) := by
      have := lucasU_add_two P Q (k * n - 1)
      have h1 : k * n - 1 + 2 = k * n + 1 := by omega
      have h2 : k * n - 1 + 1 = k * n := by omega
      rwa [h1, h2] at this
    obtain ⟨c, hc⟩ := lucasU_dvd_lucasU_mul P Q k n
    refine ⟨Q ^ k * P * c, ?_⟩
    rw [hrec, hc, pow_succ]
    ring

/-- **Lemma 3.2** of `arXiv:2306.13638v1`: for all `k, n : ℕ`,
- if `n` is odd, `U_{k n + 1} ≡ U_{k+1} * Q^{k(n-1)/2} [ZMOD U_k]`,
- if `n` is even, `U_{k n + 1} ≡ Q^{k n / 2} [ZMOD U_k]`. -/
theorem lucasU_mul_add_one_modEq (P Q : ℤ) (k n : ℕ) :
    (Odd n → lucasU P Q (k * n + 1) ≡ lucasU P Q (k + 1) * Q ^ (k * (n - 1) / 2)
      [ZMOD lucasU P Q k]) ∧
    (Even n → lucasU P Q (k * n + 1) ≡ Q ^ (k * n / 2) [ZMOD lucasU P Q k]) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
    simp
  | one =>
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
    simp
  | more n ih0 ih1 =>
    have hstep := lucasU_mul_add_two_add_one_modEq P Q k n
    refine ⟨fun hodd2 ↦ ?_, fun heven2 ↦ ?_⟩
    · have hodd0 : Odd n := by
        obtain ⟨m, hm⟩ := hodd2
        exact ⟨m - 1, by omega⟩
      have h0 := ih0.1 hodd0
      obtain ⟨m, rfl⟩ := hodd0
      have hexp0 : k * (2 * m + 1 - 1) / 2 = k * m := by
        have : 2 * m + 1 - 1 = 2 * m := by omega
        rw [this, show k * (2 * m) = 2 * (k * m) by ring, Nat.mul_div_cancel_left _ (by decide)]
      have hexp2 : k * (2 * m + 1 + 2 - 1) / 2 = k + k * m := by
        have : 2 * m + 1 + 2 - 1 = 2 * (m + 1) := by omega
        rw [this, show k * (2 * (m + 1)) = 2 * (k + k * m) by ring,
          Nat.mul_div_cancel_left _ (by decide)]
      rw [hexp0] at h0
      rw [hexp2, pow_add]
      have hmul := hstep.trans (h0.mul_left (Q ^ k))
      have hfinal : Q ^ k * (lucasU P Q (k + 1) * Q ^ (k * m)) =
          lucasU P Q (k + 1) * (Q ^ k * Q ^ (k * m)) := by ring
      rwa [hfinal] at hmul
    · have heven0 : Even n := by
        obtain ⟨m, hm⟩ := heven2
        exact ⟨m - 1, by omega⟩
      have h0 := ih0.2 heven0
      obtain ⟨m, rfl⟩ := heven0
      have hexp0 : k * (m + m) / 2 = k * m := by
        rw [show k * (m + m) = 2 * (k * m) by ring, Nat.mul_div_cancel_left _ (by decide)]
      have hexp2 : k * (m + m + 2) / 2 = k + k * m := by
        rw [show k * (m + m + 2) = 2 * (k + k * m) by ring, Nat.mul_div_cancel_left _ (by decide)]
      rw [hexp0] at h0
      rw [hexp2, pow_add]
      exact hstep.trans (h0.mul_left (Q ^ k))

/-- **Corollary 3.3 (Equation (6))** of `arXiv:2306.13638v1`: unified congruence for
`U_{k n} / U_k` modulo `U_k` using `parityBit n`. -/
theorem lucasU_mul_div_modEq_parityBit (P Q : ℤ) (k : ℕ) (hUk : lucasU P Q k ≠ 0)
    (n : ℕ) :
    lucasU P Q (k * n) / lucasU P Q k ≡
      (n : ℤ) * lucasU P Q (k + 1) ^ parityBit n * Q ^ (k * (n - parityBit n - 1) / 2)
        [ZMOD lucasU P Q k] := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [parityBit_of_even heven, pow_one]
    exact (lucasU_mul_div_modEq P Q k hUk n).2 heven
  · rw [parityBit_of_odd hodd, pow_zero, mul_one, tsub_zero]
    exact (lucasU_mul_div_modEq P Q k hUk n).1 hodd

/-- **Corollary 3.3 (Equation (7))** of `arXiv:2306.13638v1`: unified congruence for `U_{k n + 1}`
modulo `U_k` using `parityBit n`. -/
theorem lucasU_mul_add_one_modEq_parityBit (P Q : ℤ) (k n : ℕ) :
    lucasU P Q (k * n + 1) ≡
      lucasU P Q (k + 1) ^ (1 - parityBit n) * Q ^ (k * (n + parityBit n - 1) / 2)
        [ZMOD lucasU P Q k] := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [parityBit_of_even heven, tsub_self, pow_zero, one_mul, Nat.add_sub_cancel]
    exact (lucasU_mul_add_one_modEq P Q k n).2 heven
  · rw [parityBit_of_odd hodd, tsub_zero, pow_one, add_zero]
    exact (lucasU_mul_add_one_modEq P Q k n).1 hodd

/-! ### Applications of Corollary 3.3 (Law of Repetition & Shifted Congruence) -/

/-- First application of Corollary 3.3 (`arXiv:2306.13638v1`, Section 3):
`U_{k n} ≡ U_k * n * (U_{k+1})^{a(n)} * Q^{k(n - a(n) - 1)/2} [ZMOD U_k^2]`. -/
theorem lucasU_mul_modEq_sq (P Q : ℤ) (k : ℕ) (hUk : lucasU P Q k ≠ 0) (n : ℕ) :
    lucasU P Q (k * n) ≡
      lucasU P Q k * ((n : ℤ) * lucasU P Q (k + 1) ^ parityBit n *
        Q ^ (k * (n - parityBit n - 1) / 2)) [ZMOD lucasU P Q k ^ 2] := by
  have h := lucasU_mul_div_modEq_parityBit P Q k hUk n
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨c, hc⟩ := h
  have hdvd : lucasU P Q k ∣ lucasU P Q (k * n) := lucasU_dvd_lucasU_mul P Q k n
  refine ⟨c, ?_⟩
  calc
    lucasU P Q k * ((n : ℤ) * lucasU P Q (k + 1) ^ parityBit n *
          Q ^ (k * (n - parityBit n - 1) / 2)) - lucasU P Q (k * n)
      = lucasU P Q k * ((n : ℤ) * lucasU P Q (k + 1) ^ parityBit n *
          Q ^ (k * (n - parityBit n - 1) / 2) - lucasU P Q (k * n) / lucasU P Q k) := by
        rw [mul_sub, Int.mul_ediv_cancel' hdvd]
    _ = lucasU P Q k * (lucasU P Q k * c) := by rw [hc]
    _ = lucasU P Q k ^ 2 * c := by ring

/-- **Law of repetition** (Section 3 of `arXiv:2306.13638v1`): for `1 ≤ i`, if
`(n : ℤ)^i ∣ U_k(P, Q)`, then `(n : ℤ)^(i + 1) ∣ U_{k n}(P, Q)`. -/
theorem pow_succ_dvd_lucasU_mul (P Q : ℤ) {k n i : ℕ} (hi : 1 ≤ i)
    (hUk : lucasU P Q k ≠ 0) (hdvd : (n : ℤ) ^ i ∣ lucasU P Q k) :
    (n : ℤ) ^ (i + 1) ∣ lucasU P Q (k * n) := by
  have hmod := lucasU_mul_modEq_sq P Q k hUk n
  rw [Int.modEq_iff_dvd] at hmod
  obtain ⟨c, hc⟩ := hmod
  have heq : lucasU P Q (k * n) =
      lucasU P Q k * ((n : ℤ) * lucasU P Q (k + 1) ^ parityBit n *
        Q ^ (k * (n - parityBit n - 1) / 2)) - lucasU P Q k ^ 2 * c := by linarith
  rw [heq, pow_succ]
  refine dvd_sub ?_ ?_
  · obtain ⟨m, hm⟩ := hdvd
    exact ⟨m * lucasU P Q (k + 1) ^ parityBit n * Q ^ (k * (n - parityBit n - 1) / 2), by
      rw [hm]; ring⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hpow : (n : ℤ) ^ (j + 1) * (n : ℤ) ∣ lucasU P Q k ^ 2 := by
      have hdvd2 : ((n : ℤ) ^ (j + 1)) ^ 2 ∣ lucasU P Q k ^ 2 := pow_dvd_pow_of_dvd hdvd 2
      refine dvd_trans ?_ hdvd2
      rw [sq]
      exact mul_dvd_mul_left _ (dvd_pow_self (n : ℤ) (Nat.succ_ne_zero j))
    exact dvd_mul_of_dvd_left hpow c

/-- Second application of Corollary 3.3 (`arXiv:2306.13638v1`, Section 3): for all `k, n, r : ℕ`,
`U_{k n + r} ≡ U_r * (U_{k+1})^{1 - a(n)} * Q^{k(n + a(n) - 1)/2} [ZMOD U_k]`. -/
theorem lucasU_mul_add_modEq (P Q : ℤ) (k n r : ℕ) :
    lucasU P Q (k * n + r) ≡
      lucasU P Q r * lucasU P Q (k + 1) ^ (1 - parityBit n) *
        Q ^ (k * (n + parityBit n - 1) / 2) [ZMOD lucasU P Q k] := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [add_zero, lucasU_zero, zero_mul]
    exact Int.modEq_zero_iff_dvd.mpr (lucasU_dvd_lucasU_mul P Q k n)
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
  rw [lucasU_add_of_pos P Q (k * n) hr]
  have hdvd : lucasU P Q k ∣ lucasU P Q (k * n) := lucasU_dvd_lucasU_mul P Q k n
  have h1 : lucasU P Q (k * n + 1) * lucasU P Q r -
      Q * lucasU P Q (k * n) * lucasU P Q (r - 1) ≡
      lucasU P Q (k * n + 1) * lucasU P Q r [ZMOD lucasU P Q k] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨Q * c * lucasU P Q (r - 1), by rw [hc]; ring⟩
  refine h1.trans ?_
  have h2 := (lucasU_mul_add_one_modEq_parityBit P Q k n).mul_right (lucasU P Q r)
  have hfinal : lucasU P Q (k + 1) ^ (1 - parityBit n) *
      Q ^ (k * (n + parityBit n - 1) / 2) * lucasU P Q r =
      lucasU P Q r * lucasU P Q (k + 1) ^ (1 - parityBit n) *
        Q ^ (k * (n + parityBit n - 1) / 2) := by ring
  rwa [hfinal] at h2

end Papers.arxiv_2306_13638
