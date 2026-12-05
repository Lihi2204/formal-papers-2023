module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anitha G, P Vanchinathan, "Involutary
   pemutations over finite fields given by trinomials and quadrinomials", arXiv:2311.14240v1,
   https://arxiv.org/abs/2311.14240v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14240.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Quadrinomial Involutions with Restricted Coefficients

This module formalizes the second half of Section 4 (`\label{t7}`, `\label{t8}`, and the
cycle-type remark) of Anitha G and P Vanchinathan, *Involutary pemutations over finite fields
given by trinomials and quadrinomials* (`arXiv:2311.14240v1`):

1. **CRT decomposition $F^\times = \{g^{ni + mj} : 0 \le i < m,\, 0 \le j < n\}$**:
   when $n m = |F| - 1$ with $\gcd(m, n) = 1$, $m$ odd, and $n = 2k$, every nonzero element of $F$
   has a unique representation $g^{ni + mj}$ with $i < m$ and $j < n$, and
   $(g^{ni + mj})^{km} = (-1)^j$.
2. **First restricted-coefficient quadrinomial (`restrictedQuadrinomial1`,
   Theorem 6 / `\label{t7}`)**:
   for $t \ge 1$ with $t m \equiv 2 \pmod k$ and $k \ge 2$,
   $f_1(X) = \frac{1}{2}(X^{(k+t)m - 1} - X^{km + 1} + X^{tm - 1} + X)$ acts on $g^{ni + mj}$ as
   $g^{mj}$ when $i = 0$, $g^{ni + mj}$ when $i > 0$ and $j$ is odd, and $g^{-ni + mj}$ when
   $i > 0$ and $j$ is even, hence is an involution over $F$.
3. **Four congruence families (`restrictedQuadrinomial2NegOne`, `restrictedQuadrinomial2PosOne`,
   `restrictedQuadrinomial2PosTwo`, `restrictedQuadrinomial2NegTwo`, Theorem 7 / `\label{t8}`)**:
   for $k \ge 3$ and $m \equiv -1, 1, 2, -2 \pmod k$, each corresponding quadrinomial sends
   $0 \mapsto 0$, fixes $g^{ni + mj}$ when $i = 0$ or $j$ is even, and sends $g^{ni + mj} \mapsto
   g^{-ni + mj}$ when $i > 0$ and $j$ is odd, hence is an involution over $F$.
4. **Fixed-point count and cycle type (Section 4 Remark, lines 531–533)**:
   every involution in Theorems 6 and 7 has $(n(m + 1) + 2) / 2$ fixed points and cycle type
   $2^{n(m - 1)/4} + 1^{(n(m + 1) + 2)/2}$.

## Main declarations

- `restrictedQuadrinomial1`, `restrictedQuadrinomial1_def`,
  `eval_restrictedQuadrinomial1_pow`, `isInvolutivePoly_restrictedQuadrinomial1`,
  `isPermutation_restrictedQuadrinomial1`, `cycleType_restrictedQuadrinomial1`:
  Theorem 6 (`\label{t7}`) and its cycle structure.
- `restrictedQuadrinomial2NegOne`, `restrictedQuadrinomial2PosOne`,
  `restrictedQuadrinomial2PosTwo`, `restrictedQuadrinomial2NegTwo`: the four quadrinomial families
  of Theorem 7 (`\label{t8}`).
- `isInvolutivePoly_restrictedQuadrinomial2NegOne`,
  `isInvolutivePoly_restrictedQuadrinomial2PosOne`,
  `isInvolutivePoly_restrictedQuadrinomial2PosTwo`,
  `isInvolutivePoly_restrictedQuadrinomial2NegTwo`, and their `isPermutation_*` and `cycleType_*`
  counterparts: involutivity and cycle structure for all four branches of Theorem 7 (`\label{t8}`).

## Source correspondence

- `main.tex`:
  - Section 4, Theorem 6 (`\label{t7}`, lines 411–468): `restrictedQuadrinomial1`,
    `eval_restrictedQuadrinomial1_pow`, `isInvolutivePoly_restrictedQuadrinomial1`.
  - Section 4, Theorem 7 (`\label{t8}`, lines 470–530): `restrictedQuadrinomial2NegOne`,
    `restrictedQuadrinomial2PosOne`, `restrictedQuadrinomial2PosTwo`,
    `restrictedQuadrinomial2NegTwo`, and `isInvolutivePoly_restrictedQuadrinomial2*`.
  - Section 4, Remark (lines 531–533): `cycleType_restrictedQuadrinomial1`,
    `cycleType_restrictedQuadrinomial2NegOne`, `cycleType_restrictedQuadrinomial2PosOne`,
    `cycleType_restrictedQuadrinomial2PosTwo`, `cycleType_restrictedQuadrinomial2NegTwo`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2311_14240

section Definitions

variable (F : Type*) [Field F]

/-- The restricted-coefficient quadrinomial
$f_1(X) = \frac{1}{2}(X^{(k+t)m - 1} - X^{km + 1} + X^{tm - 1} + X)$ of Theorem 6 (`\label{t7}`). -/
noncomputable def restrictedQuadrinomial1 (m k t : ℕ) : F[X] :=
  C (2 : F)⁻¹ * (X ^ ((k + t) * m - 1) - X ^ (k * m + 1) + X ^ (t * m - 1) + X)

/-- Definitional unfolding of `restrictedQuadrinomial1`. -/
theorem restrictedQuadrinomial1_def (m k t : ℕ) :
    restrictedQuadrinomial1 F m k t =
      C (2 : F)⁻¹ * (X ^ ((k + t) * m - 1) - X ^ (k * m + 1) + X ^ (t * m - 1) + X) :=
  rfl

/-- Branch 1 of Theorem 7 (`\label{t8}`, $m \equiv -1 \pmod k$):
$\frac{1}{2}(X^{(2k - 2)m - 1} + X^{km + 1} - X^{(k - 2)m - 1} + X)$. -/
noncomputable def restrictedQuadrinomial2NegOne (m k : ℕ) : F[X] :=
  C (2 : F)⁻¹ * (X ^ ((2 * k - 2) * m - 1) + X ^ (k * m + 1) - X ^ ((k - 2) * m - 1) + X)

/-- Definitional unfolding of `restrictedQuadrinomial2NegOne`. -/
theorem restrictedQuadrinomial2NegOne_def (m k : ℕ) :
    restrictedQuadrinomial2NegOne F m k =
      C (2 : F)⁻¹ * (X ^ ((2 * k - 2) * m - 1) + X ^ (k * m + 1) - X ^ ((k - 2) * m - 1) + X) :=
  rfl

/-- Branch 2 of Theorem 7 (`\label{t8}`, $m \equiv 1 \pmod k$, sign-corrected):
$\frac{1}{2}(-X^{(k + 2)m - 1} + X^{km + 1} + X^{2m - 1} + X)$. -/
noncomputable def restrictedQuadrinomial2PosOne (m k : ℕ) : F[X] :=
  C (2 : F)⁻¹ * (-X ^ ((k + 2) * m - 1) + X ^ (k * m + 1) + X ^ (2 * m - 1) + X)

/-- Definitional unfolding of `restrictedQuadrinomial2PosOne`. -/
theorem restrictedQuadrinomial2PosOne_def (m k : ℕ) :
    restrictedQuadrinomial2PosOne F m k =
      C (2 : F)⁻¹ * (-X ^ ((k + 2) * m - 1) + X ^ (k * m + 1) + X ^ (2 * m - 1) + X) :=
  rfl

/-- Branch 3 of Theorem 7 (`\label{t8}`, $m \equiv 2 \pmod k$):
$\frac{1}{2}(X^{(k + 1)m - 1} + X^{km + 1} - X^{m - 1} + X)$. -/
noncomputable def restrictedQuadrinomial2PosTwo (m k : ℕ) : F[X] :=
  C (2 : F)⁻¹ * (X ^ ((k + 1) * m - 1) + X ^ (k * m + 1) - X ^ (m - 1) + X)

/-- Definitional unfolding of `restrictedQuadrinomial2PosTwo`. -/
theorem restrictedQuadrinomial2PosTwo_def (m k : ℕ) :
    restrictedQuadrinomial2PosTwo F m k =
      C (2 : F)⁻¹ * (X ^ ((k + 1) * m - 1) + X ^ (k * m + 1) - X ^ (m - 1) + X) :=
  rfl

/-- Branch 4 of Theorem 7 (`\label{t8}`, $m \equiv -2 \pmod k$):
$\frac{1}{2}(-X^{(2k - 1)m - 1} + X^{km + 1} + X^{(k - 1)m - 1} + X)$. -/
noncomputable def restrictedQuadrinomial2NegTwo (m k : ℕ) : F[X] :=
  C (2 : F)⁻¹ * (-X ^ ((2 * k - 1) * m - 1) + X ^ (k * m + 1) + X ^ ((k - 1) * m - 1) + X)

/-- Definitional unfolding of `restrictedQuadrinomial2NegTwo`. -/
theorem restrictedQuadrinomial2NegTwo_def (m k : ℕ) :
    restrictedQuadrinomial2NegTwo F m k =
      C (2 : F)⁻¹ * (-X ^ ((2 * k - 1) * m - 1) + X ^ (k * m + 1) + X ^ ((k - 1) * m - 1) + X) :=
  rfl

end Definitions

section Proofs

variable {F : Type*} [Field F] [Finite F]

private lemma two_le_mul_of_pos {a m : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m) : 2 ≤ a * m :=
  le_trans ha (Nat.le_mul_of_pos_right a hm)

private lemma two_le_mul_of_mod_two {t m k : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (ht_pos : 1 ≤ t)
    (ht : (t * m) % k = 2 % k) :
    2 ≤ t * m := by
  have h1 : 1 ≤ t * m := Nat.mul_pos ht_pos hm
  by_contra hlt
  have htm1 : t * m = 1 := by omega
  rw [htm1] at ht
  rcases eq_or_lt_of_le hk with rfl | hk3
  · simp at ht
  · rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt (by omega : 2 < k)] at ht
    omega

private lemma two_ne_zero_of_even_sub_one {m k n : ℕ} (hnm : n * m = Nat.card F - 1)
    (hn : n = 2 * k) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (2 : F) ≠ 0 := by
  have hpos : 0 < Nat.card F := Nat.card_pos
  have hkm : 1 ≤ k * m := Nat.mul_pos hk hm
  have hnm2 : n * m = 2 * (k * m) := by rw [hn]; ring
  have hcard : Nat.card F = 2 * (k * m) + 1 := by omega
  intro h2
  have hord : addOrderOf (1 : F) ∣ 2 :=
    addOrderOf_dvd_of_nsmul_eq_zero (by simpa using h2)
  have hne1' : addOrderOf (1 : F) ≠ 1 := by simp
  have hdvd_card : addOrderOf (1 : F) ∣ Nat.card F := addOrderOf_dvd_natCard (1 : F)
  have hord2 : addOrderOf (1 : F) = 2 := by
    have hle' := Nat.le_of_dvd (by decide) hord
    have hne0' : addOrderOf (1 : F) ≠ 0 := by
      intro h0
      rw [h0] at hord
      exact absurd hord (by decide)
    omega
  rw [hord2, hcard] at hdvd_card
  omega

private lemma pow_k_mul_m_eq_neg_one {g : Fˣ} (hg : IsGenerator g) {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (g : F) ^ (k * m) = -1 := by
  have hprim := isGenerator_iff_isPrimitiveRoot.mp hg
  have hsq : ((g : F) ^ (k * m)) ^ 2 = 1 := by
    rw [← pow_mul, show k * m * 2 = n * m by rw [hn]; ring, hnm]
    exact hprim.pow_eq_one
  have hne : (g : F) ^ (k * m) ≠ 1 := by
    intro h1
    have hdvd := hprim.dvd_of_pow_eq_one (k * m) h1
    have hpos : 0 < k * m := Nat.mul_pos hk hm
    have hle := Nat.le_of_dvd hpos hdvd
    have hnm_eq : n * m = 2 * (k * m) := by rw [hn]; ring
    omega
  exact (sq_eq_one_iff.mp hsq).resolve_left hne

private lemma pow_k_mul_m_pow_lin {g : Fˣ} (hg : IsGenerator g) {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 1 ≤ k) (hm : Odd m) (i j : ℕ) :
    ((g : F) ^ (k * m)) ^ (n * i + m * j) = (-1 : F) ^ j := by
  rw [pow_k_mul_m_eq_neg_one hg hnm hn hk hm.pos]
  rw [pow_add, pow_mul, pow_mul]
  have heven_n : ((-1 : F) ^ n) ^ i = 1 := by
    rw [hn, pow_mul]
    norm_num
  have hodd_m : (-1 : F) ^ m = -1 := hm.neg_one_pow
  rw [heven_n, one_mul, hodd_m]

private lemma g_pow_crt_inj {g : Fˣ} (hg : IsGenerator g) {m n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hcop : Nat.Coprime m n)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ < m) (hi₂ : i₂ < m) (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (heq : (g : F) ^ (n * i₁ + m * j₁) = (g : F) ^ (n * i₂ + m * j₂)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hprim := isGenerator_iff_isPrimitiveRoot.mp hg
  have hord : orderOf g = n * m := by
    rw [← orderOf_units, hprim.eq_orderOf.symm, hnm]
  have heq_u : g ^ (n * i₁ + m * j₁) = g ^ (n * i₂ + m * j₂) := by
    ext
    simpa using heq
  have hcong : n * i₁ + m * j₁ ≡ n * i₂ + m * j₂ [MOD n * m] := by
    rw [← hord]
    exact pow_eq_pow_iff_modEq.mp heq_u
  have hmod_m : n * i₁ ≡ n * i₂ [MOD m] := by
    have h1 := hcong.of_dvd (dvd_mul_left m n)
    have h2 : n * i₁ + m * j₁ ≡ n * i₁ [MOD m] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    have h3 : n * i₂ + m * j₂ ≡ n * i₂ [MOD m] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    exact h2.symm.trans (h1.trans h3)
  have hmod_n : m * j₁ ≡ m * j₂ [MOD n] := by
    have h1 := hcong.of_dvd (dvd_mul_right n m)
    have h2 : n * i₁ + m * j₁ ≡ m * j₁ [MOD n] := by
      rw [Nat.ModEq, Nat.mul_add_mod_self_left]
    have h3 : n * i₂ + m * j₂ ≡ m * j₂ [MOD n] := by
      rw [Nat.ModEq, Nat.mul_add_mod_self_left]
    exact h2.symm.trans (h1.trans h3)
  have hi_eq : i₁ = i₂ := by
    rcases le_total i₁ i₂ with hle | hle
    · have hdvd : m ∣ n * (i₂ - i₁) := by
        rw [Nat.mul_sub_left_distrib]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left n hle)).mp hmod_m
      obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_left hdvd
      cases c with
      | zero => simp at hc; omega
      | succ c =>
          have : m ≤ m * (c + 1) := Nat.le_mul_of_pos_right m (by omega)
          omega
    · have hdvd : m ∣ n * (i₁ - i₂) := by
        rw [Nat.mul_sub_left_distrib]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left n hle)).mp hmod_m.symm
      obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_left hdvd
      cases c with
      | zero => simp at hc; omega
      | succ c =>
          have : m ≤ m * (c + 1) := Nat.le_mul_of_pos_right m (by omega)
          omega
  have hj_eq : j₁ = j₂ := by
    rcases le_total j₁ j₂ with hle | hle
    · have hdvd : n ∣ m * (j₂ - j₁) := by
        rw [Nat.mul_sub_left_distrib]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left m hle)).mp hmod_n
      obtain ⟨c, hc⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd
      cases c with
      | zero => simp at hc; omega
      | succ c =>
          have : n ≤ n * (c + 1) := Nat.le_mul_of_pos_right n (by omega)
          omega
    · have hdvd : n ∣ m * (j₁ - j₂) := by
        rw [Nat.mul_sub_left_distrib]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left m hle)).mp hmod_n.symm
      obtain ⟨c, hc⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd
      cases c with
      | zero => simp at hc; omega
      | succ c =>
          have : n ≤ n * (c + 1) := Nat.le_mul_of_pos_right n (by omega)
          omega
  exact ⟨hi_eq, hj_eq⟩

private lemma exists_g_pow_crt {g : Fˣ} (hg : IsGenerator g) {m n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hcop : Nat.Coprime m n) {x : F} (hx : x ≠ 0) :
    ∃ (i j : ℕ), i < m ∧ j < n ∧ (g : F) ^ (n * i + m * j) = x := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let φ : Fin m × Fin n → Fˣ := fun p ↦ g ^ (n * p.1.1 + m * p.2.1)
  have hinj : Function.Injective φ := by
    intro p₁ p₂ h
    have hval : (g : F) ^ (n * p₁.1.1 + m * p₁.2.1) = (g : F) ^ (n * p₂.1.1 + m * p₂.2.1) := by
      simpa [φ] using congrArg Units.val h
    obtain ⟨hi, hj⟩ := g_pow_crt_inj hg hnm hcop p₁.1.2 p₂.1.2 p₁.2.2 p₂.2.2 hval
    ext <;> assumption
  have hcard : Fintype.card (Fin m × Fin n) = Fintype.card Fˣ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Nat.card_units, ← hnm, mul_comm]
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
  obtain ⟨⟨i, j⟩, hij⟩ := hbij.2 (Units.mk0 x hx)
  refine ⟨i.1, j.1, i.2, j.2, ?_⟩
  simpa [φ] using congrArg Units.val hij

private lemma g_pow_zpow_eq_of_modEq_nm {g : Fˣ} (hg : IsGenerator g) {m n : ℕ}
    (hnm : n * m = Nat.card F - 1) {a b : ℤ} (hmod : ((n * m : ℕ) : ℤ) ∣ a - b) :
    (g : F) ^ a = (g : F) ^ b := by
  have hprim := isGenerator_iff_isPrimitiveRoot.mp hg
  obtain ⟨c, hc⟩ := hmod
  have ha : a = b + ((n * m : ℕ) : ℤ) * c := by linarith
  rw [ha, zpow_add₀ (Units.ne_zero g), zpow_mul, zpow_natCast, hnm, hprim.pow_eq_one,
    one_zpow, mul_one]

private lemma g_pow_two_mul_m_j_mul_inv_eq {g : Fˣ} (hg : IsGenerator g) {m n : ℕ}
    (hnm : n * m = Nat.card F - 1) {i : ℕ} (hi : i ≤ m) (j : ℕ) :
    (g : F) ^ (2 * m * j) * ((g : F) ^ (n * i + m * j))⁻¹ =
      (g : F) ^ (n * (m - i) + m * j) := by
  have hg0 : (g : F) ≠ 0 := Units.ne_zero g
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hg0, ← zpow_natCast]
  refine g_pow_zpow_eq_of_modEq_nm hg hnm ⟨-1, ?_⟩
  have hmi : ((m - i : ℕ) : ℤ) = (m : ℤ) - (i : ℤ) := Int.ofNat_sub hi
  push_cast
  rw [hmi]
  ring

private lemma g_pow_two_mul_m_j_of_crt_mod_odd {g : Fˣ} (hg : IsGenerator g) {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) {s₀ : ℕ}
    (hmod_k : ∃ q : ℤ, Even q ∧ ((s₀ * m : ℕ) : ℤ) - 2 = (k : ℤ) * q)
    (i j : ℕ) (hj : Odd j) :
    ((g : F) ^ (s₀ * m)) ^ (n * i + m * j) = (g : F) ^ (2 * m * j) := by
  obtain ⟨q, ⟨b, rfl⟩, hq⟩ := hmod_k
  obtain ⟨r, rfl⟩ := hj
  rw [← zpow_natCast ((g : F) ^ (s₀ * m)), ← zpow_natCast (g : F), ← zpow_mul, ← zpow_natCast]
  refine g_pow_zpow_eq_of_modEq_nm hg hnm ⟨(s₀ : ℤ) * (i : ℤ) + b * (2 * (r : ℤ) + 1), ?_⟩
  have hs : (s₀ : ℤ) * (m : ℤ) = (k : ℤ) * (b + b) + 2 := by
    push_cast at hq
    linarith
  rw [hn]
  push_cast
  linear_combination (m : ℤ) * (2 * (r : ℤ) + 1) * hs

private lemma g_pow_two_mul_m_j_of_crt_mod_even {g : Fˣ} (hg : IsGenerator g) {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) {s₀ : ℕ}
    (hmod_k : (k : ℤ) ∣ ((s₀ * m : ℕ) : ℤ) - 2) (i j : ℕ) (hj : Even j) :
    ((g : F) ^ (s₀ * m)) ^ (n * i + m * j) = (g : F) ^ (2 * m * j) := by
  obtain ⟨q, hq⟩ := hmod_k
  obtain ⟨r, rfl⟩ := hj
  rw [← zpow_natCast ((g : F) ^ (s₀ * m)), ← zpow_natCast (g : F), ← zpow_mul, ← zpow_natCast]
  refine g_pow_zpow_eq_of_modEq_nm hg hnm ⟨(s₀ : ℤ) * (i : ℤ) + q * (r : ℤ), ?_⟩
  have hs : (s₀ : ℤ) * (m : ℤ) = (k : ℤ) * q + 2 := by
    push_cast at hq
    linarith
  rw [hn]
  push_cast
  linear_combination (m : ℤ) * ((r : ℤ) + (r : ℤ)) * hs

private lemma crt_pow_km_and_succ {g : Fˣ} (hg : IsGenerator g) {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk1 : 1 ≤ k) (hm : Odd m) (i j : ℕ) :
    (2 : F) ≠ 0 ∧
      ((g : F) ^ (n * i + m * j)) ≠ 0 ∧
      ((g : F) ^ (n * i + m * j)) ^ (k * m) = (-1 : F) ^ j ∧
      ((g : F) ^ (n * i + m * j)) ^ (k * m + 1) =
        ((g : F) ^ (n * i + m * j)) ^ (k * m) * (g : F) ^ (n * i + m * j) := by
  refine ⟨two_ne_zero_of_even_sub_one hnm hn hk1 hm.pos,
    pow_ne_zero _ (Units.ne_zero g), ?_, by rw [pow_add, pow_one]⟩
  rw [← pow_mul, mul_comm (n * i + m * j) (k * m), pow_mul]
  exact pow_k_mul_m_pow_lin hg hnm hn hk1 hm i j

/-- **Theorem 6 (`\label{t7}`, Equation (1), lines 459–467)**: Evaluation of
`restrictedQuadrinomial1 F m k t` on $x = g^{ni + mj}$ ($i \le m$). -/
theorem eval_restrictedQuadrinomial1_pow {g : Fˣ} (hg : IsGenerator g) {m k n t : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 2 ≤ k) (hm : Odd m)
    (ht_pos : 1 ≤ t) (ht : (t * m) % k = 2 % k) {i : ℕ} (hi : i ≤ m) (j : ℕ) :
    (restrictedQuadrinomial1 F m k t).eval ((g : F) ^ (n * i + m * j)) =
      if Even j then (g : F) ^ (n * (m - i) + m * j) else (g : F) ^ (n * i + m * j) := by
  have hm_pos : 1 ≤ m := hm.pos
  have hk1 : 1 ≤ k := by omega
  have htm_ge2 : 2 ≤ t * m := two_le_mul_of_mod_two hk hm_pos ht_pos ht
  set x : F := (g : F) ^ (n * i + m * j)
  obtain ⟨h2, hx0, hsign, hterm2⟩ := crt_pow_km_and_succ hg hnm hn hk1 hm i j
  have hterm1 : x ^ ((k + t) * m - 1) = x ^ (k * m) * x ^ (t * m - 1) := by
    have hexp : (k + t) * m - 1 = k * m + (t * m - 1) := by
      have : (k + t) * m = k * m + t * m := by ring
      omega
    rw [hexp, pow_add]
  rw [restrictedQuadrinomial1_def]
  simp only [eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X]
  change (2 : F)⁻¹ * (x ^ ((k + t) * m - 1) - x ^ (k * m + 1) + x ^ (t * m - 1) + x) = _
  rw [hterm1, hterm2, hsign]
  rcases Nat.even_or_odd j with heven | hodd
  · simp only [heven, ↓reduceIte, heven.neg_one_pow]
    have hsimpl : (2 : F)⁻¹ * (1 * x ^ (t * m - 1) - 1 * x + x ^ (t * m - 1) + x) =
        x ^ (t * m - 1) := by
      field_simp [h2]
      ring
    rw [hsimpl]
    have htm_decomp : x ^ (t * m - 1) = ((g : F) ^ (t * m)) ^ (n * i + m * j) * x⁻¹ := by
      have hmul : x * x ^ (t * m - 1) = ((g : F) ^ (t * m)) ^ (n * i + m * j) := by
        calc
          x * x ^ (t * m - 1) = x ^ (1 + (t * m - 1)) := by rw [pow_add, pow_one]
          _ = x ^ (t * m) := by congr 1; omega
          _ = ((g : F) ^ (t * m)) ^ (n * i + m * j) := by
                dsimp only [x]
                rw [← pow_mul, mul_comm (n * i + m * j) (t * m), pow_mul]
      calc
        x ^ (t * m - 1) = x⁻¹ * (x * x ^ (t * m - 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
        _ = ((g : F) ^ (t * m)) ^ (n * i + m * j) * x⁻¹ := by rw [hmul, mul_comm]
    rw [htm_decomp]
    have hmod_k : (k : ℤ) ∣ ((t * m : ℕ) : ℤ) - 2 := by
      have hmod' : t * m ≡ 2 [MOD k] := ht
      exact Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmod').symm
    rw [g_pow_two_mul_m_j_of_crt_mod_even hg hnm hn hmod_k i j heven]
    exact g_pow_two_mul_m_j_mul_inv_eq hg hnm hi j
  · have hneven : ¬ Even j := Nat.not_even_iff_odd.mpr hodd
    simp only [hneven, ↓reduceIte, hodd.neg_one_pow]
    field_simp [h2]
    ring

omit [Finite F] in
private lemma eval_restrictedQuadrinomial1_zero {m k t : ℕ} (hk : 2 ≤ k) (hm : Odd m)
    (ht_pos : 1 ≤ t) (ht : (t * m) % k = 2 % k) :
    (restrictedQuadrinomial1 F m k t).eval 0 = 0 := by
  have hm_pos : 1 ≤ m := hm.pos
  have htm_ge2 : 2 ≤ t * m := two_le_mul_of_mod_two hk hm_pos ht_pos ht
  have hkt_ge : 2 ≤ (k + t) * m := two_le_mul_of_pos (by omega) hm_pos
  have he1 : (k + t) * m - 1 ≠ 0 := by omega
  have he2 : t * m - 1 ≠ 0 := by omega
  rw [restrictedQuadrinomial1_def]
  simp [zero_pow he1, zero_pow he2]

/-- **Theorem 6 (`\label{t7}`, lines 411–413)**: Over a finite field $F$ with $n m = |F| - 1$,
$m$ odd, $\gcd(m, n) = 1$, $n = 2k$, $k \ge 2$, $t \ge 1$, and $t m \equiv 2 \pmod k$,
`restrictedQuadrinomial1 F m k t` is an involution on $F$. -/
theorem isInvolutivePoly_restrictedQuadrinomial1 {m k n t : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 2 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (ht_pos : 1 ≤ t) (ht : (t * m) % k = 2 % k) :
    IsInvolutivePoly (restrictedQuadrinomial1 F m k t) := by
  have h0 : (restrictedQuadrinomial1 F m k t).eval 0 = 0 :=
    eval_restrictedQuadrinomial1_zero hk hm ht_pos ht
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  intro x
  dsimp only
  by_cases hx : x = 0
  · subst hx
    rw [h0, h0]
  · obtain ⟨i, j, hi, _, rfl⟩ := exists_g_pow_crt hg hnm hcop hx
    rw [eval_restrictedQuadrinomial1_pow hg hnm hn hk hm ht_pos ht hi.le j]
    split_ifs with heven
    · rw [eval_restrictedQuadrinomial1_pow hg hnm hn hk hm ht_pos ht (Nat.sub_le m i) j]
      simp only [heven, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Nat.sub_zero, Nat.sub_self, mul_zero, zero_add]
      · rw [Nat.sub_sub_self hi.le]
    · rw [eval_restrictedQuadrinomial1_pow hg hnm hn hk hm ht_pos ht hi.le j]
      simp only [heven, ↓reduceIte]

/-- **Theorem 6 (`\label{t7}`)**: `restrictedQuadrinomial1 F m k t` is a permutation polynomial
over $F$. -/
theorem isPermutation_restrictedQuadrinomial1 {m k n t : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 2 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (ht_pos : 1 ≤ t) (ht : (t * m) % k = 2 % k) :
    (restrictedQuadrinomial1 F m k t).IsPermutation :=
  (isInvolutivePoly_restrictedQuadrinomial1 hnm hn hk hm hcop ht_pos ht).isPermutation

private lemma odd_k_of_coprime_even {m k n : ℕ} (hn : n = 2 * k) (hcop : Nat.Coprime m n)
    (hmod : m % k = 2 ∨ m % k = k - 2) (hk : 3 ≤ k) :
    Odd k := by
  by_contra hnot
  have heven_k : Even k := Nat.not_odd_iff_even.mp hnot
  obtain ⟨r, rfl⟩ := heven_k
  have hdiv_mod : m = (r + r) * (m / (r + r)) + m % (r + r) := (Nat.div_add_mod m (r + r)).symm
  have hmul_eq : (r + r) * (m / (r + r)) = 2 * (r * (m / (r + r))) := by ring
  have hm_eq : m = 2 * (r * (m / (r + r))) + m % (r + r) := by omega
  have h2m : 2 ∣ m := by
    rcases hmod with h1 | h2
    · exact ⟨r * (m / (r + r)) + 1, by omega⟩
    · exact ⟨r * (m / (r + r)) + (r - 1), by omega⟩
  have h2n : 2 ∣ n := ⟨2 * r, by omega⟩
  have h2g : 2 ∣ Nat.gcd m n := Nat.dvd_gcd h2m h2n
  rw [hcop] at h2g
  omega

/-- **Theorem 7 (`\label{t8}`, Branch 1, $m \equiv -1 \pmod k$)**: Evaluation at $g^{ni + mj}$. -/
theorem eval_restrictedQuadrinomial2NegOne_pow {g : Fˣ} (hg : IsGenerator g) {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hmod : m % k = k - 1) {i : ℕ} (hi : i ≤ m) (j : ℕ) :
    (restrictedQuadrinomial2NegOne F m k).eval ((g : F) ^ (n * i + m * j)) =
      if Even j then (g : F) ^ (n * i + m * j) else (g : F) ^ (n * (m - i) + m * j) := by
  have hm_pos : 1 ≤ m := hm.pos
  set x : F := (g : F) ^ (n * i + m * j)
  obtain ⟨h2, hx0, hsign, hterm2⟩ := crt_pow_km_and_succ hg hnm hn (by omega) hm i j
  have hterm1 : x ^ ((2 * k - 2) * m - 1) = x ^ (k * m) * x ^ ((k - 2) * m - 1) := by
    have hge : 1 ≤ (k - 2) * m := Nat.mul_pos (by omega) hm_pos
    have hexp : (2 * k - 2) * m - 1 = k * m + ((k - 2) * m - 1) := by
      have : (2 * k - 2) * m = k * m + (k - 2) * m := by
        calc
          (2 * k - 2) * m = (k + (k - 2)) * m := by congr 1; omega
          _ = k * m + (k - 2) * m := by ring
      omega
    rw [hexp, pow_add]
  rw [restrictedQuadrinomial2NegOne_def]
  simp only [eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X]
  change (2 : F)⁻¹ * (x ^ ((2 * k - 2) * m - 1) + x ^ (k * m + 1) - x ^ ((k - 2) * m - 1) + x) = _
  rw [hterm1, hterm2, hsign]
  rcases Nat.even_or_odd j with heven | hodd
  · simp only [heven, ↓reduceIte, heven.neg_one_pow]
    field_simp [h2]
    ring
  · have hneven : ¬ Even j := Nat.not_even_iff_odd.mpr hodd
    simp only [hneven, ↓reduceIte, hodd.neg_one_pow]
    have hsimpl : (2 : F)⁻¹ * (-1 * x ^ ((k - 2) * m - 1) + -1 * x - x ^ ((k - 2) * m - 1) + x) =
        -(x ^ ((k - 2) * m - 1)) := by
      field_simp [h2]
      ring
    rw [hsimpl]
    have hge : 1 ≤ (k - 2) * m := Nat.mul_pos (by omega) hm_pos
    have hdecomp : -(x ^ ((k - 2) * m - 1)) =
        ((g : F) ^ ((k + (k - 2)) * m)) ^ (n * i + m * j) * x⁻¹ := by
      have hmul : x * -(x ^ ((k - 2) * m - 1)) =
          ((g : F) ^ ((k + (k - 2)) * m)) ^ (n * i + m * j) := by
        calc
          x * -(x ^ ((k - 2) * m - 1)) = -(x ^ (1 + ((k - 2) * m - 1))) := by
            rw [mul_neg, pow_add, pow_one]
          _ = -(x ^ ((k - 2) * m)) := by congr 2; omega
          _ = x ^ (k * m) * x ^ ((k - 2) * m) := by
                rw [hsign, hodd.neg_one_pow]
                ring
          _ = x ^ (k * m + (k - 2) * m) := (pow_add x _ _).symm
          _ = ((g : F) ^ ((k + (k - 2)) * m)) ^ (n * i + m * j) := by
                dsimp only [x]
                rw [← pow_mul, ← add_mul,
                  mul_comm (n * i + m * j) ((k + (k - 2)) * m), pow_mul]
      calc
        -(x ^ ((k - 2) * m - 1)) = x⁻¹ * (x * -(x ^ ((k - 2) * m - 1))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
        _ = ((g : F) ^ ((k + (k - 2)) * m)) ^ (n * i + m * j) * x⁻¹ := by rw [hmul, mul_comm]
    rw [hdecomp]
    have hmod_k : ∃ q : ℤ, Even q ∧ (((k + (k - 2)) * m : ℕ) : ℤ) - 2 = (k : ℤ) * q := by
      have hm_div : m = k * (m / k) + (k - 1) := by
        have := (Nat.div_add_mod m k).symm
        omega
      set q := m / k
      set b : ℤ := ((k : ℤ) - 1) * (q : ℤ) + ((k : ℤ) - 2)
      refine ⟨b + b, ⟨b, rfl⟩, ?_⟩
      have hk_sub : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := Int.ofNat_sub (by omega)
      have hm_z : (m : ℤ) = (k : ℤ) * (q : ℤ) + ((k : ℤ) - 1) := by
        have h1 : (m : ℤ) = ((k * q + (k - 1) : ℕ) : ℤ) := congrArg Nat.cast hm_div
        have hk1_z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub (by omega)
        push_cast at h1
        rw [hk1_z] at h1
        exact h1
      dsimp only [b]
      push_cast
      rw [hk_sub, hm_z]
      ring
    rw [g_pow_two_mul_m_j_of_crt_mod_odd hg hnm hn hmod_k i j hodd]
    exact g_pow_two_mul_m_j_mul_inv_eq hg hnm hi j

/-- **Theorem 7 (`\label{t8}`, Branch 2, $m \equiv 1 \pmod k$)**: Evaluation at $g^{ni + mj}$. -/
theorem eval_restrictedQuadrinomial2PosOne_pow {g : Fˣ} (hg : IsGenerator g) {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hmod : m % k = 1) {i : ℕ} (hi : i ≤ m) (j : ℕ) :
    (restrictedQuadrinomial2PosOne F m k).eval ((g : F) ^ (n * i + m * j)) =
      if Even j then (g : F) ^ (n * i + m * j) else (g : F) ^ (n * (m - i) + m * j) := by
  have hm_pos : 1 ≤ m := hm.pos
  set x : F := (g : F) ^ (n * i + m * j)
  obtain ⟨h2, hx0, hsign, hterm2⟩ := crt_pow_km_and_succ hg hnm hn (by omega) hm i j
  have hterm1 : x ^ ((k + 2) * m - 1) = x ^ (k * m) * x ^ (2 * m - 1) := by
    have hge : 1 ≤ 2 * m := by omega
    have hexp : (k + 2) * m - 1 = k * m + (2 * m - 1) := by
      have : (k + 2) * m = k * m + 2 * m := by ring
      omega
    rw [hexp, pow_add]
  rw [restrictedQuadrinomial2PosOne_def]
  simp only [eval_mul, eval_C, eval_add, eval_neg, eval_pow, eval_X]
  change (2 : F)⁻¹ * (-(x ^ ((k + 2) * m - 1)) + x ^ (k * m + 1) + x ^ (2 * m - 1) + x) = _
  rw [hterm1, hterm2, hsign]
  rcases Nat.even_or_odd j with heven | hodd
  · simp only [heven, ↓reduceIte, heven.neg_one_pow]
    field_simp [h2]
    ring
  · have hneven : ¬ Even j := Nat.not_even_iff_odd.mpr hodd
    simp only [hneven, ↓reduceIte, hodd.neg_one_pow]
    have hsimpl : (2 : F)⁻¹ * (-(-1 * x ^ (2 * m - 1)) + -1 * x + x ^ (2 * m - 1) + x) =
        x ^ (2 * m - 1) := by
      field_simp [h2]
      ring
    rw [hsimpl]
    have hge : 1 ≤ 2 * m := by omega
    have hdecomp : x ^ (2 * m - 1) = ((g : F) ^ (2 * m)) ^ (n * i + m * j) * x⁻¹ := by
      have hmul : x * x ^ (2 * m - 1) = ((g : F) ^ (2 * m)) ^ (n * i + m * j) := by
        calc
          x * x ^ (2 * m - 1) = x ^ (1 + (2 * m - 1)) := by rw [pow_add, pow_one]
          _ = x ^ (2 * m) := by congr 1; omega
          _ = ((g : F) ^ (2 * m)) ^ (n * i + m * j) := by
                dsimp only [x]
                rw [← pow_mul, mul_comm (n * i + m * j) (2 * m), pow_mul]
      calc
        x ^ (2 * m - 1) = x⁻¹ * (x * x ^ (2 * m - 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
        _ = ((g : F) ^ (2 * m)) ^ (n * i + m * j) * x⁻¹ := by rw [hmul, mul_comm]
    rw [hdecomp]
    have hmod_k : ∃ q : ℤ, Even q ∧ ((2 * m : ℕ) : ℤ) - 2 = (k : ℤ) * q := by
      have hm_div : m = k * (m / k) + 1 := by
        have := (Nat.div_add_mod m k).symm
        omega
      set q := m / k
      refine ⟨(q : ℤ) + (q : ℤ), ⟨(q : ℤ), rfl⟩, ?_⟩
      have hm_z : (m : ℤ) = (k : ℤ) * (q : ℤ) + 1 := by
        have h1 : (m : ℤ) = ((k * q + 1 : ℕ) : ℤ) := congrArg Nat.cast hm_div
        push_cast at h1
        exact h1
      push_cast
      rw [hm_z]
      ring
    rw [g_pow_two_mul_m_j_of_crt_mod_odd hg hnm hn hmod_k i j hodd]
    exact g_pow_two_mul_m_j_mul_inv_eq hg hnm hi j

/-- **Theorem 7 (`\label{t8}`, Branch 3, $m \equiv 2 \pmod k$)**: Evaluation at $g^{ni + mj}$. -/
theorem eval_restrictedQuadrinomial2PosTwo_pow {g : Fˣ} (hg : IsGenerator g) {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = 2) {i : ℕ} (hi : i ≤ m) (j : ℕ) :
    (restrictedQuadrinomial2PosTwo F m k).eval ((g : F) ^ (n * i + m * j)) =
      if Even j then (g : F) ^ (n * i + m * j) else (g : F) ^ (n * (m - i) + m * j) := by
  have hm_pos : 1 ≤ m := hm.pos
  set x : F := (g : F) ^ (n * i + m * j)
  obtain ⟨h2, hx0, hsign, hterm2⟩ := crt_pow_km_and_succ hg hnm hn (by omega) hm i j
  have hterm1 : x ^ ((k + 1) * m - 1) = x ^ (k * m) * x ^ (m - 1) := by
    have hexp : (k + 1) * m - 1 = k * m + (m - 1) := by
      have : (k + 1) * m = k * m + m := by ring
      omega
    rw [hexp, pow_add]
  rw [restrictedQuadrinomial2PosTwo_def]
  simp only [eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X]
  change (2 : F)⁻¹ * (x ^ ((k + 1) * m - 1) + x ^ (k * m + 1) - x ^ (m - 1) + x) = _
  rw [hterm1, hterm2, hsign]
  rcases Nat.even_or_odd j with heven | hodd
  · simp only [heven, ↓reduceIte, heven.neg_one_pow]
    field_simp [h2]
    ring
  · have hneven : ¬ Even j := Nat.not_even_iff_odd.mpr hodd
    simp only [hneven, ↓reduceIte, hodd.neg_one_pow]
    have hsimpl : (2 : F)⁻¹ * (-1 * x ^ (m - 1) + -1 * x - x ^ (m - 1) + x) =
        -(x ^ (m - 1)) := by
      field_simp [h2]
      ring
    rw [hsimpl]
    have hdecomp : -(x ^ (m - 1)) = ((g : F) ^ ((k + 1) * m)) ^ (n * i + m * j) * x⁻¹ := by
      have hmul : x * -(x ^ (m - 1)) = ((g : F) ^ ((k + 1) * m)) ^ (n * i + m * j) := by
        calc
          x * -(x ^ (m - 1)) = -(x ^ (1 + (m - 1))) := by rw [mul_neg, pow_add, pow_one]
          _ = -(x ^ m) := by congr 2; omega
          _ = x ^ (k * m) * x ^ m := by
                rw [hsign, hodd.neg_one_pow]
                ring
          _ = x ^ (k * m + m) := (pow_add x _ _).symm
          _ = ((g : F) ^ ((k + 1) * m)) ^ (n * i + m * j) := by
                dsimp only [x]
                rw [← pow_mul, mul_comm (n * i + m * j) (k * m + m),
                  show k * m + m = (k + 1) * m by ring, pow_mul]
      calc
        -(x ^ (m - 1)) = x⁻¹ * (x * -(x ^ (m - 1))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
        _ = ((g : F) ^ ((k + 1) * m)) ^ (n * i + m * j) * x⁻¹ := by rw [hmul, mul_comm]
    rw [hdecomp]
    have hodd_k : Odd k := odd_k_of_coprime_even hn hcop (Or.inl hmod) hk
    have hmod_k : ∃ q : ℤ, Even q ∧ (((k + 1) * m : ℕ) : ℤ) - 2 = (k : ℤ) * q := by
      have hm_div : m = k * (m / k) + 2 := by
        have := (Nat.div_add_mod m k).symm
        omega
      set q := m / k
      obtain ⟨u, hu⟩ := hodd_k
      set b : ℤ := ((u : ℤ) + 1) * (q : ℤ) + 1
      refine ⟨b + b, ⟨b, rfl⟩, ?_⟩
      have hk_z : (k : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
      have hm_z : (m : ℤ) = (k : ℤ) * (q : ℤ) + 2 := by
        have h1 : (m : ℤ) = ((k * q + 2 : ℕ) : ℤ) := congrArg Nat.cast hm_div
        push_cast at h1
        exact h1
      dsimp only [b]
      push_cast
      rw [hm_z, hk_z]
      ring
    rw [g_pow_two_mul_m_j_of_crt_mod_odd hg hnm hn hmod_k i j hodd]
    exact g_pow_two_mul_m_j_mul_inv_eq hg hnm hi j

/-- **Theorem 7 (`\label{t8}`, Branch 4, $m \equiv -2 \pmod k$)**: Evaluation at $g^{ni + mj}$. -/
theorem eval_restrictedQuadrinomial2NegTwo_pow {g : Fˣ} (hg : IsGenerator g) {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = k - 2) {i : ℕ} (hi : i ≤ m) (j : ℕ) :
    (restrictedQuadrinomial2NegTwo F m k).eval ((g : F) ^ (n * i + m * j)) =
      if Even j then (g : F) ^ (n * i + m * j) else (g : F) ^ (n * (m - i) + m * j) := by
  have hm_pos : 1 ≤ m := hm.pos
  set x : F := (g : F) ^ (n * i + m * j)
  obtain ⟨h2, hx0, hsign, hterm2⟩ := crt_pow_km_and_succ hg hnm hn (by omega) hm i j
  have hterm1 : x ^ ((2 * k - 1) * m - 1) = x ^ (k * m) * x ^ ((k - 1) * m - 1) := by
    have hge : 1 ≤ (k - 1) * m := Nat.mul_pos (by omega) hm_pos
    have hexp : (2 * k - 1) * m - 1 = k * m + ((k - 1) * m - 1) := by
      have : (2 * k - 1) * m = k * m + (k - 1) * m := by
        calc
          (2 * k - 1) * m = (k + (k - 1)) * m := by congr 1; omega
          _ = k * m + (k - 1) * m := by ring
      omega
    rw [hexp, pow_add]
  rw [restrictedQuadrinomial2NegTwo_def]
  simp only [eval_mul, eval_C, eval_add, eval_neg, eval_pow, eval_X]
  change (2 : F)⁻¹ *
    (-(x ^ ((2 * k - 1) * m - 1)) + x ^ (k * m + 1) + x ^ ((k - 1) * m - 1) + x) = _
  rw [hterm1, hterm2, hsign]
  rcases Nat.even_or_odd j with heven | hodd
  · simp only [heven, ↓reduceIte, heven.neg_one_pow]
    field_simp [h2]
    ring
  · have hneven : ¬ Even j := Nat.not_even_iff_odd.mpr hodd
    simp only [hneven, ↓reduceIte, hodd.neg_one_pow]
    have hsimpl :
        (2 : F)⁻¹ * (-(-1 * x ^ ((k - 1) * m - 1)) + -1 * x + x ^ ((k - 1) * m - 1) + x) =
          x ^ ((k - 1) * m - 1) := by
      field_simp [h2]
      ring
    rw [hsimpl]
    have hge : 1 ≤ (k - 1) * m := Nat.mul_pos (by omega) hm_pos
    have hdecomp : x ^ ((k - 1) * m - 1) =
        ((g : F) ^ ((k - 1) * m)) ^ (n * i + m * j) * x⁻¹ := by
      have hmul : x * x ^ ((k - 1) * m - 1) = ((g : F) ^ ((k - 1) * m)) ^ (n * i + m * j) := by
        calc
          x * x ^ ((k - 1) * m - 1) = x ^ (1 + ((k - 1) * m - 1)) := by rw [pow_add, pow_one]
          _ = x ^ ((k - 1) * m) := by congr 1; omega
          _ = ((g : F) ^ ((k - 1) * m)) ^ (n * i + m * j) := by
                dsimp only [x]
                rw [← pow_mul, mul_comm (n * i + m * j) ((k - 1) * m), pow_mul]
      calc
        x ^ ((k - 1) * m - 1) = x⁻¹ * (x * x ^ ((k - 1) * m - 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
        _ = ((g : F) ^ ((k - 1) * m)) ^ (n * i + m * j) * x⁻¹ := by rw [hmul, mul_comm]
    rw [hdecomp]
    have hodd_k : Odd k := odd_k_of_coprime_even hn hcop (Or.inr hmod) hk
    have hmod_k : ∃ q : ℤ, Even q ∧ (((k - 1) * m : ℕ) : ℤ) - 2 = (k : ℤ) * q := by
      have hm_div : m = k * (m / k) + (k - 2) := by
        have := (Nat.div_add_mod m k).symm
        omega
      set q := m / k
      obtain ⟨u, hu⟩ := hodd_k
      set b : ℤ := (u : ℤ) * (q : ℤ) + ((u : ℤ) - 1)
      refine ⟨b + b, ⟨b, rfl⟩, ?_⟩
      have hk_z : (k : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
      have hk_sub1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub (by omega)
      have hk_sub2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := Int.ofNat_sub (by omega)
      have hm_z : (m : ℤ) = (k : ℤ) * (q : ℤ) + ((k : ℤ) - 2) := by
        have h1 : (m : ℤ) = ((k * q + (k - 2) : ℕ) : ℤ) := congrArg Nat.cast hm_div
        push_cast at h1
        rw [hk_sub2] at h1
        exact h1
      dsimp only [b]
      push_cast
      rw [hk_sub1, hm_z, hk_z]
      ring
    rw [g_pow_two_mul_m_j_of_crt_mod_odd hg hnm hn hmod_k i j hodd]
    exact g_pow_two_mul_m_j_mul_inv_eq hg hnm hi j

private lemma isInvolutivePoly_of_even_odd_action {f : F[X]} {m n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hcop : Nat.Coprime m n)
    (hf0 : f.eval 0 = 0)
    (hfg : ∀ (g : Fˣ), IsGenerator g → ∀ {i : ℕ}, i ≤ m → ∀ (j : ℕ),
      f.eval ((g : F) ^ (n * i + m * j)) =
        if Even j then (g : F) ^ (n * i + m * j) else (g : F) ^ (n * (m - i) + m * j)) :
    IsInvolutivePoly f := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  intro x
  dsimp only
  by_cases hx : x = 0
  · subst hx
    rw [hf0, hf0]
  · obtain ⟨i, j, hi, _, rfl⟩ := exists_g_pow_crt hg hnm hcop hx
    rw [hfg g hg hi.le j]
    split_ifs with heven
    · rw [hfg g hg hi.le j]
      simp only [heven, ↓reduceIte]
    · rw [hfg g hg (Nat.sub_le m i) j]
      simp only [heven, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Nat.sub_zero, Nat.sub_self, mul_zero, zero_add]
      · rw [Nat.sub_sub_self hi.le]

omit [Finite F] in
private lemma eval_restrictedQuadrinomial2NegOne_zero {m k : ℕ} (hk : 3 ≤ k) (hm : Odd m)
    (hmod : m % k = k - 1) :
    (restrictedQuadrinomial2NegOne F m k).eval 0 = 0 := by
  have hm_pos : 1 ≤ m := hm.pos
  have hmod_le : m % k ≤ m := Nat.mod_le m k
  have hm2 : 2 ≤ m := by omega
  have h1 : 2 ≤ (2 * k - 2) * m := two_le_mul_of_pos (by omega) hm_pos
  have h2 : 2 ≤ (k - 2) * m := le_trans hm2 (Nat.le_mul_of_pos_left m (by omega))
  have he1 : (2 * k - 2) * m - 1 ≠ 0 := by omega
  have he2 : (k - 2) * m - 1 ≠ 0 := by omega
  rw [restrictedQuadrinomial2NegOne_def]
  simp [zero_pow he1, zero_pow he2]

omit [Finite F] in
private lemma eval_restrictedQuadrinomial2PosOne_zero {m k : ℕ} (hk : 3 ≤ k) (hm : Odd m) :
    (restrictedQuadrinomial2PosOne F m k).eval 0 = 0 := by
  have hm_pos : 1 ≤ m := hm.pos
  have h1 : 2 ≤ (k + 2) * m := two_le_mul_of_pos (by omega) hm_pos
  have he1 : (k + 2) * m - 1 ≠ 0 := by omega
  have he2 : 2 * m - 1 ≠ 0 := by omega
  rw [restrictedQuadrinomial2PosOne_def]
  simp [zero_pow he1, zero_pow he2]

omit [Finite F] in
private lemma eval_restrictedQuadrinomial2PosTwo_zero {m k : ℕ} (hk : 3 ≤ k) (hm : Odd m)
    (hmod : m % k = 2) :
    (restrictedQuadrinomial2PosTwo F m k).eval 0 = 0 := by
  have hm_pos : 1 ≤ m := hm.pos
  have h1 : 2 ≤ (k + 1) * m := two_le_mul_of_pos (by omega) hm_pos
  have he1 : (k + 1) * m - 1 ≠ 0 := by omega
  have hmod_le : m % k ≤ m := Nat.mod_le m k
  have hm3 : 3 ≤ m := by
    obtain ⟨s, rfl⟩ := hm
    omega
  have he2 : m - 1 ≠ 0 := by omega
  rw [restrictedQuadrinomial2PosTwo_def]
  simp [zero_pow he1, zero_pow he2]

omit [Finite F] in
private lemma eval_restrictedQuadrinomial2NegTwo_zero {m k : ℕ} (hk : 3 ≤ k) (hm : Odd m) :
    (restrictedQuadrinomial2NegTwo F m k).eval 0 = 0 := by
  have hm_pos : 1 ≤ m := hm.pos
  have h1 : 2 ≤ (2 * k - 1) * m := two_le_mul_of_pos (by omega) hm_pos
  have h2 : 2 ≤ (k - 1) * m := two_le_mul_of_pos (by omega) hm_pos
  have he1 : (2 * k - 1) * m - 1 ≠ 0 := by omega
  have he2 : (k - 1) * m - 1 ≠ 0 := by omega
  rw [restrictedQuadrinomial2NegTwo_def]
  simp [zero_pow he1, zero_pow he2]

/-- **Theorem 7 (`\label{t8}`, Branch 1, $m \equiv -1 \pmod k$)**:
`restrictedQuadrinomial2NegOne F m k` is an involution over $F$ for $k \ge 3$. -/
theorem isInvolutivePoly_restrictedQuadrinomial2NegOne {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = k - 1) :
    IsInvolutivePoly (restrictedQuadrinomial2NegOne F m k) :=
  isInvolutivePoly_of_even_odd_action hnm hcop
    (eval_restrictedQuadrinomial2NegOne_zero hk hm hmod)
    (fun _ hg _ hi j ↦ eval_restrictedQuadrinomial2NegOne_pow hg hnm hn hk hm hmod hi j)

/-- **Theorem 7 (`\label{t8}`, Branch 2, $m \equiv 1 \pmod k$)**:
`restrictedQuadrinomial2PosOne F m k` is an involution over $F$ for $k \ge 3$. -/
theorem isInvolutivePoly_restrictedQuadrinomial2PosOne {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = 1) :
    IsInvolutivePoly (restrictedQuadrinomial2PosOne F m k) :=
  isInvolutivePoly_of_even_odd_action hnm hcop
    (eval_restrictedQuadrinomial2PosOne_zero hk hm)
    (fun _ hg _ hi j ↦ eval_restrictedQuadrinomial2PosOne_pow hg hnm hn hk hm hmod hi j)

/-- **Theorem 7 (`\label{t8}`, Branch 3, $m \equiv 2 \pmod k$)**:
`restrictedQuadrinomial2PosTwo F m k` is an involution over $F$ for $k \ge 3$. -/
theorem isInvolutivePoly_restrictedQuadrinomial2PosTwo {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = 2) :
    IsInvolutivePoly (restrictedQuadrinomial2PosTwo F m k) :=
  isInvolutivePoly_of_even_odd_action hnm hcop
    (eval_restrictedQuadrinomial2PosTwo_zero hk hm hmod)
    (fun _ hg _ hi j ↦ eval_restrictedQuadrinomial2PosTwo_pow hg hnm hn hk hm hcop hmod hi j)

/-- **Theorem 7 (`\label{t8}`, Branch 4, $m \equiv -2 \pmod k$)**:
`restrictedQuadrinomial2NegTwo F m k` is an involution over $F$ for $k \ge 3$. -/
theorem isInvolutivePoly_restrictedQuadrinomial2NegTwo {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = k - 2) :
    IsInvolutivePoly (restrictedQuadrinomial2NegTwo F m k) :=
  isInvolutivePoly_of_even_odd_action hnm hcop
    (eval_restrictedQuadrinomial2NegTwo_zero hk hm)
    (fun _ hg _ hi j ↦ eval_restrictedQuadrinomial2NegTwo_pow hg hnm hn hk hm hcop hmod hi j)

private lemma fixedPoints_card_of_crt_action {f : F[X]} {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hm : Odd m) (hcop : Nat.Coprime m n)
    (hf0 : f.eval 0 = 0)
    (hfix_iff : ∀ (g : Fˣ), IsGenerator g → ∀ {i j : ℕ}, i < m → j < n →
      (f.eval ((g : F) ^ (n * i + m * j)) = (g : F) ^ (n * i + m * j) ↔ i = 0 ∨ Even j)) :
    Nat.card {x : F // f.eval x = x} = (n * (m + 1) + 2) / 2 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let S := {p : Fin m × Fin n // p.1.1 = 0 ∨ Even p.2.1}
  let ψ : Option S → {x : F // f.eval x = x} := fun o ↦ match o with
    | none => ⟨0, hf0⟩
    | some p => ⟨(g : F) ^ (n * p.1.1.1 + m * p.1.2.1),
        (hfix_iff g hg p.1.1.2 p.1.2.2).mpr p.2⟩
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · intro o₁ o₂ h
      rcases o₁ with _ | p₁ <;> rcases o₂ with _ | p₂
      · rfl
      · exfalso
        have hval := congrArg Subtype.val h
        exact pow_ne_zero _ (Units.ne_zero g) hval.symm
      · exfalso
        have hval := congrArg Subtype.val h
        exact pow_ne_zero _ (Units.ne_zero g) hval
      · have hval : (g : F) ^ (n * p₁.1.1.1 + m * p₁.1.2.1) =
            (g : F) ^ (n * p₂.1.1.1 + m * p₂.1.2.1) := congrArg Subtype.val h
        obtain ⟨hi, hj⟩ := g_pow_crt_inj hg hnm hcop p₁.1.1.2 p₂.1.1.2 p₁.1.2.2 p₂.1.2.2 hval
        congr 1
        ext <;> assumption
    · rintro ⟨x, hx⟩
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨none, rfl⟩
      · obtain ⟨i, j, hi, hj, rfl⟩ := exists_g_pow_crt hg hnm hcop hx0
        have hp : i = 0 ∨ Even j := (hfix_iff g hg hi hj).mp hx
        exact ⟨some ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hp⟩, rfl⟩
  have hS_card : Fintype.card S = k * (m + 1) := by
    let e : S ≃ Fin n ⊕ (Fin (m - 1) × Fin k) :=
      { toFun := fun p ↦
          if hi0 : p.1.1.1 = 0 then Sum.inl p.1.2
          else Sum.inr ⟨⟨p.1.1.1 - 1, by omega⟩,
            ⟨p.1.2.1 / 2, by have hlt : p.1.2.1 < 2 * k := hn ▸ p.1.2.2; omega⟩⟩
        invFun := fun s ↦ match s with
          | Sum.inl j => ⟨⟨⟨0, hm.pos⟩, j⟩, Or.inl rfl⟩
          | Sum.inr ⟨i', r⟩ =>
              have hr_lt : 2 * r.1 < n := by
                have := r.2
                omega
              ⟨⟨⟨i'.1 + 1, by omega⟩, ⟨2 * r.1, hr_lt⟩⟩, Or.inr ⟨r.1, by dsimp; omega⟩⟩
        left_inv := fun p ↦ by
          rcases p with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hp⟩
          by_cases hi0 : i = 0
          · subst hi0
            simp
          · have heven : Even j := hp.resolve_left hi0
            obtain ⟨r, hr⟩ := heven
            have hmul : 2 * (j / 2) = j := by omega
            have hsub : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)
            simp [hi0, hmul, hsub]
        right_inv := fun s ↦ by
          rcases s with j | ⟨⟨i', hi'⟩, ⟨r, hr⟩⟩
          · simp
          · have hdiv : (2 * r) / 2 = r := by omega
            simp [hdiv] }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.pos.ne'
    simp only [Nat.succ_sub_one, hn, Nat.mul_succ]
    ring
  rw [← Nat.card_congr (Equiv.ofBijective ψ hbij), Nat.card_eq_fintype_card,
    Fintype.card_option, hS_card, hn]
  have hmul : 2 * k * (m + 1) + 2 = (k * (m + 1) + 1) * 2 := by ring
  rw [hmul, Nat.mul_div_cancel _ (by decide)]

private lemma fixedPoints_card_of_crt_odd_action {f : F[X]} {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hm : Odd m) (hcop : Nat.Coprime m n)
    (hf0 : f.eval 0 = 0)
    (hfix_iff : ∀ (g : Fˣ), IsGenerator g → ∀ {i j : ℕ}, i < m → j < n →
      (f.eval ((g : F) ^ (n * i + m * j)) = (g : F) ^ (n * i + m * j) ↔ i = 0 ∨ Odd j)) :
    Nat.card {x : F // f.eval x = x} = (n * (m + 1) + 2) / 2 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let S := {p : Fin m × Fin n // p.1.1 = 0 ∨ Odd p.2.1}
  let ψ : Option S → {x : F // f.eval x = x} := fun o ↦ match o with
    | none => ⟨0, hf0⟩
    | some p => ⟨(g : F) ^ (n * p.1.1.1 + m * p.1.2.1),
        (hfix_iff g hg p.1.1.2 p.1.2.2).mpr p.2⟩
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · intro o₁ o₂ h
      rcases o₁ with _ | p₁ <;> rcases o₂ with _ | p₂
      · rfl
      · exfalso
        have hval := congrArg Subtype.val h
        exact pow_ne_zero _ (Units.ne_zero g) hval.symm
      · exfalso
        have hval := congrArg Subtype.val h
        exact pow_ne_zero _ (Units.ne_zero g) hval
      · have hval : (g : F) ^ (n * p₁.1.1.1 + m * p₁.1.2.1) =
            (g : F) ^ (n * p₂.1.1.1 + m * p₂.1.2.1) := congrArg Subtype.val h
        obtain ⟨hi, hj⟩ := g_pow_crt_inj hg hnm hcop p₁.1.1.2 p₂.1.1.2 p₁.1.2.2 p₂.1.2.2 hval
        congr 1
        ext <;> assumption
    · rintro ⟨x, hx⟩
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨none, rfl⟩
      · obtain ⟨i, j, hi, hj, rfl⟩ := exists_g_pow_crt hg hnm hcop hx0
        have hp : i = 0 ∨ Odd j := (hfix_iff g hg hi hj).mp hx
        exact ⟨some ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hp⟩, rfl⟩
  have hS_card : Fintype.card S = k * (m + 1) := by
    let e : S ≃ Fin n ⊕ (Fin (m - 1) × Fin k) :=
      { toFun := fun p ↦
          if hi0 : p.1.1.1 = 0 then Sum.inl p.1.2
          else Sum.inr ⟨⟨p.1.1.1 - 1, by omega⟩,
            ⟨(p.1.2.1 - 1) / 2, by have hlt : p.1.2.1 < 2 * k := hn ▸ p.1.2.2; omega⟩⟩
        invFun := fun s ↦ match s with
          | Sum.inl j => ⟨⟨⟨0, hm.pos⟩, j⟩, Or.inl rfl⟩
          | Sum.inr ⟨i', r⟩ =>
              have hr_lt : 2 * r.1 + 1 < n := by
                have := r.2
                omega
              ⟨⟨⟨i'.1 + 1, by omega⟩, ⟨2 * r.1 + 1, hr_lt⟩⟩, Or.inr ⟨r.1, rfl⟩⟩
        left_inv := fun p ↦ by
          rcases p with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hp⟩
          by_cases hi0 : i = 0
          · subst hi0
            simp
          · have hodd : Odd j := hp.resolve_left hi0
            obtain ⟨r, hr⟩ := hodd
            have hmul : 2 * ((j - 1) / 2) + 1 = j := by omega
            have hsub : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)
            simp [hi0, hmul, hsub]
        right_inv := fun s ↦ by
          rcases s with j | ⟨⟨i', hi'⟩, ⟨r, hr⟩⟩
          · simp
          · simp }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.pos.ne'
    simp only [Nat.succ_sub_one, hn, Nat.mul_succ]
    ring
  rw [← Nat.card_congr (Equiv.ofBijective ψ hbij), Nat.card_eq_fintype_card,
    Fintype.card_option, hS_card, hn]
  have hmul : 2 * k * (m + 1) + 2 = (k * (m + 1) + 1) * 2 := by ring
  rw [hmul, Nat.mul_div_cancel _ (by decide)]

private lemma card_sub_fixed_div_two {m k n : ℕ} (hnm : n * m = Nat.card F - 1)
    (hn : n = 2 * k) (hm : Odd m) :
    (Nat.card F - (n * (m + 1) + 2) / 2) / 2 = n * (m - 1) / 4 := by
  have hpos : 0 < Nat.card F := Nat.card_pos
  have hcardF : Nat.card F = n * m + 1 := by omega
  obtain ⟨s, rfl⟩ := hm
  rw [hcardF, hn]
  have hm1 : 2 * k * (2 * s + 1 + 1) + 2 = (2 * k * (s + 1) + 1) * 2 := by ring
  have hm2 : 2 * k * (2 * s + 1 - 1) = (k * s) * 4 := by
    have : 2 * s + 1 - 1 = 2 * s := by omega
    rw [this]
    ring
  rw [hm1, Nat.mul_div_cancel _ (by decide), hm2, Nat.mul_div_cancel _ (by decide)]
  have hsub : 2 * k * (2 * s + 1) + 1 - (2 * k * (s + 1) + 1) = (k * s) * 2 := by
    have : 2 * k * (2 * s + 1) + 1 = (2 * k * (s + 1) + 1) + (k * s) * 2 := by ring
    omega
  rw [hsub, Nat.mul_div_cancel _ (by decide)]

end Proofs

section CycleType

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Section 4 Remark (lines 531–533)**: `restrictedQuadrinomial1 F m k t` has cycle type
$2^{n(m - 1)/4} + 1^{(n(m + 1) + 2)/2}$. -/
theorem cycleType_restrictedQuadrinomial1 {m k n t : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 2 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (ht_pos : 1 ≤ t) (ht : (t * m) % k = 2 % k) :
    (isInvolutivePoly_restrictedQuadrinomial1
      (F := F) hnm hn hk hm hcop ht_pos ht).toPerm.cycleType =
      Multiset.replicate (n * (m - 1) / 4) 2 := by
  have h0 : (restrictedQuadrinomial1 F m k t).eval 0 = 0 :=
    eval_restrictedQuadrinomial1_zero hk hm ht_pos ht
  have hfix : Nat.card {x : F // (restrictedQuadrinomial1 F m k t).eval x = x} =
      (n * (m + 1) + 2) / 2 := by
    refine fixedPoints_card_of_crt_odd_action hnm hn hm hcop h0 fun g hg {i j} hi hj ↦ ?_
    rw [eval_restrictedQuadrinomial1_pow hg hnm hn hk hm ht_pos ht hi.le j]
    split_ifs with heven
    · constructor
      · intro heq
        by_cases hi0 : i = 0
        · exact Or.inl hi0
        · obtain ⟨hi_eq, _⟩ := g_pow_crt_inj hg hnm hcop (by omega) hi hj hj heq
          left
          obtain ⟨s, hs⟩ := hm
          omega
      · rintro (rfl | hodd)
        · simp only [Nat.sub_zero]
          rw [← zpow_natCast, ← zpow_natCast]
          refine g_pow_zpow_eq_of_modEq_nm hg hnm ⟨1, ?_⟩
          push_cast
          ring
        · exact absurd heven (Nat.not_even_iff_odd.mpr hodd)
    · have hodd : Odd j := Nat.not_even_iff_odd.mp heven
      exact ⟨fun _ ↦ Or.inr hodd, fun _ ↦ rfl⟩
  have hinv := isInvolutivePoly_restrictedQuadrinomial1 (F := F) hnm hn hk hm hcop ht_pos ht
  rw [cycleType_of_involutive hinv.toPerm hinv]
  have hfix' : Nat.card {x : F // hinv.toPerm x = x} = (n * (m + 1) + 2) / 2 := hfix
  rw [hfix']
  congr 1
  exact card_sub_fixed_div_two hnm hn hm

private lemma cycleType_of_even_odd_action {f : F[X]} {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hm : Odd m) (hcop : Nat.Coprime m n)
    (hf0 : f.eval 0 = 0)
    (hfg : ∀ (g : Fˣ), IsGenerator g → ∀ {i : ℕ}, i ≤ m → ∀ (j : ℕ),
      f.eval ((g : F) ^ (n * i + m * j)) =
        if Even j then (g : F) ^ (n * i + m * j) else (g : F) ^ (n * (m - i) + m * j)) :
    (isInvolutivePoly_of_even_odd_action hnm hcop hf0 hfg).toPerm.cycleType =
      Multiset.replicate (n * (m - 1) / 4) 2 := by
  have hfix : Nat.card {x : F // f.eval x = x} = (n * (m + 1) + 2) / 2 := by
    refine fixedPoints_card_of_crt_action hnm hn hm hcop hf0 fun g hg {i j} hi hj ↦ ?_
    rw [hfg g hg hi.le j]
    split_ifs with heven
    · exact ⟨fun _ ↦ Or.inr heven, fun _ ↦ rfl⟩
    · constructor
      · intro heq
        by_cases hi0 : i = 0
        · exact Or.inl hi0
        · obtain ⟨hi_eq, _⟩ := g_pow_crt_inj hg hnm hcop (by omega) hi hj hj heq
          left
          obtain ⟨s, hs⟩ := hm
          omega
      · rintro (rfl | heven')
        · simp only [Nat.sub_zero]
          rw [← zpow_natCast, ← zpow_natCast]
          refine g_pow_zpow_eq_of_modEq_nm hg hnm ⟨1, ?_⟩
          push_cast
          ring
        · exact absurd heven' heven
  have hinv := isInvolutivePoly_of_even_odd_action hnm hcop hf0 hfg
  rw [cycleType_of_involutive hinv.toPerm hinv]
  have hfix' : Nat.card {x : F // hinv.toPerm x = x} = (n * (m + 1) + 2) / 2 := hfix
  rw [hfix']
  congr 1
  exact card_sub_fixed_div_two hnm hn hm

/-- **Section 4 Remark (lines 531–533)**: `restrictedQuadrinomial2NegOne F m k` has cycle type
$2^{n(m - 1)/4} + 1^{(n(m + 1) + 2)/2}$. -/
theorem cycleType_restrictedQuadrinomial2NegOne {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = k - 1) :
    (isInvolutivePoly_restrictedQuadrinomial2NegOne
      (F := F) hnm hn hk hm hcop hmod).toPerm.cycleType =
      Multiset.replicate (n * (m - 1) / 4) 2 :=
  cycleType_of_even_odd_action hnm hn hm hcop
    (eval_restrictedQuadrinomial2NegOne_zero hk hm hmod)
    (fun _ hg _ hi j ↦ eval_restrictedQuadrinomial2NegOne_pow hg hnm hn hk hm hmod hi j)

/-- **Section 4 Remark (lines 531–533)**: `restrictedQuadrinomial2PosOne F m k` has cycle type
$2^{n(m - 1)/4} + 1^{(n(m + 1) + 2)/2}$. -/
theorem cycleType_restrictedQuadrinomial2PosOne {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = 1) :
    (isInvolutivePoly_restrictedQuadrinomial2PosOne
      (F := F) hnm hn hk hm hcop hmod).toPerm.cycleType =
      Multiset.replicate (n * (m - 1) / 4) 2 :=
  cycleType_of_even_odd_action hnm hn hm hcop
    (eval_restrictedQuadrinomial2PosOne_zero hk hm)
    (fun _ hg _ hi j ↦ eval_restrictedQuadrinomial2PosOne_pow hg hnm hn hk hm hmod hi j)

/-- **Section 4 Remark (lines 531–533)**: `restrictedQuadrinomial2PosTwo F m k` has cycle type
$2^{n(m - 1)/4} + 1^{(n(m + 1) + 2)/2}$. -/
theorem cycleType_restrictedQuadrinomial2PosTwo {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = 2) :
    (isInvolutivePoly_restrictedQuadrinomial2PosTwo
      (F := F) hnm hn hk hm hcop hmod).toPerm.cycleType =
      Multiset.replicate (n * (m - 1) / 4) 2 :=
  cycleType_of_even_odd_action hnm hn hm hcop
    (eval_restrictedQuadrinomial2PosTwo_zero hk hm hmod)
    (fun _ hg _ hi j ↦ eval_restrictedQuadrinomial2PosTwo_pow hg hnm hn hk hm hcop hmod hi j)

/-- **Section 4 Remark (lines 531–533)**: `restrictedQuadrinomial2NegTwo F m k` has cycle type
$2^{n(m - 1)/4} + 1^{(n(m + 1) + 2)/2}$. -/
theorem cycleType_restrictedQuadrinomial2NegTwo {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = k - 2) :
    (isInvolutivePoly_restrictedQuadrinomial2NegTwo
      (F := F) hnm hn hk hm hcop hmod).toPerm.cycleType =
      Multiset.replicate (n * (m - 1) / 4) 2 :=
  cycleType_of_even_odd_action hnm hn hm hcop
    (eval_restrictedQuadrinomial2NegTwo_zero hk hm)
    (fun _ hg _ hi j ↦ eval_restrictedQuadrinomial2NegTwo_pow hg hnm hn hk hm hcop hmod hi j)

end CycleType

section Permutations

variable {F : Type*} [Field F] [Finite F]

/-- **Theorem 7 (`\label{t8}`, Branch 1)**: `restrictedQuadrinomial2NegOne F m k` is a permutation
polynomial over $F$. -/
theorem isPermutation_restrictedQuadrinomial2NegOne {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = k - 1) :
    (restrictedQuadrinomial2NegOne F m k).IsPermutation :=
  (isInvolutivePoly_restrictedQuadrinomial2NegOne hnm hn hk hm hcop hmod).isPermutation

/-- **Theorem 7 (`\label{t8}`, Branch 2)**: `restrictedQuadrinomial2PosOne F m k` is a permutation
polynomial over $F$. -/
theorem isPermutation_restrictedQuadrinomial2PosOne {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = 1) :
    (restrictedQuadrinomial2PosOne F m k).IsPermutation :=
  (isInvolutivePoly_restrictedQuadrinomial2PosOne hnm hn hk hm hcop hmod).isPermutation

/-- **Theorem 7 (`\label{t8}`, Branch 3)**: `restrictedQuadrinomial2PosTwo F m k` is a permutation
polynomial over $F$. -/
theorem isPermutation_restrictedQuadrinomial2PosTwo {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = 2) :
    (restrictedQuadrinomial2PosTwo F m k).IsPermutation :=
  (isInvolutivePoly_restrictedQuadrinomial2PosTwo hnm hn hk hm hcop hmod).isPermutation

/-- **Theorem 7 (`\label{t8}`, Branch 4)**: `restrictedQuadrinomial2NegTwo F m k` is a permutation
polynomial over $F$. -/
theorem isPermutation_restrictedQuadrinomial2NegTwo {m k n : ℕ}
    (hnm : n * m = Nat.card F - 1) (hn : n = 2 * k) (hk : 3 ≤ k) (hm : Odd m)
    (hcop : Nat.Coprime m n) (hmod : m % k = k - 2) :
    (restrictedQuadrinomial2NegTwo F m k).IsPermutation :=
  (isInvolutivePoly_restrictedQuadrinomial2NegTwo hnm hn hk hm hcop hmod).isPermutation

end Permutations

section ConcreteWitnesses

local instance instFactPrime31 : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance instFactPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance instFactPrime71 : Fact (Nat.Prime 71) := ⟨by decide⟩

example : IsInvolutivePoly (restrictedQuadrinomial2NegOne (ZMod 31) 5 3) :=
  isInvolutivePoly_restrictedQuadrinomial2NegOne (F := ZMod 31) (n := 6)
    (by rw [Nat.card_zmod]) rfl (by decide) ⟨2, rfl⟩ (by decide) (by decide)

example : IsInvolutivePoly (restrictedQuadrinomial2PosOne (ZMod 43) 7 3) :=
  isInvolutivePoly_restrictedQuadrinomial2PosOne (F := ZMod 43) (n := 6)
    (by rw [Nat.card_zmod]) rfl (by decide) ⟨3, rfl⟩ (by decide) (by decide)

example : IsInvolutivePoly (restrictedQuadrinomial2PosTwo (ZMod 71) 7 5) :=
  isInvolutivePoly_restrictedQuadrinomial2PosTwo (F := ZMod 71) (n := 10)
    (by rw [Nat.card_zmod]) rfl (by decide) ⟨3, rfl⟩ (by decide) (by decide)

example : IsInvolutivePoly (restrictedQuadrinomial2NegTwo (ZMod 31) 3 5) :=
  isInvolutivePoly_restrictedQuadrinomial2NegTwo (F := ZMod 31) (n := 10)
    (by rw [Nat.card_zmod]) rfl (by decide) ⟨1, rfl⟩ (by decide) (by decide)

example :
    (isInvolutivePoly_restrictedQuadrinomial2PosOne (F := ZMod 43) (m := 7) (k := 3) (n := 6)
      (by rw [Nat.card_zmod]) rfl (by decide) ⟨3, rfl⟩ (by decide) (by decide)).toPerm.cycleType =
      Multiset.replicate 9 2 :=
  cycleType_restrictedQuadrinomial2PosOne (F := ZMod 43) (m := 7) (k := 3) (n := 6)
    (by rw [Nat.card_zmod]) rfl (by decide) ⟨3, rfl⟩ (by decide) (by decide)

end ConcreteWitnesses

end Papers.arxiv_2311_14240
