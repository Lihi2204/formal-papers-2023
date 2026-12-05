module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirpa Garg, Sartaj Ul Hasan, Pantelimon
   Stanica, "The differential properties of certain permutation polynomials over finite fields",
   arXiv:2310.20205 (v1), https://arxiv.org/abs/2310.20205, DOI:
   https://doi.org/10.1142/S012905412550008X. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20205.EvenCharThree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Outside-Subfield $c$-Differential Uniformity of the Char-$3$ Permutation Family

This module formalizes the sharp 3-way $c$-differential uniformity classification for
$c \in \mathbb{F}_{3^{2m}} \setminus \mathbb{F}_{3^m}$ (**Repaired Theorem 4.1(2)**)
and its unconditional even-$m$ specialization from Kirpa Garg, Sartaj Ul Hasan, and Pantelimon
Stănică, *The differential properties of certain permutation polynomials over finite fields*
(`arXiv:2310.20205`), verified under standard Lean axioms:

1. **Sharp 3-way classification outside $\mathbb{F}_{3^m}$**:
   - `Papers.arxiv_2310_20205.cDifferentialUniformity_permPolyT6_outside_subfield`: over a
     finite field $K$ of characteristic $3$ and cardinality $3^{2m}$ ($m \ge 1$), for any
     $\delta \in K$ (in particular when $1 - t^4 \in (\mathbb{F}_{3^m}^\times)^2$ where
     $t = \mathrm{Tr}_m^{2m}(\delta)$),
     $F(X) = (X^{3^m} - X + \delta)^{3^m + 4} + (X^{3^m} - X + \delta)^5 + X$, and
     $c \in K \setminus \mathbb{F}_{3^m}$ with $\mu = (1 - c)^{-3^m} - (1 - c)^{-1}$, the
     $c$-differential uniformity of $F$ is:
     - $1$ if $t = 0$;
     - $3^m$ if $t \neq 0$ and $t^4 + \mu^2 (1 - t^4) = 0$;
     - $3$ otherwise.
2. **Unconditional even-$m$ specialization**:
   - `Papers.arxiv_2310_20205.cDifferentialUniformity_permPolyT6_outside_subfield_of_even`: when
     $m$ is even and $t \neq 0$, $-1$ is a square in $\mathbb{F}_{3^m}$ while $\mu^2$ is a
     nonsquare in $\mathbb{F}_{3^m}$, so $t^4 + \mu^2 (1 - t^4) \neq 0$ automatically and
     ${}_c\Delta_F = 3$ for every $c \in K \setminus \mathbb{F}_{3^m}$.

## Main declarations

* `Papers.arxiv_2310_20205.cDifferentialUniformity_permPolyT6_outside_subfield`
* `Papers.arxiv_2310_20205.cDifferentialUniformity_permPolyT6_outside_subfield_of_even`

## Source correspondence

* Theorem 4.1(2) (`\label{T6}`, `main.tex`, lines 963–969,
  1089–1130): `Papers.arxiv_2310_20205.cDifferentialUniformity_permPolyT6_outside_subfield`
  (repaired) and
  `Papers.arxiv_2310_20205.cDifferentialUniformity_permPolyT6_outside_subfield_of_even`
  (even-$m$ specialization).

## Formalization notes

Theorem 4.1(2) (`\label{T6}`, `main.tex`, lines 963–969) states
that ${}_c\Delta_F = 3$ for every $c \in \mathbb{F}_{3^{2m}} \setminus \mathbb{F}_{3^m}$ under
$1 - \mathrm{Tr}_m^{2m}(\delta)^4 \in (\mathbb{F}_{3^m}^\times)^2$. Two boundary cases yield a
different value:
1. When $\mathrm{Tr}_m^{2m}(\delta) = 0$, $F(x) = x$ identically on $\mathbb{F}_{3^{2m}}$, so
   ${}_c\Delta_F = 1$.
2. When $m$ is odd, $t = \mathrm{Tr}_m^{2m}(\delta) \neq 0$, and $t^4 + \mu^2 (1 - t^4) = 0$ where
   $\mu = (1 - c)^{-3^m} - (1 - c)^{-1}$, the cubic differential equation degenerates at shifts
   $a$ with $\mu (a^{3^m} - a) = t$, yielding ${}_c\Delta_F = 3^m$.
See `Papers/arxiv_2310_20205/README.md` (`## Formalization Notes`) for details.
-/

public section

namespace Papers.arxiv_2310_20205

open Finset Polynomial FiniteField

section CharThreeEvenOutside

private lemma outside_frobeniusPow_charThree_props
    {K : Type*} [Field K] [Finite K] [CharP K 3] [Algebra (ZMod 3) K]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 3 ^ (2 * m))
    {δ c : K} (hc_not_mem : c ∉ IntermediateField.frobeniusPow (ZMod 3) K m) :
    c ≠ 1 ∧ 1 - c ≠ 0 ∧
      ((1 - c)⁻¹) ^ (3 ^ m) - (1 - c)⁻¹ ≠ 0 ∧
      (((1 - c)⁻¹) ^ (3 ^ m) - (1 - c)⁻¹) ^ (3 ^ m) =
        -(((1 - c)⁻¹) ^ (3 ^ m) - (1 - c)⁻¹) ∧
      (∀ z : K, (z ^ (3 ^ m)) ^ (3 ^ m) = z) ∧
      (relTrace 3 m (2 * m) δ) ^ (3 ^ m) = relTrace 3 m (2 * m) δ := by
  let _ := Fintype.ofFinite K
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : ExpChar K 3 := ExpChar.prime Nat.prime_three
  have hc_ne_frob : c ^ (3 ^ m) ≠ c := by rwa [mem_frobeniusPow_zmod_iff] at hc_not_mem
  have hc_ne_one : c ≠ 1 := by
    rintro rfl
    exact hc_ne_frob (one_pow _)
  have h1c_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc_ne_one.symm
  have hμ_ne : ((1 - c)⁻¹) ^ (3 ^ m) - (1 - c)⁻¹ ≠ 0 := by
    intro hμ0
    have hd_fix : ((1 - c)⁻¹) ^ (3 ^ m) = (1 - c)⁻¹ := sub_eq_zero.mp hμ0
    rw [inv_pow] at hd_fix
    have h1c_fix : (1 - c) ^ (3 ^ m) = 1 - c := inv_injective hd_fix
    rw [sub_pow_expChar_pow, one_pow] at h1c_fix
    exact hc_ne_frob (sub_right_inj.mp h1c_fix)
  have hx_card : ∀ z : K, (z ^ (3 ^ m)) ^ (3 ^ m) = z := by
    intro z
    have hexp : m + m = 2 * m := by omega
    rw [← pow_mul, ← pow_add, hexp, ← hcard, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card z
  have hμ_neg : (((1 - c)⁻¹) ^ (3 ^ m) - (1 - c)⁻¹) ^ (3 ^ m) =
      -(((1 - c)⁻¹) ^ (3 ^ m) - (1 - c)⁻¹) := by
    rw [sub_pow_expChar_pow, hx_card (1 - c)⁻¹]
    ring
  have ht_mem : (relTrace 3 m (2 * m) δ) ^ (3 ^ m) = relTrace 3 m (2 * m) δ := by
    have hmem := relTrace_mem_frobeniusPow (K := K) (p := 3) hm ⟨2, by ring⟩ hcard δ
    rwa [mem_frobeniusPow_zmod_iff] at hmem
  exact ⟨hc_ne_one, h1c_ne, hμ_ne, hμ_neg, hx_card, ht_mem⟩

/-- Bijection between solutions $x \in K$ of $F(x + a) - c F(x) = b$ ($c \notin \mathbb{F}_{3^m}$)
and roots $w \in V_-$ ($w^{3^m} = -w$) of the cubic equation
$t (\mu w_a - t) w^3 + (1 - t^4 + \mu t w_a^3) w = \gamma_{a, b}$ on $V_-$. -/
private lemma cDDTEntry_permPolyT6_eq_card_roots_on_skew
    {K : Type*} [Field K] [Finite K] [CharP K 3] [Algebra (ZMod 3) K]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 3 ^ (2 * m))
    {δ c : K} (hc_not_mem : c ∉ IntermediateField.frobeniusPow (ZMod 3) K m)
    (a : K) :
    let t := relTrace 3 m (2 * m) δ
    let d := (1 - c)⁻¹
    let μ := d ^ (3 ^ m) - d
    let w_a := a ^ (3 ^ m) - a
    let α_a := t * (μ * w_a - t)
    let β_a := 1 - t ^ 4 + μ * t * w_a ^ 3
    (∀ b : K, ∃ γ : K,
      cDDTEntry (fun x : K ↦ (permPolyT6 m δ).eval x) c a b =
        Nat.card {w : K // w ^ (3 ^ m) = -w ∧ α_a * w ^ 3 + β_a * w = γ}) ∧
    (∀ w₀ : K, w₀ ^ (3 ^ m) = -w₀ → ∃ b₀ : K,
      cDDTEntry (fun x : K ↦ (permPolyT6 m δ).eval x) c a b₀ =
        Nat.card {w : K // w ^ (3 ^ m) = -w ∧
          α_a * w ^ 3 + β_a * w = α_a * w₀ ^ 3 + β_a * w₀}) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : ExpChar K 3 := ExpChar.prime Nat.prime_three
  have h3 : (3 : K) = 0 := charThree_three_eq_zero
  dsimp only
  obtain ⟨-, h1c_ne, -, -, hx_card, ht_mem⟩ :=
    outside_frobeniusPow_charThree_props hm hcard (δ := δ) hc_not_mem
  set t := relTrace 3 m (2 * m) δ
  set d := (1 - c)⁻¹
  set μ := d ^ (3 ^ m) - d
  have ht_def : t = δ + δ ^ (3 ^ m) := relTrace_two_mul 3 hm δ
  set w_a := a ^ (3 ^ m) - a
  set α_a := t * (μ * w_a - t)
  set β_a := 1 - t ^ 4 + μ * t * w_a ^ 3
  have hw_a_neg : w_a ^ (3 ^ m) = -w_a := by
    dsimp only [w_a]
    rw [sub_pow_expChar_pow, hx_card a]
    ring
  have hdiff_F : ∀ x : K,
      (permPolyT6 m δ).eval (x + a) - (permPolyT6 m δ).eval x =
        t * (((x ^ (3 ^ m) - x) + w_a + δ) ^ 4 - ((x ^ (3 ^ m) - x) + δ) ^ 4) + a := by
    intro x
    rw [eval_permPolyT6_eq_relTrace_mul_pow_four hm hcard δ (x + a),
      eval_permPolyT6_eq_relTrace_mul_pow_four hm hcard δ x]
    have hxa : (x + a) ^ (3 ^ m) - (x + a) = (x ^ (3 ^ m) - x) + w_a := by
      dsimp only [w_a]
      rw [add_pow_expChar_pow]
      ring
    rw [hxa]
    change t * (x ^ 3 ^ m - x + w_a + δ) ^ 4 + (x + a) -
      (t * (x ^ 3 ^ m - x + δ) ^ 4 + x) = _
    ring
  let Φ : K → K → K := fun b' w ↦
    d * (b' - a - t * ((w + w_a + δ) ^ 4 - (w + δ) ^ 4)) - t * (w + δ) ^ 4
  have hderiv_iff : ∀ (b' x : K),
      cDerivative (fun z : K ↦ (permPolyT6 m δ).eval z) c a x = b' ↔
        x = Φ b' (x ^ (3 ^ m) - x) := by
    intro b' x
    rw [cDerivative_apply]
    have hid : (permPolyT6 m δ).eval (x + a) - c * (permPolyT6 m δ).eval x =
        ((permPolyT6 m δ).eval (x + a) - (permPolyT6 m δ).eval x) +
          (1 - c) * (permPolyT6 m δ).eval x := by ring
    rw [hid, hdiff_F x, eval_permPolyT6_eq_relTrace_mul_pow_four hm hcard δ x]
    set Qx := ((x ^ (3 ^ m) - x) + w_a + δ) ^ 4 - ((x ^ (3 ^ m) - x) + δ) ^ 4
    set Rx := (x ^ (3 ^ m) - x + δ) ^ 4
    change t * Qx + a + (1 - c) * (t * Rx + x) = b' ↔
      x = d * (b' - a - t * Qx) - t * Rx
    constructor
    · intro hEq
      dsimp only [d]
      apply mul_left_cancel₀ h1c_ne
      have h1 : (1 - c) * x = (b' - a - t * Qx) - (1 - c) * (t * Rx) := by
        linear_combination hEq
      have h2 : (1 - c) * ((1 - c)⁻¹ * (b' - a - t * Qx) - t * Rx) =
          (b' - a - t * Qx) - (1 - c) * (t * Rx) := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h1c_ne, one_mul]
      exact h1.trans h2.symm
    · intro hx
      dsimp only [d] at hx
      have hx' : (1 - c) * x = (b' - a - t * Qx) - (1 - c) * (t * Rx) := by
        calc
          (1 - c) * x = (1 - c) * ((1 - c)⁻¹ * (b' - a - t * Qx) - t * Rx) :=
            congrArg ((1 - c) * ·) hx
          _ = (b' - a - t * Qx) - (1 - c) * (t * Rx) := by
            rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h1c_ne, one_mul]
      linear_combination hx'
  have hquartic_diff : ∀ y : K, (t - y) ^ 4 - y ^ 4 = t ^ 4 - t ^ 3 * y - t * y ^ 3 := by
    intro y
    calc
      (t - y) ^ 4 - y ^ 4
        = (t ^ 4 - t ^ 3 * y - t * y ^ 3) -
            3 * (t ^ 3 * y - 2 * t ^ 2 * y ^ 2 + t * y ^ 3) := by
          ring
      _ = t ^ 4 - t ^ 3 * y - t * y ^ 3 := by rw [h3, zero_mul, sub_zero]
  have hquartic_shift : ∀ y z : K, (y + z) ^ 4 - y ^ 4 = y ^ 3 * z + y * z ^ 3 + z ^ 4 := by
    intro y z
    calc
      (y + z) ^ 4 - y ^ 4 = (y ^ 3 * z + y * z ^ 3 + z ^ 4) +
          3 * (y ^ 3 * z + 2 * y ^ 2 * z ^ 2 + y * z ^ 3) := by ring
      _ = y ^ 3 * z + y * z ^ 3 + z ^ 4 := by rw [h3, zero_mul, add_zero]
  let Γ : K → K := fun b' ↦
    d ^ (3 ^ m) * (b' ^ (3 ^ m) - a ^ (3 ^ m)) - d * (b' - a) +
      d ^ (3 ^ m) * t * (t ^ 3 * w_a + t * w_a ^ 3) -
      μ * t * (δ ^ 3 * w_a + δ * w_a ^ 3 + w_a ^ 4) -
      t ^ 5 + t ^ 4 * δ + t ^ 2 * δ ^ 3
  have hΦ_skew : ∀ (b' w : K), w ^ (3 ^ m) = -w →
      ((Φ b' w) ^ (3 ^ m) - Φ b' w = w ↔ α_a * w ^ 3 + β_a * w = Γ b') := by
    intro b' w hw_neg
    have hwd_frob : (w + δ) ^ (3 ^ m) = t - (w + δ) := by
      rw [add_pow_expChar_pow, hw_neg, ht_def]
      ring
    have hwwd_frob : (w + w_a + δ) ^ (3 ^ m) = t - (w + w_a + δ) := by
      rw [add_pow_expChar_pow, add_pow_expChar_pow, hw_neg, hw_a_neg, ht_def]
      ring
    set Q := (w + w_a + δ) ^ 4 - (w + δ) ^ 4
    have hQ_frob : Q ^ (3 ^ m) = Q - (t ^ 3 * w_a + t * w_a ^ 3) := by
      have hQ1 : Q ^ (3 ^ m) = (t - (w + w_a + δ)) ^ 4 - (t - (w + δ)) ^ 4 := by
        dsimp only [Q]
        rw [sub_pow_expChar_pow, ← pow_mul, mul_comm 4, pow_mul, hwwd_frob,
          ← pow_mul, mul_comm 4, pow_mul, hwd_frob]
      have hQ2 : ((t - (w + w_a + δ)) ^ 4 - (w + w_a + δ) ^ 4) -
          ((t - (w + δ)) ^ 4 - (w + δ) ^ 4) = -(t ^ 3 * w_a + t * w_a ^ 3) := by
        rw [hquartic_diff (w + w_a + δ), hquartic_diff (w + δ)]
        have hc1 : (w + w_a + δ) ^ 3 - (w + δ) ^ 3 = w_a ^ 3 := by
          have heq : w + w_a + δ = (w + δ) + w_a := by ring
          rw [heq]
          linear_combination ((w + δ) ^ 2 * w_a + (w + δ) * w_a ^ 2) * h3
        linear_combination -t * hc1
      linear_combination hQ1 + hQ2
    have hQ_val : Q = w_a * w ^ 3 + w_a ^ 3 * w + (δ ^ 3 * w_a + δ * w_a ^ 3 + w_a ^ 4) := by
      have heq : w + w_a + δ = (w + δ) + w_a := by ring
      dsimp only [Q]
      rw [heq, hquartic_shift (w + δ) w_a]
      have hc2 : (w + δ) ^ 3 = w ^ 3 + δ ^ 3 := by
        linear_combination (w ^ 2 * δ + w * δ ^ 2) * h3
      rw [hc2]
      ring
    have hwd4_frob : ((w + δ) ^ 4) ^ (3 ^ m) - (w + δ) ^ 4 =
        t ^ 4 - t ^ 3 * w - t ^ 3 * δ - t * w ^ 3 - t * δ ^ 3 := by
      rw [← pow_mul, mul_comm 4, pow_mul, hwd_frob, hquartic_diff (w + δ)]
      have hc2 : (w + δ) ^ 3 = w ^ 3 + δ ^ 3 := by
        linear_combination (w ^ 2 * δ + w * δ ^ 2) * h3
      rw [hc2]
      ring
    have hΦ_frob : (Φ b' w) ^ (3 ^ m) - Φ b' w =
        d ^ (3 ^ m) * (b' ^ (3 ^ m) - a ^ (3 ^ m)) - d * (b' - a) -
          t * (d ^ (3 ^ m) * Q ^ (3 ^ m) - d * Q) -
          t * (((w + δ) ^ 4) ^ (3 ^ m) - (w + δ) ^ 4) := by
      change (d * (b' - a - t * Q) - t * (w + δ) ^ 4) ^ (3 ^ m) -
          (d * (b' - a - t * Q) - t * (w + δ) ^ 4) = _
      rw [sub_pow_expChar_pow, mul_pow, mul_pow, sub_pow_expChar_pow, sub_pow_expChar_pow,
        mul_pow, ht_mem]
      ring
    have hdQ : d ^ (3 ^ m) * Q ^ (3 ^ m) - d * Q =
        μ * Q - d ^ (3 ^ m) * (t ^ 3 * w_a + t * w_a ^ 3) := by
      rw [hQ_frob]
      dsimp only [μ]
      ring
    have hdiff_id : ((Φ b' w) ^ (3 ^ m) - Φ b' w) - w =
        Γ b' - (α_a * w ^ 3 + β_a * w) := by
      rw [hΦ_frob, hdQ, hQ_val, hwd4_frob]
      dsimp only [Γ, α_a, β_a]
      ring
    constructor
    · intro hEq
      have h0 : ((Φ b' w) ^ (3 ^ m) - Φ b' w) - w = 0 := sub_eq_zero.mpr hEq
      rw [hdiff_id] at h0
      exact (sub_eq_zero.mp h0).symm
    · intro hEq
      have h0 : ((Φ b' w) ^ (3 ^ m) - Φ b' w) - w = 0 := by
        rw [hdiff_id, hEq, sub_self]
      exact sub_eq_zero.mp h0
  have hcard_eq : ∀ b' : K,
      cDDTEntry (fun x : K ↦ (permPolyT6 m δ).eval x) c a b' =
        Nat.card {w : K // w ^ (3 ^ m) = -w ∧ α_a * w ^ 3 + β_a * w = Γ b'} := by
    intro b'
    rw [cDDTEntry_def]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1 ^ (3 ^ m) - x.1, ?_⟩
        invFun := fun w ↦ ⟨Φ b' w.1, ?_⟩
        left_inv := fun x ↦ Subtype.ext ((hderiv_iff b' x.1).mp x.2).symm
        right_inv := fun w ↦ Subtype.ext ((hΦ_skew b' w.1 w.2.1).mpr w.2.2) }
    · have hx : x.1 = Φ b' (x.1 ^ (3 ^ m) - x.1) := (hderiv_iff b' x.1).mp x.2
      have hw_neg : (x.1 ^ (3 ^ m) - x.1) ^ (3 ^ m) = -(x.1 ^ (3 ^ m) - x.1) := by
        rw [sub_pow_expChar_pow, hx_card x.1]
        ring
      refine ⟨hw_neg, (hΦ_skew b' (x.1 ^ (3 ^ m) - x.1) hw_neg).mp ?_⟩
      exact congrArg (fun z : K ↦ z ^ (3 ^ m) - z) hx.symm
    · have hw_eq : (Φ b' w.1) ^ (3 ^ m) - Φ b' w.1 = w.1 :=
        (hΦ_skew b' w.1 w.2.1).mpr w.2.2
      rw [hderiv_iff, hw_eq]
  refine ⟨fun b ↦ ⟨Γ b, hcard_eq b⟩, ?_⟩
  intro w₀ hw₀_neg
  obtain ⟨-, hsurj_V⟩ := card_frob_neg_charThree hcard
  rcases hsurj_V w₀ hw₀_neg with ⟨x₀, hx₀⟩
  let b₀ := cDerivative (fun x : K ↦ (permPolyT6 m δ).eval x) c a x₀
  have hx₀_Φ : x₀ = Φ b₀ w₀ := by
    have h := (hderiv_iff b₀ x₀).mp rfl
    rwa [hx₀] at h
  have hw₀_Γ : α_a * w₀ ^ 3 + β_a * w₀ = Γ b₀ := by
    apply (hΦ_skew b₀ w₀ hw₀_neg).mp
    rw [← hx₀_Φ, hx₀]
  refine ⟨b₀, ?_⟩
  rw [hcard_eq b₀, hw₀_Γ]

/-- Root-count bound for an additive cubic polynomial $\alpha w^3 + \beta w = \gamma$ on
$V_- = \{w \in K : w^{3^m} = -w\}$: if $(\alpha, \beta) \neq (0, 0)$, there are at most $3$
solutions in $V_-$. -/
private lemma card_cubic_on_skew_le_three {K : Type*} [Field K] [Finite K] [CharP K 3]
    {m : ℕ} {α β : K} (hnot_both : ¬ (α = 0 ∧ β = 0)) (γ : K) :
    Nat.card {w : K // w ^ (3 ^ m) = -w ∧ α * w ^ 3 + β * w = γ} ≤ 3 := by
  classical
  let _ := Fintype.ofFinite K
  by_cases hne : Nonempty {w : K // w ^ (3 ^ m) = -w ∧ α * w ^ 3 + β * w = γ}
  · rcases hne with ⟨⟨w₀, -, hw₀_eq⟩⟩
    have h3 : (3 : K) = 0 := charThree_three_eq_zero
    let P : K[X] := C α * X ^ 3 + C β * X
    have hP_ne : P ≠ 0 := fun hP0 ↦ hnot_both
      ⟨by simpa [P] using congrArg (fun p : K[X] ↦ p.coeff 3) hP0,
       by simpa [P] using congrArg (fun p : K[X] ↦ p.coeff 1) hP0⟩
    have hdeg : P.natDegree ≤ 3 := (natDegree_add_le _ _).trans
      (max_le (natDegree_C_mul_X_pow_le α 3)
        (by simpa using (natDegree_C_mul_X_pow_le β 1).trans (by decide : 1 ≤ 3)))
    let S : Finset K := Finset.univ.filter
      (fun w : K ↦ w ^ (3 ^ m) = -w ∧ α * w ^ 3 + β * w = γ)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let f : K ↪ K := ⟨fun w ↦ w - w₀, sub_left_injective⟩
    have hmap_sub : S.map f ⊆ P.roots.toFinset := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨w, hwS, rfl⟩
      rcases (Finset.mem_filter.mp hwS).2 with ⟨-, hw_eq⟩
      rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
      dsimp only [P, f, Function.Embedding.coeFn_mk]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X]
      have hcube : (w - w₀) ^ 3 = w ^ 3 - w₀ ^ 3 := by
        linear_combination (-w ^ 2 * w₀ + w * w₀ ^ 2) * h3
      rw [hcube]
      linear_combination hw_eq - hw₀_eq
    exact (Finset.card_map f).symm.trans_le
      ((Finset.card_le_card hmap_sub).trans
        ((Multiset.toFinset_card_le P.roots).trans ((card_roots' P).trans hdeg)))
  · rw [not_nonempty_iff] at hne
    rw [Nat.card_eq_fintype_card, @Fintype.card_eq_zero _ _ hne]
    decide

private lemma three_le_card_cubic_on_skew {K : Type*} [Field K] [Finite K] [CharP K 3]
    {m : ℕ} {α β w₁ : K} (hw₁_neg : w₁ ^ (3 ^ m) = -w₁) (hw₁_ne : w₁ ≠ 0)
    (hw₁_root : α * w₁ ^ 2 + β = 0) :
    3 ≤ Nat.card {w : K // w ^ (3 ^ m) = -w ∧ α * w ^ 3 + β * w = 0} := by
  let _ := Fintype.ofFinite K
  classical
  have hw₁_ne_neg : w₁ ≠ -w₁ := fun hEq ↦ hw₁_ne
    ((mul_eq_zero.mp (show (2 : K) * w₁ = 0 by linear_combination hEq)).resolve_left
      charThree_two_ne_zero)
  have h0_mem : (0 : K) ^ (3 ^ m) = -(0 : K) ∧ α * (0 : K) ^ 3 + β * 0 = 0 :=
    ⟨by rw [zero_pow (pow_ne_zero m (by decide : 3 ≠ 0)), neg_zero], by ring⟩
  have hw₁_mem : w₁ ^ (3 ^ m) = -w₁ ∧ α * w₁ ^ 3 + β * w₁ = 0 :=
    ⟨hw₁_neg, by calc
      α * w₁ ^ 3 + β * w₁ = (α * w₁ ^ 2 + β) * w₁ := by ring
      _ = 0 := by rw [hw₁_root, zero_mul]⟩
  have hnw₁_mem : (-w₁) ^ (3 ^ m) = -(-w₁) ∧ α * (-w₁) ^ 3 + β * (-w₁) = 0 :=
    ⟨by rw [(Odd.pow (by decide : Odd 3)).neg_pow, hw₁_neg], by calc
      α * (-w₁) ^ 3 + β * (-w₁) = -(α * w₁ ^ 2 + β) * w₁ := by ring
      _ = 0 := by rw [hw₁_root, neg_zero, zero_mul]⟩
  let z₀ : {w : K // w ^ (3 ^ m) = -w ∧ α * w ^ 3 + β * w = 0} := ⟨0, h0_mem⟩
  let z₁ : {w : K // w ^ (3 ^ m) = -w ∧ α * w ^ 3 + β * w = 0} := ⟨w₁, hw₁_mem⟩
  let z₂ : {w : K // w ^ (3 ^ m) = -w ∧ α * w ^ 3 + β * w = 0} := ⟨-w₁, hnw₁_mem⟩
  have h01 : z₀ ≠ z₁ := fun h ↦ hw₁_ne (congrArg Subtype.val h).symm
  have h02 : z₀ ≠ z₂ := fun h ↦ neg_ne_zero.mpr hw₁_ne (congrArg Subtype.val h).symm
  have h12 : z₁ ≠ z₂ := fun h ↦ hw₁_ne_neg (congrArg Subtype.val h)
  rw [Nat.card_eq_fintype_card]
  calc
    3 = ({z₀, z₁, z₂} : Finset _).card := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card _ := rfl

/-- Over a finite field $K$ of characteristic $3$ and cardinality $3^{2m}$ ($m \ge 1$), for any
$\delta \in K$ (in particular when
$1 - \mathrm{Tr}_m^{2m}(\delta)^4 \in (\mathbb{F}_{3^m}^\times)^2$) and
$c \in K \setminus \mathbb{F}_{3^m}$, set $t = \mathrm{Tr}_m^{2m}(\delta)$ and
$\mu = (1 - c)^{-3^m} - (1 - c)^{-1}$. Then the $c$-differential uniformity of
$F(X) = (X^{3^m} - X + \delta)^{3^m + 4} + (X^{3^m} - X + \delta)^5 + X$ is:
- $1$ if $t = 0$;
- $3^m$ if $t \neq 0$ and $t^4 + \mu^2 (1 - t^4) = 0$;
- $3$ otherwise. -/
theorem cDifferentialUniformity_permPolyT6_outside_subfield
    {K : Type*} [Field K] [Finite K] [CharP K 3] [Algebra (ZMod 3) K]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 3 ^ (2 * m))
    {δ c : K}
    (hc_not_mem : c ∉ IntermediateField.frobeniusPow (ZMod 3) K m)
    [Decidable (relTrace 3 m (2 * m) δ = 0)]
    [Decidable ((relTrace 3 m (2 * m) δ) ^ 4 +
      (((1 - c)⁻¹) ^ (3 ^ m) - (1 - c)⁻¹) ^ 2 *
        (1 - (relTrace 3 m (2 * m) δ) ^ 4) = 0)] :
    cDifferentialUniformity (fun x : K ↦ (permPolyT6 m δ).eval x) c =
      if relTrace 3 m (2 * m) δ = 0 then 1
      else if (relTrace 3 m (2 * m) δ) ^ 4 +
          (((1 - c)⁻¹) ^ (3 ^ m) - (1 - c)⁻¹) ^ 2 *
            (1 - (relTrace 3 m (2 * m) δ) ^ 4) = 0 then 3 ^ m
      else 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : ExpChar K 3 := ExpChar.prime Nat.prime_three
  have h3 : (3 : K) = 0 := charThree_three_eq_zero
  obtain ⟨hc_ne_one, h1c_ne, hμ_ne, hμ_neg, -, ht_mem⟩ :=
    outside_frobeniusPow_charThree_props hm hcard (δ := δ) hc_not_mem
  set t := relTrace 3 m (2 * m) δ
  set d := (1 - c)⁻¹
  set μ := d ^ (3 ^ m) - d
  have hμ2_mem : (μ ^ 2) ^ (3 ^ m) = μ ^ 2 := by
    rw [← pow_mul, mul_comm 2, pow_mul, hμ_neg, neg_sq]
  split_ifs with ht0_if hC0_if
  · have ht0 : t = 0 := ht0_if
    rw [← isPcN_iff, isPcN_iff_injective_cDerivative]
    intro a _ x₁ x₂ hEq
    rw [cDerivative_apply, cDerivative_apply,
      eval_permPolyT6_eq_relTrace_mul_pow_four hm hcard δ (x₁ + a),
      eval_permPolyT6_eq_relTrace_mul_pow_four hm hcard δ x₁,
      eval_permPolyT6_eq_relTrace_mul_pow_four hm hcard δ (x₂ + a),
      eval_permPolyT6_eq_relTrace_mul_pow_four hm hcard δ x₂] at hEq
    change t * ((x₁ + a) ^ 3 ^ m - (x₁ + a) + δ) ^ 4 + (x₁ + a) -
        c * (t * (x₁ ^ 3 ^ m - x₁ + δ) ^ 4 + x₁) =
      t * ((x₂ + a) ^ 3 ^ m - (x₂ + a) + δ) ^ 4 + (x₂ + a) -
        c * (t * (x₂ ^ 3 ^ m - x₂ + δ) ^ 4 + x₂) at hEq
    rw [ht0] at hEq
    exact mul_left_cancel₀ h1c_ne (by linear_combination hEq)
  · have ht0 : t ≠ 0 := ht0_if
    set C₀ := t ^ 4 + μ ^ 2 * (1 - t ^ 4)
    have hC0 : C₀ = 0 := hC0_if
    obtain ⟨hV_card, hV_surj⟩ := card_frob_neg_charThree hcard
    have h0_neg : (0 : K) ^ (3 ^ m) = -(0 : K) := by
      rw [zero_pow (pow_ne_zero m (by decide : 3 ≠ 0)), neg_zero]
    rw [cDifferentialUniformity_eq_iff]
    refine ⟨?_, ?_⟩
    · intro a b _
      obtain ⟨hupper, -⟩ :=
        cDDTEntry_permPolyT6_eq_card_roots_on_skew hm hcard hc_not_mem a
      rcases hupper b with ⟨γ, hγ⟩
      rw [hγ]
      refine le_trans ?_ hV_card.le
      exact Nat.card_le_card_of_injective
        (fun w : {w : K // w ^ (3 ^ m) = -w ∧ _} ↦
          (⟨w.1, w.2.1⟩ : {v : K // v ^ (3 ^ m) = -v}))
        (fun _ _ h ↦ Subtype.ext
          (congrArg (Subtype.val : {v : K // v ^ (3 ^ m) = -v} → K) h))
    · have hw_target_neg : (t * μ⁻¹) ^ (3 ^ m) = -(t * μ⁻¹) := by
        rw [mul_pow, inv_pow, ht_mem, hμ_neg, inv_neg, mul_neg]
      rcases hV_surj (t * μ⁻¹) hw_target_neg with ⟨a, ha_w⟩
      obtain ⟨-, hattain⟩ :=
        cDDTEntry_permPolyT6_eq_card_roots_on_skew hm hcard hc_not_mem a
      rcases hattain 0 h0_neg with ⟨b₀, hb₀⟩
      refine ⟨a, b₀, fun hc1 ↦ absurd hc1 hc_ne_one, ?_⟩
      rw [hb₀]
      have hα0 : t * (μ * (a ^ (3 ^ m) - a) - t) = 0 := by
        rw [ha_w, mul_comm t μ⁻¹, mul_inv_cancel_left₀ hμ_ne, sub_self, mul_zero]
      have hβ0 : 1 - t ^ 4 + μ * t * (a ^ (3 ^ m) - a) ^ 3 = 0 := by
        rw [ha_w]
        apply mul_left_cancel₀ (pow_ne_zero 2 hμ_ne)
        calc
          μ ^ 2 * (1 - t ^ 4 + μ * t * (t * μ⁻¹) ^ 3)
            = μ ^ 2 * (1 - t ^ 4) + t ^ 4 * (μ * μ⁻¹) ^ 3 := by ring
          _ = C₀ := by rw [mul_inv_cancel₀ hμ_ne, one_pow, mul_one]; dsimp only [C₀]; ring
          _ = μ ^ 2 * 0 := by rw [hC0, mul_zero]
      have heq_sub : {w : K // w ^ (3 ^ m) = -w ∧
          t * (μ * (a ^ (3 ^ m) - a) - t) * w ^ 3 +
            (1 - t ^ 4 + μ * t * (a ^ (3 ^ m) - a) ^ 3) * w =
          t * (μ * (a ^ (3 ^ m) - a) - t) * 0 ^ 3 +
            (1 - t ^ 4 + μ * t * (a ^ (3 ^ m) - a) ^ 3) * 0} ≃
          {v : K // v ^ (3 ^ m) = -v} :=
        { toFun := fun w ↦ ⟨w.1, w.2.1⟩
          invFun := fun v ↦ ⟨v.1, v.2, by rw [hα0, hβ0]; ring⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq_sub, hV_card]
  · have ht0 : t ≠ 0 := ht0_if
    set C₀ := t ^ 4 + μ ^ 2 * (1 - t ^ 4)
    have hC0 : C₀ ≠ 0 := hC0_if
    obtain ⟨hV_card, hV_surj⟩ := card_frob_neg_charThree hcard
    have h0_neg : (0 : K) ^ (3 ^ m) = -(0 : K) := by
      rw [zero_pow (pow_ne_zero m (by decide : 3 ≠ 0)), neg_zero]
    rw [cDifferentialUniformity_eq_iff]
    refine ⟨?_, ?_⟩
    · intro a b _
      obtain ⟨hupper, -⟩ :=
        cDDTEntry_permPolyT6_eq_card_roots_on_skew hm hcard hc_not_mem a
      rcases hupper b with ⟨γ, hγ⟩
      rw [hγ]
      apply card_cubic_on_skew_le_three
      rintro ⟨hα0, hβ0⟩
      have hw_eq : μ * (a ^ (3 ^ m) - a) = t :=
        sub_eq_zero.mp ((mul_eq_zero.mp hα0).resolve_left ht0)
      have hwa : a ^ (3 ^ m) - a = t * μ⁻¹ :=
        mul_left_cancel₀ hμ_ne
          (by rw [hw_eq, mul_comm t μ⁻¹, mul_inv_cancel_left₀ hμ_ne])
      apply hC0
      have hmul : μ ^ 2 * (1 - t ^ 4 + μ * t * (a ^ (3 ^ m) - a) ^ 3) = C₀ := by
        rw [hwa]
        calc
          μ ^ 2 * (1 - t ^ 4 + μ * t * (t * μ⁻¹) ^ 3)
            = μ ^ 2 * (1 - t ^ 4) + t ^ 4 * (μ * μ⁻¹) ^ 3 := by ring
          _ = C₀ := by rw [mul_inv_cancel₀ hμ_ne, one_pow, mul_one]; dsimp only [C₀]; ring
      rw [← hmul, hβ0, mul_zero]
    · have hC0_mem : C₀ ^ (3 ^ m) = C₀ := by
        dsimp only [C₀]
        rw [add_pow_expChar_pow, mul_pow, sub_pow_expChar_pow, one_pow, ← pow_mul,
          mul_comm 4, pow_mul, ht_mem, hμ2_mem]
      set u₀ := -t * C₀⁻¹
      have hu₀_ne : u₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ht0) (inv_ne_zero hC0)
      have hu₀_mem : u₀ ^ (3 ^ m) = u₀ := by
        dsimp only [u₀]
        rw [mul_pow, (Odd.pow (by decide : Odd 3)).neg_pow, inv_pow, ht_mem, hC0_mem]
      set z := u₀ ^ (3 ^ (m - 1))
      have hz_ne : z ≠ 0 := pow_ne_zero _ hu₀_ne
      have hz3 : z ^ 3 = u₀ := by
        dsimp only [z]
        rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hm, hu₀_mem]
      have hz_mem : z ^ (3 ^ m) = z := by
        dsimp only [z]
        rw [← pow_mul, mul_comm (3 ^ (m - 1)), pow_mul, hu₀_mem]
      set y := z⁻¹
      have hy_ne : y ≠ 0 := inv_ne_zero hz_ne
      have hy3 : y ^ 3 = -C₀ * t⁻¹ := by
        dsimp only [y]
        rw [inv_pow, hz3]
        dsimp only [u₀]
        field_simp [ht0, hC0]
      set s := t - y
      have hs_mem : s ^ (3 ^ m) = s := by
        dsimp only [s, y]; rw [sub_pow_expChar_pow, inv_pow, ht_mem, hz_mem]
      have hw_target_neg : (s * μ⁻¹) ^ (3 ^ m) = -(s * μ⁻¹) := by
        rw [mul_pow, inv_pow, hs_mem, hμ_neg, inv_neg, mul_neg]
      rcases hV_surj (s * μ⁻¹) hw_target_neg with ⟨a, ha_w⟩
      set w₁ := (μ * z)⁻¹
      have hw₁_ne : w₁ ≠ 0 := inv_ne_zero (mul_ne_zero hμ_ne hz_ne)
      have hw₁_neg : w₁ ^ (3 ^ m) = -w₁ := by
        dsimp only [w₁]; rw [inv_pow, mul_pow, hμ_neg, hz_mem, neg_mul, inv_neg]
      have hα_val : t * (μ * (a ^ (3 ^ m) - a) - t) = -t * y := by
        rw [ha_w, mul_comm s μ⁻¹, mul_inv_cancel_left₀ hμ_ne]; dsimp only [s]; ring
      have hs3 : s ^ 3 = t ^ 3 - y ^ 3 := by
        dsimp only [s]; linear_combination (-t ^ 2 * y + t * y ^ 2) * h3
      have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_ne
      have hβ_val : 1 - t ^ 4 + μ * t * (a ^ (3 ^ m) - a) ^ 3 = -C₀ * (μ ^ 2)⁻¹ := by
        apply mul_left_cancel₀ hμ2_ne
        rw [ha_w]
        calc
          μ ^ 2 * (1 - t ^ 4 + μ * t * (s * μ⁻¹) ^ 3)
            = μ ^ 2 * (1 - t ^ 4) + t * s ^ 3 * (μ * μ⁻¹) ^ 3 := by ring
          _ = μ ^ 2 * (1 - t ^ 4) + t * (t ^ 3 - y ^ 3) := by
            rw [mul_inv_cancel₀ hμ_ne, one_pow, mul_one, hs3]
          _ = C₀ - t * (-C₀ * t⁻¹) := by rw [← hy3]; dsimp only [C₀]; ring
          _ = 2 * C₀ := by
            have ht_canc : t * (-C₀ * t⁻¹) = -C₀ := by field_simp [ht0]
            rw [ht_canc]; ring
          _ = -C₀ := by linear_combination C₀ * h3
          _ = μ ^ 2 * (-C₀ * (μ ^ 2)⁻¹) := by field_simp [hμ2_ne]
      have hw₁_root :
          t * (μ * (a ^ (3 ^ m) - a) - t) * w₁ ^ 2 +
            (1 - t ^ 4 + μ * t * (a ^ (3 ^ m) - a) ^ 3) = 0 := by
        rw [hα_val, hβ_val]
        dsimp only [w₁, y]
        have htz3 : t * z⁻¹ = -C₀ * z ^ 2 := by
          have h2 : C₀ * z ^ 3 = -t := by rw [hz3]; dsimp only [u₀]; field_simp [hC0]
          have h2' : t = -C₀ * z ^ 3 :=
            (neg_eq_iff_eq_neg.mp h2.symm).trans (neg_mul C₀ (z ^ 3)).symm
          apply mul_right_cancel₀ hz_ne
          calc
            t * z⁻¹ * z = t := inv_mul_cancel_right₀ hz_ne t
            _ = -C₀ * z ^ 3 := h2'
            _ = -C₀ * z ^ 2 * z := by ring
        have hmul_z : -t * z⁻¹ * ((μ * z)⁻¹) ^ 2 = C₀ * (μ ^ 2)⁻¹ := by
          have hinv_sq : ((μ * z)⁻¹) ^ 2 = (μ ^ 2)⁻¹ * (z ^ 2)⁻¹ := by
            rw [mul_inv, mul_pow, inv_pow, inv_pow]
          have hneg_tz : -t * z⁻¹ = C₀ * z ^ 2 := by
            rw [neg_mul, htz3, neg_mul, neg_neg]
          rw [hneg_tz, hinv_sq]
          have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
          field_simp [hμ2_ne, hz2_ne]
        rw [hmul_z]; ring
      obtain ⟨-, hattain⟩ :=
        cDDTEntry_permPolyT6_eq_card_roots_on_skew hm hcard hc_not_mem a
      rcases hattain 0 h0_neg with ⟨b₀, hb₀⟩
      refine ⟨a, b₀, fun hc1 ↦ absurd hc1 hc_ne_one, ?_⟩
      rw [hb₀]
      simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]
      refine le_antisymm ?_ (three_le_card_cubic_on_skew hw₁_neg hw₁_ne hw₁_root)
      exact card_cubic_on_skew_le_three
        (fun hboth ↦ mul_ne_zero (neg_ne_zero.mpr ht0) hy_ne (hα_val ▸ hboth.1)) _

/-- Over a finite field $K$ of characteristic $3$ and cardinality $3^{2m}$, when $m \ge 1$ is
even (hence $m \ge 2$), $t = \mathrm{Tr}_m^{2m}(\delta) \neq 0$, and $1 - t^4$ is a square in
$\mathbb{F}_{3^m}$, $-1$ is a square in $\mathbb{F}_{3^m}$ while
$\mu^2 = ((1 - c)^{-3^m} - (1 - c)^{-1})^2$ is a nonsquare in $\mathbb{F}_{3^m}$, so
$t^4 + \mu^2 (1 - t^4) \neq 0$ automatically and the $c$-differential uniformity of
`permPolyT6 m δ` equals $3$ for every $c \in K \setminus \mathbb{F}_{3^m}$. -/
theorem cDifferentialUniformity_permPolyT6_outside_subfield_of_even
    {K : Type*} [Field K] [Finite K] [CharP K 3] [Algebra (ZMod 3) K]
    {m : ℕ} (hm : 1 ≤ m) (heven : Even m) (hcard : Nat.card K = 3 ^ (2 * m))
    {δ c : K}
    (ht_ne : relTrace 3 m (2 * m) δ ≠ 0)
    (hsq : ∃ r ∈ IntermediateField.frobeniusPow (ZMod 3) K m,
      r ^ 2 = 1 - (relTrace 3 m (2 * m) δ) ^ 4)
    (hc_not_mem : c ∉ IntermediateField.frobeniusPow (ZMod 3) K m) :
    cDifferentialUniformity (fun x : K ↦ (permPolyT6 m δ).eval x) c = 3 := by
  classical
  let _ := Fintype.ofFinite K
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : ExpChar K 3 := ExpChar.prime Nat.prime_three
  rw [cDifferentialUniformity_permPolyT6_outside_subfield hm hcard hc_not_mem]
  split_ifs with ht0_if hC0_eq
  · exact absurd ht0_if ht_ne
  · exfalso
    obtain ⟨-, -, hμ_ne, hμ_neg, -, ht_mem⟩ :=
      outside_frobeniusPow_charThree_props hm hcard (δ := δ) hc_not_mem
    set t := relTrace 3 m (2 * m) δ
    set d := (1 - c)⁻¹
    set μ := d ^ (3 ^ m) - d
    rcases hsq with ⟨r, hr_mem_sub, hr_sq⟩
    by_cases hr_ne : r = 0
    · rw [hr_ne, zero_pow (by decide : 2 ≠ 0)] at hr_sq
      have ht4 : t ^ 4 = 1 := (sub_eq_zero.mp hr_sq.symm).symm
      change t ^ 4 + μ ^ 2 * (1 - t ^ 4) = 0 at hC0_eq
      rw [ht4, sub_self, mul_zero, add_zero] at hC0_eq
      exact one_ne_zero hC0_eq
    · rw [mem_frobeniusPow_zmod_iff] at hr_mem_sub
      let E := IntermediateField.frobeniusPow (ZMod 3) K m
      let _ : Fintype E := Fintype.ofFinite E
      have hE_card : Fintype.card E = 3 ^ m := by
        rw [← Nat.card_eq_fintype_card]
        exact natCard_frobeniusPow_charThree hcard
      have hchar_E : ringChar E ≠ 2 := by rw [ringChar.eq E 3]; decide
      have hneg1_sq_E : IsSquare (-1 : E) := by
        rw [FiniteField.isSquare_iff hchar_E (neg_ne_zero.mpr one_ne_zero), hE_card]
        rcases heven with ⟨k, hk⟩
        have hdvd4 : 4 ∣ 3 ^ (k + k) - 1 := by
          rw [← two_mul, pow_mul, show 3 ^ 2 = 9 by decide]
          have hsub : ∀ n : ℕ, 4 ∣ 9 ^ n - 1 := by
            intro n
            induction n with
            | zero => decide
            | succ n ih =>
              rcases ih with ⟨q, hq⟩
              have hstep : 9 ^ (n + 1) - 1 = 9 * (9 ^ n - 1) + 8 := by
                have h1 : 1 ≤ 9 ^ n := Nat.one_le_pow n 9 (by decide)
                omega
              rw [hstep, hq]
              exact ⟨9 * q + 2, by ring⟩
          exact hsub k
        rcases hdvd4 with ⟨q, hq⟩
        have hdiv : 3 ^ (k + k) / 2 = 2 * q := by
          have hpos : 1 ≤ 3 ^ (k + k) := Nat.one_le_pow _ 3 (by decide)
          omega
        rw [hk, hdiv, pow_mul, neg_one_sq, one_pow]
      rcases hneg1_sq_E with ⟨iE, hiE⟩
      have hi_mem : (iE : K) ^ (3 ^ m) = (iE : K) :=
        (mem_frobeniusPow_zmod_iff (x := iE.1)).mp iE.2
      have hi_sq : (iE : K) ^ 2 = -1 := by
        rw [sq]
        exact (congrArg Subtype.val hiE).symm
      refine not_exists_sq_eq_of_pow_eq_neg_charThree hμ_neg hμ_ne
        ⟨(iE : K) * t ^ 2 * r⁻¹, ?_, ?_⟩
      · rw [mul_pow, mul_pow, inv_pow, hi_mem, ← pow_mul, mul_comm 2, pow_mul, ht_mem,
          hr_mem_sub]
      · rw [← hr_sq] at hC0_eq
        have hμr : μ ^ 2 * r ^ 2 = -t ^ 4 := by linear_combination hC0_eq
        calc
          ((iE : K) * t ^ 2 * r⁻¹) ^ 2 = (iE : K) ^ 2 * t ^ 4 * (r ^ 2)⁻¹ := by ring
          _ = -t ^ 4 * (r ^ 2)⁻¹ := by rw [hi_sq]; ring
          _ = μ ^ 2 * r ^ 2 * (r ^ 2)⁻¹ := by rw [hμr]
          _ = μ ^ 2 := mul_inv_cancel_right₀ (pow_ne_zero 2 hr_ne) (μ ^ 2)
  · rfl

end CharThreeEvenOutside

end Papers.arxiv_2310_20205
