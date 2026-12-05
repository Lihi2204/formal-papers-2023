module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Błaszczyk, Anna Petiurenko, "Euler's
   Series for Sine and Cosine. An Interpretation in Nonstandard Analysis", arXiv:2304.01353
   (v1), https://arxiv.org/abs/2304.01353. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01353.OrderedFieldInfinitesimals

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler's Calculus of Zeros and Grades of Infinity

This module formalizes Sections 6.3–6.6 of Piotr Błaszczyk and Anna Petiurenko, *"Euler's Series
for Sine and Cosine. An Interpretation in Nonstandard Analysis"* (`arXiv:2304.01353v1`),
developing Euler's *Institutiones calculi differentialis* (Chapter III) calculus of zeros:
arithmetic and geometric comparisons of infinitesimals, absorption of finite multiples and powers
of infinitesimals, square-root infinitesimals, reciprocals and grades of infinity, and
$\Omega\Psi$ products.

## Main declarations

### Two ways of comparing zeros (Section 6.3)
* `mul_infinitesimal_div_eq` and `two_mul_infinitesimal_div_eq`: for a nonzero infinitesimal
  $\varepsilon \in \Omega_0$, $(a \cdot \varepsilon) / \varepsilon = a$ and $(2 \varepsilon) /
  \varepsilon = 2$.
* `geometric_ratio_trichotomy_of_infinitesimal`: ratios of nonzero infinitesimals can be
  infinitesimal ($\varepsilon ^ 2 / \varepsilon \in \Omega_0$), assignable ($(a \cdot \varepsilon)
  / \varepsilon \in \mathbb{A}$), or infinite ($\varepsilon / \varepsilon ^ 2 \in \Psi$).

### Arithmetic of infinitesimals (Section 6.4)
* `add_natMul_infinitesimal_infinitelyClose` and `sub_natMul_infinitesimal_infinitelyClose`:
  $a \pm n \, dx \approx a$ for finite $a \in \mathbb{L}$ and $dx \in \Omega$.
* `add_natMul_infinitesimal_div_infinitelyClose` and
  `sub_natMul_infinitesimal_div_infinitelyClose`: $(a \pm n \, dx) / a \approx 1$ for assignable
  $a \in \mathbb{A}$ and $dx \in \Omega$.
* `infinitesimal_pow_mem_nonzeroInfinitesimalSet`, `infinitesimal_pow_infinitelyClose_self`,
  `add_infinitesimal_pow_div_infinitelyClose`, and `sub_infinitesimal_pow_div_infinitelyClose`:
  $dx ^ n \in \Omega_0$ ($n > 0$), $dx ^ n \approx dx$, and $(dx \pm dx ^ n) / dx \approx 1$
  ($2 \le n$) for $dx \in \Omega_0$.
* `sqrt_infinitesimal_infinitelyClose`: for $dx \in \Omega_0$ and $s > 0$ with $s ^ 2 = dx$,
  $s \in \Omega_0$, $s \approx dx$, and $s / dx \in \Psi$.

### Infinitesimals, reciprocals, and grades of infinity (Section 6.5)
* `inv_lt_inv_of_pos_lt`: order reversal $0 < z < x \implies x⁻¹ < z⁻¹$.
* `assignable_div_infinite_mem_nonzeroInfinitesimalSet`: $a / N \in \Omega_0$ for
  $N \in \Psi$ and $a \in \mathbb{A}$.
* `assignable_div_infinitesimal_pow_mem_infiniteSet`: $a / \varepsilon ^ n \in \Psi$ for
  $\varepsilon \in \Omega_0$, $a \in \mathbb{A}$, and $n > 0$.
* `grades_of_infinity_ratio_mem_infiniteSet`: for $n < m$, $(a / \varepsilon ^ m) /
  (a / \varepsilon ^ n) \in \Psi$.

### Assignable numbers and $\Omega\Psi$ products (Section 6.6)
* `add_infinitesimal_mem_assignableSet` and `one_add_infinitesimal_mem_assignableSet`:
  $a + \varepsilon \in \mathbb{A}$ and $1 + \varepsilon \in \mathbb{A}$ for $a \in \mathbb{A}$ and
  $\varepsilon \in \Omega$.
* `omega_psi_products`: for $a \in \mathbb{A}$ and $\varepsilon \in \Omega_0$,
  $(a / \varepsilon) \cdot \varepsilon \in \mathbb{A}$,
  $(a / \varepsilon) \cdot \varepsilon ^ 2 \in \Omega_0$, and
  $(a / \varepsilon ^ 2) \cdot \varepsilon \in \Psi$.

## Source correspondence

* Section 6.3 (`euler.tex:858-888`): `mul_infinitesimal_div_eq`, `two_mul_infinitesimal_div_eq`,
  and `geometric_ratio_trichotomy_of_infinitesimal`.
* Section 6.4 (`euler.tex:891-920`): `add_natMul_infinitesimal_infinitelyClose`,
  `sub_natMul_infinitesimal_infinitelyClose`, `add_natMul_infinitesimal_div_infinitelyClose`,
  `sub_natMul_infinitesimal_div_infinitelyClose`, `infinitesimal_pow_mem_nonzeroInfinitesimalSet`,
  `infinitesimal_pow_infinitelyClose_self`, `add_infinitesimal_pow_div_infinitelyClose`,
  `sub_infinitesimal_pow_div_infinitelyClose`, and `sqrt_infinitesimal_infinitelyClose`.
* Section 6.5 (`euler.tex:922-959`): `inv_lt_inv_of_pos_lt`,
  `assignable_div_infinite_mem_nonzeroInfinitesimalSet`,
  `assignable_div_infinitesimal_pow_mem_infiniteSet`, and
  `grades_of_infinity_ratio_mem_infiniteSet`.
* Section 6.6 (`euler.tex:961-975`): `add_infinitesimal_mem_assignableSet`,
  `one_add_infinitesimal_mem_assignableSet`, and `omega_psi_products`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01353

section ComparingZeros

variable {F : Type*} [Field F] [LinearOrder F]

/-- For any quantity `a` and nonzero infinitesimal `ε ∈ Ω₀`, the geometric ratio `(a * ε) / ε`
equals `a` (`euler.tex:865-868`). -/
theorem mul_infinitesimal_div_eq {a ε : F} (hε : ε ∈ nonzeroInfinitesimalSet F) :
    (a * ε) / ε = a :=
  mul_div_cancel_right₀ a hε.2

/-- Specialization of `mul_infinitesimal_div_eq` to Euler's proportion `2 : 1 = 2ε / ε`
(`euler.tex:866, 885`). -/
theorem two_mul_infinitesimal_div_eq {ε : F} (hε : ε ∈ nonzeroInfinitesimalSet F) :
    (2 * ε) / ε = 2 :=
  mul_infinitesimal_div_eq hε

variable [IsStrictOrderedRing F]

/-- Geometric ratios of infinitesimals can be infinitesimal, assignable, or infinite
(`euler.tex:871`). -/
theorem geometric_ratio_trichotomy_of_infinitesimal {ε a : F}
    (hε : ε ∈ nonzeroInfinitesimalSet F) (ha : a ∈ assignableSet F) :
    ε ^ 2 / ε ∈ nonzeroInfinitesimalSet F ∧
    (a * ε) / ε ∈ assignableSet F ∧
    ε / ε ^ 2 ∈ infiniteSet F := by
  have hε0 : ε ≠ 0 := hε.2
  have hsq : ε ^ 2 / ε = ε := by
    rw [sq, mul_div_cancel_right₀ ε hε0]
  have hmul : (a * ε) / ε = a := mul_infinitesimal_div_eq hε
  have hinv : ε / ε ^ 2 = ε⁻¹ := by
    rw [sq, div_mul_cancel_left₀ hε0]
  rw [hsq, hmul, hinv]
  exact ⟨hε, ha, inv_mem_infiniteSet_of_mem_nonzeroInfinitesimalSet hε⟩

end ComparingZeros

section ArithmeticOfInfinitesimals

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem natMul_infinitesimal_mem_of_finite {a dx : F} (ha : a ∈ finiteSet F)
    (hdx : dx ∈ infinitesimalSet F) (n : ℕ) : (n : F) * dx ∈ infinitesimalSet F := by
  let b : F := |a| + 1
  have hb_fin : b ∈ finiteSet F :=
    finiteSet_add_mem (abs_mem_finiteSet ha) (one_mem_finiteSet F)
  have hb_ass : b ∈ assignableSet F := by
    obtain ⟨m, hm⟩ := hb_fin
    refine ⟨max m 2, by omega, ?_, ?_⟩
    · have h2inv : ((max m 2 : ℕ) : F)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]
        right
        exact_mod_cast (by omega : 1 < max m 2)
      have h1b : (1 : F) ≤ |b| := by
        rw [abs_of_nonneg (by positivity)]
        linarith [abs_nonneg a]
      exact h2inv.trans_le h1b
    · exact hm.trans_le (by exact_mod_cast le_max_left m 2)
  have hb0 : b ≠ 0 := ne_zero_of_mem_assignableSet hb_ass
  have heq : (n : F) * dx = (dx * (n : F) * b⁻¹) * b := by
    field_simp
  rw [heq]
  exact infinitesimalSet_mul_finite_mem
    (infinitesimalSet_mul_assignable_mem
      (infinitesimalSet_mul_finite_mem hdx (natCast_mem_finiteSet F n))
      (assignableSet_inv_mem hb_ass))
    hb_fin

/-- Adding `n * dx` to a finite quantity `a` yields an element infinitely close to `a`
(`euler.tex:897-901`). -/
theorem add_natMul_infinitesimal_infinitelyClose {a dx : F} (ha : a ∈ finiteSet F)
    (hdx : dx ∈ infinitesimalSet F) (n : ℕ) :
    infinitelyClose (a + (n : F) * dx) a := by
  have heq : (a + (n : F) * dx) - a = (n : F) * dx := by ring
  rw [infinitelyClose_def, heq]
  exact natMul_infinitesimal_mem_of_finite ha hdx n

/-- Subtracting `n * dx` from a finite quantity `a` yields an element infinitely close to `a`
(`euler.tex:897-901`). -/
theorem sub_natMul_infinitesimal_infinitelyClose {a dx : F} (ha : a ∈ finiteSet F)
    (hdx : dx ∈ infinitesimalSet F) (n : ℕ) :
    infinitelyClose (a - (n : F) * dx) a := by
  have heq : (a - (n : F) * dx) - a = -((n : F) * dx) := by ring
  rw [infinitelyClose_def, heq]
  exact neg_mem_infinitesimalSet (natMul_infinitesimal_mem_of_finite ha hdx n)

/-- For assignable `a` and infinitesimal `dx`, `(a + n * dx) / a ≈ 1` (`euler.tex:898-901`). -/
theorem add_natMul_infinitesimal_div_infinitelyClose {a dx : F} (ha : a ∈ assignableSet F)
    (hdx : dx ∈ infinitesimalSet F) (n : ℕ) :
    infinitelyClose ((a + (n : F) * dx) / a) 1 := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_assignableSet ha
  rw [infinitelyClose_def]
  have heq : (a + (n : F) * dx) / a - 1 = (dx * (n : F)) * a⁻¹ := by
    field_simp
    ring
  rw [heq]
  exact infinitesimalSet_mul_assignable_mem
    (infinitesimalSet_mul_finite_mem hdx (natCast_mem_finiteSet F n))
    (assignableSet_inv_mem ha)

/-- For assignable `a` and infinitesimal `dx`, `(a - n * dx) / a ≈ 1` (`euler.tex:898-901`). -/
theorem sub_natMul_infinitesimal_div_infinitelyClose {a dx : F} (ha : a ∈ assignableSet F)
    (hdx : dx ∈ infinitesimalSet F) (n : ℕ) :
    infinitelyClose ((a - (n : F) * dx) / a) 1 := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_assignableSet ha
  rw [infinitelyClose_def]
  have heq : (a - (n : F) * dx) / a - 1 = -((dx * (n : F)) * a⁻¹) := by
    field_simp
    ring
  rw [heq]
  exact neg_mem_infinitesimalSet
    (infinitesimalSet_mul_assignable_mem
      (infinitesimalSet_mul_finite_mem hdx (natCast_mem_finiteSet F n))
      (assignableSet_inv_mem ha))

/-- Positive powers of a nonzero infinitesimal are nonzero infinitesimals (`euler.tex:907-909`). -/
theorem infinitesimal_pow_mem_nonzeroInfinitesimalSet {dx : F}
    (hdx : dx ∈ nonzeroInfinitesimalSet F) {n : ℕ} (hn : 0 < n) :
    dx ^ n ∈ nonzeroInfinitesimalSet F := by
  refine ⟨?_, pow_ne_zero n hdx.2⟩
  rw [mem_infinitesimalSet_iff_archimedeanClass_pos, ArchimedeanClass.mk_pow]
  have hmk : 0 < ArchimedeanClass.mk dx :=
    mem_infinitesimalSet_iff_archimedeanClass_pos.1 hdx.1
  exact nsmul_pos hmk hn.ne'

/-- Positive powers of a nonzero infinitesimal are infinitely close to `dx` (`euler.tex:916`). -/
theorem infinitesimal_pow_infinitelyClose_self {dx : F}
    (hdx : dx ∈ nonzeroInfinitesimalSet F) {n : ℕ} (hn : 0 < n) :
    infinitelyClose (dx ^ n) dx := by
  rw [infinitelyClose_def]
  exact infinitesimalSet_sub_mem
    (infinitesimal_pow_mem_nonzeroInfinitesimalSet hdx hn).1 hdx.1

/-- For `dx ∈ Ω₀` and `2 ≤ n`, `(dx + dx ^ n) / dx ≈ 1` (`euler.tex:913-916`). -/
theorem add_infinitesimal_pow_div_infinitelyClose {dx : F}
    (hdx : dx ∈ nonzeroInfinitesimalSet F) {n : ℕ} (hn : 2 ≤ n) :
    infinitelyClose ((dx + dx ^ n) / dx) 1 := by
  have hdx0 : dx ≠ 0 := hdx.2
  have hn1 : 0 < n - 1 := by omega
  have hpow : dx ^ n = dx * dx ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [infinitelyClose_def, hpow]
  have heq : (dx + dx * dx ^ (n - 1)) / dx - 1 = dx ^ (n - 1) := by
    field_simp
    ring
  rw [heq]
  exact (infinitesimal_pow_mem_nonzeroInfinitesimalSet hdx hn1).1

/-- For `dx ∈ Ω₀` and `2 ≤ n`, `(dx - dx ^ n) / dx ≈ 1` (`euler.tex:913`). -/
theorem sub_infinitesimal_pow_div_infinitelyClose {dx : F}
    (hdx : dx ∈ nonzeroInfinitesimalSet F) {n : ℕ} (hn : 2 ≤ n) :
    infinitelyClose ((dx - dx ^ n) / dx) 1 := by
  have hdx0 : dx ≠ 0 := hdx.2
  have hn1 : 0 < n - 1 := by omega
  have hpow : dx ^ n = dx * dx ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [infinitelyClose_def, hpow]
  have heq : (dx - dx * dx ^ (n - 1)) / dx - 1 = -(dx ^ (n - 1)) := by
    field_simp
    ring
  rw [heq]
  exact neg_mem_infinitesimalSet (infinitesimal_pow_mem_nonzeroInfinitesimalSet hdx hn1).1

/-- A positive square root `s` of `dx ∈ Ω₀` satisfies `s ∈ Ω₀`, `s ≈ dx`, and `s / dx ∈ Ψ`
(`euler.tex:919`). -/
theorem sqrt_infinitesimal_infinitelyClose {dx s : F}
    (hdx : dx ∈ nonzeroInfinitesimalSet F) (hs_pos : 0 < s) (hs_sq : s ^ 2 = dx) :
    s ∈ nonzeroInfinitesimalSet F ∧ infinitelyClose s dx ∧ s / dx ∈ infiniteSet F := by
  have hs0 : s ≠ 0 := hs_pos.ne'
  have hs_inf : s ∈ infinitesimalSet F := by
    rw [mem_infinitesimalSet_iff_archimedeanClass_pos]
    by_contra hle
    push Not at hle
    have hdx_mk : 0 < ArchimedeanClass.mk dx :=
      mem_infinitesimalSet_iff_archimedeanClass_pos.1 hdx.1
    rw [← hs_sq, sq, ArchimedeanClass.mk_mul] at hdx_mk
    exact hdx_mk.not_ge (add_nonpos hle hle)
  have hs_mem : s ∈ nonzeroInfinitesimalSet F := ⟨hs_inf, hs0⟩
  have hclose : infinitelyClose s dx := infinitesimalSet_sub_mem hs_inf hdx.1
  have hdiv : s / dx ∈ infiniteSet F := by
    have heq : s / dx = s⁻¹ := by
      rw [← hs_sq, sq, div_mul_cancel_left₀ hs0]
    rw [heq]
    exact inv_mem_infiniteSet_of_mem_nonzeroInfinitesimalSet hs_mem
  exact ⟨hs_mem, hclose, hdiv⟩

end ArithmeticOfInfinitesimals

section GradesOfInfinityAndProducts

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Order reversal of reciprocals for positive elements (`euler.tex:935`). -/
theorem inv_lt_inv_of_pos_lt {z x : F} (hz : 0 < z) (hzx : z < x) : x⁻¹ < z⁻¹ :=
  inv_strictAnti₀ hz hzx

/-- Dividing an assignable element by an infinitely large element yields a nonzero infinitesimal
(`euler.tex:941`). -/
theorem assignable_div_infinite_mem_nonzeroInfinitesimalSet {N a : F} (hN : N ∈ infiniteSet F)
    (ha : a ∈ assignableSet F) : a / N ∈ nonzeroInfinitesimalSet F := by
  have hN0 : N ≠ 0 := ne_zero_of_mem_infiniteSet hN
  have ha0 : a ≠ 0 := ne_zero_of_mem_assignableSet ha
  refine ⟨?_, div_ne_zero ha0 hN0⟩
  rw [div_eq_mul_inv, mul_comm]
  exact infinitesimalSet_mul_assignable_mem
    (inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hN).1 ha

/-- Dividing an assignable element by a positive power of a nonzero infinitesimal yields an
infinitely large element (`euler.tex:949-955`). -/
theorem assignable_div_infinitesimal_pow_mem_infiniteSet {ε a : F}
    (hε : ε ∈ nonzeroInfinitesimalSet F) (ha : a ∈ assignableSet F) {n : ℕ} (hn : 0 < n) :
    a / ε ^ n ∈ infiniteSet F := by
  rw [div_eq_mul_inv, mul_comm]
  exact infiniteSet_mul_assignable_mem
    (inv_mem_infiniteSet_of_mem_nonzeroInfinitesimalSet
      (infinitesimal_pow_mem_nonzeroInfinitesimalSet hε hn)) ha

/-- Grades of infinity (`euler.tex:954-958`): for `n < m`, `(a / ε ^ m) / (a / ε ^ n)` is
infinitely large. -/
theorem grades_of_infinity_ratio_mem_infiniteSet {ε a : F}
    (hε : ε ∈ nonzeroInfinitesimalSet F) (ha : a ∈ assignableSet F) {n m : ℕ} (hnm : n < m) :
    (a / ε ^ m) / (a / ε ^ n) ∈ infiniteSet F := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_assignableSet ha
  have hε0 : ε ≠ 0 := hε.2
  have hsub : 0 < m - n := Nat.sub_pos_of_lt hnm
  have hpow : ε ^ m = ε ^ n * ε ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hnm.le]
  have heq : (a / ε ^ m) / (a / ε ^ n) = (ε ^ (m - n))⁻¹ := by
    rw [hpow]
    field_simp
  rw [heq]
  exact inv_mem_infiniteSet_of_mem_nonzeroInfinitesimalSet
    (infinitesimal_pow_mem_nonzeroInfinitesimalSet hε hsub)

/-- Adding an infinitesimal to an assignable element yields an assignable element
(`euler.tex:962`). -/
theorem add_infinitesimal_mem_assignableSet {a ε : F} (ha : a ∈ assignableSet F)
    (hε : ε ∈ infinitesimalSet F) : a + ε ∈ assignableSet F := by
  rw [assignableSet_eq_finiteSet_sdiff_infinitesimalSet, Set.mem_sdiff] at ha ⊢
  refine ⟨finiteSet_add_mem ha.1 (infinitesimalSet_subset_finiteSet F hε), fun hsum => ha.2 ?_⟩
  simpa [add_sub_cancel_right] using infinitesimalSet_sub_mem hsum hε

/-- For any infinitesimal `ε ∈ Ω`, `1 + ε` is assignable (`euler.tex:962`). -/
theorem one_add_infinitesimal_mem_assignableSet {ε : F} (hε : ε ∈ infinitesimalSet F) :
    1 + ε ∈ assignableSet F :=
  add_infinitesimal_mem_assignableSet (one_mem_assignableSet F) hε

/-- Products of infinite and infinitesimal elements can be assignable, infinitesimal, or infinite
(`euler.tex:972-973`). -/
theorem omega_psi_products {a ε : F} (ha : a ∈ assignableSet F)
    (hε : ε ∈ nonzeroInfinitesimalSet F) :
    (a / ε) * ε ∈ assignableSet F ∧
    (a / ε) * ε ^ 2 ∈ nonzeroInfinitesimalSet F ∧
    (a / ε ^ 2) * ε ∈ infiniteSet F := by
  have hε0 : ε ≠ 0 := hε.2
  have ha0 : a ≠ 0 := ne_zero_of_mem_assignableSet ha
  have h1 : (a / ε) * ε = a := div_mul_cancel₀ a hε0
  have h2 : (a / ε) * ε ^ 2 = ε * a := by
    field_simp
  have h3 : (a / ε ^ 2) * ε = a / ε ^ 1 := by
    field_simp
  rw [h1, h2, h3]
  refine ⟨ha, ⟨infinitesimalSet_mul_assignable_mem hε.1 ha, mul_ne_zero hε0 ha0⟩, ?_⟩
  exact assignable_div_infinitesimal_pow_mem_infiniteSet hε ha one_pos

end GradesOfInfinityAndProducts

end Papers.arxiv_2304_01353
