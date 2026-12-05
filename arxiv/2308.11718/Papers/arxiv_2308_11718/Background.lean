module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dillon Snyder, "Products of $p$-Adic
   Valuation Trees", arXiv:2308.11718, https://arxiv.org/abs/2308.11718v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Data.ZMod.Defs

/-!
# Section 2.1: $p$-Adic Valuations, Completion, and Series Expansions

This module formalizes Section 2.1 of Dillon Snyder, "Products of $p$-Adic Valuation Trees"
(`arXiv:2308.11718v1`, `CC BY 4.0`), in Lean under standard Lean axioms.

## Main declarations

- `ratExtVal`: extended $p$-adic valuation $\mathbb{Q} \to \mathrm{WithTop}\,\mathbb{Z}$ sending
  $0 \mapsto \infty$ and $q \neq 0 \mapsto v_p(q)$, with divisibility, quotient, product, and
  `Padic.addValuation` compatibility lemmas.
- `padicNorm_eq_of_ratExtVal`, `padic_completion_properties`: $p$-adic absolute value formula via
  `ratExtVal` and completion properties of $\mathbb{Q}_p$.
- `padicInt_digitSeries_and_congruences`, `existsUnique_padic_laurentSeries`: canonical base-$p$
  digit expansions and modular congruences on $\mathbb{Z}_p$, and unique Laurent series expansions
  on $\mathbb{Q}_p$ (including uniqueness of the zero series at $\alpha = 0$).

## Source correspondence

- Definition 2.1 (`Products_of_p-Adic_Valuation_Trees.tex`, lines 183–185): `ratExtVal`,
  `ratExtVal_intCast_eq_iff_dvd`, `ratExtVal_div`, `ratExtVal_div_of_ne_zero`.
- Remark 2.2 (`\label{val.prod}`, lines 199–201): `ratExtVal_mul`, `ratExtVal_prod`.
- Definition 2.3 (lines 205–207): `padicNorm_eq_of_ratExtVal`, `padicNorm_eq_zpow_of_ratExtVal`.
- Definition 2.4 (lines 215–217): `padic_completion_properties`.
- Theorem 2.5 and modular congruences (lines 219–242): `existsUnique_padic_laurentSeries`,
  `padicInt_digitSeries_and_congruences`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_11718

section ExtendedValuation

/-! ### Extended $p$-adic valuation on $\mathbb{Q}$ -/

/-- The extended $p$-adic valuation $\nu_p : \mathbb{Q} \to \mathrm{WithTop}\,\mathbb{Z}$, mapping
$0$ to $\infty$ and $q \neq 0$ to `padicValRat p q`. -/
noncomputable def ratExtVal (p : ℕ) (q : ℚ) : WithTop ℤ :=
  if q = 0 then ⊤ else (padicValRat p q : WithTop ℤ)

/-- Unfolding identity for `ratExtVal`. -/
theorem ratExtVal_def (p : ℕ) (q : ℚ) :
    ratExtVal p q = if q = 0 then ⊤ else (padicValRat p q : WithTop ℤ) :=
  rfl

/-- The extended $p$-adic valuation of $0$ is $\infty$. -/
@[simp, grind =]
theorem ratExtVal_zero (p : ℕ) : ratExtVal p 0 = ⊤ := by simp [ratExtVal]

/-- The extended $p$-adic valuation of a nonzero rational $q$ equals `padicValRat p q`. -/
theorem ratExtVal_of_ne_zero (p : ℕ) {q : ℚ} (hq : q ≠ 0) :
    ratExtVal p q = (padicValRat p q : WithTop ℤ) := by simp [ratExtVal, hq]

/-- `ratExtVal p q` equals $\infty$ if and only if $q = 0$. -/
@[simp]
theorem ratExtVal_eq_top_iff (p : ℕ) (q : ℚ) : ratExtVal p q = ⊤ ↔ q = 0 := by
  by_cases hq : q = 0 <;> simp [ratExtVal, hq]

/-- `ratExtVal p q` is finite if and only if $q \neq 0$. -/
theorem ratExtVal_ne_top_iff (p : ℕ) (q : ℚ) : ratExtVal p q ≠ ⊤ ↔ q ≠ 0 := by simp

/-- The extended $p$-adic valuation of $1$ is $0$. -/
@[simp, grind =]
theorem ratExtVal_one (p : ℕ) : ratExtVal p 1 = 0 := by simp [ratExtVal]

/-- The extended $p$-adic valuation is invariant under negation. -/
@[simp, grind =]
theorem ratExtVal_neg (p : ℕ) (q : ℚ) : ratExtVal p (-q) = ratExtVal p q := by
  by_cases hq : q = 0 <;> simp [ratExtVal, hq]

/-- For a nonzero integer $n \in \mathbb{Z}$, `ratExtVal p (n : ℚ) = padicValInt p n`. -/
theorem ratExtVal_intCast_of_ne_zero (p : ℕ) {n : ℤ} (hn : n ≠ 0) :
    ratExtVal p (n : ℚ) = ((padicValInt p n : ℤ) : WithTop ℤ) := by
  rw [ratExtVal_of_ne_zero p (Int.cast_ne_zero.mpr hn), padicValRat.of_int]

/-- For a nonzero natural number $n \in \mathbb{N}$, `ratExtVal p (n : ℚ) = multiplicity p n`. -/
theorem ratExtVal_natCast_of_ne_zero (p : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ratExtVal p (n : ℚ) = ((multiplicity p n : ℤ) : WithTop ℤ) := by
  rw [ratExtVal_of_ne_zero p (Nat.cast_ne_zero.mpr hn), padicValRat.of_nat]

/-- Divisibility characterization of the extended $p$-adic valuation on $\mathbb{Z}$:
for a prime $p$, $n \in \mathbb{Z}$, and $x \in \mathbb{N}$, $\nu_p(n) = x$ iff
$p^x \mid n$ and $p^{x+1} \nmid n$. -/
theorem ratExtVal_intCast_eq_iff_dvd {p : ℕ} [Fact p.Prime] (n : ℤ) (x : ℕ) :
    ratExtVal p (n : ℚ) = (x : WithTop ℤ) ↔ (p : ℤ) ^ x ∣ n ∧ ¬ (p : ℤ) ^ (x + 1) ∣ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ratExtVal_intCast_of_ne_zero p hn]
    have hcoe : ((padicValInt p n : ℤ) : WithTop ℤ) = (x : WithTop ℤ) ↔ padicValInt p n = x := by
      rw [show (x : WithTop ℤ) = ((x : ℤ) : WithTop ℤ) from rfl, WithTop.coe_inj, Int.natCast_inj]
    rw [hcoe, padicValInt_dvd_iff x n, padicValInt_dvd_iff (x + 1) n]
    simp only [hn, false_or]; omega

/-- Extended $p$-adic valuation of a quotient of nonzero integers. -/
theorem ratExtVal_div {p : ℕ} [Fact p.Prime] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ratExtVal p ((a : ℚ) / (b : ℚ)) = ((padicValInt p a : ℤ) - (padicValInt p b : ℤ) : ℤ) := by
  have hq : (a : ℚ) / (b : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb)
  rw [ratExtVal_of_ne_zero p hq, padicValRat.div (Int.cast_ne_zero.mpr ha)
    (Int.cast_ne_zero.mpr hb), padicValRat.of_int, padicValRat.of_int]

/-- Multiplicativity of the extended $p$-adic valuation on $\mathbb{Q}$ (including $0$). -/
theorem ratExtVal_mul {p : ℕ} [Fact p.Prime] (a b : ℚ) :
    ratExtVal p (a * b) = ratExtVal p a + ratExtVal p b := by
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  rw [ratExtVal_of_ne_zero p (mul_ne_zero ha hb), ratExtVal_of_ne_zero p ha,
    ratExtVal_of_ne_zero p hb, ← WithTop.coe_add, WithTop.coe_inj]
  exact padicValRat.mul ha hb

/-- Extended $p$-adic valuation of a finite product of rationals. -/
theorem ratExtVal_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ratExtVal p (∏ i ∈ s, f i) = ∑ i ∈ s, ratExtVal p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ratExtVal_mul, ih]

/-- Extended $p$-adic valuation of a natural-number power. -/
@[simp]
theorem ratExtVal_pow {p : ℕ} [Fact p.Prime] (q : ℚ) (n : ℕ) :
    ratExtVal p (q ^ n) = n • ratExtVal p q := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ratExtVal_mul, ih, succ_nsmul]

/-- Extended $p$-adic valuation of an integer power of a nonzero rational. -/
theorem ratExtVal_zpow_of_ne_zero {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) (n : ℤ) :
    ratExtVal p (q ^ n) = ((n * padicValRat p q : ℤ) : WithTop ℤ) := by
  rw [ratExtVal_of_ne_zero p (zpow_ne_zero n hq), padicValRat.zpow]

/-- Extended $p$-adic valuation of a quotient with nonzero divisor. -/
theorem ratExtVal_div_of_ne_zero {p : ℕ} [Fact p.Prime] (a : ℚ) {b : ℚ} (hb : b ≠ 0) :
    ratExtVal p (a / b) =
      if a = 0 then ⊤ else ((padicValRat p a - padicValRat p b : ℤ) : WithTop ℤ) := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [ite_eq_right ha, ratExtVal_of_ne_zero p (div_ne_zero ha hb), padicValRat.div ha hb]

/-- Compatibility between `Padic.addValuation` on $\mathbb{Q}_p$ and `ratExtVal` on $\mathbb{Q}$. -/
theorem padic_addValuation_ratCast {p : ℕ} [Fact p.Prime] (q : ℚ) :
    Padic.addValuation (q : ℚ_[p]) = ratExtVal p q := by
  by_cases hq : q = 0
  · subst hq; simp
  · rw [Padic.addValuation.apply (Rat.cast_ne_zero.mpr hq), Padic.valuation_ratCast,
      ratExtVal_of_ne_zero p hq]

/-- Divisibility of an integer $z$ by $p^k$ in terms of `ratExtVal`. -/
theorem natCast_le_ratExtVal_intCast_iff_dvd {p : ℕ} [Fact p.Prime] (z : ℤ) (k : ℕ) :
    (k : WithTop ℤ) ≤ ratExtVal p (z : ℚ) ↔ (p : ℤ) ^ k ∣ z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [ratExtVal_intCast_of_ne_zero p hz, show (k : WithTop ℤ) = ((k : ℤ) : WithTop ℤ) from rfl,
      WithTop.coe_le_coe, Nat.cast_le, padicValInt_dvd_iff k z]
    simp [hz]

/-- Nonarchimedean inequality for `ratExtVal`. -/
theorem le_ratExtVal_add {p : ℕ} [Fact p.Prime] (a b : ℚ) :
    min (ratExtVal p a) (ratExtVal p b) ≤ ratExtVal p (a + b) := by
  by_cases hab : a + b = 0; · simp [hab]
  by_cases ha : a = 0; · simp [ha]
  by_cases hb : b = 0; · simp [hb]
  rw [ratExtVal_of_ne_zero p ha, ratExtVal_of_ne_zero p hb, ratExtVal_of_ne_zero p hab,
    ← WithTop.coe_min, WithTop.coe_le_coe]
  exact padicValRat.min_le_padicValRat_add hab

/-- Strict ultrametric equality for `ratExtVal` when valuations differ. -/
theorem ratExtVal_add_eq_min_of_ne {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (hne : ratExtVal p a ≠ ratExtVal p b) :
    ratExtVal p (a + b) = min (ratExtVal p a) (ratExtVal p b) := by
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  have hab : a + b ≠ 0 := fun h0 ↦ hne (by rw [eq_neg_of_add_eq_zero_right h0, ratExtVal_neg])
  rw [ratExtVal_of_ne_zero p ha, ratExtVal_of_ne_zero p hb, ratExtVal_of_ne_zero p hab,
    ← WithTop.coe_min, WithTop.coe_inj]
  refine padicValRat.add_eq_min hab ha hb fun heq ↦ hne ?_
  rw [ratExtVal_of_ne_zero p ha, ratExtVal_of_ne_zero p hb, heq]

end ExtendedValuation

section NormAndLaurent

/-! ### $p$-adic absolute value, $\mathbb{Q}_p$, and Laurent series expansions -/

/-- `padicNorm` expressed via `ratExtVal` on nonzero rationals. -/
theorem padicNorm_eq_zpow_of_ratExtVal {p : ℕ} {x : ℚ} {v : ℤ}
    (hv : ratExtVal p x = (v : WithTop ℤ)) : padicNorm p x = (p : ℚ) ^ (-v) := by
  have hx : x ≠ 0 := fun h0 ↦ by rw [h0, ratExtVal_zero] at hv; exact WithTop.top_ne_coe hv
  rw [ratExtVal_of_ne_zero p hx, WithTop.coe_inj] at hv
  rw [padicNorm.eq_zpow_of_ne_zero hx, hv]

/-- Complete formula for the $p$-adic absolute value $|x|_p$ on $\mathbb{Q}$ in terms of
`ratExtVal` and `padicValRat`: $|0|_p = 0$ (with $\nu_p(0) = \infty$) and
$|x|_p = p^{-\nu_p(x)}$ for $x \neq 0$. -/
theorem padicNorm_eq_of_ratExtVal (p : ℕ) :
    (padicNorm p 0 = 0 ∧ ratExtVal p 0 = ⊤) ∧
      ∀ {x : ℚ} (_ : x ≠ 0), ratExtVal p x = (padicValRat p x : WithTop ℤ) ∧
        padicNorm p x = (p : ℚ) ^ (-padicValRat p x) :=
  ⟨⟨padicNorm.zero, ratExtVal_zero p⟩,
    fun hx ↦ ⟨ratExtVal_of_ne_zero p hx, padicNorm.eq_zpow_of_ne_zero hx⟩⟩

/-- Completion properties of $\mathbb{Q}_p$: $\mathbb{Q}$ embeds densely and isometrically into
the complete metric space $\mathbb{Q}_p$, compatibly with `ratExtVal`. -/
theorem padic_completion_properties (p : ℕ) [Fact p.Prime] :
    DenseRange ((↑) : ℚ → ℚ_[p]) ∧ (∀ q : ℚ, ‖(q : ℚ_[p])‖ = (padicNorm p q : ℝ)) ∧
      (∀ q : ℚ, Padic.addValuation (q : ℚ_[p]) = ratExtVal p q) ∧ CompleteSpace ℚ_[p] :=
  ⟨Padic.denseRange_ratCast p, fun q ↦ Padic.eq_padicNorm q,
    fun q ↦ padic_addValuation_ratCast q, inferInstance⟩

/-- Base-$p$ series expansion, digit bounds, uniqueness, and modular congruences for $p$-adic
integers $\alpha \in \mathbb{Z}_p$. -/
theorem padicInt_digitSeries_and_congruences {p : ℕ} [Fact p.Prime] (α : ℤ_[p]) :
    HasSum (fun n : ℕ ↦ (α.digit n : ℤ_[p]) * (p : ℤ_[p]) ^ n) α ∧
      (∀ n : ℕ, α.digit n < p) ∧
      (∀ {a : ℕ → ℕ}, (∀ n, a n < p) →
        HasSum (fun n : ℕ ↦ (a n : ℤ_[p]) * (p : ℤ_[p]) ^ n) α → ∀ n, a n = α.digit n) ∧
      (∀ n : ℕ, (α.appr (n + 1) : ℤ_[p]) =
        ∑ i ∈ Finset.range (n + 1), (α.digit i : ℤ_[p]) * (p : ℤ_[p]) ^ i) ∧
      (∀ n : ℕ, (p : ℤ_[p]) ^ (n + 1) ∣
        α - ∑ i ∈ Finset.range (n + 1), (α.digit i : ℤ_[p]) * (p : ℤ_[p]) ^ i) := by
  have happr : ∀ n : ℕ, (α.appr (n + 1) : ℤ_[p]) =
      ∑ i ∈ Finset.range (n + 1), (α.digit i : ℤ_[p]) * (p : ℤ_[p]) ^ i := fun n ↦ by
    rw [PadicInt.appr_eq_sum_digit_mul_pow]; push_cast; rfl
  exact ⟨PadicInt.hasSum_digit_mul_pow α, PadicInt.digit_lt α,
    fun ha_lt hsum n ↦ by rw [← hsum.tsum_eq, PadicInt.digit_tsum_natCast_mul_pow ha_lt n],
    happr, fun n ↦ by rw [← happr n]; exact PadicInt.dvd_sub_appr α (n + 1)⟩

private lemma hasSum_coe_padicInt {p : ℕ} [Fact p.Prime] {f : ℕ → ℤ_[p]} {v : ℤ_[p]}
    (hf : HasSum f v) : HasSum (fun k ↦ (f k : ℚ_[p])) (v : ℚ_[p]) :=
  hf.map PadicInt.Coe.ringHom isometry_subtype_coe.continuous

private lemma hasSum_laurent_of_padicInt_unit {p : ℕ} [hp : Fact p.Prime] (α : ℚ_[p])
    (hα : α ≠ 0) :
    let n₀ := α.valuation
    let u : ℤ_[p] := Padic.lift (α * (p : ℚ_[p]) ^ (-n₀)) (by
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      rw [norm_mul, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hα, inv_zpow',
        neg_neg, ← zpow_add₀ hp_ne, neg_add_cancel, zpow_zero])
    HasSum (fun k : ℕ ↦ (u.digit k : ℚ_[p]) * (p : ℚ_[p]) ^ (n₀ + (k : ℤ))) α := by
  intro n₀ u
  have hp_qp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hu_sum : HasSum (fun k : ℕ ↦ (u.digit k : ℚ_[p]) * (p : ℚ_[p]) ^ k) (u : ℚ_[p]) := by
    simpa using hasSum_coe_padicInt (PadicInt.hasSum_digit_mul_pow u)
  have hmul := hu_sum.mul_left ((p : ℚ_[p]) ^ n₀)
  have heq_fun : (fun k : ℕ ↦ (p : ℚ_[p]) ^ n₀ * ((u.digit k : ℚ_[p]) * (p : ℚ_[p]) ^ k)) =
      fun k : ℕ ↦ (u.digit k : ℚ_[p]) * (p : ℚ_[p]) ^ (n₀ + (k : ℤ)) := funext fun k ↦ by
    rw [mul_left_comm, ← zpow_natCast (p : ℚ_[p]) k, ← zpow_add₀ hp_qp]
  have heq_val : (p : ℚ_[p]) ^ n₀ * (u : ℚ_[p]) = α := by
    rw [PadicInt.coe_lift, mul_left_comm, ← zpow_add₀ hp_qp, add_neg_cancel, zpow_zero, mul_one]
  rwa [heq_fun, heq_val] at hmul

private lemma digit_zero_ne_zero_of_norm_eq_one {p : ℕ} [Fact p.Prime] {u : ℤ_[p]}
    (hu : ‖u‖ = 1) : u.digit 0 ≠ 0 := fun h0 ↦ by
  have hdvd : (p : ℤ_[p]) ∣ u := by
    have hspec := PadicInt.dvd_sub_appr u 1
    rwa [pow_one, ← PadicInt.digit_zero, h0, Nat.cast_zero, sub_zero] at hspec
  linarith [(PadicInt.norm_lt_one_iff_dvd u).mpr hdvd]

private lemma padicInt_of_shifted_laurent {p : ℕ} [hp : Fact p.Prime] {α : ℚ_[p]} {n : ℤ}
    {a : ℕ → ℕ} (hsum : HasSum (fun k : ℕ ↦ (a k : ℚ_[p]) * (p : ℚ_[p]) ^ (n + (k : ℤ))) α) :
    α * (p : ℚ_[p]) ^ (-n) =
      ((∑' k : ℕ, (a k : ℤ_[p]) * (p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) := by
  have hp_qp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp_lt : ‖(p : ℤ_[p])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).mpr dvd_rfl
  have hv_summ : Summable (fun k : ℕ ↦ (a k : ℤ_[p]) * (p : ℤ_[p]) ^ k) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hp_lt) fun k ↦ by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)
  have hv_qp : HasSum (fun k : ℕ ↦ (a k : ℚ_[p]) * (p : ℚ_[p]) ^ k)
      ((∑' k : ℕ, (a k : ℤ_[p]) * (p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) := by
    simpa using hasSum_coe_padicInt hv_summ.hasSum
  have hshift : HasSum (fun k : ℕ ↦ (a k : ℚ_[p]) * (p : ℚ_[p]) ^ k)
      (α * (p : ℚ_[p]) ^ (-n)) := by
    have h2 := hsum.mul_right ((p : ℚ_[p]) ^ (-n))
    have hfun : (fun k : ℕ ↦ (a k : ℚ_[p]) * (p : ℚ_[p]) ^ (n + (k : ℤ)) *
        (p : ℚ_[p]) ^ (-n)) = fun k : ℕ ↦ (a k : ℚ_[p]) * (p : ℚ_[p]) ^ k := funext fun k ↦ by
      rw [mul_assoc, ← zpow_add₀ hp_qp, add_right_comm, add_neg_cancel, zero_add, zpow_natCast]
    rwa [hfun] at h2
  exact hshift.unique hv_qp

/-- Unique Laurent series expansion in $\mathbb{Q}_p$:
for $\alpha = 0$ ($n_0 = \infty$), the zero series converges to $0$, $0 \in \mathbb{Z}_p$, and no
series with finite starting index $n_0 \in \mathbb{Z}$ and nonzero leading digit $a_0 \neq 0$
sums to $0$; for $\alpha \neq 0$, there exist a unique $n_0 \in \mathbb{Z}$ and a unique digit
sequence $a : \mathbb{N} \to \mathbb{N}$ with $a_k < p$ and $a_0 \neq 0$ such that
$\alpha = \sum_{k=0}^{\infty} a_k p^{n_0 + k}$; moreover, $0 \le n_0 \iff \|\alpha\| \le 1$
(equivalently, $\alpha \in \mathbb{Z}_p$). -/
theorem existsUnique_padic_laurentSeries {p : ℕ} [hp : Fact p.Prime] (α : ℚ_[p]) :
    (α = 0 → HasSum (fun _ : ℕ ↦ (0 : ℚ_[p])) α ∧
      α ∈ Set.range (Subtype.val : ℤ_[p] → ℚ_[p]) ∧
      ∀ n₀ : ℤ, ∀ a : ℕ → ℕ, (∀ k, a k < p) → a 0 ≠ 0 →
        ¬ HasSum (fun k : ℕ ↦ (a k : ℚ_[p]) * (p : ℚ_[p]) ^ (n₀ + (k : ℤ))) α) ∧
    (α ≠ 0 →
      (∃! p_pair : ℤ × (ℕ → ℕ),
        (∀ k, p_pair.2 k < p) ∧ p_pair.2 0 ≠ 0 ∧
          HasSum (fun k : ℕ ↦ (p_pair.2 k : ℚ_[p]) * (p : ℚ_[p]) ^ (p_pair.1 + (k : ℤ))) α) ∧
      (∀ n₀ : ℤ, ∀ a : ℕ → ℕ, (∀ k, a k < p) → a 0 ≠ 0 →
        HasSum (fun k : ℕ ↦ (a k : ℚ_[p]) * (p : ℚ_[p]) ^ (n₀ + (k : ℤ))) α →
        (0 ≤ n₀ ↔ ‖α‖ ≤ 1) ∧ (0 ≤ n₀ ↔ α ∈ Set.range (Subtype.val : ℤ_[p] → ℚ_[p])))) := by
  refine ⟨fun h0 ↦ ?_, fun hα ↦ ?_⟩
  · subst h0
    refine ⟨hasSum_zero, ⟨0, rfl⟩, fun n₀ a ha_lt ha0 hsum ↦ ha0 ?_⟩
    have hv_eq := padicInt_of_shifted_laurent hsum
    rw [zero_mul] at hv_eq
    have hv0 : (∑' k : ℕ, (a k : ℤ_[p]) * (p : ℤ_[p]) ^ k : ℤ_[p]) = 0 :=
      PadicInt.ext hv_eq.symm
    have hd0 := PadicInt.digit_tsum_natCast_mul_pow (p := p) ha_lt 0
    rw [hv0, PadicInt.digit_zero, ← PadicInt.val_toZModPow_eq_appr, map_zero, ZMod.val_zero] at hd0
    exact hd0.symm
  · let n₀ : ℤ := α.valuation
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hu_norm : ‖α * (p : ℚ_[p]) ^ (-n₀)‖ = 1 := by
      rw [norm_mul, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hα, inv_zpow',
        neg_neg, ← zpow_add₀ hp_ne, neg_add_cancel, zpow_zero]
    let u : ℤ_[p] := Padic.lift (α * (p : ℚ_[p]) ^ (-n₀)) hu_norm.le
    have huniq : ∀ n₁ : ℤ, ∀ a : ℕ → ℕ, (∀ k, a k < p) → a 0 ≠ 0 →
        HasSum (fun k : ℕ ↦ (a k : ℚ_[p]) * (p : ℚ_[p]) ^ (n₁ + (k : ℤ))) α →
        n₁ = n₀ ∧ a = u.digit := fun n₁ a ha_lt ha0 hsum ↦ by
      let v : ℤ_[p] := ∑' k : ℕ, (a k : ℤ_[p]) * (p : ℤ_[p]) ^ k
      have hv_eq := padicInt_of_shifted_laurent hsum
      have hv_dig : ∀ k, v.digit k = a k := fun k ↦ PadicInt.digit_tsum_natCast_mul_pow ha_lt k
      have hv_norm : ‖v‖ = 1 := by
        refine le_antisymm v.norm_le_one (le_of_not_gt fun hlt ↦ ha0 ?_)
        have hdvd : (p : ℤ_[p]) ∣ v := (PadicInt.norm_lt_one_iff_dvd v).mp hlt
        have happr : v.appr 1 = 0 := by
          rw [← PadicInt.val_toZModPow_eq_appr,
            (PadicInt.toZModPow_eq_zero_iff_dvd 1 v).mpr (by simpa using hdvd), ZMod.val_zero]
        rwa [← hv_dig 0, PadicInt.digit_zero]
      have hnorm_α : ‖α‖ = (p : ℝ) ^ (-n₁) := by
        have h1 : ‖α * (p : ℚ_[p]) ^ (-n₁)‖ = 1 := by rw [hv_eq, PadicInt.norm_coe, hv_norm]
        rw [norm_mul, norm_zpow, Padic.norm_p, inv_zpow', neg_neg] at h1
        calc ‖α‖ = ‖α‖ * (p : ℝ) ^ n₁ * (p : ℝ) ^ (-n₁) := by
              rw [mul_assoc, ← zpow_add₀ hp_ne, add_neg_cancel, zpow_zero, mul_one]
          _ = (p : ℝ) ^ (-n₁) := by rw [h1, one_mul]
      rw [Padic.norm_eq_zpow_neg_valuation hα] at hnorm_α
      have h1p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
      have hn_eq : n₁ = n₀ := by
        have := (zpow_right_inj₀ (zero_lt_one.trans h1p) h1p.ne').mp hnorm_α; dsimp [n₀]; omega
      subst hn_eq
      have huv : v = u := PadicInt.ext (by rw [← hv_eq, PadicInt.coe_lift])
      exact ⟨rfl, funext fun k ↦ by rw [← hv_dig k, huv]⟩
    refine ⟨⟨(n₀, u.digit), ⟨fun k ↦ u.digit_lt k, digit_zero_ne_zero_of_norm_eq_one hu_norm,
      hasSum_laurent_of_padicInt_unit α hα⟩, fun ⟨n₁, a⟩ ⟨ha_lt, ha0, hsum⟩ ↦ ?_⟩,
      fun n₁ a ha_lt ha0 hsum ↦ ?_⟩
    · rcases huniq n₁ a ha_lt ha0 hsum with ⟨rfl, rfl⟩; rfl
    · rw [(huniq n₁ a ha_lt ha0 hsum).1]
      have hle : (0 ≤ α.valuation ↔ ‖α‖ ≤ 1) := (Padic.norm_le_one_iff_val_nonneg α).symm
      exact ⟨hle, hle.trans ⟨fun h ↦ ⟨⟨α, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩⟩

end NormAndLaurent

end Papers.arxiv_2308_11718
