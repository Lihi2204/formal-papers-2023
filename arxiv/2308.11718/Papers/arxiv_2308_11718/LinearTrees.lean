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

public import Papers.arxiv_2308_11718.PolynomialTrees
public import Mathlib.Data.Nat.ModEq

import Mathlib.Data.Int.ModEq
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Section 3: Linear $p$-Adic Valuation Trees

This module formalizes Section 3 of Dillon Snyder, "Products of $p$-Adic Valuation Trees"
(`arXiv:2308.11718v1`, `CC BY 4.0`), in Lean under standard Lean axioms.

## Main declarations

- `linearSeq`, `linearPoly`, `linearRootPadicInt`, `norm_neg_div_le_one_iff_not_dvd`,
  `natCast_le_ratExtVal_linearSeq_iff_modEq`: linear sequences $a n + b$, $p$-adic integer roots
  $-b/a \in \mathbb{Z}_p$, and the modular congruence characterization of $p^k \mid a n + b$.
- `linear_node_splitting`, `linear_unique_infiniteBranch`, `linear_tree_of_notMem_padicInt`:
  complete structure of linear $p$-adic valuation trees when $-b/a \in \mathbb{Z}_p$ and when
  $-b/a \notin \mathbb{Z}_p$.
- `example_3_2_digits`, `example_3_2_tree`: worked base-$3$ example $f(n) = 2n - 5$.

## Source correspondence

- Proposition 3.1: `linear_node_splitting`, `linear_unique_infiniteBranch`.
- Example 3.2: `example_3_2_digits`, `example_3_2_tree`.
- Remark 3.3: `linear_tree_of_notMem_padicInt`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2308_11718

section LinearSequences

/-! ### Linear sequences, $p$-adic integer roots, and modular congruences -/

/-- The integer-coefficient linear sequence $n \mapsto a n + b$ viewed in $\mathbb{Q}$. -/
def linearSeq (a b : ℤ) (n : ℕ) : ℚ := (a : ℚ) * (n : ℚ) + (b : ℚ)

/-- Unfolding identity for `linearSeq`. -/
theorem linearSeq_def (a b : ℤ) (n : ℕ) :
    linearSeq a b n = (a : ℚ) * (n : ℚ) + (b : ℚ) := rfl

/-- Evaluation of `linearSeq`. -/
@[simp, grind =]
theorem linearSeq_apply (a b : ℤ) (n : ℕ) :
    linearSeq a b n = (a : ℚ) * (n : ℚ) + (b : ℚ) := rfl

/-- Integer-cast form of `linearSeq`. -/
theorem linearSeq_eq_intCast (a b : ℤ) (n : ℕ) :
    linearSeq a b n = ((a * (n : ℤ) + b : ℤ) : ℚ) := by simp [linearSeq]

/-- The linear polynomial $a X + b \in \mathbb{Q}[X]$ associated to `linearSeq a b`. -/
noncomputable def linearPoly (a b : ℤ) : ℚ[X] :=
  Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (b : ℚ)

/-- Unfolding identity for `linearPoly`. -/
theorem linearPoly_def (a b : ℤ) :
    linearPoly a b = Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (b : ℚ) := rfl

/-- `linearPoly a b` is nonzero whenever $a \neq 0$. -/
theorem linearPoly_ne_zero {a : ℤ} (b : ℤ) (ha : a ≠ 0) : linearPoly a b ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun P : ℚ[X] ↦ P.coeff 1) h
  simp only [linearPoly, coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, add_zero,
    coeff_zero] at h1
  exact ha (Int.cast_injective h1)

/-- `polySeq (linearPoly a b)` equals `linearSeq a b`. -/
@[simp, grind =]
theorem polySeq_linearPoly (a b : ℤ) : polySeq (linearPoly a b) = linearSeq a b := by
  ext n; simp [polySeq_apply, linearPoly, linearSeq]

private lemma norm_le_one_iff_exists_padicInt {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    ‖x‖ ≤ 1 ↔ ∃ α : ℤ_[p], (α : ℚ_[p]) = x :=
  ⟨fun hx ↦ ⟨Padic.lift x hx, PadicInt.coe_lift hx⟩,
    fun ⟨α, hα⟩ ↦ hα ▸ (PadicInt.norm_coe α).symm ▸ α.norm_le_one⟩

/-- For coprime integers $a, b$ with $a \neq 0$, $-b/a \in \mathbb{Z}_p$ iff $p \nmid a$. -/
theorem norm_neg_div_le_one_iff_not_dvd {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) :
    ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1 ↔ ¬ (p : ℤ) ∣ a := by
  have hcast : (-(b : ℚ) / (a : ℚ) : ℚ_[p]) = (((-(b : ℚ) / (a : ℚ) : ℚ)) : ℚ_[p]) := by
    push_cast; rfl
  rw [hcast, Padic.norm_le_one_iff_val_nonneg]
  by_cases hb : b = 0
  · subst hb; have ha_abs : a.natAbs = 1 := by simpa using hgcd
    have ha_unit : a = 1 ∨ a = -1 := by omega
    have hndvd : ¬ (p : ℤ) ∣ a := fun hdvd ↦ hp.out.not_dvd_one (by
      have := Int.natCast_dvd.mp hdvd; rcases ha_unit with rfl | rfl <;> simpa using this)
    simp [hndvd]
  · have hnb : -(b : ℚ) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hb)
    have hna : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    rw [Padic.valuation_ratCast, padicValRat.div hnb hna, padicValRat.neg,
      padicValRat.of_int, padicValRat.of_int]
    refine ⟨fun hle hpa ↦ ?_, fun hna_dvd ↦ ?_⟩
    · have hvb : padicValInt p b = 0 := padicValInt.eq_zero_of_not_dvd (fun hpb ↦
        hp.out.not_dvd_one (by
          have hd : p ∣ Int.gcd a b := Nat.dvd_gcd (Int.natCast_dvd.mp hpa) (Int.natCast_dvd.mp hpb)
          rwa [hgcd] at hd))
      have hdvd1 : (p : ℤ) ^ 1 ∣ a := by simpa using hpa
      rw [padicValInt_dvd_iff] at hdvd1; rcases hdvd1 with rfl | h <;> omega
    · rw [padicValInt.eq_zero_of_not_dvd hna_dvd]; omega

/-- The $p$-adic integer root $\alpha = -b/a \in \mathbb{Z}_p$ when $\|-b/a\|_p \le 1$. -/
noncomputable def linearRootPadicInt (p : ℕ) [Fact p.Prime] (a b : ℤ)
    (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) : ℤ_[p] :=
  Padic.lift (-(b : ℚ) / (a : ℚ) : ℚ_[p]) hmem

/-- Unfolding identity for `linearRootPadicInt`. -/
theorem linearRootPadicInt_def (p : ℕ) [Fact p.Prime] (a b : ℤ)
    (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) :
    linearRootPadicInt p a b hmem = Padic.lift (-(b : ℚ) / (a : ℚ) : ℚ_[p]) hmem := rfl

/-- Coercion of `linearRootPadicInt p a b hmem` to $\mathbb{Q}_p$ is $-b/a$. -/
@[simp, grind =]
theorem coe_linearRootPadicInt {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) :
    ((linearRootPadicInt p a b hmem : ℤ_[p]) : ℚ_[p]) = (-(b : ℚ) / (a : ℚ) : ℚ_[p]) :=
  PadicInt.coe_lift hmem

/-- In $\mathbb{Z}_p$, $a x + b = a (x - \alpha)$ where $\alpha = -b/a$. -/
theorem intCast_mul_add_eq_mul_sub_linearRootPadicInt {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) (x : ℤ_[p]) :
    (a : ℤ_[p]) * x + (b : ℤ_[p]) = (a : ℤ_[p]) * (x - linearRootPadicInt p a b hmem) := by
  have hroot : (a : ℤ_[p]) * linearRootPadicInt p a b hmem + (b : ℤ_[p]) = 0 := by
    apply Subtype.coe_injective; push_cast; rw [coe_linearRootPadicInt]
    have ha_qp : (a : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr ha
    push_cast; field_simp [ha_qp]; ring
  linear_combination hroot

/-- In $\mathbb{Q}_p$, `linearRootPadicInt` is a root of `linearPoly a b`. -/
theorem aeval_linearRootPadicInt_linearPoly {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) :
    Polynomial.aeval ((linearRootPadicInt p a b hmem : ℤ_[p]) : ℚ_[p]) (linearPoly a b) = 0 := by
  rw [linearPoly_def, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
    coe_linearRootPadicInt]
  have ha_qp : (a : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr ha
  simp only [eq_ratCast]; push_cast; field_simp [ha_qp]; ring

/-- Key modular congruence equivalence: for coprime $a, b$ with $a \neq 0$ and
$\alpha = -b/a \in \mathbb{Z}_p$, $v_p(a n + b) \ge k$ iff $n \equiv \alpha.\mathrm{appr}\,k
\pmod{p^k}$. -/
theorem natCast_le_ratExtVal_linearSeq_iff_modEq {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1)
    (k n : ℕ) :
    (k : WithTop ℤ) ≤ ratExtVal p (linearSeq a b n) ↔
      n ≡ (linearRootPadicInt p a b hmem).appr k [MOD p ^ k] := by
  let α := linearRootPadicInt p a b hmem
  have ha_unit : IsUnit (a : ℤ_[p]) :=
    PadicInt.isUnit_intCast_iff.mpr ((norm_neg_div_le_one_iff_not_dvd ha hgcd).mp hmem)
  rw [linearSeq_eq_intCast, natCast_le_ratExtVal_intCast_iff_dvd, ← PadicInt.pow_p_dvd_int_iff]
  push_cast; rw [intCast_mul_add_eq_mul_sub_linearRootPadicInt ha hmem, ha_unit.dvd_mul_left]
  have hd := PadicInt.dvd_sub_appr α k
  have hsub_appr : (p : ℤ_[p]) ^ k ∣ (n : ℤ_[p]) - α ↔
      (p : ℤ_[p]) ^ k ∣ (n : ℤ_[p]) - (α.appr k : ℤ_[p]) :=
    ⟨fun h ↦ by rw [show (n : ℤ_[p]) - (α.appr k : ℤ_[p]) =
        ((n : ℤ_[p]) - α) + (α - (α.appr k : ℤ_[p])) by ring]; exact dvd_add h hd,
     fun h ↦ by rw [show (n : ℤ_[p]) - α =
        ((n : ℤ_[p]) - (α.appr k : ℤ_[p])) - (α - (α.appr k : ℤ_[p])) by ring]; exact dvd_sub h hd⟩
  rw [hsub_appr, show ((n : ℤ_[p]) - (α.appr k : ℤ_[p])) =
      (((n : ℤ) - (α.appr k : ℤ) : ℤ) : ℤ_[p]) from by push_cast; rfl,
    PadicInt.pow_p_dvd_int_iff, ← Nat.cast_pow, ← Int.modEq_iff_dvd,
    Int.natCast_modEq_iff, Nat.ModEq.comm]

/-- Exact finite valuation characterization for `linearSeq a b`: $\nu_p(a n + b) = k$ iff
$n \equiv \alpha.\mathrm{appr}\,k \pmod{p^k}$ and
$n \not\equiv \alpha.\mathrm{appr}\,(k + 1) \pmod{p^{k+1}}$. -/
theorem ratExtVal_linearSeq_eq_natCast_iff_modEq {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1)
    (k n : ℕ) :
    ratExtVal p (linearSeq a b n) = (k : WithTop ℤ) ↔
      n ≡ (linearRootPadicInt p a b hmem).appr k [MOD p ^ k] ∧
        ¬ n ≡ (linearRootPadicInt p a b hmem).appr (k + 1) [MOD p ^ (k + 1)] := by
  have hle := natCast_le_ratExtVal_linearSeq_iff_modEq ha hgcd hmem k n
  have hle1 := natCast_le_ratExtVal_linearSeq_iff_modEq ha hgcd hmem (k + 1) n
  rw [linearSeq_eq_intCast, ratExtVal_intCast_eq_iff_dvd,
    ← natCast_le_ratExtVal_intCast_iff_dvd, ← linearSeq_eq_intCast,
    ← natCast_le_ratExtVal_intCast_iff_dvd, ← linearSeq_eq_intCast]
  exact and_congr hle (not_congr hle1)

end LinearSequences

section LinearTrees

/-! ### Section 3: Linear trees (Proposition 3.1, Example 3.2, Remark 3.3) -/

/-- When a single child index $d < p$ is non-terminating and all other children terminate, the
counts of terminating and non-terminating children are $p - 1$ and $1$. -/
theorem child_filter_cards_one (S : ℕ → ℚ) (p k u d : ℕ) (hd : d < p)
    (hnt_d : IsNonTerminatingNode S p (k + 1) (u + d * p ^ k))
    (hterm_ne : ∀ j < p, j ≠ d → IsTerminatingNode S p (k + 1) (u + j * p ^ k)) :
    (@Finset.filter _ (fun j ↦ IsTerminatingNode S p (k + 1) (u + j * p ^ k))
        (Classical.decPred _) (Finset.range p)).card = p - 1 ∧
      (@Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (k + 1) (u + j * p ^ k))
        (Classical.decPred _) (Finset.range p)).card = 1 := by
  have hiff : ∀ j < p, IsTerminatingNode S p (k + 1) (u + j * p ^ k) ↔ j ≠ d := fun j hj ↦
    ⟨fun ht h ↦ (isNonTerminatingNode_iff_not_isTerminatingNode.mp hnt_d) (h ▸ ht), hterm_ne j hj⟩
  have hts : @Finset.filter _ (fun j ↦ IsTerminatingNode S p (k + 1) (u + j * p ^ k))
      (Classical.decPred _) (Finset.range p) = (Finset.range p).erase d := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    exact ⟨fun ⟨hj, hp⟩ ↦ ⟨(hiff j hj).mp hp, hj⟩, fun ⟨hn, hj⟩ ↦ ⟨hj, (hiff j hj).mpr hn⟩⟩
  have hnts : @Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (k + 1) (u + j * p ^ k))
      (Classical.decPred _) (Finset.range p) = {d} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      isNonTerminatingNode_iff_not_isTerminatingNode]
    exact ⟨fun ⟨hj, hp⟩ ↦ by rwa [hiff j hj, not_not] at hp,
      fun hj ↦ hj ▸ ⟨hd, fun ht ↦ ((hiff d hd).mp ht) rfl⟩⟩
  rw [hts, Finset.card_erase_of_mem (Finset.mem_range.mpr hd), Finset.card_range,
    hnts, Finset.card_singleton]; exact ⟨rfl, rfl⟩

/-- When two distinct child indices $d_1, d_2 < p$ are non-terminating and all remaining children
terminate, the counts of terminating and non-terminating children are $p - 2$ and $2$. -/
theorem child_filter_cards_two (S : ℕ → ℚ) (p k u d₁ d₂ : ℕ) (hd₁ : d₁ < p) (hd₂ : d₂ < p)
    (hne : d₁ ≠ d₂) (hnt₁ : IsNonTerminatingNode S p (k + 1) (u + d₁ * p ^ k))
    (hnt₂ : IsNonTerminatingNode S p (k + 1) (u + d₂ * p ^ k))
    (hterm_ne : ∀ j < p, j ≠ d₁ → j ≠ d₂ → IsTerminatingNode S p (k + 1) (u + j * p ^ k)) :
    (@Finset.filter _ (fun j ↦ IsTerminatingNode S p (k + 1) (u + j * p ^ k))
        (Classical.decPred _) (Finset.range p)).card = p - 2 ∧
      (@Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (k + 1) (u + j * p ^ k))
        (Classical.decPred _) (Finset.range p)).card = 2 := by
  have hiff : ∀ j < p,
      IsTerminatingNode S p (k + 1) (u + j * p ^ k) ↔ j ≠ d₁ ∧ j ≠ d₂ := fun j hj ↦
    ⟨fun ht ↦ ⟨fun h1 ↦ (isNonTerminatingNode_iff_not_isTerminatingNode.mp hnt₁) (h1 ▸ ht),
        fun h2 ↦ (isNonTerminatingNode_iff_not_isTerminatingNode.mp hnt₂) (h2 ▸ ht)⟩,
      fun ⟨h1, h2⟩ ↦ hterm_ne j hj h1 h2⟩
  have hts : @Finset.filter _ (fun j ↦ IsTerminatingNode S p (k + 1) (u + j * p ^ k))
      (Classical.decPred _) (Finset.range p) = ((Finset.range p).erase d₁).erase d₂ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    exact ⟨fun ⟨hj, hp⟩ ↦ let h := (hiff j hj).mp hp; ⟨h.2, h.1, hj⟩,
      fun ⟨h2, h1, hj⟩ ↦ ⟨hj, (hiff j hj).mpr ⟨h1, h2⟩⟩⟩
  have hnts : @Finset.filter _ (fun j ↦ IsNonTerminatingNode S p (k + 1) (u + j * p ^ k))
      (Classical.decPred _) (Finset.range p) = {d₁, d₂} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      isNonTerminatingNode_iff_not_isTerminatingNode]
    exact ⟨fun ⟨hj, hnt⟩ ↦ by rw [hiff j hj] at hnt; tauto, fun h ↦ by
      rcases h with rfl | rfl; exacts [⟨hd₁, fun ht ↦ ((hiff _ hd₁).mp ht).1 rfl⟩,
        ⟨hd₂, fun ht ↦ ((hiff _ hd₂).mp ht).2 rfl⟩]⟩
  rw [hts, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hd₂⟩),
    Finset.card_erase_of_mem (Finset.mem_range.mpr hd₁), Finset.card_range,
    hnts, Finset.card_pair hne]; exact ⟨by omega, rfl⟩

/-- Any child $j \neq \alpha.\mathrm{digit}\,k$ of $\alpha.\mathrm{appr}\,k$ terminates with exact
valuation $k$ for `linearSeq a b`. -/
theorem linearSeq_child_terminating {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1)
    (k j : ℕ) (hj : j < p) (hj_ne : j ≠ (linearRootPadicInt p a b hmem).digit k) :
    IsTerminatingWithVal (linearSeq a b) p (k + 1)
      ((linearRootPadicInt p a b hmem).appr k + j * p ^ k) (k : ℤ) := by
  let α := linearRootPadicInt p a b hmem; rw [isTerminatingWithVal_iff_ratExtVal]; intro m
  rw [show ((k : ℤ) : WithTop ℤ) = ((k : ℕ) : WithTop ℤ) from rfl,
    ratExtVal_linearSeq_eq_natCast_iff_modEq ha hgcd hmem]
  refine ⟨?_, fun hmod ↦ ?_⟩
  · rw [show α.appr k + j * p ^ k + m * p ^ (k + 1) = α.appr k + (j + m * p) * p ^ k by
      rw [pow_succ']; ring]; exact Nat.add_mul_mod_self_right _ _ _
  · change (α.appr k + j * p ^ k + m * p ^ (k + 1)) % p ^ (k + 1) =
      α.appr (k + 1) % p ^ (k + 1) at hmod
    rw [Nat.add_mul_mod_self_right] at hmod
    have hlt1 : α.appr k + j * p ^ k < p ^ (k + 1) := by
      have := α.appr_lt k; rw [pow_succ']; nlinarith
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (α.appr_lt (k + 1)),
      PadicInt.appr_succ_eq_add_digit_mul_pow α k] at hmod
    exact hj_ne (Nat.mul_right_cancel (pow_pos (Fact.out : p.Prime).pos k)
      (Nat.add_left_cancel hmod))

/-- The root-aligned child $\alpha.\mathrm{appr}\,k + \alpha.\mathrm{digit}\,k \cdot p^k$ has
valuation at least $k + 1$ for `linearSeq a b`. -/
theorem linearSeq_child_hasValAtLeast {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) (k : ℕ) :
    HasValuationAtLeast (linearSeq a b) p (k + 1)
      ((linearRootPadicInt p a b hmem).appr k + (linearRootPadicInt p a b hmem).digit k * p ^ k)
      ((k : ℤ) + 1) := fun m ↦ by
  let α := linearRootPadicInt p a b hmem
  rw [← PadicInt.appr_succ_eq_add_digit_mul_pow α k,
    show (((k : ℤ) + 1 : ℤ) : WithTop ℤ) = ((k + 1 : ℕ) : WithTop ℤ) from by push_cast; rfl,
    natCast_le_ratExtVal_linearSeq_iff_modEq ha hgcd hmem (k + 1)]
  exact Nat.add_mul_mod_self_right _ _ _

private lemma linearSeq_appr_isNonTerminatingNode {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) (k : ℕ) :
    IsNonTerminatingNode (linearSeq a b) p k ((linearRootPadicInt p a b hmem).appr k) := by
  let α := linearRootPadicInt p a b hmem; have hp2 : 2 ≤ p := hp.out.two_le
  let j : ℕ := if α.digit k = 0 then 1 else 0
  have hj_lt : j < p := by dsimp [j]; split_ifs <;> omega
  have hj_ne : j ≠ α.digit k := by dsimp [j]; split_ifs <;> omega
  refine ⟨α.digit k, j, fun heq ↦ ?_⟩
  have h1 : (((k + 1 : ℕ) : WithTop ℤ)) ≤
      ratExtVal p (linearSeq a b (α.appr k + α.digit k * p ^ k)) := by
    simpa [PadicInt.appr_succ_eq_add_digit_mul_pow α k] using
      linearSeq_child_hasValAtLeast ha hgcd hmem k 0
  have h2 : ratExtVal p (linearSeq a b (α.appr k + j * p ^ k)) = (k : WithTop ℤ) := by
    have ht := linearSeq_child_terminating ha hgcd hmem k j hj_lt hj_ne
    rw [isTerminatingWithVal_iff_ratExtVal] at ht; simpa using ht 0
  rw [heq, h2] at h1
  have hlt : ((k : ℤ) : WithTop ℤ) < ((k + 1 : ℕ) : WithTop ℤ) := by
    rw [show ((k + 1 : ℕ) : WithTop ℤ) = (((k : ℤ) + 1 : ℤ) : WithTop ℤ) from by push_cast; rfl,
      WithTop.coe_lt_coe]; omega
  exact (not_le_of_gt hlt) h1

/-- Every level-$k$ non-terminating node of `linearSeq a b` when $-b/a \in \mathbb{Z}_p$ is
uniquely `(linearRootPadicInt p a b hmem).appr k`. -/
theorem nonTerminatingTreeNodes_linearSeq {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1)
    (k : ℕ) :
    nonTerminatingTreeNodes (linearSeq a b) p k = {(linearRootPadicInt p a b hmem).appr k} := by
  let α := linearRootPadicInt p a b hmem; induction k with
  | zero =>
    have ha0 : α.appr 0 = 0 := by simp
    ext c; simp only [mem_nonTerminatingTreeNodes_iff, treeNodes_zero, Set.mem_singleton_iff]
    rw [ha0]; exact ⟨fun h ↦ h.1, fun h ↦
      ⟨h, by subst h; rw [← ha0]; exact linearSeq_appr_isNonTerminatingNode ha hgcd hmem 0⟩⟩
  | succ k ih =>
    ext u; simp only [mem_nonTerminatingTreeNodes_iff, treeNodes_succ, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨c, hc_t, hc_nt, j, hj, rfl⟩, hu_nt⟩
      have hc_eq : c = α.appr k := by
        have hc : c ∈ nonTerminatingTreeNodes (linearSeq a b) p k := ⟨hc_t, hc_nt⟩
        rwa [ih, Set.mem_singleton_iff] at hc
      subst hc_eq; by_cases hj_eq : j = α.digit k
      · subst hj_eq; exact (PadicInt.appr_succ_eq_add_digit_mul_pow α k).symm
      · exact absurd (linearSeq_child_terminating ha hgcd hmem k j hj hj_eq).isTerminatingNode
          (isNonTerminatingNode_iff_not_isTerminatingNode.mp hu_nt)
    · rintro rfl
      have h0 : α.appr k ∈ nonTerminatingTreeNodes (linearSeq a b) p k := by rw [ih]; rfl
      exact ⟨⟨α.appr k, h0.1, h0.2, α.digit k, α.digit_lt k,
        PadicInt.appr_succ_eq_add_digit_mul_pow α k⟩,
        linearSeq_appr_isNonTerminatingNode ha hgcd hmem (k + 1)⟩

/-- Level-$(k + 1)$ tree nodes of `linearSeq a b` when $-b/a \in \mathbb{Z}_p$. -/
theorem treeNodes_linearSeq_succ {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1)
    (k : ℕ) :
    treeNodes (linearSeq a b) p (k + 1) =
      {u : ℕ | ∃ j < p, u = (linearRootPadicInt p a b hmem).appr k + j * p ^ k} := by
  have ih := nonTerminatingTreeNodes_linearSeq ha hgcd hmem k
  ext u; simp only [treeNodes_succ, Set.mem_ofPred_eq]; refine ⟨?_, fun ⟨j, hj, hu⟩ ↦ ?_⟩
  · rintro ⟨c, hc_t, hc_nt, j, hj, rfl⟩
    have hc : c ∈ nonTerminatingTreeNodes (linearSeq a b) p k := ⟨hc_t, hc_nt⟩
    rw [ih, Set.mem_singleton_iff] at hc; subst hc; exact ⟨j, hj, rfl⟩
  · have h0 : (linearRootPadicInt p a b hmem).appr k ∈
        nonTerminatingTreeNodes (linearSeq a b) p k := by rw [ih]; rfl
    exact ⟨_, h0.1, h0.2, j, hj, hu⟩

/-- Level-$(k + 1)$ terminating tree nodes of `linearSeq a b` when $-b/a \in \mathbb{Z}_p$. -/
theorem terminatingTreeNodes_linearSeq_succ {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1)
    (k : ℕ) :
    terminatingTreeNodes (linearSeq a b) p (k + 1) =
      {u : ℕ | ∃ j < p, j ≠ (linearRootPadicInt p a b hmem).digit k ∧
        u = (linearRootPadicInt p a b hmem).appr k + j * p ^ k} := by
  let α := linearRootPadicInt p a b hmem
  ext u; rw [mem_terminatingTreeNodes_iff, treeNodes_linearSeq_succ ha hgcd hmem k]
  simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨⟨j, hj, rfl⟩, hut⟩; refine ⟨j, hj, fun hj_eq ↦ ?_, rfl⟩
    rw [hj_eq, ← PadicInt.appr_succ_eq_add_digit_mul_pow α k] at hut
    exact (isNonTerminatingNode_iff_not_isTerminatingNode.mp
      (linearSeq_appr_isNonTerminatingNode ha hgcd hmem (k + 1))) hut
  · rintro ⟨j, hj, hj_ne, rfl⟩
    exact ⟨⟨j, hj, rfl⟩, (linearSeq_child_terminating ha hgcd hmem k j hj hj_ne).isTerminatingNode⟩

/-- Characterization of node splitting for linear $p$-adic valuation trees when
$-b/a \in \mathbb{Z}_p$: at every level $k$, the unique non-terminating node
$\alpha.\mathrm{appr}\,k$ splits into $p - 1$ terminating child nodes of valuation $k$ and $1$
non-terminating child node of valuation at least $k + 1$. -/
theorem linear_node_splitting {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1)
    (k : ℕ) :
    let α := linearRootPadicInt p a b hmem
    nonTerminatingTreeNodes (linearSeq a b) p k = {α.appr k} ∧
      ∀ u ∈ nonTerminatingTreeNodes (linearSeq a b) p k,
        u = α.appr k ∧
        (∀ j < p, j ≠ α.digit k →
          u + j * p ^ k ∈ terminatingTreeNodes (linearSeq a b) p (k + 1) ∧
          IsTerminatingWithVal (linearSeq a b) p (k + 1) (u + j * p ^ k) (k : ℤ)) ∧
        (u + α.digit k * p ^ k ∈ nonTerminatingTreeNodes (linearSeq a b) p (k + 1) ∧
          HasValuationAtLeast (linearSeq a b) p (k + 1) (u + α.digit k * p ^ k) ((k : ℤ) + 1)) ∧
        (@Finset.filter _ (fun j ↦ IsTerminatingNode (linearSeq a b) p (k + 1) (u + j * p ^ k))
          (Classical.decPred _) (Finset.range p)).card = p - 1 ∧
        (@Finset.filter _ (fun j ↦ IsNonTerminatingNode (linearSeq a b) p (k + 1) (u + j * p ^ k))
          (Classical.decPred _) (Finset.range p)).card = 1 := by
  intro α; have hnt := nonTerminatingTreeNodes_linearSeq ha hgcd hmem k
  refine ⟨hnt, fun u hu ↦ ?_⟩; rw [hnt, Set.mem_singleton_iff] at hu; subst hu
  have hnt_succ :
      α.appr k + α.digit k * p ^ k ∈ nonTerminatingTreeNodes (linearSeq a b) p (k + 1) := by
    rw [nonTerminatingTreeNodes_linearSeq ha hgcd hmem (k + 1), Set.mem_singleton_iff,
      PadicInt.appr_succ_eq_add_digit_mul_pow α k]
  have hcards := child_filter_cards_one (linearSeq a b) p k (α.appr k) (α.digit k)
    (α.digit_lt k) hnt_succ.2
    (fun j hj hj_ne ↦ (linearSeq_child_terminating ha hgcd hmem k j hj hj_ne).isTerminatingNode)
  exact ⟨rfl, fun j hj hj_ne ↦ ⟨by
      rw [terminatingTreeNodes_linearSeq_succ ha hgcd hmem k]; exact ⟨j, hj, hj_ne, rfl⟩,
    linearSeq_child_terminating ha hgcd hmem k j hj hj_ne⟩,
    ⟨hnt_succ, linearSeq_child_hasValAtLeast ha hgcd hmem k⟩, hcards.1, hcards.2⟩

/-- Uniqueness of the infinite branch in a linear $p$-adic valuation tree when $-b/a \in
\mathbb{Z}_p$: $w$ is an infinite branch iff $w(k) = \alpha.\mathrm{appr}\,k$ for all $k$. -/
theorem linear_unique_infiniteBranch {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1)
    (w : ℕ → ℕ) :
    IsInfiniteBranch (linearSeq a b) p w ↔
      w = fun k ↦ (linearRootPadicInt p a b hmem).appr k := by
  let α := linearRootPadicInt p a b hmem
  refine ⟨fun hw ↦ funext fun k ↦ ?_, fun h ↦ h ▸ ⟨by simp, fun k ↦ ?_,
    fun k ↦ ⟨α.digit k, α.digit_lt k, PadicInt.appr_succ_eq_add_digit_mul_pow α k⟩⟩⟩
  · have hk := hw.2.1 k; rwa [nonTerminatingTreeNodes_linearSeq ha hgcd hmem k,
      Set.mem_singleton_iff] at hk
  · rw [nonTerminatingTreeNodes_linearSeq ha hgcd hmem k]; rfl

/-- Linear $p$-adic valuation tree when $-b/a \notin \mathbb{Z}_p$: $p \mid a$, $p \nmid b$,
every term $a n + b$ has $p$-adic valuation $0$, the root node $0$ terminates with valuation $0$,
and all levels $k \ge 1$ are empty. -/
theorem linear_tree_of_notMem_padicInt {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hnot : ¬ ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) :
    ((p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b) ∧ (∀ n : ℤ, a * n + b ≠ 0 ∧ padicValInt p (a * n + b) = 0) ∧
      IsTerminatingWithVal (linearSeq a b) p 0 0 0 ∧
      terminatingTreeNodes (linearSeq a b) p 0 = {0} ∧
      nonTerminatingTreeNodes (linearSeq a b) p 0 = ∅ ∧
      (∀ k ≥ 1, treeNodes (linearSeq a b) p k = ∅) := by
  have hpa : (p : ℤ) ∣ a := by
    by_contra hna; exact hnot ((norm_neg_div_le_one_iff_not_dvd ha hgcd).mpr hna)
  have hnb : ¬ (p : ℤ) ∣ b := fun hpb ↦ hp.out.not_dvd_one (by
    have hd : p ∣ Int.gcd a b := Nat.dvd_gcd (Int.natCast_dvd.mp hpa) (Int.natCast_dvd.mp hpb)
    rwa [hgcd] at hd)
  have hval : ∀ n : ℤ, a * n + b ≠ 0 ∧ padicValInt p (a * n + b) = 0 := fun n ↦ by
    have hndvd : ¬ (p : ℤ) ∣ a * n + b :=
      fun h ↦ hnb (by simpa using dvd_sub h (dvd_mul_of_dvd_left hpa n))
    exact ⟨fun h0 ↦ hndvd (h0 ▸ dvd_zero _), padicValInt.eq_zero_of_not_dvd hndvd⟩
  have htv0 : IsTerminatingWithVal (linearSeq a b) p 0 0 0 := by
    rw [isTerminatingWithVal_def]; intro n
    have h := hval (n : ℤ); simp only [zero_add, pow_zero, mul_one, linearSeq_eq_intCast]
    exact ⟨Int.cast_ne_zero.mpr h.1, by rw [padicValRat.of_int, h.2, Nat.cast_zero]⟩
  have ht0 := htv0.isTerminatingNode
  have hterm0 : terminatingTreeNodes (linearSeq a b) p 0 = {0} := by
    ext c; simp only [mem_terminatingTreeNodes_iff, treeNodes_zero, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ ht0⟩⟩
  have hnt0 : nonTerminatingTreeNodes (linearSeq a b) p 0 = ∅ := by
    ext c; simp only [mem_nonTerminatingTreeNodes_iff, treeNodes_zero, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hc; subst hc; exact not_isNonTerminatingNode_iff.mpr ht0
  have hempty : ∀ k ≥ 1, treeNodes (linearSeq a b) p k = ∅ := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk; rw [add_comm]
    induction m with
    | zero =>
      ext u; rw [zero_add, treeNodes_succ]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨c, hc_t, hc_nt, _⟩
      have hc : c ∈ nonTerminatingTreeNodes (linearSeq a b) p 0 := ⟨hc_t, hc_nt⟩
      rwa [hnt0] at hc
    | succ m ih =>
      ext u; rw [treeNodes_succ]; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨c, hc_t, _⟩; rwa [ih] at hc_t
  exact ⟨⟨hpa, hnb⟩, hval, htv0, hterm0, hnt0, hempty⟩

/-- Level-$(k + 1)$ splitting description at $p = 3$ for scaled linear sequences $c (a n + b)$. -/
theorem linear_level_p3 {a b : ℤ} (ha : a ≠ 0) (hgcd : Int.gcd a b = 1)
    (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[3])‖ ≤ 1) {c : ℚ} (hc : c ≠ 0)
    {k u d j₁ j₂ : ℕ} (hu : (linearRootPadicInt 3 a b hmem).appr k = u)
    (hd : (linearRootPadicInt 3 a b hmem).digit k = d)
    (hj₁ : j₁ < 3) (hj₂ : j₂ < 3) (hne₁ : j₁ ≠ d) (hne₂ : j₂ ≠ d) (hne₁₂ : j₁ ≠ j₂) :
    let S := fun n ↦ c * linearSeq a b n
    terminatingTreeNodes S 3 (k + 1) = {u + j₁ * 3 ^ k, u + j₂ * 3 ^ k} ∧
      nonTerminatingTreeNodes S 3 (k + 1) = {u + d * 3 ^ k} ∧
      IsTerminatingWithVal S 3 (k + 1) (u + j₁ * 3 ^ k) (padicValRat 3 c + (k : ℤ)) ∧
      IsTerminatingWithVal S 3 (k + 1) (u + j₂ * 3 ^ k) (padicValRat 3 c + (k : ℤ)) := by
  intro S; let α := linearRootPadicInt 3 a b hmem
  have hsplit := (linear_node_splitting (p := 3) ha hgcd hmem k).2 u
    (by rw [nonTerminatingTreeNodes_linearSeq ha hgcd hmem k, hu]; rfl)
  obtain ⟨_, _, _, hterm_eq, hnt_eq⟩ := treeNodes_eq_of_const_mul (S := linearSeq a b) (p := 3) hc
  have shift : ∀ w, IsTerminatingWithVal (linearSeq a b) 3 (k + 1) w (k : ℤ) →
      IsTerminatingWithVal S 3 (k + 1) w (padicValRat 3 c + (k : ℤ)) := fun w h ↦ by
    rw [isTerminatingWithVal_iff_ratExtVal] at h ⊢; intro n
    rw [show S _ = c * linearSeq a b _ from rfl, ratExtVal_mul, ratExtVal_of_ne_zero 3 hc, h n,
      ← WithTop.coe_add]
  refine ⟨?_, ?_, shift _ (hsplit.2.1 j₁ hj₁ (hd ▸ hne₁)).2,
    shift _ (hsplit.2.1 j₂ hj₂ (hd ▸ hne₂)).2⟩
  · ext w; rw [← hterm_eq (k + 1), terminatingTreeNodes_linearSeq_succ ha hgcd hmem k]
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hu, hd]
    have hd_lt : d < 3 := hd ▸ α.digit_lt k
    exact ⟨fun ⟨j, hj, hjne, hw⟩ ↦ by
        subst hw; rcases (by omega : j = j₁ ∨ j = j₂) with rfl | rfl <;> simp,
      fun hw ↦ by rcases hw with rfl | rfl; exacts [⟨j₁, hj₁, hne₁, rfl⟩, ⟨j₂, hj₂, hne₂, rfl⟩]⟩
  · rw [← hnt_eq (k + 1), nonTerminatingTreeNodes_linearSeq ha hgcd hmem (k + 1),
      PadicInt.appr_succ_eq_add_digit_mul_pow α k, hu, hd]

/-- Compute `(linearRootPadicInt p a b hmem).appr N` from a representative $u < p^N$ satisfying
$p^N \mid a u + b$. -/
theorem linearRoot_appr_eq_of_dvd {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1)
    {N u : ℕ} (hu_lt : u < p ^ N) (hdvd : (p : ℤ) ^ N ∣ a * (u : ℤ) + b) :
    (linearRootPadicInt p a b hmem).appr N = u := by
  have hmod : u ≡ (linearRootPadicInt p a b hmem).appr N [MOD p ^ N] := by
    rw [← natCast_le_ratExtVal_linearSeq_iff_modEq ha hgcd hmem N u, linearSeq_eq_intCast,
      natCast_le_ratExtVal_intCast_iff_dvd]; exact hdvd
  change u % p ^ N = (linearRootPadicInt p a b hmem).appr N % p ^ N at hmod
  rw [Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt ((linearRootPadicInt p a b hmem).appr_lt N)] at hmod
  exact hmod.symm

private lemma linearRoot_appr_lt_le {p : ℕ} [Fact p.Prime] (α : ℤ_[p]) {N u k : ℕ}
    (hN : α.appr N = u) (hk : k ≤ N) : α.appr k = u % p ^ k := by rw [← α.appr_mod_pow hk, hN]

private lemma linearRoot_digit_of_appr {p : ℕ} [Fact p.Prime] (α : ℤ_[p]) {k a₀ a₁ : ℕ}
    (h0 : α.appr k = a₀) (h1 : α.appr (k + 1) = a₁) :
    α.digit k = (a₁ - a₀) / p ^ k := by rw [PadicInt.digit_def, h1, h0]

/-- First five digits and approximations of $\alpha \in \mathbb{Z}_p$ from `α.appr 5`. -/
theorem linearRoot_digits5 {p : ℕ} [Fact p.Prime] (α : ℤ_[p]) (a₁ a₂ a₃ a₄ a₅ : ℕ)
    (h5 : α.appr 5 = a₅) (h1 : a₅ % p ^ 1 = a₁) (h2 : a₅ % p ^ 2 = a₂)
    (h3 : a₅ % p ^ 3 = a₃) (h4 : a₅ % p ^ 4 = a₄) :
    [α.digit 0, α.digit 1, α.digit 2, α.digit 3, α.digit 4] =
      [a₁, (a₂ - a₁) / p ^ 1, (a₃ - a₂) / p ^ 2, (a₄ - a₃) / p ^ 3, (a₅ - a₄) / p ^ 4] ∧
      [α.appr 0, α.appr 1, α.appr 2, α.appr 3, α.appr 4] = [0, a₁, a₂, a₃, a₄] := by
  have ha0 : α.appr 0 = 0 := by simp
  have ha1 : α.appr 1 = a₁ := (linearRoot_appr_lt_le α h5 (by decide)).trans h1
  have ha2 : α.appr 2 = a₂ := (linearRoot_appr_lt_le α h5 (by decide)).trans h2
  have ha3 : α.appr 3 = a₃ := (linearRoot_appr_lt_le α h5 (by decide)).trans h3
  have ha4 : α.appr 4 = a₄ := (linearRoot_appr_lt_le α h5 (by decide)).trans h4
  simp [ha0, ha1, ha2, ha3, ha4, linearRoot_digit_of_appr α ha0 ha1,
    linearRoot_digit_of_appr α ha1 ha2, linearRoot_digit_of_appr α ha2 ha3,
    linearRoot_digit_of_appr α ha3 ha4, linearRoot_digit_of_appr α ha4 h5]

/-- Base-$3$ digit expansion and root membership for $f(n) = 2n - 5$: $5/2 \in \mathbb{Z}_3$ has
initial digits $[1, 2, 1, 1, 1]$. -/
theorem example_3_2_digits :
    let hmem : ‖(-((-5 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) : ℚ_[3])‖ ≤ 1 :=
      (norm_neg_div_le_one_iff_not_dvd (p := 3) (a := 2) (b := -5)
        (by decide) (by decide)).mpr (by decide)
    let α := linearRootPadicInt 3 2 (-5) hmem
    [α.digit 0, α.digit 1, α.digit 2, α.digit 3, α.digit 4] = [1, 2, 1, 1, 1] ∧
      [α.appr 0, α.appr 1, α.appr 2, α.appr 3, α.appr 4] = [0, 1, 7, 16, 43] := by
  intro hmem α
  have h := linearRoot_digits5 α 1 7 16 43 124
    (linearRoot_appr_eq_of_dvd (by decide) (by decide) hmem (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
  norm_num only at h; exact h

/-- Concrete $3$-adic valuation tree of $f(n) = 2n - 5$ at levels $0$ through $5$, including the
terminating nodes and exact valuations $0, 1, 2, 3, 4$. -/
theorem example_3_2_tree :
    let S := linearSeq 2 (-5)
    nonTerminatingTreeNodes S 3 0 = {0} ∧
    (terminatingTreeNodes S 3 1 = {0, 2} ∧ nonTerminatingTreeNodes S 3 1 = {1} ∧
      IsTerminatingWithVal S 3 1 0 0 ∧ IsTerminatingWithVal S 3 1 2 0) ∧
    (terminatingTreeNodes S 3 2 = {1, 4} ∧ nonTerminatingTreeNodes S 3 2 = {7} ∧
      IsTerminatingWithVal S 3 2 1 1 ∧ IsTerminatingWithVal S 3 2 4 1) ∧
    (terminatingTreeNodes S 3 3 = {7, 25} ∧ nonTerminatingTreeNodes S 3 3 = {16} ∧
      IsTerminatingWithVal S 3 3 7 2 ∧ IsTerminatingWithVal S 3 3 25 2) ∧
    (terminatingTreeNodes S 3 4 = {16, 70} ∧ nonTerminatingTreeNodes S 3 4 = {43} ∧
      IsTerminatingWithVal S 3 4 16 3 ∧ IsTerminatingWithVal S 3 4 70 3) ∧
    (terminatingTreeNodes S 3 5 = {43, 205} ∧ nonTerminatingTreeNodes S 3 5 = {124} ∧
      IsTerminatingWithVal S 3 5 43 4 ∧ IsTerminatingWithVal S 3 5 205 4) := by
  intro S; have hmem : ‖(-((-5 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) : ℚ_[3])‖ ≤ 1 :=
    (norm_neg_div_le_one_iff_not_dvd (p := 3) (a := 2) (b := -5) (by decide) (by decide)).mpr
      (by decide)
  have ⟨hd, ha⟩ := example_3_2_digits; simp only [List.cons.injEq, and_true] at hd ha
  have lvl := fun {k u d} (j₁ j₂ : ℕ) hu hd' hj₁ hj₂ h1 h2 h12 ↦ by
    simpa using linear_level_p3 (a := 2) (b := -5) (by decide) (by decide) hmem one_ne_zero
      (k := k) (u := u) (d := d) (j₁ := j₁) (j₂ := j₂) hu hd' hj₁ hj₂ h1 h2 h12
  have hl1 := lvl 0 2 ha.1 hd.1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl2 := lvl 0 1 ha.2.1 hd.2.1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl3 := lvl 0 2 ha.2.2.1 hd.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl4 := lvl 0 2 ha.2.2.2.1 hd.2.2.2.1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl5 := lvl 0 2 ha.2.2.2.2 hd.2.2.2.2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at hl1 hl2 hl3 hl4 hl5
  exact ⟨by rw [nonTerminatingTreeNodes_linearSeq (by decide) (by decide) hmem 0, ha.1],
    hl1, hl2, hl3, hl4, hl5⟩

end LinearTrees

end Papers.arxiv_2308_11718
