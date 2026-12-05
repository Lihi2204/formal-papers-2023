module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, "Generating functions for the
   quotients of numerical semigroups", arXiv:2312.10889, https://arxiv.org/abs/2312.10889, DOI:
   https://doi.org/10.1017/S0004972724000054. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.NumberTheory.NumericalSemigroup.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quotients of Numerical Semigroups, Sylvester Denumerants, and Representation Generating Functions

This module formalizes the foundational definitions and Section 1–2.1 generating-function
identities from Feihu Liu, *Generating functions for the quotients of numerical semigroups*
(`arXiv:2312.10889`, Section 1 and Remark 2.2):

- The quotient `quotientBy S p = {n ∈ ℕ | p * n ∈ S}` of an additive submonoid `S : AddSubmonoid ℕ`
  by a positive integer `p`, together with preservation of `AddSubmonoid.IsNumericalSemigroup`,
  the inclusion `S ≤ quotientBy S p`, the characterization `quotientBy S p = ⊤ ↔ p ∈ S`, and the
  introductory example `⟨5, 6⟩ / 3 = ⟨2, 5⟩`.
- The Sylvester denumerant `denumerant a a₀` counting representations
  `∑ i, x i * a i = a₀` with `x i ∈ ℕ`, its positivity criterion for membership in
  `AddSubmonoid.closure (Set.range a)`, and its ordinary generating function identity.
- The representation generating function `rgf p a = ∑' n, d(p * n; a) X^n` in `ℚ⟦X⟧`, the
  generating-function criterion for extracting generators of `quotientBy ⟨A⟩ p`, the `p = 2`
  two-generator formula `⟨a₁, a₂⟩ / 2 = ⟨a₁, a₂, (a₁ + a₂) / 2⟩`, and the Frobenius-number
  characterization in terms of `rgf p a`.

## Main declarations

- `Papers.arxiv_2312_10889.quotientBy`: quotient `{n ∈ ℕ | p * n ∈ S}` of `S : AddSubmonoid ℕ`.
- `Papers.arxiv_2312_10889.isNumericalSemigroup_quotientBy`: closure of numerical semigroups
  under quotienting by `p > 0`.
- `Papers.arxiv_2312_10889.quotientBy_eq_top_iff`: `quotientBy S p = ⊤ ↔ p ∈ S` for `0 < p`.
- `Papers.arxiv_2312_10889.denumerant`: Sylvester denumerant `d(a₀; a₁, ..., aₖ)`.
- `Papers.arxiv_2312_10889.rgf`: representation generating function `RGF_p(x)` in `ℚ⟦X⟧`.
- `Papers.arxiv_2312_10889.quotientBy_eq_closure_of_rgf_mul`: rational-function generator
  extraction criterion from `RGF_p(x)`.
- `Papers.arxiv_2312_10889.rgf_two_pair_odd` and
  `Papers.arxiv_2312_10889.quotientBy_closure_pair_two_of_odd`: Section 1 `p = 2` formula.
- `Papers.arxiv_2312_10889.frobeniusNumber_quotientBy_iff_rgf`: Remark 2.2 characterization of
  the Frobenius number of `⟨A⟩ / p` via vanishing coefficients of `RGF_p(x)`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2312.10889`):
- Section 1 (`lines 122–150`): `denumerant`, `quotientBy`, `isNumericalSemigroup_quotientBy`,
  `le_quotientBy`, `quotientBy_eq_top_iff`, `quotientBy_closure_five_six_three`, `rgf`,
  `rgf_two_pair_odd`, `quotientBy_closure_pair_two_of_odd`.
- Section 2.1 (`Remark 2.2`, `lines 256–260`): `frobeniusNumber_quotientBy_iff_rgf`,
  `numericalFrobenius_quotientBy_eq_natCast_iff_rgf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10889

open scoped PowerSeries

/-! ### Quotients of Numerical Semigroups -/

/-- The quotient `S / p = {n ∈ ℕ | p * n ∈ S}` of an additive submonoid `S : AddSubmonoid ℕ`
by a natural number `p`. -/
def quotientBy (S : AddSubmonoid ℕ) (p : ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | p * n ∈ S}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simpa [mul_add] using S.add_mem ha hb

@[simp]
theorem mem_quotientBy {S : AddSubmonoid ℕ} {p n : ℕ} :
    n ∈ quotientBy S p ↔ p * n ∈ S :=
  Iff.rfl

@[simp]
theorem quotientBy_one (S : AddSubmonoid ℕ) : quotientBy S 1 = S := by
  ext n
  simp

/-- Every numerical semigroup `S` is contained in `S / p` for any `p : ℕ`. -/
theorem le_quotientBy (S : AddSubmonoid ℕ) (p : ℕ) : S ≤ quotientBy S p := by
  intro n hn
  rw [mem_quotientBy]
  simpa [nsmul_eq_mul, mul_comm] using S.nsmul_mem hn p

/-- If `S` is a numerical semigroup, then `S / p` is a numerical semigroup for every `p : ℕ`. -/
theorem isNumericalSemigroup_quotientBy {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (p : ℕ) : (quotientBy S p).IsNumericalSemigroup := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have htop : quotientBy S 0 = ⊤ := by
      ext n
      simp
    rw [htop]
    exact AddSubmonoid.isNumericalSemigroup_top
  · rw [AddSubmonoid.isNumericalSemigroup_iff_exists_bound] at hS ⊢
    obtain ⟨c, hc⟩ := hS
    refine ⟨c, fun n hn ↦ ?_⟩
    rw [mem_quotientBy]
    apply hc
    have hmul : 1 * c ≤ p * n := Nat.mul_le_mul hp hn
    linarith

/-- The quotient `S / p` equals `ℕ` (`⊤`) if and only if `p ∈ S`. -/
theorem quotientBy_eq_top_iff (S : AddSubmonoid ℕ) (p : ℕ) :
    quotientBy S p = ⊤ ↔ p ∈ S := by
  constructor
  · intro htop
    have h1 : (1 : ℕ) ∈ quotientBy S p := by simp [htop]
    simpa using h1
  · intro hpS
    ext n
    simp only [mem_quotientBy, AddSubmonoid.mem_top, iff_true]
    rw [mul_comm]
    simpa [nsmul_eq_mul] using S.nsmul_mem hpS n

/-- Introductory example: `⟨5, 6⟩ / 3 = ⟨2, 5⟩`. -/
theorem quotientBy_closure_five_six_three :
    quotientBy (AddSubmonoid.closure ({5, 6} : Set ℕ)) 3 =
      AddSubmonoid.closure ({2, 5} : Set ℕ) := by
  apply le_antisymm
  · intro n hn
    rw [mem_quotientBy, AddSubmonoid.mem_closure_pair] at hn
    rcases hn with ⟨x, y, hxy⟩
    rw [AddSubmonoid.mem_closure_pair]
    simp only [smul_eq_mul] at hxy ⊢
    have hx3 : 3 ∣ x := by omega
    obtain ⟨q, rfl⟩ := hx3
    refine ⟨y, q, by omega⟩
  · refine AddSubmonoid.closure_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · change 3 * 2 ∈ AddSubmonoid.closure ({5, 6} : Set ℕ)
      rw [AddSubmonoid.mem_closure_pair]
      exact ⟨0, 1, by simp⟩
    · change 3 * 5 ∈ AddSubmonoid.closure ({5, 6} : Set ℕ)
      rw [AddSubmonoid.mem_closure_pair]
      exact ⟨3, 0, by simp⟩

/-! ### Sylvester Denumerant and Representation Generating Function -/

/-- The Sylvester denumerant `d(a₀; a₁, ..., aₖ)` counting tuples `x : Fin k → ℕ`
with `∑ i, x i * a i = a₀`. -/
def denumerant {k : ℕ} (a : Fin k → ℕ) (a₀ : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin k ↦ Finset.range (a₀ + 1)).filter
    fun x : Fin k → ℕ ↦ ∑ i : Fin k, x i * a i = a₀).card

/-- Definitional unfolding of `denumerant`. -/
theorem denumerant_def {k : ℕ} (a : Fin k → ℕ) (a₀ : ℕ) :
    denumerant a a₀ =
      ((Fintype.piFinset fun _ : Fin k ↦ Finset.range (a₀ + 1)).filter
        fun x : Fin k → ℕ ↦ ∑ i : Fin k, x i * a i = a₀).card :=
  rfl

/-- When every generator `a i` is positive, `denumerant a a₀` is the cardinality of the full
fiber `{x : Fin k → ℕ | ∑ i, x i * a i = a₀}`. -/
theorem denumerant_eq_ncard {k : ℕ} {a : Fin k → ℕ} (ha : ∀ i, 0 < a i) (a₀ : ℕ) :
    denumerant a a₀ = {x : Fin k → ℕ | ∑ i, x i * a i = a₀}.ncard := by
  classical
  have hset :
      ({x : Fin k → ℕ | ∑ i, x i * a i = a₀} : Set (Fin k → ℕ)) =
        (((Fintype.piFinset fun _ : Fin k ↦ Finset.range (a₀ + 1)).filter
          fun x : Fin k → ℕ ↦ ∑ i : Fin k, x i * a i = a₀) : Set (Fin k → ℕ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range]
    refine ⟨fun hsum ↦ ⟨fun i ↦ ?_, hsum⟩, fun h ↦ h.2⟩
    have hle : x i * a i ≤ ∑ j : Fin k, x j * a j :=
      Finset.single_le_sum (f := fun j ↦ x j * a j) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hai : 1 ≤ a i := ha i
    nlinarith
  rw [denumerant_def, hset, Set.ncard_coe_finset]

/-- When every generator `a i` is positive, `0 < denumerant a a₀` if and only if
`a₀ ∈ AddSubmonoid.closure (Set.range a)`. -/
theorem denumerant_pos_iff_mem_closure {k : ℕ} {a : Fin k → ℕ} (ha : ∀ i, 0 < a i) (a₀ : ℕ) :
    0 < denumerant a a₀ ↔ a₀ ∈ AddSubmonoid.closure (Set.range a) := by
  rw [denumerant_def, Finset.card_pos]
  constructor
  · rintro ⟨x, hx⟩
    simp only [Finset.mem_filter] at hx
    rw [← hx.2]
    refine sum_mem fun i _ ↦ ?_
    rw [← smul_eq_mul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) (x i)
  · intro hmem
    have hspan : a₀ ∈ Submodule.span ℕ (Set.range a) :=
      (Submodule.span_nat_eq_addSubmonoidClosure (Set.range a)).ge hmem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hspan
    obtain ⟨c, hc⟩ := hspan
    refine ⟨fun i ↦ c i, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp only [Fintype.mem_piFinset, Finset.mem_range]
      intro i
      have hle : c i * a i ≤ ∑ j : Fin k, c j * a j :=
        Finset.single_le_sum (f := fun j ↦ c j * a j) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hsum : ∑ j : Fin k, c j * a j = a₀ := by
        simpa [Finsupp.sum_fintype, smul_eq_mul] using hc
      have hai : 1 ≤ a i := ha i
      nlinarith
    · simpa [Finsupp.sum_fintype, smul_eq_mul] using hc

/-- The representation generating function `RGF_p(x) = ∑_{n ≥ 0} d(p * n; a) x^n` in `ℚ⟦X⟧`. -/
noncomputable def rgf (p : ℕ) {k : ℕ} (a : Fin k → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (denumerant a (p * n) : ℚ)

@[simp]
theorem coeff_rgf (p : ℕ) {k : ℕ} (a : Fin k → ℕ) (n : ℕ) :
    PowerSeries.coeff n (rgf p a) = (denumerant a (p * n) : ℚ) :=
  PowerSeries.coeff_mk n _

/-- For positive generators `a`, the `n`-th coefficient of `rgf p a` is nonzero if and only if
`n ∈ quotientBy (AddSubmonoid.closure (Set.range a)) p`. -/
theorem coeff_rgf_ne_zero_iff_mem_quotientBy {p : ℕ} {k : ℕ} {a : Fin k → ℕ}
    (ha : ∀ i, 0 < a i) (n : ℕ) :
    PowerSeries.coeff n (rgf p a) ≠ 0 ↔
      n ∈ quotientBy (AddSubmonoid.closure (Set.range a)) p := by
  rw [coeff_rgf, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero,
    denumerant_pos_iff_mem_closure ha, mem_quotientBy]

/-- Helper for a single factor `(1 - X^m) * ∑' j, X^(j * m) = 1` in `ℚ⟦X⟧`. -/
private lemma one_sub_X_pow_mul_geom (m : ℕ) (hm : 0 < m) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) *
      PowerSeries.mk (fun n ↦ if m ∣ n then (1 : ℚ) else 0) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hlt : n < m
  · have hcoeff : PowerSeries.coeff n
        ((PowerSeries.X : PowerSeries ℚ) ^ m *
          PowerSeries.mk (fun j ↦ if m ∣ j then (1 : ℚ) else 0)) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp [hlt]
    rw [hcoeff, sub_zero]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hndvd : ¬ m ∣ n := fun h ↦ by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h
        omega
      simp [hn0, hndvd]
  · push Not at hlt
    rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
    have hne0 : n ≠ 0 := by omega
    simp only [hlt, ↓reduceIte, hne0]
    have hdvd_iff : m ∣ n ↔ m ∣ n - m := ⟨fun h ↦ Nat.dvd_sub h (dvd_refl m),
      fun h ↦ by
        obtain ⟨q, hq⟩ := h
        exact ⟨q + 1, by rw [Nat.mul_add, mul_one, ← hq, Nat.sub_add_cancel hlt]⟩⟩
    by_cases hd : m ∣ n
    · simp [hd, hdvd_iff.mp hd]
    · have hd' : ¬ m ∣ n - m := fun h ↦ hd (hdvd_iff.mpr h)
      simp [hd, hd']

/-- Generating function of the Sylvester denumerant:
`(∏ i, (1 - X^{a i})) * RGF_1(x) = 1` in `ℚ⟦X⟧` when every `a i > 0`. -/
theorem prod_one_sub_X_pow_mul_rgf_one {k : ℕ} {a : Fin k → ℕ} (ha : ∀ i, 0 < a i) :
    (∏ i : Fin k, (1 - (PowerSeries.X : PowerSeries ℚ) ^ a i)) * rgf 1 a = 1 := by
  induction k with
  | zero =>
    ext n
    cases n <;> simp [denumerant]
  | succ k ih =>
    let a' : Fin k → ℕ := fun i ↦ a i.castSucc
    have ha' : ∀ i, 0 < a' i := fun i ↦ ha i.castSucc
    have hsplit :
        (∏ i : Fin (k + 1), (1 - (PowerSeries.X : PowerSeries ℚ) ^ a i)) =
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ a (Fin.last k)) *
            (∏ i : Fin k, (1 - (PowerSeries.X : PowerSeries ℚ) ^ a' i)) := by
      rw [Fin.prod_univ_castSucc, mul_comm]
    have hconv :
        rgf 1 a =
          PowerSeries.mk (fun n ↦ if a (Fin.last k) ∣ n then (1 : ℚ) else 0) * rgf 1 a' := by
      ext n
      rw [coeff_rgf, one_mul, PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk, coeff_rgf, one_mul]
      have hcast_sum :
          (∑ p ∈ Finset.antidiagonal n,
              (if a (Fin.last k) ∣ p.1 then (1 : ℚ) else 0) *
                (denumerant a' p.2 : ℚ)) =
            ((∑ p ∈ Finset.antidiagonal n,
              (if a (Fin.last k) ∣ p.1 then 1 else 0) * denumerant a' p.2 : ℕ) : ℚ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp
      rw [hcast_sum]
      congr 1
      classical
      let S := (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (n + 1)).filter
        fun x : Fin (k + 1) → ℕ ↦ ∑ i : Fin (k + 1), x i * a i = n
      have hcard_split :
          S.card = ∑ p ∈ Finset.antidiagonal n,
            (S.filter fun x : Fin (k + 1) → ℕ ↦ x (Fin.last k) * a (Fin.last k) = p.1).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_filter]
          constructor
          · intro hx
            refine ⟨⟨x (Fin.last k) * a (Fin.last k), ∑ i : Fin k, x i.castSucc * a' i⟩,
              ?_, hx, rfl⟩
            have hsum := (Finset.mem_filter.mp hx).2
            rw [Fin.sum_univ_castSucc] at hsum
            dsimp only [a']
            omega
          · rintro ⟨_, _, hx, _⟩
            exact hx
        · intro p hp1 q hq1 hpq
          simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hp1 hq1
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter] at hx1 hx2
          apply hpq
          ext
          · exact hx1.2.symm.trans hx2.2
          · omega
      rw [denumerant_def, hcard_split]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hdvd : a (Fin.last k) ∣ p.1
      · simp only [hdvd, ↓reduceIte, one_mul, denumerant_def]
        obtain ⟨q, hq⟩ := hdvd
        have hlast_pos : 0 < a (Fin.last k) := ha (Fin.last k)
        refine Finset.card_bij (fun (x : Fin (k + 1) → ℕ) _ (i : Fin k) ↦ x i.castSucc)
          ?_ ?_ ?_
        · intro x hx
          simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hx ⊢
          have hsum := hx.1.2
          rw [Fin.sum_univ_castSucc] at hsum
          refine ⟨fun i ↦ ?_, by dsimp only [a']; omega⟩
          have hle : x i.castSucc * a' i ≤ ∑ j : Fin k, x j.castSucc * a' j :=
            Finset.single_le_sum (f := fun j ↦ x j.castSucc * a' j) (fun j _ ↦ Nat.zero_le _)
              (Finset.mem_univ i)
          have hai : 1 ≤ a' i := ha' i
          dsimp only [a'] at hle hai
          nlinarith
        · intro x hx y hy hxy
          simp only [S, Finset.mem_filter] at hx hy
          ext i
          refine Fin.lastCases ?_ (fun j ↦ congr_fun hxy j) i
          have h1 : x (Fin.last k) * a (Fin.last k) = q * a (Fin.last k) :=
            hx.2.trans (hq.trans (mul_comm _ _))
          have h2 : y (Fin.last k) * a (Fin.last k) = q * a (Fin.last k) :=
            hy.2.trans (hq.trans (mul_comm _ _))
          exact (Nat.mul_right_cancel hlast_pos h1).trans (Nat.mul_right_cancel hlast_pos h2).symm
        · intro y hy
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hy
          refine ⟨Fin.snoc y q, ?_, funext fun i ↦ by simp⟩
          simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.snoc_last]
          refine ⟨⟨fun i ↦ ?_, ?_⟩, (mul_comm _ _).trans hq.symm⟩
          · refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp only [Fin.snoc_last]
              nlinarith
            · simp only [Fin.snoc_castSucc]
              have := hy.1 j
              omega
          · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
            simp only [Fin.snoc_castSucc]
            dsimp only [a'] at hy
            nlinarith
      · simp only [hdvd, ↓reduceIte, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hxeq
        apply hdvd
        exact ⟨x (Fin.last k), by linarith⟩
    calc
      (∏ i : Fin (k + 1), (1 - (PowerSeries.X : PowerSeries ℚ) ^ a i)) * rgf 1 a
          = ((1 - (PowerSeries.X : PowerSeries ℚ) ^ a (Fin.last k)) *
              PowerSeries.mk (fun n ↦ if a (Fin.last k) ∣ n then (1 : ℚ) else 0)) *
            ((∏ i : Fin k, (1 - (PowerSeries.X : PowerSeries ℚ) ^ a' i)) * rgf 1 a') := by
              rw [hsplit, hconv]
              ring
      _ = 1 * 1 := by
            rw [one_sub_X_pow_mul_geom _ (ha (Fin.last k)), ih ha']
      _ = 1 := one_mul 1

/-- Generating-function generator-extraction criterion: if `B : Finset ℕ` consists of positive
elements of `quotientBy ⟨A⟩ p` and `(∏ b ∈ B, (1 - X^b)) * RGF_p(x) = N` where every nonzero
coefficient of `N : PowerSeries ℚ` has exponent in `AddSubmonoid.closure (B : Set ℕ)`, then
`quotientBy ⟨A⟩ p = AddSubmonoid.closure (B : Set ℕ)`. -/
theorem quotientBy_eq_closure_of_rgf_mul {p : ℕ} {k : ℕ} {a : Fin k → ℕ}
    (ha : ∀ i, 0 < a i) (B : Finset ℕ) (hB_pos : ∀ b ∈ B, 0 < b)
    (hB_sub : (B : Set ℕ) ⊆ (quotientBy (AddSubmonoid.closure (Set.range a)) p : Set ℕ))
    {N : PowerSeries ℚ}
    (hmul : (∏ b ∈ B, (1 - (PowerSeries.X : PowerSeries ℚ) ^ b)) * rgf p a = N)
    (hN : ∀ n : ℕ, PowerSeries.coeff n N ≠ 0 → n ∈ AddSubmonoid.closure (B : Set ℕ)) :
    quotientBy (AddSubmonoid.closure (Set.range a)) p = AddSubmonoid.closure (B : Set ℕ) := by
  apply le_antisymm
  · intro n hn
    rw [← coeff_rgf_ne_zero_iff_mem_quotientBy ha] at hn
    let e : Fin B.card ≃ B := B.equivFin.symm
    let b : Fin B.card → ℕ := fun i ↦ (e i).1
    have hb_pos : ∀ i, 0 < b i := fun i ↦ hB_pos _ (e i).2
    have hprod :
        (∏ i : Fin B.card, (1 - (PowerSeries.X : PowerSeries ℚ) ^ b i)) =
          ∏ x ∈ B, (1 - (PowerSeries.X : PowerSeries ℚ) ^ x) := by
      rw [← Finset.prod_coe_sort B]
      exact Fintype.prod_equiv e _ _ fun i ↦ rfl
    have hrgf_eq : rgf p a = rgf 1 b * N := by
      calc
        rgf p a = 1 * rgf p a := (one_mul _).symm
        _ = (rgf 1 b *
              ∏ i : Fin B.card, (1 - (PowerSeries.X : PowerSeries ℚ) ^ b i)) * rgf p a := by
              rw [mul_comm (rgf 1 b), prod_one_sub_X_pow_mul_rgf_one hb_pos]
        _ = rgf 1 b * ((∏ x ∈ B, (1 - (PowerSeries.X : PowerSeries ℚ) ^ x)) * rgf p a) := by
              rw [hprod, mul_assoc]
        _ = rgf 1 b * N := by rw [hmul]
    rw [hrgf_eq, PowerSeries.coeff_mul] at hn
    obtain ⟨uv, huv, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [Finset.mem_antidiagonal] at huv
    have h1 : PowerSeries.coeff uv.1 (rgf 1 b) ≠ 0 := left_ne_zero_of_mul hterm
    have h2 : PowerSeries.coeff uv.2 N ≠ 0 := right_ne_zero_of_mul hterm
    have hu : uv.1 ∈ AddSubmonoid.closure (B : Set ℕ) := by
      rw [coeff_rgf_ne_zero_iff_mem_quotientBy hb_pos, quotientBy_one] at h1
      refine AddSubmonoid.closure_mono ?_ h1
      rintro _ ⟨i, rfl⟩
      exact (e i).2
    have hv : uv.2 ∈ AddSubmonoid.closure (B : Set ℕ) := hN uv.2 h2
    rw [← huv]
    exact (AddSubmonoid.closure (B : Set ℕ)).add_mem hu hv
  · exact AddSubmonoid.closure_le.mpr hB_sub

/-! ### Introductory Two-Generator `p = 2` Formula and Frobenius Number Remark -/

/-- Section 1 identity for two odd generators `a₁, a₂`:
`(1 - X^(2 * a₁)) * (1 - X^(2 * a₂)) * RGF_2(x^2) = 1 + X^(a₁ + a₂)` in `ℚ⟦X⟧`. -/
theorem rgf_two_pair_odd {a₁ a₂ : ℕ} (ha₁_pos : 0 < a₁) (ha₂_pos : 0 < a₂)
    (ha₁ : Odd a₁) (ha₂ : Odd a₂) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a₁)) *
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a₂)) *
        PowerSeries.subst ((PowerSeries.X : PowerSeries ℚ) ^ 2) (rgf 2 ![a₁, a₂]) =
      1 + (PowerSeries.X : PowerSeries ℚ) ^ (a₁ + a₂) := by
  have h1 : (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a₁)) =
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ a₁) * (1 + (PowerSeries.X : PowerSeries ℚ) ^ a₁) := by
    rw [two_mul, pow_add]
    ring
  have h2 : (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a₂)) =
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ a₂) * (1 + (PowerSeries.X : PowerSeries ℚ) ^ a₂) := by
    rw [two_mul, pow_add]
    ring
  have hsubst :
      PowerSeries.subst ((PowerSeries.X : PowerSeries ℚ) ^ 2) (rgf 2 ![a₁, a₂]) =
        PowerSeries.mk fun n ↦ if Even n then (denumerant ![a₁, a₂] n : ℚ) else 0 := by
    ext n
    rw [PowerSeries.coeff_subst_X_pow (by decide), PowerSeries.coeff_mk, coeff_rgf,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases he : Even n
    · obtain ⟨m, rfl⟩ := he
      have hdvd : 2 ∣ m + m := ⟨m, (two_mul m).symm⟩
      have hdiv : (m + m) / 2 = m := by omega
      simp [hdvd, hdiv, two_mul]
    · have hndvd : ¬ 2 ∣ n := fun h ↦ he (even_iff_two_dvd.mpr h)
      simp [he, hndvd]
  have hrgf1 :
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ a₁) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ a₂) *
        rgf 1 ![a₁, a₂] = 1 := by
    have ha : ∀ i : Fin 2, 0 < (![a₁, a₂] : Fin 2 → ℕ) i := by
      intro i
      fin_cases i <;> assumption
    simpa [Fin.prod_univ_two] using prod_one_sub_X_pow_mul_rgf_one ha
  have hneg :
      (1 + (PowerSeries.X : PowerSeries ℚ) ^ a₁) * (1 + (PowerSeries.X : PowerSeries ℚ) ^ a₂) *
        PowerSeries.mk (fun n ↦ (-1 : ℚ) ^ n * (denumerant ![a₁, a₂] n : ℚ)) = 1 := by
    ext n
    have hcoeff := congrArg (PowerSeries.coeff n) hrgf1
    rw [PowerSeries.coeff_one] at hcoeff
    have hneg_sign : (-1 : ℚ) ^ n * PowerSeries.coeff n
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ a₁) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ a₂) * rgf 1 ![a₁, a₂]) =
        (-1 : ℚ) ^ n * (if n = 0 then 1 else 0) := by
      rw [hcoeff]
    have hright : (-1 : ℚ) ^ n * (if n = 0 then (1 : ℚ) else 0) = if n = 0 then 1 else 0 := by
      split_ifs with hn0 <;> simp [hn0]
    rw [PowerSeries.coeff_one, ← hright, ← hneg_sign]
    have hsign_prod :
        ∀ m : ℕ, (-1 : ℚ) ^ m *
          PowerSeries.coeff m ((1 - (PowerSeries.X : PowerSeries ℚ) ^ a₁) *
            (1 - (PowerSeries.X : PowerSeries ℚ) ^ a₂)) =
          PowerSeries.coeff m ((1 + (PowerSeries.X : PowerSeries ℚ) ^ a₁) *
            (1 + (PowerSeries.X : PowerSeries ℚ) ^ a₂)) := by
      intro m
      obtain ⟨k₁, hk₁⟩ := ha₁
      obtain ⟨k₂, hk₂⟩ := ha₂
      have hpow1 : (-1 : ℚ) ^ a₁ = -1 := by
        rw [hk₁, pow_add, pow_mul]
        norm_num
      have hpow2 : (-1 : ℚ) ^ a₂ = -1 := by
        rw [hk₂, pow_add, pow_mul]
        norm_num
      have hpow12 : (-1 : ℚ) ^ (a₁ + a₂) = 1 := by
        rw [pow_add, hpow1, hpow2]
        norm_num
      have hexp_sub :
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ a₁) *
            (1 - (PowerSeries.X : PowerSeries ℚ) ^ a₂) =
            1 - (PowerSeries.X : PowerSeries ℚ) ^ a₁ - (PowerSeries.X : PowerSeries ℚ) ^ a₂ +
              (PowerSeries.X : PowerSeries ℚ) ^ (a₁ + a₂) := by
        rw [pow_add]; ring
      have hexp_add :
          (1 + (PowerSeries.X : PowerSeries ℚ) ^ a₁) *
            (1 + (PowerSeries.X : PowerSeries ℚ) ^ a₂) =
            1 + (PowerSeries.X : PowerSeries ℚ) ^ a₁ + (PowerSeries.X : PowerSeries ℚ) ^ a₂ +
              (PowerSeries.X : PowerSeries ℚ) ^ (a₁ + a₂) := by
        rw [pow_add]; ring
      rw [hexp_sub, hexp_add]
      simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      split_ifs <;> simp_all
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    rw [← huv, pow_add, PowerSeries.coeff_mk, coeff_rgf, one_mul, mul_mul_mul_comm, hsign_prod]
  have havg :
      PowerSeries.subst ((PowerSeries.X : PowerSeries ℚ) ^ 2) (rgf 2 ![a₁, a₂]) =
        (1 / 2 : ℚ) • (rgf 1 ![a₁, a₂] +
          PowerSeries.mk (fun n ↦ (-1 : ℚ) ^ n * (denumerant ![a₁, a₂] n : ℚ))) := by
    ext n
    rw [hsubst, map_smul, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, coeff_rgf,
      one_mul, smul_eq_mul]
    rcases Nat.even_or_odd n with he | ho
    · have hpow : (-1 : ℚ) ^ n = 1 := he.neg_one_pow
      simp only [he, ↓reduceIte, hpow]
      ring
    · have hpow : (-1 : ℚ) ^ n = -1 := ho.neg_one_pow
      have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
      simp only [hne, ↓reduceIte, hpow]
      ring
  rw [havg, mul_smul_comm, mul_add]
  have hterm1 :
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a₁)) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a₂)) * rgf 1 ![a₁, a₂] =
        (1 + (PowerSeries.X : PowerSeries ℚ) ^ a₁) *
          (1 + (PowerSeries.X : PowerSeries ℚ) ^ a₂) := by
    calc
      (1 - PowerSeries.X ^ (2 * a₁)) * (1 - PowerSeries.X ^ (2 * a₂)) * rgf 1 ![a₁, a₂]
          = ((1 + PowerSeries.X ^ a₁) * (1 + PowerSeries.X ^ a₂)) *
            ((1 - PowerSeries.X ^ a₁) * (1 - PowerSeries.X ^ a₂) * rgf 1 ![a₁, a₂]) := by
              rw [h1, h2]; ring
      _ = (1 + PowerSeries.X ^ a₁) * (1 + PowerSeries.X ^ a₂) := by rw [hrgf1, mul_one]
  have hterm2 :
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a₁)) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a₂)) *
        PowerSeries.mk (fun n ↦ (-1 : ℚ) ^ n * (denumerant ![a₁, a₂] n : ℚ)) =
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ a₁) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ a₂) := by
    calc
      (1 - PowerSeries.X ^ (2 * a₁)) * (1 - PowerSeries.X ^ (2 * a₂)) *
          PowerSeries.mk (fun n ↦ (-1 : ℚ) ^ n * (denumerant ![a₁, a₂] n : ℚ))
          = ((1 - PowerSeries.X ^ a₁) * (1 - PowerSeries.X ^ a₂)) *
            ((1 + PowerSeries.X ^ a₁) * (1 + PowerSeries.X ^ a₂) *
              PowerSeries.mk (fun n ↦ (-1 : ℚ) ^ n * (denumerant ![a₁, a₂] n : ℚ))) := by
              rw [h1, h2]; ring
      _ = (1 - PowerSeries.X ^ a₁) * (1 - PowerSeries.X ^ a₂) := by rw [hneg, mul_one]
  rw [hterm1, hterm2]
  have hpoly :
      (1 + (PowerSeries.X : PowerSeries ℚ) ^ a₁) * (1 + (PowerSeries.X : PowerSeries ℚ) ^ a₂) +
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ a₁) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ a₂) =
        PowerSeries.C (2 : ℚ) * (1 + (PowerSeries.X : PowerSeries ℚ) ^ (a₁ + a₂)) := by
    rw [pow_add, map_ofNat]
    ring
  rw [hpoly]
  ext n
  rw [map_smul, smul_eq_mul, PowerSeries.coeff_C_mul]
  ring

/-- Introductory Rosales two-generator quotient formula: for odd positive integers
`a₁, a₂`, `⟨a₁, a₂⟩ / 2 = ⟨a₁, a₂, (a₁ + a₂) / 2⟩`. -/
theorem quotientBy_closure_pair_two_of_odd {a₁ a₂ : ℕ} (ha₁ : Odd a₁) (ha₂ : Odd a₂) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂} : Set ℕ)) 2 =
      AddSubmonoid.closure ({a₁, a₂, (a₁ + a₂) / 2} : Set ℕ) := by
  obtain ⟨k₁, rfl⟩ := ha₁
  obtain ⟨k₂, rfl⟩ := ha₂
  have hmid : (2 * k₁ + 1 + (2 * k₂ + 1)) / 2 = k₁ + k₂ + 1 := by omega
  rw [hmid]
  apply le_antisymm
  · intro n hn
    rw [mem_quotientBy, AddSubmonoid.mem_closure_pair] at hn
    rcases hn with ⟨x, y, hxy⟩
    simp only [smul_eq_mul] at hxy
    have hxy_lin : 2 * (x * k₁ + y * k₂) + (x + y) = 2 * n := by linarith
    have hpar : Even (x + y) := by
      rw [even_iff_two_dvd]
      omega
    obtain ⟨m, hm⟩ := hpar
    by_cases hxy_le : x ≤ y
    · have hsub : y - x = 2 * (m - x) := by omega
      have hxm : x ≤ m := by omega
      have hn_eq : n = x * (k₁ + k₂ + 1) + (m - x) * (2 * k₂ + 1) := by
        calc
          n = x * k₁ + y * k₂ + m := by omega
          _ = x * k₁ + (x + 2 * (m - x)) * k₂ + m := by
                rw [← hsub, Nat.add_sub_of_le hxy_le]
          _ = x * (k₁ + k₂ + 1) + (m - x) * (2 * k₂ + 1) := by
                have : x + (m - x) = m := Nat.add_sub_of_le hxm
                linarith [show (x + 2 * (m - x)) * k₂ = x * k₂ + 2 * ((m - x) * k₂) by ring]
      rw [hn_eq]
      refine AddSubmonoid.add_mem _
        (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) x)
        (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) (m - x))
    · have hsub : x - y = 2 * (m - y) := by omega
      have hym : y ≤ m := by omega
      have hn_eq : n = y * (k₁ + k₂ + 1) + (m - y) * (2 * k₁ + 1) := by
        calc
          n = x * k₁ + y * k₂ + m := by omega
          _ = (y + 2 * (m - y)) * k₁ + y * k₂ + m := by
                rw [← hsub, Nat.add_sub_of_le (le_of_not_ge hxy_le)]
          _ = y * (k₁ + k₂ + 1) + (m - y) * (2 * k₁ + 1) := by
                have : y + (m - y) = m := Nat.add_sub_of_le hym
                linarith [show (y + 2 * (m - y)) * k₁ = y * k₁ + 2 * ((m - y) * k₁) by ring]
      rw [hn_eq]
      refine AddSubmonoid.add_mem _
        (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) y)
        (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) (m - y))
  · refine AddSubmonoid.closure_le.mpr ?_
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact le_quotientBy _ 2 (AddSubmonoid.subset_closure (by simp))
    · exact le_quotientBy _ 2 (AddSubmonoid.subset_closure (by simp))
    · change 2 * (k₁ + k₂ + 1) ∈ AddSubmonoid.closure ({2 * k₁ + 1, 2 * k₂ + 1} : Set ℕ)
      rw [AddSubmonoid.mem_closure_pair]
      exact ⟨1, 1, by simp only [one_smul]; omega⟩

/-! ### Frobenius Number Characterization via `RGF_p(x)` (Remark 2.2) -/

/-- Characterization of the Frobenius number of `⟨A⟩ / p` in terms of `RGF_p(x)`:
`m` is the Frobenius number of `⟨A⟩ / p` if and only if `[x^m] RGF_p(x) = 0` and
`[x^n] RGF_p(x) ≠ 0` for all `n > m`. -/
theorem frobeniusNumber_quotientBy_iff_rgf {p : ℕ} {k : ℕ} {a : Fin k → ℕ}
    (ha : ∀ i, 0 < a i) (m : ℕ) :
    FrobeniusNumber m (quotientBy (AddSubmonoid.closure (Set.range a)) p : Set ℕ) ↔
      PowerSeries.coeff m (rgf p a) = 0 ∧ ∀ n > m, PowerSeries.coeff n (rgf p a) ≠ 0 := by
  rw [frobeniusNumber_iff, AddSubmonoid.closure_eq]
  have hm : m ∉ quotientBy (AddSubmonoid.closure (Set.range a)) p ↔
      PowerSeries.coeff m (rgf p a) = 0 := by
    have h := coeff_rgf_ne_zero_iff_mem_quotientBy (p := p) ha m
    exact ⟨fun hm' ↦ by by_contra hne; exact hm' (h.mp hne), fun h0 hm' ↦ h.mpr hm' h0⟩
  simp only [hm, coeff_rgf_ne_zero_iff_mem_quotientBy ha]

/-- Integer-valued Frobenius number characterization of `⟨A⟩ / p` via `RGF_p(x)`. -/
theorem numericalFrobenius_quotientBy_eq_natCast_iff_rgf {p : ℕ} {k : ℕ} {a : Fin k → ℕ}
    (ha : ∀ i, 0 < a i) (m : ℕ) :
    (quotientBy (AddSubmonoid.closure (Set.range a)) p).numericalFrobenius = m ↔
      PowerSeries.coeff m (rgf p a) = 0 ∧ ∀ n > m, PowerSeries.coeff n (rgf p a) ≠ 0 := by
  rw [AddSubmonoid.numericalFrobenius_eq_natCast_iff]
  have hm : m ∉ quotientBy (AddSubmonoid.closure (Set.range a)) p ↔
      PowerSeries.coeff m (rgf p a) = 0 := by
    have h := coeff_rgf_ne_zero_iff_mem_quotientBy (p := p) ha m
    exact ⟨fun hm' ↦ by by_contra hne; exact hm' (h.mp hne), fun h0 hm' ↦ h.mpr hm' h0⟩
  simp only [hm, coeff_rgf_ne_zero_iff_mem_quotientBy ha]

end Papers.arxiv_2312_10889
