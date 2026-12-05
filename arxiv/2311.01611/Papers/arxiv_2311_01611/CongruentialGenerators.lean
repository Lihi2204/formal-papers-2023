module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Kumar, "Pseudorandomness of the
   Schr\"odinger map equation", arXiv:2311.01611 (v1), https://arxiv.org/abs/2311.01611.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2311_01611.GaussPhase

import PaperLib.NumberTheory.GaussSum.ModulusNorm
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Totient Optimality and Inversive Congruential Generators

This module formalizes Section 3 of Sandeep Kumar, *Pseudorandomness of the Schrödinger map
equation* (`arXiv:2311.01611v1`), under standard Lean axioms, building on
`Papers.«arxiv-2311.01611».GaussPhase`:

1. **Euler totient cardinality and optimality of the corner coprimality criterion**:
   `coprimeNumerators` and `IsMaximalCornerIndex` establish the sharp upper bound $\varphi(q)$ on
   the number of distinct phase exponentials $\exp(i\,\vartheta_{q,m}^\theta(p))$, exact
   attainability when `IsMaximalCornerIndex q m` holds (including `canonicalCornerIndex`), and
   strict drop below $\varphi(q)$ whenever $q > 2$ and `¬ IsMaximalCornerIndex q m`.
2. **Congruential pseudorandom number generators and 1D discrepancy**: `lcgSeq`, `lcgNormalized`,
   `icgSeq`, `eicgSeq`, `eicgNormalized`, and `compoundEicgNormalized` formalize LCG, ICG, EICG,
   full-period prime grid equidistribution, the quantitative discrepancy bound
   `abs_ncard_eicgNormalized_lt_sub_lt_inv` ($< 1 / q$ over $[0, 1]$), the three-regime EICG
   realizations of `modularPhi` (including omission vs. inclusion of $p = 0$), and the Chinese
   Remainder Theorem compound generator attaining $\varphi(\prod_i q_i)$ distinct values in
   $(0, 1)$.

## Main declarations

- `Papers.«arxiv-2311.01611».coprimeNumerators`, `Papers.«arxiv-2311.01611».IsMaximalCornerIndex`,
  `Papers.«arxiv-2311.01611».canonicalCornerIndex`,
  `Papers.«arxiv-2311.01611».card_image_exp_polygonPhaseTheta_eq_totient`,
  `Papers.«arxiv-2311.01611».card_image_exp_polygonPhaseTheta_lt_totient`: reduced numerators in
  $\{1, \dots, q\}$, sharp $\varphi(q)$ phase-value count under `IsMaximalCornerIndex`, and strict
  sub-maximality when coprimality fails for $q > 2$.
- `Papers.«arxiv-2311.01611».lcgSeq`, `Papers.«arxiv-2311.01611».lcgNormalized`,
  `Papers.«arxiv-2311.01611».icgSeq`, `Papers.«arxiv-2311.01611».eicgSeq`,
  `Papers.«arxiv-2311.01611».eicgNormalized`,
  `Papers.«arxiv-2311.01611».abs_ncard_eicgNormalized_lt_sub_lt_inv`: linear, inversive, and
  explicit inversive congruential generators, full-period equidistribution, and the $< 1 / q$
  one-dimensional uniformity discrepancy bound for prime moduli.
- `Papers.«arxiv-2311.01611».eicg_regime_odd_prime`,
  `Papers.«arxiv-2311.01611».eicg_regime_two_mul_odd_prime`,
  `Papers.«arxiv-2311.01611».eicg_regime_two_pow`,
  `Papers.«arxiv-2311.01611».compoundEicgNormalized`,
  `Papers.«arxiv-2311.01611».card_image_compoundEicgNormalized`,
  `Papers.«arxiv-2311.01611».card_image_compoundEicgNormalized_two`: three-regime EICG
  representations of `modularPhi` and compound CRT generators in $(0, 1)$.

## Source correspondence

`PseduorandomSME.tex` (`arXiv:2311.01611v1`), Section 3
(`\label{sec:Randomness}`, lines 371--412, `\label{eq:EICG}`, `\label{eq:z_eicgform}`):
- Lines 373--375: `coprimeNumerators`, `IsMaximalCornerIndex`, `canonicalCornerIndex`, and totient
  cardinality and optimality theorems.
- Lines 378--391 (`\label{eq:EICG}`): `lcgSeq`, `lcgNormalized`, `icgSeq`, `eicgSeq`,
  `eicgNormalized`, full-period grid permutation, and `abs_ncard_eicgNormalized_lt_sub_lt_inv`.
- Lines 402--412 (`\label{eq:z_eicgform}`): `eicg_regime_odd_prime`,
  `eicg_regime_two_mul_odd_prime`, `eicg_regime_two_pow`, and `compoundEicgNormalized`.

## Formalization notes

1. In Section 3 (EICG formula, `PseduorandomSME.tex` line 260, case $q = 2^\omega$), $x_p \equiv
\overline{2 p - 1}
   \pmod{q}$ corresponds to $a \equiv 2 \pmod{q}$, $b \equiv -1 \pmod{q}$ in
   $x_n \equiv \overline{a n + b} \pmod{q}$, rather than $a \equiv 1 \pmod{q}$ (witnessed at
   $q = 4, p = 1$ by `eicgSeq_four_one_neg_one_one_ne_modularPhi`).
-/

public section

namespace Papers.arxiv_2311_01611

open Complex Finset
open scoped Real Function

/-! ### Section 1: Totient Cardinality and Corner Coprimality Optimality -/

/-- Reduced numerator set $\{p \in \{1, \dots, q\} \mid \gcd(p, q) = 1\}$ for denominator
$q \in \mathbb{N}$. -/
def coprimeNumerators (q : ℕ) : Finset ℕ :=
  (Icc 1 q).filter (fun p ↦ Nat.Coprime p q)

/-- Defining formula for `coprimeNumerators`. -/
theorem coprimeNumerators_def (q : ℕ) :
    coprimeNumerators q = (Icc 1 q).filter (fun p ↦ Nat.Coprime p q) := by
  rfl

/-- Membership characterization for `coprimeNumerators`. -/
@[simp, grind =]
theorem mem_coprimeNumerators {q p : ℕ} :
    p ∈ coprimeNumerators q ↔ 1 ≤ p ∧ p ≤ q ∧ Nat.Coprime p q := by
  rw [coprimeNumerators_def]
  simp [and_assoc]

/-- For every positive integer $q > 0$, `coprimeNumerators q` has cardinality $\varphi(q)$. -/
theorem card_coprimeNumerators {q : ℕ} (hq : 0 < q) :
    (coprimeNumerators q).card = Nat.totient q := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with rfl | hq1
  · rw [coprimeNumerators_def]; decide
  · rw [coprimeNumerators_def, Nat.totient_eq_card_coprime]
    congr 1; ext p
    simp only [mem_filter, mem_Icc, mem_range, Nat.coprime_comm]
    refine ⟨fun ⟨⟨_, hpq⟩, hcop⟩ ↦ ⟨?_, hcop⟩, fun ⟨hlt, hcop⟩ ↦ ⟨⟨?_, hlt.le⟩, hcop⟩⟩
    · exact lt_of_le_of_ne hpq fun h ↦ hq1.ne' (by subst h; simpa using hcop)
    · exact Nat.pos_of_ne_zero fun h ↦ hq1.ne' (by subst h; simpa using hcop)

/-- Corner-index coprimality predicate governing when the polygonal phase map attains all
$\varphi(q)$ distinct values: $\gcd(q / 2, |m|) = 1$ for $q \equiv 2 \pmod{4}$ and
$\gcd(q, |2 m + 1|) = 1$ otherwise. -/
def IsMaximalCornerIndex (q : ℕ) (m : ℤ) : Prop :=
  if q % 4 = 2 then Nat.Coprime (q / 2) m.natAbs else Nat.Coprime q (2 * m + 1).natAbs

/-- Defining formula for `IsMaximalCornerIndex`. -/
theorem isMaximalCornerIndex_def (q : ℕ) (m : ℤ) :
    IsMaximalCornerIndex q m ↔
      (if q % 4 = 2 then Nat.Coprime (q / 2) m.natAbs else Nat.Coprime q (2 * m + 1).natAbs) := by
  rfl

/-- Canonical corner choice $m = 1$ when $q \equiv 2 \pmod{4}$ and $m = 0$ otherwise. -/
def canonicalCornerIndex (q : ℕ) : ℤ :=
  if q % 4 = 2 then 1 else 0

/-- Defining formula for `canonicalCornerIndex`. -/
theorem canonicalCornerIndex_def (q : ℕ) :
    canonicalCornerIndex q = if q % 4 = 2 then 1 else 0 := by
  rfl

/-- The canonical corner index satisfies `IsMaximalCornerIndex` for every modulus $q \in
\mathbb{N}$. -/
theorem isMaximalCornerIndex_canonical (q : ℕ) :
    IsMaximalCornerIndex q (canonicalCornerIndex q) := by
  rw [isMaximalCornerIndex_def, canonicalCornerIndex_def]
  split_ifs <;> simp

private lemma isUnit_intCast_coprime {n : ℕ} {a : ℤ} (ha : Nat.Coprime a.natAbs n) :
    IsUnit (a : ZMod n) := by
  have habs : IsUnit (a.natAbs : ZMod n) := (ZMod.isUnit_iff_coprime a.natAbs n).mpr ha
  rcases Int.natAbs_eq a with h | h <;> rw [h]
  · simpa using habs
  · simpa using habs.neg

private lemma zmod_mul_inv_val_eq_one {n : ℕ} [NeZero n] {a : ℤ}
    (ha : Nat.Coprime a.natAbs n) :
    (a : ZMod n) * (((a : ZMod n)⁻¹).val : ZMod n) = 1 := by
  rw [ZMod.natCast_zmod_val]
  exact ZMod.mul_inv_of_unit (a : ZMod n) (isUnit_intCast_coprime ha)

private lemma isUnit_of_mul_right {R : Type*} [CommRing R] {a b : R} (h : a * b = 1) :
    IsUnit b :=
  isUnit_iff_exists_inv.mpr ⟨a, mul_comm b a ▸ h⟩

private lemma modAddExp_inj_zmod {N : ℕ} [NeZero N] {x y : ℤ}
    (h : GaussSum.modAddExp (N : ℤ) x = GaussSum.modAddExp (N : ℤ) y) :
    (x : ZMod N) = (y : ZMod N) := by
  rw [GaussSum.modAddExp_natCast_eq_stdAddChar, GaussSum.modAddExp_natCast_eq_stdAddChar] at h
  have hsub : ZMod.stdAddChar ((x : ZMod N) - (y : ZMod N)) = 1 := by
    have hnorm : ‖(ZMod.stdAddChar (y : ZMod N) : ℂ)‖ = 1 := AddChar.norm_apply _ _
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, h,
      mul_inv_cancel₀ (norm_ne_zero_iff.mp (hnorm.symm ▸ one_ne_zero))]
  by_contra hne
  have hne0 : (x : ZMod N) - (y : ZMod N) ≠ 0 := sub_ne_zero.mpr hne
  have hprim := AddChar.sum_mulShift ((x : ZMod N) - (y : ZMod N)) (ZMod.isPrimitive_stdAddChar N)
  have hterm : ∀ z : ZMod N, ZMod.stdAddChar (z * ((x : ZMod N) - (y : ZMod N))) = 1 := fun z ↦ by
    rw [← z.natCast_zmod_val, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, hsub, one_pow]
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne0, Nat.cast_zero] at hprim
  simp [hterm, ZMod.card, NeZero.ne N] at hprim

private def phaseModulus (q : ℕ) : ℕ :=
  if q % 4 = 2 then q / 2 else q

private def phaseMultiplier (q : ℕ) (m : ℤ) : ℤ :=
  if q % 4 = 2 then m else 2 * m + 1

private noncomputable def phaseTorsionShift (q : ℕ) (θ₀ : ℝ) : ℝ :=
  if q % 2 = 1 then θ₀ / (q : ℝ)
  else if q % 4 = 2 then θ₀ / ((q / 2 : ℕ) : ℝ)
  else 2 * θ₀ / (q : ℝ)

private lemma exp_polygonPhaseTheta_eq_modAddExp (q : ℕ) (m : ℤ) (θ₀ : ℝ) (p : ℤ) :
    Complex.exp ((polygonPhaseTheta q m θ₀ p : ℂ) * I) =
      Complex.exp ((phaseTorsionShift q θ₀ : ℂ) * I) *
        GaussSum.modAddExp (phaseModulus q : ℤ)
          ((modularPhi q p : ℤ) * phaseMultiplier q m) := by
  have hexp (N : ℕ) (φ : ℕ) (c : ℤ) (s : ℝ)
      (h : polygonPhaseTheta q m θ₀ p = 2 * Real.pi * (φ : ℝ) * (c : ℝ) / (N : ℝ) + s) :
      Complex.exp ((polygonPhaseTheta q m θ₀ p : ℂ) * I) =
        Complex.exp ((s : ℂ) * I) * GaussSum.modAddExp (N : ℤ) ((φ : ℤ) * c) := by
    rw [h, GaussSum.modAddExp_def,
      show ((2 * Real.pi * (φ : ℝ) * (c : ℝ) / (N : ℝ) + s : ℝ) : ℂ) * I =
        (s : ℂ) * I + 2 * Real.pi * I * (((φ : ℤ) * c : ℤ) : ℂ) / ((N : ℤ) : ℂ) by
          push_cast; ring,
      Complex.exp_add]
  by_cases h1 : q % 2 = 1
  · have h2 : q % 4 ≠ 2 := by omega
    simpa only [phaseModulus, phaseMultiplier, phaseTorsionShift, h1, h2, ↓reduceIte] using
      hexp q (modularPhi q p) (2 * m + 1) (θ₀ / (q : ℝ)) (by
        rw [polygonPhaseTheta_of_odd (Nat.odd_iff.mpr h1)]; push_cast; ring)
  · by_cases h2 : q % 4 = 2
    · simpa only [phaseModulus, phaseMultiplier, phaseTorsionShift, h1, h2, ↓reduceIte] using
        hexp (q / 2) (modularPhi q p) m (θ₀ / ((q / 2 : ℕ) : ℝ)) (by
          rw [polygonPhaseTheta_of_mod_four_eq_two h2]; ring)
    · simpa only [phaseModulus, phaseMultiplier, phaseTorsionShift, h1, h2, ↓reduceIte] using
        hexp q (modularPhi q p) (2 * m + 1) (2 * θ₀ / (q : ℝ)) (by
          rw [polygonPhaseTheta_of_mod_four_eq_zero (by omega)]; push_cast; ring)

private lemma zmod_eq_of_phaseModulus_eq {q N : ℕ} (hpm : phaseModulus q = N) {a b : ℕ}
    (heq : (a : ZMod (phaseModulus q)) = (b : ZMod (phaseModulus q))) :
    (a : ZMod N) = (b : ZMod N) := by
  subst hpm; exact heq

private lemma injOn_modularPhi_zmod {q : ℕ} (hq : 0 < q) :
    Set.InjOn (fun p : ℕ ↦ (modularPhi q (p : ℤ) : ZMod (phaseModulus q)))
      (coprimeNumerators q) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with rfl | hq1
  · intro p₁ hp₁ p₂ hp₂ _; rw [mem_coe, mem_coprimeNumerators] at hp₁ hp₂; omega
  intro p₁ hp₁ p₂ hp₂ heq
  rw [mem_coe, mem_coprimeNumerators] at hp₁ hp₂
  have hp₁_lt : p₁ < q := lt_of_le_of_ne hp₁.2.1 fun h ↦ hq1.ne' (by subst h; simpa using hp₁.2.2)
  have hp₂_lt : p₂ < q := lt_of_le_of_ne hp₂.2.1 fun h ↦ hq1.ne' (by subst h; simpa using hp₂.2.2)
  have hc₁ : Nat.Coprime ((p₁ : ℤ)).natAbs q := by simpa using hp₁.2.2
  have hc₂ : Nat.Coprime ((p₂ : ℤ)).natAbs q := by simpa using hp₂.2.2
  by_cases h1 : q % 2 = 1
  · have hodd : Odd q := Nat.odd_iff.mpr h1
    have : NeZero q := ⟨hq.ne'⟩
    have heq' := zmod_eq_of_phaseModulus_eq
      (show phaseModulus q = q by dsimp only [phaseModulus]; split_ifs <;> omega) heq
    have hm1 := mul_modularPhi_of_odd hodd hc₁
    have hm2 := mul_modularPhi_of_odd hodd hc₂
    rw [heq'] at hm1
    have h4eq : ((4 * (p₁ : ℤ) : ℤ) : ZMod q) = ((4 * (p₂ : ℤ) : ℤ) : ZMod q) :=
      (isUnit_of_mul_right hm2).mul_right_cancel (hm1.trans hm2.symm)
    have h4unit : IsUnit (4 : ZMod q) := by
      have : ((4 : ℤ) : ZMod q) = 4 := by norm_num
      rw [← this]
      exact isUnit_intCast_coprime ((Nat.coprime_two_left.mpr hodd).pow_left 2)
    have hpeq : (p₁ : ZMod q) = (p₂ : ZMod q) :=
      h4unit.mul_left_cancel (by simpa [mul_assoc] using h4eq)
    simpa [ZMod.val_natCast_of_lt hp₁_lt, ZMod.val_natCast_of_lt hp₂_lt] using
      congrArg ZMod.val hpeq
  · by_cases h2 : q % 4 = 2
    · let q' : ℕ := q / 2
      have hq_eq : 2 * q' = q := by dsimp only [q']; omega
      have hq'_pos : 0 < q' := by dsimp only [q']; omega
      have : NeZero q' := ⟨hq'_pos.ne'⟩
      have heq' := zmod_eq_of_phaseModulus_eq
        (show phaseModulus q = q' by
          dsimp only [phaseModulus, q']; exact ite_eq_left_iff.mpr fun h ↦ absurd h2 h) heq
      have hm1 := mul_modularPhi_of_mod_four_eq_two h2 hc₁
      have hm2 := mul_modularPhi_of_mod_four_eq_two h2 hc₂
      rw [show (q / 2) = q' from rfl] at hm1 hm2
      rw [heq'] at hm1
      have hpeq_q' : ((p₁ : ℤ) : ZMod q') = ((p₂ : ℤ) : ZMod q') :=
        (isUnit_of_mul_right hm2).mul_right_cancel (hm1.trans hm2.symm)
      have hdvd_q' : (q' : ℤ) ∣ ((p₁ : ℤ) - (p₂ : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hpeq_q', sub_self]
      obtain ⟨k₁, hk₁⟩ : Odd p₁ :=
        Nat.coprime_two_right.mp (hp₁.2.2.coprime_dvd_right ⟨q', hq_eq.symm⟩)
      obtain ⟨k₂, hk₂⟩ : Odd p₂ :=
        Nat.coprime_two_right.mp (hp₂.2.2.coprime_dvd_right ⟨q', hq_eq.symm⟩)
      have hdvd_2 : (2 : ℤ) ∣ ((p₁ : ℤ) - (p₂ : ℤ)) :=
        ⟨(k₁ : ℤ) - (k₂ : ℤ), by rw [hk₁, hk₂]; push_cast; ring⟩
      have hcop_2q' : IsCoprime (2 : ℤ) (q' : ℤ) :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by dsimp only [q']; omega))).isCoprime
      obtain ⟨k, hk⟩ : (q : ℤ) ∣ ((p₁ : ℤ) - (p₂ : ℤ)) := by
        rw [← hq_eq, Nat.cast_mul]; exact hcop_2q'.mul_dvd hdvd_2 hdvd_q'
      have hlt1 : (p₁ : ℤ) - (p₂ : ℤ) < (q : ℤ) := by omega
      have hlt2 : -(q : ℤ) < (p₁ : ℤ) - (p₂ : ℤ) := by omega
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk; omega
    · have h0 : q % 4 = 0 := by omega
      have : NeZero q := ⟨hq.ne'⟩
      have heq' := zmod_eq_of_phaseModulus_eq
        (show phaseModulus q = q by
          dsimp only [phaseModulus]; exact ite_eq_right_iff.mpr fun h ↦ absurd h h2) heq
      have hm1 := mul_modularPhi_of_mod_four_eq_zero hq h0 hc₁
      have hm2 := mul_modularPhi_of_mod_four_eq_zero hq h0 hc₂
      rw [heq'] at hm1
      have hpeq : (p₁ : ZMod q) = (p₂ : ZMod q) := by
        simpa using (isUnit_of_mul_right hm2).mul_right_cancel (hm1.trans hm2.symm)
      simpa [ZMod.val_natCast_of_lt hp₁_lt, ZMod.val_natCast_of_lt hp₂_lt] using
        congrArg ZMod.val hpeq

/-- Upper bound on the number of distinct phase exponentials $\exp(i\,\vartheta_{q,m}^\theta(p))$ as
$p$ varies over `coprimeNumerators q`: at most $\varphi(q)$ values for all $q > 0$, $m \in
\mathbb{Z}$, and $\theta_0 \in \mathbb{R}$. -/
theorem card_image_exp_polygonPhaseTheta_le_totient {q : ℕ} (hq : 0 < q) (m : ℤ) (θ₀ : ℝ) :
    ((coprimeNumerators q).image
      (fun p : ℕ ↦ Complex.exp ((polygonPhaseTheta q m θ₀ (p : ℤ) : ℂ) * I))).card ≤
      Nat.totient q := by
  exact card_image_le.trans_eq (card_coprimeNumerators hq)

/-- Under `IsMaximalCornerIndex q m`, the phase exponential map
$p \mapsto \exp(i\,\vartheta_{q,m}^\theta(p))$ is injective on `coprimeNumerators q`. -/
theorem injOn_exp_polygonPhaseTheta_of_isMaximalCornerIndex {q : ℕ} (hq : 0 < q) {m : ℤ}
    (hm : IsMaximalCornerIndex q m) (θ₀ : ℝ) :
    Set.InjOn (fun p : ℕ ↦ Complex.exp ((polygonPhaseTheta q m θ₀ (p : ℤ) : ℂ) * I))
      (coprimeNumerators q) := by
  have : NeZero (phaseModulus q) := ⟨by dsimp only [phaseModulus]; split_ifs <;> omega⟩
  have hcop : Nat.Coprime (phaseMultiplier q m).natAbs (phaseModulus q) := by
    rw [isMaximalCornerIndex_def] at hm
    dsimp only [phaseMultiplier, phaseModulus]
    split_ifs with h2 <;> [simp only [h2, ↓reduceIte] at hm; simp only [h2, ↓reduceIte] at hm] <;>
      exact hm.symm
  have hc_unit : IsUnit (phaseMultiplier q m : ZMod (phaseModulus q)) :=
    isUnit_intCast_coprime hcop
  intro p₁ hp₁ p₂ hp₂ heq
  dsimp only at heq
  rw [exp_polygonPhaseTheta_eq_modAddExp, exp_polygonPhaseTheta_eq_modAddExp] at heq
  have hchar := modAddExp_inj_zmod (N := phaseModulus q)
    (mul_left_cancel₀ (Complex.exp_ne_zero _) heq)
  have hphi : (modularPhi q (p₁ : ℤ) : ZMod (phaseModulus q)) =
      (modularPhi q (p₂ : ℤ) : ZMod (phaseModulus q)) :=
    hc_unit.mul_right_cancel (by simpa using hchar)
  exact injOn_modularPhi_zmod hq hp₁ hp₂ hphi

/-- Exact totient cardinality under `IsMaximalCornerIndex q m`: for $q > 0$ and any $\theta_0 \in
\mathbb{R}$, $\exp(i\,\vartheta_{q,m}^\theta(p))$ attains exactly $\varphi(q)$ distinct values over
`coprimeNumerators q`. -/
theorem card_image_exp_polygonPhaseTheta_eq_totient {q : ℕ} (hq : 0 < q) {m : ℤ}
    (hm : IsMaximalCornerIndex q m) (θ₀ : ℝ) :
    ((coprimeNumerators q).image
      (fun p : ℕ ↦ Complex.exp ((polygonPhaseTheta q m θ₀ (p : ℤ) : ℂ) * I))).card =
      Nat.totient q := by
  rw [card_image_of_injOn (injOn_exp_polygonPhaseTheta_of_isMaximalCornerIndex hq hm θ₀),
    card_coprimeNumerators hq]

/-- Optimality of `IsMaximalCornerIndex`: whenever $q > 2$ and `¬ IsMaximalCornerIndex q m`, the
number of distinct values of $\exp(i\,\vartheta_{q,m}^\theta(p))$ over `coprimeNumerators q` is
strictly smaller than $\varphi(q)$. -/
theorem card_image_exp_polygonPhaseTheta_lt_totient {q : ℕ} (hq : 2 < q) {m : ℤ}
    (hm : ¬ IsMaximalCornerIndex q m) (θ₀ : ℝ) :
    ((coprimeNumerators q).image
      (fun p : ℕ ↦ Complex.exp ((polygonPhaseTheta q m θ₀ (p : ℤ) : ℂ) * I))).card <
      Nat.totient q := by
  let N : ℕ := phaseModulus q
  let c : ℤ := phaseMultiplier q m
  have hN_gt1 : 1 < N := by dsimp only [N, phaseModulus]; split_ifs <;> omega
  have hngcd : Nat.gcd N c.natAbs ≠ 1 := by
    rw [isMaximalCornerIndex_def] at hm
    dsimp only [N, c, phaseModulus, phaseMultiplier]
    split_ifs with h2 <;> [simp only [h2, ↓reduceIte] at hm; simp only [h2, ↓reduceIte] at hm] <;>
      rwa [Nat.coprime_iff_gcd_eq_one] at hm
  let g : ℕ := Nat.gcd N c.natAbs
  have hg_odd : Odd g := by
    by_cases h2 : q % 4 = 2
    · have hN_odd : Odd N := by
        dsimp only [N, phaseModulus]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        exact Nat.odd_iff.mpr (by omega)
      exact hN_odd.of_dvd_nat (Nat.gcd_dvd_left N c.natAbs)
    · have hc_odd : Odd c.natAbs := by
        dsimp only [c, phaseMultiplier]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        exact Int.natAbs_odd.mpr ⟨m, by ring⟩
      exact hc_odd.of_dvd_nat (Nat.gcd_dvd_right N c.natAbs)
  let r : ℕ := g.minFac
  have hr_prime : r.Prime := Nat.minFac_prime hngcd
  have hr_odd : Odd r := hg_odd.of_dvd_nat (Nat.minFac_dvd g)
  have hr_gt2 : 2 < r := by obtain ⟨k, hk⟩ := hr_odd; have := hr_prime.two_le; omega
  obtain ⟨M, hN_eq⟩ : r ∣ N := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left N c.natAbs)
  obtain ⟨c', hc_eq⟩ : (r : ℤ) ∣ c :=
    (Int.natCast_dvd_natCast.mpr ((Nat.minFac_dvd g).trans (Nat.gcd_dvd_right N c.natAbs))).trans
      Int.natAbs_dvd_self
  have hM_pos : 0 < M := by nlinarith
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hphi_lt : Nat.totient M < Nat.totient N := by
    rw [hN_eq]
    by_cases hdvd : r ∣ M
    · rw [Nat.totient_mul_of_dvd hdvd]
      exact lt_mul_of_one_lt_left (Nat.totient_pos.mpr hM_pos) (by omega)
    · rw [Nat.totient_mul (hr_prime.coprime_iff_not_dvd.mpr hdvd), Nat.totient_prime hr_prime]
      exact lt_mul_of_one_lt_left (Nat.totient_pos.mpr hM_pos) (by omega)
  have htot_eq : Nat.totient N = Nat.totient q := by
    dsimp only [N, phaseModulus]
    split_ifs with h2
    · conv_rhs => rw [show q = 2 * (q / 2) by omega,
        Nat.totient_two_mul_of_odd (Nat.odd_iff.mpr (by omega))]
    · rfl
  let ψ : (ZMod M)ˣ → ℂ := fun u ↦
    Complex.exp ((phaseTorsionShift q θ₀ : ℂ) * I) *
      ZMod.stdAddChar ((u : ZMod M) * (c' : ZMod M))
  have hsub : (coprimeNumerators q).image
      (fun p : ℕ ↦ Complex.exp ((polygonPhaseTheta q m θ₀ (p : ℤ) : ℂ) * I)) ⊆
      univ.image ψ := by
    intro z hz
    rcases mem_image.mp hz with ⟨p, hp, rfl⟩
    rw [mem_coprimeNumerators] at hp
    have hp_cop : Nat.Coprime ((p : ℤ)).natAbs q := by simpa using hp.2.2
    have hphi_cop_N : Nat.Coprime (modularPhi q (p : ℤ)) N := by
      dsimp only [N, phaseModulus]
      by_cases h1 : q % 2 = 1
      · have : NeZero q := ⟨by omega⟩
        rw [ite_eq_right_iff.mpr (by omega)]
        exact (ZMod.isUnit_iff_coprime _ q).mp
          (isUnit_of_mul_right (mul_modularPhi_of_odd (Nat.odd_iff.mpr h1) hp_cop))
      · by_cases h2 : q % 4 = 2
        · have : NeZero (q / 2) := ⟨by omega⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          exact (ZMod.isUnit_iff_coprime _ (q / 2)).mp
            (isUnit_of_mul_right (mul_modularPhi_of_mod_four_eq_two h2 hp_cop))
        · have : NeZero q := ⟨by omega⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
          exact (ZMod.isUnit_iff_coprime _ q).mp
            (isUnit_of_mul_right
              (mul_modularPhi_of_mod_four_eq_zero (by omega) (by omega) hp_cop))
    have hphi_cop_M : Nat.Coprime (modularPhi q (p : ℤ)) M :=
      hphi_cop_N.coprime_dvd_right ⟨r, by rw [hN_eq, mul_comm]⟩
    let u : (ZMod M)ˣ := ZMod.unitOfCoprime (modularPhi q (p : ℤ)) hphi_cop_M
    refine mem_image.mpr ⟨u, mem_univ u, ?_⟩
    rw [exp_polygonPhaseTheta_eq_modAddExp]
    dsimp only [ψ]; congr 1
    have hu_coe :
        (u : ZMod M) * (c' : ZMod M) = (((modularPhi q (p : ℤ) : ℤ) * c' : ℤ) : ZMod M) := by
      simp [u]
    rw [hu_coe, ← GaussSum.modAddExp_natCast_eq_stdAddChar, GaussSum.modAddExp_def,
      GaussSum.modAddExp_def]
    congr 1
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_prime.ne_zero
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    change 2 * π * I * (((modularPhi q (p : ℤ) : ℤ) * c' : ℤ) : ℂ) / ((M : ℤ) : ℂ) =
      2 * π * I * (((modularPhi q (p : ℤ) : ℤ) * c : ℤ) : ℂ) / ((N : ℤ) : ℂ)
    rw [hN_eq, hc_eq]; push_cast; field_simp
  calc ((coprimeNumerators q).image
        (fun p : ℕ ↦ Complex.exp ((polygonPhaseTheta q m θ₀ (p : ℤ) : ℂ) * I))).card
      ≤ (univ.image ψ).card := card_le_card hsub
    _ ≤ (univ : Finset (ZMod M)ˣ).card := card_image_le
    _ = Fintype.card (ZMod M)ˣ := card_univ
    _ = Nat.totient M := ZMod.card_units_eq_totient M
    _ < Nat.totient N := hphi_lt
    _ = Nat.totient q := htot_eq

/-! ### Section 2: Congruential Pseudorandom Number Generators and Discrepancy -/

/-- Linear congruential generator (LCG) sequence $x_{n+1} \equiv a x_n + b \pmod{q}$ with values in
$\{0, \dots, q - 1\}$ (and reduced initial seed $x_0 \bmod q$). -/
def lcgSeq (q : ℕ) (a b x₀ : ℤ) : ℕ → ℕ
  | 0 => (x₀ : ZMod q).val
  | n + 1 => ((a * (lcgSeq q a b x₀ n : ℤ) + b : ℤ) : ZMod q).val

/-- Base equation for `lcgSeq`. -/
@[simp, grind =]
theorem lcgSeq_zero (q : ℕ) (a b x₀ : ℤ) : lcgSeq q a b x₀ 0 = (x₀ : ZMod q).val := by
  rfl

/-- Step equation for `lcgSeq`. -/
@[simp, grind =]
theorem lcgSeq_succ (q : ℕ) (a b x₀ : ℤ) (n : ℕ) :
    lcgSeq q a b x₀ (n + 1) = ((a * (lcgSeq q a b x₀ n : ℤ) + b : ℤ) : ZMod q).val := by
  rfl

/-- Normalized linear congruential sequence $u_n := x_n / q \in [0, 1)$. -/
noncomputable def lcgNormalized (q : ℕ) (a b x₀ : ℤ) (n : ℕ) : ℝ :=
  (lcgSeq q a b x₀ n : ℝ) / (q : ℝ)

/-- Defining formula for `lcgNormalized`. -/
theorem lcgNormalized_def (q : ℕ) (a b x₀ : ℤ) (n : ℕ) :
    lcgNormalized q a b x₀ n = (lcgSeq q a b x₀ n : ℝ) / (q : ℝ) := by
  rfl

/-- Every normalized LCG output lies in $[0, 1)$ when $q > 0$. -/
theorem lcgNormalized_mem_Ico {q : ℕ} (hq : 0 < q) (a b x₀ : ℤ) (n : ℕ) :
    lcgNormalized q a b x₀ n ∈ Set.Ico (0 : ℝ) 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hlt : lcgSeq q a b x₀ n < q := by cases n <;> simp [ZMod.val_lt]
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [lcgNormalized_def]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hqR.le, (div_lt_one hqR).mpr (Nat.cast_lt.mpr hlt)⟩

/-- Inversive congruential generator (ICG) sequence $x_{n+1} \equiv a x_n^{-1} + b \pmod{q}$ using
totalized modular inversion $0^{-1} = 0$ in `ZMod q`. -/
def icgSeq (q : ℕ) (a b x₀ : ℤ) : ℕ → ℕ
  | 0 => (x₀ : ZMod q).val
  | n + 1 => ((a : ZMod q) * ((icgSeq q a b x₀ n : ZMod q)⁻¹) + (b : ZMod q)).val

/-- Base equation for `icgSeq`. -/
@[simp, grind =]
theorem icgSeq_zero (q : ℕ) (a b x₀ : ℤ) : icgSeq q a b x₀ 0 = (x₀ : ZMod q).val := by
  rfl

/-- Step equation for `icgSeq`. -/
@[simp, grind =]
theorem icgSeq_succ (q : ℕ) (a b x₀ : ℤ) (n : ℕ) :
    icgSeq q a b x₀ (n + 1) =
      ((a : ZMod q) * ((icgSeq q a b x₀ n : ZMod q)⁻¹) + (b : ZMod q)).val := by
  rfl

/-- Explicit inversive congruential generator (EICG) sequence
$x_n := ((a n + b)^{-1} \bmod q) \in \{0, \dots, q - 1\}$. -/
def eicgSeq (q : ℕ) (a b : ℤ) (n : ℕ) : ℕ :=
  (((a * (n : ℤ) + b : ℤ) : ZMod q)⁻¹).val

/-- Defining formula for `eicgSeq`. -/
theorem eicgSeq_def (q : ℕ) (a b : ℤ) (n : ℕ) :
    eicgSeq q a b n = (((a * (n : ℤ) + b : ℤ) : ZMod q)⁻¹).val := by
  rfl

/-- Normalized explicit inversive congruential generator $u_n := x_n / q \in [0, 1)$. -/
noncomputable def eicgNormalized (q : ℕ) (a b : ℤ) (n : ℕ) : ℝ :=
  (eicgSeq q a b n : ℝ) / (q : ℝ)

/-- Defining formula for `eicgNormalized`. -/
theorem eicgNormalized_def (q : ℕ) (a b : ℤ) (n : ℕ) :
    eicgNormalized q a b n = (eicgSeq q a b n : ℝ) / (q : ℝ) := by
  rfl

/-- Every normalized EICG term lies in $[0, 1)$ for $q > 0$. -/
theorem eicgNormalized_mem_Ico {q : ℕ} (hq : 0 < q) (a b : ℤ) (n : ℕ) :
    eicgNormalized q a b n ∈ Set.Ico (0 : ℝ) 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [eicgNormalized_def, eicgSeq_def]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hqR.le,
    (div_lt_one hqR).mpr (Nat.cast_lt.mpr (ZMod.val_lt _))⟩

/-- Full-period permutation property of EICG modulo a prime $q$ when $q \nmid a$:
$\{x_0, x_1, \dots, x_{q-1}\} = \{0, 1, \dots, q - 1\}$. -/
theorem image_range_eicgSeq_eq_range {q : ℕ} (hq : q.Prime) {a : ℤ} (ha : ¬ ((q : ℤ) ∣ a))
    (b : ℤ) :
    (range q).image (eicgSeq q a b) = range q := by
  have : Fact q.Prime := ⟨hq⟩
  have ha0 : (a : ZMod q) ≠ 0 := fun h0 ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp h0)
  ext k
  simp only [mem_image, mem_range]
  refine ⟨fun ⟨n, _, hk⟩ ↦ hk ▸ ZMod.val_lt _, fun hk ↦ ?_⟩
  let x : ZMod q := (a : ZMod q)⁻¹ * (((k : ZMod q)⁻¹) - (b : ZMod q))
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  have hlin : ((a * (x.val : ℤ) + b : ℤ) : ZMod q) = (k : ZMod q)⁻¹ := by
    push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [x]
    rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul, sub_add_cancel]
  rw [eicgSeq_def, hlin, inv_inv, ZMod.val_natCast_of_lt hk]

/-- Full-period grid equidistribution of normalized EICG modulo a prime $q$ when $q \nmid a$:
$\{u_0, \dots, u_{q-1}\} = \{k / q \mid 0 \le k < q\}$. -/
theorem image_range_eicgNormalized_eq_grid {q : ℕ} (hq : q.Prime) {a : ℤ}
    (ha : ¬ ((q : ℤ) ∣ a)) (b : ℤ) :
    (range q).image (eicgNormalized q a b) = (range q).image (fun k : ℕ ↦ (k : ℝ) / (q : ℝ)) := by
  have hcomp : eicgNormalized q a b = (fun k : ℕ ↦ (k : ℝ) / (q : ℝ)) ∘ eicgSeq q a b := by
    ext n; exact eicgNormalized_def q a b n
  rw [hcomp, ← image_image, image_range_eicgSeq_eq_range hq ha b]

/-- Quantitative one-dimensional uniformity discrepancy bound for normalized EICG modulo a prime $q$
with $q \nmid a$: for every threshold $c \in [0, 1]$, the empirical fraction of indices $n < q$
with $u_n < c$ differs from $c$ by strictly less than $1 / q$. -/
theorem abs_ncard_eicgNormalized_lt_sub_lt_inv {q : ℕ} (hq : q.Prime) {a : ℤ}
    (ha : ¬ ((q : ℤ) ∣ a)) (b : ℤ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    |((Set.ncard {n : ℕ | n < q ∧ eicgNormalized q a b n < c} : ℕ) : ℝ) / (q : ℝ) - c| <
      1 / (q : ℝ) := by
  have : Fact q.Prime := ⟨hq⟩
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hcq_nonneg : 0 ≤ c * (q : ℝ) := mul_nonneg hc.1 hqR.le
  let K : ℕ := ⌈c * (q : ℝ)⌉₊
  have hK_le : K ≤ q := Nat.ceil_le.mpr (mul_le_of_le_one_left hqR.le hc.2)
  have hlt_ceil (m : ℕ) : (m : ℝ) < c * (q : ℝ) ↔ m < K :=
    ⟨fun hm ↦ Nat.cast_lt.mp (hm.trans_le (Nat.le_ceil _)),
      fun hm ↦ lt_of_not_ge fun hge ↦ hm.not_ge (Nat.ceil_le.mpr hge)⟩
  let S : Finset ℕ := (range q).filter (fun n : ℕ ↦ eicgSeq q a b n < K)
  have hcoe : {n : ℕ | n < q ∧ eicgNormalized q a b n < c} = (S : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, S, coe_filter, mem_range, eicgNormalized_def, div_lt_iff₀ hqR,
      hlt_ceil]
  have ha0 : (a : ZMod q) ≠ 0 := fun h0 ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp h0)
  have hinj : Set.InjOn (eicgSeq q a b) S := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [mem_coe, mem_filter, mem_range] at hn₁ hn₂
    rw [eicgSeq_def, eicgSeq_def] at heq
    have hinv :
        (((a * (n₁ : ℤ) + b : ℤ) : ZMod q)⁻¹) = (((a * (n₂ : ℤ) + b : ℤ) : ZMod q)⁻¹) := by
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun v : ℕ ↦ (v : ZMod q)) heq
    have hlin : ((a * (n₁ : ℤ) + b : ℤ) : ZMod q) = ((a * (n₂ : ℤ) + b : ℤ) : ZMod q) :=
      inv_inj.mp hinv
    have hnat : (n₁ : ZMod q) = (n₂ : ZMod q) := by
      apply mul_left_cancel₀ ha0
      apply add_right_cancel (b := (b : ZMod q))
      simpa using hlin
    simpa [ZMod.val_natCast_of_lt hn₁.1, ZMod.val_natCast_of_lt hn₂.1] using
      congrArg ZMod.val hnat
  have himg : S.image (eicgSeq q a b) = range K := by
    ext y
    simp only [S, mem_image, mem_filter, mem_range]
    refine ⟨fun ⟨n, ⟨_, hlt⟩, hy⟩ ↦ hy ▸ hlt, fun hy ↦ ?_⟩
    have hy_mem : y ∈ (range q).image (eicgSeq q a b) := by
      rw [image_range_eicgSeq_eq_range hq ha b]
      exact mem_range.mpr (hy.trans_le hK_le)
    rcases mem_image.mp hy_mem with ⟨n, hn, hny⟩
    exact ⟨n, ⟨mem_range.mp hn, hny.symm ▸ hy⟩, hny⟩
  have hcard : S.card = K := by
    rw [← card_image_of_injOn hinj, himg, card_range]
  rw [hcoe, Set.ncard_coe_finset, hcard]
  have hceil_ge : c * (q : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hceil_lt : (K : ℝ) < c * (q : ℝ) + 1 := Nat.ceil_lt_add_one hcq_nonneg
  have habs : |(K : ℝ) - c * (q : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [show (K : ℝ) / (q : ℝ) - c = ((K : ℝ) - c * (q : ℝ)) / (q : ℝ) by field_simp,
    abs_div, abs_of_pos hqR]
  exact div_lt_div_of_pos_right habs hqR

/-- First EICG regime (odd prime $q$): for every $p \in \mathbb{N}$, `modularPhi q p` equals
`eicgSeq q 4 0 p`, `eicgNormalized q 4 0 0 = 0`, and for $1 \le p < q$ the normalized output lies
strictly in $(0, 1)$. -/
theorem eicg_regime_odd_prime {q : ℕ} (hq : q.Prime) (hodd : Odd q) :
    (∀ p : ℕ, modularPhi q (p : ℤ) = eicgSeq q 4 0 p) ∧
      eicgNormalized q 4 0 0 = 0 ∧
      ∀ p ∈ Ico 1 q, eicgNormalized q 4 0 p ∈ Set.Ioo (0 : ℝ) 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hphi_eq : ∀ p : ℕ, modularPhi q (p : ℤ) = eicgSeq q 4 0 p := fun p ↦ by
    rw [modularPhi_of_odd hodd, eicgSeq_def]; simp
  refine ⟨hphi_eq, ?_, fun p hp ↦ ?_⟩
  · rw [eicgNormalized_def, eicgSeq_def]; simp
  · rw [mem_Ico] at hp
    have hcop : Nat.Coprime ((p : ℤ)).natAbs q := by
      rw [Int.natAbs_natCast, Nat.coprime_comm]
      exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp.1 hp.2)
    have hmul := mul_modularPhi_of_odd hodd hcop
    rw [hphi_eq p] at hmul
    have hpos : 0 < eicgSeq q 4 0 p := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.cast_zero, mul_zero] at hmul; exact zero_ne_one hmul
    exact ⟨div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hq.pos),
      (eicgNormalized_mem_Ico hq.pos 4 0 p).2⟩

/-- Second EICG regime ($q = 2 q'$ with $q'$ an odd prime): `modularPhi (2 * q') p =
eicgSeq q' 1 0 p`, `eicgNormalized q' 1 0 0 = 0`, and on `coprimeNumerators (2 * q')` the
normalized output lies strictly in $(0, 1)$ with image $\{k / q' \mid 1 \le k < q'\}$ of
cardinality $\varphi(2 q')$. -/
theorem eicg_regime_two_mul_odd_prime {q' : ℕ} (hq' : q'.Prime) (hodd : Odd q') :
    (∀ p : ℕ, modularPhi (2 * q') (p : ℤ) = eicgSeq q' 1 0 p) ∧
      eicgNormalized q' 1 0 0 = 0 ∧
      (∀ p ∈ coprimeNumerators (2 * q'), eicgNormalized q' 1 0 p ∈ Set.Ioo (0 : ℝ) 1) ∧
      (coprimeNumerators (2 * q')).image (eicgNormalized q' 1 0) =
        (Ico 1 q').image (fun k : ℕ ↦ (k : ℝ) / (q' : ℝ)) ∧
      ((coprimeNumerators (2 * q')).image (eicgNormalized q' 1 0)).card =
        Nat.totient (2 * q') := by
  have hmod4 : (2 * q') % 4 = 2 := by obtain ⟨r, rfl⟩ := hodd; omega
  have hhalf : (2 * q') / 2 = q' := by omega
  have : Fact q'.Prime := ⟨hq'⟩
  have hphi_eq : ∀ p : ℕ, modularPhi (2 * q') (p : ℤ) = eicgSeq q' 1 0 p := fun p ↦ by
    rw [modularPhi_of_mod_four_eq_two hmod4, hhalf, eicgSeq_def]; simp
  have hmem_Ico : ∀ p ∈ coprimeNumerators (2 * q'), eicgSeq q' 1 0 p ∈ Ico 1 q' := by
    intro p hp
    rw [mem_coprimeNumerators] at hp
    have hp_cop : Nat.Coprime ((p : ℤ)).natAbs (2 * q') := by simpa using hp.2.2
    have hmul := mul_modularPhi_of_mod_four_eq_two hmod4 hp_cop
    rw [hhalf, hphi_eq p] at hmul
    have hpos : 0 < eicgSeq q' 1 0 p := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.cast_zero, mul_zero] at hmul; exact zero_ne_one hmul
    exact mem_Ico.mpr ⟨hpos, ZMod.val_lt _⟩
  have himg_seq : (coprimeNumerators (2 * q')).image (eicgSeq q' 1 0) = Ico 1 q' := by
    ext k
    simp only [mem_image]
    refine ⟨fun ⟨p, hp, hk⟩ ↦ hk ▸ hmem_Ico p hp, fun hk ↦ ?_⟩
    rw [mem_Ico] at hk
    have hk0 : (k : ZMod q') ≠ 0 := fun h0 ↦ by
      have := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hk.2, ZMod.val_zero] at this; omega
    let v : ℕ := ((k : ZMod q')⁻¹).val
    have hv_lt : v < q' := ZMod.val_lt _
    have hv_pos : 0 < v := Nat.pos_of_ne_zero fun h0 ↦
      inv_ne_zero hk0 ((ZMod.val_eq_zero _).mp h0)
    let p : ℕ := if v % 2 = 1 then v else v + q'
    have hp_odd : Odd p := by
      dsimp only [p]; split_ifs with hv1
      · exact Nat.odd_iff.mpr hv1
      · obtain ⟨r, rfl⟩ := hodd; exact Nat.odd_iff.mpr (by omega)
    have hp_zmod : (p : ZMod q') = (v : ZMod q') := by dsimp only [p]; split_ifs <;> simp
    have hp_cop_q' : Nat.Coprime p q' := by
      rw [← ZMod.isUnit_iff_coprime, hp_zmod]; dsimp only [v]; rw [ZMod.natCast_zmod_val]
      exact (inv_ne_zero hk0).isUnit
    refine ⟨p, mem_coprimeNumerators.mpr ⟨by dsimp only [p]; split_ifs <;> omega,
      by dsimp only [p]; split_ifs <;> omega,
      (Nat.coprime_two_right.mpr hp_odd).mul_right hp_cop_q'⟩, ?_⟩
    rw [eicgSeq_def]
    have hp_inv : (((1 * (p : ℤ) + 0 : ℤ) : ZMod q')⁻¹) = (k : ZMod q') := by
      simp only [one_mul, add_zero, Int.cast_natCast, hp_zmod]
      dsimp only [v]; rw [ZMod.natCast_zmod_val, inv_inv]
    rw [hp_inv, ZMod.val_natCast_of_lt hk.2]
  have himg_norm :
      (coprimeNumerators (2 * q')).image (eicgNormalized q' 1 0) =
        (Ico 1 q').image (fun k : ℕ ↦ (k : ℝ) / (q' : ℝ)) := by
    have hcomp : eicgNormalized q' 1 0 = (fun k : ℕ ↦ (k : ℝ) / (q' : ℝ)) ∘ eicgSeq q' 1 0 := by
      ext n; exact eicgNormalized_def q' 1 0 n
    rw [hcomp, ← image_image, himg_seq]
  refine ⟨hphi_eq, by rw [eicgNormalized_def, eicgSeq_def]; simp, fun p hp ↦ ?_, himg_norm, ?_⟩
  · have hk := mem_Ico.mp (hmem_Ico p hp)
    have hq'R : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'.pos
    rw [eicgNormalized_def]
    exact ⟨div_pos (Nat.cast_pos.mpr hk.1) hq'R, (div_lt_one hq'R).mpr (Nat.cast_lt.mpr hk.2)⟩
  · rw [himg_norm, card_image_of_injOn, Nat.card_Ico, Nat.totient_two_mul_of_odd hodd,
      Nat.totient_prime hq']
    intro x _ y _ hxy
    exact Nat.cast_injective (div_left_inj₀ (Nat.cast_ne_zero.mpr hq'.ne_zero) |>.mp hxy)

/-- Third EICG regime ($q = 2^\omega$ with $\omega \ge 2$): for **all** $p \in \mathbb{N}$
(including $p = 0$), $\gcd(|2 p - 1|, 2^\omega) = 1$,
`modularPhi (2 ^ ω) (2 * p - 1) = eicgSeq (2 ^ ω) 2 (-1) p`, the normalized value lies strictly in
$(0, 1)$, and the image over `Finset.range (2 ^ (ω - 1))` has cardinality $\varphi(2^\omega)$. -/
theorem eicg_regime_two_pow {ω : ℕ} (hω : 2 ≤ ω) :
    (∀ p : ℕ, Nat.Coprime (2 * (p : ℤ) - 1).natAbs (2 ^ ω)) ∧
      (∀ p : ℕ, modularPhi (2 ^ ω) (2 * (p : ℤ) - 1) = eicgSeq (2 ^ ω) 2 (-1) p) ∧
      (∀ p : ℕ, eicgNormalized (2 ^ ω) 2 (-1) p ∈ Set.Ioo (0 : ℝ) 1) ∧
      ((range (2 ^ (ω - 1))).image (eicgNormalized (2 ^ ω) 2 (-1))).card =
        Nat.totient (2 ^ ω) := by
  have hmod4 : (2 ^ ω) % 4 = 0 := by
    obtain ⟨d, rfl⟩ : ∃ d, ω = d + 2 := ⟨ω - 2, by omega⟩
    rw [show 2 ^ (d + 2) = 4 * 2 ^ d by ring]; omega
  have hq_pos : 0 < 2 ^ ω := by positivity
  have : NeZero (2 ^ ω) := ⟨hq_pos.ne'⟩
  have hcop : ∀ p : ℕ, Nat.Coprime (2 * (p : ℤ) - 1).natAbs (2 ^ ω) := fun p ↦
    (Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr ⟨(p : ℤ) - 1, by ring⟩)).pow_right ω
  have hphi_eq : ∀ p : ℕ, modularPhi (2 ^ ω) (2 * (p : ℤ) - 1) = eicgSeq (2 ^ ω) 2 (-1) p :=
    fun p ↦ by
      rw [modularPhi_of_mod_four_eq_zero hmod4, eicgSeq_def,
        show 2 * (p : ℤ) + -1 = 2 * (p : ℤ) - 1 by ring]
  have hioo : ∀ p : ℕ, eicgNormalized (2 ^ ω) 2 (-1) p ∈ Set.Ioo (0 : ℝ) 1 := fun p ↦ by
    have hmul := mul_modularPhi_of_mod_four_eq_zero hq_pos hmod4 (hcop p)
    rw [hphi_eq p] at hmul
    have hpos : 0 < eicgSeq (2 ^ ω) 2 (-1) p := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hmul
      have h0cast : ((0 : ℕ) : ZMod (2 ^ ω)) = 0 := Nat.cast_zero
      rw [h0cast, mul_zero] at hmul
      have : Fact (1 < 2 ^ ω) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
      exact zero_ne_one hmul
    rw [eicgNormalized_def]
    exact ⟨div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hq_pos),
      by rw [← eicgNormalized_def]; exact (eicgNormalized_mem_Ico hq_pos 2 (-1) p).2⟩
  refine ⟨hcop, hphi_eq, hioo, ?_⟩
  have hinj : Set.InjOn (eicgNormalized (2 ^ ω) 2 (-1)) (range (2 ^ (ω - 1))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_coe, mem_range] at hp₁ hp₂
    rw [eicgNormalized_def, eicgNormalized_def] at heq
    have hseq : eicgSeq (2 ^ ω) 2 (-1) p₁ = eicgSeq (2 ^ ω) 2 (-1) p₂ :=
      Nat.cast_injective (div_left_inj₀ (Nat.cast_ne_zero.mpr hq_pos.ne') |>.mp heq)
    have hm1 := mul_modularPhi_of_mod_four_eq_zero hq_pos hmod4 (hcop p₁)
    have hm2 := mul_modularPhi_of_mod_four_eq_zero hq_pos hmod4 (hcop p₂)
    rw [hphi_eq p₁, hseq] at hm1; rw [hphi_eq p₂] at hm2
    have hzmod : ((2 * (p₁ : ℤ) - 1 : ℤ) : ZMod (2 ^ ω)) =
        ((2 * (p₂ : ℤ) - 1 : ℤ) : ZMod (2 ^ ω)) :=
      (isUnit_of_mul_right hm2).mul_right_cancel (hm1.trans hm2.symm)
    have hsub0 : (((2 * (p₁ : ℤ) - 1) - (2 * (p₂ : ℤ) - 1) : ℤ) : ZMod (2 ^ ω)) = 0 := by
      rw [Int.cast_sub, hzmod, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
    have hpow : (2 ^ ω : ℕ) = 2 * 2 ^ (ω - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ ω), pow_succ']
    rw [hpow, Nat.cast_mul, Nat.cast_ofNat] at hk
    have hlt1 : (p₁ : ℤ) - (p₂ : ℤ) < ((2 ^ (ω - 1) : ℕ) : ℤ) := by omega
    have hlt2 : -((2 ^ (ω - 1) : ℕ) : ℤ) < (p₁ : ℤ) - (p₂ : ℤ) := by omega
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  rw [card_image_of_injOn hinj, card_range, Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp

/-- Counterexample at $q = 4, p = 1$: using $a = 1, b = -1$ instead of $a = 2, b = -1$ in
`eicgSeq` gives `eicgSeq 4 1 (-1) 1 = 0`, which differs from `modularPhi 4 1 = 1`. -/
theorem eicgSeq_four_one_neg_one_one_ne_modularPhi :
    eicgSeq 4 1 (-1) 1 = 0 ∧ eicgSeq 4 1 (-1) 1 ≠ modularPhi 4 1 := by
  have h1 : eicgSeq 4 1 (-1) 1 = 0 := by
    rw [eicgSeq_def, show (1 * ((1 : ℕ) : ℤ) + -1 : ℤ) = 0 by ring, Int.cast_zero,
      ZMod.inv_zero 4, ZMod.val_zero]
  have h2 : modularPhi 4 1 = 1 :=
    modularPhi_eq_of_mod_four_eq_zero_mul_eq_one rfl (by decide) (by decide)
  exact ⟨h1, by omega⟩

/-- Compound explicit inversive congruential generator modulo $1$ across a finite family of moduli
$q_i$ (`i : Fin n`): the fractional part $\mathrm{fract}\!\left(\sum_i u_i(p)\right) \in [0, 1)$
of the sum of normalized EICG sequences. -/
noncomputable def compoundEicgNormalized {n : ℕ} (q : Fin n → ℕ) (a b : Fin n → ℤ) (p : ℕ) : ℝ :=
  Int.fract (∑ i, eicgNormalized (q i) (a i) (b i) p)

/-- Defining formula for `compoundEicgNormalized`. -/
theorem compoundEicgNormalized_def {n : ℕ} (q : Fin n → ℕ) (a b : Fin n → ℤ) (p : ℕ) :
    compoundEicgNormalized q a b p = Int.fract (∑ i, eicgNormalized (q i) (a i) (b i) p) := by
  rfl

/-- Chinese Remainder Theorem distinctness and $(0, 1)$-range theorem for compound EICG generators
over a nonempty finite family of pairwise coprime moduli $q_i > 1$ with coprime multipliers
$\gcd(|a_i|, q_i) = 1$: as $p$ ranges over `coprimeNumerators (∏ i, q i)`,
`compoundEicgNormalized q a 0 p` lies strictly in $(0, 1)$ and attains exactly
$\varphi(\prod_i q_i)$ distinct values. -/
theorem card_image_compoundEicgNormalized {n : ℕ} (hn : 0 < n) (q : Fin n → ℕ)
    (hq_gt1 : ∀ i, 1 < q i) (hcop : Pairwise (Nat.Coprime on q)) (a : Fin n → ℤ)
    (ha : ∀ i, Nat.Coprime (a i).natAbs (q i)) :
    (∀ p ∈ coprimeNumerators (∏ i, q i), compoundEicgNormalized q a 0 p ∈ Set.Ioo (0 : ℝ) 1) ∧
      Set.InjOn (compoundEicgNormalized q a 0) (coprimeNumerators (∏ i, q i)) ∧
      ((coprimeNumerators (∏ i, q i)).image (compoundEicgNormalized q a 0)).card =
        Nat.totient (∏ i, q i) := by
  let Q : ℕ := ∏ i, q i
  have hQ_pos : 0 < Q := prod_pos fun i _ ↦ (hq_gt1 i).pos
  let Qhat : Fin n → ℕ := fun i ↦ ∏ j ∈ univ.erase i, q j
  have hmul_Q (i : Fin n) : q i * Qhat i = Q := mul_prod_erase univ q (mem_univ i)
  have hQhat_cop (i : Fin n) : Nat.Coprime (Qhat i) (q i) :=
    Nat.Coprime.prod_left fun j hj ↦ hcop (ne_of_mem_erase hj)
  have hsum_eq (p : ℕ) :
      (∑ i, eicgNormalized (q i) (a i) 0 p) * (Q : ℝ) =
        ((∑ i, (eicgSeq (q i) (a i) 0 p : ℤ) * (Qhat i : ℤ) : ℤ) : ℝ) := by
    rw [sum_mul, Int.cast_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hqiR : (q i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq_gt1 i).pos.ne'
    rw [eicgNormalized_def, ← hmul_Q i]; push_cast; field_simp
  have hmod_single (c : Fin n → ℤ) (k : ℤ) (i : Fin n)
      (hZ : (∑ j, c j * (Qhat j : ℤ)) = k * (Q : ℤ)) :
      (c i : ZMod (q i)) = 0 := by
    have : NeZero (q i) := ⟨(hq_gt1 i).pos.ne'⟩
    have hcast := congrArg (fun z : ℤ ↦ (z : ZMod (q i))) hZ
    have hR : ((k * (Q : ℤ) : ℤ) : ZMod (q i)) = 0 := by
      rw [← hmul_Q i]; push_cast; rw [ZMod.natCast_self]; ring
    have hL : ((∑ j, c j * (Qhat j : ℤ) : ℤ) : ZMod (q i)) =
        (c i : ZMod (q i)) * (Qhat i : ZMod (q i)) := by
      rw [Int.cast_sum, sum_eq_single i
        (fun j _ hj ↦ by
          have hdvd : q i ∣ Qhat j := dvd_prod_of_mem q (mem_erase.mpr ⟨hj.symm, mem_univ i⟩)
          rw [Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, mul_zero])
        (fun hmem ↦ absurd (mem_univ i) hmem)]
      simp
    rw [hL, hR] at hcast
    exact ((ZMod.isUnit_iff_coprime _ _).mpr (hQhat_cop i)).mul_right_cancel (by simpa using hcast)
  have hseq_unit (p : ℕ) (hp : p ∈ coprimeNumerators Q) (i : Fin n) :
      have : NeZero (q i) := ⟨(hq_gt1 i).pos.ne'⟩
      (((a i * (p : ℤ) : ℤ) : ZMod (q i))) * (eicgSeq (q i) (a i) 0 p : ZMod (q i)) = 1 := by
    intro _
    rw [mem_coprimeNumerators] at hp
    have hap_cop : Nat.Coprime (a i * (p : ℤ)).natAbs (q i) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact (ha i).mul_left (hp.2.2.coprime_dvd_right (dvd_prod_of_mem q (mem_univ i)))
    simpa [eicgSeq_def] using zmod_mul_inv_val_eq_one hap_cop
  have hioo : ∀ p ∈ coprimeNumerators Q, compoundEicgNormalized q a 0 p ∈ Set.Ioo (0 : ℝ) 1 := by
    intro p hp
    rw [compoundEicgNormalized_def]
    refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦ ?_, Int.fract_lt_one _⟩
    have hfract0 : Int.fract (∑ i, eicgNormalized (q i) (a i) 0 p) = 0 := h0.symm
    obtain ⟨k, hk⟩ := (Int.fract_eq_iff.mp hfract0).2.2
    rw [sub_zero] at hk
    have hZ : (∑ i, (eicgSeq (q i) (a i) 0 p : ℤ) * (Qhat i : ℤ)) = k * (Q : ℤ) := by
      have hR : ((∑ i, (eicgSeq (q i) (a i) 0 p : ℤ) * (Qhat i : ℤ) : ℤ) : ℝ) =
          ((k * (Q : ℤ) : ℤ) : ℝ) := by
        calc ((∑ i, (eicgSeq (q i) (a i) 0 p : ℤ) * (Qhat i : ℤ) : ℤ) : ℝ)
            = (∑ i, eicgNormalized (q i) (a i) 0 p) * (Q : ℝ) := (hsum_eq p).symm
          _ = (k : ℝ) * (Q : ℝ) := by rw [hk]
          _ = ((k * (Q : ℤ) : ℤ) : ℝ) := by push_cast; ring
      exact_mod_cast hR
    let i₀ : Fin n := ⟨0, hn⟩
    have : NeZero (q i₀) := ⟨(hq_gt1 i₀).pos.ne'⟩
    have hr0 : (eicgSeq (q i₀) (a i₀) 0 p : ZMod (q i₀)) = 0 := by
      have hm := hmod_single (fun j ↦ (eicgSeq (q j) (a j) 0 p : ℤ)) k i₀ hZ
      simpa only [Int.cast_natCast] using hm
    have hmul := hseq_unit p hp i₀
    rw [hr0, mul_zero] at hmul
    have : Fact (1 < q i₀) := ⟨hq_gt1 i₀⟩
    exact zero_ne_one hmul
  have hinj : Set.InjOn (compoundEicgNormalized q a 0) (coprimeNumerators Q) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_coe] at hp₁ hp₂
    let k : ℤ := ⌊∑ i, eicgNormalized (q i) (a i) 0 p₁⌋ - ⌊∑ i, eicgNormalized (q i) (a i) 0 p₂⌋
    have hk : (∑ i, eicgNormalized (q i) (a i) 0 p₁) -
        (∑ i, eicgNormalized (q i) (a i) 0 p₂) = k := by
      have heq' : Int.fract (∑ i, eicgNormalized (q i) (a i) 0 p₁) =
          Int.fract (∑ i, eicgNormalized (q i) (a i) 0 p₂) := by
        rwa [compoundEicgNormalized_def, compoundEicgNormalized_def] at heq
      rw [Int.fract, Int.fract] at heq'; dsimp only [k]; push_cast; linarith
    have hZ :
        (∑ i, ((eicgSeq (q i) (a i) 0 p₁ : ℤ) - (eicgSeq (q i) (a i) 0 p₂ : ℤ)) * (Qhat i : ℤ)) =
          k * (Q : ℤ) := by
      have hm := congrArg (· * (Q : ℝ)) hk
      rw [sub_mul, hsum_eq p₁, hsum_eq p₂] at hm
      have hR :
          ((∑ i, ((eicgSeq (q i) (a i) 0 p₁ : ℤ) - (eicgSeq (q i) (a i) 0 p₂ : ℤ)) *
              (Qhat i : ℤ) : ℤ) : ℝ) = ((k * (Q : ℤ) : ℤ) : ℝ) := by
        push_cast at hm ⊢; simpa [sub_mul, sum_sub_distrib] using hm
      exact_mod_cast hR
    have hdvd_each : ∀ i : Fin n, (q i : ℤ) ∣ ((p₁ : ℤ) - (p₂ : ℤ)) := fun i ↦ by
      have : NeZero (q i) := ⟨(hq_gt1 i).pos.ne'⟩
      have hsub0 := hmod_single
        (fun j ↦ (eicgSeq (q j) (a j) 0 p₁ : ℤ) - (eicgSeq (q j) (a j) 0 p₂ : ℤ)) k i hZ
      have hreq : (eicgSeq (q i) (a i) 0 p₁ : ZMod (q i)) =
          (eicgSeq (q i) (a i) 0 p₂ : ZMod (q i)) := sub_eq_zero.mp (by simpa using hsub0)
      have hm1 := hseq_unit p₁ hp₁ i
      have hm2 := hseq_unit p₂ hp₂ i
      rw [hreq] at hm1
      have hap_eq := (isUnit_of_mul_right hm2).mul_right_cancel (hm1.trans hm2.symm)
      have hp_eq : ((p₁ : ℤ) : ZMod (q i)) = ((p₂ : ℤ) : ZMod (q i)) :=
        (isUnit_intCast_coprime (ha i)).mul_left_cancel (by simpa using hap_eq)
      have hp_sub : (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ZMod (q i)) = 0 := by
        rw [Int.cast_sub, hp_eq, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hp_sub
    have hcop_Z : Pairwise (IsCoprime on fun i : Fin n ↦ (q i : ℤ)) :=
      fun i j hij ↦ (hcop hij).isCoprime
    obtain ⟨m, hm⟩ : (Q : ℤ) ∣ ((p₁ : ℤ) - (p₂ : ℤ)) := by
      simpa [Q] using Fintype.prod_dvd_of_coprime hcop_Z hdvd_each
    rw [mem_coprimeNumerators] at hp₁ hp₂
    have hlt1 : (p₁ : ℤ) - (p₂ : ℤ) < (Q : ℤ) := by omega
    have hlt2 : -(Q : ℤ) < (p₁ : ℤ) - (p₂ : ℤ) := by omega
    have hm0 : m = 0 := by nlinarith
    rw [hm0, mul_zero] at hm; omega
  exact ⟨hioo, hinj, by rw [card_image_of_injOn hinj, card_coprimeNumerators hQ_pos]⟩

/-- Two-modulus Chinese Remainder Theorem compound EICG corollary: for coprime moduli $q_1, q_2 >
1$, combining normalized modular inverses $\mathrm{fract}((p^{-1} \bmod q_1)/q_1 +
(p^{-1} \bmod q_2)/q_2)$ achieves $\varphi(q_1 q_2)$ distinct values strictly inside $(0, 1)$. -/
theorem card_image_compoundEicgNormalized_two {q₁ q₂ : ℕ} (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (hcop : Nat.Coprime q₁ q₂) :
    (∀ p ∈ coprimeNumerators (q₁ * q₂),
        compoundEicgNormalized ![q₁, q₂] 1 0 p ∈ Set.Ioo (0 : ℝ) 1) ∧
      ((coprimeNumerators (q₁ * q₂)).image (compoundEicgNormalized ![q₁, q₂] 1 0)).card =
        Nat.totient (q₁ * q₂) := by
  have hgt1 : ∀ i : Fin 2, 1 < (![q₁, q₂] i) := fun i ↦ by fin_cases i <;> simp [hq₁, hq₂]
  have hpair : Pairwise (Nat.Coprime on ![q₁, q₂]) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hcop
    · exact hcop.symm
    · exact absurd rfl hij
  have ha : ∀ i : Fin 2, Nat.Coprime ((1 : Fin 2 → ℤ) i).natAbs (![q₁, q₂] i) := fun _ ↦ by simp
  have hmain := card_image_compoundEicgNormalized (by decide : 0 < 2) ![q₁, q₂] hgt1 hpair 1 ha
  rw [show (∏ i : Fin 2, ![q₁, q₂] i) = q₁ * q₂ by simp [Fin.prod_univ_two]] at hmain
  exact ⟨hmain.1, hmain.2.2⟩

end Papers.arxiv_2311_01611
