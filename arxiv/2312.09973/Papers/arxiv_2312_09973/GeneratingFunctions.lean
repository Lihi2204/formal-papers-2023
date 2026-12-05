module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Schlosser, Nicolas Allen Smoot,
   "A Finite-Bound Partition Equinumerosity Result Generalizing a Solution of a Problem Posed by
   Andrews and Deutsch", arXiv:2312.09973 (v1), https://arxiv.org/abs/2312.09973. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2312_09973.Defs

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Formal $q$-Series Identities and Generating-Function Proofs of Partition Equinumerosity

This module formalizes under standard Lean axioms the formal $q$-shifted factorial identities and
the generating-function proofs of partition equinumerosity presented by Michael J. Schlosser and
Nicolas Allen Smoot in `arXiv:2312.09973v1`.

## Main declarations

- `Papers.arxiv_2312_09973.constantCoeff_qPochhammer_X_pow`,
  `Papers.arxiv_2312_09973.isUnit_qPochhammer_X_pow`,
  `Papers.arxiv_2312_09973.qShiftedInf`,
  `Papers.arxiv_2312_09973.constantCoeff_qShiftedInf_X_pow`,
  `Papers.arxiv_2312_09973.isUnit_qShiftedInf_X_pow`,
  `Papers.arxiv_2312_09973.qShiftedInf_X_pow_eq_qPochhammer_mul`: formal finite and infinite
  $q$-shifted factorials in `R⟦X⟧`, constant-term evaluations, invertibility, and finite-prefix
  factorization $(X^r; X^s)_\infty = (X^r; X^s)_k (X^{r + s k}; X^s)_\infty$.
- `Papers.arxiv_2312_09973.madhyastha_qseries_identity`,
  `Papers.arxiv_2312_09973.madhyastha_laurentSeries_identity`,
  `Papers.arxiv_2312_09973.powerSeries_divisibleCountSet_two_eq`,
  `Papers.arxiv_2312_09973.powerSeries_largestRepeatedSet_two_eq`,
  `Papers.arxiv_2312_09973.card_divisibleCountSet_two_eq_via_qseries`: Madhyastha's formal
  $q$-series identity in `R⟦X⟧` and `LaurentSeries K`, generating-function evaluations for
  `divisibleCountSet n k 2` and `largestRepeatedSet n k 2`, and the generating-function proof of
  the Andrews–Deutsch partition equinumerosity.
- `Papers.arxiv_2312_09973.qPochhammer_pow_split_of_lt`,
  `Papers.arxiv_2312_09973.qPochhammer_pow_split_of_le`,
  `Papers.arxiv_2312_09973.qPochhammer_self_split_three`,
  `Papers.arxiv_2312_09973.finSeriesLHS`, `Papers.arxiv_2312_09973.finSeriesRHS`,
  `Papers.arxiv_2312_09973.finSeriesLHS_eq_finSeriesRHS`,
  `Papers.arxiv_2312_09973.finLaurentSeries_identity`: finite $q$-shifted factorial shift
  factorizations and the piecewise finite-bound $q$-series identity in `R⟦X⟧` and
  `LaurentSeries K`.
- `Papers.arxiv_2312_09973.powerSeries_partSetA_eq`,
  `Papers.arxiv_2312_09973.powerSeries_partSetB_eq`,
  `Papers.arxiv_2312_09973.card_partSetA_eq_card_partSetB_via_qseries`: generating-function
  identifications for $A(n, k, d, m)$ and $B(n, k, d, m)$, and the first proof of finite-bound
  equinumerosity $|A(n, k, d, m)| = |B(n, k, d, m)|$.

## Source correspondence

Source file: `main.tex` (`arXiv:2312.09973v1`):

- Section 1, formal $q$-shifted factorials and Madhyastha's identity (`\label{solutionI}`,
  `main.tex` lines 85–93): `qShiftedInf`, `qShiftedInf_X_pow_eq_qPochhammer_mul`,
  `madhyastha_qseries_identity`, `madhyastha_laurentSeries_identity`,
  `powerSeries_divisibleCountSet_two_eq`, `powerSeries_largestRepeatedSet_two_eq`,
  `card_divisibleCountSet_two_eq_via_qseries`.
- Section 2, finite-bound $q$-series identity and Proof 1 of Theorem 2.3 (`\label{stheorem}`,
  `\label{finF}`, `\label{finFA1}`, `\label{finRm1}`, `\label{finRm2}`, `main.tex` lines 136–185):
  `qPochhammer_pow_split_of_lt`, `qPochhammer_pow_split_of_le`, `qPochhammer_self_split_three`,
  `finSeriesLHS`, `finSeriesRHS`, `finSeriesLHS_eq_finSeriesRHS`, `finLaurentSeries_identity`,
  `powerSeries_partSetA_eq`, `powerSeries_partSetB_eq`,
  `card_partSetA_eq_card_partSetB_via_qseries`.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2312_09973

/-! ### Section 1: Formal $q$-Shifted Factorials and Invertibility in `R⟦X⟧` -/

private theorem constantCoeff_X_pow_of_pos {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ r) = 0 := by
  rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]

/-- For `1 ≤ r`, the finite $q$-shifted factorial `(X^r; X^s)_k` in `R⟦X⟧` has constant
coefficient `1`. -/
theorem constantCoeff_qPochhammer_X_pow {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (s k : ℕ) :
    PowerSeries.constantCoeff
      (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r) (PowerSeries.X ^ s) k) = 1 := by
  rw [TauCeti.qPochhammer_def, map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [map_sub, map_one, map_mul, constantCoeff_X_pow_of_pos hr, zero_mul, sub_zero]

/-- For `1 ≤ r`, the finite $q$-shifted factorial `(X^r; X^s)_k` is a unit in `R⟦X⟧`. -/
theorem isUnit_qPochhammer_X_pow {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (s k : ℕ) :
    IsUnit (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r) (PowerSeries.X ^ s) k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qPochhammer_X_pow hr]
  exact isUnit_one

private theorem isUnit_qPochhammer_X {R : Type*} [CommRing R] (k : ℕ) :
    IsUnit (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k) := by
  simpa only [pow_one] using isUnit_qPochhammer_X_pow (R := R) le_rfl 1 k

private theorem isUnit_one_sub_X_pow {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    IsUnit ((1 : R⟦X⟧) - PowerSeries.X ^ r) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, constantCoeff_X_pow_of_pos hr,
    sub_zero]
  exact isUnit_one

/-- Formal infinite $q$-shifted factorial $(a; q)_\infty = \prod_{j=0}^\infty (1 - a q^j)$ in
`R⟦X⟧`, evaluated in the coefficientwise product topology over the discrete topology on `R`. -/
noncomputable def qShiftedInf {R : Type*} [CommRing R] (a q : R⟦X⟧) : R⟦X⟧ :=
  let _ : TopologicalSpace R := ⊥
  ∏' j : ℕ, (1 - a * q ^ j)

/-- Definitional unfolding of `qShiftedInf`. -/
theorem qShiftedInf_def {R : Type*} [CommRing R] (a q : R⟦X⟧) :
    qShiftedInf a q =
      (let _ : TopologicalSpace R := ⊥
       ∏' j : ℕ, (1 - a * q ^ j)) :=
  rfl

private theorem qShiftedInf_int_eq (a q : ℤ⟦X⟧) :
    qShiftedInf a q = ∏' j : ℕ, (1 - a * q ^ j) :=
  rfl

private theorem multipliable_one_sub_mul_X_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    (a : R⟦X⟧) {s : ℕ} (hs : 1 ≤ s) :
    Multipliable fun j : ℕ ↦ (1 : R⟦X⟧) - a * ((PowerSeries.X : R⟦X⟧) ^ s) ^ j := by
  nontriviality R
  simp_rw [sub_eq_add_neg]
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro j hj
  rw [PowerSeries.order_neg, ← pow_mul]
  have hord : ((s * j : ℕ) : ENat) ≤ (a * (PowerSeries.X : R⟦X⟧) ^ (s * j)).order := by
    calc ((s * j : ℕ) : ENat)
      _ = 0 + ((PowerSeries.X : R⟦X⟧) ^ (s * j)).order := by
        rw [zero_add, PowerSeries.order_X_pow]
      _ ≤ a.order + ((PowerSeries.X : R⟦X⟧) ^ (s * j)).order :=
        add_le_add (OrderBot.bot_le _) le_rfl
      _ ≤ (a * (PowerSeries.X : R⟦X⟧) ^ (s * j)).order := PowerSeries.le_order_mul _ _
  refine lt_of_lt_of_le ?_ hord
  exact_mod_cast (by nlinarith : n < s * j)

/-- For `1 ≤ r` and `1 ≤ s`, the formal infinite $q$-shifted factorial `(X^r; X^s)_∞` in `R⟦X⟧`
has constant coefficient `1`. -/
theorem constantCoeff_qShiftedInf_X_pow {R : Type*} [CommRing R] {r s : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) :
    PowerSeries.constantCoeff
      (qShiftedInf ((PowerSeries.X : R⟦X⟧) ^ r) (PowerSeries.X ^ s)) = 1 := by
  rw [qShiftedInf_def]
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hmult := multipliable_one_sub_mul_X_pow ((PowerSeries.X : R⟦X⟧) ^ r) hs
  rw [hmult.map_tprod (PowerSeries.constantCoeff (R := R))
    (PowerSeries.WithPiTopology.continuous_constantCoeff R)]
  have hterm : ∀ j : ℕ,
      PowerSeries.constantCoeff
        ((1 : R⟦X⟧) - PowerSeries.X ^ r * (PowerSeries.X ^ s) ^ j) = 1 := fun j ↦ by
    rw [map_sub, map_one, map_mul, constantCoeff_X_pow_of_pos hr, zero_mul, sub_zero]
  simp_rw [hterm, tprod_one]

/-- For `1 ≤ r` and `1 ≤ s`, the formal infinite $q$-shifted factorial `(X^r; X^s)_∞` is a unit
in `R⟦X⟧`. -/
theorem isUnit_qShiftedInf_X_pow {R : Type*} [CommRing R] {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    IsUnit (qShiftedInf ((PowerSeries.X : R⟦X⟧) ^ r) (PowerSeries.X ^ s)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qShiftedInf_X_pow hr hs]
  exact isUnit_one

private theorem isUnit_qShiftedInf_X {R : Type*} [CommRing R] :
    IsUnit (qShiftedInf (PowerSeries.X : R⟦X⟧) PowerSeries.X) := by
  simpa only [pow_one] using isUnit_qShiftedInf_X_pow (R := R) le_rfl le_rfl

/-- Finite-prefix shift factorization
$(X^r; X^s)_\infty = (X^r; X^s)_k (X^{r + s k}; X^s)_\infty$ in `R⟦X⟧` for `1 ≤ r` and `1 ≤ s`. -/
theorem qShiftedInf_X_pow_eq_qPochhammer_mul {R : Type*} [CommRing R] {r s : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) (k : ℕ) :
    qShiftedInf ((PowerSeries.X : R⟦X⟧) ^ r) (PowerSeries.X ^ s) =
      TauCeti.qPochhammer (PowerSeries.X ^ r) (PowerSeries.X ^ s) k *
        qShiftedInf (PowerSeries.X ^ (r + s * k)) (PowerSeries.X ^ s) := by
  have hr_eq : r - 1 + 1 = r := Nat.sub_add_cancel hr
  rw [← hr_eq, qShiftedInf_def, qShiftedInf_def, TauCeti.qPochhammer_def]
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have htail : HasProd
      (fun j : ℕ ↦ (1 : R⟦X⟧) - PowerSeries.X ^ (r - 1 + 1) * (PowerSeries.X ^ s) ^ (j + k))
      (∏' j : ℕ,
        ((1 : R⟦X⟧) - PowerSeries.X ^ (r - 1 + 1 + s * k) * (PowerSeries.X ^ s) ^ j)) := by
    have hm := multipliable_one_sub_mul_X_pow ((PowerSeries.X : R⟦X⟧) ^ (r - 1 + 1 + s * k)) hs
    convert hm.hasProd using 1
    ext j
    have hexp : r - 1 + 1 + s * (j + k) = r - 1 + 1 + s * k + s * j := by ring
    rw [← pow_mul, ← pow_add, hexp, pow_add, pow_mul]
  exact htail.prod_range_mul.tprod_eq

private theorem map_qShiftedInf_X_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    PowerSeries.map φ (qShiftedInf ((PowerSeries.X : R⟦X⟧) ^ r) (PowerSeries.X ^ s)) =
      qShiftedInf ((PowerSeries.X : S⟦X⟧) ^ r) (PowerSeries.X ^ s) := by
  rw [qShiftedInf_def, qShiftedInf_def]
  let _ : TopologicalSpace R := ⊥
  let _ : TopologicalSpace S := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have _ : DiscreteTopology S := ⟨rfl⟩
  have hcont : Continuous (PowerSeries.map φ) := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    have hc : Continuous (fun g : R⟦X⟧ ↦ φ (PowerSeries.coeff d g)) :=
      (continuous_bot (α := R) (f := φ)).comp (PowerSeries.WithPiTopology.continuous_coeff R d)
    simpa only [PowerSeries.coeff_map] using hc.tendsto f
  have hm := multipliable_one_sub_mul_X_pow ((PowerSeries.X : R⟦X⟧) ^ r) hs
  rw [hm.map_tprod (PowerSeries.map φ) hcont]
  refine tprod_congr fun j ↦ ?_
  simp [PowerSeries.map_X]

/-! ### Section 2: Madhyastha's Formal $q$-Series Identity -/

/-- Madhyastha's formal $q$-series identity in `R⟦X⟧`:
$\frac{X^{2k}}{(X^2; X^2)_k} \frac{(X^2; X^2)_\infty}{(X; X)_\infty}
= \frac{X^{2k}}{(X; X)_k} \frac{(X^{2(k+1)}; X^2)_\infty}{(X^{k+1}; X)_\infty}$. -/
theorem madhyastha_qseries_identity (R : Type*) [CommRing R] (k : ℕ) :
    ((PowerSeries.X : R⟦X⟧) ^ (2 * k) *
        Ring.inverse (TauCeti.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) k)) *
      (qShiftedInf (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) *
        Ring.inverse (qShiftedInf PowerSeries.X PowerSeries.X)) =
    ((PowerSeries.X : R⟦X⟧) ^ (2 * k) *
        Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X k)) *
      (qShiftedInf (PowerSeries.X ^ (2 * (k + 1))) (PowerSeries.X ^ 2) *
        Ring.inverse (qShiftedInf (PowerSeries.X ^ (k + 1)) PowerSeries.X)) := by
  set X : R⟦X⟧ := PowerSeries.X
  have hu₁ : IsUnit (TauCeti.qPochhammer (X ^ 2) (X ^ 2) k) :=
    isUnit_qPochhammer_X_pow (by omega) 2 k
  have hu₂ : IsUnit (TauCeti.qPochhammer X X k) := isUnit_qPochhammer_X k
  have hsplit₁ : qShiftedInf (X ^ 2) (X ^ 2) =
      TauCeti.qPochhammer (X ^ 2) (X ^ 2) k * qShiftedInf (X ^ (2 * (k + 1))) (X ^ 2) := by
    have h := qShiftedInf_X_pow_eq_qPochhammer_mul (R := R) (r := 2) (s := 2)
      (by omega) (by omega) k
    have hexp : 2 + 2 * k = 2 * (k + 1) := by ring
    rwa [hexp] at h
  have hsplit₂ : qShiftedInf X X =
      TauCeti.qPochhammer X X k * qShiftedInf (X ^ (k + 1)) X := by
    have h := qShiftedInf_X_pow_eq_qPochhammer_mul (R := R) (r := 1) (s := 1)
      le_rfl le_rfl k
    have hexp : 1 + 1 * k = k + 1 := by ring
    simpa only [pow_one, hexp] using h
  rw [hsplit₁, hsplit₂, Ring.inverse_mul (Or.inl hu₂)]
  have hcancel := Ring.inverse_mul_cancel _ hu₁
  linear_combination
    ((X ^ (2 * k) * Ring.inverse (TauCeti.qPochhammer X X k)) *
      (qShiftedInf (X ^ (2 * (k + 1))) (X ^ 2) *
        Ring.inverse (qShiftedInf (X ^ (k + 1)) X))) * hcancel

/-- Over a field `K`, the coerced finite $q$-shifted factorial `(X^r; X^s)_k` (`1 ≤ r`) is
nonzero in `LaurentSeries K`. -/
theorem coe_qPochhammer_X_pow_ne_zero {K : Type*} [Field K] {r : ℕ} (hr : 1 ≤ r) (s k : ℕ) :
    ((TauCeti.qPochhammer ((PowerSeries.X : K⟦X⟧) ^ r) (PowerSeries.X ^ s) k : K⟦X⟧) :
        LaurentSeries K) ≠ 0 :=
  ((isUnit_qPochhammer_X_pow (R := K) hr s k).map (HahnSeries.ofPowerSeries ℤ K)).ne_zero

private theorem coe_qPochhammer_X_ne_zero {K : Type*} [Field K] (k : ℕ) :
    ((TauCeti.qPochhammer (PowerSeries.X : K⟦X⟧) PowerSeries.X k : K⟦X⟧) :
        LaurentSeries K) ≠ 0 := by
  simpa only [pow_one] using coe_qPochhammer_X_pow_ne_zero (K := K) le_rfl 1 k

/-- Over a field `K`, the coerced infinite $q$-shifted factorial `(X^r; X^s)_∞` (`1 ≤ r`, `1 ≤ s`)
is nonzero in `LaurentSeries K`. -/
theorem coe_qShiftedInf_X_pow_ne_zero {K : Type*} [Field K] {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ((qShiftedInf ((PowerSeries.X : K⟦X⟧) ^ r) (PowerSeries.X ^ s) : K⟦X⟧) :
        LaurentSeries K) ≠ 0 :=
  ((isUnit_qShiftedInf_X_pow (R := K) hr hs).map (HahnSeries.ofPowerSeries ℤ K)).ne_zero

/-- Over a field `K`, the coerced infinite $q$-shifted factorial `(X; X)_∞` is nonzero in
`LaurentSeries K`. -/
theorem coe_qShiftedInf_X_ne_zero {K : Type*} [Field K] :
    ((qShiftedInf (PowerSeries.X : K⟦X⟧) PowerSeries.X : K⟦X⟧) : LaurentSeries K) ≠ 0 := by
  simpa only [pow_one] using coe_qShiftedInf_X_pow_ne_zero (K := K) le_rfl le_rfl

private theorem ofPowerSeries_mul_ringInverse {K : Type*} [Field K] (a : K⟦X⟧) {u : K⟦X⟧}
    (hu : IsUnit u) :
    HahnSeries.ofPowerSeries ℤ K (a * Ring.inverse u) =
      HahnSeries.ofPowerSeries ℤ K a / HahnSeries.ofPowerSeries ℤ K u := by
  rw [map_mul, hu.map_ringInverse (HahnSeries.ofPowerSeries ℤ K), Ring.inverse_eq_inv,
    div_eq_mul_inv]

private theorem ofPowerSeries_ringInverse {K : Type*} [Field K] {u : K⟦X⟧} (hu : IsUnit u) :
    HahnSeries.ofPowerSeries ℤ K (Ring.inverse u) = 1 / HahnSeries.ofPowerSeries ℤ K u := by
  simpa only [one_mul, map_one] using ofPowerSeries_mul_ringInverse (1 : K⟦X⟧) hu

/-- Madhyastha's $q$-series identity stated with field division `/` in `LaurentSeries K`. -/
theorem madhyastha_laurentSeries_identity (K : Type*) [Field K] (k : ℕ) :
    ((((PowerSeries.X : K⟦X⟧) ^ (2 * k) : K⟦X⟧) : LaurentSeries K) /
        (TauCeti.qPochhammer ((PowerSeries.X : K⟦X⟧) ^ 2) (PowerSeries.X ^ 2) k : K⟦X⟧)) *
      ((qShiftedInf ((PowerSeries.X : K⟦X⟧) ^ 2) (PowerSeries.X ^ 2) : K⟦X⟧) /
        (qShiftedInf (PowerSeries.X : K⟦X⟧) PowerSeries.X : K⟦X⟧)) =
    ((((PowerSeries.X : K⟦X⟧) ^ (2 * k) : K⟦X⟧) : LaurentSeries K) /
        (TauCeti.qPochhammer (PowerSeries.X : K⟦X⟧) PowerSeries.X k : K⟦X⟧)) *
      ((qShiftedInf ((PowerSeries.X : K⟦X⟧) ^ (2 * (k + 1))) (PowerSeries.X ^ 2) : K⟦X⟧) /
        (qShiftedInf ((PowerSeries.X : K⟦X⟧) ^ (k + 1)) PowerSeries.X : K⟦X⟧)) := by
  let φ := HahnSeries.ofPowerSeries ℤ K
  have hu1 : IsUnit (TauCeti.qPochhammer ((PowerSeries.X : K⟦X⟧) ^ 2) (PowerSeries.X ^ 2) k) :=
    isUnit_qPochhammer_X_pow (by omega) 2 k
  have hu4 : IsUnit (qShiftedInf ((PowerSeries.X : K⟦X⟧) ^ (k + 1)) PowerSeries.X) := by
    simpa only [pow_one] using isUnit_qShiftedInf_X_pow (R := K) (by omega) le_rfl
  have hlhs := φ.map_mul
    ((PowerSeries.X : K⟦X⟧) ^ (2 * k) *
      Ring.inverse (TauCeti.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) k))
    (qShiftedInf (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) *
      Ring.inverse (qShiftedInf PowerSeries.X PowerSeries.X))
  have hrhs := φ.map_mul
    ((PowerSeries.X : K⟦X⟧) ^ (2 * k) *
      Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X k))
    (qShiftedInf (PowerSeries.X ^ (2 * (k + 1))) (PowerSeries.X ^ 2) *
      Ring.inverse (qShiftedInf (PowerSeries.X ^ (k + 1)) PowerSeries.X))
  rw [ofPowerSeries_mul_ringInverse _ hu1,
    ofPowerSeries_mul_ringInverse _ isUnit_qShiftedInf_X] at hlhs
  rw [ofPowerSeries_mul_ringInverse _ (isUnit_qPochhammer_X k),
    ofPowerSeries_mul_ringInverse _ hu4] at hrhs
  exact hlhs.symm.trans ((congrArg φ (madhyastha_qseries_identity K k)).trans hrhs)

/-! ### Section 3: Finite-Bound $q$-Series Identity -/

/-- Finite $q$-shifted factorial shift factorization
$(q^d; q^d)_k = (q^d; q^d)_m (q^{d(m+1)}; q^d)_{k-m}$ for `m < k`. -/
theorem qPochhammer_pow_split_of_lt {R : Type*} [CommRing R] (q : R) {d m k : ℕ} (hmk : m < k) :
    TauCeti.qPochhammer (q ^ d) (q ^ d) k =
      TauCeti.qPochhammer (q ^ d) (q ^ d) m *
        TauCeti.qPochhammer (q ^ (d * (m + 1))) (q ^ d) (k - m) := by
  have hk : m + (k - m) = k := Nat.add_sub_of_le hmk.le
  conv_lhs => rw [← hk]
  rw [TauCeti.qPochhammer_add, ← pow_mul, ← pow_add, show d + d * m = d * (m + 1) by ring]

/-- Finite $q$-shifted factorial shift factorization
$(q^d; q^d)_m = (q^d; q^d)_k (q^{d(k+1)}; q^d)_{m-k}$ for `k ≤ m`. -/
theorem qPochhammer_pow_split_of_le {R : Type*} [CommRing R] (q : R) {d m k : ℕ} (hkm : k ≤ m) :
    TauCeti.qPochhammer (q ^ d) (q ^ d) m =
      TauCeti.qPochhammer (q ^ d) (q ^ d) k *
        TauCeti.qPochhammer (q ^ (d * (k + 1))) (q ^ d) (m - k) := by
  have hm : k + (m - k) = m := Nat.add_sub_of_le hkm
  conv_lhs => rw [← hm]
  rw [TauCeti.qPochhammer_add, ← pow_mul, ← pow_add, show d + d * k = d * (k + 1) by ring]

/-- Three-way finite $q$-shifted factorial factorization
$(q; q)_{dm} = (q; q)_k (q^{k+1}; q)_{m-k} (q^{m+1}; q)_{md - m}$ for `1 ≤ d` and `k ≤ m`. -/
theorem qPochhammer_self_split_three {R : Type*} [CommRing R] (q : R) {d m k : ℕ} (hd : 1 ≤ d)
    (hkm : k ≤ m) :
    TauCeti.qPochhammer q q (d * m) =
      TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (k + 1)) q (m - k) *
        TauCeti.qPochhammer (q ^ (m + 1)) q (m * d - m) := by
  have hmd : m + (m * d - m) = d * m :=
    (Nat.add_sub_of_le (Nat.le_mul_of_pos_right m hd)).trans (mul_comm m d)
  have hmk : k + (m - k) = m := Nat.add_sub_of_le hkm
  have h1 : TauCeti.qPochhammer q q (d * m) =
      TauCeti.qPochhammer q q m * TauCeti.qPochhammer (q ^ (m + 1)) q (m * d - m) := by
    conv_lhs => rw [← hmd]
    rw [TauCeti.qPochhammer_add, ← pow_succ']
  have h2 : TauCeti.qPochhammer q q m =
      TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (k + 1)) q (m - k) := by
    conv_lhs => rw [← hmk]
    rw [TauCeti.qPochhammer_add, ← pow_succ']
  rw [h1, h2]

/-- Left-hand side $\frac{X^{dk}}{(X^d; X^d)_k} \frac{(X^d; X^d)_m}{(X; X)_{dm}}$ of the
finite-bound $q$-series identity in `R⟦X⟧`. -/
noncomputable def finSeriesLHS (R : Type*) [CommRing R] (k d m : ℕ) : R⟦X⟧ :=
  ((PowerSeries.X : R⟦X⟧) ^ (d * k) *
      Ring.inverse (TauCeti.qPochhammer (PowerSeries.X ^ d) (PowerSeries.X ^ d) k)) *
    (TauCeti.qPochhammer (PowerSeries.X ^ d) (PowerSeries.X ^ d) m *
      Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X (d * m)))

/-- Definitional unfolding of `finSeriesLHS`. -/
theorem finSeriesLHS_def (R : Type*) [CommRing R] (k d m : ℕ) :
    finSeriesLHS R k d m =
      ((PowerSeries.X : R⟦X⟧) ^ (d * k) *
          Ring.inverse (TauCeti.qPochhammer (PowerSeries.X ^ d) (PowerSeries.X ^ d) k)) *
        (TauCeti.qPochhammer (PowerSeries.X ^ d) (PowerSeries.X ^ d) m *
          Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X (d * m))) :=
  rfl

/-- Piecewise right-hand side of the finite-bound $q$-series identity in `R⟦X⟧`:
- when `m < k`, $\frac{X^{kd}}{(X^{d(m+1)}; X^d)_{k-m}} \frac{1}{(X; X)_{md}}$;
- when `k ≤ m`,
  $\frac{X^{kd}}{(X; X)_k} \frac{(X^{d(k+1)}; X^d)_{m-k}}{(X^{k+1}; X)_{m-k}}
   \frac{1}{(X^{m+1}; X)_{md - m}}$. -/
noncomputable def finSeriesRHS (R : Type*) [CommRing R] (k d m : ℕ) : R⟦X⟧ :=
  if m < k then
    ((PowerSeries.X : R⟦X⟧) ^ (k * d) *
        Ring.inverse
          (TauCeti.qPochhammer (PowerSeries.X ^ (d * (m + 1))) (PowerSeries.X ^ d) (k - m))) *
      Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X (m * d))
  else
    ((PowerSeries.X : R⟦X⟧) ^ (k * d) *
        Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X k)) *
      (TauCeti.qPochhammer (PowerSeries.X ^ (d * (k + 1))) (PowerSeries.X ^ d) (m - k) *
        Ring.inverse (TauCeti.qPochhammer (PowerSeries.X ^ (k + 1)) PowerSeries.X (m - k))) *
      Ring.inverse (TauCeti.qPochhammer (PowerSeries.X ^ (m + 1)) PowerSeries.X (m * d - m))

/-- Definitional unfolding of `finSeriesRHS`. -/
theorem finSeriesRHS_def (R : Type*) [CommRing R] (k d m : ℕ) :
    finSeriesRHS R k d m =
      if m < k then
        ((PowerSeries.X : R⟦X⟧) ^ (k * d) *
            Ring.inverse
              (TauCeti.qPochhammer (PowerSeries.X ^ (d * (m + 1))) (PowerSeries.X ^ d) (k - m))) *
          Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X (m * d))
      else
        ((PowerSeries.X : R⟦X⟧) ^ (k * d) *
            Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X k)) *
          (TauCeti.qPochhammer (PowerSeries.X ^ (d * (k + 1))) (PowerSeries.X ^ d) (m - k) *
            Ring.inverse (TauCeti.qPochhammer (PowerSeries.X ^ (k + 1)) PowerSeries.X (m - k))) *
          Ring.inverse
            (TauCeti.qPochhammer (PowerSeries.X ^ (m + 1)) PowerSeries.X (m * d - m)) :=
  rfl

/-- Evaluation of `finSeriesRHS` in the regime `m < k`. -/
theorem finSeriesRHS_of_lt (R : Type*) [CommRing R] {k d m : ℕ} (hmk : m < k) :
    finSeriesRHS R k d m =
      ((PowerSeries.X : R⟦X⟧) ^ (k * d) *
          Ring.inverse
            (TauCeti.qPochhammer (PowerSeries.X ^ (d * (m + 1))) (PowerSeries.X ^ d) (k - m))) *
        Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X (m * d)) := by
  rw [finSeriesRHS_def, ite_eq_left hmk]

/-- Evaluation of `finSeriesRHS` in the regime `k ≤ m`. -/
theorem finSeriesRHS_of_le (R : Type*) [CommRing R] {k d m : ℕ} (hkm : k ≤ m) :
    finSeriesRHS R k d m =
      ((PowerSeries.X : R⟦X⟧) ^ (k * d) *
          Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X k)) *
        (TauCeti.qPochhammer (PowerSeries.X ^ (d * (k + 1))) (PowerSeries.X ^ d) (m - k) *
          Ring.inverse (TauCeti.qPochhammer (PowerSeries.X ^ (k + 1)) PowerSeries.X (m - k))) *
        Ring.inverse (TauCeti.qPochhammer (PowerSeries.X ^ (m + 1)) PowerSeries.X (m * d - m)) := by
  rw [finSeriesRHS_def, ite_eq_right (not_lt_of_ge hkm)]

/-- Finite-bound formal $q$-series identity in `R⟦X⟧` equating `finSeriesLHS R k d m` with
`finSeriesRHS R k d m` for `1 ≤ d`. -/
theorem finSeriesLHS_eq_finSeriesRHS (R : Type*) [CommRing R] (k : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (m : ℕ) :
    finSeriesLHS R k d m = finSeriesRHS R k d m := by
  set X : R⟦X⟧ := PowerSeries.X
  by_cases hmk : m < k
  · rw [finSeriesLHS_def, finSeriesRHS_of_lt R hmk, qPochhammer_pow_split_of_lt X hmk]
    have hu_m : IsUnit (TauCeti.qPochhammer (X ^ d) (X ^ d) m) :=
      isUnit_qPochhammer_X_pow hd d m
    rw [Ring.inverse_mul (Or.inl hu_m), mul_comm d k, mul_comm d m]
    have hcancel := Ring.inverse_mul_cancel _ hu_m
    linear_combination
      ((X ^ (k * d) * Ring.inverse (TauCeti.qPochhammer (X ^ (d * (m + 1))) (X ^ d) (k - m))) *
        Ring.inverse (TauCeti.qPochhammer X X (m * d))) * hcancel
  · have hkm : k ≤ m := Nat.le_of_not_gt hmk
    rw [finSeriesLHS_def, finSeriesRHS_of_le R hkm, qPochhammer_pow_split_of_le X hkm,
      qPochhammer_self_split_three X hd hkm]
    have hu_dk : IsUnit (TauCeti.qPochhammer (X ^ d) (X ^ d) k) :=
      isUnit_qPochhammer_X_pow hd d k
    have hu_k : IsUnit (TauCeti.qPochhammer X X k) := isUnit_qPochhammer_X k
    have hu_mk : IsUnit (TauCeti.qPochhammer (X ^ (k + 1)) X (m - k)) := by
      simpa only [pow_one] using isUnit_qPochhammer_X_pow (R := R) (by omega) 1 (m - k)
    rw [Ring.inverse_mul (Or.inl (hu_k.mul hu_mk)), Ring.inverse_mul (Or.inl hu_k),
      mul_comm d k]
    have hcancel := Ring.inverse_mul_cancel _ hu_dk
    linear_combination
      (((X ^ (k * d) * Ring.inverse (TauCeti.qPochhammer X X k)) *
        (TauCeti.qPochhammer (X ^ (d * (k + 1))) (X ^ d) (m - k) *
          Ring.inverse (TauCeti.qPochhammer (X ^ (k + 1)) X (m - k))) *
        Ring.inverse (TauCeti.qPochhammer (X ^ (m + 1)) X (m * d - m)))) * hcancel

private theorem coe_qPochhammer_X_pow_X_ne_zero {K : Type*} [Field K] {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ((TauCeti.qPochhammer ((PowerSeries.X : K⟦X⟧) ^ r) PowerSeries.X n : K⟦X⟧) :
        LaurentSeries K) ≠ 0 := by
  simpa only [pow_one] using coe_qPochhammer_X_pow_ne_zero (K := K) hr 1 n

/-- Finite-bound $q$-series identity stated with field division `/` in `LaurentSeries K` for
`1 ≤ d`. -/
theorem finLaurentSeries_identity (K : Type*) [Field K] (k : ℕ) {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ((((PowerSeries.X : K⟦X⟧) ^ (d * k) : K⟦X⟧) : LaurentSeries K) /
        (TauCeti.qPochhammer ((PowerSeries.X : K⟦X⟧) ^ d) (PowerSeries.X ^ d) k : K⟦X⟧)) *
      ((TauCeti.qPochhammer ((PowerSeries.X : K⟦X⟧) ^ d) (PowerSeries.X ^ d) m : K⟦X⟧) /
        (TauCeti.qPochhammer (PowerSeries.X : K⟦X⟧) PowerSeries.X (d * m) : K⟦X⟧)) =
    if m < k then
      ((((PowerSeries.X : K⟦X⟧) ^ (k * d) : K⟦X⟧) : LaurentSeries K) /
          (TauCeti.qPochhammer ((PowerSeries.X : K⟦X⟧) ^ (d * (m + 1)))
            (PowerSeries.X ^ d) (k - m) : K⟦X⟧)) *
        (1 / (TauCeti.qPochhammer (PowerSeries.X : K⟦X⟧) PowerSeries.X (m * d) : K⟦X⟧))
    else
      ((((PowerSeries.X : K⟦X⟧) ^ (k * d) : K⟦X⟧) : LaurentSeries K) /
          (TauCeti.qPochhammer (PowerSeries.X : K⟦X⟧) PowerSeries.X k : K⟦X⟧)) *
        ((TauCeti.qPochhammer ((PowerSeries.X : K⟦X⟧) ^ (d * (k + 1)))
            (PowerSeries.X ^ d) (m - k) : K⟦X⟧) /
          (TauCeti.qPochhammer ((PowerSeries.X : K⟦X⟧) ^ (k + 1))
            PowerSeries.X (m - k) : K⟦X⟧)) *
        (1 / (TauCeti.qPochhammer ((PowerSeries.X : K⟦X⟧) ^ (m + 1))
          PowerSeries.X (m * d - m) : K⟦X⟧)) := by
  let φ := HahnSeries.ofPowerSeries ℤ K
  have hlhs :
      (φ (PowerSeries.X ^ (d * k)) /
          φ (TauCeti.qPochhammer (PowerSeries.X ^ d) (PowerSeries.X ^ d) k)) *
        (φ (TauCeti.qPochhammer (PowerSeries.X ^ d) (PowerSeries.X ^ d) m) /
          φ (TauCeti.qPochhammer PowerSeries.X PowerSeries.X (d * m))) =
      φ (finSeriesLHS K k d m) := by
    rw [finSeriesLHS_def, φ.map_mul,
      ofPowerSeries_mul_ringInverse _ (isUnit_qPochhammer_X_pow hd d k),
      ofPowerSeries_mul_ringInverse _ (isUnit_qPochhammer_X (d * m))]
  change (φ (PowerSeries.X ^ (d * k)) /
        φ (TauCeti.qPochhammer (PowerSeries.X ^ d) (PowerSeries.X ^ d) k)) *
      (φ (TauCeti.qPochhammer (PowerSeries.X ^ d) (PowerSeries.X ^ d) m) /
        φ (TauCeti.qPochhammer PowerSeries.X PowerSeries.X (d * m))) = _
  rw [hlhs, finSeriesLHS_eq_finSeriesRHS K k hd m]
  by_cases hmk : m < k
  · rw [finSeriesRHS_of_lt K hmk, ite_eq_left hmk, φ.map_mul,
      ofPowerSeries_mul_ringInverse _
        (isUnit_qPochhammer_X_pow (Nat.mul_pos hd (Nat.succ_pos m)) d (k - m)),
      ofPowerSeries_ringInverse (isUnit_qPochhammer_X (m * d))]
  · have huk1 : IsUnit
        (TauCeti.qPochhammer ((PowerSeries.X : K⟦X⟧) ^ (k + 1)) PowerSeries.X (m - k)) := by
      simpa only [pow_one] using isUnit_qPochhammer_X_pow (R := K) (by omega) 1 (m - k)
    have hum1 : IsUnit
        (TauCeti.qPochhammer ((PowerSeries.X : K⟦X⟧) ^ (m + 1)) PowerSeries.X (m * d - m)) := by
      simpa only [pow_one] using isUnit_qPochhammer_X_pow (R := K) (by omega) 1 (m * d - m)
    rw [finSeriesRHS_of_le K (Nat.le_of_not_gt hmk), ite_eq_right hmk, φ.map_mul, φ.map_mul,
      ofPowerSeries_mul_ringInverse _ (isUnit_qPochhammer_X k),
      ofPowerSeries_mul_ringInverse _ huk1, ofPowerSeries_ringInverse hum1]

/-! ### Section 4: Generating-Function Enumeration and Partition Equinumerosity Proofs -/

private theorem ringInverse_prod {S ι : Type*} [CommRing S] (s : Finset ι) (f : ι → S)
    (hf : ∀ i ∈ s, IsUnit (f i)) :
    Ring.inverse (∏ i ∈ s, f i) = ∏ i ∈ s, Ring.inverse (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Ring.inverse_mul (Or.inl (hf a (Finset.mem_insert_self a s))), mul_comm,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem prod_ringInverse_one_sub_X_pow {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (s m : ℕ) :
    (∏ j ∈ Finset.range m,
        Ring.inverse ((1 : R⟦X⟧) - PowerSeries.X ^ r * (PowerSeries.X ^ s) ^ j)) =
      Ring.inverse (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r) (PowerSeries.X ^ s) m) := by
  rw [TauCeti.qPochhammer_def, ringInverse_prod]
  intro j _
  have hexp : (PowerSeries.X : R⟦X⟧) ^ r * (PowerSeries.X ^ s) ^ j =
      PowerSeries.X ^ (r + s * j) := by rw [← pow_mul, ← pow_add]
  rw [hexp]
  exact isUnit_one_sub_X_pow (by omega)

private theorem prod_range_mul_ite_dvd {M : Type*} [CommMonoid M] {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (g : ℕ → M) :
    (∏ i ∈ Finset.range (d * m), if d ∣ i + 1 then g (i + 1) else 1) =
      ∏ t ∈ Finset.range m, g (d * (t + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdm : d * (m + 1) = d * m + d := by ring
    rw [hdm, Finset.prod_range_add, ih, Finset.prod_range_succ]
    congr 1
    rw [Finset.prod_eq_single (d - 1)]
    · have hsub : d * m + (d - 1) + 1 = d * (m + 1) := by omega
      rw [hsub, ite_eq_left (dvd_mul_right d (m + 1))]
    · intro u hu hne
      rw [Finset.mem_range] at hu
      have hndvd : ¬ d ∣ d * m + u + 1 := by
        rw [show d * m + u + 1 = d * m + (u + 1) by omega, Nat.dvd_add_right ⟨m, rfl⟩]
        exact fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega
      exact ite_eq_right hndvd
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

private def countPredSet (n : ℕ) (P : ℕ → ℕ → Prop) [∀ i c, Decidable (P i c)] :
    Finset n.Partition :=
  Finset.univ.filter fun p ↦ ∀ i ∈ p.parts, P i (p.parts.count i)

private theorem hasProd_powerSeriesMk_countPredSet
    (P : ℕ → ℕ → Prop) [∀ i c, Decidable (P i c)] :
    HasProd
      (fun i : ℕ ↦
        (1 : ℤ⟦X⟧) +
          ∑' j : ℕ, (if P (i + 1) (j + 1) then (1 : ℤ) else 0) •
            (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))
      (PowerSeries.mk fun n ↦ (#(countPredSet n P) : ℤ)) := by
  have heq : (PowerSeries.mk fun n ↦ (#(countPredSet n P) : ℤ)) =
      Nat.Partition.genFun (fun i c ↦ if P i c then (1 : ℤ) else 0) := by
    rw [Nat.Partition.genFun]
    congr 1; ext n
    rw [countPredSet, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    have hprod : (∏ a ∈ p.parts.toFinset, if P a (p.parts.toFinsupp a) then (1 : ℤ) else 0) =
        ∏ a ∈ p.parts.toFinset, if P a (p.parts.count a) then 1 else 0 :=
      Finset.prod_congr rfl fun a _ ↦ by rw [Multiset.toFinsupp_apply]
    rw [hprod, Finset.prod_boole]
    simp [Multiset.mem_toFinset]
  rw [heq]
  exact Nat.Partition.hasProd_genFun (fun i c ↦ if P i c then (1 : ℤ) else 0)

private theorem genFunFactor_false (i : ℕ) :
    ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (0 : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) = 1 := by
  simp

private theorem genFunFactor_true (i : ℕ) :
    ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
      Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1)) := by
  have hu : IsUnit ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1)) := isUnit_one_sub_X_pow (by omega)
  have hgeom : (∑' j : ℕ, ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ j) *
      (1 - PowerSeries.X ^ (i + 1)) = 1 :=
    PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
      (constantCoeff_X_pow_of_pos (by omega))
  have hs : Summable fun j : ℕ ↦ ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ j :=
    PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
      (constantCoeff_X_pow_of_pos (by omega))
  have hsum : ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
      ∑' j : ℕ, ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ j := by
    rw [hs.tsum_eq_zero_add]
    simp_rw [pow_zero, one_smul, pow_mul]
  rw [hsum]
  calc (∑' j : ℕ, ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ j)
      = (∑' j : ℕ, ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ j) *
          ((1 - PowerSeries.X ^ (i + 1)) * Ring.inverse (1 - PowerSeries.X ^ (i + 1))) := by
        rw [Ring.mul_inverse_cancel _ hu, mul_one]
    _ = Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1)) := by
        rw [← mul_assoc, hgeom, one_mul]

private theorem genFunFactor_lt {d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    ((1 : ℤ⟦X⟧) +
        ∑' j : ℕ, (if j + 1 < d then (1 : ℤ) else 0) •
          (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (d * (i + 1))) *
        Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1)) := by
  have hu : IsUnit ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1)) := isUnit_one_sub_X_pow (by omega)
  have hfin : ((1 : ℤ⟦X⟧) +
      ∑' j : ℕ, (if j + 1 < d then (1 : ℤ) else 0) •
        (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
      ∑ j ∈ Finset.range d, ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ j := by
    rw [Finset.sum_range_eq_add_Ico _ hd, Finset.sum_Ico_eq_sum_range, pow_zero]
    congr 1
    rw [tsum_eq_sum (s := Finset.range (d - 1))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [ite_eq_left (by omega), one_smul, add_comm 1 j, pow_mul]
    · intro j hj
      rw [Finset.mem_range, not_lt] at hj
      rw [ite_eq_right (by omega), zero_smul]
  rw [hfin]
  have hgeom : (∑ j ∈ Finset.range d, ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ j) *
      (1 - PowerSeries.X ^ (i + 1)) = 1 - PowerSeries.X ^ (d * (i + 1)) := by
    simpa only [← pow_mul, mul_comm (i + 1) d] using
      geom_sum_mul_neg ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) d
  calc (∑ j ∈ Finset.range d, ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ j)
      = (∑ j ∈ Finset.range d, ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ j) *
          ((1 - PowerSeries.X ^ (i + 1)) * Ring.inverse (1 - PowerSeries.X ^ (i + 1))) := by
        rw [Ring.mul_inverse_cancel _ hu, mul_one]
    _ = (1 - PowerSeries.X ^ (d * (i + 1))) * Ring.inverse (1 - PowerSeries.X ^ (i + 1)) := by
        rw [← mul_assoc, hgeom]

private theorem genFunFactor_of_true (P : ℕ → Prop) [DecidablePred P] (hP : ∀ j, P (j + 1))
    (i : ℕ) :
    ((1 : ℤ⟦X⟧) +
        ∑' j : ℕ, (if P (j + 1) then (1 : ℤ) else 0) •
          (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
      Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1)) := by
  simp_rw [ite_eq_left (hP _)]
  exact genFunFactor_true i

private theorem genFunFactor_of_false (P : ℕ → Prop) [DecidablePred P] (hP : ∀ j, ¬ P (j + 1))
    (i : ℕ) :
    ((1 : ℤ⟦X⟧) +
        ∑' j : ℕ, (if P (j + 1) then (1 : ℤ) else 0) •
          (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) = 1 := by
  simp_rw [ite_eq_right (hP _)]
  exact genFunFactor_false i

private theorem genFunFactor_of_iff_lt (P : ℕ → Prop) [DecidablePred P] {d : ℕ} (hd : 1 ≤ d)
    (hP : ∀ j, P (j + 1) ↔ j + 1 < d) (i : ℕ) :
    ((1 : ℤ⟦X⟧) +
        ∑' j : ℕ, (if P (j + 1) then (1 : ℤ) else 0) •
          (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (d * (i + 1))) *
        Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1)) := by
  have heq : ∀ j : ℕ, (if P (j + 1) then (1 : ℤ) else 0) = if j + 1 < d then 1 else 0 :=
    fun j ↦ if_congr (hP j) rfl rfl
  simp_rw [heq]
  exact genFunFactor_lt hd i

private theorem powerSeriesMk_shift_count_ge {a : ℕ} (ha : 1 ≤ a) (r : ℕ)
    (P : ℕ → ℕ → Prop) [∀ i c, Decidable (P i c)] (ha_true : ∀ c, P a c) :
    PowerSeries.mk (fun n ↦
      (#(Finset.univ.filter fun p : n.Partition ↦
          r ≤ p.parts.count a ∧ ∀ i ∈ p.parts, P i (p.parts.count i)) : ℤ)) =
      (PowerSeries.X : ℤ⟦X⟧) ^ (r * a) *
        PowerSeries.mk (fun n ↦ (#(countPredSet n P) : ℤ)) := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  by_cases hra : r * a ≤ n
  · rw [ite_eq_left hra, PowerSeries.coeff_mk]
    congr 1
    let e := Nat.Partition.partitionWithCountGeEquiv (n := n) (m := r) (k := a) ha hra
    refine Finset.card_bij (fun p hp ↦ e ⟨p, (Finset.mem_filter.mp hp).2.1⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hrp, hP⟩ := Finset.mem_filter.mp hp
      rw [countPredSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
      by_cases hia : i = a
      · rw [hia]; exact ha_true _
      · have hi_mem : i ∈ p.parts := by
          rw [Nat.Partition.partitionWithCountGeEquiv_apply_parts] at hi
          exact Multiset.mem_of_le (Multiset.sub_le_self _ _) hi
        have hcnt : (e ⟨p, hrp⟩).parts.count i = p.parts.count i := by
          rw [Nat.Partition.partitionWithCountGeEquiv_apply_parts, Multiset.count_sub,
            Multiset.count_replicate, ite_eq_right (Ne.symm hia), Nat.sub_zero]
        rw [hcnt]; exact hP i hi_mem
    · exact fun _ _ _ _ heq ↦ congrArg Subtype.val (e.injective heq)
    · intro q hq
      rw [countPredSet, Finset.mem_filter] at hq
      refine ⟨(e.symm q).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm q).2, ?_⟩,
        e.apply_symm_apply q⟩
      intro i hi
      by_cases hia : i = a
      · rw [hia]; exact ha_true _
      · rw [Nat.Partition.partitionWithCountGeEquiv_symm_apply_parts] at hi ⊢
        have hiq : i ∈ q.parts := (Multiset.mem_add.mp hi).elim id
          fun hr ↦ absurd (Multiset.mem_replicate.mp hr).2 hia
        rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right (Ne.symm hia), add_zero]
        exact hq.2 i hiq
  · rw [ite_eq_right hra]
    have hempty : (Finset.univ.filter fun p : n.Partition ↦
        r ≤ p.parts.count a ∧ ∀ i ∈ p.parts, P i (p.parts.count i)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hrep := Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp).2.1
      have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]

private def scalePartsEquiv {d : ℕ} (hd : 1 ≤ d) (w : ℕ) :
    w.Partition ≃ {p : (d * w).Partition // ∀ x ∈ p.parts, d ∣ x} where
  toFun ν :=
    ⟨{ parts := ν.parts.map (d * ·)
       parts_pos := fun hx ↦ by
         obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
         exact Nat.mul_pos hd (ν.parts_pos hy)
       parts_sum := by rw [Multiset.sum_map_mul_left, Multiset.map_id', ν.parts_sum] },
     fun x hx ↦ by
       obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
       exact dvd_mul_right d y⟩
  invFun p :=
    { parts := p.1.parts.map (· / d)
      parts_pos := fun hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨c, rfl⟩ := p.2 y hy
        simpa [Nat.mul_div_right c hd] using pos_of_mul_pos_right (p.1.parts_pos hy) (Nat.zero_le d)
      parts_sum := by
        have hmap : p.1.parts.map (fun x ↦ d * (x / d)) = p.1.parts :=
          (Multiset.map_congr rfl fun x hx ↦ Nat.mul_div_cancel' (p.2 x hx)).trans p.1.parts.map_id'
        have hsum := congrArg Multiset.sum hmap
        rw [Multiset.sum_map_mul_left, p.1.parts_sum] at hsum
        exact Nat.eq_of_mul_eq_mul_left hd hsum }
  left_inv ν := Nat.Partition.ext <| by
    change (ν.parts.map (d * ·)).map (· / d) = ν.parts
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun x _ ↦ Nat.mul_div_right x hd).trans ν.parts.map_id'
  right_inv p := Subtype.ext <| Nat.Partition.ext <| by
    change (p.1.parts.map (· / d)).map (d * ·) = p.1.parts
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun x hx ↦ Nat.mul_div_cancel' (p.2 x hx)).trans p.1.parts.map_id'

private theorem scalePartsEquiv_parts_card {d : ℕ} (hd : 1 ≤ d) {w : ℕ} (ν : w.Partition) :
    ((scalePartsEquiv hd w ν).1).parts.card = ν.parts.card := by
  change (ν.parts.map (d * ·)).card = ν.parts.card
  exact Multiset.card_map _ _

private theorem largestPart_scalePartsEquiv {d : ℕ} (hd : 1 ≤ d) {w : ℕ} (ν : w.Partition) :
    ((scalePartsEquiv hd w ν).1).largestPart = ν.largestPart * d := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have h0 : d * 0 = 0 := Nat.mul_zero d
    have hp0 : ∀ p : (d * 0).Partition, p.largestPart = 0 := by
      rw [h0]; exact Nat.Partition.largestPart_zero
    rw [hp0, Nat.Partition.largestPart_zero, zero_mul]
  · rw [Nat.Partition.largestPart_eq_iff (Nat.mul_pos (ν.largestPart_pos hw) hd)]
    refine ⟨?_, fun a ha ↦ ?_⟩
    · change ν.largestPart * d ∈ ν.parts.map (d * ·)
      rw [mul_comm, Multiset.mem_map]
      exact ⟨ν.largestPart, ν.largestPart_mem_parts hw, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha
      rw [mul_comm]
      exact Nat.mul_le_mul_right d (Nat.Partition.le_largestPart_of_mem hy)

private theorem card_divisibleParts_eq_card_largestPart_mul (u k : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    #(Finset.univ.filter fun μ : u.Partition ↦ μ.parts.card = k ∧ ∀ x ∈ μ.parts, d ∣ x) =
      #(Finset.univ.filter fun ξ : u.Partition ↦ ξ.largestPart = k * d ∧ ∀ x ∈ ξ.parts, d ∣ x) := by
  by_cases hdu : d ∣ u
  · obtain ⟨w, rfl⟩ := hdu
    let e := scalePartsEquiv hd w
    refine Finset.card_bij
      (fun μ hμ ↦ (e (e.symm ⟨μ, (Finset.mem_filter.mp hμ).2.2⟩).conjugate).1) ?_ ?_ ?_
    · intro μ hμ
      obtain ⟨_, hcard, hdvd⟩ := Finset.mem_filter.mp hμ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (e _).2⟩
      rw [largestPart_scalePartsEquiv hd, Nat.Partition.largestPart_conjugate]
      have hcard' : (e.symm ⟨μ, hdvd⟩).parts.card = k := by
        rw [← scalePartsEquiv_parts_card hd, e.apply_symm_apply]
        exact hcard
      rw [hcard']
    · intro μ₁ hμ₁ μ₂ hμ₂ heq
      have h1 : e (e.symm ⟨μ₁, (Finset.mem_filter.mp hμ₁).2.2⟩).conjugate =
          e (e.symm ⟨μ₂, (Finset.mem_filter.mp hμ₂).2.2⟩).conjugate := Subtype.ext heq
      have h2 := congrArg Nat.Partition.conjugate (e.injective h1)
      rw [Nat.Partition.conjugate_conjugate, Nat.Partition.conjugate_conjugate] at h2
      exact congrArg Subtype.val (e.symm.injective h2)
    · intro ξ hξ
      obtain ⟨_, hlp, hdvd⟩ := Finset.mem_filter.mp hξ
      set ν := (e.symm ⟨ξ, hdvd⟩).conjugate
      refine ⟨(e ν).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (e ν).2⟩, ?_⟩
      · rw [scalePartsEquiv_parts_card hd, Nat.Partition.card_conjugate_parts]
        have hlp' : (e.symm ⟨ξ, hdvd⟩).largestPart * d = k * d := by
          rw [← largestPart_scalePartsEquiv hd, e.apply_symm_apply]
          exact hlp
        exact Nat.eq_of_mul_eq_mul_right hd hlp'
      · have hsymm : e.symm ⟨(e ν).1, (e ν).2⟩ = ν := e.symm_apply_apply ν
        rw [hsymm]
        simp only [ν, Nat.Partition.conjugate_conjugate]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨ξ, hdvd⟩)
  · have h₁ : (Finset.univ.filter fun μ : u.Partition ↦
        μ.parts.card = k ∧ ∀ x ∈ μ.parts, d ∣ x) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦
        hdu (μ.parts_sum ▸ Multiset.dvd_sum (Finset.mem_filter.mp hμ).2.2)
    have h₂ : (Finset.univ.filter fun ξ : u.Partition ↦
        ξ.largestPart = k * d ∧ ∀ x ∈ ξ.parts, d ∣ x) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦
        hdu (ξ.parts_sum ▸ Multiset.dvd_sum (Finset.mem_filter.mp hξ).2.2)
    rw [h₁, h₂]

private theorem powerSeriesMk_divisibleParts_int {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    PowerSeries.mk (fun u ↦
      (#(Finset.univ.filter fun μ : u.Partition ↦ μ.parts.card = k ∧ ∀ x ∈ μ.parts, d ∣ x) : ℤ)) =
      (PowerSeries.X : ℤ⟦X⟧) ^ (d * k) *
        Ring.inverse
          (TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ d) (PowerSeries.X ^ d) k) := by
  simp_rw [card_divisibleParts_eq_card_largestPart_mul _ k hd]
  have hkd : 1 ≤ k * d := Nat.mul_pos hk hd
  have hpred : ∀ u : ℕ,
      (Finset.univ.filter fun ξ : u.Partition ↦ ξ.largestPart = k * d ∧ ∀ x ∈ ξ.parts, d ∣ x) =
        Finset.univ.filter fun ξ : u.Partition ↦
          1 ≤ ξ.parts.count (k * d) ∧ ∀ i ∈ ξ.parts, (i ≤ k * d ∧ d ∣ i) := by
    intro u; ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.Partition.largestPart_eq_iff hkd, Multiset.one_le_count_iff_mem]
    exact ⟨fun ⟨⟨hmem, hle⟩, hdvd⟩ ↦ ⟨hmem, fun i hi ↦ ⟨hle i hi, hdvd i hi⟩⟩,
      fun ⟨hmem, h⟩ ↦ ⟨⟨hmem, fun i hi ↦ (h i hi).1⟩, fun i hi ↦ (h i hi).2⟩⟩
  simp_rw [hpred]
  rw [powerSeriesMk_shift_count_ge hkd 1 (fun i _ ↦ i ≤ k * d ∧ d ∣ i)
    (fun _ ↦ ⟨le_rfl, dvd_mul_left d k⟩), one_mul]
  rw [← (hasProd_powerSeriesMk_countPredSet (fun i _ ↦ i ≤ k * d ∧ d ∣ i)).tprod_eq]
  rw [mul_comm d k]
  congr 1
  rw [tprod_eq_prod (s := Finset.range (d * k))]
  · have hterm : ∀ i ∈ Finset.range (d * k),
        ((1 : ℤ⟦X⟧) +
            ∑' j : ℕ, (if i + 1 ≤ k * d ∧ d ∣ i + 1 then (1 : ℤ) else 0) •
              (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
          if d ∣ i + 1 then Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1)) else 1 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hle : i + 1 ≤ k * d := by have := mul_comm d k; omega
      by_cases hdvd : d ∣ i + 1
      · rw [ite_eq_left hdvd]
        exact genFunFactor_of_true (fun _ ↦ i + 1 ≤ k * d ∧ d ∣ i + 1) (fun _ ↦ ⟨hle, hdvd⟩) i
      · rw [ite_eq_right hdvd]
        exact genFunFactor_of_false (fun _ ↦ i + 1 ≤ k * d ∧ d ∣ i + 1) (fun _ h ↦ hdvd h.2) i
    rw [Finset.prod_congr rfl hterm,
      prod_range_mul_ite_dvd hd k (fun x ↦ Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ x))]
    have hpow : (∏ t ∈ Finset.range k,
        Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (d * (t + 1)))) =
        ∏ t ∈ Finset.range k,
          Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ d * (PowerSeries.X ^ d) ^ t) := by
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hexp : d * (t + 1) = d + d * t := by ring
      rw [hexp, pow_add, pow_mul]
    rw [hpow, prod_ringInverse_one_sub_X_pow hd d k]
  · intro i hi
    rw [Finset.mem_range, not_lt] at hi
    exact genFunFactor_of_false (fun _ ↦ i + 1 ≤ k * d ∧ d ∣ i + 1)
      (fun _ h ↦ by have := mul_comm d k; have := h.1; omega) i

private theorem card_divisible_filter_convolution (n k d : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    #(Finset.univ.filter fun p : n.Partition ↦
        divisiblePartCount d p = k ∧ ∀ j ∈ p.parts, ¬ d ∣ j → Q j) =
      ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal n,
        #(Finset.univ.filter fun μ : uv.1.Partition ↦
            μ.parts.card = k ∧ ∀ x ∈ μ.parts, d ∣ x) *
          #(Nat.Partition.restricted uv.2 (fun j ↦ ¬ d ∣ j ∧ Q j)) := by
  let S₁ := fun u : ℕ ↦
    Finset.univ.filter fun μ : u.Partition ↦ μ.parts.card = k ∧ ∀ x ∈ μ.parts, d ∣ x
  let S₂ := fun v : ℕ ↦ Nat.Partition.restricted v (fun j ↦ ¬ d ∣ j ∧ Q j)
  have hsum : (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal n, #(S₁ uv.1) * #(S₂ uv.2)) =
      #((Finset.HasAntidiagonal.antidiagonal n).sigma fun uv ↦ S₁ uv.1 ×ˢ S₂ uv.2) := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun uv _ ↦ (Finset.card_product _ _).symm
  rw [hsum]
  let partD {n : ℕ} (p : n.Partition) : (p.parts.filter (d ∣ ·)).sum.Partition :=
    { parts := p.parts.filter (d ∣ ·)
      parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx)
      parts_sum := rfl }
  let partND {n : ℕ} (p : n.Partition) : (p.parts.filter (¬ d ∣ ·)).sum.Partition :=
    { parts := p.parts.filter (¬ d ∣ ·)
      parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx)
      parts_sum := rfl }
  refine Finset.card_bij
    (fun p _ ↦
      ⟨((p.parts.filter (d ∣ ·)).sum, (p.parts.filter (¬ d ∣ ·)).sum), (partD p, partND p)⟩)
    ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, hcard, hQ⟩ := Finset.mem_filter.mp hp
    rw [divisiblePartCount_def] at hcard
    rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product]
    refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, ?_⟩, ?_⟩
    · simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.filter_add_not (d ∣ ·) p.parts)
    · exact fun x hx ↦ (Multiset.mem_filter.mp hx).2
    · dsimp only [S₂, Nat.Partition.restricted]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩
      obtain ⟨hj_mem, hndvd⟩ := Multiset.mem_filter.mp hj
      exact ⟨hndvd, hQ j hj_mem hndvd⟩
  · intro p₁ _ p₂ _ heq
    rw [Sigma.mk.inj_iff] at heq
    obtain ⟨huv, hpair⟩ := heq
    obtain ⟨hu, hv⟩ := Prod.mk.inj huv
    have hp_heq : ∀ {a₁ a₂ b₁ b₂ : ℕ} (x₁ : a₁.Partition) (y₁ : b₁.Partition)
        (x₂ : a₂.Partition) (y₂ : b₂.Partition),
        a₁ = a₂ → b₁ = b₂ → HEq (x₁, y₁) (x₂, y₂) → x₁.parts = x₂.parts ∧ y₁.parts = y₂.parts := by
      rintro a _ b _ x₁ y₁ x₂ y₂ rfl rfl hp
      obtain ⟨hx, hy⟩ := Prod.mk.inj (eq_of_heq hp)
      exact ⟨congrArg Nat.Partition.parts hx, congrArg Nat.Partition.parts hy⟩
    obtain ⟨h1, h2⟩ := hp_heq (partD p₁) (partND p₁) (partD p₂) (partND p₂) hu hv hpair
    apply Nat.Partition.ext
    rw [← Multiset.filter_add_not (d ∣ ·) p₁.parts, ← Multiset.filter_add_not (d ∣ ·) p₂.parts]
    exact congrArg₂ (· + ·) h1 h2
  · rintro ⟨⟨u, v⟩, ⟨μ, o⟩⟩ hmem
    rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product] at hmem
    obtain ⟨huv, hμ, ho⟩ := hmem
    obtain ⟨_, hμ_card, hμ_dvd⟩ := Finset.mem_filter.mp hμ
    dsimp only [S₂, Nat.Partition.restricted] at ho
    rw [Finset.mem_filter] at ho
    let p : n.Partition :=
      { parts := μ.parts + o.parts
        parts_pos := fun hx ↦ (Multiset.mem_add.mp hx).elim μ.parts_pos o.parts_pos
        parts_sum := by rw [Multiset.sum_add, μ.parts_sum, o.parts_sum]; exact huv }
    have hfilt_d : p.parts.filter (d ∣ ·) = μ.parts := by
      change (μ.parts + o.parts).filter (d ∣ ·) = μ.parts
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hμ_dvd,
        Multiset.filter_eq_nil.mpr fun j hj hdvd ↦ (ho.2 j hj).1 hdvd, add_zero]
    have hfilt_nd : p.parts.filter (¬ d ∣ ·) = o.parts := by
      change (μ.parts + o.parts).filter (¬ d ∣ ·) = o.parts
      rw [Multiset.filter_add,
        Multiset.filter_eq_nil.mpr fun x hx hnd ↦ hnd (hμ_dvd x hx),
        Multiset.filter_eq_self.mpr fun j hj ↦ (ho.2 j hj).1, zero_add]
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [divisiblePartCount_def, hfilt_d, hμ_card]
    · intro j hj hndvd
      exact (Multiset.mem_add.mp hj).elim (fun hjμ ↦ absurd (hμ_dvd j hjμ) hndvd)
        (fun hjo ↦ (ho.2 j hjo).2)
    · have hu_eq : (p.parts.filter (d ∣ ·)).sum = u := by rw [hfilt_d, μ.parts_sum]
      have hv_eq : (p.parts.filter (¬ d ∣ ·)).sum = v := by rw [hfilt_nd, o.parts_sum]
      refine Sigma.ext (Prod.ext hu_eq hv_eq) ?_
      have hheq : ∀ {a₁ b₁ : ℕ} (x₁ : a₁.Partition) (y₁ : b₁.Partition),
          a₁ = u → b₁ = v → x₁.parts = μ.parts → y₁.parts = o.parts →
          HEq (x₁, y₁) (μ, o) := by
        rintro _ _ x₁ y₁ rfl rfl hx hy
        exact heq_of_eq (Prod.ext (Nat.Partition.ext hx) (Nat.Partition.ext hy))
      exact hheq (partD p) (partND p) hu_eq hv_eq hfilt_d hfilt_nd

private theorem mul_ringInverse_of_mul_eq {S : Type*} [CommRing S] {a b u : S} (hu : IsUnit u)
    (h : a * u = b) : a = b * Ring.inverse u := by
  rw [← h, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

private theorem powerSeriesMk_restricted_not_dvd_lt_int {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    PowerSeries.mk (fun v ↦
      (#(Nat.Partition.restricted v (fun j ↦ ¬ d ∣ j ∧ j < m * d)) : ℤ)) =
      TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ d) (PowerSeries.X ^ d) m *
        Ring.inverse (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (d * m)) := by
  have heq_set : ∀ v : ℕ,
      Nat.Partition.restricted v (fun j ↦ ¬ d ∣ j ∧ j < m * d) =
        countPredSet v (fun j _ ↦ ¬ d ∣ j ∧ j < m * d) := fun _ ↦ rfl
  simp_rw [heq_set]
  rw [← (hasProd_powerSeriesMk_countPredSet (fun j _ ↦ ¬ d ∣ j ∧ j < m * d)).tprod_eq]
  rw [tprod_eq_prod (s := Finset.range (d * m))]
  · refine mul_ringInverse_of_mul_eq (isUnit_qPochhammer_X (d * m)) ?_
    rw [TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
    have hterm : ∀ i ∈ Finset.range (d * m),
        ((1 : ℤ⟦X⟧) +
            ∑' j : ℕ, (if ¬ d ∣ i + 1 ∧ i + 1 < m * d then (1 : ℤ) else 0) •
              (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) *
          (1 - PowerSeries.X * PowerSeries.X ^ i) =
          if d ∣ i + 1 then 1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1) else 1 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← pow_succ']
      by_cases hdvd : d ∣ i + 1
      · rw [ite_eq_left hdvd,
          genFunFactor_of_false (fun _ ↦ ¬ d ∣ i + 1 ∧ i + 1 < m * d) (fun _ h ↦ h.1 hdvd) i,
          one_mul]
      · have hle : i + 1 ≤ m * d := by have := mul_comm d m; omega
        have hlt : i + 1 < m * d := lt_of_le_of_ne hle fun heq ↦ hdvd (heq ▸ dvd_mul_left d m)
        rw [ite_eq_right hdvd,
          genFunFactor_of_true (fun _ ↦ ¬ d ∣ i + 1 ∧ i + 1 < m * d) (fun _ ↦ ⟨hdvd, hlt⟩) i,
          Ring.inverse_mul_cancel _ (isUnit_one_sub_X_pow (by omega))]
    rw [Finset.prod_congr rfl hterm,
      prod_range_mul_ite_dvd hd m (fun x ↦ (1 : ℤ⟦X⟧) - PowerSeries.X ^ x),
      TauCeti.qPochhammer_def]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hexp : d * (t + 1) = d + d * t := by ring
    rw [hexp, pow_add, pow_mul]
  · intro i hi
    rw [Finset.mem_range, not_lt] at hi
    exact genFunFactor_of_false (fun _ ↦ ¬ d ∣ i + 1 ∧ i + 1 < m * d)
      (fun _ h ↦ by have := mul_comm d m; have := h.2; omega) i

private theorem map_cast_powerSeriesMk {R : Type*} [CommRing R] (c : ℕ → ℕ) :
    PowerSeries.map (Int.castRingHom R) (PowerSeries.mk fun n ↦ (c n : ℤ)) =
      PowerSeries.mk fun n ↦ (c n : R) := by
  ext n; simp

/-- Over any commutative ring `R`, the generating series of `#(partSetA n k d m)` (`1 ≤ k`,
`1 ≤ d`) equals `finSeriesLHS R k d m`. -/
theorem powerSeries_partSetA_eq (R : Type*) [CommRing R] {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (m : ℕ) :
    PowerSeries.mk (fun n ↦ (#(partSetA n k d m) : R)) = finSeriesLHS R k d m := by
  suffices hint : PowerSeries.mk (fun n ↦ (#(partSetA n k d m) : ℤ)) = finSeriesLHS ℤ k d m by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
    rw [map_cast_powerSeriesMk, finSeriesLHS_def, map_mul, map_mul, map_mul,
      map_pow, PowerSeries.map_X,
      (isUnit_qPochhammer_X_pow (R := ℤ) hd d k).map_ringInverse _,
      (isUnit_qPochhammer_X (R := ℤ) (d * m)).map_ringInverse _,
      TauCeti.map_qPochhammer, TauCeti.map_qPochhammer, TauCeti.map_qPochhammer] at hmap
    simpa [finSeriesLHS_def, PowerSeries.map_X] using hmap
  rw [finSeriesLHS_def, ← powerSeriesMk_divisibleParts_int hk hd,
    ← powerSeriesMk_restricted_not_dvd_lt_int hd m]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have hset : partSetA n k d m =
      Finset.univ.filter fun p : n.Partition ↦
        divisiblePartCount d p = k ∧ ∀ j ∈ p.parts, ¬ d ∣ j → j < m * d := by
    ext p; simp [mem_partSetA]
  rw [hset, card_divisible_filter_convolution, Nat.cast_sum]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.cast_mul]

private theorem prod_range_genFunFactor_true (r m : ℕ) (P : ℕ → ℕ → Prop)
    [∀ i c, Decidable (P i c)] (hP : ∀ t < m, ∀ j, P (r + t + 1) (j + 1)) :
    (∏ t ∈ Finset.range m,
        ((1 : ℤ⟦X⟧) +
          ∑' j : ℕ, (if P (r + t + 1) (j + 1) then (1 : ℤ) else 0) •
            (PowerSeries.X : ℤ⟦X⟧) ^ ((r + t + 1) * (j + 1)))) =
      Ring.inverse (TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ (r + 1)) PowerSeries.X m) := by
  have hterm : ∀ t ∈ Finset.range m,
      ((1 : ℤ⟦X⟧) +
          ∑' j : ℕ, (if P (r + t + 1) (j + 1) then (1 : ℤ) else 0) •
            (PowerSeries.X : ℤ⟦X⟧) ^ ((r + t + 1) * (j + 1))) =
        Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (r + 1) * (PowerSeries.X ^ 1) ^ t) := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [genFunFactor_of_true (fun c ↦ P (r + t + 1) c) (hP t ht) (r + t)]
    have heq : (PowerSeries.X : ℤ⟦X⟧) ^ (r + t + 1) =
        PowerSeries.X ^ (r + 1) * (PowerSeries.X ^ 1) ^ t := by
      rw [pow_one, ← pow_add, show r + t + 1 = (r + 1) + t by ring]
    rw [heq]
  rw [Finset.prod_congr rfl hterm, prod_ringInverse_one_sub_X_pow (by omega) 1 m]
  simp only [pow_one]

/-- Over any commutative ring `R`, the generating series of `#(partSetB n k d m)` (`1 ≤ k`,
`1 ≤ d`) equals `finSeriesRHS R k d m`. -/
theorem powerSeries_partSetB_eq (R : Type*) [CommRing R] {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (m : ℕ) :
    PowerSeries.mk (fun n ↦ (#(partSetB n k d m) : R)) = finSeriesRHS R k d m := by
  suffices hint : PowerSeries.mk (fun n ↦ (#(partSetB n k d m) : ℤ)) = finSeriesRHS ℤ k d m by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
    rw [map_cast_powerSeriesMk] at hmap
    by_cases hmk : m < k
    · have hd_pos : 1 ≤ d * (m + 1) := Nat.mul_pos hd (Nat.succ_pos m)
      rw [finSeriesRHS_of_lt ℤ hmk, map_mul, map_mul, map_pow, PowerSeries.map_X,
        (isUnit_qPochhammer_X_pow (R := ℤ) hd_pos d (k - m)).map_ringInverse _,
        (isUnit_qPochhammer_X (R := ℤ) (m * d)).map_ringInverse _,
        TauCeti.map_qPochhammer, TauCeti.map_qPochhammer] at hmap
      simpa [finSeriesRHS_of_lt R hmk, PowerSeries.map_X] using hmap
    · have hkm : k ≤ m := Nat.le_of_not_gt hmk
      have huk1 : IsUnit
          (TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) PowerSeries.X (m - k)) := by
        simpa only [pow_one] using isUnit_qPochhammer_X_pow (R := ℤ) (by omega) 1 (m - k)
      have hum1 : IsUnit
          (TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ (m + 1)) PowerSeries.X (m * d - m)) := by
        simpa only [pow_one] using isUnit_qPochhammer_X_pow (R := ℤ) (by omega) 1 (m * d - m)
      rw [finSeriesRHS_of_le ℤ hkm, map_mul, map_mul, map_mul, map_mul,
        map_pow, PowerSeries.map_X,
        (isUnit_qPochhammer_X (R := ℤ) k).map_ringInverse _,
        huk1.map_ringInverse _, hum1.map_ringInverse _,
        TauCeti.map_qPochhammer, TauCeti.map_qPochhammer, TauCeti.map_qPochhammer,
        TauCeti.map_qPochhammer] at hmap
      simpa [finSeriesRHS_of_le R hkm, PowerSeries.map_X] using hmap
  by_cases hmk : m < k
  · rw [finSeriesRHS_of_lt ℤ hmk]
    have hkd : 1 ≤ k * d := Nat.mul_pos hk hd
    have hset : ∀ n : ℕ,
        partSetB n k d m =
          Finset.univ.filter fun p : n.Partition ↦
            1 ≤ p.parts.count (k * d) ∧
              ∀ i ∈ p.parts, (i ≤ k * d ∧ (m * d < i → d ∣ i)) := by
      intro n; ext p
      rw [mem_partSetB_of_lt hmk, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Nat.Partition.largestPart_eq_iff hkd,
        Multiset.one_le_count_iff_mem]
      exact ⟨fun ⟨⟨hm_mem, hle⟩, hdvd⟩ ↦ ⟨hm_mem, fun i hi ↦ ⟨hle i hi, hdvd i hi⟩⟩,
        fun ⟨hm_mem, h⟩ ↦ ⟨⟨hm_mem, fun i hi ↦ (h i hi).1⟩, fun i hi ↦ (h i hi).2⟩⟩
    simp_rw [hset]
    rw [powerSeriesMk_shift_count_ge hkd 1
      (fun i _ ↦ i ≤ k * d ∧ (m * d < i → d ∣ i))
      (fun _ ↦ ⟨le_rfl, fun _ ↦ dvd_mul_left d k⟩), one_mul]
    rw [← (hasProd_powerSeriesMk_countPredSet
      (fun i _ ↦ i ≤ k * d ∧ (m * d < i → d ∣ i))).tprod_eq]
    have hsplit : k * d = m * d + d * (k - m) := by
      have hksub : m + (k - m) = k := Nat.add_sub_of_le hmk.le
      calc k * d = (m + (k - m)) * d := by rw [hksub]
        _ = m * d + d * (k - m) := by ring
    rw [tprod_eq_prod (s := Finset.range (m * d + d * (k - m)))]
    · rw [Finset.prod_range_add]
      have hfirst : (∏ i ∈ Finset.range (m * d),
          ((1 : ℤ⟦X⟧) +
            ∑' j : ℕ, (if i + 1 ≤ k * d ∧ (m * d < i + 1 → d ∣ i + 1)
                then (1 : ℤ) else 0) •
              (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))) =
          Ring.inverse (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (m * d)) := by
        simpa only [zero_add, pow_one] using
          prod_range_genFunFactor_true 0 (m * d) (fun i _ ↦ i ≤ k * d ∧ (m * d < i → d ∣ i))
            fun i hi _ ↦ ⟨by omega, fun h ↦ absurd h (by omega)⟩
      have hsecond : (∏ u ∈ Finset.range (d * (k - m)),
          ((1 : ℤ⟦X⟧) +
            ∑' j : ℕ, (if m * d + u + 1 ≤ k * d ∧
                (m * d < m * d + u + 1 → d ∣ m * d + u + 1) then (1 : ℤ) else 0) •
              (PowerSeries.X : ℤ⟦X⟧) ^ ((m * d + u + 1) * (j + 1)))) =
          Ring.inverse
            (TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ (d * (m + 1)))
              (PowerSeries.X ^ d) (k - m)) := by
        have hterm : ∀ u ∈ Finset.range (d * (k - m)),
            ((1 : ℤ⟦X⟧) +
              ∑' j : ℕ, (if m * d + u + 1 ≤ k * d ∧
                  (m * d < m * d + u + 1 → d ∣ m * d + u + 1) then (1 : ℤ) else 0) •
                (PowerSeries.X : ℤ⟦X⟧) ^ ((m * d + u + 1) * (j + 1))) =
              if d ∣ u + 1 then Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (m * d + (u + 1)))
              else 1 := by
          intro u hu
          rw [Finset.mem_range] at hu
          have hle : m * d + u + 1 ≤ k * d := by omega
          have hgt : m * d < m * d + u + 1 := by omega
          have hdvd_iff : d ∣ m * d + u + 1 ↔ d ∣ u + 1 := by
            rw [show m * d + u + 1 = d * m + (u + 1) by ring, Nat.dvd_add_right ⟨m, rfl⟩]
          by_cases hdvd : d ∣ u + 1
          · rw [ite_eq_left hdvd,
              genFunFactor_of_true
                (fun _ ↦ m * d + u + 1 ≤ k * d ∧ (m * d < m * d + u + 1 → d ∣ m * d + u + 1))
                (fun _ ↦ ⟨hle, fun _ ↦ hdvd_iff.mpr hdvd⟩) (m * d + u),
              add_assoc]
          · rw [ite_eq_right hdvd,
              genFunFactor_of_false
                (fun _ ↦ m * d + u + 1 ≤ k * d ∧ (m * d < m * d + u + 1 → d ∣ m * d + u + 1))
                (fun _ h ↦ hdvd (hdvd_iff.mp (h.2 hgt))) (m * d + u)]
        rw [Finset.prod_congr rfl hterm,
          prod_range_mul_ite_dvd hd (k - m)
            (fun x ↦ Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (m * d + x)))]
        have hpow : (∏ t ∈ Finset.range (k - m),
            Ring.inverse ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (m * d + d * (t + 1)))) =
            ∏ t ∈ Finset.range (k - m),
              Ring.inverse
                ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (d * (m + 1)) * (PowerSeries.X ^ d) ^ t) := by
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [← pow_mul, ← pow_add, show d * (m + 1) + d * t = m * d + d * (t + 1) by ring]
        rw [hpow, prod_ringInverse_one_sub_X_pow (Nat.mul_pos hd (Nat.succ_pos m)) d (k - m)]
      rw [hfirst, hsecond]; ring
    · intro i hi
      rw [Finset.mem_range, ← hsplit, not_lt] at hi
      exact genFunFactor_of_false (fun _ ↦ i + 1 ≤ k * d ∧ (m * d < i + 1 → d ∣ i + 1))
        (fun _ h ↦ by have := h.1; omega) i
  · have hkm : k ≤ m := Nat.le_of_not_gt hmk
    rw [finSeriesRHS_of_le ℤ hkm]
    have hset : ∀ n : ℕ,
        partSetB n k d m =
          Finset.univ.filter fun p : n.Partition ↦
            d ≤ p.parts.count k ∧
              ∀ i ∈ p.parts, (i ≤ m * d ∧ (k < i → i ≤ m → p.parts.count i < d)) := by
      intro n; ext p
      rw [mem_partSetB_of_le hkm, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      refine ⟨fun ⟨hdk, hle, hcnt⟩ ↦ ⟨hdk, fun i hi ↦ ⟨hle i hi, hcnt i⟩⟩,
        fun ⟨hdk, h⟩ ↦ ⟨hdk, fun i hi ↦ (h i hi).1, fun i hki him ↦ ?_⟩⟩
      by_cases hi : i ∈ p.parts
      · exact (h i hi).2 hki him
      · rw [Multiset.count_eq_zero.mpr hi]; exact hd
    simp_rw [hset]
    have hk_le_md : k ≤ m * d := hkm.trans (Nat.le_mul_of_pos_right m hd)
    rw [powerSeriesMk_shift_count_ge hk d
      (fun i c ↦ i ≤ m * d ∧ (k < i → i ≤ m → c < d))
      (fun _ ↦ ⟨hk_le_md, fun hlt ↦ absurd hlt (lt_irrefl k)⟩), mul_comm d k]
    rw [← (hasProd_powerSeriesMk_countPredSet
      (fun i c ↦ i ≤ m * d ∧ (k < i → i ≤ m → c < d))).tprod_eq]
    have hmd : m * d = k + (m - k) + (m * d - m) := by
      have h1 : k + (m - k) = m := Nat.add_sub_of_le hkm
      have h2 : m + (m * d - m) = m * d := Nat.add_sub_of_le (Nat.le_mul_of_pos_right m hd)
      omega
    rw [tprod_eq_prod (s := Finset.range (k + (m - k) + (m * d - m)))]
    · rw [Finset.prod_range_add, Finset.prod_range_add]
      have hp1 : (∏ i ∈ Finset.range k,
          ((1 : ℤ⟦X⟧) +
            ∑' j : ℕ, (if i + 1 ≤ m * d ∧ (k < i + 1 → i + 1 ≤ m → j + 1 < d)
                then (1 : ℤ) else 0) •
              (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))) =
          Ring.inverse (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X k) := by
        simpa only [zero_add, pow_one] using
          prod_range_genFunFactor_true 0 k
            (fun i c ↦ i ≤ m * d ∧ (k < i → i ≤ m → c < d))
            fun i hi _ ↦ ⟨(by omega : 0 + i + 1 ≤ k).trans hk_le_md, fun h ↦ absurd h (by omega)⟩
      have hp2 : (∏ t ∈ Finset.range (m - k),
          ((1 : ℤ⟦X⟧) +
            ∑' j : ℕ, (if k + t + 1 ≤ m * d ∧ (k < k + t + 1 → k + t + 1 ≤ m → j + 1 < d)
                then (1 : ℤ) else 0) •
              (PowerSeries.X : ℤ⟦X⟧) ^ ((k + t + 1) * (j + 1)))) =
          TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ (d * (k + 1)))
              (PowerSeries.X ^ d) (m - k) *
            Ring.inverse
              (TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ (k + 1))
                PowerSeries.X (m - k)) := by
        have hterm : ∀ t ∈ Finset.range (m - k),
            ((1 : ℤ⟦X⟧) +
              ∑' j : ℕ, (if k + t + 1 ≤ m * d ∧ (k < k + t + 1 → k + t + 1 ≤ m → j + 1 < d)
                  then (1 : ℤ) else 0) •
                (PowerSeries.X : ℤ⟦X⟧) ^ ((k + t + 1) * (j + 1))) =
              ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (d * (k + 1)) * (PowerSeries.X ^ d) ^ t) *
                Ring.inverse
                  ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (k + 1) * (PowerSeries.X ^ 1) ^ t) := by
          intro t ht
          rw [Finset.mem_range] at ht
          have hkt_m : k + t + 1 ≤ m := by omega
          have hkt_md : k + t + 1 ≤ m * d := hkt_m.trans (Nat.le_mul_of_pos_right m hd)
          have hkt_gt : k < k + t + 1 := by omega
          rw [genFunFactor_of_iff_lt
            (fun c ↦ k + t + 1 ≤ m * d ∧ (k < k + t + 1 → k + t + 1 ≤ m → c < d)) hd
            (fun j ↦ ⟨fun h ↦ h.2 hkt_gt hkt_m, fun h ↦ ⟨hkt_md, fun _ _ ↦ h⟩⟩) (k + t)]
          have heq1 : (PowerSeries.X : ℤ⟦X⟧) ^ (d * (k + t + 1)) =
              PowerSeries.X ^ (d * (k + 1)) * (PowerSeries.X ^ d) ^ t := by
            rw [← pow_mul, ← pow_add, show d * (k + t + 1) = d * (k + 1) + d * t by ring]
          have heq2 : (PowerSeries.X : ℤ⟦X⟧) ^ (k + t + 1) =
              PowerSeries.X ^ (k + 1) * (PowerSeries.X ^ 1) ^ t := by
            rw [pow_one, ← pow_add, show k + t + 1 = (k + 1) + t by ring]
          rw [heq1, heq2]
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
          ← TauCeti.qPochhammer_def, prod_ringInverse_one_sub_X_pow (by omega) 1 (m - k)]
        simp only [pow_one]
      have hp3 : (∏ t ∈ Finset.range (m * d - m),
          ((1 : ℤ⟦X⟧) +
            ∑' j : ℕ, (if k + (m - k) + t + 1 ≤ m * d ∧
                (k < k + (m - k) + t + 1 → k + (m - k) + t + 1 ≤ m → j + 1 < d)
                then (1 : ℤ) else 0) •
              (PowerSeries.X : ℤ⟦X⟧) ^ ((k + (m - k) + t + 1) * (j + 1)))) =
          Ring.inverse
            (TauCeti.qPochhammer ((PowerSeries.X : ℤ⟦X⟧) ^ (m + 1))
              PowerSeries.X (m * d - m)) := by
        have hmk_eq : k + (m - k) = m := Nat.add_sub_of_le hkm
        simp_rw [hmk_eq]
        exact prod_range_genFunFactor_true m (m * d - m)
          (fun i c ↦ i ≤ m * d ∧ (k < i → i ≤ m → c < d))
          fun t ht _ ↦ ⟨by omega, fun _ h ↦ absurd h (by omega)⟩
      rw [hp1, hp2, hp3]; ring
    · intro i hi
      rw [Finset.mem_range, ← hmd, not_lt] at hi
      exact genFunFactor_of_false
        (fun c ↦ i + 1 ≤ m * d ∧ (k < i + 1 → i + 1 ≤ m → c < d))
        (fun _ h ↦ by have := h.1; omega) i

/-- Generating-function proof of finite-bound partition equinumerosity: for `1 ≤ k` and `1 ≤ d`,
`#(partSetA n k d m) = #(partSetB n k d m)`. -/
theorem card_partSetA_eq_card_partSetB_via_qseries (n : ℕ) {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (m : ℕ) :
    #(partSetA n k d m) = #(partSetB n k d m) := by
  have hps : PowerSeries.mk (fun n ↦ (#(partSetA n k d m) : ℤ)) =
      PowerSeries.mk (fun n ↦ (#(partSetB n k d m) : ℤ)) := by
    rw [powerSeries_partSetA_eq ℤ hk hd m, powerSeries_partSetB_eq ℤ hk hd m,
      finSeriesLHS_eq_finSeriesRHS ℤ k hd m]
  exact Int.ofNat.inj (by simpa using PowerSeries.ext_iff.mp hps n)

private theorem hasProd_tail_distinct_int (k : ℕ) :
    HasProd (fun t : ℕ ↦ (1 : ℤ⟦X⟧) + PowerSeries.X ^ (t + k + 1))
      (qShiftedInf ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * (k + 1))) (PowerSeries.X ^ 2) *
        Ring.inverse (qShiftedInf ((PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) PowerSeries.X)) := by
  have hu : IsUnit (qShiftedInf ((PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) PowerSeries.X) := by
    simpa only [pow_one] using isUnit_qShiftedInf_X_pow (R := ℤ) (by omega) le_rfl
  have hm1 : Multipliable fun t : ℕ ↦ (1 : ℤ⟦X⟧) + PowerSeries.X ^ (t + k + 1) := by
    apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
    intro t ht
    rw [PowerSeries.order_X_pow]
    exact_mod_cast (by omega : n < t + k + 1)
  have hm2 : Multipliable fun t : ℕ ↦
      (1 : ℤ⟦X⟧) - PowerSeries.X ^ (k + 1) * PowerSeries.X ^ t := by
    simpa only [pow_one] using
      multipliable_one_sub_mul_X_pow ((PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) le_rfl
  suffices heq : (∏' t : ℕ, ((1 : ℤ⟦X⟧) + PowerSeries.X ^ (t + k + 1))) =
      qShiftedInf ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * (k + 1))) (PowerSeries.X ^ 2) *
        Ring.inverse (qShiftedInf ((PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) PowerSeries.X) from
    heq ▸ hm1.hasProd
  refine mul_ringInverse_of_mul_eq hu ?_
  rw [qShiftedInf_int_eq, qShiftedInf_int_eq, ← hm1.tprod_mul hm2]
  refine tprod_congr fun t ↦ ?_
  have hexp1 : t + k + 1 = k + 1 + t := by ring
  have hexp2 : 2 * (k + 1) + 2 * t = 2 * (k + 1 + t) := by ring
  rw [hexp1, ← pow_add, ← pow_mul, ← pow_add, hexp2, pow_mul' _ 2]
  ring

private theorem factor_lt_two_eq (m : ℕ) :
    ((1 : ℤ⟦X⟧) +
        ∑' j : ℕ, (if j + 1 < 2 then (1 : ℤ) else 0) •
          (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * (j + 1))) =
      1 + (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1) := by
  rw [tsum_eq_single 0]
  · simp [mul_one]
  · intro j hj
    rw [ite_eq_right (by omega), zero_smul]

private theorem powerSeriesMk_odds_int :
    PowerSeries.mk (fun v ↦ (#(Nat.Partition.restricted v (¬ 2 ∣ ·)) : ℤ)) =
      qShiftedInf ((PowerSeries.X : ℤ⟦X⟧) ^ 2) (PowerSeries.X ^ 2) *
        Ring.inverse (qShiftedInf (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X) := by
  have heq : (PowerSeries.mk fun v ↦ (#(Nat.Partition.restricted v (¬ 2 ∣ ·)) : ℤ)) =
      PowerSeries.mk fun v ↦ (#(countPredSet v (fun _ c ↦ c < 2)) : ℤ) := by
    rw [Nat.Partition.powerSeriesMk_card_restricted_eq_powerSeriesMk_card_countRestricted ℤ
      (by omega)]
    rfl
  rw [heq, ← (hasProd_powerSeriesMk_countPredSet (fun _ c ↦ c < 2)).tprod_eq]
  simp_rw [factor_lt_two_eq]
  have h0 := (hasProd_tail_distinct_int 0).tprod_eq
  simpa only [add_zero, zero_add, mul_one, pow_one] using h0

/-- Over any commutative ring `R`, the generating series of `#(divisibleCountSet n k 2)` equals
$\frac{X^{2k}}{(X^2; X^2)_k} \frac{(X^2; X^2)_\infty}{(X; X)_\infty}$. -/
theorem powerSeries_divisibleCountSet_two_eq (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (#(divisibleCountSet n k 2) : R)) =
      ((PowerSeries.X : R⟦X⟧) ^ (2 * k) *
          Ring.inverse (TauCeti.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) k)) *
        (qShiftedInf (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) *
          Ring.inverse (qShiftedInf PowerSeries.X PowerSeries.X)) := by
  suffices hint : PowerSeries.mk (fun n ↦ (#(divisibleCountSet n k 2) : ℤ)) =
      ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * k) *
          Ring.inverse (TauCeti.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) k)) *
        (qShiftedInf (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) *
          Ring.inverse (qShiftedInf PowerSeries.X PowerSeries.X)) by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
    have hq1 : PowerSeries.map (Int.castRingHom R)
        (qShiftedInf (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X) =
        qShiftedInf (PowerSeries.X : R⟦X⟧) PowerSeries.X := by
      simpa only [pow_one] using map_qShiftedInf_X_pow (Int.castRingHom R) 1 le_rfl
    rw [map_cast_powerSeriesMk, map_mul, map_mul, map_mul, map_pow, PowerSeries.map_X,
      (isUnit_qPochhammer_X_pow (R := ℤ) (by omega) 2 k).map_ringInverse _,
      isUnit_qShiftedInf_X.map_ringInverse _,
      TauCeti.map_qPochhammer, map_qShiftedInf_X_pow (Int.castRingHom R) 2 (by omega),
      hq1] at hmap
    simpa [PowerSeries.map_X] using hmap
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp_rw [divisibleCountSet_zero_mid_eq_restricted]
    rw [powerSeriesMk_odds_int, mul_zero, pow_zero, TauCeti.qPochhammer_zero, Ring.inverse_one,
      mul_one, one_mul]
  · rw [← powerSeriesMk_divisibleParts_int hk (by omega), ← powerSeriesMk_odds_int]
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hset : divisibleCountSet n k 2 =
        Finset.univ.filter fun p : n.Partition ↦
          divisiblePartCount 2 p = k ∧ ∀ j ∈ p.parts, ¬ 2 ∣ j → True := by
      ext p; simp [mem_divisibleCountSet]
    have hrest : ∀ v : ℕ,
        Nat.Partition.restricted v (fun j ↦ ¬ 2 ∣ j ∧ True) =
          Nat.Partition.restricted v (¬ 2 ∣ ·) := fun v ↦ by simp [Nat.Partition.restricted]
    rw [hset, card_divisible_filter_convolution, Nat.cast_sum]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    rw [hrest, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.cast_mul]

/-- Over any commutative ring `R`, the generating series of `#(largestRepeatedSet n k 2)` equals
$\frac{X^{2k}}{(X; X)_k} \frac{(X^{2(k+1)}; X^2)_\infty}{(X^{k+1}; X)_\infty}$. -/
theorem powerSeries_largestRepeatedSet_two_eq (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (#(largestRepeatedSet n k 2) : R)) =
      ((PowerSeries.X : R⟦X⟧) ^ (2 * k) *
          Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X k)) *
        (qShiftedInf (PowerSeries.X ^ (2 * (k + 1))) (PowerSeries.X ^ 2) *
          Ring.inverse (qShiftedInf (PowerSeries.X ^ (k + 1)) PowerSeries.X)) := by
  suffices hint : PowerSeries.mk (fun n ↦ (#(largestRepeatedSet n k 2) : ℤ)) =
      ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * k) *
          Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X k)) *
        (qShiftedInf (PowerSeries.X ^ (2 * (k + 1))) (PowerSeries.X ^ 2) *
          Ring.inverse (qShiftedInf (PowerSeries.X ^ (k + 1)) PowerSeries.X)) by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hint
    have hu_inf : IsUnit (qShiftedInf ((PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) PowerSeries.X) := by
      simpa only [pow_one] using isUnit_qShiftedInf_X_pow (R := ℤ) (by omega) le_rfl
    have hq_inf : PowerSeries.map (Int.castRingHom R)
        (qShiftedInf ((PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) PowerSeries.X) =
        qShiftedInf ((PowerSeries.X : R⟦X⟧) ^ (k + 1)) PowerSeries.X := by
      simpa only [pow_one] using map_qShiftedInf_X_pow (Int.castRingHom R) (k + 1) le_rfl
    rw [map_cast_powerSeriesMk, map_mul, map_mul, map_mul, map_pow, PowerSeries.map_X,
      (isUnit_qPochhammer_X (R := ℤ) k).map_ringInverse _,
      hu_inf.map_ringInverse _, TauCeti.map_qPochhammer,
      map_qShiftedInf_X_pow (Int.castRingHom R) (2 * (k + 1)) (by omega), hq_inf] at hmap
    simpa [PowerSeries.map_X] using hmap
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hset : ∀ n : ℕ,
        largestRepeatedSet n 0 2 = countPredSet n (fun _ c ↦ c < 2) := fun n ↦ by
      rw [largestRepeatedSet_zero_mid_eq_countRestricted n (by omega)]; rfl
    simp_rw [hset]
    rw [← (hasProd_powerSeriesMk_countPredSet (fun _ c ↦ c < 2)).tprod_eq]
    simp_rw [factor_lt_two_eq]
    simpa only [add_zero, mul_zero, pow_zero, TauCeti.qPochhammer_zero, Ring.inverse_one,
      mul_one, one_mul, zero_add, pow_one] using (hasProd_tail_distinct_int 0).tprod_eq
  · have hset : ∀ n : ℕ,
        largestRepeatedSet n k 2 =
          Finset.univ.filter fun p : n.Partition ↦
            2 ≤ p.parts.count k ∧ ∀ i ∈ p.parts, (k < i → p.parts.count i < 2) := by
      intro n; ext p
      rw [mem_largestRepeatedSet, largestRepeatedAtLeast_eq_iff_of_pos (by omega) hk,
        Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      refine ⟨fun ⟨h2k, hgt⟩ ↦ ⟨h2k, fun i _ hki ↦ hgt i hki⟩,
        fun ⟨h2k, hgt⟩ ↦ ⟨h2k, fun i hki ↦ ?_⟩⟩
      by_cases hi : i ∈ p.parts
      · exact hgt i hi hki
      · rw [Multiset.count_eq_zero.mpr hi]; omega
    simp_rw [hset]
    rw [powerSeriesMk_shift_count_ge hk 2
      (fun i c ↦ k < i → c < 2) (fun _ hlt ↦ absurd hlt (lt_irrefl k))]
    let g : ℕ → ℤ⟦X⟧ := fun i ↦
      (1 : ℤ⟦X⟧) +
        ∑' j : ℕ, (if k < i + 1 → j + 1 < 2 then (1 : ℤ) else 0) •
          (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))
    have htail_eq : (fun t : ℕ ↦ g (t + k)) =
        fun t : ℕ ↦ (1 : ℤ⟦X⟧) + PowerSeries.X ^ (t + k + 1) := by
      ext t
      dsimp only [g]
      have hkt : k < t + k + 1 := by omega
      have heq : ∀ j : ℕ,
          (if k < t + k + 1 → j + 1 < 2 then (1 : ℤ) else 0) = if j + 1 < 2 then 1 else 0 :=
        fun j ↦ if_congr ⟨fun h ↦ h hkt, fun h _ ↦ h⟩ rfl rfl
      simp_rw [heq, ← factor_lt_two_eq (t + k)]
    have htail_hp : HasProd (fun t : ℕ ↦ g (t + k))
        (qShiftedInf ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * (k + 1))) (PowerSeries.X ^ 2) *
          Ring.inverse (qShiftedInf ((PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) PowerSeries.X)) :=
      htail_eq ▸ hasProd_tail_distinct_int k
    have hprod_eq : PowerSeries.mk (fun n ↦ (#(countPredSet n (fun i c ↦ k < i → c < 2)) : ℤ)) =
        (∏ i ∈ Finset.range k, g i) *
          (qShiftedInf ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * (k + 1))) (PowerSeries.X ^ 2) *
            Ring.inverse (qShiftedInf ((PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) PowerSeries.X)) :=
      (hasProd_powerSeriesMk_countPredSet (fun i c ↦ k < i → c < 2)).unique
        htail_hp.prod_range_mul
    have hprefix : (∏ i ∈ Finset.range k, g i) =
        Ring.inverse (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X k) := by
      simpa only [g, zero_add, pow_one] using
        prod_range_genFunFactor_true 0 k (fun i c ↦ k < i → c < 2)
          fun i hi _ h ↦ absurd h (by omega)
    rw [hprod_eq, hprefix, mul_assoc]

/-- Generating-function proof of the Andrews–Deutsch partition equinumerosity: for all `n, k : ℕ`,
`#(divisibleCountSet n k 2) = #(largestRepeatedSet n k 2)`. -/
theorem card_divisibleCountSet_two_eq_via_qseries (n k : ℕ) :
    #(divisibleCountSet n k 2) = #(largestRepeatedSet n k 2) := by
  have hps : PowerSeries.mk (fun n ↦ (#(divisibleCountSet n k 2) : ℤ)) =
      PowerSeries.mk (fun n ↦ (#(largestRepeatedSet n k 2) : ℤ)) := by
    rw [powerSeries_divisibleCountSet_two_eq ℤ k, powerSeries_largestRepeatedSet_two_eq ℤ k,
      madhyastha_qseries_identity ℤ k]
  exact Int.ofNat.inj (by simpa using PowerSeries.ext_iff.mp hps n)

end Papers.arxiv_2312_09973
