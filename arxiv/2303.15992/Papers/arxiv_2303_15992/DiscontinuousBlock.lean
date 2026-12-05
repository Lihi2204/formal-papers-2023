module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.DenjoyKoksma

import PaperLib.Algebra.ContinuedFractions.Evaluation

/-!
# Preparatory Block Asymptotics for Sawtooth and Rational-Interval Indicator Sums

This module establishes the preparatory Ostrowski-block evaluations for centered circle-rotation
Birkhoff sums of the two building blocks of piecewise smooth observables with rational
discontinuities at horizons `N = b * convDen α (K - 1)`:

- **Sawtooth block asymptotics**: uniform approximation of
  `periodicBirkhoffSum (fun x ↦ Int.fract x - 1 / 2) α 0 (b * convDen α (K - 1))` by
  `(-1) ^ K * (b / 2) * (1 - b / cfPartQuotNat α K)` within explicit error `≤ 1` for every
  irrational `α : ℝ`, every `1 ≤ K`, and every `0 ≤ b ≤ cfPartQuotNat α K`.
- **Rational-interval indicator integrals, endpoint invariance, and centering**: evaluation of
  `∫ x in Ico 0 1, s.indicator 1 (Int.fract x)` on closed and half-open subintervals of `[0, 1]`,
  equality of `Set.Ico` and `Set.Icc` indicator Birkhoff sums along irrational orbits with rational
  endpoints and rational phase, and reduction of mean-centered local discrepancy observables.
- **Exact rational-interval indicator block formula and parity counterexample**: exact closed-form
  evaluation of `periodicBirkhoffSum` for `1_{[r₁ / s₁, r₂ / s₂]} ∘ Int.fract` (and its half-open
  and mean-centered counterparts) at `N = b * convDen α (k - 1)` whenever
  `b ≤ cfPartQuotNat α k / (2 * s₁ * s₂)`, together with a concrete irrational witness refuting
  the unadjusted `(-1) ^ (k - 1)` divisibility sign for even `k`.

## Main declarations

- `abs_fractCenteredBirkhoffSum_mul_convDen_sub_le`,
  `abs_periodicBirkhoffSum_sawtooth_mul_convDen_sub_le`,
  `exists_abs_periodicBirkhoffSum_sawtooth_mul_convDen_sub_le`: explicit `≤ 1` and uniform `O(1)`
  Ostrowski-block asymptotics for the centered sawtooth observable.
- `integral_indicator_Icc_fract_Ico`, `integral_indicator_Ico_fract_Ico`,
  `periodicBirkhoffSum_indicator_Ico_fract_eq_Icc`,
  `periodicBirkhoffSum_indicator_Icc_fract_sub_eq`,
  `periodicBirkhoffSum_indicator_Ico_fract_sub_eq`: unit-interval integrals, rational endpoint
  equivalence along irrational rotations, and mean-centering identities.
- `periodicBirkhoffSum_indicator_rat_Icc_mul_convDen`,
  `periodicBirkhoffSum_indicator_rat_Ico_mul_convDen`,
  `periodicBirkhoffSum_centered_indicator_rat_Icc_mul_convDen`,
  `periodicBirkhoffSum_centered_indicator_rat_Ico_mul_convDen`: exact evaluation of
  rational-interval indicator and local discrepancy Birkhoff sums at `b * convDen α (k - 1)`.
- `not_periodicBirkhoffSum_indicator_eq_neg_one_pow_formula`: concrete witness in `(0, 1)` refuting
  the literal `(-1) ^ (k - 1)` divisibility coefficient for arbitrarily large `k` and
  `cfPartQuotNat α k`.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`, Subsection 3.2, lines 545–618):
  - `\label{LemAsymptoticsSN}` (Lemma 3.2, lines 547–579):
    `abs_fractCenteredBirkhoffSum_mul_convDen_sub_le`,
    `abs_periodicBirkhoffSum_sawtooth_mul_convDen_sub_le`,
    `exists_abs_periodicBirkhoffSum_sawtooth_mul_convDen_sub_le`.
  - `\label{prop_telescopic_part}` (Lemma 3.3, lines 582–617):
    `integral_indicator_Icc_fract_Ico`, `integral_indicator_Ico_fract_Ico`,
    `periodicBirkhoffSum_indicator_Ico_fract_eq_Icc`,
    `periodicBirkhoffSum_indicator_Icc_fract_sub_eq`,
    `periodicBirkhoffSum_indicator_Ico_fract_sub_eq`,
    `periodicBirkhoffSum_indicator_rat_Icc_mul_convDen`,
    `periodicBirkhoffSum_indicator_rat_Ico_mul_convDen`,
    `periodicBirkhoffSum_centered_indicator_rat_Icc_mul_convDen`,
    `periodicBirkhoffSum_centered_indicator_rat_Ico_mul_convDen`,
    `not_periodicBirkhoffSum_indicator_eq_neg_one_pow_formula`.
-/

@[expose] public section

open Dynamics Finset MeasureTheory Set
open PaperLib.Dynamics
open scoped ENNReal

namespace Papers.arxiv_2303_15992

/-! ### Sawtooth Block Asymptotics -/

section SawtoothBlock

/-- Explicit Ostrowski-block bound for `fractCenteredBirkhoffSum`: for every irrational `α : ℝ`,
every `1 ≤ K`, and every `b ≤ cfPartQuotNat α K`, `fractCenteredBirkhoffSum α (b * convDen α (K-1))`
is within `1` of `(-1) ^ K * (b / 2) * (1 - b / cfPartQuotNat α K)`. -/
theorem abs_fractCenteredBirkhoffSum_mul_convDen_sub_le {α : ℝ} (hα : Irrational α)
    {K b : ℕ} (hK : 1 ≤ K) (hb : b ≤ cfPartQuotNat α K) :
    |fractCenteredBirkhoffSum α (b * convDen α (K - 1)) -
        (-1 : ℝ) ^ K * ((b : ℝ) / 2) * (1 - (b : ℝ) / (cfPartQuotNat α K : ℝ))| ≤ 1 := by
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [Nat.add_sub_cancel]
  rcases eq_or_ne b 0 with rfl | hb_ne
  · simp
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb_ne
  set a : ℕ := cfPartQuotNat α (ℓ + 1)
  have ha_one : 1 ≤ a := one_le_cfPartQuotNat_succ hα ℓ
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_one
  by_cases htop : ℓ = 0 ∧ b = a
  · rcases htop with ⟨rfl, rfl⟩
    have hN : a * convDen α 0 = convDen α 1 := by rw [convDen_zero, mul_one, convDen_one]
    rw [hN, div_self ha_pos.ne', sub_self, mul_zero, sub_zero, ← periodicBirkhoffSum_sawtooth_zero]
    let saw : ℝ → ℝ := fun x ↦ Int.fract x - 1 / 2
    have hsaw_per : Function.Periodic saw 1 := fun x ↦ by simp [saw]
    have hsaw_var : eVariationOn saw (Set.Ico (0 : ℝ) 1) = 1 := eVariationOn_sawtooth_Ico
    have hsaw_bv : BoundedVariationOn saw (Set.Ico (0 : ℝ) 1) := by
      rw [BoundedVariationOn, hsaw_var]; exact ENNReal.one_ne_top
    have hdk := abs_periodicBirkhoffSum_convDen_zero_le_Ico hsaw_per hsaw_bv hα 1
    rwa [hsaw_var, ENNReal.toReal_one] at hdk
  · have hguard : ℓ ≠ 0 ∨ 2 ≤ cfPartQuotNat α 1 := by
      rcases eq_or_ne ℓ 0 with rfl | hℓ
      · right
        have hba : b ≠ a := fun h ↦ htop ⟨rfl, h⟩
        change 2 ≤ a; omega
      · exact Or.inl hℓ
    let d : ℕ → ℕ := fun j ↦ if j = ℓ then b else 0
    have hd_adm : IsOstrowskiAdmissible α (ℓ + 1) d := by
      rw [isOstrowskiAdmissible_iff]
      refine ⟨fun _ ↦ ?_, fun j _ ↦ ?_, fun j hj _ ↦ ?_⟩
      · dsimp only [d]
        split_ifs with h0
        · subst h0
          have hba : b ≠ a := fun h ↦ htop ⟨rfl, h⟩
          change b < a; omega
        · exact one_le_cfPartQuotNat_succ hα 0
      · dsimp only [d]
        split_ifs with hj
        · subst hj; exact hb
        · exact Nat.zero_le _
      · dsimp only [d]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hsum_d : ∑ j ∈ Finset.range (ℓ + 1), d j * convDen α j = b * convDen α ℓ := by
      rw [Finset.sum_eq_single ℓ]
      · simp [d]
      · intro j _ hj; simp [d, hj]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self ℓ)) hmem
    have hK_len : ((ℓ + 1 : ℕ) : ℕ∞) ≤ cfLength α := by
      rw [cfLength_eq_top_iff.mpr hα]; exact le_top
    have hN_lt : b * convDen α ℓ < convDen α (ℓ + 1) :=
      hsum_d ▸ sum_mul_convDen_lt_of_isOstrowskiAdmissible hd_adm le_rfl
    have hdig : ∀ j < ℓ + 1, ostrowskiDigit α (b * convDen α ℓ) j = d j := fun j hj ↦
      (ostrowskiDigit_unique hK_len hd_adm hsum_d j hj).symm
    rw [ostrowski_fractCenteredBirkhoffSum_eq_of_irrational hα hN_lt]
    set D : ℝ := Real.distInt ((convDen α ℓ : ℝ) * α)
    have houter :
        (∑ j ∈ Finset.range (ℓ + 1),
          (-1 : ℝ) ^ (j + 1) * (ostrowskiDigit α (b * convDen α ℓ) j : ℝ) *
            ((1 - (ostrowskiDigit α (b * convDen α ℓ) j : ℝ) * (convDen α j : ℝ) *
                Real.distInt ((convDen α j : ℝ) * α)) / 2 -
              Real.distInt ((convDen α j : ℝ) * α) *
                (∑ i ∈ Finset.range j,
                  (ostrowskiDigit α (b * convDen α ℓ) i : ℝ) * (convDen α i : ℝ)) -
              Real.distInt ((convDen α j : ℝ) * α) / 2)) =
          (-1 : ℝ) ^ (ℓ + 1) * (b : ℝ) *
            ((1 - (b : ℝ) * (convDen α ℓ : ℝ) * D) / 2 - D / 2) := by
      rw [Finset.sum_eq_single ℓ]
      · have hdig_ℓ : ostrowskiDigit α (b * convDen α ℓ) ℓ = b := by
          rw [hdig ℓ (Nat.lt_succ_self ℓ)]; simp [d]
        have hinner : (∑ i ∈ Finset.range ℓ,
            (ostrowskiDigit α (b * convDen α ℓ) i : ℝ) * (convDen α i : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi_lt : i < ℓ := Finset.mem_range.mp hi
          rw [hdig i (Nat.lt_succ_of_lt hi_lt)]; simp [d, hi_lt.ne]
        rw [hdig_ℓ, hinner, mul_zero, sub_zero]
      · intro j hj hj_ne
        rw [hdig j (Finset.mem_range.mp hj)]; simp [d, hj_ne]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self ℓ)) hmem
    rw [houter]
    have hℓ_lt : (ℓ : ℕ∞) < cfLength α := by
      rw [cfLength_eq_top_iff.mpr hα]; exact WithTop.coe_lt_top ℓ
    obtain ⟨hlo, hhi⟩ := convDen_mul_distInt_bounds hℓ_lt hguard
    change ((a : ℝ) + 2)⁻¹ ≤ (convDen α ℓ : ℝ) * D at hlo
    change (convDen α ℓ : ℝ) * D ≤ (a : ℝ)⁻¹ at hhi
    have hrew :
        (-1 : ℝ) ^ (ℓ + 1) * (b : ℝ) *
            ((1 - (b : ℝ) * (convDen α ℓ : ℝ) * D) / 2 - D / 2) -
          (-1 : ℝ) ^ (ℓ + 1) * ((b : ℝ) / 2) * (1 - (b : ℝ) / (a : ℝ)) =
        (-1 : ℝ) ^ (ℓ + 1) *
          (((b : ℝ) ^ 2 / 2) * ((a : ℝ)⁻¹ - (convDen α ℓ : ℝ) * D) - (b : ℝ) * D / 2) := by
      rw [div_eq_mul_inv (b : ℝ) (a : ℝ)]; ring
    rw [hrew, abs_mul, abs_neg_one_pow, one_mul]
    set X : ℝ := ((b : ℝ) ^ 2 / 2) * ((a : ℝ)⁻¹ - (convDen α ℓ : ℝ) * D)
    set Y : ℝ := (b : ℝ) * D / 2
    have hX_nonneg : 0 ≤ X := mul_nonneg (by positivity) (sub_nonneg.mpr hhi)
    have hba_real : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hb
    have hX_le : X ≤ 1 := by
      have hgap : (a : ℝ)⁻¹ - (convDen α ℓ : ℝ) * D ≤ 2 / ((a : ℝ) * ((a : ℝ) + 2)) := by
        have hdiff : (a : ℝ)⁻¹ - ((a : ℝ) + 2)⁻¹ = 2 / ((a : ℝ) * ((a : ℝ) + 2)) := by
          have ha2 : (a : ℝ) + 2 ≠ 0 := by positivity
          field_simp [ha_pos.ne', ha2]; ring
        linarith
      calc X ≤ ((b : ℝ) ^ 2 / 2) * (2 / ((a : ℝ) * ((a : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hgap (by positivity)
        _ = (b : ℝ) ^ 2 / ((a : ℝ) * ((a : ℝ) + 2)) := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have hD_nonneg : 0 ≤ D := Real.distInt_nonneg _
    have hY_nonneg : 0 ≤ Y := by positivity
    have hY_le : Y ≤ 1 / 2 := by
      have hq1 : (1 : ℝ) ≤ (convDen α ℓ : ℝ) := by exact_mod_cast one_le_convDen hα ℓ
      have hD_le : D ≤ (a : ℝ)⁻¹ := by nlinarith
      have hb_pos' : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      calc Y = ((b : ℝ) / 2) * D := by ring
        _ ≤ ((b : ℝ) / 2) * (a : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hD_le (by positivity)
        _ = ((b : ℝ) / (a : ℝ)) / 2 := by rw [div_eq_mul_inv (b : ℝ) (a : ℝ)]; ring
        _ ≤ 1 / 2 := by linarith [(div_le_one ha_pos).mpr hba_real]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit Ostrowski-block bound for `periodicBirkhoffSum` of the centered sawtooth observable
`x ↦ Int.fract x - 1 / 2` at phase `0`: for every irrational `α : ℝ`, every `1 ≤ K`, and every
`b ≤ cfPartQuotNat α K`, the Birkhoff sum at `b * convDen α (K - 1)` is within `1` of
`(-1) ^ K * (b / 2) * (1 - b / cfPartQuotNat α K)`. -/
theorem abs_periodicBirkhoffSum_sawtooth_mul_convDen_sub_le {α : ℝ} (hα : Irrational α)
    {K b : ℕ} (hK : 1 ≤ K) (hb : b ≤ cfPartQuotNat α K) :
    |periodicBirkhoffSum (fun x ↦ Int.fract x - 1 / 2) α 0 (b * convDen α (K - 1)) -
        (-1 : ℝ) ^ K * ((b : ℝ) / 2) * (1 - (b : ℝ) / (cfPartQuotNat α K : ℝ))| ≤ 1 := by
  rw [periodicBirkhoffSum_sawtooth_zero]
  exact abs_fractCenteredBirkhoffSum_mul_convDen_sub_le hα hK hb

/-- Uniform `O(1)` asymptotic form of the centered sawtooth block evaluation across all irrational
rotations `α : ℝ`, all `1 ≤ K`, and all `b ≤ cfPartQuotNat α K`. -/
theorem exists_abs_periodicBirkhoffSum_sawtooth_mul_convDen_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K → b ≤ cfPartQuotNat α K →
      |periodicBirkhoffSum (fun x ↦ Int.fract x - 1 / 2) α 0 (b * convDen α (K - 1)) -
          (-1 : ℝ) ^ K * ((b : ℝ) / 2) * (1 - (b : ℝ) / (cfPartQuotNat α K : ℝ))| ≤ C :=
  ⟨1, one_pos, fun hα _ _ hK hb ↦ abs_periodicBirkhoffSum_sawtooth_mul_convDen_sub_le hα hK hb⟩

end SawtoothBlock

/-! ### Rational-Interval Indicator Integrals, Endpoint Equivalence, and Mean-Centering -/

section IndicatorEquivalence

/-- For `0 ≤ a ≤ b ≤ 1`, the integral of `x ↦ (Set.Ico a b).indicator 1 (Int.fract x)` over
`[0, 1)` equals `b - a`. -/
theorem integral_indicator_Ico_fract_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Set.Ico (0 : ℝ) 1, (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x) = b - a := by
  have heq : Set.EqOn (fun x : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x))
      ((Set.Ico a b).indicator (1 : ℝ → ℝ)) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only; rw [Int.fract_eq_self.mpr hx]
  have hsub : Set.Ico a b ⊆ Set.Ico (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans_le hb⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heq,
    MeasureTheory.setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub,
    show (1 : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from rfl, MeasureTheory.setIntegral_const,
    Real.volume_real_Ico, smul_eq_mul, mul_one, max_eq_left (sub_nonneg.mpr hab)]

/-- For `0 ≤ a ≤ b ≤ 1`, the integral of `x ↦ (Set.Icc a b).indicator 1 (Int.fract x)` over
`[0, 1)` equals `b - a`. -/
theorem integral_indicator_Icc_fract_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Set.Ico (0 : ℝ) 1, (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x) = b - a := by
  have heq : Set.EqOn (fun x : ℝ ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x))
      ((Set.Icc a b).indicator (1 : ℝ → ℝ)) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only; rw [Int.fract_eq_self.mpr hx]
  have hinter : (Set.Ico (0 : ℝ) 1 ∩ Set.Icc a b : Set ℝ) =ᵐ[volume] Set.Ico a b := by
    rcases eq_or_lt_of_le hb with rfl | hblt
    · have heq_set : Set.Ico (0 : ℝ) 1 ∩ Set.Icc a 1 = Set.Ico a 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩, fun h ↦ ⟨⟨ha.trans h.1, h.2⟩, ⟨h.1, h.2.le⟩⟩⟩
      simp [heq_set]
    · have heq_set : Set.Ico (0 : ℝ) 1 ∩ Set.Icc a b = Set.Icc a b :=
        Set.inter_eq_right.mpr fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans_lt hblt⟩
      rw [heq_set]; exact Ico_ae_eq_Icc.symm
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heq,
    MeasureTheory.setIntegral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_congr_set hinter,
    show (1 : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from rfl, MeasureTheory.setIntegral_const,
    Real.volume_real_Ico, smul_eq_mul, mul_one, max_eq_left (sub_nonneg.mpr hab)]

private lemma irrational_fract_natCast_mul_add_ratCast {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hn : 1 ≤ n) (q : ℚ) : Irrational (Int.fract ((n : ℝ) * α + (q : ℝ))) := by
  have hmul : Irrational ((n : ℝ) * α) := by
    have h : Irrational (((n : ℚ) : ℝ) * α) := hα.ratCast_mul (by exact_mod_cast (by omega : n ≠ 0))
    simpa using h
  have hshift : Irrational ((n : ℝ) * α + (q : ℝ)) := hmul.add_ratCast q
  rw [Int.fract]
  exact hshift.sub_intCast _

/-- Along any irrational rotation `α` and rational phase `q : ℚ`, the centered Birkhoff sums of
`1_{[a, b)} ∘ Int.fract` and `1_{[a, b]} ∘ Int.fract` agree for all rational endpoints
`0 ≤ a ≤ b ≤ 1` and all horizons `N : ℕ`. -/
theorem periodicBirkhoffSum_indicator_Ico_fract_eq_Icc {α : ℝ} (hα : Irrational α)
    {a b : ℚ} (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) ≤ (b : ℝ)) (hb : (b : ℝ) ≤ 1) (q : ℚ) (N : ℕ) :
    periodicBirkhoffSum
        (fun x ↦ (Set.Ico (a : ℝ) (b : ℝ)).indicator 1 (Int.fract x)) α (q : ℝ) N =
      periodicBirkhoffSum
        (fun x ↦ (Set.Icc (a : ℝ) (b : ℝ)).indicator 1 (Int.fract x)) α (q : ℝ) N := by
  refine periodicBirkhoffSum_congr_orbit (fun n hn ↦ ?_) ?_
  · have hirr := irrational_fract_natCast_mul_add_ratCast hα (Finset.mem_Icc.mp hn).1 q
    have hne : Int.fract ((n : ℝ) * α + (q : ℝ)) ≠ (b : ℝ) := fun heq ↦ hirr ⟨b, heq.symm⟩
    by_cases hmem : Int.fract ((n : ℝ) * α + (q : ℝ)) ∈ Set.Icc (a : ℝ) (b : ℝ)
    · have hmem' : Int.fract ((n : ℝ) * α + (q : ℝ)) ∈ Set.Ico (a : ℝ) (b : ℝ) :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
    · have hmem' : Int.fract ((n : ℝ) * α + (q : ℝ)) ∉ Set.Ico (a : ℝ) (b : ℝ) := fun h ↦
        hmem (Set.Ico_subset_Icc_self h)
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
  · rw [integral_indicator_Ico_fract_Ico ha hab hb, integral_indicator_Icc_fract_Ico ha hab hb]

/-- Mean-centering identity for `1_{[a, b]} ∘ Int.fract`: subtracting `b - a` leaves
`periodicBirkhoffSum` unchanged and reduces it to the raw finite sum for `0 ≤ a ≤ b ≤ 1`. -/
theorem periodicBirkhoffSum_indicator_Icc_fract_sub_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum
        (fun x ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a)) α q N =
      periodicBirkhoffSum (fun x ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x)) α q N ∧
    periodicBirkhoffSum
        (fun x ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a)) α q N =
      ∑ n ∈ Finset.Icc 1 N,
        ((Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract ((n : ℝ) * α + q)) - (b - a)) := by
  have hint_ind : IntegrableOn (fun x : ℝ ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x))
      (Set.Ico (0 : ℝ) 1) := by
    have heq : Set.EqOn (fun x : ℝ ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x))
        ((Set.Icc a b).indicator (1 : ℝ → ℝ)) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
      dsimp only; rw [Int.fract_eq_self.mpr hx]
    exact ((integrableOn_const (hs := by simp)).indicator measurableSet_Icc).congr_fun
      heq.symm measurableSet_Ico
  have hconst : IntegrableOn (fun _ : ℝ ↦ b - a) (Set.Ico (0 : ℝ) 1) :=
    integrableOn_const (hs := by simp)
  have h1 : periodicBirkhoffSum
        (fun x ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a)) α q N =
      periodicBirkhoffSum (fun x ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x)) α q N := by
    rw [periodicBirkhoffSum_sub_fun hint_ind hconst, periodicBirkhoffSum_const, sub_zero]
  refine ⟨h1, ?_⟩
  rw [h1, periodicBirkhoffSum_def, integral_indicator_Icc_fract_Ico ha hab hb,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Mean-centering identity for `1_{[a, b)} ∘ Int.fract`: subtracting `b - a` leaves
`periodicBirkhoffSum` unchanged and reduces it to the raw finite sum for `0 ≤ a ≤ b ≤ 1`. -/
theorem periodicBirkhoffSum_indicator_Ico_fract_sub_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum
        (fun x ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a)) α q N =
      periodicBirkhoffSum (fun x ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x)) α q N ∧
    periodicBirkhoffSum
        (fun x ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a)) α q N =
      ∑ n ∈ Finset.Icc 1 N,
        ((Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract ((n : ℝ) * α + q)) - (b - a)) := by
  have hint_ind : IntegrableOn (fun x : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x))
      (Set.Ico (0 : ℝ) 1) := by
    have heq : Set.EqOn (fun x : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x))
        ((Set.Ico a b).indicator (1 : ℝ → ℝ)) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
      dsimp only; rw [Int.fract_eq_self.mpr hx]
    exact ((integrableOn_const (hs := by simp)).indicator measurableSet_Ico).congr_fun
      heq.symm measurableSet_Ico
  have hconst : IntegrableOn (fun _ : ℝ ↦ b - a) (Set.Ico (0 : ℝ) 1) :=
    integrableOn_const (hs := by simp)
  have h1 : periodicBirkhoffSum
        (fun x ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a)) α q N =
      periodicBirkhoffSum (fun x ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x)) α q N := by
    rw [periodicBirkhoffSum_sub_fun hint_ind hconst, periodicBirkhoffSum_const, sub_zero]
  refine ⟨h1, ?_⟩
  rw [h1, periodicBirkhoffSum_def, integral_indicator_Ico_fract_Ico ha hab hb,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

end IndicatorEquivalence

/-! ### Exact Rational-Interval Indicator Block Formula and Parity Counterexample -/

section IndicatorBlock

private lemma sum_range_ite_lt {m K : ℕ} (hKm : K ≤ m) :
    ∑ i ∈ Finset.range m, (if i < K then (1 : ℝ) else 0) = (K : ℝ) := by
  have hsub : (Finset.range m).filter (· < K) = Finset.range K := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← Finset.sum_filter, hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma sum_range_ite_wrap_le {m K : ℕ} (hm : 1 ≤ m) (hKm : K ≤ m) :
    ∑ i ∈ Finset.range m, (if (if i = 0 then m else i) ≤ K then (1 : ℝ) else 0) = (K : ℝ) := by
  rcases eq_or_lt_of_le hKm with hEq | hlt
  · subst hEq
    have hall : ∀ i ∈ Finset.range K,
        (if (if i = 0 then K else i) ≤ K then (1 : ℝ) else 0) = 1 := fun i hi ↦ by
      have hi_lt : i < K := Finset.mem_range.mp hi
      have hle_K : (if i = 0 then K else i) ≤ K := by split_ifs <;> omega
      exact ite_eq_left hle_K
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hsub : (Finset.range m).filter (fun i ↦ (if i = 0 then m else i) ≤ K) =
        Finset.Icc 1 K := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      split_ifs <;> omega
    rw [← Finset.sum_filter, hsub, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one]

private lemma sum_grid_fract_lt_rat {m r s ℓ : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hcop : Nat.Coprime r s) (hrs : r ≤ s) {η : ℕ → ℝ}
    (hη : ∀ i < m, 0 < η i ∧ η i < 1 / (s : ℝ)) :
    (∑ i ∈ Finset.range m,
        (if Int.fract (((i : ℝ) + (-1 : ℝ) ^ ℓ * η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ)
          then (1 : ℝ) else 0)) =
      (m : ℝ) * ((r : ℝ) / (s : ℝ)) + (if Odd (ℓ + 1) then 1 else 0) -
        Int.fract (((r : ℝ) / (s : ℝ)) * (m : ℝ)) -
        (if Odd (ℓ + 1) ∧ s ∣ m then 1 else 0) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h1s_le : 1 / (s : ℝ) ≤ 1 := (div_le_one hsR).mpr (by exact_mod_cast hs)
  set q : ℕ := (r * m) / s
  set rem : ℕ := (r * m) % s
  have hdiv_nat : s * q + rem = r * m := Nat.div_add_mod (r * m) s
  have hrem_lt : rem < s := Nat.mod_lt (r * m) hs
  have hrm_eq : ((r : ℝ) / (s : ℝ)) * (m : ℝ) = (q : ℝ) + (rem : ℝ) / (s : ℝ) := by
    have hcast : (s : ℝ) * (q : ℝ) + (rem : ℝ) = (r : ℝ) * (m : ℝ) := by exact_mod_cast hdiv_nat
    field_simp [hsR.ne']; linarith
  have hrem_div_lt : (rem : ℝ) / (s : ℝ) < 1 :=
    (div_lt_one hsR).mpr (by exact_mod_cast hrem_lt)
  have hfract_rm : Int.fract (((r : ℝ) / (s : ℝ)) * (m : ℝ)) = (rem : ℝ) / (s : ℝ) := by
    rw [hrm_eq, show (q : ℝ) = ((q : ℤ) : ℝ) by simp, Int.fract_intCast_add,
      Int.fract_eq_self.mpr ⟨by positivity, hrem_div_lt⟩]
  have hdvd_iff : rem = 0 ↔ s ∣ m := by
    rw [Nat.dvd_iff_mod_eq_zero.symm]
    exact ⟨fun h ↦ hcop.symm.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h r⟩
  have hrm_le : r * m ≤ s * m := Nat.mul_le_mul_right m hrs
  have hq_le_m : q ≤ m :=
    Nat.le_of_mul_le_mul_left (by omega : s * q ≤ s * m) hs
  rw [hfract_rm, show (m : ℝ) * ((r : ℝ) / (s : ℝ)) = ((r : ℝ) / (s : ℝ)) * (m : ℝ) by ring,
    hrm_eq]
  rcases Nat.even_or_odd ℓ with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hodd : Odd (t + t + 1) := ⟨t, by ring⟩
    have hpow : (-1 : ℝ) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
    simp only [hodd, true_and, ↓reduceIte, hpow, one_mul]
    have hpt_fract : ∀ i < m, Int.fract (((i : ℝ) + η i) / (m : ℝ)) =
        ((i : ℝ) + η i) / (m : ℝ) := fun i hi ↦ by
      obtain ⟨h0, h1⟩ := hη i hi
      have hi_le : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
      exact Int.fract_eq_self.mpr ⟨by positivity,
        (div_lt_one hmR).mpr (by linarith)⟩
    by_cases hdvd : s ∣ m
    · have hrem0 : rem = 0 := hdvd_iff.mpr hdvd
      simp only [hdvd, ↓reduceIte, hrem0, Nat.cast_zero, zero_div, add_zero, sub_zero]
      have hcongr : ∀ i ∈ Finset.range m,
          (if Int.fract (((i : ℝ) + η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ) then (1 : ℝ) else 0) =
            if i < q then 1 else 0 := fun i hi ↦ by
        have hi_lt : i < m := Finset.mem_range.mp hi
        obtain ⟨h0, h1⟩ := hη i hi_lt
        rw [hpt_fract i hi_lt]
        by_cases hiq : i < q
        · have hiqR : (i : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hiq
          have hlt_val : ((i : ℝ) + η i) / (m : ℝ) < (r : ℝ) / (s : ℝ) := by
            rw [div_lt_iff₀ hmR, hrm_eq, hrem0]; norm_num; linarith
          rw [ite_eq_left hlt_val, ite_eq_left hiq]
        · have hqiR : (q : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.le_of_not_lt hiq
          have hge_val : ¬ (((i : ℝ) + η i) / (m : ℝ) < (r : ℝ) / (s : ℝ)) := by
            rw [div_lt_iff₀ hmR, hrm_eq, hrem0]; norm_num; linarith
          rw [ite_eq_right hge_val, ite_eq_right hiq]
      rw [Finset.sum_congr rfl hcongr, sum_range_ite_lt hq_le_m]; ring
    · have hrem_pos : 1 ≤ rem := Nat.pos_of_ne_zero (mt hdvd_iff.mp hdvd)
      have hq_lt_m : q + 1 ≤ m :=
        Nat.lt_of_mul_lt_mul_left (by omega : s * q < s * m)
      simp only [hdvd, ↓reduceIte, sub_zero]
      have h1s_le_rem : 1 / (s : ℝ) ≤ (rem : ℝ) / (s : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hrem_pos) hsR.le
      have hcongr : ∀ i ∈ Finset.range m,
          (if Int.fract (((i : ℝ) + η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ) then (1 : ℝ) else 0) =
            if i < q + 1 then 1 else 0 := fun i hi ↦ by
        have hi_lt : i < m := Finset.mem_range.mp hi
        obtain ⟨h0, h1⟩ := hη i hi_lt
        rw [hpt_fract i hi_lt]
        by_cases hiq : i < q + 1
        · have hiqR : (i : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hiq
          have hlt_val : ((i : ℝ) + η i) / (m : ℝ) < (r : ℝ) / (s : ℝ) := by
            rw [div_lt_iff₀ hmR, hrm_eq]; linarith
          rw [ite_eq_left hlt_val, ite_eq_left hiq]
        · have hqiR : (q : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ i)
          have hge_val : ¬ (((i : ℝ) + η i) / (m : ℝ) < (r : ℝ) / (s : ℝ)) := by
            rw [div_lt_iff₀ hmR, hrm_eq]; linarith
          rw [ite_eq_right hge_val, ite_eq_right hiq]
      rw [Finset.sum_congr rfl hcongr, sum_range_ite_lt hq_lt_m]; push_cast; ring
  · have hnot_odd : ¬ Odd (2 * t + 1 + 1) := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, Nat.not_odd_iff_even]
      exact even_two_mul (t + 1)
    have hpow : (-1 : ℝ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp only [hnot_odd, false_and, ↓reduceIte, hpow, neg_one_mul, ← sub_eq_add_neg]
    have hrem_bound : (rem : ℝ) / (s : ℝ) ≤ 1 - 1 / (s : ℝ) := by
      have hle : (rem : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hrem_lt
      have h1 : ((s : ℝ) - 1) / (s : ℝ) = 1 - 1 / (s : ℝ) := by field_simp [hsR.ne']
      rw [← h1]
      exact div_le_div_of_nonneg_right (by linarith) hsR.le
    have hcongr : ∀ i ∈ Finset.range m,
        (if Int.fract (((i : ℝ) - η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ) then (1 : ℝ) else 0) =
          if (if i = 0 then m else i) ≤ q then 1 else 0 := fun i hi ↦ by
      have hi_lt : i < m := Finset.mem_range.mp hi
      obtain ⟨h0, h1⟩ := hη i hi_lt
      have hfr : Int.fract (((i : ℝ) - η i) / (m : ℝ)) =
          (((if i = 0 then m else i : ℕ) : ℝ) - η i) / (m : ℝ) := by
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceIte, Nat.cast_zero, zero_sub]
          have hrew : -η 0 / (m : ℝ) = ((-1 : ℤ) : ℝ) + ((m : ℝ) - η 0) / (m : ℝ) := by
            push_cast; field_simp [hmR.ne']; ring
          rw [hrew, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨?_, ?_⟩]
          · exact div_nonneg (by linarith) hmR.le
          · exact (div_lt_one hmR).mpr (by linarith)
        · simp only [hi0, ↓reduceIte]
          have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
          have him : (i : ℝ) < (m : ℝ) := by exact_mod_cast hi_lt
          exact Int.fract_eq_self.mpr ⟨div_nonneg (by linarith) hmR.le,
            (div_lt_one hmR).mpr (by linarith)⟩
      rw [hfr]
      set ti : ℕ := if i = 0 then m else i
      by_cases hti : ti ≤ q
      · have htiR : (ti : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hti
        have hlt_val : ((ti : ℝ) - η i) / (m : ℝ) < (r : ℝ) / (s : ℝ) := by
          rw [div_lt_iff₀ hmR, hrm_eq]
          have : 0 ≤ (rem : ℝ) / (s : ℝ) := by positivity
          linarith
        rw [ite_eq_left hlt_val, ite_eq_left hti]
      · have htiR : (q : ℝ) + 1 ≤ (ti : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ ti)
        have hge_val : ¬ (((ti : ℝ) - η i) / (m : ℝ) < (r : ℝ) / (s : ℝ)) := by
          rw [div_lt_iff₀ hmR, hrm_eq]; linarith
        rw [ite_eq_right hge_val, ite_eq_right hti]
    rw [Finset.sum_congr rfl hcongr, sum_range_ite_wrap_le hm hq_le_m]; ring

private lemma sum_block_fract_lt_rat {α : ℝ} (hα : Irrational α) (ℓ j : ℕ)
    {r s : ℕ} (hs : 1 ≤ s) (hcop : Nat.Coprime r s) (hrs : r ≤ s)
    (hbound : ∀ n ∈ Finset.Icc 1 (convDen α ℓ),
      (((n + j * convDen α ℓ : ℕ) : ℝ) * cfApproxDist α ℓ) < 1 / (s : ℝ)) :
    (∑ n ∈ Finset.Icc 1 (convDen α ℓ),
        (if Int.fract (((n + j * convDen α ℓ : ℕ) : ℝ) * α) < (r : ℝ) / (s : ℝ)
          then (1 : ℝ) else 0)) =
      (convDen α ℓ : ℝ) * ((r : ℝ) / (s : ℝ)) + (if Odd (ℓ + 1) then 1 else 0) -
        Int.fract (((r : ℝ) / (s : ℝ)) * (convDen α ℓ : ℝ)) -
        (if Odd (ℓ + 1) ∧ s ∣ convDen α ℓ then 1 else 0) := by
  classical
  set m : ℕ := convDen α ℓ
  set p : ℤ := convNum α ℓ
  have hm : 1 ≤ m := one_le_convDen hα ℓ
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let res : ℕ → ℕ := fun n ↦ (((n : ℤ) * p) % (m : ℤ)).toNat
  have hres_cast : ∀ n, (res n : ℤ) = ((n : ℤ) * p) % (m : ℤ) := fun n ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
  have hres_lt : ∀ n, res n < m := fun n ↦ by
    have hlt := Int.emod_lt_of_pos ((n : ℤ) * p) hmZ
    rw [← hres_cast n] at hlt; exact_mod_cast hlt
  have hinj : Set.InjOn res (Finset.Icc 1 m) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
    have hmod : ((n₁ : ℤ) * p) % (m : ℤ) = ((n₂ : ℤ) * p) % (m : ℤ) := by
      rw [← hres_cast n₁, ← hres_cast n₂, heq]
    have hdvd_p : (m : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) * p := by
      have hsub : (n₁ : ℤ) * p - (n₂ : ℤ) * p = ((n₁ : ℤ) - (n₂ : ℤ)) * p := by ring
      rw [← hsub, Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    have hcop_pm := (isCoprime_convNum_convDen_of_le_cfLength α ℓ).symm
    obtain ⟨d, hd⟩ := hcop_pm.dvd_of_dvd_mul_right hdvd_p
    have hd0 : d = 0 := by nlinarith
    rw [hd0, mul_zero] at hd; omega
  have himg : (Finset.Icc 1 m).image res = Finset.range m := by
    refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) ?_
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hi; exact Finset.mem_range.mpr (hres_lt n)
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have herr : (m : ℝ) * α - (p : ℝ) = (-1 : ℝ) ^ ℓ * cfApproxDist α ℓ := by
    have hs := cfApproxDist_eq_neg_one_pow_mul hα ℓ
    have hmul := congrArg ((-1 : ℝ) ^ ℓ * ·) hs
    rw [← mul_assoc, ← mul_pow] at hmul
    norm_num at hmul
    exact hmul.symm
  have hα_eq : α = (p : ℝ) / (m : ℝ) + (-1 : ℝ) ^ ℓ * cfApproxDist α ℓ / (m : ℝ) := by
    field_simp [hmR.ne']; linarith
  have hsurj : ∀ i < m, ∃ n ∈ Finset.Icc 1 m, res n = i := fun i hi ↦
    Finset.mem_image.mp (himg.symm ▸ Finset.mem_range.mpr hi)
  let g : ℕ → ℕ := fun i ↦ if hi : i < m then (hsurj i hi).choose else 0
  have hg_mem : ∀ i < m, g i ∈ Finset.Icc 1 m := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.1
  have hg_res : ∀ i < m, res (g i) = i := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.2
  let η : ℕ → ℝ := fun i ↦ ((g i + j * m : ℕ) : ℝ) * cfApproxDist α ℓ
  have hη : ∀ i < m, 0 < η i ∧ η i < 1 / (s : ℝ) := fun i hi ↦ by
    have hgi := hg_mem i hi
    have hpos_n : (0 : ℝ) < ((g i + j * m : ℕ) : ℝ) := by
      have := (Finset.mem_Icc.mp hgi).1
      exact_mod_cast (by omega : 0 < g i + j * m)
    exact ⟨mul_pos hpos_n (cfApproxDist_pos hα ℓ), hbound (g i) hgi⟩
  have hsum_bij :
      (∑ n ∈ Finset.Icc 1 m,
          (if Int.fract (((n + j * m : ℕ) : ℝ) * α) < (r : ℝ) / (s : ℝ)
            then (1 : ℝ) else 0)) =
        ∑ i ∈ Finset.range m,
          (if Int.fract (((i : ℝ) + (-1 : ℝ) ^ ℓ * η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ)
            then (1 : ℝ) else 0) := by
    rw [← Finset.sum_bij (fun i _ ↦ g i)
      (fun i hi ↦ hg_mem i (Finset.mem_range.mp hi))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        rw [← hg_res i₁ (Finset.mem_range.mp hi₁), ← hg_res i₂ (Finset.mem_range.mp hi₂), h])
      (fun n hn ↦ ⟨res n, Finset.mem_range.mpr (hres_lt n),
        hinj (hg_mem (res n) (hres_lt n)) hn (hg_res (res n) (hres_lt n))⟩)
      (fun _ _ ↦ rfl)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    set c : ℤ := ((g i : ℤ) * p) / (m : ℤ)
    have hdiv_int : (g i : ℤ) * p = (m : ℤ) * c + (i : ℤ) := by
      have h := (Int.mul_ediv_add_emod ((g i : ℤ) * p) (m : ℤ)).symm
      rwa [← hres_cast (g i), hg_res i hi_lt] at h
    have hdiv_real : (g i : ℝ) * (p : ℝ) = (m : ℝ) * (c : ℝ) + (i : ℝ) := by
      exact_mod_cast hdiv_int
    have harg : ((g i + j * m : ℕ) : ℝ) * α =
        (((c + (j : ℤ) * p : ℤ) : ℝ) + ((i : ℝ) + (-1 : ℝ) ^ ℓ * η i) / (m : ℝ)) := by
      have hlhs : ((g i + j * m : ℕ) : ℝ) * α =
          ((g i + j * m : ℕ) : ℝ) *
            ((p : ℝ) / (m : ℝ) + (-1 : ℝ) ^ ℓ * cfApproxDist α ℓ / (m : ℝ)) :=
        congrArg (((g i + j * m : ℕ) : ℝ) * ·) hα_eq
      rw [hlhs]
      dsimp only [η]
      push_cast
      field_simp [hmR.ne']
      linarith
    rw [harg, Int.fract_intCast_add]
  rw [hsum_bij]
  exact sum_grid_fract_lt_rat hm hs hcop hrs hη

/-- **Exact rational-interval indicator block evaluation (closed interval `Set.Icc`)**: for any
irrational `α : ℝ`, coprime rationals `0 ≤ r₁ / s₁ ≤ r₂ / s₂ ≤ 1` (`1 ≤ s₁, s₂`), level `1 ≤ k`,
and `b : ℕ` with `(b : ℝ) ≤ cfPartQuotNat α k / (2 * s₁ * s₂)`, the centered Birkhoff sum of
`x ↦ (Set.Icc (r₁ / s₁) (r₂ / s₂)).indicator 1 (Int.fract x)` at phase `0` and horizon
`b * convDen α (k - 1)` is given explicitly in terms of `Int.fract ((r_i / s_i) * convDen α (k-1))`
and the odd-level divisibility indicators `Odd k ∧ s_i ∣ convDen α (k - 1)`. -/
theorem periodicBirkhoffSum_indicator_rat_Icc_mul_convDen {α : ℝ} (hα : Irrational α)
    {r₁ s₁ r₂ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hcop₁ : Nat.Coprime r₁ s₁) (hcop₂ : Nat.Coprime r₂ s₂)
    (hle : (r₁ : ℝ) / s₁ ≤ (r₂ : ℝ) / s₂) (h₁ : (r₂ : ℝ) / s₂ ≤ 1)
    {k b : ℕ} (hk : 1 ≤ k)
    (hb : (b : ℝ) ≤ (cfPartQuotNat α k : ℝ) / (2 * (s₁ : ℝ) * (s₂ : ℝ))) :
    periodicBirkhoffSum
        (fun x ↦ (Set.Icc ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂)).indicator 1 (Int.fract x))
        α 0 (b * convDen α (k - 1)) =
      (b : ℝ) *
        (Int.fract (((r₁ : ℝ) / s₁) * convDen α (k - 1)) +
          (if Odd k ∧ s₁ ∣ convDen α (k - 1) then 1 else 0) -
          Int.fract (((r₂ : ℝ) / s₂) * convDen α (k - 1)) -
          (if Odd k ∧ s₂ ∣ convDen α (k - 1) then 1 else 0)) := by
  rcases eq_or_ne b 0 with rfl | hb_ne
  · simp
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  set m : ℕ := convDen α ℓ
  set a : ℕ := cfPartQuotNat α (ℓ + 1)
  have hm : 1 ≤ m := one_le_convDen hα ℓ
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs₁R : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr hs₁
  have hs₂R : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs₂
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb_ne
  have haR_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
  have hr₂_le : r₂ ≤ s₂ := by exact_mod_cast (div_le_one hs₂R).mp h₁
  have hr₁_le : r₁ ≤ s₁ := by exact_mod_cast (div_le_one hs₁R).mp (hle.trans h₁)
  have hr₁_nonneg : 0 ≤ (r₁ : ℝ) / s₁ := by positivity
  have hD_lt : ((b * m : ℕ) : ℝ) * cfApproxDist α ℓ < 1 / (2 * (s₁ : ℝ) * (s₂ : ℝ)) := by
    have hq_succ : (a : ℝ) * (m : ℝ) ≤ (convDen α (ℓ + 1) : ℝ) := by
      rw [convDen_succ_eq]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (convDenPred α ℓ)]
    have hbm_pos : (0 : ℝ) < ((b * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb_pos hm)
    have hD1 : cfApproxDist α ℓ < 1 / ((a : ℝ) * (m : ℝ)) :=
      (cfApproxDist_lt_one_div_convDen hα ℓ).trans_le
        (one_div_le_one_div_of_le (mul_pos haR_pos hmR) hq_succ)
    have hba : (b : ℝ) / (a : ℝ) ≤ 1 / (2 * (s₁ : ℝ) * (s₂ : ℝ)) := by
      have hprod_pos : (0 : ℝ) < 2 * (s₁ : ℝ) * (s₂ : ℝ) := by positivity
      rw [div_le_div_iff₀ haR_pos hprod_pos]
      have hb' := (le_div_iff₀ hprod_pos).mp hb
      linarith
    calc ((b * m : ℕ) : ℝ) * cfApproxDist α ℓ
        < ((b * m : ℕ) : ℝ) * (1 / ((a : ℝ) * (m : ℝ))) :=
          mul_lt_mul_of_pos_left hD1 hbm_pos
      _ = (b : ℝ) / (a : ℝ) := by push_cast; field_simp [haR_pos.ne', hmR.ne']
      _ ≤ 1 / (2 * (s₁ : ℝ) * (s₂ : ℝ)) := hba
  have h1s₁ : 1 / (2 * (s₁ : ℝ) * (s₂ : ℝ)) ≤ 1 / (s₁ : ℝ) := by
    refine one_div_le_one_div_of_le hs₁R ?_
    have : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂
    nlinarith
  have h1s₂ : 1 / (2 * (s₁ : ℝ) * (s₂ : ℝ)) ≤ 1 / (s₂ : ℝ) := by
    refine one_div_le_one_div_of_le hs₂R ?_
    have : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
    nlinarith
  have hblock_bound : ∀ j < b, ∀ n ∈ Finset.Icc 1 m,
      (((n + j * m : ℕ) : ℝ) * cfApproxDist α ℓ) < 1 / (2 * (s₁ : ℝ) * (s₂ : ℝ)) := by
    intro j hj n hn
    have hnj_le : n + j * m ≤ b * m := by
      have hn2 := (Finset.mem_Icc.mp hn).2
      have hjm : (j + 1) * m ≤ b * m := Nat.mul_le_mul_right m hj
      have : m + j * m = (j + 1) * m := by ring
      omega
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnj_le)
      (cfApproxDist_pos hα ℓ).le).trans_lt hD_lt
  let f : ℝ → ℝ := fun x ↦ (Set.Icc ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂)).indicator 1 (Int.fract x)
  have hblock_split :
      (∑ n ∈ Finset.Icc 1 (b * m), f ((n : ℝ) * α + 0)) =
        ∑ j ∈ Finset.range b, ∑ n ∈ Finset.Icc 1 m, f (((n + j * m : ℕ) : ℝ) * α) := by
    clear hb hb_ne hb_pos hD_lt hblock_bound
    induction b with
    | zero => simp
    | succ u ih =>
      rw [Nat.succ_mul, add_comm (u * m) m, Finset.sum_range_succ]
      have hsplit : Finset.Icc 1 (m + u * m) =
          Finset.Icc 1 (u * m) ∪ Finset.Icc (u * m + 1) (u * m + m) := by
        ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (u * m)) (Finset.Icc (u * m + 1) (u * m + m)) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      have htail : (∑ n ∈ Finset.Icc (u * m + 1) (u * m + m), f ((n : ℝ) * α + 0)) =
          ∑ n ∈ Finset.Icc 1 m, f (((n + u * m : ℕ) : ℝ) * α) :=
        Finset.sum_bij (fun n _ ↦ n - u * m)
          (fun n hn ↦ by
            have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun n₁ h1 n₂ h2 heq ↦ by
            have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
          (fun n hn ↦ ⟨n + u * m, by
            have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun n hn ↦ by
            have := Finset.mem_Icc.mp hn
            rw [add_zero, Nat.sub_add_cancel (by omega)])
      rw [hsplit, Finset.sum_union hdisj, htail, ih]
  have hinner_eval : ∀ j ∈ Finset.range b,
      (∑ n ∈ Finset.Icc 1 m, f (((n + j * m : ℕ) : ℝ) * α)) =
        (m : ℝ) * ((r₂ : ℝ) / s₂ - (r₁ : ℝ) / s₁) +
          Int.fract (((r₁ : ℝ) / s₁) * (m : ℝ)) +
          (if Odd (ℓ + 1) ∧ s₁ ∣ m then 1 else 0) -
          Int.fract (((r₂ : ℝ) / s₂) * (m : ℝ)) -
          (if Odd (ℓ + 1) ∧ s₂ ∣ m then 1 else 0) := by
    intro j hj
    have hj_lt : j < b := Finset.mem_range.mp hj
    have hpt : ∀ n ∈ Finset.Icc 1 m,
        f (((n + j * m : ℕ) : ℝ) * α) =
          (if Int.fract (((n + j * m : ℕ) : ℝ) * α) < (r₂ : ℝ) / s₂ then (1 : ℝ) else 0) -
            (if Int.fract (((n + j * m : ℕ) : ℝ) * α) < (r₁ : ℝ) / s₁ then (1 : ℝ) else 0) := by
      intro n hn
      have hn1 : 1 ≤ n + j * m := by have := (Finset.mem_Icc.mp hn).1; omega
      have hirr : Irrational (Int.fract (((n + j * m : ℕ) : ℝ) * α)) := by
        simpa using irrational_fract_natCast_mul_add_ratCast hα hn1 0
      have hne1 : Int.fract (((n + j * m : ℕ) : ℝ) * α) ≠ (r₁ : ℝ) / s₁ := fun heq ↦
        hirr ⟨(r₁ : ℚ) / (s₁ : ℚ), by simpa only [Rat.cast_div, Rat.cast_natCast] using heq.symm⟩
      have hne2 : Int.fract (((n + j * m : ℕ) : ℝ) * α) ≠ (r₂ : ℝ) / s₂ := fun heq ↦
        hirr ⟨(r₂ : ℚ) / (s₂ : ℚ), by simpa only [Rat.cast_div, Rat.cast_natCast] using heq.symm⟩
      dsimp only [f]
      by_cases hlt1 : Int.fract (((n + j * m : ℕ) : ℝ) * α) < (r₁ : ℝ) / s₁
      · have hlt2 : Int.fract (((n + j * m : ℕ) : ℝ) * α) < (r₂ : ℝ) / s₂ := hlt1.trans_le hle
        have hnm :
            Int.fract (((n + j * m : ℕ) : ℝ) * α) ∉ Set.Icc ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂) :=
          fun h ↦ not_le_of_gt hlt1 h.1
        rw [Set.indicator_of_notMem hnm, ite_eq_left hlt2, ite_eq_left hlt1, sub_self]
      · have hgt1 : (r₁ : ℝ) / s₁ < Int.fract (((n + j * m : ℕ) : ℝ) * α) :=
          lt_of_le_of_ne (not_lt.mp hlt1) hne1.symm
        by_cases hlt2 : Int.fract (((n + j * m : ℕ) : ℝ) * α) < (r₂ : ℝ) / s₂
        · have hm_in :
              Int.fract (((n + j * m : ℕ) : ℝ) * α) ∈ Set.Icc ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂) :=
            ⟨hgt1.le, hlt2.le⟩
          rw [Set.indicator_of_mem hm_in, Pi.one_apply, ite_eq_left hlt2, ite_eq_right hlt1,
            sub_zero]
        · have hgt2 : (r₂ : ℝ) / s₂ < Int.fract (((n + j * m : ℕ) : ℝ) * α) :=
            lt_of_le_of_ne (not_lt.mp hlt2) hne2.symm
          have hnm :
              Int.fract (((n + j * m : ℕ) : ℝ) * α) ∉ Set.Icc ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂) :=
            fun h ↦ not_le_of_gt hgt2 h.2
          rw [Set.indicator_of_notMem hnm, ite_eq_right hlt2, ite_eq_right hlt1, sub_self]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib,
      sum_block_fract_lt_rat hα ℓ j hs₂ hcop₂ hr₂_le
        (fun n hn ↦ (hblock_bound j hj_lt n hn).trans_le h1s₂),
      sum_block_fract_lt_rat hα ℓ j hs₁ hcop₁ hr₁_le
        (fun n hn ↦ (hblock_bound j hj_lt n hn).trans_le h1s₁)]
    ring
  rw [periodicBirkhoffSum_def]
  change (∑ n ∈ Finset.Icc 1 (b * m), f ((n : ℝ) * α + 0)) -
      ((b * m : ℕ) : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, f x = _
  rw [hblock_split, Finset.sum_congr rfl hinner_eval, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, integral_indicator_Icc_fract_Ico hr₁_nonneg hle h₁]
  push_cast
  ring

/-- **Exact rational-interval indicator block evaluation (half-open interval `Set.Ico`)**: along any
irrational rotation `α`, `1_{[r₁ / s₁, r₂ / s₂)} ∘ Int.fract` has the same exact block Birkhoff sum
at `b * convDen α (k - 1)` as `1_{[r₁ / s₁, r₂ / s₂]} ∘ Int.fract`. -/
theorem periodicBirkhoffSum_indicator_rat_Ico_mul_convDen {α : ℝ} (hα : Irrational α)
    {r₁ s₁ r₂ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hcop₁ : Nat.Coprime r₁ s₁) (hcop₂ : Nat.Coprime r₂ s₂)
    (hle : (r₁ : ℝ) / s₁ ≤ (r₂ : ℝ) / s₂) (h₁ : (r₂ : ℝ) / s₂ ≤ 1)
    {k b : ℕ} (hk : 1 ≤ k)
    (hb : (b : ℝ) ≤ (cfPartQuotNat α k : ℝ) / (2 * (s₁ : ℝ) * (s₂ : ℝ))) :
    periodicBirkhoffSum
        (fun x ↦ (Set.Ico ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂)).indicator 1 (Int.fract x))
        α 0 (b * convDen α (k - 1)) =
      (b : ℝ) *
        (Int.fract (((r₁ : ℝ) / s₁) * convDen α (k - 1)) +
          (if Odd k ∧ s₁ ∣ convDen α (k - 1) then 1 else 0) -
          Int.fract (((r₂ : ℝ) / s₂) * convDen α (k - 1)) -
          (if Odd k ∧ s₂ ∣ convDen α (k - 1) then 1 else 0)) := by
  let q₁ : ℚ := (r₁ : ℚ) / (s₁ : ℚ)
  let q₂ : ℚ := (r₂ : ℚ) / (s₂ : ℚ)
  have hq₁ : (q₁ : ℝ) = (r₁ : ℝ) / s₁ := by push_cast [q₁]; rfl
  have hq₂ : (q₂ : ℝ) = (r₂ : ℝ) / s₂ := by push_cast [q₂]; rfl
  have heq := periodicBirkhoffSum_indicator_Ico_fract_eq_Icc hα
    (a := q₁) (b := q₂) (by rw [hq₁]; positivity) (by rwa [hq₁, hq₂]) (by rwa [hq₂])
    0 (b * convDen α (k - 1))
  rw [hq₁, hq₂, Rat.cast_zero] at heq
  rw [heq]
  exact periodicBirkhoffSum_indicator_rat_Icc_mul_convDen hα hs₁ hs₂ hcop₁ hcop₂ hle h₁ hk hb

/-- **Exact mean-centered local discrepancy block evaluation (`Set.Icc`)**: exact evaluation of
`periodicBirkhoffSum` for `x ↦ (Set.Icc (r₁ / s₁) (r₂ / s₂)).indicator 1 (Int.fract x) -
(r₂ / s₂ - r₁ / s₁)` at `b * convDen α (k - 1)`. -/
theorem periodicBirkhoffSum_centered_indicator_rat_Icc_mul_convDen {α : ℝ} (hα : Irrational α)
    {r₁ s₁ r₂ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hcop₁ : Nat.Coprime r₁ s₁) (hcop₂ : Nat.Coprime r₂ s₂)
    (hle : (r₁ : ℝ) / s₁ ≤ (r₂ : ℝ) / s₂) (h₁ : (r₂ : ℝ) / s₂ ≤ 1)
    {k b : ℕ} (hk : 1 ≤ k)
    (hb : (b : ℝ) ≤ (cfPartQuotNat α k : ℝ) / (2 * (s₁ : ℝ) * (s₂ : ℝ))) :
    periodicBirkhoffSum
        (fun x ↦ (Set.Icc ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂)).indicator 1 (Int.fract x) -
          ((r₂ : ℝ) / s₂ - (r₁ : ℝ) / s₁))
        α 0 (b * convDen α (k - 1)) =
      (b : ℝ) *
        (Int.fract (((r₁ : ℝ) / s₁) * convDen α (k - 1)) +
          (if Odd k ∧ s₁ ∣ convDen α (k - 1) then 1 else 0) -
          Int.fract (((r₂ : ℝ) / s₂) * convDen α (k - 1)) -
          (if Odd k ∧ s₂ ∣ convDen α (k - 1) then 1 else 0)) := by
  rw [(periodicBirkhoffSum_indicator_Icc_fract_sub_eq (by positivity) hle h₁ α 0 _).1]
  exact periodicBirkhoffSum_indicator_rat_Icc_mul_convDen hα hs₁ hs₂ hcop₁ hcop₂ hle h₁ hk hb

/-- **Exact mean-centered local discrepancy block evaluation (`Set.Ico`)**: exact evaluation of
`periodicBirkhoffSum` for `x ↦ (Set.Ico (r₁ / s₁) (r₂ / s₂)).indicator 1 (Int.fract x) -
(r₂ / s₂ - r₁ / s₁)` at `b * convDen α (k - 1)`. -/
theorem periodicBirkhoffSum_centered_indicator_rat_Ico_mul_convDen {α : ℝ} (hα : Irrational α)
    {r₁ s₁ r₂ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hcop₁ : Nat.Coprime r₁ s₁) (hcop₂ : Nat.Coprime r₂ s₂)
    (hle : (r₁ : ℝ) / s₁ ≤ (r₂ : ℝ) / s₂) (h₁ : (r₂ : ℝ) / s₂ ≤ 1)
    {k b : ℕ} (hk : 1 ≤ k)
    (hb : (b : ℝ) ≤ (cfPartQuotNat α k : ℝ) / (2 * (s₁ : ℝ) * (s₂ : ℝ))) :
    periodicBirkhoffSum
        (fun x ↦ (Set.Ico ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂)).indicator 1 (Int.fract x) -
          ((r₂ : ℝ) / s₂ - (r₁ : ℝ) / s₁))
        α 0 (b * convDen α (k - 1)) =
      (b : ℝ) *
        (Int.fract (((r₁ : ℝ) / s₁) * convDen α (k - 1)) +
          (if Odd k ∧ s₁ ∣ convDen α (k - 1) then 1 else 0) -
          Int.fract (((r₂ : ℝ) / s₂) * convDen α (k - 1)) -
          (if Odd k ∧ s₂ ∣ convDen α (k - 1) then 1 else 0)) := by
  rw [(periodicBirkhoffSum_indicator_Ico_fract_sub_eq (by positivity) hle h₁ α 0 _).1]
  exact periodicBirkhoffSum_indicator_rat_Ico_mul_convDen hα hs₁ hs₂ hcop₁ hcop₂ hle h₁ hk hb

/-- **Counterexample to the unadjusted `(-1) ^ (k - 1)` divisibility sign**: there exist coprime
positive integers `r₁, s₁, r₂, s₂` with `r₁ / s₁ < r₂ / s₂ < 1` (`[1 / 2, 2 / 3]`) and a fixed
irrational `α ∈ (0, 1)` such that for arbitrary thresholds `K₀, A₀ : ℕ`, there exist `k ≥ K₀` with
`cfPartQuotNat α k ≥ A₀` and `1 ≤ b ≤ cfPartQuotNat α k / (2 * s₁ * s₂)` for which the centered
Birkhoff sum of `1_{[r₁ / s₁, r₂ / s₂]} ∘ Int.fract` at `b * convDen α (k - 1)` disagrees with the
formula carrying `(-1) ^ (k - 1) * 1_{s_i ∣ convDen α (k - 1)}`. -/
theorem not_periodicBirkhoffSum_indicator_eq_neg_one_pow_formula :
    ∃ (r₁ s₁ r₂ s₂ : ℕ) (α : ℝ),
      1 ≤ r₁ ∧ 1 ≤ s₁ ∧ 1 ≤ r₂ ∧ 1 ≤ s₂ ∧
      Nat.Coprime r₁ s₁ ∧ Nat.Coprime r₂ s₂ ∧
      (r₁ : ℝ) / s₁ < (r₂ : ℝ) / s₂ ∧ (r₂ : ℝ) / s₂ < 1 ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational α ∧
      ∀ K₀ A₀ : ℕ, ∃ k b : ℕ,
        K₀ ≤ k ∧ A₀ ≤ cfPartQuotNat α k ∧ 1 ≤ b ∧
        (b : ℝ) ≤ (cfPartQuotNat α k : ℝ) / (2 * (s₁ : ℝ) * (s₂ : ℝ)) ∧
        periodicBirkhoffSum
            (fun x ↦ (Set.Icc ((r₁ : ℝ) / s₁) ((r₂ : ℝ) / s₂)).indicator 1 (Int.fract x))
            α 0 (b * convDen α (k - 1)) ≠
          (b : ℝ) *
            (Int.fract (((r₁ : ℝ) / s₁) * convDen α (k - 1)) +
              (-1 : ℝ) ^ (k - 1) * (if s₁ ∣ convDen α (k - 1) then 1 else 0) -
              Int.fract (((r₂ : ℝ) / s₂) * convDen α (k - 1)) -
              (-1 : ℝ) ^ (k - 1) * (if s₂ ∣ convDen α (k - 1) then 1 else 0)) := by
  let d : ℕ → ℕ := fun n ↦ if n = 1 then 2 else 24 * n
  have hd : ∀ i, 1 ≤ i → 1 ≤ d i := fun i hi ↦ by
    dsimp only [d]; split_ifs <;> omega
  let α : ℝ := GenContFract.infEvalInt 0 d
  have hα_pos : 0 < α := GenContFract.infEvalInt_zero_pos hd
  have hα_lt : α < 1 := GenContFract.infEvalInt_zero_lt_one hd
  have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα_pos.le, hα_lt⟩
  have hα_irr : Irrational α := GenContFract.irrational_infEvalInt 0 hd
  have ha_eq : ∀ n, 1 ≤ n → cfPartQuotNat α n = d n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [← GenContFract.cfDigit_eq_cfPartQuotNat hα_Ico m]
    exact GenContFract.cfDigit_infEvalInt_zero hd (by omega)
  have hmod : ∀ m : ℕ, convDen α (2 * m) % 6 = 1 ∧ convDen α (2 * m + 1) % 6 = 2 := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [convDen_zero], ?_⟩
      rw [Nat.mul_zero, zero_add, convDen_one, ha_eq 1 le_rfl]; simp [d]
    | succ m ih =>
      have heven : convDen α (2 * (m + 1)) % 6 = 1 := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, convDen_add_two, ha_eq (2 * m + 2) (by omega)]
        have hd_ev : d (2 * m + 2) = 24 * (2 * m + 2) := by simp [d]
        have hmul6 : 24 * (2 * m + 2) * convDen α (2 * m + 1) % 6 = 0 := by
          rw [show 24 * (2 * m + 2) * convDen α (2 * m + 1) =
            6 * (4 * (2 * m + 2) * convDen α (2 * m + 1)) by ring, Nat.mul_mod_right]
        rw [hd_ev, Nat.add_mod, hmul6, zero_add, Nat.mod_mod, ih.1]
      refine ⟨heven, ?_⟩
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, convDen_add_two,
        ha_eq (2 * m + 3) (by omega)]
      have hd_od : d (2 * m + 3) = 24 * (2 * m + 3) := by simp [d]
      have hmul6 : 24 * (2 * m + 3) * convDen α (2 * m + 1 + 1) % 6 = 0 := by
        rw [show 24 * (2 * m + 3) * convDen α (2 * m + 1 + 1) =
          6 * (4 * (2 * m + 3) * convDen α (2 * m + 1 + 1)) by ring, Nat.mul_mod_right]
      rw [hd_od, Nat.add_mod, hmul6, zero_add, Nat.mod_mod, ih.2]
  refine ⟨1, 2, 2, 3, α, le_rfl, by omega, by omega, by omega, by decide, by decide,
    by norm_num, by norm_num, ⟨hα_pos, hα_lt⟩, hα_irr, fun K₀ A₀ ↦ ?_⟩
  let m : ℕ := K₀ + A₀
  let k : ℕ := 2 * m + 2
  have hk_ge : K₀ ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hak : cfPartQuotNat α k = 24 * k := by
    rw [ha_eq k hk1]; dsimp only [d, k]; rw [ite_eq_right (by omega)]
  have hA₀ : A₀ ≤ cfPartQuotNat α k := by rw [hak]; omega
  have hb_le : ((1 : ℕ) : ℝ) ≤ (cfPartQuotNat α k : ℝ) / (2 * ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) := by
    rw [hak]; push_cast
    have hk4 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    linarith
  refine ⟨k, 1, hk_ge, hA₀, le_rfl, hb_le, ?_⟩
  have heval := periodicBirkhoffSum_indicator_rat_Icc_mul_convDen (r₁ := 1) (s₁ := 2)
    (r₂ := 2) (s₂ := 3) hα_irr (by omega) (by omega) (by decide) (by decide)
    (by norm_num) (by norm_num) hk1 hb_le
  rw [heval]
  have hk_not_odd : ¬ Odd k := by
    dsimp only [k]
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, Nat.not_odd_iff_even]
    exact even_two_mul (m + 1)
  have hkm1 : k - 1 = 2 * m + 1 := by omega
  have hq_mod : convDen α (k - 1) % 6 = 2 := by rw [hkm1]; exact (hmod m).2
  have hdvd2 : 2 ∣ convDen α (k - 1) := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hndvd3 : ¬ (3 ∣ convDen α (k - 1)) := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hpow : (-1 : ℝ) ^ (k - 1) = -1 := by
    rw [hkm1, pow_add, pow_mul]; norm_num
  simp only [hk_not_odd, false_and, ↓reduceIte, hdvd2, hndvd3, hpow, Nat.cast_one, one_mul]
  intro heq
  linarith

end IndicatorBlock

end Papers.arxiv_2303_15992
