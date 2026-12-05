module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Manrique-Mirón, "Condition Number of
   Random Tridiagonal Toeplitz Matrix", arXiv:2305.11971, https://arxiv.org/abs/2305.11971.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11971.MainTheorem
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

/-!
# Boundary-Atom Counterexamples and Joint Non-Vacuity for `thm:Jue04May1451`

Constructs degenerate (`Unit`) and independent non-degenerate (`ℝ × ℝ`, `Fin 3 → ℝ`)
boundary-atom counterexamples showing that the continuity hypotheses
`P {ω | symmLimitMin (X ω) (Y ω) = x} = 0` and
`P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = x} = 0` cannot be omitted from
`tendsto_jointCDF_symmTridiagToeplitz` and `tendsto_jointCDF_nonsymmTridiagToeplitz`, together
with a joint non-vacuity witness on `Fin 3 → ℝ` for both parts of `thm:Jue04May1451` at
`(x, y) = (2, 7)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2305_11971

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

public section

noncomputable section

private abbrev μX_ce : Measure ℝ :=
  (1 / 2 : ℝ≥0) • Measure.dirac (3 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (5 : ℝ)

private abbrev μY_ce : Measure ℝ :=
  (1 / 2 : ℝ≥0) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (-1 : ℝ)

private abbrev μPi_ce : Fin 3 → Measure ℝ := ![μX_ce, μY_ce, μY_ce]

private lemma ennreal_one_half_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)

private lemma ennreal_one_fourth_ne_top : (1 / 4 : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)

private lemma ennreal_one_eighth_ne_top : (1 / 8 : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)

private lemma ennreal_half_mul_half : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 / 4 :=
  (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top ennreal_one_half_ne_top ennreal_one_half_ne_top)
    ennreal_one_fourth_ne_top).mp
    (by simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]; norm_num)

private lemma ennreal_half_cube :
    (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 / 8 :=
  (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ennreal_one_half_ne_top ennreal_one_half_ne_top)
      ennreal_one_half_ne_top)
    ennreal_one_eighth_ne_top).mp
    (by simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]; norm_num)

private lemma ennreal_one_fourth_add : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 :=
  (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨ennreal_one_fourth_ne_top, ennreal_one_fourth_ne_top⟩)
    ennreal_one_half_ne_top).mp
    (by simp only [ENNReal.toReal_add ennreal_one_fourth_ne_top ennreal_one_fourth_ne_top,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; norm_num)

private lemma ennreal_one_eighth_add : (1 / 8 : ℝ≥0∞) + 1 / 8 = 1 / 4 :=
  (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨ennreal_one_eighth_ne_top, ennreal_one_eighth_ne_top⟩)
    ennreal_one_fourth_ne_top).mp
    (by simp only [ENNReal.toReal_add ennreal_one_eighth_ne_top ennreal_one_eighth_ne_top,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; norm_num)

private lemma ennreal_four_one_eighths :
    (1 / 8 : ℝ≥0∞) + 1 / 8 + 1 / 8 + 1 / 8 = 1 / 2 := by
  rw [ennreal_one_eighth_add, add_assoc, ennreal_one_eighth_add, ennreal_one_fourth_add]

private lemma ennreal_four_nsmul_one_fourth : (4 : ℕ) • (1 / 4 : ℝ≥0∞) = 1 := by
  rw [nsmul_eq_mul]
  exact (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 4) ennreal_one_fourth_ne_top)
    ENNReal.one_ne_top).mp
    (by simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]; norm_num)

private lemma ennreal_eight_nsmul_one_eighth : (8 : ℕ) • (1 / 8 : ℝ≥0∞) = 1 := by
  rw [nsmul_eq_mul]
  exact (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 8) ennreal_one_eighth_ne_top)
    ENNReal.one_ne_top).mp
    (by simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]; norm_num)

private lemma isProbabilityMeasure_two_halves (a b : ℝ) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0) • Measure.dirac a + (1 / 2 : ℝ≥0) • Measure.dirac b) :=
  isProbabilityMeasure_iff.mpr <| by simp [ENNReal.smul_def, ENNReal.inv_two_add_inv_two]

private lemma isProbabilityMeasure_μX_ce : IsProbabilityMeasure μX_ce :=
  isProbabilityMeasure_two_halves 3 5

private lemma isProbabilityMeasure_μY_ce : IsProbabilityMeasure μY_ce :=
  isProbabilityMeasure_two_halves 1 (-1)

private lemma isProbabilityMeasure_prod_ce : IsProbabilityMeasure (μX_ce.prod μY_ce) := by
  have := isProbabilityMeasure_μX_ce
  have := isProbabilityMeasure_μY_ce
  exact inferInstance

private lemma isProbabilityMeasure_pi_ce : IsProbabilityMeasure (Measure.pi μPi_ce) := by
  have : ∀ i : Fin 3, IsProbabilityMeasure (μPi_ce i) := fun i ↦ by
    fin_cases i
    · exact isProbabilityMeasure_μX_ce
    · exact isProbabilityMeasure_μY_ce
    · exact isProbabilityMeasure_μY_ce
  exact inferInstance

private lemma two_halves_singleton_eq {a b x : ℝ} (hab : a ≠ b) (hx : x = a ∨ x = b) :
    ((1 / 2 : ℝ≥0) • Measure.dirac a + (1 / 2 : ℝ≥0) • Measure.dirac b) {x} = 1 / 2 := by
  rcases hx with rfl | rfl
  · simp [ENNReal.smul_def, hab.symm]
  · simp [ENNReal.smul_def, hab]

private lemma measure_eq_sum_of_finset_eq_one {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (T : Finset α) (hT : μ (T : Set α) = 1) (s : Set α) :
    μ s = ∑ x ∈ T, s.indicator (fun y ↦ μ {y}) x := by
  classical
  have hTc : μ (T : Set α)ᶜ = 0 := by
    rw [measure_compl T.measurableSet (measure_ne_top μ _), hT, measure_univ, tsub_self]
  have hinter : s ∩ (T : Set α) = ((T.filter (· ∈ s) : Finset α) : Set α) := by
    ext x; simp [and_comm]
  calc μ s = μ (s ∩ (T : Set α)) := (measure_inter_conull hTc).symm
    _ = μ ((T.filter (· ∈ s) : Finset α) : Set α) := by rw [hinter]
    _ = ∑ x ∈ T.filter (· ∈ s), μ {x} := sum_measure_singleton.symm
    _ = ∑ x ∈ T, if x ∈ s then μ {x} else 0 := Finset.sum_filter _ _
    _ = ∑ x ∈ T, s.indicator (fun y ↦ μ {y}) x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Set.indicator_apply]

private lemma prod_ce_singleton_eq {a b : ℝ} (ha : a = 3 ∨ a = 5) (hb : b = 1 ∨ b = -1) :
    (μX_ce.prod μY_ce) {(a, b)} = 1 / 4 := by
  have := isProbabilityMeasure_μX_ce
  have := isProbabilityMeasure_μY_ce
  have hprod : ({(a, b)} : Set (ℝ × ℝ)) = ({a} : Set ℝ) ×ˢ ({b} : Set ℝ) := by
    ext ⟨x, y⟩; simp [Prod.ext_iff]
  rw [hprod, Measure.prod_prod, two_halves_singleton_eq (by norm_num) ha,
    two_halves_singleton_eq (by norm_num) hb]
  exact ennreal_half_mul_half

private lemma prod_ce_apply (s : Set (ℝ × ℝ)) :
    (μX_ce.prod μY_ce) s =
      (1 / 4 : ℝ≥0∞) * s.indicator 1 (3, 1) +
      (1 / 4 : ℝ≥0∞) * s.indicator 1 (3, -1) +
      (1 / 4 : ℝ≥0∞) * s.indicator 1 (5, 1) +
      (1 / 4 : ℝ≥0∞) * s.indicator 1 (5, -1) := by
  classical
  have := isProbabilityMeasure_prod_ce
  let T : Finset (ℝ × ℝ) := ({3, 5} : Finset ℝ) ×ˢ ({1, -1} : Finset ℝ)
  have hT_eq : ∑ p ∈ T, (μX_ce.prod μY_ce) {p} = 1 := by
    have hsum : ∑ p ∈ T, (μX_ce.prod μY_ce) {p} = ∑ _p ∈ T, (1 / 4 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [T, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
      exact prod_ce_singleton_eq hp.1 hp.2
    rw [hsum, Finset.sum_const]
    have h1 : ({3, 5} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    have h2 : ({1, -1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    have hcard : T.card = 4 := by simp only [T, Finset.card_product, h1, h2]
    rw [hcard]; exact ennreal_four_nsmul_one_fourth
  have hT_one : (μX_ce.prod μY_ce) (T : Set (ℝ × ℝ)) = 1 := by
    rw [← sum_measure_singleton]; exact hT_eq
  rw [measure_eq_sum_of_finset_eq_one (μX_ce.prod μY_ce) T hT_one s]
  have hsum : ∑ p ∈ T, s.indicator (fun y ↦ (μX_ce.prod μY_ce) {y}) p =
      ∑ p ∈ T, (1 / 4 : ℝ≥0∞) * s.indicator 1 p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [T, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Set.indicator_apply, Set.indicator_apply, Pi.one_apply, prod_ce_singleton_eq hp.1 hp.2]
    split_ifs <;> simp only [mul_one, mul_zero]
  rw [hsum, Finset.sum_product, Finset.sum_pair (by norm_num : (3 : ℝ) ≠ 5)]
  simp_rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)]
  ring

private lemma prod_ce_real_apply (s : Set (ℝ × ℝ)) :
    (μX_ce.prod μY_ce).real s =
      (1 / 4 : ℝ) * s.indicator 1 (3, 1) +
      (1 / 4 : ℝ) * s.indicator 1 (3, -1) +
      (1 / 4 : ℝ) * s.indicator 1 (5, 1) +
      (1 / 4 : ℝ) * s.indicator 1 (5, -1) := by
  rw [measureReal_def, prod_ce_apply]
  have hind : ∀ p : ℝ × ℝ,
      ((1 / 4 : ℝ≥0∞) * s.indicator 1 p).toReal = (1 / 4 : ℝ) * s.indicator 1 p := fun p ↦ by
    by_cases hp : p ∈ s
    · simp only [Set.indicator_of_mem hp, Pi.one_apply, mul_one,
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    · simp only [Set.indicator_of_notMem hp, mul_zero, ENNReal.toReal_zero]
  have hne : ∀ p : ℝ × ℝ, (1 / 4 : ℝ≥0∞) * s.indicator 1 p ≠ ⊤ := fun p ↦ by
    by_cases hp : p ∈ s
    · rw [Set.indicator_of_mem hp, Pi.one_apply, mul_one]; exact ennreal_one_fourth_ne_top
    · rw [Set.indicator_of_notMem hp, mul_zero]; exact ENNReal.zero_ne_top
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hne _, hne _⟩, hne _⟩)
    (hne _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne _, hne _⟩) (hne _),
    ENNReal.toReal_add (hne _) (hne _),
    hind, hind, hind, hind]

private def vec3_ce (p : ℝ × ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2.1, p.2.2]

private lemma vec3_ce_injective : Function.Injective vec3_ce := by
  intro p q h
  exact Prod.ext (congr_fun h 0) (Prod.ext (congr_fun h 1) (congr_fun h 2))

private lemma vec3_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec3_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec3_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma pi_ce_singleton_eq {p : ℝ × ℝ × ℝ}
    (ha : p.1 = 3 ∨ p.1 = 5) (hb : p.2.1 = 1 ∨ p.2.1 = -1) (hc : p.2.2 = 1 ∨ p.2.2 = -1) :
    (Measure.pi μPi_ce) {vec3_ce p} = 1 / 8 := by
  have : ∀ i : Fin 3, SigmaFinite (μPi_ce i) := fun i ↦ by
    fin_cases i
    · change SigmaFinite μX_ce; have := isProbabilityMeasure_μX_ce; infer_instance
    · change SigmaFinite μY_ce; have := isProbabilityMeasure_μY_ce; infer_instance
    · change SigmaFinite μY_ce; have := isProbabilityMeasure_μY_ce; infer_instance
  rw [Measure.pi_singleton, Fin.prod_univ_three]
  change μX_ce {p.1} * μY_ce {p.2.1} * μY_ce {p.2.2} = 1 / 8
  rw [two_halves_singleton_eq (by norm_num) ha,
    two_halves_singleton_eq (by norm_num) hb,
    two_halves_singleton_eq (by norm_num) hc]
  exact ennreal_half_cube

private lemma pi_ce_apply (s : Set (Fin 3 → ℝ)) :
    (Measure.pi μPi_ce) s =
      (1 / 8 : ℝ≥0∞) * s.indicator 1 ![3, 1, 1] +
      (1 / 8 : ℝ≥0∞) * s.indicator 1 ![3, 1, -1] +
      (1 / 8 : ℝ≥0∞) * s.indicator 1 ![3, -1, 1] +
      (1 / 8 : ℝ≥0∞) * s.indicator 1 ![3, -1, -1] +
      (1 / 8 : ℝ≥0∞) * s.indicator 1 ![5, 1, 1] +
      (1 / 8 : ℝ≥0∞) * s.indicator 1 ![5, 1, -1] +
      (1 / 8 : ℝ≥0∞) * s.indicator 1 ![5, -1, 1] +
      (1 / 8 : ℝ≥0∞) * s.indicator 1 ![5, -1, -1] := by
  classical
  have := isProbabilityMeasure_pi_ce
  let S : Finset (ℝ × ℝ × ℝ) :=
    ({3, 5} : Finset ℝ) ×ˢ (({1, -1} : Finset ℝ) ×ˢ ({1, -1} : Finset ℝ))
  let T : Finset (Fin 3 → ℝ) := S.image vec3_ce
  have hT_eq : ∑ x ∈ T, (Measure.pi μPi_ce) {x} = 1 := by
    rw [Finset.sum_image (fun x _ y _ h ↦ vec3_ce_injective h)]
    have hsum : ∑ p ∈ S, (Measure.pi μPi_ce) {vec3_ce p} = ∑ _p ∈ S, (1 / 8 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [S, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
      exact pi_ce_singleton_eq hp.1 hp.2.1 hp.2.2
    rw [hsum, Finset.sum_const]
    have h1 : ({3, 5} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    have h2 : ({1, -1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    have hcard : S.card = 8 := by simp only [S, Finset.card_product, h1, h2]
    rw [hcard]; exact ennreal_eight_nsmul_one_eighth
  have hT_one : (Measure.pi μPi_ce) (T : Set (Fin 3 → ℝ)) = 1 := by
    rw [← sum_measure_singleton]; exact hT_eq
  rw [measure_eq_sum_of_finset_eq_one (Measure.pi μPi_ce) T hT_one s,
    Finset.sum_image (fun x _ y _ h ↦ vec3_ce_injective h)]
  have hsum : ∑ p ∈ S, s.indicator (fun y ↦ (Measure.pi μPi_ce) {y}) (vec3_ce p) =
      ∑ p ∈ S, (1 / 8 : ℝ≥0∞) * s.indicator 1 (vec3_ce p) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [S, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Set.indicator_apply, Set.indicator_apply, Pi.one_apply,
      pi_ce_singleton_eq hp.1 hp.2.1 hp.2.2]
    split_ifs <;> simp only [mul_one, mul_zero]
  rw [hsum, Finset.sum_product]
  simp_rw [Finset.sum_product]
  rw [Finset.sum_pair (by norm_num : (3 : ℝ) ≠ 5)]
  simp_rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)]
  dsimp only [vec3_ce]
  ring

private lemma pi_ce_real_apply (s : Set (Fin 3 → ℝ)) :
    (Measure.pi μPi_ce).real s =
      (1 / 8 : ℝ) * s.indicator 1 ![3, 1, 1] +
      (1 / 8 : ℝ) * s.indicator 1 ![3, 1, -1] +
      (1 / 8 : ℝ) * s.indicator 1 ![3, -1, 1] +
      (1 / 8 : ℝ) * s.indicator 1 ![3, -1, -1] +
      (1 / 8 : ℝ) * s.indicator 1 ![5, 1, 1] +
      (1 / 8 : ℝ) * s.indicator 1 ![5, 1, -1] +
      (1 / 8 : ℝ) * s.indicator 1 ![5, -1, 1] +
      (1 / 8 : ℝ) * s.indicator 1 ![5, -1, -1] := by
  rw [measureReal_def, pi_ce_apply]
  have hind : ∀ p : Fin 3 → ℝ,
      ((1 / 8 : ℝ≥0∞) * s.indicator 1 p).toReal = (1 / 8 : ℝ) * s.indicator 1 p := fun p ↦ by
    by_cases hp : p ∈ s
    · simp only [Set.indicator_of_mem hp, Pi.one_apply, mul_one,
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    · simp only [Set.indicator_of_notMem hp, mul_zero, ENNReal.toReal_zero]
  have hne : ∀ p : Fin 3 → ℝ, (1 / 8 : ℝ≥0∞) * s.indicator 1 p ≠ ⊤ := fun p ↦ by
    by_cases hp : p ∈ s
    · rw [Set.indicator_of_mem hp, Pi.one_apply, mul_one]; exact ennreal_one_eighth_ne_top
    · rw [Set.indicator_of_notMem hp, mul_zero]; exact ENNReal.zero_ne_top
  have hne2 {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha, hb⟩
  have s2 := hne2 (hne ![3, 1, 1]) (hne ![3, 1, -1])
  have s3 := hne2 s2 (hne ![3, -1, 1])
  have s4 := hne2 s3 (hne ![3, -1, -1])
  have s5 := hne2 s4 (hne ![5, 1, 1])
  have s6 := hne2 s5 (hne ![5, 1, -1])
  have s7 := hne2 s6 (hne ![5, -1, 1])
  rw [ENNReal.toReal_add s7 (hne _), ENNReal.toReal_add s6 (hne _),
    ENNReal.toReal_add s5 (hne _), ENNReal.toReal_add s4 (hne _),
    ENNReal.toReal_add s3 (hne _), ENNReal.toReal_add s2 (hne _),
    ENNReal.toReal_add (hne _) (hne _),
    hind, hind, hind, hind, hind, hind, hind, hind]

private lemma affineIntervalMin_3_2 : affineIntervalMin 3 2 = 1 := by
  rw [affineIntervalMin_of_not_root (by rw [affineRootInUnit_iff]; norm_num), affineAbsMin_apply]
  norm_num

private lemma affineIntervalMin_5_2 : affineIntervalMin 5 2 = 3 := by
  rw [affineIntervalMin_of_not_root (by rw [affineRootInUnit_iff]; norm_num), affineAbsMin_apply]
  norm_num

private lemma symmLimitMin_3_1 : symmLimitMin 3 1 = 1 := by
  rw [symmLimitMin_apply]
  have h : (2 : ℝ) * |(1 : ℝ)| = 2 := by norm_num
  rw [h, affineIntervalMin_3_2]

private lemma symmLimitMin_3_neg1 : symmLimitMin 3 (-1) = 1 := by
  rw [symmLimitMin_apply]
  have h : (2 : ℝ) * |(-1 : ℝ)| = 2 := by norm_num
  rw [h, affineIntervalMin_3_2]

private lemma symmLimitMin_5_1 : symmLimitMin 5 1 = 3 := by
  rw [symmLimitMin_apply]
  have h : (2 : ℝ) * |(1 : ℝ)| = 2 := by norm_num
  rw [h, affineIntervalMin_5_2]

private lemma symmLimitMin_5_neg1 : symmLimitMin 5 (-1) = 3 := by
  rw [symmLimitMin_apply]
  have h : (2 : ℝ) * |(-1 : ℝ)| = 2 := by norm_num
  rw [h, affineIntervalMin_5_2]

private lemma symmLimitMax_3_1 : symmLimitMax 3 1 = 5 := by
  rw [symmLimitMax_apply, affineAbsMax_apply]; norm_num

private lemma symmLimitMax_3_neg1 : symmLimitMax 3 (-1) = 5 := by
  rw [symmLimitMax_apply, affineAbsMax_apply]; norm_num

private lemma symmLimitMax_5_1 : symmLimitMax 5 1 = 7 := by
  rw [symmLimitMax_apply, affineAbsMax_apply]; norm_num

private lemma symmLimitMax_5_neg1 : symmLimitMax 5 (-1) = 7 := by
  rw [symmLimitMax_apply, affineAbsMax_apply]; norm_num

private lemma one_lt_minSingularValue_symmTridiagToeplitz {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (ha : a = 3 ∨ a = 5) (hb : b = 1 ∨ b = -1) :
    1 < minSingularValue (symmTridiagToeplitz n (a : ℂ) (b : ℂ)) := by
  have hn0 : 0 < n := hn
  rw [minSingularValue_symmTridiagToeplitz_eq_chebyshev hn0, affineChebyshevMin_of_pos hn0]
  refine (Finset.lt_inf'_iff _).mpr fun j _ ↦ ?_
  obtain ⟨hlo, _⟩ := chebyshevNode_mem_Ioo j
  have hbabs : |b| = 1 := by rcases hb with rfl | rfl <;> norm_num
  rw [hbabs, mul_one]
  rcases ha with rfl | rfl <;> · rw [abs_of_pos (by linarith)]; linarith

private lemma notMem_symm_finite {n : ℕ} (hn : 1 ≤ n) {a b y : ℝ}
    (ha : a = 3 ∨ a = 5) (hb : b = 1 ∨ b = -1) :
    (a, b) ∉ {ω : ℝ × ℝ |
      minSingularValue (symmTridiagToeplitz n (ω.1 : ℂ) (ω.2 : ℂ)) ≤ 1 ∧
      maxSingularValue (symmTridiagToeplitz n (ω.1 : ℂ) (ω.2 : ℂ)) ≤ y} :=
  fun h ↦ not_le.mpr (one_lt_minSingularValue_symmTridiagToeplitz hn ha hb) h.1

private lemma one_lt_minAbsEigenvalue_tridiagToeplitz {n : ℕ} (hn : 0 < n)
    {a b c : ℝ} (ha : a = 3 ∨ a = 5) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    1 < minAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) := by
  have hbc : b * c = 1 ∨ b * c = -1 := by
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num
  rcases hbc with hpos | hneg
  · rw [minAbsEigenvalue_tridiagToeplitz_of_mul_pos hn (by linarith),
      affineChebyshevMin_of_pos hn, hpos, Real.sqrt_one, mul_one]
    refine (Finset.lt_inf'_iff _).mpr fun j _ ↦ ?_
    obtain ⟨hlo, _⟩ := chebyshevNode_mem_Ioo j
    rcases ha with rfl | rfl <;> · rw [abs_of_pos (by linarith)]; linarith
  · rw [minAbsEigenvalue_tridiagToeplitz hn]
    refine (Finset.lt_inf'_iff _).mpr fun j _ ↦ ?_
    rw [norm_tridiagEigenvalue_of_mul_neg (by linarith) j]
    have h1 : (1 : ℝ) < |a| := by rcases ha with rfl | rfl <;> norm_num
    calc (1 : ℝ) < |a| := h1
      _ = Real.sqrt (a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
      _ ≤ Real.sqrt (a ^ 2 - 4 * (b * c) * chebyshevNode n j ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (chebyshevNode n j)])

private lemma notMem_nonsymm_finite {n : ℕ} {a b c y : ℝ}
    (ha : a = 3 ∨ a = 5) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    ![a, b, c] ∉ {ω : Fin 3 → ℝ | ∃ (hn : 0 < n),
      minAbsEigenvalue hn (tridiagToeplitz n (ω 0 : ℂ) (ω 1 : ℂ) (ω 2 : ℂ)) ≤ 1 ∧
      maxAbsEigenvalue hn (tridiagToeplitz n (ω 0 : ℂ) (ω 1 : ℂ) (ω 2 : ℂ)) ≤ y} :=
  fun ⟨hn, hle, _⟩ ↦ not_le.mpr (one_lt_minAbsEigenvalue_tridiagToeplitz hn ha hb hc) hle

private lemma nonsymmLimitMin_ce {a b c : ℝ}
    (ha : a = 3 ∨ a = 5) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    nonsymmLimitMin a b c ≠ 2 := by
  have hs1 : 2 * Real.sqrt ((1 : ℝ) * 1) = 2 := by rw [mul_one, Real.sqrt_one, mul_one]
  have hsm1 : 2 * Real.sqrt ((-1 : ℝ) * (-1)) = 2 := by
    rw [neg_mul_neg, mul_one, Real.sqrt_one, mul_one]
  rw [nonsymmLimitMin_apply]
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases ha with rfl | rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, hs1, affineIntervalMin_3_2]; norm_num
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, hs1, affineIntervalMin_5_2]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; norm_num
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, hsm1, affineIntervalMin_3_2]; norm_num
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, hsm1, affineIntervalMin_5_2]; norm_num

private lemma nonsymmLimitMin_ce_eq_one_iff {a b c : ℝ}
    (ha : a = 3 ∨ a = 5) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    nonsymmLimitMin a b c = 1 ↔ a = 3 ∧ b * c = 1 := by
  have hs1 : 2 * Real.sqrt ((1 : ℝ) * 1) = 2 := by rw [mul_one, Real.sqrt_one, mul_one]
  have hsm1 : 2 * Real.sqrt ((-1 : ℝ) * (-1)) = 2 := by
    rw [neg_mul_neg, mul_one, Real.sqrt_one, mul_one]
  rw [nonsymmLimitMin_apply]
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases ha with rfl | rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, hs1, affineIntervalMin_3_2]; norm_num
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, hs1, affineIntervalMin_5_2]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; norm_num
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, hsm1, affineIntervalMin_3_2]; norm_num
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, hsm1, affineIntervalMin_5_2]; norm_num

private lemma nonsymmLimitMax_ce_le_7 {a b c : ℝ}
    (ha : a = 3 ∨ a = 5) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    nonsymmLimitMax a b c ≤ 7 := by
  rw [nonsymmLimitMax_apply]
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases ha with rfl | rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, affineAbsMax_apply]; norm_num
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, affineAbsMax_apply]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, affineAbsMax_apply]; norm_num
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h, affineAbsMax_apply]; norm_num

private lemma mem_symm_ht3_iff {x a b : ℝ} (hx : x = 1 ∨ x = 2)
    (ha : a = 3 ∨ a = 5) (hb : b = 1 ∨ b = -1) :
    (x < affineAbsMin a (2 * |b|) ∧
      affineAbsMin a (2 * |b|) ≤ symmLimitMax a b ∧
      symmLimitMax a b ≤ 7 ∧
      ¬(b ≠ 0 ∧ -a / |b| ∈ Set.Icc (-2 : ℝ) 2)) ↔ a = 5 := by
  rcases hx with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [affineAbsMin_apply, symmLimitMax_3_1, symmLimitMax_3_neg1,
      symmLimitMax_5_1, symmLimitMax_5_neg1, Set.mem_Icc] <;>
    constructor <;> intro h <;> first | (exfalso; norm_num at h; done) | norm_num

private lemma mem_nonsymm_ht4_iff {x a b c : ℝ} (hx : x = 1 ∨ x = 2)
    (ha : a = 3 ∨ a = 5) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (0 < b * c ∧
      -a / (2 * Real.sqrt (b * c)) ∉ Set.Icc (-1 : ℝ) 1 ∧
      x < affineAbsMin a (2 * Real.sqrt (b * c)) ∧
      affineAbsMin a (2 * Real.sqrt (b * c)) ≤ nonsymmLimitMax a b c ∧
      nonsymmLimitMax a b c ≤ 7) ↔ (a = 5 ∧ b * c = 1) := by
  have hs1 : 2 * Real.sqrt ((1 : ℝ) * 1) = 2 := by rw [mul_one, Real.sqrt_one, mul_one]
  have hsm1 : 2 * Real.sqrt ((-1 : ℝ) * (-1)) = 2 := by
    rw [neg_mul_neg, mul_one, Real.sqrt_one, mul_one]
  have hx1 : (1 : ℝ) ≤ x := by rcases hx with rfl | rfl <;> norm_num
  have hx3 : x < 3 := by rcases hx with rfl | rfl <;> norm_num
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases ha with rfl | rfl
  · constructor
    · intro ⟨_, _, h2, _, _⟩
      rw [hs1, affineAbsMin_apply] at h2; norm_num at h2; linarith
    · intro ⟨h35, _⟩; norm_num at h35
  · rw [nonsymmLimitMax_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h,
      hs1, affineAbsMin_apply, affineAbsMax_apply]
    constructor
    · intro _; norm_num
    · intro _; simp only [Set.mem_Icc]; refine ⟨by norm_num, by norm_num, ?_, by norm_num,
        by norm_num⟩; norm_num; linarith
  · constructor <;> intro h <;> norm_num at h
  · constructor <;> intro h <;> norm_num at h
  · constructor <;> intro h <;> norm_num at h
  · constructor <;> intro h <;> norm_num at h
  · constructor
    · intro ⟨_, _, h2, _, _⟩
      rw [hsm1, affineAbsMin_apply] at h2; norm_num at h2; linarith
    · intro ⟨h35, _⟩; norm_num at h35
  · rw [nonsymmLimitMax_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h,
      hsm1, affineAbsMin_apply, affineAbsMax_apply]
    constructor
    · intro _; norm_num
    · intro _; simp only [Set.mem_Icc]; refine ⟨by norm_num, by norm_num, ?_, by norm_num,
        by norm_num⟩; norm_num; linarith

private lemma mem_nonsymm_ht5_iff {x a b c : ℝ} (hx : x = 1 ∨ x = 2)
    (ha : a = 3 ∨ a = 5) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (b * c < 0 ∧ x < |a| ∧
      |a| ≤ nonsymmLimitMax a b c ∧ nonsymmLimitMax a b c ≤ 7) ↔ b * c = -1 := by
  have hx3 : x < 3 := by rcases hx with rfl | rfl <;> norm_num
  have hx5 : x < 5 := by linarith
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases ha with rfl | rfl
  · constructor <;> intro h <;> norm_num at h
  · constructor <;> intro h <;> norm_num at h
  · rw [nonsymmLimitMax_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    constructor
    · intro _; norm_num
    · intro _; refine ⟨by norm_num, by norm_num; exact hx3, Real.le_sqrt_of_sq_le (by norm_num),
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  · rw [nonsymmLimitMax_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    constructor
    · intro _; norm_num
    · intro _; refine ⟨by norm_num, by norm_num; exact hx5, Real.le_sqrt_of_sq_le (by norm_num),
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  · rw [nonsymmLimitMax_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    constructor
    · intro _; norm_num
    · intro _; refine ⟨by norm_num, by norm_num; exact hx3, Real.le_sqrt_of_sq_le (by norm_num),
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  · rw [nonsymmLimitMax_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    constructor
    · intro _; norm_num
    · intro _; refine ⟨by norm_num, by norm_num; exact hx5, Real.le_sqrt_of_sq_le (by norm_num),
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  · constructor <;> intro h <;> norm_num at h
  · constructor <;> intro h <;> norm_num at h

private lemma nonsymm_rhs_ce_eq {x : ℝ} (hx : x = 1 ∨ x = 2) :
    let P : Measure (Fin 3 → ℝ) := Measure.pi μPi_ce
    let X : (Fin 3 → ℝ) → ℝ := (· 0)
    let Y : (Fin 3 → ℝ) → ℝ := (· 1)
    let Z : (Fin 3 → ℝ) → ℝ := (· 2)
    P.real {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} -
      P.real {ω | Y ω * Z ω = 0 ∧ x < |X ω| ∧ |X ω| ≤ 7} -
      P.real {ω | 0 < Y ω * Z ω ∧
        -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1 ∧
        x < 0 ∧ 0 ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} -
      P.real {ω | 0 < Y ω * Z ω ∧
        -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∉ Set.Icc (-1 : ℝ) 1 ∧
        x < affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ∧
        affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} -
      P.real {ω | Y ω * Z ω < 0 ∧ x < |X ω| ∧
        |X ω| ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} = 1 / 4 := by
  dsimp only
  have hxpos : 0 < x := by rcases hx with rfl | rfl <;> norm_num
  have ht1 : (Measure.pi μPi_ce).real {ω | nonsymmLimitMax (ω 0) (ω 1) (ω 2) ≤ 7} = 1 := by
    rw [pi_ce_real_apply,
      Set.indicator_of_mem (nonsymmLimitMax_ce_le_7 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)),
      Set.indicator_of_mem (nonsymmLimitMax_ce_le_7 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)),
      Set.indicator_of_mem (nonsymmLimitMax_ce_le_7 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)),
      Set.indicator_of_mem (nonsymmLimitMax_ce_le_7 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)),
      Set.indicator_of_mem (nonsymmLimitMax_ce_le_7 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)),
      Set.indicator_of_mem (nonsymmLimitMax_ce_le_7 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)),
      Set.indicator_of_mem (nonsymmLimitMax_ce_le_7 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)),
      Set.indicator_of_mem (nonsymmLimitMax_ce_le_7 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))]
    simp only [Pi.one_apply, mul_one]; norm_num
  have ht2 : (Measure.pi μPi_ce).real {ω | ω 1 * ω 2 = 0 ∧ x < |ω 0| ∧ |ω 0| ≤ 7} = 0 := by
    rw [pi_ce_real_apply,
      Set.indicator_of_notMem (fun h ↦ by have h1 : (1 : ℝ) * 1 = 0 := h.1; norm_num at h1),
      Set.indicator_of_notMem (fun h ↦ by have h1 : (1 : ℝ) * (-1) = 0 := h.1; norm_num at h1),
      Set.indicator_of_notMem (fun h ↦ by have h1 : (-1 : ℝ) * 1 = 0 := h.1; norm_num at h1),
      Set.indicator_of_notMem (fun h ↦ by have h1 : (-1 : ℝ) * (-1) = 0 := h.1; norm_num at h1),
      Set.indicator_of_notMem (fun h ↦ by have h1 : (1 : ℝ) * 1 = 0 := h.1; norm_num at h1),
      Set.indicator_of_notMem (fun h ↦ by have h1 : (1 : ℝ) * (-1) = 0 := h.1; norm_num at h1),
      Set.indicator_of_notMem (fun h ↦ by have h1 : (-1 : ℝ) * 1 = 0 := h.1; norm_num at h1),
      Set.indicator_of_notMem (fun h ↦ by have h1 : (-1 : ℝ) * (-1) = 0 := h.1; norm_num at h1)]
    simp only [mul_zero, add_zero]
  have ht3 : (Measure.pi μPi_ce).real {ω | 0 < ω 1 * ω 2 ∧
      -ω 0 / (2 * Real.sqrt (ω 1 * ω 2)) ∈ Set.Icc (-1 : ℝ) 1 ∧
      x < 0 ∧ 0 ≤ nonsymmLimitMax (ω 0) (ω 1) (ω 2) ∧
      nonsymmLimitMax (ω 0) (ω 1) (ω 2) ≤ 7} = 0 := by
    have hemp : {ω : Fin 3 → ℝ | 0 < ω 1 * ω 2 ∧
        -ω 0 / (2 * Real.sqrt (ω 1 * ω 2)) ∈ Set.Icc (-1 : ℝ) 1 ∧
        x < 0 ∧ 0 ≤ nonsymmLimitMax (ω 0) (ω 1) (ω 2) ∧
        nonsymmLimitMax (ω 0) (ω 1) (ω 2) ≤ 7} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ by linarith [h.2.2.1]
    rw [hemp, measureReal_empty]
  have ht4 : (Measure.pi μPi_ce).real {ω | 0 < ω 1 * ω 2 ∧
      -ω 0 / (2 * Real.sqrt (ω 1 * ω 2)) ∉ Set.Icc (-1 : ℝ) 1 ∧
      x < affineAbsMin (ω 0) (2 * Real.sqrt (ω 1 * ω 2)) ∧
      affineAbsMin (ω 0) (2 * Real.sqrt (ω 1 * ω 2)) ≤ nonsymmLimitMax (ω 0) (ω 1) (ω 2) ∧
      nonsymmLimitMax (ω 0) (ω 1) (ω 2) ≤ 7} = 1 / 4 := by
    rw [pi_ce_real_apply,
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht4_iff hx (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht4_iff hx (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht4_iff hx (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht4_iff hx (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)]
        norm_num),
      Set.indicator_of_mem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht4_iff hx (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht4_iff hx (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht4_iff hx (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)]
        norm_num),
      Set.indicator_of_mem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht4_iff hx (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
        norm_num)]
    simp only [Pi.one_apply, mul_one, mul_zero]; norm_num
  have ht5 : (Measure.pi μPi_ce).real {ω | ω 1 * ω 2 < 0 ∧ x < |ω 0| ∧
      |ω 0| ≤ nonsymmLimitMax (ω 0) (ω 1) (ω 2) ∧
      nonsymmLimitMax (ω 0) (ω 1) (ω 2) ≤ 7} = 1 / 2 := by
    rw [pi_ce_real_apply,
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht5_iff hx (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
        norm_num),
      Set.indicator_of_mem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht5_iff hx (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)]
        norm_num),
      Set.indicator_of_mem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht5_iff hx (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht5_iff hx (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht5_iff hx (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)]
        norm_num),
      Set.indicator_of_mem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht5_iff hx (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)]
        norm_num),
      Set.indicator_of_mem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht5_iff hx (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          mem_nonsymm_ht5_iff hx (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
        norm_num)]
    simp only [Pi.one_apply, mul_one, mul_zero]; norm_num
  rw [ht1, ht2, ht3, ht4, ht5]; norm_num

/-- Degenerate boundary-atom counterexample (`Ω = Unit`, `X ≡ 3`, `Y ≡ 1`, `(x, y) = (1, 5)`)
showing that `P {ω | symmLimitMin (X ω) (Y ω) = x} = 0` cannot be omitted from
`tendsto_jointCDF_symmTridiagToeplitz` (`thm:Jue04May1451`). -/
theorem counterexample_thm_Jue04May1451_boundary :
    let P : Measure Unit := Measure.dirac ()
    let X : Unit → ℝ := fun _ ↦ 3
    let Y : Unit → ℝ := fun _ ↦ 1
    P {ω | symmLimitMin (X ω) (Y ω) = 1} = 1 ∧
      (∀ n : ℕ, 1 ≤ n →
        P.real {_ω : Unit |
          minSingularValue (symmTridiagToeplitz n (X _ω : ℂ) (Y _ω : ℂ)) ≤ 1 ∧
          maxSingularValue (symmTridiagToeplitz n (X _ω : ℂ) (Y _ω : ℂ)) ≤ 5} = 0) ∧
      (P.real {_ω : Unit | symmLimitMax (X _ω) (Y _ω) ≤ 5} -
        P.real {_ω : Unit | (1 : ℝ) < 0 ∧ 0 ≤ symmLimitMax (X _ω) (Y _ω) ∧
          symmLimitMax (X _ω) (Y _ω) ≤ 5 ∧ Y _ω ≠ 0 ∧
          -X _ω / |Y _ω| ∈ Set.Icc (-2 : ℝ) 2} -
        P.real {_ω : Unit | (1 : ℝ) < affineAbsMin (X _ω) (2 * |Y _ω|) ∧
          affineAbsMin (X _ω) (2 * |Y _ω|) ≤ symmLimitMax (X _ω) (Y _ω) ∧
          symmLimitMax (X _ω) (Y _ω) ≤ 5 ∧
          ¬(Y _ω ≠ 0 ∧ -X _ω / |Y _ω| ∈ Set.Icc (-2 : ℝ) 2)} = 1) ∧
      ¬ Tendsto (fun n ↦ P.real {_ω : Unit |
        minSingularValue (symmTridiagToeplitz n (X _ω : ℂ) (Y _ω : ℂ)) ≤ 1 ∧
        maxSingularValue (symmTridiagToeplitz n (X _ω : ℂ) (Y _ω : ℂ)) ≤ 5})
        atTop (nhds (1 : ℝ)) := by
  dsimp only
  have h1 : (Measure.dirac ()) {ω : Unit | symmLimitMin 3 1 = 1} = 1 := by
    have huniv : {ω : Unit | symmLimitMin 3 1 = 1} = Set.univ := by
      ext ⟨⟩; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact symmLimitMin_3_1
    rw [huniv, measure_univ]
  have h2 : ∀ n : ℕ, 1 ≤ n →
      (Measure.dirac ()).real {_ω : Unit |
        minSingularValue (symmTridiagToeplitz n (3 : ℂ) (1 : ℂ)) ≤ 1 ∧
        maxSingularValue (symmTridiagToeplitz n (3 : ℂ) (1 : ℂ)) ≤ 5} = 0 := by
    intro n hn
    have hgt : 1 < minSingularValue (symmTridiagToeplitz n (3 : ℂ) (1 : ℂ)) :=
      one_lt_minSingularValue_symmTridiagToeplitz hn (Or.inl rfl) (Or.inl rfl)
    have hemp : {_ω : Unit |
        minSingularValue (symmTridiagToeplitz n (3 : ℂ) (1 : ℂ)) ≤ 1 ∧
        maxSingularValue (symmTridiagToeplitz n (3 : ℂ) (1 : ℂ)) ≤ 5} = ∅ := by
      ext ⟨⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨hle, _⟩ ↦ not_lt.mpr hle hgt
    rw [hemp, measureReal_empty]
  have h3 : (Measure.dirac ()).real {_ω : Unit | symmLimitMax 3 1 ≤ 5} -
      (Measure.dirac ()).real {_ω : Unit | (1 : ℝ) < 0 ∧ 0 ≤ symmLimitMax 3 1 ∧
        symmLimitMax 3 1 ≤ 5 ∧ (1 : ℝ) ≠ 0 ∧ -(3 : ℝ) / |(1 : ℝ)| ∈ Set.Icc (-2 : ℝ) 2} -
      (Measure.dirac ()).real {_ω : Unit | (1 : ℝ) < affineAbsMin 3 (2 * |(1 : ℝ)|) ∧
        affineAbsMin 3 (2 * |(1 : ℝ)|) ≤ symmLimitMax 3 1 ∧
        symmLimitMax 3 1 ≤ 5 ∧
        ¬((1 : ℝ) ≠ 0 ∧ -(3 : ℝ) / |(1 : ℝ)| ∈ Set.Icc (-2 : ℝ) 2)} = 1 := by
    have huniv : {_ω : Unit | symmLimitMax 3 1 ≤ 5} = Set.univ := by
      ext ⟨⟩
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, symmLimitMax_3_1]
      norm_num
    have hemp1 : {_ω : Unit | (1 : ℝ) < 0 ∧ 0 ≤ symmLimitMax 3 1 ∧
        symmLimitMax 3 1 ≤ 5 ∧ (1 : ℝ) ≠ 0 ∧ -(3 : ℝ) / |(1 : ℝ)| ∈ Set.Icc (-2 : ℝ) 2} = ∅ := by
      ext ⟨⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ by linarith [h.1]
    have hemp2 : {_ω : Unit | (1 : ℝ) < affineAbsMin 3 (2 * |(1 : ℝ)|) ∧
        affineAbsMin 3 (2 * |(1 : ℝ)|) ≤ symmLimitMax 3 1 ∧
        symmLimitMax 3 1 ≤ 5 ∧
        ¬((1 : ℝ) ≠ 0 ∧ -(3 : ℝ) / |(1 : ℝ)| ∈ Set.Icc (-2 : ℝ) 2)} = ∅ := by
      ext ⟨⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hmin : affineAbsMin 3 (2 * |(1 : ℝ)|) = 1 := by rw [affineAbsMin_apply]; norm_num
      rw [hmin] at h; linarith [h.1]
    rw [huniv, hemp1, hemp2, probReal_univ, measureReal_empty]; norm_num
  have h4 : ¬ Tendsto (fun n ↦ (Measure.dirac ()).real {_ω : Unit |
      minSingularValue (symmTridiagToeplitz n (3 : ℂ) (1 : ℂ)) ≤ 1 ∧
      maxSingularValue (symmTridiagToeplitz n (3 : ℂ) (1 : ℂ)) ≤ 5})
      atTop (nhds (1 : ℝ)) := by
    intro htend
    have hzero : Tendsto (fun n ↦ (Measure.dirac ()).real {_ω : Unit |
        minSingularValue (symmTridiagToeplitz n (3 : ℂ) (1 : ℂ)) ≤ 1 ∧
        maxSingularValue (symmTridiagToeplitz n (3 : ℂ) (1 : ℂ)) ≤ 5})
        atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (h2 n hn).symm)
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hzero htend
    norm_num at h01
  exact ⟨h1, h2, h3, h4⟩

/-- Independent non-degenerate boundary-atom counterexample (`Ω = ℝ × ℝ`, `X = Prod.fst` uniform
on `{3, 5}`, `Y = Prod.snd` uniform on `{1, -1}`, `(x, y) = (1, 7)`) showing that
`P {ω | symmLimitMin (X ω) (Y ω) = x} = 0` cannot be omitted from
`tendsto_jointCDF_symmTridiagToeplitz` (`thm:Jue04May1451`). -/
theorem counterexample_nondeg_thm_Jue04May1451_boundary :
    let μX : Measure ℝ := (1 / 2 : ℝ≥0) • Measure.dirac 3 + (1 / 2 : ℝ≥0) • Measure.dirac 5
    let μY : Measure ℝ := (1 / 2 : ℝ≥0) • Measure.dirac 1 + (1 / 2 : ℝ≥0) • Measure.dirac (-1)
    let P : Measure (ℝ × ℝ) := μX.prod μY
    let X : ℝ × ℝ → ℝ := Prod.fst
    let Y : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧ IndepFun X Y P ∧
      (P {ω | X ω = 3} = 1 / 2 ∧ P {ω | X ω = 5} = 1 / 2 ∧ ¬ ∃ c : ℝ, ∀ᵐ ω ∂P, X ω = c) ∧
      (P {ω | Y ω = 1} = 1 / 2 ∧ P {ω | Y ω = -1} = 1 / 2 ∧ ¬ ∃ c : ℝ, ∀ᵐ ω ∂P, Y ω = c) ∧
      P {ω | symmLimitMin (X ω) (Y ω) = 1} = 1 / 2 ∧
      (∀ n : ℕ, 1 ≤ n →
        P.real {ω |
          minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ 1 ∧
          maxSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ 7} = 0) ∧
      (P.real {ω | symmLimitMax (X ω) (Y ω) ≤ 7} -
        P.real {ω | (1 : ℝ) < 0 ∧ 0 ≤ symmLimitMax (X ω) (Y ω) ∧
          symmLimitMax (X ω) (Y ω) ≤ 7 ∧ Y ω ≠ 0 ∧
          -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2} -
        P.real {ω | (1 : ℝ) < affineAbsMin (X ω) (2 * |Y ω|) ∧
          affineAbsMin (X ω) (2 * |Y ω|) ≤ symmLimitMax (X ω) (Y ω) ∧
          symmLimitMax (X ω) (Y ω) ≤ 7 ∧
          ¬(Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2)} = 1 / 2) ∧
      ¬ Tendsto (fun n ↦ P.real {ω |
        minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ 1 ∧
        maxSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ 7})
        atTop (nhds (1 / 2 : ℝ)) := by
  dsimp only
  have hμX : IsProbabilityMeasure μX_ce := isProbabilityMeasure_μX_ce
  have hμY : IsProbabilityMeasure μY_ce := isProbabilityMeasure_μY_ce
  have hP : IsProbabilityMeasure (μX_ce.prod μY_ce) := isProbabilityMeasure_prod_ce
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (μX_ce.prod μY_ce) :=
    indepFun_prod measurable_id measurable_id
  have hX3 : (μX_ce.prod μY_ce) {ω : ℝ × ℝ | ω.1 = 3} = 1 / 2 := by
    rw [prod_ce_apply,
      Set.indicator_of_mem (show (3, (1 : ℝ)) ∈ {ω : ℝ × ℝ | ω.1 = 3} from rfl),
      Set.indicator_of_mem (show (3, (-1 : ℝ)) ∈ {ω : ℝ × ℝ | ω.1 = 3} from rfl),
      Set.indicator_of_notMem (show (5, (1 : ℝ)) ∉ {ω : ℝ × ℝ | ω.1 = 3} by norm_num),
      Set.indicator_of_notMem (show (5, (-1 : ℝ)) ∉ {ω : ℝ × ℝ | ω.1 = 3} by norm_num)]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
    exact ennreal_one_fourth_add
  have hX5 : (μX_ce.prod μY_ce) {ω : ℝ × ℝ | ω.1 = 5} = 1 / 2 := by
    rw [prod_ce_apply,
      Set.indicator_of_notMem (show (3, (1 : ℝ)) ∉ {ω : ℝ × ℝ | ω.1 = 5} by norm_num),
      Set.indicator_of_notMem (show (3, (-1 : ℝ)) ∉ {ω : ℝ × ℝ | ω.1 = 5} by norm_num),
      Set.indicator_of_mem (show (5, (1 : ℝ)) ∈ {ω : ℝ × ℝ | ω.1 = 5} from rfl),
      Set.indicator_of_mem (show (5, (-1 : ℝ)) ∈ {ω : ℝ × ℝ | ω.1 = 5} from rfl)]
    simp only [Pi.one_apply, mul_one, mul_zero, zero_add]
    exact ennreal_one_fourth_add
  have hY1 : (μX_ce.prod μY_ce) {ω : ℝ × ℝ | ω.2 = 1} = 1 / 2 := by
    rw [prod_ce_apply,
      Set.indicator_of_mem (show (3, (1 : ℝ)) ∈ {ω : ℝ × ℝ | ω.2 = 1} from rfl),
      Set.indicator_of_notMem (show (3, (-1 : ℝ)) ∉ {ω : ℝ × ℝ | ω.2 = 1} by norm_num),
      Set.indicator_of_mem (show (5, (1 : ℝ)) ∈ {ω : ℝ × ℝ | ω.2 = 1} from rfl),
      Set.indicator_of_notMem (show (5, (-1 : ℝ)) ∉ {ω : ℝ × ℝ | ω.2 = 1} by norm_num)]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
    exact ennreal_one_fourth_add
  have hYm1 : (μX_ce.prod μY_ce) {ω : ℝ × ℝ | ω.2 = -1} = 1 / 2 := by
    rw [prod_ce_apply,
      Set.indicator_of_notMem (show (3, (1 : ℝ)) ∉ {ω : ℝ × ℝ | ω.2 = -1} by norm_num),
      Set.indicator_of_mem (show (3, (-1 : ℝ)) ∈ {ω : ℝ × ℝ | ω.2 = -1} from rfl),
      Set.indicator_of_notMem (show (5, (1 : ℝ)) ∉ {ω : ℝ × ℝ | ω.2 = -1} by norm_num),
      Set.indicator_of_mem (show (5, (-1 : ℝ)) ∈ {ω : ℝ × ℝ | ω.2 = -1} from rfl)]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero, zero_add]
    exact ennreal_one_fourth_add
  have hW1 : (μX_ce.prod μY_ce) {ω : ℝ × ℝ | symmLimitMin ω.1 ω.2 = 1} = 1 / 2 := by
    rw [prod_ce_apply,
      Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, symmLimitMin_3_1]),
      Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, symmLimitMin_3_neg1]),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, symmLimitMin_5_1]; norm_num),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, symmLimitMin_5_neg1]; norm_num)]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
    exact ennreal_one_fourth_add
  have hfn0 : ∀ n : ℕ, 1 ≤ n →
      (μX_ce.prod μY_ce).real {ω : ℝ × ℝ |
        minSingularValue (symmTridiagToeplitz n (ω.1 : ℂ) (ω.2 : ℂ)) ≤ 1 ∧
        maxSingularValue (symmTridiagToeplitz n (ω.1 : ℂ) (ω.2 : ℂ)) ≤ 7} = 0 := by
    intro n hn
    rw [prod_ce_real_apply,
      Set.indicator_of_notMem (notMem_symm_finite hn (Or.inl rfl) (Or.inl rfl)),
      Set.indicator_of_notMem (notMem_symm_finite hn (Or.inl rfl) (Or.inr rfl)),
      Set.indicator_of_notMem (notMem_symm_finite hn (Or.inr rfl) (Or.inl rfl)),
      Set.indicator_of_notMem (notMem_symm_finite hn (Or.inr rfl) (Or.inr rfl))]
    simp only [mul_zero, add_zero]
  have hrhs : (μX_ce.prod μY_ce).real {ω : ℝ × ℝ | symmLimitMax ω.1 ω.2 ≤ 7} -
      (μX_ce.prod μY_ce).real {ω : ℝ × ℝ | (1 : ℝ) < 0 ∧ 0 ≤ symmLimitMax ω.1 ω.2 ∧
        symmLimitMax ω.1 ω.2 ≤ 7 ∧ ω.2 ≠ 0 ∧ -ω.1 / |ω.2| ∈ Set.Icc (-2 : ℝ) 2} -
      (μX_ce.prod μY_ce).real {ω : ℝ × ℝ | (1 : ℝ) < affineAbsMin ω.1 (2 * |ω.2|) ∧
        affineAbsMin ω.1 (2 * |ω.2|) ≤ symmLimitMax ω.1 ω.2 ∧
        symmLimitMax ω.1 ω.2 ≤ 7 ∧ ¬(ω.2 ≠ 0 ∧ -ω.1 / |ω.2| ∈ Set.Icc (-2 : ℝ) 2)} = 1 / 2 := by
    have ht1 : (μX_ce.prod μY_ce).real {ω : ℝ × ℝ | symmLimitMax ω.1 ω.2 ≤ 7} = 1 := by
      rw [prod_ce_real_apply,
        Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, symmLimitMax_3_1]; norm_num),
        Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, symmLimitMax_3_neg1]; norm_num),
        Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, symmLimitMax_5_1]),
        Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, symmLimitMax_5_neg1])]
      simp only [Pi.one_apply, mul_one]; norm_num
    have ht2 : (μX_ce.prod μY_ce).real {ω : ℝ × ℝ | (1 : ℝ) < 0 ∧ 0 ≤ symmLimitMax ω.1 ω.2 ∧
        symmLimitMax ω.1 ω.2 ≤ 7 ∧ ω.2 ≠ 0 ∧ -ω.1 / |ω.2| ∈ Set.Icc (-2 : ℝ) 2} = 0 := by
      have hemp : {ω : ℝ × ℝ | (1 : ℝ) < 0 ∧ 0 ≤ symmLimitMax ω.1 ω.2 ∧
          symmLimitMax ω.1 ω.2 ≤ 7 ∧ ω.2 ≠ 0 ∧ -ω.1 / |ω.2| ∈ Set.Icc (-2 : ℝ) 2} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ by linarith [h.1]
      rw [hemp, measureReal_empty]
    have ht3 : (μX_ce.prod μY_ce).real {ω : ℝ × ℝ |
        (1 : ℝ) < affineAbsMin ω.1 (2 * |ω.2|) ∧
        affineAbsMin ω.1 (2 * |ω.2|) ≤ symmLimitMax ω.1 ω.2 ∧
        symmLimitMax ω.1 ω.2 ≤ 7 ∧
        ¬(ω.2 ≠ 0 ∧ -ω.1 / |ω.2| ∈ Set.Icc (-2 : ℝ) 2)} = 1 / 2 := by
      rw [prod_ce_real_apply,
        Set.indicator_of_notMem (by
          rw [Set.mem_ofPred_eq, mem_symm_ht3_iff (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
          norm_num),
        Set.indicator_of_notMem (by
          rw [Set.mem_ofPred_eq, mem_symm_ht3_iff (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)]
          norm_num),
        Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, mem_symm_ht3_iff (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)]),
        Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, mem_symm_ht3_iff (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)])]
      simp only [Pi.one_apply, mul_one, mul_zero]; norm_num
    rw [ht1, ht2, ht3]; norm_num
  have hntend : ¬ Tendsto (fun n ↦ (μX_ce.prod μY_ce).real {ω : ℝ × ℝ |
      minSingularValue (symmTridiagToeplitz n (ω.1 : ℂ) (ω.2 : ℂ)) ≤ 1 ∧
      maxSingularValue (symmTridiagToeplitz n (ω.1 : ℂ) (ω.2 : ℂ)) ≤ 7})
      atTop (nhds (1 / 2 : ℝ)) := by
    intro htend
    have hzero : Tendsto (fun n ↦ (μX_ce.prod μY_ce).real {ω : ℝ × ℝ |
        minSingularValue (symmTridiagToeplitz n (ω.1 : ℂ) (ω.2 : ℂ)) ≤ 1 ∧
        maxSingularValue (symmTridiagToeplitz n (ω.1 : ℂ) (ω.2 : ℂ)) ≤ 7})
        atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hfn0 n hn).symm)
    have h0half : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique hzero htend
    norm_num at h0half
  exact ⟨hP, hindep,
    ⟨hX3, hX5, not_ae_const_of_two_halves _ (by norm_num) hX3 hX5⟩,
    ⟨hY1, hYm1, not_ae_const_of_two_halves _ (by norm_num) hY1 hYm1⟩,
    hW1, hfn0, hrhs, hntend⟩

/-- Joint non-vacuity witness for both parts of `thm:Jue04May1451` on `Ω = Fin 3 → ℝ` with
independent entries `X` uniform on `{3, 5}` and `Y, Z` uniform on `{1, -1}` at `(x, y) = (2, 7)`. -/
theorem nonvacuity_tendsto_jointCDF_thm_Jue04May1451 :
    let μX : Measure ℝ := (1 / 2 : ℝ≥0) • Measure.dirac 3 + (1 / 2 : ℝ≥0) • Measure.dirac 5
    let μYZ : Measure ℝ := (1 / 2 : ℝ≥0) • Measure.dirac 1 + (1 / 2 : ℝ≥0) • Measure.dirac (-1)
    let μ : Fin 3 → Measure ℝ := ![μX, μYZ, μYZ]
    let P : Measure (Fin 3 → ℝ) := Measure.pi μ
    let X : (Fin 3 → ℝ) → ℝ := (· 0)
    let Y : (Fin 3 → ℝ) → ℝ := (· 1)
    let Z : (Fin 3 → ℝ) → ℝ := (· 2)
    IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      iIndepFun ![X, Y, Z] P ∧
      P {ω | symmLimitMin (X ω) (Y ω) = 2} = 0 ∧
      P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 2} = 0 ∧
      Tendsto (fun n ↦ P.real {ω |
        minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ 2 ∧
        maxSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ 7})
        atTop (nhds (1 / 2 : ℝ)) ∧
      Tendsto (fun n ↦ P.real {ω | ∃ (hn : 0 < n),
        minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ 2 ∧
        maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ 7})
        atTop (nhds (1 / 4 : ℝ)) := by
  dsimp only
  let P : Measure (Fin 3 → ℝ) := Measure.pi μPi_ce
  let X : (Fin 3 → ℝ) → ℝ := (· 0)
  let Y : (Fin 3 → ℝ) → ℝ := (· 1)
  let Z : (Fin 3 → ℝ) → ℝ := (· 2)
  have hcomp : ∀ i : Fin 3, IsProbabilityMeasure (μPi_ce i) := fun i ↦ by
    fin_cases i
    · exact isProbabilityMeasure_μX_ce
    · exact isProbabilityMeasure_μY_ce
    · exact isProbabilityMeasure_μY_ce
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_pi_ce
  have hmX : Measurable X := measurable_pi_apply 0
  have hmY : Measurable Y := measurable_pi_apply 1
  have hmZ : Measurable Z := measurable_pi_apply 2
  have hind0 : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ (id : ℝ → ℝ) (ω i)) P :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hfun : (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ (id : ℝ → ℝ) (ω i)) = ![X, Y, Z] := by
    ext i ω; fin_cases i <;> rfl
  have hind : iIndepFun ![X, Y, Z] P := hfun ▸ hind0
  have hno_symm : P {ω | symmLimitMin (X ω) (Y ω) = 2} = 0 := by
    change (Measure.pi μPi_ce) {ω | symmLimitMin (ω 0) (ω 1) = 2} = 0
    rw [pi_ce_apply,
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMin_3_1]; norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMin_3_1]; norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMin_3_neg1]; norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMin_3_neg1]; norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMin_5_1]; norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMin_5_1]; norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMin_5_neg1]; norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMin_5_neg1]; norm_num)]
    simp only [mul_zero, add_zero]
  have hno_nonsymm : P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 2} = 0 := by
    change (Measure.pi μPi_ce) {ω | nonsymmLimitMin (ω 0) (ω 1) (ω 2) = 2} = 0
    rw [pi_ce_apply,
      Set.indicator_of_notMem (nonsymmLimitMin_ce (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)),
      Set.indicator_of_notMem (nonsymmLimitMin_ce (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)),
      Set.indicator_of_notMem (nonsymmLimitMin_ce (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)),
      Set.indicator_of_notMem (nonsymmLimitMin_ce (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)),
      Set.indicator_of_notMem (nonsymmLimitMin_ce (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)),
      Set.indicator_of_notMem (nonsymmLimitMin_ce (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)),
      Set.indicator_of_notMem (nonsymmLimitMin_ce (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)),
      Set.indicator_of_notMem (nonsymmLimitMin_ce (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))]
    simp only [mul_zero, add_zero]
  have hsymm_lim := tendsto_jointCDF_symmTridiagToeplitz P hmX hmY (x := 2) (y := 7) hno_symm
  have hsymm_val :
      P.real {ω | symmLimitMax (X ω) (Y ω) ≤ 7} -
        P.real {ω | (2 : ℝ) < 0 ∧ 0 ≤ symmLimitMax (X ω) (Y ω) ∧
          symmLimitMax (X ω) (Y ω) ≤ 7 ∧ Y ω ≠ 0 ∧
          -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2} -
        P.real {ω | (2 : ℝ) < affineAbsMin (X ω) (2 * |Y ω|) ∧
          affineAbsMin (X ω) (2 * |Y ω|) ≤ symmLimitMax (X ω) (Y ω) ∧
          symmLimitMax (X ω) (Y ω) ≤ 7 ∧
          ¬(Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2)} = 1 / 2 := by
    have ht1 : P.real {ω | symmLimitMax (X ω) (Y ω) ≤ 7} = 1 := by
      change (Measure.pi μPi_ce).real {ω | symmLimitMax (ω 0) (ω 1) ≤ 7} = 1
      rw [pi_ce_real_apply,
        Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMax_3_1]; norm_num),
        Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMax_3_1]; norm_num),
        Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMax_3_neg1]; norm_num),
        Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMax_3_neg1]; norm_num),
        Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMax_5_1]),
        Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMax_5_1]),
        Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMax_5_neg1]),
        Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, vec3_0, vec3_1, symmLimitMax_5_neg1])]
      simp only [Pi.one_apply, mul_one]; norm_num
    have ht2 : P.real {ω | (2 : ℝ) < 0 ∧ 0 ≤ symmLimitMax (X ω) (Y ω) ∧
        symmLimitMax (X ω) (Y ω) ≤ 7 ∧ Y ω ≠ 0 ∧
        -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2} = 0 := by
      have hemp : {ω | (2 : ℝ) < 0 ∧ 0 ≤ symmLimitMax (X ω) (Y ω) ∧
          symmLimitMax (X ω) (Y ω) ≤ 7 ∧ Y ω ≠ 0 ∧
          -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ by linarith [h.1]
      rw [hemp, measureReal_empty]
    have ht3 : P.real {ω | (2 : ℝ) < affineAbsMin (X ω) (2 * |Y ω|) ∧
        affineAbsMin (X ω) (2 * |Y ω|) ≤ symmLimitMax (X ω) (Y ω) ∧
        symmLimitMax (X ω) (Y ω) ≤ 7 ∧
        ¬(Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2)} = 1 / 2 := by
      change (Measure.pi μPi_ce).real {ω | (2 : ℝ) < affineAbsMin (ω 0) (2 * |ω 1|) ∧
        affineAbsMin (ω 0) (2 * |ω 1|) ≤ symmLimitMax (ω 0) (ω 1) ∧
        symmLimitMax (ω 0) (ω 1) ≤ 7 ∧
        ¬(ω 1 ≠ 0 ∧ -ω 0 / |ω 1| ∈ Set.Icc (-2 : ℝ) 2)} = 1 / 2
      rw [pi_ce_real_apply,
        Set.indicator_of_notMem (by
          rw [Set.mem_ofPred_eq, vec3_0, vec3_1,
            mem_symm_ht3_iff (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)]
          norm_num),
        Set.indicator_of_notMem (by
          rw [Set.mem_ofPred_eq, vec3_0, vec3_1,
            mem_symm_ht3_iff (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)]
          norm_num),
        Set.indicator_of_notMem (by
          rw [Set.mem_ofPred_eq, vec3_0, vec3_1,
            mem_symm_ht3_iff (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)]
          norm_num),
        Set.indicator_of_notMem (by
          rw [Set.mem_ofPred_eq, vec3_0, vec3_1,
            mem_symm_ht3_iff (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)]
          norm_num),
        Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, vec3_0, vec3_1,
            mem_symm_ht3_iff (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)]),
        Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, vec3_0, vec3_1,
            mem_symm_ht3_iff (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)]),
        Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, vec3_0, vec3_1,
            mem_symm_ht3_iff (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]),
        Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, vec3_0, vec3_1,
            mem_symm_ht3_iff (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)])]
      simp only [Pi.one_apply, mul_one, mul_zero]; norm_num
    rw [ht1, ht2, ht3]; norm_num
  have hnonsymm_lim :=
    tendsto_jointCDF_nonsymmTridiagToeplitz P hmX hmY hmZ (x := 2) (y := 7) hno_nonsymm
  have hnonsymm_val :
      P.real {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} -
        P.real {ω | Y ω * Z ω = 0 ∧ (2 : ℝ) < |X ω| ∧ |X ω| ≤ 7} -
        P.real {ω | 0 < Y ω * Z ω ∧
          -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1 ∧
          (2 : ℝ) < 0 ∧ 0 ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} -
        P.real {ω | 0 < Y ω * Z ω ∧
          -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∉ Set.Icc (-1 : ℝ) 1 ∧
          (2 : ℝ) < affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ∧
          affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} -
        P.real {ω | Y ω * Z ω < 0 ∧ (2 : ℝ) < |X ω| ∧
          |X ω| ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} = 1 / 4 :=
    nonsymm_rhs_ce_eq (Or.inr rfl)
  exact ⟨hP, hmX, hmY, hmZ, hind, hno_symm, hno_nonsymm,
    hsymm_val ▸ hsymm_lim, hnonsymm_val ▸ hnonsymm_lim⟩

/-- Independent non-degenerate boundary-atom counterexample (`Ω = Fin 3 → ℝ`, `X` uniform on
`{3, 5}`, `Y, Z` uniform on `{1, -1}`, `(x, y) = (1, 7)`) showing that
`P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = x} = 0` cannot be omitted from Part 2 of
`thm:Jue04May1451` (`tendsto_jointCDF_nonsymmTridiagToeplitz`). -/
theorem counterexample_nondeg_thm_Jue04May1451_part2_boundary :
    let μX : Measure ℝ := (1 / 2 : ℝ≥0) • Measure.dirac 3 + (1 / 2 : ℝ≥0) • Measure.dirac 5
    let μYZ : Measure ℝ := (1 / 2 : ℝ≥0) • Measure.dirac 1 + (1 / 2 : ℝ≥0) • Measure.dirac (-1)
    let μ : Fin 3 → Measure ℝ := ![μX, μYZ, μYZ]
    let P : Measure (Fin 3 → ℝ) := Measure.pi μ
    let X : (Fin 3 → ℝ) → ℝ := (· 0)
    let Y : (Fin 3 → ℝ) → ℝ := (· 1)
    let Z : (Fin 3 → ℝ) → ℝ := (· 2)
    IsProbabilityMeasure P ∧ iIndepFun ![X, Y, Z] P ∧
      (P {ω | X ω = 3} = 1 / 2 ∧ P {ω | X ω = 5} = 1 / 2 ∧ ¬ ∃ c : ℝ, ∀ᵐ ω ∂P, X ω = c) ∧
      (P {ω | Y ω = 1} = 1 / 2 ∧ P {ω | Y ω = -1} = 1 / 2 ∧ ¬ ∃ c : ℝ, ∀ᵐ ω ∂P, Y ω = c) ∧
      (P {ω | Z ω = 1} = 1 / 2 ∧ P {ω | Z ω = -1} = 1 / 2 ∧ ¬ ∃ c : ℝ, ∀ᵐ ω ∂P, Z ω = c) ∧
      P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 1} = 1 / 4 ∧
      (∀ n : ℕ, 1 ≤ n →
        P.real {ω | ∃ (hn : 0 < n),
          minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ 1 ∧
          maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ 7} = 0) ∧
      (P.real {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} -
        P.real {ω | Y ω * Z ω = 0 ∧ (1 : ℝ) < |X ω| ∧ |X ω| ≤ 7} -
        P.real {ω | 0 < Y ω * Z ω ∧
          -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1 ∧
          (1 : ℝ) < 0 ∧ 0 ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} -
        P.real {ω | 0 < Y ω * Z ω ∧
          -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∉ Set.Icc (-1 : ℝ) 1 ∧
          (1 : ℝ) < affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ∧
          affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} -
        P.real {ω | Y ω * Z ω < 0 ∧ (1 : ℝ) < |X ω| ∧
          |X ω| ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} = 1 / 4) ∧
      ¬ Tendsto (fun n ↦ P.real {ω | ∃ (hn : 0 < n),
        minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ 1 ∧
        maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ 7})
        atTop (nhds (1 / 4 : ℝ)) := by
  dsimp only
  let P : Measure (Fin 3 → ℝ) := Measure.pi μPi_ce
  let X : (Fin 3 → ℝ) → ℝ := (· 0)
  let Y : (Fin 3 → ℝ) → ℝ := (· 1)
  let Z : (Fin 3 → ℝ) → ℝ := (· 2)
  have hcomp : ∀ i : Fin 3, IsProbabilityMeasure (μPi_ce i) := fun i ↦ by
    fin_cases i
    · exact isProbabilityMeasure_μX_ce
    · exact isProbabilityMeasure_μY_ce
    · exact isProbabilityMeasure_μY_ce
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_pi_ce
  have hind0 : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ (id : ℝ → ℝ) (ω i)) P :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hfun : (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ (id : ℝ → ℝ) (ω i)) = ![X, Y, Z] := by
    ext i ω; fin_cases i <;> rfl
  have hind : iIndepFun ![X, Y, Z] P := hfun ▸ hind0
  have hX3 : P {ω | X ω = 3} = 1 / 2 := by
    change (Measure.pi μPi_ce) {ω : Fin 3 → ℝ | ω 0 = 3} = 1 / 2
    rw [pi_ce_apply,
      Set.indicator_of_mem (show (![3, 1, 1] : Fin 3 → ℝ) 0 = 3 from rfl),
      Set.indicator_of_mem (show (![3, 1, -1] : Fin 3 → ℝ) 0 = 3 from rfl),
      Set.indicator_of_mem (show (![3, -1, 1] : Fin 3 → ℝ) 0 = 3 from rfl),
      Set.indicator_of_mem (show (![3, -1, -1] : Fin 3 → ℝ) 0 = 3 from rfl),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_0]; norm_num),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_0]; norm_num),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_0]; norm_num),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_0]; norm_num)]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
    exact ennreal_four_one_eighths
  have hX5 : P {ω | X ω = 5} = 1 / 2 := by
    change (Measure.pi μPi_ce) {ω : Fin 3 → ℝ | ω 0 = 5} = 1 / 2
    rw [pi_ce_apply,
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_0]; norm_num),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_0]; norm_num),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_0]; norm_num),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_0]; norm_num),
      Set.indicator_of_mem (show (![5, 1, 1] : Fin 3 → ℝ) 0 = 5 from rfl),
      Set.indicator_of_mem (show (![5, 1, -1] : Fin 3 → ℝ) 0 = 5 from rfl),
      Set.indicator_of_mem (show (![5, -1, 1] : Fin 3 → ℝ) 0 = 5 from rfl),
      Set.indicator_of_mem (show (![5, -1, -1] : Fin 3 → ℝ) 0 = 5 from rfl)]
    simp only [Pi.one_apply, mul_one, mul_zero, zero_add]
    exact ennreal_four_one_eighths
  have hY1 : P {ω | Y ω = 1} = 1 / 2 := by
    change (Measure.pi μPi_ce) {ω : Fin 3 → ℝ | ω 1 = 1} = 1 / 2
    rw [pi_ce_apply,
      Set.indicator_of_mem (show (![3, 1, 1] : Fin 3 → ℝ) 1 = 1 from rfl),
      Set.indicator_of_mem (show (![3, 1, -1] : Fin 3 → ℝ) 1 = 1 from rfl),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_1]; norm_num),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_1]; norm_num),
      Set.indicator_of_mem (show (![5, 1, 1] : Fin 3 → ℝ) 1 = 1 from rfl),
      Set.indicator_of_mem (show (![5, 1, -1] : Fin 3 → ℝ) 1 = 1 from rfl),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_1]; norm_num),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_1]; norm_num)]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
    exact ennreal_four_one_eighths
  have hYm1 : P {ω | Y ω = -1} = 1 / 2 := by
    change (Measure.pi μPi_ce) {ω : Fin 3 → ℝ | ω 1 = -1} = 1 / 2
    rw [pi_ce_apply,
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_1]; norm_num),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_1]; norm_num),
      Set.indicator_of_mem (show (![3, -1, 1] : Fin 3 → ℝ) 1 = -1 from rfl),
      Set.indicator_of_mem (show (![3, -1, -1] : Fin 3 → ℝ) 1 = -1 from rfl),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_1]; norm_num),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_1]; norm_num),
      Set.indicator_of_mem (show (![5, -1, 1] : Fin 3 → ℝ) 1 = -1 from rfl),
      Set.indicator_of_mem (show (![5, -1, -1] : Fin 3 → ℝ) 1 = -1 from rfl)]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero, zero_add]
    exact ennreal_four_one_eighths
  have hZ1 : P {ω | Z ω = 1} = 1 / 2 := by
    change (Measure.pi μPi_ce) {ω : Fin 3 → ℝ | ω 2 = 1} = 1 / 2
    rw [pi_ce_apply,
      Set.indicator_of_mem (show (![3, 1, 1] : Fin 3 → ℝ) 2 = 1 from rfl),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_2]; norm_num),
      Set.indicator_of_mem (show (![3, -1, 1] : Fin 3 → ℝ) 2 = 1 from rfl),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_2]; norm_num),
      Set.indicator_of_mem (show (![5, 1, 1] : Fin 3 → ℝ) 2 = 1 from rfl),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_2]; norm_num),
      Set.indicator_of_mem (show (![5, -1, 1] : Fin 3 → ℝ) 2 = 1 from rfl),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_2]; norm_num)]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
    exact ennreal_four_one_eighths
  have hZm1 : P {ω | Z ω = -1} = 1 / 2 := by
    change (Measure.pi μPi_ce) {ω : Fin 3 → ℝ | ω 2 = -1} = 1 / 2
    rw [pi_ce_apply,
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_2]; norm_num),
      Set.indicator_of_mem (show (![3, 1, -1] : Fin 3 → ℝ) 2 = -1 from rfl),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_2]; norm_num),
      Set.indicator_of_mem (show (![3, -1, -1] : Fin 3 → ℝ) 2 = -1 from rfl),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_2]; norm_num),
      Set.indicator_of_mem (show (![5, 1, -1] : Fin 3 → ℝ) 2 = -1 from rfl),
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, vec3_2]; norm_num),
      Set.indicator_of_mem (show (![5, -1, -1] : Fin 3 → ℝ) 2 = -1 from rfl)]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero, zero_add]
    exact ennreal_four_one_eighths
  have hW1 : P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 1} = 1 / 4 := by
    change (Measure.pi μPi_ce) {ω | nonsymmLimitMin (ω 0) (ω 1) (ω 2) = 1} = 1 / 4
    rw [pi_ce_apply,
      Set.indicator_of_mem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          nonsymmLimitMin_ce_eq_one_iff (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          nonsymmLimitMin_ce_eq_one_iff (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          nonsymmLimitMin_ce_eq_one_iff (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)]
        norm_num),
      Set.indicator_of_mem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          nonsymmLimitMin_ce_eq_one_iff (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          nonsymmLimitMin_ce_eq_one_iff (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          nonsymmLimitMin_ce_eq_one_iff (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          nonsymmLimitMin_ce_eq_one_iff (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)]
        norm_num),
      Set.indicator_of_notMem (by
        rw [Set.mem_ofPred_eq, vec3_0, vec3_1, vec3_2,
          nonsymmLimitMin_ce_eq_one_iff (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
        norm_num)]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
    exact ennreal_one_eighth_add
  have hfn0 : ∀ n : ℕ, 1 ≤ n →
      P.real {ω | ∃ (hn : 0 < n),
        minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ 1 ∧
        maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ 7} = 0 := by
    intro n _
    change (Measure.pi μPi_ce).real {ω : Fin 3 → ℝ | ∃ (hn : 0 < n),
      minAbsEigenvalue hn (tridiagToeplitz n (ω 0 : ℂ) (ω 1 : ℂ) (ω 2 : ℂ)) ≤ 1 ∧
      maxAbsEigenvalue hn (tridiagToeplitz n (ω 0 : ℂ) (ω 1 : ℂ) (ω 2 : ℂ)) ≤ 7} = 0
    rw [pi_ce_real_apply,
      Set.indicator_of_notMem (notMem_nonsymm_finite (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)),
      Set.indicator_of_notMem (notMem_nonsymm_finite (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)),
      Set.indicator_of_notMem (notMem_nonsymm_finite (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)),
      Set.indicator_of_notMem (notMem_nonsymm_finite (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)),
      Set.indicator_of_notMem (notMem_nonsymm_finite (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)),
      Set.indicator_of_notMem (notMem_nonsymm_finite (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)),
      Set.indicator_of_notMem (notMem_nonsymm_finite (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)),
      Set.indicator_of_notMem (notMem_nonsymm_finite (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))]
    simp only [mul_zero, add_zero]
  have hrhs :
      P.real {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} -
        P.real {ω | Y ω * Z ω = 0 ∧ (1 : ℝ) < |X ω| ∧ |X ω| ≤ 7} -
        P.real {ω | 0 < Y ω * Z ω ∧
          -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1 ∧
          (1 : ℝ) < 0 ∧ 0 ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} -
        P.real {ω | 0 < Y ω * Z ω ∧
          -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∉ Set.Icc (-1 : ℝ) 1 ∧
          (1 : ℝ) < affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ∧
          affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} -
        P.real {ω | Y ω * Z ω < 0 ∧ (1 : ℝ) < |X ω| ∧
          |X ω| ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ 7} = 1 / 4 :=
    nonsymm_rhs_ce_eq (Or.inl rfl)
  have hntend : ¬ Tendsto (fun n ↦ P.real {ω | ∃ (hn : 0 < n),
      minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ 1 ∧
      maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ 7})
      atTop (nhds (1 / 4 : ℝ)) := by
    intro htend
    have hzero : Tendsto (fun n ↦ P.real {ω | ∃ (hn : 0 < n),
        minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ 1 ∧
        maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ 7})
        atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hfn0 n hn).symm)
    have h0quarter : (0 : ℝ) = 1 / 4 := tendsto_nhds_unique hzero htend
    norm_num at h0quarter
  exact ⟨hP, hind,
    ⟨hX3, hX5, not_ae_const_of_two_halves _ (by norm_num) hX3 hX5⟩,
    ⟨hY1, hYm1, not_ae_const_of_two_halves _ (by norm_num) hY1 hYm1⟩,
    ⟨hZ1, hZm1, not_ae_const_of_two_halves _ (by norm_num) hZ1 hZm1⟩,
    hW1, hfn0, hrhs, hntend⟩

end

end

end Papers.arxiv_2305_11971
