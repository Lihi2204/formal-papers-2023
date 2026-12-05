module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "On the expressive power of
   mod-$p$ linear forms on the Boolean cube", arXiv:2309.14229 (v1),
   https://arxiv.org/abs/2309.14229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14229.Proximity

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Proximity Hierarchy, Uniform-All-But-One Bounds, and Simplex Covering

Formalization of the qualitative and quantitative proximity hierarchy, uniform-all-but-one
correlation and overlap bounds, the centered-product counterexample on `ZMod 3`, and probability
simplex $\ell^1$-covering pigeonhole lemmas from Section 1.2 and Section 3 of Thomas Karam's
preprint `arXiv:2309.14229v1`.

## Main declarations

- `pmfCor_eq_zero_of_uniform_except_one`, `abs_pmfCor_le_of_pmfTV_uniform_le_except_one`,
  `neg_mul_le_pmfCor_of_pmfTV_uniform_le_except_one`,
  `inv_card_sub_le_pmfOverlap_of_pmfTV_uniform_le_except_one`,
  `exists_mem_support_of_pmfOverlap_pos`, `centered_prod_zmod_three_pmfOverlap_zero`.
- `neg_mul_le_pmfCor_of_pmfDiam_le`, `neg_card_pow_mul_le_pmfCor_of_pmfDiam_le`,
  `exists_eta_pmfDiam_imp_pmfCor_ge`, `le_pmfOverlap_of_neg_le_pmfCor`,
  `exists_nu_pmfCor_imp_pmfOverlap_ge`, `pmfOverlap_pos_of_ge_pos`.
- `exists_subfamily_pmfFamilyDiam_le`, `choose_add_le_pow`,
  `exists_subfamily_subsetFamilyDiam_le_of_lt_inv_625`, `exists_subfamily_subsetFamilyDiam_le`.

## Source correspondence

- `arXiv:2309.14229v1` (`main.tex`, Section 1.2 and Section 3):
  - Remarks and 4-level proximity hierarchy after
    `\label{Ways to measure proximity between two probability distributions}`:
    `pmfCor_eq_zero_of_uniform_except_one` through `pmfOverlap_pos_of_ge_pos`.
  - Probability-simplex $\ell^1$-covering pigeonhole extraction:
    `exists_subfamily_pmfFamilyDiam_le` through `exists_subfamily_subsetFamilyDiam_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Finset NNReal

namespace Papers.arxiv_2309_14229

open BooleanCube

/-! ### 3. Remarks, Uniform-All-But-One Estimates, and Proximity Hierarchy -/

section HierarchyAndRemarks

private lemma abs_prod_sub_prod_le {κ : Type*} (s : Finset κ) (a b : κ → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have ha_s : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hb_s : ∀ j ∈ s, 0 ≤ b j ∧ b j ≤ 1 := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    have hP0 : 0 ≤ ∏ j ∈ s, a j := Finset.prod_nonneg fun j hj ↦ (ha_s j hj).1
    have hP1 : ∏ j ∈ s, a j ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ (ha_s j hj).1) fun j hj ↦ (ha_s j hj).2
    have hbi := hb i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      |a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j|
          = |(a i - b i) * (∏ j ∈ s, a j) + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| := by
            congr 1; ring
      _ ≤ |a i - b i| * |∏ j ∈ s, a j| + |b i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |a i - b i| * 1 + 1 * ∑ j ∈ s, |a j - b j| := add_le_add
            (mul_le_mul_of_nonneg_left (by rwa [abs_of_nonneg hP0]) (abs_nonneg _))
            (mul_le_mul (by rw [abs_of_nonneg hbi.1]; exact hbi.2) (ih ha_s hb_s)
              (abs_nonneg _) zero_le_one)
      _ = |a i - b i| + ∑ j ∈ s, |a j - b j| := by ring

private lemma pmf_toReal_mem_Icc {D : Type*} (p : PMF D) (d : D) :
    0 ≤ (p d).toReal ∧ (p d).toReal ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one d)⟩

private lemma inv_card_mem_Icc {D : Type*} [Fintype D] [Nonempty D] :
    0 ≤ (Fintype.card D : ℝ)⁻¹ ∧ (Fintype.card D : ℝ)⁻¹ ≤ 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)⟩

/-- If all but at most one of `X₁, ..., Xₘ` equal the uniform distribution on `D`, then
`pmfCor X = 0`. -/
theorem pmfCor_eq_zero_of_uniform_except_one {m : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    {X : Fin m → PMF D} (h : ∃ i₀ : Fin m, ∀ i ≠ i₀, X i = PMF.uniformFintype D) :
    pmfCor X = 0 := by
  obtain ⟨i₀, hi₀⟩ := h
  rw [pmfCor_def]
  have hprod : ∀ d : D,
      ∏ i : Fin m, (X i d).toReal = (X i₀ d).toReal * ((Fintype.card D : ℝ)⁻¹) ^ (m - 1) :=
    fun d ↦ by
      rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m ↦ (X i d).toReal)
        (Finset.mem_univ i₀)]
      congr 1
      have heq : ∏ i ∈ Finset.univ.erase i₀, (X i d).toReal =
          ∏ _i ∈ Finset.univ.erase i₀, (Fintype.card D : ℝ)⁻¹ := Finset.prod_congr rfl fun i hi ↦ by
        rw [hi₀ i (Finset.ne_of_mem_erase hi), PMF.uniformFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
      rw [heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
  simp_rw [hprod, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, inv_pow, one_div, sub_self]

/-- Quantitative correlation bound when all but at most one of `X₁, ..., Xₘ` are within total
variation distance `α` of the uniform distribution on `D`: `|pmfCor X| ≤ (m - 1) * α`. -/
theorem abs_pmfCor_le_of_pmfTV_uniform_le_except_one {m : ℕ} (hm : 2 ≤ m) {D : Type*} [Fintype D]
    [Nonempty D] {X : Fin m → PMF D} {α : ℝ}
    (h : ∃ i₀ : Fin m, ∀ i ≠ i₀, pmfTV (X i) (PMF.uniformFintype D) ≤ α) :
    |pmfCor X| ≤ (m - 1 : ℝ) * α := by
  obtain ⟨i₀, hi₀⟩ := h
  set u : ℝ := (Fintype.card D : ℝ)⁻¹
  have hu : 0 ≤ u ∧ u ≤ 1 := inv_card_mem_Icc
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_of_lt hm), Nat.cast_one]
  have hunif : 1 / (Fintype.card D : ℝ) ^ (m - 1) =
      ∑ d : D, (X i₀ d).toReal * ∏ _i ∈ Finset.univ.erase i₀, u := by
    simp_rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, u, inv_pow, one_div]
  rw [pmfCor_def, hunif, ← Finset.sum_sub_distrib]
  have hterm : ∀ d : D,
      (∏ i : Fin m, (X i d).toReal) - (X i₀ d).toReal * ∏ _i ∈ Finset.univ.erase i₀, u =
        (X i₀ d).toReal * ((∏ i ∈ Finset.univ.erase i₀, (X i d).toReal) -
          ∏ _i ∈ Finset.univ.erase i₀, u) := fun d ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m ↦ (X i d).toReal)
      (Finset.mem_univ i₀)]; ring
  simp_rw [hterm]
  calc
    |∑ d : D, (X i₀ d).toReal * ((∏ i ∈ Finset.univ.erase i₀, (X i d).toReal) -
        ∏ _i ∈ Finset.univ.erase i₀, u)|
        ≤ ∑ d : D, (X i₀ d).toReal * |∏ i ∈ Finset.univ.erase i₀, (X i d).toReal -
            ∏ _i ∈ Finset.univ.erase i₀, u| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
    _ ≤ ∑ d : D, (X i₀ d).toReal * ∑ i ∈ Finset.univ.erase i₀, |(X i d).toReal - u| :=
          Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left
            (abs_prod_sub_prod_le _ _ _ (fun i _ ↦ pmf_toReal_mem_Icc _ _) fun _ _ ↦ hu)
            ENNReal.toReal_nonneg
    _ ≤ ∑ d : D, (X i₀ d).toReal * ∑ _i ∈ Finset.univ.erase i₀, α :=
          Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ by
            have hsub : |(X i d).toReal - u| ≤ pmfTV (X i) (PMF.uniformFintype D) := by
              simpa [u, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast] using
                abs_toReal_sub_le_pmfTV (X i) (PMF.uniformFintype D) d
            exact hsub.trans (hi₀ i (Finset.ne_of_mem_erase hi))) ENNReal.toReal_nonneg
    _ = (m - 1 : ℝ) * α := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
            one_mul, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, hcast]

/-- Lower bound on `pmfCor` when all but at most one coordinate distribution are
within total variation distance `α` of uniform. -/
theorem neg_mul_le_pmfCor_of_pmfTV_uniform_le_except_one {m : ℕ} (hm : 2 ≤ m) {D : Type*}
    [Fintype D] [Nonempty D] {X : Fin m → PMF D} {α : ℝ}
    (h : ∃ i₀ : Fin m, ∀ i ≠ i₀, pmfTV (X i) (PMF.uniformFintype D) ≤ α) :
    -((m - 1 : ℝ) * α) ≤ pmfCor X :=
  (abs_le.mp (abs_pmfCor_le_of_pmfTV_uniform_le_except_one hm h)).1

/-- Quantitative overlap lower bound `|D|⁻¹ - α ≤ pmfOverlap X` when all but at most one of
`X₁, ..., Xₘ` are within total variation distance `α` of the uniform distribution on `D`. -/
theorem inv_card_sub_le_pmfOverlap_of_pmfTV_uniform_le_except_one {m : ℕ} (hm : 2 ≤ m) {D : Type*}
    [Fintype D] [Nonempty D] {X : Fin m → PMF D} {α : ℝ} (hα : 0 ≤ α)
    (h : ∃ i₀ : Fin m, ∀ i ≠ i₀, pmfTV (X i) (PMF.uniformFintype D) ≤ α) :
    (Fintype.card D : ℝ)⁻¹ - α ≤ pmfOverlap X := by
  obtain ⟨i₀, hi₀⟩ := h
  have hex : ∃ d₀ : D, (Fintype.card D : ℝ)⁻¹ ≤ (X i₀ d₀).toReal := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun d _ ↦ hlt d
    rw [PMF.sum_toReal_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  obtain ⟨d₀, hd₀⟩ := hex
  refine le_pmfOverlap_of_forall_le (by omega) d₀ fun i ↦ ?_
  rcases eq_or_ne i i₀ with rfl | hne
  · linarith
  · have hsub : |(X i d₀).toReal - (Fintype.card D : ℝ)⁻¹| ≤
        pmfTV (X i) (PMF.uniformFintype D) := by
      simpa [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast] using
        abs_toReal_sub_le_pmfTV (X i) (PMF.uniformFintype D) d₀
    linarith [(abs_le.mp (hsub.trans (hi₀ i hne))).1]

/-- Strictly positive overlap implies that the supports of `X₁, ..., Xₘ` share a common
element. -/
theorem exists_mem_support_of_pmfOverlap_pos {m : ℕ} {D : Type*} [Fintype D]
    {X : Fin m → PMF D} (h : 0 < pmfOverlap X) : ∃ d : D, ∀ i : Fin m, d ∈ (X i).support := by
  have hm : 0 < m := by
    by_contra hm0; rw [pmfOverlap_def] at h; split_ifs at h; exact lt_irrefl 0 h
  rw [pmfOverlap_def] at h; split_ifs at h
  by_contra! hnone
  have hle0 : ∑ d : D, Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun i : Fin m ↦ (X i d).toReal) ≤ 0 := Finset.sum_nonpos fun d _ ↦ by
    obtain ⟨i, hi⟩ := hnone d
    rw [PMF.mem_support_iff, not_not] at hi
    exact (Finset.inf'_le (fun j : Fin m ↦ (X j d).toReal) (Finset.mem_univ i)).trans_eq
      (by simp [hi])
  linarith

/-- Centered-product counterexample on `ZMod 3` with `m = 3`: for point-mass distributions
`X i = PMF.pure (i.val : ZMod 3)`, the centered product sum equals `2 / 9 > 0` even though
`pmfOverlap X = 0`. -/
theorem centered_prod_zmod_three_pmfOverlap_zero :
    let X : Fin 3 → PMF (ZMod 3) := fun i ↦ PMF.pure (i.val : ZMod 3)
    (∑ d : ZMod 3, ∏ i : Fin 3, ((X i d).toReal - (3 : ℝ)⁻¹)) = 2 / 9 ∧ pmfOverlap X = 0 := by
  dsimp only
  let X : Fin 3 → PMF (ZMod 3) := fun i ↦ PMF.pure (i.val : ZMod 3)
  constructor
  · have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    have h01 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
    have h12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
    have h01' : (0 : ZMod 3) ≠ 1 := by decide
    have h02' : (0 : ZMod 3) ≠ 2 := by decide
    have h12' : (1 : ZMod 3) ≠ 2 := by decide
    rw [huniv, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
    simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, PMF.pure_apply, h01', h02', h12', h01'.symm, h02'.symm,
      h12'.symm, ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_zero]
    norm_num
  · rw [pmfOverlap_def]; split_ifs
    · refine Finset.sum_eq_zero fun d _ ↦ le_antisymm ?_
        (Finset.le_inf' _ _ fun _ _ ↦ ENNReal.toReal_nonneg)
      have hex : ∃ i : Fin 3, (i.val : ZMod 3) ≠ d := by
        by_cases hd0 : d = 0
        · exact ⟨1, by rw [hd0]; decide⟩
        · exact ⟨0, by simpa using Ne.symm hd0⟩
      obtain ⟨i, hi⟩ := hex
      exact (Finset.inf'_le (fun j : Fin 3 ↦ (X j d).toReal) (Finset.mem_univ i)).trans_eq
        (by simp [X, PMF.pure_apply, hi.symm])
    · contradiction

/-- Quantitative implication (1) ⇒ (2) in the proximity hierarchy: `pmfDiam X ≤ η` (`0 ≤ η`)
implies `-((m - 1) * η) ≤ pmfCor X`. -/
theorem neg_mul_le_pmfCor_of_pmfDiam_le {m : ℕ} (hm : 2 ≤ m) {D : Type*} [Fintype D] [Nonempty D]
    {X : Fin m → PMF D} {η : ℝ} (hη : 0 ≤ η) (h : pmfDiam X ≤ η) :
    -((m - 1 : ℝ) * η) ≤ pmfCor X := by
  have hpair := (pmfDiam_le_iff hη).mp h
  let i₀ : Fin m := ⟨0, by omega⟩
  have hconst : 1 / (Fintype.card D : ℝ) ^ (m - 1) ≤ ∑ d : D, ∏ _i : Fin m, (X i₀ d).toReal := by
    simpa only [pmfCor_def, sub_nonneg] using pmfCor_const_ge_zero (by omega) (X i₀)
  have hdiff : ∑ d : D, |∏ _i : Fin m, (X i₀ d).toReal - ∏ i : Fin m, (X i d).toReal| ≤
      (m - 1 : ℝ) * η := by
    calc
      ∑ d : D, |∏ _i : Fin m, (X i₀ d).toReal - ∏ i : Fin m, (X i d).toReal|
          ≤ ∑ d : D, ∑ i : Fin m, |(X i₀ d).toReal - (X i d).toReal| :=
            Finset.sum_le_sum fun d _ ↦ abs_prod_sub_prod_le Finset.univ _ _
              (fun _ _ ↦ pmf_toReal_mem_Icc _ _) (fun _ _ ↦ pmf_toReal_mem_Icc _ _)
      _ = ∑ i ∈ Finset.univ.erase i₀, pmfTV (X i₀) (X i) := by
            rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ
              (fun i ↦ ∑ d : D, |(X i₀ d).toReal - (X i d).toReal|) (Finset.mem_univ i₀)]
            simp [pmfTV_def]
      _ ≤ ∑ _i ∈ Finset.univ.erase i₀, η := Finset.sum_le_sum fun i _ ↦ hpair i₀ i
      _ = (m - 1 : ℝ) * η := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have habs_sum : |(∑ d : D, ∏ _i : Fin m, (X i₀ d).toReal) -
      (∑ d : D, ∏ i : Fin m, (X i d).toReal)| ≤ (m - 1 : ℝ) * η := by
    rw [← Finset.sum_sub_distrib]; exact (Finset.abs_sum_le_sum_abs _ _).trans hdiff
  rw [pmfCor_def]; linarith [(abs_le.mp habs_sum).2]

/-- Quantitative implication (1) ⇒ (2) matching the printed `|D|^(m - 2)` factor: `pmfDiam X ≤ η`
(`0 ≤ η`) implies `-((Fintype.card D : ℝ) ^ (m - 2) * η) ≤ pmfCor X`. -/
theorem neg_card_pow_mul_le_pmfCor_of_pmfDiam_le {m : ℕ} (hm : 2 ≤ m) {D : Type*} [Fintype D]
    [Nonempty D] {X : Fin m → PMF D} {η : ℝ} (hη : 0 ≤ η) (h : pmfDiam X ≤ η) :
    -((Fintype.card D : ℝ) ^ (m - 2) * η) ≤ pmfCor X := by
  by_cases hcard : Fintype.card D ≤ 1
  · have hsub : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp hcard
    obtain ⟨d₀⟩ := ‹Nonempty D›
    have huniq : Finset.univ = ({d₀} : Finset D) := by ext d; simp [Subsingleton.elim d d₀]
    have h1 : ∀ i, (X i d₀).toReal = 1 := fun i ↦ by
      have hs := PMF.sum_toReal_eq_one (X i); rwa [huniq, Finset.sum_singleton] at hs
    have hcor0 : pmfCor X = 0 := by
      rw [pmfCor_def, huniq, Finset.sum_singleton, Fintype.card_eq_one_iff.mpr ⟨d₀, fun d ↦
        Subsingleton.elim d d₀⟩]
      simp [h1]
    rw [hcor0]; exact neg_nonpos.mpr (by positivity)
  · have h2D : 2 ≤ Fintype.card D := by omega
    have hm_le_pow : (m - 1 : ℝ) ≤ (Fintype.card D : ℝ) ^ (m - 2) := by
      have hnat : m - 1 ≤ 2 ^ (m - 2) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        change k + 1 ≤ 2 ^ k
        exact Nat.lt_two_pow_self
      have hpow : (2 : ℝ) ^ (m - 2) ≤ (Fintype.card D : ℝ) ^ (m - 2) :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h2D) _
      exact (show (m - 1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_one]).trans
          (((Nat.cast_le (α := ℝ)).mpr hnat).trans (by simpa using hpow))
    have hmain := neg_mul_le_pmfCor_of_pmfDiam_le hm hη h
    nlinarith [mul_le_mul_of_nonneg_right hm_le_pow hη]

/-- Qualitative implication (1) ⇒ (2): for every `ν > 0` there exists `η > 0` such that
`pmfDiam X ≤ η` implies `-ν ≤ pmfCor X`. -/
theorem exists_eta_pmfDiam_imp_pmfCor_ge {m : ℕ} (hm : 2 ≤ m) {D : Type*} [Fintype D] [Nonempty D]
    {ν : ℝ} (hν : 0 < ν) :
    ∃ η > 0, ∀ X : Fin m → PMF D, pmfDiam X ≤ η → -ν ≤ pmfCor X := by
  have hm1 : (0 : ℝ) < (m - 1 : ℝ) := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨ν / (m - 1 : ℝ), div_pos hν hm1, fun X hX ↦ ?_⟩
  have hle := neg_mul_le_pmfCor_of_pmfDiam_le hm (div_pos hν hm1).le hX
  rwa [mul_div_cancel₀ _ hm1.ne'] at hle

/-- Quantitative implication (2) ⇒ (3) in the proximity hierarchy: `-ν ≤ pmfCor X` implies
`1 / |D|^m - ν / |D| ≤ pmfOverlap X`. -/
theorem le_pmfOverlap_of_neg_le_pmfCor {m : ℕ} (hm : 2 ≤ m) {D : Type*} [Fintype D] [Nonempty D]
    {X : Fin m → PMF D} {ν : ℝ} (h : -ν ≤ pmfCor X) :
    1 / (Fintype.card D : ℝ) ^ m - ν / (Fintype.card D : ℝ) ≤ pmfOverlap X := by
  set M : ℝ := (Fintype.card D : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hsum_ge : 1 / M ^ (m - 1) - ν ≤ ∑ d : D, ∏ i : Fin m, (X i d).toReal := by
    rw [pmfCor_def] at h; linarith
  have hex_d : ∃ d : D, 1 / M ^ m - ν / M ≤ ∏ i : Fin m, (X i d).toReal := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun d _ ↦ hlt d
    have hrhs : (∑ _d : D, (1 / M ^ m - ν / M)) = 1 / M ^ (m - 1) - ν := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show (Fintype.card D : ℝ) = M from rfl,
        show M ^ m = M ^ (m - 1) * M by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hm)]]
      field_simp [hM_ne]
    linarith
  obtain ⟨d, hd⟩ := hex_d
  refine le_pmfOverlap_of_forall_le (by omega) d fun i ↦ hd.trans ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin m ↦ (X j d).toReal) (Finset.mem_univ i)]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg
    (Finset.prod_le_one₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun j _ ↦ (pmf_toReal_mem_Icc (X j) d).2)

/-- Qualitative implication (2) ⇒ (3): there exists `A₀ > 0` (`A₀ = 1 / |D|^m`) such that for
every `A ∈ (0, A₀)`, there exists `ν > 0` with `-ν ≤ pmfCor X → A ≤ pmfOverlap X`. -/
theorem exists_nu_pmfCor_imp_pmfOverlap_ge {m : ℕ} (hm : 2 ≤ m) {D : Type*} [Fintype D]
    [Nonempty D] :
    ∃ A₀ > 0, ∀ A ∈ Set.Ioo 0 A₀, ∃ ν > 0,
      ∀ X : Fin m → PMF D, -ν ≤ pmfCor X → A ≤ pmfOverlap X := by
  set M : ℝ := (Fintype.card D : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := hM_pos.ne'
  refine ⟨1 / M ^ m, by positivity, fun A hA ↦
    ⟨M * (1 / M ^ m - A), mul_pos hM_pos (sub_pos.mpr hA.2), fun X hX ↦ ?_⟩⟩
  have hle := le_pmfOverlap_of_neg_le_pmfCor hm hX
  have hsub : 1 / M ^ m - M * (1 / M ^ m - A) / M = A := by field_simp [hM_ne]; ring
  linarith

/-- Implication (3) ⇒ (4) in the proximity hierarchy: `A ≤ pmfOverlap X` with `0 < A` implies
`0 < pmfOverlap X`. -/
theorem pmfOverlap_pos_of_ge_pos {m : ℕ} {D : Type*} [Fintype D] {X : Fin m → PMF D}
    {A : ℝ} (hA : 0 < A) (h : A ≤ pmfOverlap X) : 0 < pmfOverlap X := lt_of_lt_of_le hA h

end HierarchyAndRemarks

/-! ### 4. Probability-Simplex $\ell^1$-Covering Pigeonhole Lemmas -/

section SimplexCovering

private def simplexFinset (m N : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (N + 1)).filter fun v ↦ ∑ u : Fin m, v u ≤ N

private lemma mem_simplexFinset_iff {m N : ℕ} {v : Fin m → ℕ} :
    v ∈ simplexFinset m N ↔ ∑ u : Fin m, v u ≤ N := by
  simp only [simplexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum u
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ u)).trans hsum)

private lemma card_simplexFinset (m N : ℕ) : #(simplexFinset m N) = Nat.choose (N + m) m := by
  classical
  induction m generalizing N with
  | zero =>
    rw [show simplexFinset 0 N = Finset.univ from
      Finset.eq_univ_iff_forall.mpr fun _ ↦ mem_simplexFinset_iff.mpr (by simp)]; simp
  | succ m ihm =>
    induction N with
    | zero =>
      have hsing : simplexFinset (m + 1) 0 = {(0 : Fin (m + 1) → ℕ)} := by
        ext v; rw [mem_simplexFinset_iff, Finset.mem_singleton, Nat.le_zero, Finset.sum_eq_zero_iff]
        exact ⟨fun h ↦ funext fun u ↦ h u (Finset.mem_univ u), fun h u _ ↦ by simp [h]⟩
      rw [hsing, Finset.card_singleton, Nat.zero_add, Nat.choose_self]
    | succ N ihN =>
      let s₀ := (simplexFinset (m + 1) (N + 1)).filter fun v ↦ v (Fin.last m) = 0
      let s₁ := (simplexFinset (m + 1) (N + 1)).filter fun v ↦ v (Fin.last m) ≠ 0
      have hdisj : Disjoint s₀ s₁ := Finset.disjoint_left.mpr fun v h0 h1 ↦
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
      have hunion : s₀ ∪ s₁ = simplexFinset (m + 1) (N + 1) := by
        ext v; simp only [s₀, s₁, Finset.mem_union, Finset.mem_filter]; tauto
      have hs₀ : #s₀ = #(simplexFinset m (N + 1)) := by
        refine Finset.card_bij (fun v _ ↦ Fin.init v) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter, mem_simplexFinset_iff, Fin.sum_univ_castSucc] at hv
          rw [mem_simplexFinset_iff]; change ∑ u : Fin m, v u.castSucc ≤ N + 1; omega
        · intro v₁ hv₁ v₂ hv₂ hinit; ext u; cases u using Fin.lastCases with
          | last => exact (Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm
          | cast j => exact congrFun hinit j
        · intro w hw
          refine ⟨Fin.snoc w 0, Finset.mem_filter.mpr ⟨mem_simplexFinset_iff.mpr ?_, by simp⟩,
            by simp⟩
          rw [Fin.sum_univ_castSucc, Fin.snoc_last]
          simp_rw [Fin.snoc_castSucc]; simpa [mem_simplexFinset_iff] using hw
      have hs₁ : #s₁ = #(simplexFinset (m + 1) N) := by
        refine Finset.card_bij
          (fun v _ ↦ Function.update v (Fin.last m) (v (Fin.last m) - 1)) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter, mem_simplexFinset_iff, Fin.sum_univ_castSucc] at hv
          rw [mem_simplexFinset_iff, Fin.sum_univ_castSucc]
          have hcast : ∀ u : Fin m,
              Function.update v (Fin.last m) (v (Fin.last m) - 1) u.castSucc = v u.castSucc :=
            fun u ↦ Function.update_of_ne (Fin.castSucc_lt_last u).ne _ _
          simp_rw [hcast, Function.update_self]; omega
        · intro v₁ hv₁ v₂ hv₂ hupd
          have hlast1 := (Finset.mem_filter.mp hv₁).2
          have hlast2 := (Finset.mem_filter.mp hv₂).2
          ext u; by_cases hu : u = Fin.last m
          · subst hu; have hval := congrFun hupd (Fin.last m)
            simp only [Function.update_self] at hval; omega
          · simpa only [Function.update_of_ne hu] using congrFun hupd u
        · intro w hw
          rw [mem_simplexFinset_iff, Fin.sum_univ_castSucc] at hw
          refine ⟨Function.update w (Fin.last m) (w (Fin.last m) + 1),
            Finset.mem_filter.mpr ⟨mem_simplexFinset_iff.mpr ?_, by simp⟩, ?_⟩
          · rw [Fin.sum_univ_castSucc]
            have hcast : ∀ u : Fin m,
                Function.update w (Fin.last m) (w (Fin.last m) + 1) u.castSucc = w u.castSucc :=
              fun u ↦ Function.update_of_ne (Fin.castSucc_lt_last u).ne _ _
            simp_rw [hcast, Function.update_self]; omega
          · ext u; by_cases hu : u = Fin.last m <;> simp [hu]
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hs₀, hs₁, ihm (N + 1), ihN]
      have hpas := Nat.choose_succ_succ (N + m + 1) m
      rw [show N + 1 + m = N + m + 1 by omega, show N + (m + 1) = N + m + 1 by omega,
        show N + 1 + (m + 1) = N + m + 1 + 1 by omega]
      exact hpas.symm

private lemma exists_fiber_le_mul_card {κ α : Type*} [DecidableEq α]
    (L : Finset κ) (S : Finset α) (hS : S.Nonempty) (f : κ → α) (hf : ∀ i ∈ L, f i ∈ S) :
    ∃ v ∈ S, (#L : ℝ) ≤ (#S : ℝ) * (#(L.filter fun i ↦ f i = v) : ℝ) := by
  suffices hnat : ∃ v ∈ S, #L ≤ #S * #(L.filter fun i ↦ f i = v) from
    let ⟨v, hv, hle⟩ := hnat; ⟨v, hv, by exact_mod_cast hle⟩
  by_contra! hlt
  have hsum : #L = ∑ v ∈ S, #(L.filter fun i ↦ f i = v) := Finset.card_eq_sum_card_fiberwise hf
  have hstrict := Finset.sum_lt_sum_of_nonempty hS hlt
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, smul_eq_mul] at hstrict
  exact lt_irrefl _ hstrict

private lemma pmf_eq_of_subsingleton {D : Type*} [Subsingleton D] (p q : PMF D) : p = q := by
  ext d
  have h1 : ∀ r : PMF D, r d = 1 := fun r ↦
    (tsum_eq_single d fun x hx ↦ absurd (Subsingleton.elim x d) hx).symm.trans r.tsum_coe
  rw [h1 p, h1 q]

/-- **Stars-and-bars probability-simplex `ℓ¹`-covering pigeonhole lemma**: given any finite
family `P : κ → PMF D` indexed by `L : Finset κ` and any `τ > 0`, letting `M = |D|` and
`N = ⌈2 (M - 1) / τ⌉`, there exists `L' ⊆ L` with `pmfFamilyDiam L' P ≤ τ` and
`|L| ≤ binom(N + M - 1, M - 1) * |L'|`. -/
theorem exists_subfamily_pmfFamilyDiam_le {κ D : Type*} [Fintype D] [Nonempty D]
    (L : Finset κ) (P : κ → PMF D) {τ : ℝ} (hτ : 0 < τ) :
    let M : ℕ := Fintype.card D
    let N : ℕ := Nat.ceil (2 * (M - 1 : ℝ) / τ)
    ∃ (L' : Finset κ), L' ⊆ L ∧ pmfFamilyDiam L' P ≤ τ ∧
      (#L : ℝ) ≤ (Nat.choose (N + M - 1) (M - 1) : ℝ) * (#L' : ℝ) := by
  classical
  dsimp only
  set M : ℕ := Fintype.card D
  set N : ℕ := Nat.ceil (2 * (M - 1 : ℝ) / τ)
  have hM_pos : 1 ≤ M := Fintype.card_pos
  rcases Nat.eq_or_lt_of_le hM_pos with hM1 | hM2
  · have hM_sub : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp hM1.symm.le
    refine ⟨L, Finset.Subset.rfl, (pmfFamilyDiam_le_iff hτ.le).mpr fun i _ j _ ↦ ?_, ?_⟩
    · rw [pmf_eq_of_subsingleton (P i) (P j), pmfTV_self]; exact hτ.le
    · rw [← hM1, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
  · have hM_sub_pos : (0 : ℝ) < (M - 1 : ℝ) := by
      have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      linarith
    have hN_ge : 2 * (M - 1 : ℝ) / τ ≤ (N : ℝ) := Nat.le_ceil _
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (div_pos (by positivity) hτ) hN_ge
    let e : Fin ((M - 1) + 1) ≃ D :=
      (Fin.castOrderIso (Nat.sub_add_cancel hM_pos)).toEquiv.trans (Fintype.equivFin D).symm
    let a : κ → Fin (M - 1) → ℕ := fun i u ↦ Nat.floor ((P i (e u.castSucc)).toReal * (N : ℝ))
    have ha_mem : ∀ i ∈ L, a i ∈ simplexFinset (M - 1) N := fun i _ ↦ by
      rw [mem_simplexFinset_iff]
      have hsub_sum : ∑ u : Fin (M - 1), (P i (e u.castSucc)).toReal ≤ 1 := by
        have htot : (∑ u : Fin (M - 1), (P i (e u.castSucc)).toReal) +
            (P i (e (Fin.last (M - 1)))).toReal = 1 := by
          rw [← Fin.sum_univ_castSucc (fun v ↦ (P i (e v)).toReal),
            Fintype.sum_equiv e _ (fun d ↦ (P i d).toReal) fun _ ↦ rfl, PMF.sum_toReal_eq_one]
        linarith [show 0 ≤ (P i (e (Fin.last (M - 1)))).toReal from ENNReal.toReal_nonneg]
      have hcast_r : ((∑ u : Fin (M - 1), a i u : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        calc ∑ u : Fin (M - 1), (a i u : ℝ)
            ≤ ∑ u : Fin (M - 1), (P i (e u.castSucc)).toReal * (N : ℝ) :=
              Finset.sum_le_sum fun u _ ↦ Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg hN_pos.le)
          _ = (∑ u : Fin (M - 1), (P i (e u.castSucc)).toReal) * (N : ℝ) := by rw [Finset.sum_mul]
          _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hsub_sum hN_pos.le
          _ = (N : ℝ) := one_mul _
      exact_mod_cast hcast_r
    obtain ⟨v₀, _, hv₀⟩ := exists_fiber_le_mul_card L (simplexFinset (M - 1) N)
      ⟨0, mem_simplexFinset_iff.mpr (by simp)⟩ a ha_mem
    refine ⟨L.filter fun i ↦ a i = v₀, Finset.filter_subset _ _, ?_, by
      rwa [card_simplexFinset, show N + (M - 1) = N + M - 1 by omega] at hv₀⟩
    rw [pmfFamilyDiam_le_iff hτ.le]
    intro i hi j hj
    have hfl_eq : ∀ u : Fin (M - 1), a i u = a j u := fun u ↦
      congrFun ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) u
    have hcoord : ∀ u : Fin (M - 1),
        |(P i (e u.castSucc)).toReal - (P j (e u.castSucc)).toReal| ≤ (N : ℝ)⁻¹ := fun u ↦ by
      have h1 : (a i u : ℝ) ≤ (P i (e u.castSucc)).toReal * (N : ℝ) :=
        Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg hN_pos.le)
      have h2 : (P i (e u.castSucc)).toReal * (N : ℝ) < (a i u : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (a j u : ℝ) ≤ (P j (e u.castSucc)).toReal * (N : ℝ) :=
        Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg hN_pos.le)
      have h4 : (P j (e u.castSucc)).toReal * (N : ℝ) < (a j u : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul : |(P i (e u.castSucc)).toReal - (P j (e u.castSucc)).toReal| * (N : ℝ) ≤ 1 := by
        rw [← abs_of_pos hN_pos, ← abs_mul, sub_mul, abs_le]
        rw [hfl_eq u] at h1 h2; constructor <;> linarith
      simpa only [one_div] using (le_div_iff₀ hN_pos).mpr hmul
    have hsum0 : ∑ v : Fin ((M - 1) + 1), ((P i (e v)).toReal - (P j (e v)).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, Fintype.sum_equiv e _ (fun d ↦ (P i d).toReal) fun _ ↦ rfl,
        Fintype.sum_equiv e _ (fun d ↦ (P j d).toReal) fun _ ↦ rfl,
        PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
    rw [Fin.sum_univ_castSucc] at hsum0
    have hcast_sum : ∑ u : Fin (M - 1),
        |(P i (e u.castSucc)).toReal - (P j (e u.castSucc)).toReal| ≤ (M - 1 : ℝ) * (N : ℝ)⁻¹ :=
      (Finset.sum_le_sum fun u _ ↦ hcoord u).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub hM_pos, Nat.cast_one])
    have hlast : |(P i (e (Fin.last (M - 1)))).toReal - (P j (e (Fin.last (M - 1)))).toReal| ≤
        (M - 1 : ℝ) * (N : ℝ)⁻¹ := by
      rw [show (P i (e (Fin.last (M - 1)))).toReal - (P j (e (Fin.last (M - 1)))).toReal =
        -∑ u : Fin (M - 1), ((P i (e u.castSucc)).toReal - (P j (e u.castSucc)).toReal) by
        linarith, abs_neg]
      exact (Finset.abs_sum_le_sum_abs _ _).trans hcast_sum
    calc pmfTV (P i) (P j) = ∑ v : Fin ((M - 1) + 1), |(P i (e v)).toReal - (P j (e v)).toReal| :=
          (Fintype.sum_equiv e _ (fun d ↦ |(P i d).toReal - (P j d).toReal|) fun _ ↦ rfl).symm
      _ = (∑ u : Fin (M - 1), |(P i (e u.castSucc)).toReal - (P j (e u.castSucc)).toReal|) +
            |(P i (e (Fin.last (M - 1)))).toReal - (P j (e (Fin.last (M - 1)))).toReal| :=
          Fin.sum_univ_castSucc _
      _ ≤ (M - 1 : ℝ) * (N : ℝ)⁻¹ + (M - 1 : ℝ) * (N : ℝ)⁻¹ := add_le_add hcast_sum hlast
      _ = 2 * (M - 1 : ℝ) / (N : ℝ) := by ring
      _ ≤ τ := (div_le_iff₀ hN_pos).mpr (by linarith [(div_le_iff₀ hτ).mp hN_ge])

private lemma pow_self_le_three_pow_mul_factorial (m : ℕ) :
    (m : ℝ) ^ m ≤ 3 ^ m * (m.factorial : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ihm =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · norm_num
    · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hexp : (1 + 1 / (m : ℝ)) ^ m ≤ 3 := by
        calc (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / (m : ℝ)) ^ m :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) m
          _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp 1 := by field_simp [hm_ne]
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hsplit : ((m + 1 : ℕ) : ℝ) ^ (m + 1) =
          (m + 1 : ℝ) * ((1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m) := by
        rw [pow_succ', show ((m + 1 : ℕ) : ℝ) = (1 + 1 / (m : ℝ)) * (m : ℝ) by
          push_cast; field_simp [hm_ne], mul_pow]; field_simp [hm_ne]
      rw [hsplit, show ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) by
        rw [Nat.factorial_succ]; push_cast; ring]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hexp ihm (by positivity) (by positivity))
        (by positivity)).trans_eq (by ring)

/-- Elementary upper bound on stars-and-bars binomial coefficients: for `1 ≤ m`,
`binom(N + m, m) ≤ (3 * (N / m + 1)) ^ m`. -/
theorem choose_add_le_pow (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ((N + m).choose m : ℝ) ≤ (3 * ((N : ℝ) / (m : ℝ) + 1)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hdesc_eq : ((N + m).descFactorial m : ℝ) = (m.factorial : ℝ) * ((N + m).choose m : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (N + m) m
  have hdesc_le : ((N + m).descFactorial m : ℝ) ≤ (N + m : ℝ) ^ m := by
    rw [Nat.descFactorial_eq_prod_range]; push_cast
    exact (Finset.prod_le_prod₀ (g := fun _ ↦ (N + m : ℝ)) (fun _ _ ↦ by positivity)
      fun i _ ↦ by exact_mod_cast Nat.sub_le (N + m) i).trans_eq
      (by rw [Finset.prod_const, Finset.card_range])
  have hmul : ((N + m).choose m : ℝ) * (m.factorial : ℝ) * (m : ℝ) ^ m ≤
      (3 * ((N : ℝ) / (m : ℝ) + 1)) ^ m * (m.factorial : ℝ) * (m : ℝ) ^ m := by
    calc
      ((N + m).choose m : ℝ) * (m.factorial : ℝ) * (m : ℝ) ^ m
          = ((N + m).descFactorial m : ℝ) * (m : ℝ) ^ m := by rw [hdesc_eq]; ring
      _ ≤ (N + m : ℝ) ^ m * (3 ^ m * (m.factorial : ℝ)) :=
            mul_le_mul hdesc_le (pow_self_le_three_pow_mul_factorial m)
              (by positivity) (by positivity)
      _ = (3 * ((N : ℝ) / (m : ℝ) + 1)) ^ m * (m.factorial : ℝ) * (m : ℝ) ^ m := by
            rw [show (N + m : ℝ) = ((N : ℝ) / (m : ℝ) + 1) * (m : ℝ) by field_simp [hm_ne],
              mul_pow, mul_pow]; ring
  exact le_of_mul_le_mul_right (by linarith)
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hm_pos m))

/-- Quantitative `ℓ¹`-simplex covering extraction on `subsetFamilyDiam` for
`0 < η < 1 / 625`: produces `L' ⊆ L` of size at least `(η / B_base) ^ M_max * |L|` with
`subsetFamilyDiam L' A _ F ≤ 18 * η`. -/
theorem exists_subfamily_subsetFamilyDiam_le_of_lt_inv_625 {κ ι D : Type*} [Fintype D]
    {M_max B_base : ℕ} (hD : Fintype.card D ≤ M_max) (hB : 1 ≤ B_base)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / 625)
    (L : Finset κ) (A : κ → Finset (ι → Bool)) (hA : ∀ i ∈ L, (A i).Nonempty)
    (F : (ι → Bool) → D) :
    ∃ (L' : Finset κ) (hL' : L' ⊆ L),
      ((η / (B_base : ℝ)) ^ M_max) * (#L : ℝ) ≤ (#L' : ℝ) ∧
        subsetFamilyDiam L' A (fun i hi ↦ hA i (hL' hi)) F ≤ 18 * η := by
  classical
  by_cases hL_empty : L = ∅
  · subst hL_empty; exact ⟨∅, Finset.Subset.rfl, by simp, by simp [hη_pos.le]⟩
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hL_empty
  obtain ⟨x₀, _⟩ := hA i₀ hi₀
  have hNonemptyD : Nonempty D := ⟨F x₀⟩
  have hB_pos : (0 : ℝ) < (B_base : ℝ) := Nat.cast_pos.mpr hB
  have hB_ge : (1 : ℝ) ≤ (B_base : ℝ) := by exact_mod_cast hB
  have hratio_pos : 0 < η / (B_base : ℝ) := div_pos hη_pos hB_pos
  have hratio_le : η / (B_base : ℝ) ≤ 1 := (div_le_one hB_pos).mpr (by linarith)
  set M : ℕ := Fintype.card D
  have hM_pos : 1 ≤ M := Fintype.card_pos
  rcases Nat.eq_or_lt_of_le hM_pos with hM1 | hM2
  · have hM_sub : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp hM1.symm.le
    refine ⟨L, Finset.Subset.rfl,
      mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ hratio_pos.le hratio_le),
      (subsetFamilyDiam_le_iff (by linarith)).mpr fun i hi j hj ↦ ?_⟩
    rw [subsetTV_def, pmf_eq_of_subsingleton (subsetPushPMF (A i) (hA i hi) F)
      (subsetPushPMF (A j) (hA j hj) F), pmfTV_self]; linarith
  · let P : κ → PMF D := fun i ↦
      if hi : i ∈ L then subsetPushPMF (A i) (hA i hi) F else PMF.pure (F x₀)
    obtain ⟨L', hL', hdiam, hcard⟩ :=
      exists_subfamily_pmfFamilyDiam_le L P (τ := 18 * η) (by linarith)
    set m : ℕ := M - 1
    have hm1 : 1 ≤ m := by omega
    have hm_le : m ≤ M_max := by omega
    set N : ℕ := Nat.ceil (2 * (M - 1 : ℝ) / (18 * η))
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hM1_eq : (M - 1 : ℝ) = (m : ℝ) := by rw [Nat.cast_sub hM_pos, Nat.cast_one]
    have hN_lt : (N : ℝ) < (m : ℝ) / (9 * η) + 1 := by
      have harg : 2 * (M - 1 : ℝ) / (18 * η) = (m : ℝ) / (9 * η) := by rw [hM1_eq]; ring
      rw [← harg]; exact Nat.ceil_lt_add_one (div_nonneg (by rw [hM1_eq]; positivity) (by linarith))
    have hN_div_lt : (N : ℝ) / (m : ℝ) + 1 < 1 / (9 * η) + 2 := by
      have hdiv : (N : ℝ) / (m : ℝ) < 1 / (9 * η) + 1 / (m : ℝ) := by
        rw [div_lt_iff₀ hm_pos]
        calc (N : ℝ) < (m : ℝ) / (9 * η) + 1 := hN_lt
          _ = (1 / (9 * η) + 1 / (m : ℝ)) * (m : ℝ) := by field_simp [hm_pos.ne']
      linarith [show 1 / (m : ℝ) ≤ 1 from div_le_one_of_le₀ (by exact_mod_cast hm1) hm_pos.le]
    have hbase_le : 3 * ((N : ℝ) / (m : ℝ) + 1) ≤ (B_base : ℝ) / η := by
      have h6 : 3 * (1 / (9 * η) + 2) < 1 / η := by
        have hmul : (1 / (3 * η) + 6) * η < 1 := by field_simp [hη_pos.ne']; linarith
        have hlt : 1 / (3 * η) + 6 < 1 / η := (lt_div_iff₀ hη_pos).mpr hmul
        have heq3 : 3 * (1 / (9 * η) + 2) = 1 / (3 * η) + 6 := by ring
        linarith
      exact (mul_le_mul_of_nonneg_left hN_div_lt.le (by norm_num)).trans
        (h6.le.trans (div_le_div_of_nonneg_right hB_ge hη_pos.le))
    have hchoose_le : (Nat.choose (N + M - 1) (M - 1) : ℝ) ≤ ((B_base : ℝ) / η) ^ M_max := by
      rw [show N + M - 1 = N + m by omega]
      exact (choose_add_le_pow N hm1).trans ((pow_le_pow_left₀ (by positivity) hbase_le m).trans
        (pow_le_pow_right₀ ((one_le_div hη_pos).mpr (by linarith)) hm_le))
    refine ⟨L', hL', ?_, (subsetFamilyDiam_le_iff (by linarith)).mpr fun i hi j hj ↦ ?_⟩
    · have hL_le : (#L : ℝ) ≤ ((B_base : ℝ) / η) ^ M_max * (#L' : ℝ) :=
        hcard.trans (mul_le_mul_of_nonneg_right hchoose_le (Nat.cast_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left hL_le (pow_nonneg hratio_pos.le M_max)
      have hcancel : (η / (B_base : ℝ)) ^ M_max * (((B_base : ℝ) / η) ^ M_max * (#L' : ℝ)) =
          (#L' : ℝ) := by
        rw [← mul_assoc, ← mul_pow,
          show (η / (B_base : ℝ)) * ((B_base : ℝ) / η) = 1 by field_simp [hη_pos.ne', hB_pos.ne'],
          one_pow, one_mul]
      linarith
    · have hiP : P i = subsetPushPMF (A i) (hA i (hL' hi)) F := by simp [P, hL' hi]
      have hjP : P j = subsetPushPMF (A j) (hA j (hL' hj)) F := by simp [P, hL' hj]
      rw [subsetTV_def, ← hiP, ← hjP]; exact (pmfFamilyDiam_le_iff (by linarith)).mp hdiam i hi j hj

/-- General `ℓ¹`-simplex covering extraction on `subsetFamilyDiam` for arbitrary
`η > 0`: there exists `c > 0` depending only on `M_max` and `η` such that every family with
`|D| ≤ M_max` has a subfamily `L' ⊆ L` of size at least `c * |L|` and diameter at most `η`. -/
theorem exists_subfamily_subsetFamilyDiam_le.{u, v, w} (M_max : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ {κ : Type u} {ι : Type v} {D : Type w} [Fintype D],
      Fintype.card D ≤ M_max →
      ∀ (L : Finset κ) (A : κ → Finset (ι → Bool)) (hA : ∀ i ∈ L, (A i).Nonempty)
        (F : (ι → Bool) → D),
      ∃ (L' : Finset κ) (hL' : L' ⊆ L), c * (#L : ℝ) ≤ (#L' : ℝ) ∧
        subsetFamilyDiam L' A (fun i hi ↦ hA i (hL' hi)) F ≤ η := by
  let η' : ℝ := min (η / 18) (1 / 626)
  have hη'_pos : 0 < η' := lt_min (by linarith) (by norm_num)
  have hη'_lt : η' < 1 / 625 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨η' ^ M_max, pow_pos hη'_pos M_max, fun {κ ι D} _ hD L A hA F ↦ ?_⟩
  obtain ⟨L', hL', hcard, hdiam⟩ :=
    exists_subfamily_subsetFamilyDiam_le_of_lt_inv_625 hD (B_base := 1) le_rfl hη'_pos hη'_lt
      L A hA F
  exact ⟨L', hL', by simpa only [Nat.cast_one, div_one] using hcard,
    hdiam.trans (by linarith [min_le_left (η / 18) (1 / 626)])⟩

end SimplexCovering


end Papers.arxiv_2309_14229
