/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Swati
Bhattacharya, K. V. S. Hari, and Yonina C. Eldar, "Unfolding for Joint Channel Estimation and Symbol
Detection in MIMO Communication Systems", arXiv:2308.08917 (v1), https://arxiv.org/abs/2308.08917v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2308_08917/README.md. -/

public import PaperLib.Optimization.ADMM.Basic
public import Papers.arxiv_2308_08917.Defs

import Mathlib.Analysis.Convex.Hull

/-!
# Uplink MIMO System Model, QAM Constellations, and ADMIN Detection

Formalizes Sections II and III-A of `arXiv:2308.08917v1` (Bhattacharya, Hari, and Eldar):

1. **Block-fading uplink MIMO transmission
   (`Papers.arxiv_2308_08917.UplinkRealization.fullRx_eq`)**: proves Eq. (1),
   `Y = H * [X_t  X_d] + [V_t  V_d] = [Y_t  Y_d]`.
2. **Rectangular `β`-QAM constellation (`Papers.arxiv_2308_08917.card_qamConstellation`,
   `Papers.arxiv_2308_08917.qamConstellation_four`, `Papers.arxiv_2308_08917.qamAvgEnergy_eq`,
   `Papers.arxiv_2308_08917.qamAvgEnergy_four`)**: proves `|𝕊_β| = β` for `β = m ^ 2`, exact
   enumeration of `4`-QAM `{1 + j, 1 - j, -1 + j, -1 - j}`, and the average symbol energy identity
   `E_s = 2 * (β - 1) / 3` (with `E_s = 2` for `4`-QAM).
3. **Convex hull `𝒞`, box projection, and hard slicing
   (`Papers.arxiv_2308_08917.convexHull_qamConstellation_eq`,
   `Papers.arxiv_2308_08917.isMinOn_frobenius_qamProj_iff`,
   `Papers.arxiv_2308_08917.qamHardSlice_mem`,
   `Papers.arxiv_2308_08917.isMinOn_frobenius_qamHardSlice`)**: proves Eq. (3) identifying the
   convex hull of `𝕊_β` with the entrywise `ℓ_∞` box of radius `√β - 1`, proves unique Frobenius
   projection optimality of `qamProj`, and proves nearest-constellation optimality of hard slicing
   `𝕊_β(·)`.
4. **ADMIN convex relaxation and ADMM splitting (`Papers.arxiv_2308_08917.admin_eq_split`,
   `Papers.arxiv_2308_08917.admin_admmAugLagrangian_eq`)**: proves equivalence between Eqs. (4)
   and (5) and bridges ADMIN Eq. (6) to `ADMM.admmAugLagrangian`.

## Main declarations

- `Papers.arxiv_2308_08917.UplinkRealization.fullRx_eq`: uplink block matrix model Eq. (1).
- `Papers.arxiv_2308_08917.card_qamAxis`, `Papers.arxiv_2308_08917.card_qamConstellation`,
  `Papers.arxiv_2308_08917.qamConstellation_four`: cardinality and `4`-QAM enumeration of `𝕊_β`.
- `Papers.arxiv_2308_08917.qamAvgEnergy_eq`, `Papers.arxiv_2308_08917.qamAvgEnergy_four`:
  average symbol energy `E_s`.
- `Papers.arxiv_2308_08917.convexHull_qamConstellation_eq`,
  `Papers.arxiv_2308_08917.qamMatrixSet_subset_qamConvexHull`,
  `Papers.arxiv_2308_08917.qamProj_mem`,
  `Papers.arxiv_2308_08917.isMinOn_frobenius_qamProj_iff`: convex hull Eq. (3) and unique
  Frobenius box projection.
- `Papers.arxiv_2308_08917.qamHardSlice_mem`,
  `Papers.arxiv_2308_08917.isMinOn_frobenius_qamHardSlice`,
  `Papers.arxiv_2308_08917.qamHardSlice_eq_self`: nearest-constellation hard-decision slicing
  `𝕊_β(·)`.
- `Papers.arxiv_2308_08917.admin_eq_split`,
  `Papers.arxiv_2308_08917.admin_admmAugLagrangian_eq`: ADMIN split equivalence and Hilbert-space
  ADMM augmented Lagrangian bridge.

## Source correspondence

- `arXiv:2308.08917v1` (`doubleColumn_finalJournal_ver1.tex`), Section II (Eq. (1)) and
  Section III-A (Eqs. (2)–(6)).

## Formalization Notes

- In Eq. (3) and Section III-A, the convex hull `𝒞` has entrywise `ℓ_∞` bound `√β - 1` (`m - 1`),
  so the Euclidean projection onto `𝒞` is `qamProj` (`complexBoxClamp (m - 1)`), whereas line 149
  defines `𝒫_{∞, √β}` with radius `√β` (`paperInfBallProj`).
- In Eq. (6), completing the square from the unscaled augmented Lagrangian includes `- (ρ / 2) *
  ‖λ‖ ^ 2` (up to dual sign convention), which is constant in `(x, z)` for fixed `λ`.

Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2308_08917

/-! ### Block-fading uplink MIMO transmission model -/

/-- Under linear channel consistency `Y_t = H * X_t + V_t` and `Y_d = H * X_d + V_d`, the
concatenated received matrix `Y = [Y_t  Y_d]` satisfies `Y = H * [X_t  X_d] + [V_t  V_d]`. -/
theorem UplinkRealization.fullRx_eq {N K T_t T_d : ℕ} (r : UplinkRealization N K T_t T_d)
    (hcons : r.IsConsistent) :
    r.fullRx = r.channel * r.fullTx + r.fullNoise := by
  obtain ⟨ht, hd⟩ := (r.isConsistent_def).mp hcons
  rw [r.fullRx_def, r.fullTx_def, r.fullNoise_def]
  ext i j
  rcases j with jt | jd
  · simp [Matrix.mul_apply, ht]
  · simp [Matrix.mul_apply, hd]

/-! ### Rectangular QAM constellation cardinality and average energy -/

/-- The one-dimensional PAM level map `k ↦ 2 * k + 1 - m` is injective on `ℕ`. -/
theorem pamLevel_inj (m : ℕ) : Function.Injective (pamLevel m) := by
  intro k₁ k₂ hk
  rw [pamLevel_def, pamLevel_def] at hk
  have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
  exact Nat.cast_injective hcast

/-- The one-dimensional PAM alphabet `qamAxis m` has cardinality `m`. -/
@[simp]
theorem card_qamAxis (m : ℕ) : (qamAxis m).card = m := by
  rw [qamAxis_def, Finset.card_image_of_injective _ (pamLevel_inj m), Finset.card_range]

private lemma qamComplex_inj :
    Function.Injective (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
  intro p₁ p₂ hp
  have hre := congrArg Complex.re hp
  have him := congrArg Complex.im hp
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at hre him
  exact Prod.ext hre him

/-- The rectangular `β`-QAM constellation `qamConstellation m` (`β = m ^ 2`) has cardinality
`m ^ 2`. -/
@[simp]
theorem card_qamConstellation (m : ℕ) : (qamConstellation m).card = m ^ 2 := by
  rw [qamConstellation_def, Finset.card_image_of_injective _ qamComplex_inj, Finset.card_product,
    card_qamAxis, sq]

/-- For `m = 2` (`4`-QAM), the one-dimensional PAM alphabet is `{-1, 1}`. -/
theorem qamAxis_two : qamAxis 2 = {-1, 1} := by
  rw [qamAxis_def]
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
    pamLevel_def]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases k with _ | _ | k
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)
    · omega
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by norm_num⟩
    · exact ⟨1, by omega, by norm_num⟩

/-- For `4`-QAM (`m = 2`), `qamConstellation 2 = {1 + I, 1 - I, -1 + I, -1 - I}`. -/
theorem qamConstellation_four :
    qamConstellation 2 =
      {1 + Complex.I, 1 - Complex.I, -1 + Complex.I, -1 - Complex.I} := by
  rw [qamConstellation_def, qamAxis_two]
  ext z
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨rfl | rfl, rfl | rfl⟩, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (by simp [sub_eq_add_neg])))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inl (by simp [sub_eq_add_neg]))
    · exact Or.inl (by simp)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨1, 1⟩, ⟨Or.inr rfl, Or.inr rfl⟩, by simp⟩
    · exact ⟨⟨1, -1⟩, ⟨Or.inr rfl, Or.inl rfl⟩, by simp [sub_eq_add_neg]⟩
    · exact ⟨⟨-1, 1⟩, ⟨Or.inl rfl, Or.inr rfl⟩, by simp⟩
    · exact ⟨⟨-1, -1⟩, ⟨Or.inl rfl, Or.inl rfl⟩, by simp [sub_eq_add_neg]⟩

private lemma pamLevel_succ (m k : ℕ) :
    pamLevel (m + 1) k = pamLevel m k - 1 := by
  rw [pamLevel_def, pamLevel_def]
  push_cast
  ring

private lemma pamLevel_self (m : ℕ) :
    pamLevel (m + 1) m = (m : ℝ) := by
  rw [pamLevel_def]
  push_cast
  ring

private lemma sum_pamLevel (m : ℕ) :
    ∑ k ∈ Finset.range m, pamLevel m k = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, pamLevel_self]
      simp_rw [pamLevel_succ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, ih]
      ring

private lemma sum_sq_pamLevel (m : ℕ) :
    ∑ k ∈ Finset.range m, pamLevel m k ^ 2 = (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, pamLevel_self]
      have hsq : ∀ k ∈ Finset.range m,
          pamLevel (m + 1) k ^ 2 = pamLevel m k ^ 2 - 2 * pamLevel m k + 1 := fun k _ ↦ by
        rw [pamLevel_succ]
        ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ih, sum_pamLevel, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      push_cast
      ring

/-- Average symbol energy `E_s = (2 * (β - 1)) / 3` (`β = m ^ 2`) for any nonempty rectangular
`β`-QAM constellation (`1 ≤ m`). -/
theorem qamAvgEnergy_eq {m : ℕ} (hm : 1 ≤ m) :
    qamAvgEnergy m = 2 * ((m : ℝ) ^ 2 - 1) / 3 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [qamAvgEnergy_def, qamConstellation_def]
  rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ qamComplex_inj h), Finset.sum_product]
  have hnorm : ∀ a b : ℝ, ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, sq, sq]
  simp_rw [hnorm, Finset.sum_add_distrib, Finset.sum_const, card_qamAxis, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [qamAxis_def, Finset.sum_image (fun k₁ _ k₂ _ h ↦ pamLevel_inj m h), sum_sq_pamLevel]
  field_simp [hm_pos.ne']
  ring

/-- For `4`-QAM (`m = 2`), the average symbol energy equals `E_s = 2`. -/
theorem qamAvgEnergy_four : qamAvgEnergy 2 = 2 := by
  rw [qamAvgEnergy_eq (by decide)]
  norm_num

/-! ### Convex hull `𝒞`, box projection, and hard-decision slicing -/

private lemma mem_qamAxis_abs_le {m : ℕ} {a : ℝ} (ha : a ∈ qamAxis m) :
    |a| ≤ (m : ℝ) - 1 := by
  rw [qamAxis_def, Finset.mem_image] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  have hk_lt : k < m := Finset.mem_range.mp hk
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_le : (k : ℝ) ≤ (m : ℝ) - 1 := by
    have h1 : k + 1 ≤ m := hk_lt
    have h2 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  rw [pamLevel_def, abs_le]
  constructor <;> linarith

/-- Every discrete QAM matrix `X ∈ 𝕊_β^{K × T_d}` belongs to the convex hull `𝒞`. -/
theorem qamMatrixSet_subset_qamConvexHull (K T_d m : ℕ) :
    qamMatrixSet K T_d m ⊆ qamConvexHull K T_d m := by
  intro X hX
  rw [mem_qamConvexHull]
  intro i j
  have hij := (mem_qamMatrixSet K T_d m X).mp hX i j
  rw [qamConstellation_def, Finset.mem_image] at hij
  obtain ⟨⟨a, b⟩, hab, hval⟩ := hij
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  have hre : (X i j).re = a := by
    rw [← hval]
    simp
  have him : (X i j).im = b := by
    rw [← hval]
    simp
  rw [hre, him]
  exact ⟨mem_qamAxis_abs_le ha, mem_qamAxis_abs_le hb⟩

/-- For `1 ≤ m`, the `ℝ`-convex hull of `qamConstellation m` in `ℂ` is the square
`{z : ℂ | |z.re| ≤ m - 1 ∧ |z.im| ≤ m - 1}`. -/
theorem convexHull_qamConstellation_eq {m : ℕ} (hm : 1 ≤ m) :
    convexHull ℝ (qamConstellation m : Set ℂ) =
      {z : ℂ | |z.re| ≤ (m : ℝ) - 1 ∧ |z.im| ≤ (m : ℝ) - 1} := by
  let S : Set ℂ := {z : ℂ | |z.re| ≤ (m : ℝ) - 1 ∧ |z.im| ≤ (m : ℝ) - 1}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [S, Set.mem_ofPred_eq] at hx hy ⊢
    have hre_smul : (a • x + b • y).re = a * x.re + b * y.re := by
      simp [Complex.real_smul]
    have him_smul : (a • x + b • y).im = a * x.im + b * y.im := by
      simp [Complex.real_smul]
    have ha_abs : |a| = a := abs_of_nonneg ha
    have hb_abs : |b| = b := abs_of_nonneg hb
    refine ⟨?_, ?_⟩
    · rw [hre_smul]
      calc |a * x.re + b * y.re|
          ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
        _ = a * |x.re| + b * |y.re| := by rw [abs_mul, abs_mul, ha_abs, hb_abs]
        _ ≤ a * ((m : ℝ) - 1) + b * ((m : ℝ) - 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = (m : ℝ) - 1 := by rw [← add_mul, hab, one_mul]
    · rw [him_smul]
      calc |a * x.im + b * y.im|
          ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
        _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, ha_abs, hb_abs]
        _ ≤ a * ((m : ℝ) - 1) + b * ((m : ℝ) - 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = (m : ℝ) - 1 := by rw [← add_mul, hab, one_mul]
  refine Set.Subset.antisymm (convexHull_min (fun z hz ↦ ?_) hS_conv) (fun z hz ↦ ?_)
  · rw [Finset.mem_coe, qamConstellation_def, Finset.mem_image] at hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    simpa [S] using And.intro (mem_qamAxis_abs_le ha) (mem_qamAxis_abs_le hb)
  · have h0_mem : -((m : ℝ) - 1) ∈ qamAxis m := by
      rw [qamAxis_def, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr hm, by rw [pamLevel_def]; simp⟩
    have hm1_mem : ((m : ℝ) - 1) ∈ qamAxis m := by
      rw [qamAxis_def, Finset.mem_image]
      refine ⟨m - 1, Finset.mem_range.mpr (Nat.sub_lt hm zero_lt_one), ?_⟩
      rw [pamLevel_def, Nat.cast_sub hm, Nat.cast_one]
      ring
    let B : ℝ := (m : ℝ) - 1
    have hcorner : ∀ a ∈ ({-B, B} : Set ℝ), ∀ b ∈ ({-B, B} : Set ℝ),
        (a : ℂ) + (b : ℂ) * Complex.I ∈ convexHull ℝ (qamConstellation m : Set ℂ) := by
      intro a ha b hb
      apply subset_convexHull
      rw [Finset.mem_coe, qamConstellation_def, Finset.mem_image]
      refine ⟨⟨a, b⟩, Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · rcases ha with rfl | rfl <;> assumption
      · rcases hb with rfl | rfl <;> assumption
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ B by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith) with hB0 | hBpos
    · have hz0 : z = 0 := by
        have hre : z.re = 0 := abs_eq_zero.mp (le_antisymm (by simpa [B, ← hB0] using hz.1)
          (abs_nonneg _))
        have him : z.im = 0 := abs_eq_zero.mp (le_antisymm (by simpa [B, ← hB0] using hz.2)
          (abs_nonneg _))
        exact Complex.ext hre him
      rw [hz0]
      simpa [B, ← hB0] using hcorner (-B) (Or.inl rfl) (-B) (Or.inl rfl)
    · have hconv := convex_convexHull ℝ (qamConstellation m : Set ℂ)
      let p00 : ℂ := ((-B : ℝ) : ℂ) + ((-B : ℝ) : ℂ) * Complex.I
      let p01 : ℂ := ((-B : ℝ) : ℂ) + ((B : ℝ) : ℂ) * Complex.I
      let p10 : ℂ := ((B : ℝ) : ℂ) + ((-B : ℝ) : ℂ) * Complex.I
      let p11 : ℂ := ((B : ℝ) : ℂ) + ((B : ℝ) : ℂ) * Complex.I
      have hp00 := hcorner (-B) (Or.inl rfl) (-B) (Or.inl rfl)
      have hp01 := hcorner (-B) (Or.inl rfl) B (Or.inr rfl)
      have hp10 := hcorner B (Or.inr rfl) (-B) (Or.inl rfl)
      have hp11 := hcorner B (Or.inr rfl) B (Or.inr rfl)
      let tx : ℝ := (z.re + B) / (2 * B)
      let ty : ℝ := (z.im + B) / (2 * B)
      obtain ⟨hx1, hx2⟩ := abs_le.mp (show |z.re| ≤ B from hz.1)
      obtain ⟨hy1, hy2⟩ := abs_le.mp (show |z.im| ≤ B from hz.2)
      have htx0 : 0 ≤ tx := div_nonneg (by linarith) (by positivity)
      have htx1 : 0 ≤ 1 - tx := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hty0 : 0 ≤ ty := div_nonneg (by linarith) (by positivity)
      have hty1 : 0 ≤ 1 - ty := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hleft : (1 - ty) • p00 + ty • p01 ∈ convexHull ℝ (qamConstellation m : Set ℂ) :=
        hconv hp00 hp01 hty1 hty0 (sub_add_cancel 1 ty)
      have hright : (1 - ty) • p10 + ty • p11 ∈ convexHull ℝ (qamConstellation m : Set ℂ) :=
        hconv hp10 hp11 hty1 hty0 (sub_add_cancel 1 ty)
      have hcomb := hconv hleft hright htx1 htx0 (sub_add_cancel 1 tx)
      have hzeq : (1 - tx) • ((1 - ty) • p00 + ty • p01) +
          tx • ((1 - ty) • p10 + ty • p11) = z := by
        dsimp only [tx, ty]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero,
            p00, p01, p10, p11]
          field_simp [hBpos.ne']
          ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
            p00, p01, p10, p11]
          field_simp [hBpos.ne']
          ring
      rwa [hzeq] at hcomb

/-- For `1 ≤ m`, `qamProj K T_d m W` lies in the convex hull `qamConvexHull K T_d m`. -/
theorem qamProj_mem (K T_d : ℕ) {m : ℕ} (hm : 1 ≤ m) (W : Matrix (Fin K) (Fin T_d) ℂ) :
    qamProj K T_d m W ∈ qamConvexHull K T_d m := by
  have hB : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [qamProj_def, mem_qamConvexHull]
  exact Matrix.complexBoxClamp_mem hB W

/-- **Unique global Frobenius projection onto the QAM convex hull `𝒞`.** For `1 ≤ m`,
`Z = qamProj K T_d m W` if and only if `Z ∈ qamConvexHull K T_d m` and `Z` minimizes
`M ↦ ‖M - W‖ ^ 2` on `qamConvexHull K T_d m`. -/
theorem isMinOn_frobenius_qamProj_iff (K T_d : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (W Z : Matrix (Fin K) (Fin T_d) ℂ) :
    (Z ∈ qamConvexHull K T_d m ∧
        IsMinOn (fun M ↦ ‖M - W‖ ^ 2) (qamConvexHull K T_d m) Z) ↔
      Z = qamProj K T_d m W := by
  have hB : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [qamProj_def, qamConvexHull_def]
  exact Matrix.isMinOn_frobenius_complexBoxClamp_iff hB W Z

/-- For `1 ≤ m`, `pamHardSlice m x` always belongs to the 1D PAM alphabet `qamAxis m`. -/
theorem pamHardSlice_mem {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    pamHardSlice m x ∈ qamAxis m := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  rw [pamHardSlice_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm0 h)), qamAxis_def,
    Finset.mem_image]
  refine ⟨Nat.min (m - 1) (Int.toNat ⌊(x + (m : ℝ)) / 2⌋), Finset.mem_range.mpr ?_, rfl⟩
  exact Nat.lt_of_le_pred hm (Nat.min_le_left _ _)

/-- **Nearest-neighbor optimality of `pamHardSlice`.** For `1 ≤ m` and `x : ℝ`, `pamHardSlice m x`
minimizes `a ↦ |x - a|` over `a ∈ qamAxis m`. -/
theorem isMinOn_abs_pamHardSlice {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    IsMinOn (fun a : ℝ ↦ |x - a|) (qamAxis m : Set ℝ) (pamHardSlice m x) := by
  intro a ha
  rw [Finset.mem_coe, qamAxis_def, Finset.mem_image] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  have hj_lt : j < m := Finset.mem_range.mp hj
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  change |x - pamHardSlice m x| ≤ |x - pamLevel m j|
  rw [pamHardSlice_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm0 h))]
  set u : ℝ := (x + (m : ℝ) - 1) / 2
  have hu_eq : (x + (m : ℝ)) / 2 = u + 1 / 2 := by ring
  rw [hu_eq]
  set k : ℕ := Nat.min (m - 1) (Int.toNat ⌊u + 1 / 2⌋)
  have hk_le : k ≤ m - 1 := Nat.min_le_left _ _
  have hj_le : j ≤ m - 1 := Nat.le_pred_of_lt hj_lt
  have hdiff : ∀ idx : ℕ, x - pamLevel m idx = 2 * (u - (idx : ℝ)) := by
    intro idx
    rw [pamLevel_def]
    ring
  rw [hdiff k, hdiff j, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases lt_or_ge u (1 / 2) with hu1 | hu1
  · have hfl : ⌊u + 1 / 2⌋ ≤ 0 := Int.floor_le_iff.mpr (by simp; linarith)
    have hnat : Int.toNat ⌊u + 1 / 2⌋ = 0 := Int.toNat_of_nonpos hfl
    have hk0 : k = 0 := by
      dsimp only [k]
      rw [hnat]
      exact Nat.min_eq_right (Nat.zero_le _)
    rw [hk0, Nat.cast_zero, sub_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
      rw [abs_of_neg (show u - (j : ℝ) < 0 by linarith), abs_le]
      constructor <;> linarith
  · rcases le_or_gt ((m : ℝ) - 3 / 2) u with hu2 | hu2
    · have hfl : ((m - 1 : ℕ) : ℤ) ≤ ⌊u + 1 / 2⌋ := by
        rw [Int.le_floor, Int.cast_natCast, Nat.cast_sub hm, Nat.cast_one]
        linarith
      have hnat : m - 1 ≤ Int.toNat ⌊u + 1 / 2⌋ := by
        set f := ⌊u + 1 / 2⌋
        omega
      have hkm : k = m - 1 := Nat.min_eq_left hnat
      rw [hkm]
      rcases eq_or_lt_of_le hj_le with rfl | hjlt
      · exact le_rfl
      · have hj_le2 : (j : ℝ) ≤ (m : ℝ) - 2 := by
          have hj_s : j + 1 ≤ m - 1 := hjlt
          have h1 : (j : ℝ) + 1 ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hj_s
          rw [Nat.cast_sub hm, Nat.cast_one] at h1
          linarith
        have hkm_real : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hm, Nat.cast_one]
        rw [hkm_real, abs_le]
        constructor <;> linarith [le_abs_self (u - (j : ℝ)), neg_le_abs (u - (j : ℝ))]
    · have hfl_nn : (0 : ℤ) ≤ ⌊u + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith)
      have hfl_lt : ⌊u + 1 / 2⌋ ≤ ((m - 1 : ℕ) : ℤ) := by
        rw [Int.floor_le_iff, Int.cast_natCast, Nat.cast_sub hm, Nat.cast_one]
        linarith
      have hnat_le : Int.toNat ⌊u + 1 / 2⌋ ≤ m - 1 := (Int.toNat_le).mpr hfl_lt
      have hk_eq : k = Int.toNat ⌊u + 1 / 2⌋ := Nat.min_eq_right hnat_le
      have hk_int : (k : ℤ) = ⌊u + 1 / 2⌋ := by
        rw [hk_eq]
        exact Int.toNat_of_nonneg hfl_nn
      have hk_real : (k : ℝ) = ((⌊u + 1 / 2⌋ : ℤ) : ℝ) := by
        exact_mod_cast hk_int
      have hfl1 : (k : ℝ) ≤ u + 1 / 2 := by
        rw [hk_real]
        exact Int.floor_le (u + 1 / 2)
      have hfl2 : u + 1 / 2 < (k : ℝ) + 1 := by
        rw [hk_real]
        exact Int.lt_floor_add_one (u + 1 / 2)
      have hk_half : |u - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      rcases eq_or_ne j k with rfl | hjk
      · exact le_rfl
      · have hjk_abs : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
          rcases lt_or_gt_of_ne hjk with h1 | h2
          · have h1' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
            rw [abs_of_neg (by linarith)]
            linarith
          · have h2' : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h2
            rw [abs_of_pos (by linarith)]
            linarith
        have htri : |(j : ℝ) - (k : ℝ)| - |u - (k : ℝ)| ≤ |u - (j : ℝ)| := by
          have hsub : (j : ℝ) - (k : ℝ) = (u - (k : ℝ)) - (u - (j : ℝ)) := by ring
          have habs := abs_sub ((u - (k : ℝ))) ((u - (j : ℝ)))
          rw [← hsub] at habs
          linarith
        linarith

/-- `pamHardSlice m` fixes every point already in `qamAxis m`. -/
@[simp]
theorem pamHardSlice_eq_self {m : ℕ} {a : ℝ} (ha : a ∈ qamAxis m) :
    pamHardSlice m a = a := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hmz : m = 0 := by omega
    rw [hmz, qamAxis_def, Finset.range_zero, Finset.image_empty] at ha
    exact Finset.notMem_empty a ha
  have hmin : |a - pamHardSlice m a| ≤ |a - a| :=
    isMinOn_abs_pamHardSlice hm a (Finset.mem_coe.mpr ha)
  rw [sub_self, abs_zero] at hmin
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hmin)).symm

/-- For `1 ≤ m`, `qamHardSlice K T_d m W` belongs to the discrete constellation matrix set
`qamMatrixSet K T_d m`. -/
theorem qamHardSlice_mem (K T_d : ℕ) {m : ℕ} (hm : 1 ≤ m) (W : Matrix (Fin K) (Fin T_d) ℂ) :
    qamHardSlice K T_d m W ∈ qamMatrixSet K T_d m := by
  rw [mem_qamMatrixSet]
  intro i j
  rw [qamHardSlice_apply, qamConstellation_def, Finset.mem_image]
  exact ⟨⟨pamHardSlice m (W i j).re, pamHardSlice m (W i j).im⟩,
    Finset.mem_product.mpr ⟨pamHardSlice_mem hm _, pamHardSlice_mem hm _⟩, rfl⟩

/-- **Nearest-constellation optimality of hard slicing `𝕊_β(·)`.** For `1 ≤ m`, `qamHardSlice
K T_d m W` minimizes the squared Frobenius distance `X ↦ ‖X - W‖ ^ 2` over all discrete
constellation matrices `X ∈ qamMatrixSet K T_d m`. -/
theorem isMinOn_frobenius_qamHardSlice (K T_d : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (W : Matrix (Fin K) (Fin T_d) ℂ) :
    IsMinOn (fun X ↦ ‖X - W‖ ^ 2) (qamMatrixSet K T_d m) (qamHardSlice K T_d m W) := by
  intro X hX
  change ‖qamHardSlice K T_d m W - W‖ ^ 2 ≤ ‖X - W‖ ^ 2
  have hsq : ∀ M : Matrix (Fin K) (Fin T_d) ℂ,
      ‖M - W‖ ^ 2 = ∑ i, ∑ j, (((M i j).re - (W i j).re) ^ 2 + ((M i j).im - (W i j).im) ^ 2) :=
    fun M ↦ by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.normSq_apply, Matrix.sub_apply, Complex.sub_re, Complex.sub_im, sq, sq]
  rw [hsq (qamHardSlice K T_d m W), hsq X]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hij := (mem_qamMatrixSet K T_d m X).mp hX i j
  rw [qamConstellation_def, Finset.mem_image] at hij
  obtain ⟨⟨a, b⟩, hab, hval⟩ := hij
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  have hre_X : (X i j).re = a := by rw [← hval]; simp
  have him_X : (X i j).im = b := by rw [← hval]; simp
  have hre_S : (qamHardSlice K T_d m W i j).re = pamHardSlice m (W i j).re := by
    rw [qamHardSlice_apply]
    simp
  have him_S : (qamHardSlice K T_d m W i j).im = pamHardSlice m (W i j).im := by
    rw [qamHardSlice_apply]
    simp
  rw [hre_X, him_X, hre_S, him_S]
  have hmin_re := isMinOn_abs_pamHardSlice hm (W i j).re (Finset.mem_coe.mpr ha)
  have hmin_im := isMinOn_abs_pamHardSlice hm (W i j).im (Finset.mem_coe.mpr hb)
  have hsq_re : (pamHardSlice m (W i j).re - (W i j).re) ^ 2 ≤ (a - (W i j).re) ^ 2 := by
    rw [← sq_abs (pamHardSlice m (W i j).re - (W i j).re), ← sq_abs (a - (W i j).re),
      abs_sub_comm (pamHardSlice m (W i j).re), abs_sub_comm a]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hmin_re
  have hsq_im : (pamHardSlice m (W i j).im - (W i j).im) ^ 2 ≤ (b - (W i j).im) ^ 2 := by
    rw [← sq_abs (pamHardSlice m (W i j).im - (W i j).im), ← sq_abs (b - (W i j).im),
      abs_sub_comm (pamHardSlice m (W i j).im), abs_sub_comm b]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hmin_im
  exact add_le_add hsq_re hsq_im

/-- Hard slicing `qamHardSlice K T_d m` acts as the identity on any matrix already in
`qamMatrixSet K T_d m`. -/
@[simp]
theorem qamHardSlice_eq_self (K T_d m : ℕ) {X : Matrix (Fin K) (Fin T_d) ℂ}
    (hX : X ∈ qamMatrixSet K T_d m) :
    qamHardSlice K T_d m X = X := by
  ext i j
  have hij := (mem_qamMatrixSet K T_d m X).mp hX i j
  rw [qamConstellation_def, Finset.mem_image] at hij
  obtain ⟨⟨a, b⟩, hab, hval⟩ := hij
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  have hre : (X i j).re = a := by rw [← hval]; simp
  have him : (X i j).im = b := by rw [← hval]; simp
  apply Complex.ext
  · rw [qamHardSlice_apply]
    simp [hre, pamHardSlice_eq_self ha]
  · rw [qamHardSlice_apply]
    simp [him, pamHardSlice_eq_self hb]

/-! ### ADMIN convex relaxation and ADMM augmented Lagrangian bridge -/

/-- **ADMIN variable-splitting equivalence.** A vector `x` minimizes `adminObjective N K y H` on
`qamConvexHull K 1 m` if and only if `(x, x)` minimizes the split objective
`(u, z) ↦ adminObjective N K y H u` on `{(u, z) | z ∈ qamConvexHull K 1 m ∧ u = z}`. -/
theorem admin_eq_split (N K m : ℕ) (y : Matrix (Fin N) (Fin 1) ℂ)
    (H : Matrix (Fin N) (Fin K) ℂ) (x : Matrix (Fin K) (Fin 1) ℂ) :
    (x ∈ qamConvexHull K 1 m ∧ IsMinOn (adminObjective N K y H) (qamConvexHull K 1 m) x) ↔
      ((x, x) ∈ {p : Matrix (Fin K) (Fin 1) ℂ × Matrix (Fin K) (Fin 1) ℂ |
          p.2 ∈ qamConvexHull K 1 m ∧ p.1 = p.2} ∧
        IsMinOn (fun p ↦ adminObjective N K y H p.1)
          {p : Matrix (Fin K) (Fin 1) ℂ × Matrix (Fin K) (Fin 1) ℂ |
            p.2 ∈ qamConvexHull K 1 m ∧ p.1 = p.2}
          (x, x)) := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨⟨hx, rfl⟩, fun p hp ↦ ?_⟩
    have hz : p.2 ∈ qamConvexHull K 1 m := hp.1
    have huz : p.1 = p.2 := hp.2
    change adminObjective N K y H x ≤ adminObjective N K y H p.1
    rw [huz]
    exact hmin (a := p.2) hz
  · rintro ⟨⟨hx, _⟩, hmin⟩
    refine ⟨hx, fun z hz ↦ ?_⟩
    exact @hmin (z, z) ⟨hz, rfl⟩

/-- **Bridge between `adminAugLagrangian` and `ADMM.admmAugLagrangian`.** Realifying complex column
vectors `x, z, dual : Matrix (Fin K) (Fin 1) ℂ` into
`EuclideanSpace ℝ ((Fin K ⊕ Fin K) × Fin 1)` via `Matrix.realStack`, the Hilbert-space
`ADMM.admmAugLagrangian` with `A = id`, `B = -id`, `c = 0`, and dual multiplier `ρ • dual_vec`
agrees with `adminAugLagrangian N K y H ρ x z dual` up to `- (ρ / 2) * ‖dual‖ ^ 2`. -/
theorem admin_admmAugLagrangian_eq (N K : ℕ) (y : Matrix (Fin N) (Fin 1) ℂ)
    (H : Matrix (Fin N) (Fin K) ℂ) (ρ : ℝ) (x z dual : Matrix (Fin K) (Fin 1) ℂ) :
    let E := EuclideanSpace ℝ ((Fin K ⊕ Fin K) × Fin 1)
    let toE : Matrix (Fin K) (Fin 1) ℂ → E := fun M ↦ WithLp.toLp 2 (fun p ↦ M.realStack p.1 p.2)
    let f : E → EReal := fun u ↦
      (((1 / 2 : ℝ) * ‖y.realStack - H.realify *
          Matrix.of (fun a b ↦ u (a, b))‖ ^ 2 : ℝ) : EReal)
    let g : E → EReal := fun _ ↦ 0
    ADMM.admmAugLagrangian f g (ContinuousLinearMap.id ℝ E) (-ContinuousLinearMap.id ℝ E) 0
        ρ (toE x) (toE z) (ρ • toE dual) =
      ((adminAugLagrangian N K y H ρ x z dual - (ρ / 2) * ‖dual‖ ^ 2 : ℝ) : EReal) := by
  intro E toE f g
  have hnorm : ∀ M : Matrix (Fin K) (Fin 1) ℂ, ‖toE M‖ ^ 2 = ‖M‖ ^ 2 := fun M ↦ by
    rw [← Matrix.frobenius_norm_sq_realStack M, EuclideanSpace.norm_sq_eq]
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two, toE, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  have hfx : f (toE x) = (((1 / 2 : ℝ) * ‖y - H * x‖ ^ 2 : ℝ) : EReal) := by
    have hmat : Matrix.of (fun a b ↦ toE x (a, b)) = x.realStack := by
      ext a b
      rfl
    have hsub : y.realStack - H.realify * x.realStack = (y - H * x).realStack := by
      rw [Matrix.realStack_sub, Matrix.realStack_mul]
    rw [EReal.coe_eq_coe_iff]
    dsimp only [f]
    rw [hmat, hsub, Matrix.frobenius_norm_sq_realStack]
  have hsubE : ∀ A B : Matrix (Fin K) (Fin 1) ℂ, toE A - toE B = toE (A - B) := fun A B ↦ by
    simp only [toE, Matrix.realStack_sub]
    rfl
  have hpen : ‖ContinuousLinearMap.id ℝ E (toE x) +
      (-ContinuousLinearMap.id ℝ E) (toE z) - 0‖ ^ 2 = ‖z - x‖ ^ 2 := by
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg,
      hsubE x z, hnorm (x - z), norm_sub_rev]
  have hdiff_eq : ContinuousLinearMap.id ℝ E (toE x) + (-ContinuousLinearMap.id ℝ E) (toE z) - 0 =
      -toE (z - x) := by
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg, hsubE x z]
    have h0 : toE 0 = (0 : E) := by
      simp only [toE, Matrix.realStack_zero]
      rfl
    rw [← neg_sub z x, ← zero_sub (z - x), ← hsubE 0 (z - x), h0, zero_sub]
  have hinner : inner ℝ (ρ • toE dual)
      (ContinuousLinearMap.id ℝ E (toE x) + (-ContinuousLinearMap.id ℝ E) (toE z) - 0) +
      (ρ / 2) * ‖z - x‖ ^ 2 =
      (ρ / 2) * ‖z - x - dual‖ ^ 2 - (ρ / 2) * ‖dual‖ ^ 2 := by
    rw [hdiff_eq, inner_neg_right, real_inner_smul_left, real_inner_comm]
    have hid : ‖toE (z - x) - toE dual‖ ^ 2 = ‖z - x - dual‖ ^ 2 := by
      rw [hsubE (z - x) dual, hnorm]
    rw [norm_sub_sq_real, hnorm (z - x), hnorm dual] at hid
    have h2 : inner ℝ (toE (z - x)) (toE dual) =
        (‖z - x‖ ^ 2 + ‖dual‖ ^ 2 - ‖z - x - dual‖ ^ 2) / 2 := by linarith
    rw [h2]
    ring
  rw [ADMM.admmAugLagrangian_eq, hfx, hpen, hinner, adminAugLagrangian_def]
  dsimp only [g]
  rw [add_zero, ← EReal.coe_add]
  congr 1
  ring

end Papers.arxiv_2308_08917
