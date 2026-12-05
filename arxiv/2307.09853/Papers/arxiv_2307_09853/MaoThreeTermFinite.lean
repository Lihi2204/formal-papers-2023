module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import Papers.arxiv_2307_09853.MaoThreeTermPrep

/-!
# Finite Truncation of Mao's Specialized Identity `\eqref{chan1}`

Establishes the finite-`N` version `finite_mao_chan1` of `\eqref{chan1}` over `K⸨X⸩` via
second-order `T`-expansion around `b₃ = 1 + T` in `(K⸨X⸩)⸨X⸩`.

## Main declarations

* `Papers.arxiv_2307_09853.finite_mao_chan1`: finite truncation of `\eqref{chan1}` at order `N`.

## Source correspondence

`main.tex`: intermediate finite expansion for `\eqref{chan1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Second-Order `T`-Expansion and Finite-`N` Version of `\eqref{chan1}` -/

section FiniteMaoChan1

private def HasT0 {F : Type*} [Field F] (f : F⸨X⸩) (c₀ : F) : Prop :=
  0 ≤ f.orderTop ∧ f.coeff 0 = c₀

private def HasT3 {F : Type*} [Field F] (f : F⸨X⸩) (c₀ c₁ c₂ : F) : Prop :=
  0 ≤ f.orderTop ∧ f.coeff 0 = c₀ ∧ f.coeff 1 = c₁ ∧ f.coeff 2 = c₂

private lemma hasT3_to_hasT0 {F : Type*} [Field F] {f : F⸨X⸩} {c₀ c₁ c₂ : F}
    (h : HasT3 f c₀ c₁ c₂) : HasT0 f c₀ := ⟨h.1, h.2.1⟩

private lemma hasT0_ne_zero_of_ne {F : Type*} [Field F] {f : F⸨X⸩} {c₀ : F}
    (hf : HasT0 f c₀) (hc₀ : c₀ ≠ 0) : f ≠ 0 :=
  fun h ↦ hc₀ (by rw [← hf.2, h, HahnSeries.coeff_zero])

private lemma hasT0_C {F : Type*} [Field F] (c : F) : HasT0 (HahnSeries.C c) c :=
  ⟨orderTop_C_nonneg c, by simp⟩

private lemma hasT0_one {F : Type*} [Field F] : HasT0 (1 : F⸨X⸩) 1 := ⟨by simp, by simp⟩

private lemma hasT0_add {F : Type*} [Field F] {f g : F⸨X⸩} {a₀ b₀ : F}
    (hf : HasT0 f a₀) (hg : HasT0 g b₀) : HasT0 (f + g) (a₀ + b₀) :=
  ⟨(le_min hf.1 hg.1).trans min_orderTop_le_orderTop_add, by simp [hf.2, hg.2]⟩

private lemma hasT0_sub {F : Type*} [Field F] {f g : F⸨X⸩} {a₀ b₀ : F}
    (hf : HasT0 f a₀) (hg : HasT0 g b₀) : HasT0 (f - g) (a₀ - b₀) :=
  ⟨(le_min hf.1 ((orderTop_neg (x := g)).symm ▸ hg.1)).trans
    ((sub_eq_add_neg f g) ▸ min_orderTop_le_orderTop_add), by simp [hf.2, hg.2]⟩

private lemma hasT0_mul {F : Type*} [Field F] {f g : F⸨X⸩} {a₀ b₀ : F}
    (hf : HasT0 f a₀) (hg : HasT0 g b₀) : HasT0 (f * g) (a₀ * b₀) :=
  ⟨(add_nonneg hf.1 hg.1).trans orderTop_add_le_mul, by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, ← LaurentSeries.coeff_toPowerSeries (f * g) 0,
      LaurentSeries.toPowerSeries_mul hf.1 hg.1, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.coeff_toPowerSeries,
      LaurentSeries.coeff_toPowerSeries, Nat.cast_zero, hf.2, hg.2]⟩

private lemma hasT0_inv {F : Type*} [Field F] {f : F⸨X⸩} {a₀ : F}
    (hf : HasT0 f a₀) (ha₀ : a₀ ≠ 0) : HasT0 f⁻¹ a₀⁻¹ := by
  have hne := hasT0_ne_zero_of_ne hf ha₀
  have hord0 : f.orderTop = 0 :=
    le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero (hf.2 ▸ ha₀)) hf.1
  have hinv_ord : (f⁻¹).orderTop = 0 := by
    simpa [HahnSeries.orderTop_mul, hord0] using congrArg HahnSeries.orderTop (mul_inv_cancel₀ hne)
  have hmul0 := congrArg (fun x : F⸨X⸩ ↦ x.coeff 0) (mul_inv_cancel₀ hne)
  rw [(hasT0_mul hf ⟨hinv_ord.ge, rfl⟩).2, show (1 : F⸨X⸩).coeff 0 = 1 from by simp] at hmul0
  exact ⟨hinv_ord.ge, eq_inv_of_mul_eq_one_right hmul0⟩

private lemma hasT0_div {F : Type*} [Field F] {f g : F⸨X⸩} {a₀ b₀ : F}
    (hf : HasT0 f a₀) (hg : HasT0 g b₀) (hb₀ : b₀ ≠ 0) : HasT0 (f / g) (a₀ / b₀) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact hasT0_mul hf (hasT0_inv hg hb₀)

private lemma hasT0_pow {F : Type*} [Field F] {f : F⸨X⸩} {a₀ : F}
    (hf : HasT0 f a₀) (n : ℕ) : HasT0 (f ^ n) (a₀ ^ n) := by
  induction n with
  | zero => simp [hasT0_one]
  | succ _ ih => simpa only [pow_succ] using hasT0_mul ih hf

private lemma hasT0_zpow {F : Type*} [Field F] {f : F⸨X⸩} {a₀ : F}
    (hf : HasT0 f a₀) (ha₀ : a₀ ≠ 0) (n : ℤ) : HasT0 (f ^ n) (a₀ ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using hasT0_pow hf k
  · simpa only [zpow_neg, zpow_natCast] using hasT0_inv (hasT0_pow hf k) (pow_ne_zero k ha₀)

private lemma hasT0_qPochhammer {F : Type*} [Field F] {c q : F⸨X⸩} {c₀ q₀ : F}
    (hc : HasT0 c c₀) (hq : HasT0 q q₀) (M : ℕ) :
    HasT0 (TauCeti.qPochhammer c q M) (TauCeti.qPochhammer c₀ q₀ M) := by
  induction M with
  | zero => simp [hasT0_one]
  | succ k ih =>
    simpa only [TauCeti.qPochhammer_succ] using
      hasT0_mul ih (hasT0_sub hasT0_one (hasT0_mul hc (hasT0_pow hq k)))

private lemma hasT0_threePoleDenFactor {F : Type*} [Field F] {a b c q : (F⸨X⸩)ˣ}
    {a₀ b₀ c₀ q₀ : Fˣ} (ha : HasT0 (a : F⸨X⸩) (a₀ : F)) (hb : HasT0 (b : F⸨X⸩) (b₀ : F))
    (hc : HasT0 (c : F⸨X⸩) (c₀ : F)) (hq : HasT0 (q : F⸨X⸩) (q₀ : F)) (N : ℕ) (n : ℤ) :
    HasT0 (threePoleDenFactor a b c q N n) (threePoleDenFactor a₀ b₀ c₀ q₀ N n) := by
  have hi : ∀ {u : (F⸨X⸩)ˣ} {u₀ : Fˣ}, HasT0 (u : F⸨X⸩) (u₀ : F) →
      HasT0 (↑u⁻¹ : F⸨X⸩) (↑u₀⁻¹ : F) :=
    fun hu ↦ by simpa only [Units.val_inv_eq_inv_val] using hasT0_inv hu (Units.ne_zero _)
  rw [threePoleDenFactor_def, threePoleDenFactor_def]
  exact hasT0_mul (hasT0_mul (hasT0_mul (hasT0_qPochhammer hq hq _) (hasT0_qPochhammer hq hq _))
      (hasT0_mul (hasT0_qPochhammer (hasT0_mul hb (hi ha)) hq _)
        (hasT0_qPochhammer (hasT0_mul (hasT0_mul hq ha) (hi hb)) hq _)))
    (hasT0_mul (hasT0_qPochhammer (hasT0_mul hc (hi ha)) hq _)
      (hasT0_qPochhammer (hasT0_mul (hasT0_mul hq ha) (hi hc)) hq _))

private lemma hasT3_C {F : Type*} [Field F] (c : F) : HasT3 (HahnSeries.C c) c 0 0 :=
  ⟨orderTop_C_nonneg c, by simp, by simp [HahnSeries.C_apply], by simp [HahnSeries.C_apply]⟩

private lemma hasT3_one {F : Type*} [Field F] : HasT3 (1 : F⸨X⸩) 1 0 0 :=
  ⟨by simp, by simp, by simp, by simp⟩

private lemma hasT3_T {F : Type*} [Field F] : HasT3 (HahnSeries.single (1 : ℤ) (1 : F)) 0 1 0 :=
  ⟨by simp, by simp, by simp, by simp⟩

private lemma hasT3_add {F : Type*} [Field F] {f g : F⸨X⸩} {a₀ a₁ a₂ b₀ b₁ b₂ : F}
    (hf : HasT3 f a₀ a₁ a₂) (hg : HasT3 g b₀ b₁ b₂) :
    HasT3 (f + g) (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) :=
  ⟨(hasT0_add (hasT3_to_hasT0 hf) (hasT3_to_hasT0 hg)).1,
    by simp [hf.2.1, hg.2.1], by simp [hf.2.2.1, hg.2.2.1], by simp [hf.2.2.2, hg.2.2.2]⟩

private lemma hasT3_sub {F : Type*} [Field F] {f g : F⸨X⸩} {a₀ a₁ a₂ b₀ b₁ b₂ : F}
    (hf : HasT3 f a₀ a₁ a₂) (hg : HasT3 g b₀ b₁ b₂) :
    HasT3 (f - g) (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) :=
  ⟨(hasT0_sub (hasT3_to_hasT0 hf) (hasT3_to_hasT0 hg)).1,
    by simp [hf.2.1, hg.2.1], by simp [hf.2.2.1, hg.2.2.1], by simp [hf.2.2.2, hg.2.2.2]⟩

private lemma hasT3_mul {F : Type*} [Field F] {f g : F⸨X⸩} {a₀ a₁ a₂ b₀ b₁ b₂ : F}
    (hf : HasT3 f a₀ a₁ a₂) (hg : HasT3 g b₀ b₁ b₂) :
    HasT3 (f * g) (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) := by
  refine ⟨(hasT0_mul (hasT3_to_hasT0 hf) (hasT3_to_hasT0 hg)).1,
    (hasT0_mul (hasT3_to_hasT0 hf) (hasT3_to_hasT0 hg)).2, ?_, ?_⟩
  · change (f * g).coeff ((1 : ℕ) : ℤ) = a₀ * b₁ + a₁ * b₀
    rw [← LaurentSeries.coeff_toPowerSeries (f * g) 1, LaurentSeries.toPowerSeries_mul hf.1 hg.1,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp [LaurentSeries.coeff_toPowerSeries, hf.2.1, hf.2.2.1, hg.2.1, hg.2.2.1]
  · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← LaurentSeries.coeff_toPowerSeries (f * g) 2,
      LaurentSeries.toPowerSeries_mul hf.1 hg.1, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [LaurentSeries.coeff_toPowerSeries, Nat.cast_zero, zero_add, Nat.cast_one]
    rw [show ((1 + 1 : ℕ) : ℤ) = 2 by rfl, hf.2.1, hf.2.2.1, hf.2.2.2, hg.2.1, hg.2.2.1, hg.2.2.2]
    ring

private lemma hasT3_inv {F : Type*} [Field F] {f : F⸨X⸩} {a₀ a₁ a₂ : F}
    (hf : HasT3 f a₀ a₁ a₂) (ha₀ : a₀ ≠ 0) :
    HasT3 f⁻¹ a₀⁻¹ (-a₁ / a₀ ^ 2) ((a₁ ^ 2 - a₀ * a₂) / a₀ ^ 3) := by
  have hi0 := hasT0_inv (hasT3_to_hasT0 hf) ha₀
  have h1 := hasT3_mul hf ⟨hi0.1, hi0.2, rfl, rfl⟩
  have hmul := mul_inv_cancel₀ (hasT0_ne_zero_of_ne (hasT3_to_hasT0 hf) ha₀)
  have hc1 := congrArg (fun x : F⸨X⸩ ↦ x.coeff 1) hmul
  have hc2 := congrArg (fun x : F⸨X⸩ ↦ x.coeff 2) hmul
  rw [h1.2.2.1, show (1 : F⸨X⸩).coeff 1 = 0 from by simp] at hc1
  rw [h1.2.2.2, show (1 : F⸨X⸩).coeff 2 = 0 from by simp] at hc2
  have hb1 : (f⁻¹).coeff 1 = -a₁ / a₀ ^ 2 := by field_simp [ha₀] at hc1 ⊢; linear_combination hc1
  have hb2 : (f⁻¹).coeff 2 = (a₁ ^ 2 - a₀ * a₂) / a₀ ^ 3 := by
    rw [hb1] at hc2; field_simp [ha₀] at hc2 ⊢; linear_combination hc2
  exact ⟨hi0.1, hi0.2, hb1, hb2⟩

private lemma hasT3_sum {F ι : Type*} [Field F] (s : Finset ι) (f : ι → F⸨X⸩) (a₀ a₁ a₂ : ι → F)
    (hf : ∀ i ∈ s, HasT3 (f i) (a₀ i) (a₁ i) (a₂ i)) :
    HasT3 (∑ i ∈ s, f i) (∑ i ∈ s, a₀ i) (∑ i ∈ s, a₁ i) (∑ i ∈ s, a₂ i) := by
  classical induction s using Finset.cons_induction with
  | empty => simp [HasT3]
  | cons x t _ ih =>
    simpa only [Finset.sum_cons] using
      hasT3_add (hf x (Finset.mem_cons_self x t)) (ih fun y hy ↦ hf y (Finset.mem_cons_of_mem hy))

private lemma hasT3_prod_one {F ι : Type*} [Field F] (h2 : (2 : F) ≠ 0) (s : Finset ι)
    (f : ι → F⸨X⸩) (α β : ι → F) (hf : ∀ i ∈ s, HasT3 (f i) 1 (α i) (β i)) :
    HasT3 (∏ i ∈ s, f i) 1 (∑ i ∈ s, α i)
      (((∑ i ∈ s, α i) ^ 2 + ∑ i ∈ s, (2 * β i - α i ^ 2)) / 2) := by
  classical induction s using Finset.cons_induction with
  | empty => simp [hasT3_one]
  | cons x t _ ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    convert hasT3_mul (hf x (Finset.mem_cons_self x t))
      (ih fun y hy ↦ hf y (Finset.mem_cons_of_mem hy)) using 1 <;>
      [ring; ring; (field_simp [h2]; ring)]

private lemma hasT3_prod_zero {F ι : Type*} [Field F] (s : Finset ι) (f : ι → F⸨X⸩) (β : ι → F)
    (hf : ∀ i ∈ s, HasT3 (f i) 1 0 (β i)) : HasT3 (∏ i ∈ s, f i) 1 0 (∑ i ∈ s, β i) := by
  classical induction s using Finset.cons_induction with
  | empty => simp [hasT3_one]
  | cons x t _ ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    simpa only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, add_comm] using
      hasT3_mul (hf x (Finset.mem_cons_self x t)) (ih fun y hy ↦ hf y (Finset.mem_cons_of_mem hy))

private lemma hasT3_T_sq {F : Type*} [Field F] :
    HasT3 (HahnSeries.single (1 : ℤ) (1 : F) ^ 2) 0 0 1 := by
  rw [sq]; convert hasT3_mul (hasT3_T (F := F)) hasT3_T using 1 <;> ring

private lemma hasT3_one_mul {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {f g : F⸨X⸩}
    {a₁ a₂ b₁ b₂ : F} (hf : HasT3 f 1 a₁ ((a₁ ^ 2 + b₁) / 2))
    (hg : HasT3 g 1 a₂ ((a₂ ^ 2 + b₂) / 2)) :
    HasT3 (f * g) 1 (a₁ + a₂) (((a₁ + a₂) ^ 2 + (b₁ + b₂)) / 2) :=
  have hm := hasT3_mul hf hg
  ⟨hm.1, by rw [hm.2.1, one_mul], by rw [hm.2.2.1]; ring, by rw [hm.2.2.2]; field_simp [h2]; ring⟩

private lemma hasT3_one_add_T {F : Type*} [Field F] :
    HasT3 (1 + HahnSeries.single (1 : ℤ) (1 : F)) 1 1 0 := by
  simpa only [zero_add, add_zero] using hasT3_add (hasT3_one (F := F)) hasT3_T

private lemma hasT3_one_add_T_inv {F : Type*} [Field F] :
    HasT3 ((1 + HahnSeries.single (1 : ℤ) (1 : F))⁻¹) 1 (-1) 1 := by
  simpa using hasT3_inv (hasT3_one_add_T (F := F)) one_ne_zero

private lemma finite_chan1_P_one_add_T {F : Type*} [Field F] (q : F) (N : ℕ)
    (hq : ∀ k : ℕ, 1 ≤ k → q ^ k ≠ 1) :
    let embS : F →+* F⸨X⸩ := HahnSeries.C; let T : F⸨X⸩ := HahnSeries.single (1 : ℤ) 1
    let Q₁ := ∏ k ∈ Finset.range N,
      (1 - T ^ 2 * (1 + T)⁻¹ * embS (q ^ (k + 1) / (1 - q ^ (k + 1)) ^ 2))
    TauCeti.qPochhammer (1 + T) (embS q) (N + 1) *
        TauCeti.qPochhammer (embS q * (1 + T)⁻¹) (embS q) N =
      (-T) * embS (TauCeti.qPochhammer q q N ^ 2) * Q₁ ∧ HasT3 Q₁ 1 0 (-maoHFin q N) := by
  intro embS T Q₁
  have h1T : (1 + T : F⸨X⸩) ≠ 0 :=
    hasT0_ne_zero_of_ne (hasT3_to_hasT0 hasT3_one_add_T) one_ne_zero
  have hfac : ∀ k ∈ Finset.range N,
      (1 - (1 + T) * embS (q ^ (k + 1))) * (1 - embS (q ^ (k + 1)) * (1 + T)⁻¹) =
      embS ((1 - q ^ (k + 1)) ^ 2) *
        (1 - T ^ 2 * (1 + T)⁻¹ * embS (q ^ (k + 1) / (1 - q ^ (k + 1)) ^ 2)) := fun k _ ↦ by
    have h1u : 1 - q ^ (k + 1) ≠ 0 := sub_ne_zero.mpr (hq (k + 1) (by omega)).symm
    have hemb : embS ((1 - q ^ (k + 1)) ^ 2) * embS (q ^ (k + 1) / (1 - q ^ (k + 1)) ^ 2) =
        embS (q ^ (k + 1)) := by rw [← map_mul, mul_div_cancel₀ _ (pow_ne_zero 2 h1u)]
    simp only [map_pow, map_sub, map_one] at hemb ⊢
    rw [mul_sub ((1 - embS q ^ (k + 1)) ^ 2), mul_one, mul_comm (T ^ 2 * (1 + T)⁻¹),
      ← mul_assoc ((1 - embS q ^ (k + 1)) ^ 2), hemb]; field_simp [h1T]; ring
  refine ⟨?_, ?_⟩
  · rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
      show 1 - (1 + T) = -T by ring, mul_assoc (-T), ← Finset.prod_mul_distrib]
    have hp : ∏ k ∈ Finset.range N,
          ((1 - (1 + T) * embS q * embS q ^ k) * (1 - embS q * (1 + T)⁻¹ * embS q ^ k)) =
        ∏ k ∈ Finset.range N, (embS ((1 - q ^ (k + 1)) ^ 2) *
          (1 - T ^ 2 * (1 + T)⁻¹ * embS (q ^ (k + 1) / (1 - q ^ (k + 1)) ^ 2))) :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [mul_assoc (1 + T), mul_right_comm (embS q) (1 + T)⁻¹, ← map_pow embS,
          ← map_mul embS, ← pow_succ', hfac k hk]
    rw [hp, Finset.prod_mul_distrib, ← mul_assoc (-T), TauCeti.qPochhammer_def, map_pow,
      map_prod, ← Finset.prod_pow]
    congr 2; exact Finset.prod_congr rfl fun k _ ↦ by
      rw [← pow_succ' q k, map_pow, map_sub, map_one]
  · have hQ := hasT3_prod_zero (Finset.range N)
      (fun k ↦ 1 - T ^ 2 * (1 + T)⁻¹ * embS (q ^ (k + 1) / (1 - q ^ (k + 1)) ^ 2))
      (fun k ↦ -(q ^ (k + 1) / (1 - q ^ (k + 1)) ^ 2)) fun k _ ↦ by
        convert hasT3_sub hasT3_one (hasT3_mul (hasT3_mul hasT3_T_sq hasT3_one_add_T_inv)
          (hasT3_C (q ^ (k + 1) / (1 - q ^ (k + 1)) ^ 2))) using 1 <;> ring
    rw [Finset.sum_neg_distrib, ← maoHFin_def] at hQ; exact hQ

private lemma finite_chan1_T_xlam_one_add_T {F : Type*} [Field F] (q : F) (N : ℕ)
    (hq : ∀ k : ℕ, 1 ≤ k → q ^ k ≠ 1) :
    HasT3 (-HahnSeries.single (1 : ℤ) (1 : F) * xlamFin (1 + HahnSeries.single (1 : ℤ) 1)
      (HahnSeries.C q) N) 1 1 (-2 * maoHFin q N) := by
  let embS : F →+* F⸨X⸩ := HahnSeries.C; let T : F⸨X⸩ := HahnSeries.single (1 : ℤ) 1
  have h1T : (1 + T : F⸨X⸩) ≠ 0 :=
    hasT0_ne_zero_of_ne (hasT3_to_hasT0 hasT3_one_add_T) one_ne_zero
  have hT0 : T ≠ 0 := fun h ↦ one_ne_zero (α := F)
    (by simpa [T] using congrArg (fun f : F⸨X⸩ ↦ f.coeff 1) h)
  have h1Tu_fn : ∀ u : F, 1 - u ≠ 0 → HasT0 (1 - (1 + T) * embS u) (1 - u) := fun u _ ↦ by
    simpa only [one_mul] using
      hasT0_sub hasT0_one (hasT0_mul (hasT3_to_hasT0 hasT3_one_add_T) (hasT0_C u))
  have hxl : -T * xlamFin (1 + T) (embS q) N = (1 + T) + ∑ k ∈ Finset.range N,
      T ^ 2 * (-embS (q ^ (k + 1)) * (2 + T) /
        ((1 - (1 + T) * embS (q ^ (k + 1))) * (1 + T - embS (q ^ (k + 1))))) := by
    rw [xlamFin_def, Finset.sum_range_succ', pow_zero, mul_one, show 1 - (1 + T) = -T by ring,
      add_sub_right_comm, add_comm _ ((1 + T) / (-T)), ← Finset.sum_sub_distrib, mul_add,
      show -T * ((1 + T) / (-T)) = 1 + T by field_simp [hT0], Finset.mul_sum]
    refine congrArg ((1 + T) + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    set V : F⸨X⸩ := embS (q ^ (k + 1))
    have h1u : 1 - q ^ (k + 1) ≠ 0 := sub_ne_zero.mpr (hq (k + 1) (by omega)).symm
    have h1Tu : 1 - (1 + T) * V ≠ 0 := hasT0_ne_zero_of_ne (h1Tu_fn _ h1u) h1u
    have h1TV : 1 + T - V ≠ 0 :=
      hasT0_ne_zero_of_ne (hasT0_sub (hasT3_to_hasT0 hasT3_one_add_T) (hasT0_C _)) h1u
    simp only [← map_pow embS]
    change -T * ((1 + T) * V / (1 - (1 + T) * V) - V / (1 + T) / (1 - V / (1 + T))) =
      T ^ 2 * (-V * (2 + T) / ((1 - (1 + T) * V) * (1 + T - V)))
    rw [div_div, mul_sub (1 + T), mul_one, mul_div_cancel₀ _ h1T]; clear_value V
    field_simp [h1Tu, h1TV]; ring
  have h2T : HasT0 (2 + T : F⸨X⸩) (2 : F) :=
    ⟨(hasT0_add (hasT0_C (2 : F)) (hasT3_to_hasT0 hasT3_T)).1,
      by rw [← map_ofNat embS 2]; simp [embS, T]⟩
  have hsum := hasT3_sum (Finset.range N) (fun k ↦ T ^ 2 * (-embS (q ^ (k + 1)) * (2 + T) /
      ((1 - (1 + T) * embS (q ^ (k + 1))) * (1 + T - embS (q ^ (k + 1))))))
    (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ -2 * (q ^ (k + 1) / (1 - q ^ (k + 1)) ^ 2)) fun k _ ↦ by
      set u := q ^ (k + 1); have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (hq (k + 1) (by omega)).symm
      have h0 : HasT0 (-embS u * (2 + T) / ((1 - (1 + T) * embS u) * (1 + T - embS u)))
          (-2 * (u / (1 - u) ^ 2)) := by
        convert hasT0_div (hasT0_mul ⟨by rw [orderTop_neg]; exact (hasT0_C u).1,
          by change (-HahnSeries.C u).coeff 0 = -u; simp⟩ h2T) (hasT0_mul (h1Tu_fn u h1u)
          (hasT0_sub (hasT3_to_hasT0 hasT3_one_add_T) (hasT0_C u))) (mul_ne_zero h1u h1u) using 1
        field_simp [h1u]
      simpa only [zero_mul, zero_add, add_zero, one_mul, mul_assoc, neg_mul] using
        hasT3_mul hasT3_T_sq ⟨h0.1, h0.2, rfl, rfl⟩
  rw [hxl]
  simpa only [Finset.sum_const_zero, add_zero, zero_add, maoHFin_def, Finset.mul_sum] using
    hasT3_add hasT3_one_add_T hsum

private lemma finite_chan1_P_div_one_add_T {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {x q : F} (hx0 : x ≠ 0) (hq0 : q ≠ 0) (hx : ∀ n : ℤ, x ≠ q ^ n) (N : ℕ) :
    let embS : F →+* F⸨X⸩ := HahnSeries.C; let T : F⸨X⸩ := HahnSeries.single (1 : ℤ) 1
    let σ₁ := xlamFin x q N
    HasT3 (embS (maoPFin x q N) / (TauCeti.qPochhammer (embS x * (1 + T)⁻¹) (embS q) (N + 1) *
        TauCeti.qPochhammer (embS q * (1 + T) * embS x⁻¹) (embS q) N))
      1 (-σ₁) (((-σ₁) ^ 2 + maoS2SingleFin x q N) / 2) := by
  intro embS T σ₁
  have h1T : (1 + T : F⸨X⸩) ≠ 0 :=
    hasT0_ne_zero_of_ne (hasT3_to_hasT0 hasT3_one_add_T) one_ne_zero
  have h1u_fn : ∀ k : ℕ, 1 - x * q ^ k ≠ 0 := fun k ↦
    sub_ne_zero.mpr (by simpa [zpow_natCast] using (mul_zpow_ne_one_of_ne_zpow hx k).symm)
  have h1v : ∀ k : ℕ, 1 - q ^ (k + 1) / x ≠ 0 := fun k ↦ sub_ne_zero.mpr fun h ↦
    mul_zpow_ne_one_of_ne_zpow hx (-((k + 1 : ℕ) : ℤ)) (by
      rw [zpow_neg, zpow_natCast, ← (div_eq_one_iff_eq hx0).mp h.symm,
        mul_inv_cancel₀ (pow_ne_zero _ hq0)])
  have hsplit : embS (maoPFin x q N) / (TauCeti.qPochhammer (embS x * (1 + T)⁻¹) (embS q) (N + 1) *
        TauCeti.qPochhammer (embS q * (1 + T) * embS x⁻¹) (embS q) N) =
      (∏ k ∈ Finset.range (N + 1), (embS (1 - x * q ^ k) / (1 - embS (x * q ^ k) * (1 + T)⁻¹))) *
        (∏ k ∈ Finset.range N, (embS (1 - q ^ (k + 1) / x) /
          (1 - embS (q ^ (k + 1) / x) * (1 + T)))) := by
    rw [maoPFin_def, map_mul, map_qPochhammer embS, map_qPochhammer embS, TauCeti.qPochhammer_def,
      TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
      mul_div_mul_comm, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    congr 1 <;> refine Finset.prod_congr rfl fun k _ ↦ ?_
    · rw [map_sub, map_one, map_mul, map_pow, ← map_pow embS, mul_right_comm (embS x), ← map_mul]
    · rw [map_sub, map_one, ← map_pow embS q, mul_right_comm (embS q) (1 + T),
        mul_right_comm (embS q * embS x⁻¹) (1 + T)]
      simp only [← map_mul embS]
      rw [show q / x * q ^ k = q ^ (k + 1) / x by rw [pow_succ', div_eq_mul_inv]; ring,
        show q * x⁻¹ * q ^ k = q ^ (k + 1) / x by rw [pow_succ', div_eq_mul_inv]; ring]
  have hp1 : HasT3 (∏ k ∈ Finset.range (N + 1),
        (embS (1 - x * q ^ k) / (1 - embS (x * q ^ k) * (1 + T)⁻¹)))
      1 (-(∑ k ∈ Finset.range (N + 1), x * q ^ k / (1 - x * q ^ k)))
      (((-(∑ k ∈ Finset.range (N + 1), x * q ^ k / (1 - x * q ^ k))) ^ 2 +
        ∑ k ∈ Finset.range (N + 1),
          (2 * x * q ^ k - x ^ 2 * q ^ (2 * k)) / (1 - x * q ^ k) ^ 2) / 2) := by
    have hp := hasT3_prod_one h2 (Finset.range (N + 1))
      (fun k ↦ embS (1 - x * q ^ k) / (1 - embS (x * q ^ k) * (1 + T)⁻¹))
      (fun k ↦ -(x * q ^ k / (1 - x * q ^ k)))
      (fun k ↦ x * q ^ k / (1 - x * q ^ k) ^ 2) fun k _ ↦ by
        set u := x * q ^ k; have h1u : 1 - u ≠ 0 := h1u_fn k
        have hden : 1 - embS u * (1 + T)⁻¹ ≠ 0 := hasT0_ne_zero_of_ne (hasT0_sub hasT0_one
          (hasT0_mul (hasT0_C u) (hasT3_to_hasT0 hasT3_one_add_T_inv)))
          (by simpa only [mul_one] using h1u)
        have hden2 : 1 + T * embS (1 - u)⁻¹ ≠ 0 := hasT0_ne_zero_of_ne
          (hasT0_add hasT0_one (hasT0_mul (hasT3_to_hasT0 hasT3_T) (hasT0_C _))) (by simp)
        have heq : embS (1 - u) / (1 - embS u * (1 + T)⁻¹) =
            (1 + T) * (1 + T * embS (1 - u)⁻¹)⁻¹ := by
          rw [div_eq_iff hden, mul_right_comm, eq_mul_inv_iff_mul_eq₀ hden2, mul_add, mul_one,
            mul_left_comm (embS _) T, ← map_mul, mul_inv_cancel₀ h1u, map_one, mul_one, map_sub,
            map_one]; field_simp [h1T]; ring
        have hf2 : HasT3 (1 + T * embS (1 - u)⁻¹) 1 (1 - u)⁻¹ 0 := by
          simpa only [zero_mul, mul_zero, one_mul, add_zero, zero_add] using
            hasT3_add hasT3_one (hasT3_mul hasT3_T (hasT3_C (1 - u)⁻¹))
        rw [heq]; convert hasT3_mul hasT3_one_add_T (hasT3_inv hf2 one_ne_zero) using 1 <;>
          [ring; (field_simp [h1u]; ring); (field_simp [h1u]; ring)]
    convert hp using 1; · rw [Finset.sum_neg_distrib]
    · congr 2; · rw [Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show q ^ (2 * k) = (q ^ k) ^ 2 by rw [← pow_mul, mul_comm]]; field_simp [h1u_fn k]
  have hp2 : HasT3 (∏ k ∈ Finset.range N,
        (embS (1 - q ^ (k + 1) / x) / (1 - embS (q ^ (k + 1) / x) * (1 + T))))
      1 (∑ k ∈ Finset.range N, q ^ (k + 1) / x / (1 - q ^ (k + 1) / x))
      (((∑ k ∈ Finset.range N, q ^ (k + 1) / x / (1 - q ^ (k + 1) / x)) ^ 2 +
        ∑ k ∈ Finset.range N, q ^ (2 * k + 2) / x ^ 2 / (1 - q ^ (k + 1) / x) ^ 2) / 2) := by
    have hp := hasT3_prod_one h2 (Finset.range N)
      (fun k ↦ embS (1 - q ^ (k + 1) / x) / (1 - embS (q ^ (k + 1) / x) * (1 + T)))
      (fun k ↦ q ^ (k + 1) / x / (1 - q ^ (k + 1) / x))
      (fun k ↦ (q ^ (k + 1) / x / (1 - q ^ (k + 1) / x)) ^ 2) fun k _ ↦ by
        set v := q ^ (k + 1) / x
        have hprod : embS (1 - v) * (1 - T * embS (v / (1 - v))) = 1 - embS v * (1 + T) := by
          rw [mul_sub, mul_one, ← mul_assoc, mul_comm (embS _) T, mul_assoc T, ← map_mul,
            mul_div_cancel₀ _ (h1v k), map_sub, map_one]; ring
        have heq : embS (1 - v) / (1 - embS v * (1 + T)) = (1 - T * embS (v / (1 - v)))⁻¹ := by
          rw [← hprod, div_eq_mul_inv, mul_inv,
            mul_inv_cancel_left₀ (hasT0_ne_zero_of_ne (hasT0_C _) (h1v k))]
        have hf2 : HasT3 (1 - T * embS (v / (1 - v))) 1 (-(v / (1 - v))) 0 := by
          simpa only [zero_mul, mul_zero, one_mul, add_zero, zero_add, neg_sub, sub_zero,
            zero_sub] using hasT3_sub hasT3_one (hasT3_mul hasT3_T (hasT3_C (v / (1 - v))))
        rw [heq]; convert hasT3_inv hf2 one_ne_zero using 1 <;> ring
    convert hp using 1; congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; field_simp [hx0, h1v k]; ring
  rw [hsplit]; convert hasT3_one_mul h2 hp1 hp2 using 1
  · dsimp only [σ₁]; rw [xlamFin_def]; ring
  · dsimp only [σ₁]; rw [xlamFin_def, maoS2SingleFin_def]; ring

private lemma finite_mao_chan1_rhs_term {F : Type*} [Field F] {q : F} (hq0 : q ≠ 0)
    {x y z q_s : (F⸨X⸩)ˣ} {ux uy uz : Fˣ}
    (hx : HasT0 (x : F⸨X⸩) (ux : F)) (hy : HasT0 (y : F⸨X⸩) (uy : F))
    (hz : HasT0 (z : F⸨X⸩) (uz : F)) (hq_s : (q_s : F⸨X⸩) = HahnSeries.C q)
    (N : ℕ) (n : ℤ) (h1x : 1 - (ux : F) * q ^ n ≠ 0)
    (hden : threePoleDenFactor ux uy uz (Units.mk0 q hq0) N n ≠ 0) :
    (HahnSeries.single (1 : ℤ) (1 : F) ^ 2 *
        (maoTermVal (x : F⸨X⸩) (y : F⸨X⸩) (z : F⸨X⸩) (q_s : F⸨X⸩) n /
          threePoleDenFactor x y z q_s N n)).coeff 2 =
      maoTermVal (ux : F) (uy : F) (uz : F) q n *
        Ring.inverse (threePoleDenFactor ux uy uz (Units.mk0 q hq0) N n) := by
  have hq0_T : HasT0 (q_s : F⸨X⸩) ((Units.mk0 q hq0 : Fˣ) : F) :=
    hq_s ▸ (Units.val_mk0 hq0).symm ▸ hasT0_C q
  have hq_zpow : ∀ m : ℤ, HasT0 ((q_s : F⸨X⸩) ^ m) (q ^ m) :=
    fun m ↦ by rw [hq_s, ← map_zpow₀]; exact hasT0_C (q ^ m)
  have hneg1 : HasT0 ((-1 : F⸨X⸩) ^ n) ((-1 : F) ^ n) := by
    simpa only [map_neg, map_one] using
      hasT0_zpow (hasT0_C (-1 : F)) (neg_ne_zero.mpr one_ne_zero) n
  have hrat_base : HasT0 ((x : F⸨X⸩) ^ 2 * (q_s : F⸨X⸩) / ((y : F⸨X⸩) * (z : F⸨X⸩)))
      ((ux : F) ^ 2 * q / ((uy : F) * (uz : F))) := by
    simpa only [Units.val_mk0] using hasT0_div
      (hasT0_mul (hasT0_pow hx 2) hq0_T) (hasT0_mul hy hz) (mul_ne_zero uy.ne_zero uz.ne_zero)
  have ht := hasT0_mul (hasT0_div (hasT0_mul (hasT0_mul (hasT0_mul hneg1 hx)
      (hq_zpow (3 * n * (n + 1) / 2))) (hasT0_zpow hrat_base (div_ne_zero
      (mul_ne_zero (pow_ne_zero 2 ux.ne_zero) hq0) (mul_ne_zero uy.ne_zero uz.ne_zero)) n))
    (hasT0_pow (hasT0_sub hasT0_one (hasT0_mul hx (hq_zpow n))) 2) (pow_ne_zero 2 h1x))
    (hasT0_inv (hasT0_threePoleDenFactor hx hy hz hq0_T N n) hden)
  rw [Ring.inverse_eq_inv, div_eq_mul_inv (maoTermVal (x : F⸨X⸩) _ _ _ n)]
  simpa only [maoTermVal_def, zero_mul, mul_zero, one_mul, add_zero, zero_add]
    using (hasT3_mul hasT3_T_sq ⟨ht.1, ht.2, rfl, rfl⟩).2.2.2

private lemma finite_mao_chan1_aux {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {b₁ b₂ q : F}
    (hq0 : q ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hbq₁ : ∀ n : ℤ, b₁ ≠ q ^ n) (hbq₂ : ∀ n : ℤ, b₂ ≠ q ^ n)
    (h₁₂ : ∀ n : ℤ, b₂ / b₁ ≠ q ^ n) (hqqF : ∀ k : ℕ, 1 ≤ k → q ^ k ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    let J_N := TauCeti.qPochhammer q q N; let S₁_N := xlamFin b₁ q N + xlamFin b₂ q N
    let ub₁ := Units.mk0 b₁ hb₁; let ub₂ := Units.mk0 b₂ hb₂; let uq := Units.mk0 q hq0
    ((-2 : F) * maoHFin q N + S₁_N * (2 - S₁_N) - maoS2Fin b₁ b₂ q N) /
        (2 * maoPFin b₁ q N * maoPFin b₂ q N * J_N ^ 2) =
      (∑ n ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        ((-1 : F) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - q ^ n) ^ 2 * (q / (b₁ * b₂)) ^ n) *
          Ring.inverse (threePoleDenFactor 1 ub₁ ub₂ uq N n)) +
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        maoTermVal b₁ b₂ 1 q n * Ring.inverse (threePoleDenFactor ub₁ ub₂ 1 uq N n)) +
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        maoTermVal b₂ b₁ 1 q n * Ring.inverse (threePoleDenFactor ub₂ 1 ub₁ uq N n)) := by
  intro J_N S₁_N ub₁ ub₂ uq
  let embS : F →+* F⸨X⸩ := HahnSeries.C; let T : F⸨X⸩ := HahnSeries.single (1 : ℤ) 1
  have hC_ne : ∀ {x : F}, x ≠ 0 → embS x ≠ 0 := fun hx ↦ hasT0_ne_zero_of_ne (hasT0_C _) hx
  have hT1_ne : 1 + T ≠ 0 := hasT0_ne_zero_of_ne (hasT3_to_hasT0 hasT3_one_add_T) one_ne_zero
  have hT0 : T ≠ 0 := fun h ↦ one_ne_zero (α := F)
    (by simpa [T] using congrArg (fun f : F⸨X⸩ ↦ f.coeff 1) h)
  let a := Units.mk0 (embS b₁) (hC_ne hb₁); let b := Units.mk0 (embS b₂) (hC_ne hb₂)
  let c := Units.mk0 (1 + T) hT1_ne; let q_s := Units.mk0 (embS q) (hC_ne hq0)
  have hq_zpow : ∀ m : ℤ, (((q_s ^ m : (F⸨X⸩)ˣ) : F⸨X⸩)) = embS (q ^ m) :=
    fun m ↦ by rw [Units.val_zpow_eq_zpow_val]; exact (map_zpow₀ embS q m).symm
  have hC_ne1 : ∀ {x : F}, x ≠ 1 → embS x ≠ 1 :=
    fun hx h1 ↦ hx (by simpa [embS] using congrArg (fun f : F⸨X⸩ ↦ f.coeff 0) h1)
  have h1T_mul_ne1 : ∀ {x : F}, x ≠ 0 → (1 + T) * embS x ≠ 1 := fun {x} hx h1 ↦ by
    have ht : ((1 + T) * embS x).coeff 1 = x := by
      simpa only [one_mul, zero_mul, add_zero, zero_add] using
        (hasT3_mul hasT3_one_add_T (hasT3_C x)).2.2.1
    exact hx (ht ▸ (congrArg (fun f : F⸨X⸩ ↦ f.coeff 1) h1).trans (by simp))
  have h1T_rat : ∀ {x : (F⸨X⸩)ˣ} {u : F}, u ≠ 0 → (x : F⸨X⸩) = embS u →
      ∀ k : ℤ, ((c / x : (F⸨X⸩)ˣ) : F⸨X⸩) * (((q_s ^ k : (F⸨X⸩)ˣ) : F⸨X⸩)) ≠ 1 := fun hu hx k ↦ by
    rw [Units.val_div_eq_div_val, hx, hq_zpow, div_mul_eq_mul_div, mul_div_assoc, ← map_div₀]
    exact h1T_mul_ne1 (div_ne_zero (zpow_ne_zero k hq0) hu)
  have hmap_ne1 : ∀ {u : F}, (∀ n : ℤ, u ≠ q ^ n) →
      ∀ m : ℤ, embS u * (((q_s ^ m : (F⸨X⸩)ˣ) : F⸨X⸩)) ≠ 1 := fun hu m ↦ by
    rw [hq_zpow, ← map_mul]; exact hC_ne1 (mul_zpow_ne_one_of_ne_zpow hu m)
  have hchan0 := finite_mao_chan0 a b c q_s hN (fun m _ ↦ hmap_ne1 hbq₁ m)
    (fun m _ ↦ hmap_ne1 hbq₂ m)
    (fun m _ ↦ by rw [Units.val_mk0, hq_zpow]; exact h1T_mul_ne1 (zpow_ne_zero m hq0))
    (fun k hk _ ↦ by rw [Units.val_mk0, ← map_pow]; exact hC_ne1 (hqqF k hk))
    (fun k _ ↦ by
      rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0, ← map_div₀ embS b₂ b₁]
      exact hmap_ne1 h₁₂ k)
    (fun k _ ↦ h1T_rat hb₁ rfl k) (fun k _ ↦ h1T_rat hb₂ rfl k)
  let c0Term : F⸨X⸩ := maoTermVal (c : F⸨X⸩) (a : F⸨X⸩) (b : F⸨X⸩) (q_s : F⸨X⸩) 0 /
    threePoleDenFactor c a b q_s N 0
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.mpr (by omega)
  conv_rhs at hchan0 => rhs; rw [← Finset.add_sum_erase _ _ h0_mem]
  have hs := congrArg (· - c0Term) hchan0; rw [add_sub_assoc, add_sub_cancel_left] at hs
  have heq_T2 := congrArg (T ^ 2 * ·) hs
  have hJN_ne : J_N ≠ 0 := TauCeti.qPochhammer_ne_zero_iff.mpr
    fun k _ ↦ by rw [← pow_succ']; exact hqqF (k + 1) (by omega)
  have hP_ne : ∀ {x : F}, x ≠ 0 → (∀ n : ℤ, x ≠ q ^ n) → maoPFin x q N ≠ 0 := fun hx hxq ↦
    qPoch_pair_ne_zero hx hq0 fun m _ ↦ mul_zpow_ne_one_of_ne_zpow hxq m
  have hP1_ne := hP_ne hb₁ hbq₁; have hP2_ne := hP_ne hb₂ hbq₂
  set D₀ : F := maoPFin b₁ q N * maoPFin b₂ q N * J_N ^ 2
  have hD0_ne : D₀ ≠ 0 := mul_ne_zero (mul_ne_zero hP1_ne hP2_ne) (pow_ne_zero 2 hJN_ne)
  have hemb_xlam : ∀ x : F, xlamFin (embS x) (embS q) N = embS (xlamFin x q N) :=
    fun x ↦ by simp only [xlamFin_def, map_sub, map_sum, map_div₀, map_mul, map_pow, map_one]
  obtain ⟨hPQ₁, hQ₁⟩ := finite_chan1_P_one_add_T q N hqqF
  have ha_inv : (↑a⁻¹ : F⸨X⸩) = embS b₁⁻¹ := Units.val_inv_eq_inv_val a ▸ (map_inv₀ embS _).symm
  have hb_inv : (↑b⁻¹ : F⸨X⸩) = embS b₂⁻¹ := Units.val_inv_eq_inv_val b ▸ (map_inv₀ embS _).symm
  let Q₁ := ∏ k ∈ Finset.range N,
    (1 - T ^ 2 * (1 + T)⁻¹ * embS (q ^ (k + 1) / (1 - q ^ (k + 1)) ^ 2))
  have hnum_eq : threePoleNumFactor a b c q_s N = (-T) * embS D₀ * Q₁ := by
    rw [threePoleNumFactor_def, Units.val_mk0, Units.val_mk0, Units.val_mk0, Units.val_mk0, ha_inv,
      hb_inv, show (↑c⁻¹ : F⸨X⸩) = (1 + T)⁻¹ from rfl, ← map_mul embS q b₁⁻¹,
      ← map_mul embS q b₂⁻¹, ← map_qPochhammer embS, ← map_qPochhammer embS,
      ← map_qPochhammer embS, ← map_qPochhammer embS, ← map_mul embS, ← map_mul embS,
      ← div_eq_mul_inv q b₁, ← div_eq_mul_inv q b₂, hPQ₁]
    dsimp [D₀, J_N, Q₁]; simp only [maoPFin_def, map_mul, map_pow]; ring
  let Xsum := xlamFin (a : F⸨X⸩) (q_s : F⸨X⸩) N +
    xlamFin (b : F⸨X⸩) (q_s : F⸨X⸩) N + xlamFin (c : F⸨X⸩) (q_s : F⸨X⸩) N
  have hT_xlam_sum : HasT3 (-T * Xsum) 1 (1 - S₁_N) (-2 * maoHFin q N) := by
    dsimp [Xsum]; rw [Units.val_mk0, Units.val_mk0, Units.val_mk0, Units.val_mk0, hemb_xlam,
      hemb_xlam, ← map_add embS, show -T * (embS (xlamFin b₁ q N + xlamFin b₂ q N) +
        xlamFin (1 + T) (embS q) N) = T * embS (-S₁_N) + (-T * xlamFin (1 + T) (embS q) N) by
      rw [map_neg]; dsimp [S₁_N]; ring]
    convert hasT3_add (by convert hasT3_mul hasT3_T (hasT3_C (-S₁_N)) using 1)
      (finite_chan1_T_xlam_one_add_T q N hqqF) using 1 <;> ring
  have hterm1_T3 : HasT3 (T ^ 2 * (Xsum / threePoleNumFactor a b c q_s N))
      D₀⁻¹ ((1 - S₁_N) / D₀) (-maoHFin q N / D₀) := by
    rw [show T ^ 2 * (Xsum / threePoleNumFactor a b c q_s N) = (-T * Xsum) * embS D₀⁻¹ * Q₁⁻¹ by
      rw [hnum_eq, map_inv₀]
      field_simp [hT0, hC_ne hD0_ne, hasT0_ne_zero_of_ne (hasT3_to_hasT0 hQ₁) one_ne_zero]]
    have hQ1_inv : HasT3 Q₁⁻¹ 1 0 (maoHFin q N) := by
      simpa only [inv_one, one_pow, div_one, neg_zero, zero_div, zero_pow two_ne_zero,
        one_mul, zero_sub, neg_neg] using hasT3_inv hQ₁ one_ne_zero
    convert hasT3_mul (hasT3_mul hT_xlam_sum (hasT3_C D₀⁻¹)) hQ1_inv using 1 <;>
      [ring; (field_simp [hD0_ne]; ring); (field_simp [hD0_ne]; ring)]
  have hterm0_T3 : HasT3 (T ^ 2 * c0Term)
      D₀⁻¹ ((1 - S₁_N) / D₀) (((1 - S₁_N) ^ 2 + maoS2Fin b₁ b₂ q N - 1) / (2 * D₀)) := by
    have hPdiv₁ := finite_chan1_P_div_one_add_T h2 hb₁ hq0 hbq₁ N
    have hPdiv₂ := finite_chan1_P_div_one_add_T h2 hb₂ hq0 hbq₂ N
    let Den (x : F) := TauCeti.qPochhammer (embS x * (1 + T)⁻¹) (embS q) (N + 1) *
      TauCeti.qPochhammer (embS q * (1 + T) * embS x⁻¹) (embS q) N
    have hD : ∀ {x σ : F} {s2 : F},
        HasT3 (embS (maoPFin x q N) / Den x) 1 (-σ) (((-σ) ^ 2 + s2) / 2) → Den x ≠ 0 :=
      fun hp h ↦ hasT0_ne_zero_of_ne (hasT3_to_hasT0 hp) one_ne_zero (by simp [h])
    have hden_c0 : threePoleDenFactor c a b q_s N 0 = embS (J_N ^ 2) * Den b₁ * Den b₂ := by
      rw [threePoleDenFactor_def, Units.val_mk0, Units.val_mk0, Units.val_mk0, Units.val_mk0,
        ha_inv, hb_inv, show (↑c⁻¹ : F⸨X⸩) = (1 + T)⁻¹ from rfl, show (N - (0 : ℤ)).toNat = N by
        omega, show (N + (0 : ℤ)).toNat = N by omega,
        show (N - (0 : ℤ) + 1).toNat = N + 1 by omega, ← map_qPochhammer embS]
      dsimp [Den, J_N]; rw [map_pow, sq]
    rw [show T ^ 2 * c0Term = embS D₀⁻¹ * ((1 + T) *
        (embS (maoPFin b₁ q N) / Den b₁) * (embS (maoPFin b₂ q N) / Den b₂)) by
      dsimp [c0Term, D₀]
      rw [maoTermVal_def, hden_c0, Units.val_mk0, map_inv₀, map_mul embS, map_mul embS]
      simp only [show (3 * (0 : ℤ) * (0 + 1) / 2 : ℤ) = 0 by norm_num, zpow_zero, mul_one,
        one_mul]
      rw [show (1 - (1 + T)) ^ 2 = T ^ 2 by ring]
      field_simp [hT0, hC_ne hP1_ne, hC_ne hP2_ne, hC_ne hJN_ne, hD hPdiv₁, hD hPdiv₂]]
    have h1T_3 : HasT3 (1 + T) 1 1 (((1 : F) ^ 2 + (-1)) / 2) := by
      convert hasT3_one_add_T (F := F) using 1; field_simp [h2]; ring
    have hprod_fin : HasT3 ((1 + T) * (embS (maoPFin b₁ q N) / Den b₁) *
          (embS (maoPFin b₂ q N) / Den b₂))
        1 (1 - S₁_N) (((1 - S₁_N) ^ 2 + (maoS2Fin b₁ b₂ q N - 1)) / 2) := by
      convert hasT3_one_mul h2 (hasT3_one_mul h2 h1T_3 hPdiv₁) hPdiv₂ using 1 <;>
        [skip; (rw [maoS2Fin_def]; dsimp [S₁_N]; ring)]; dsimp [S₁_N]; ring
    convert hasT3_mul (hasT3_C D₀⁻¹) hprod_fin using 1 <;>
      [ring; (field_simp [hD0_ne]; ring); (field_simp [h2, hD0_ne]; ring)]
  have hc_coeff := congrArg (fun f : F⸨X⸩ ↦ f.coeff 2) heq_T2
  change (T ^ 2 * (Xsum / threePoleNumFactor a b c q_s N - c0Term)).coeff 2 = _ at hc_coeff
  rw [show (T ^ 2 * (Xsum / threePoleNumFactor a b c q_s N - c0Term)).coeff 2 =
      ((-2 : F) * maoHFin q N + S₁_N * (2 - S₁_N) - maoS2Fin b₁ b₂ q N) /
        (2 * maoPFin b₁ q N * maoPFin b₂ q N * J_N ^ 2) by
    rw [mul_sub, (hasT3_sub hterm1_T3 hterm0_T3).2.2.2]; dsimp [D₀]; field_simp [h2, hD0_ne]; ring]
    at hc_coeff
  conv_rhs at hc_coeff =>
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, HahnSeries.coeff_add,
      HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
  have hs_side : ∀ {x y z : (F⸨X⸩)ˣ} {ux uy uz : Fˣ} {s : Finset ℤ},
      s ⊆ Finset.Icc (-(N : ℤ)) N → HasT0 (x : F⸨X⸩) (ux : F) →
      HasT0 (y : F⸨X⸩) (uy : F) → HasT0 (z : F⸨X⸩) (uz : F) →
      (∀ n ∈ s, 1 - (ux : F) * q ^ n ≠ 0) →
      (∀ k : ℤ, (uy : F) / (ux : F) ≠ q ^ k) → (∀ k : ℤ, (uz : F) / (ux : F) ≠ q ^ k) →
      ∑ n ∈ s, (T ^ 2 * (maoTermVal (x : F⸨X⸩) (y : F⸨X⸩) (z : F⸨X⸩)
          (q_s : F⸨X⸩) n / threePoleDenFactor x y z q_s N n)).coeff 2 =
        ∑ n ∈ s, maoTermVal (ux : F) (uy : F) (uz : F) q n *
          Ring.inverse (threePoleDenFactor ux uy uz uq N n) :=
    fun hs hx hy hz h1ux hxy hxz ↦ Finset.sum_congr rfl fun n hn ↦
      finite_mao_chan1_rhs_term hq0 hx hy hz rfl N n (h1ux n hn)
        (threePoleDenFactor_ne_zero (fun k hk _ ↦ by simpa [uq] using hqqF k hk)
          (fun k _ ↦ by simpa only [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, uq,
            Units.val_mk0] using mul_zpow_ne_one_of_ne_zpow hxy k)
          (fun k _ ↦ by simpa only [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, uq,
            Units.val_mk0] using mul_zpow_ne_one_of_ne_zpow hxz k) (hs hn))
  have hinv_ne : ∀ {u : F}, (∀ k : ℤ, u ≠ q ^ k) → ∀ k : ℤ, 1 / u ≠ q ^ k :=
    fun hu k h ↦ hu (-k) (by rw [zpow_neg, ← h, one_div, inv_inv])
  have ha0 : HasT0 (a : F⸨X⸩) (ub₁ : F) := hasT0_C b₁
  have hb0 : HasT0 (b : F⸨X⸩) (ub₂ : F) := hasT0_C b₂
  have hc0 : HasT0 (c : F⸨X⸩) ((1 : Fˣ) : F) := hasT3_to_hasT0 hasT3_one_add_T
  rw [hc_coeff, hs_side Finset.Subset.rfl ha0 hb0 hc0
    (fun n _ ↦ sub_ne_zero.mpr (mul_zpow_ne_one_of_ne_zpow hbq₁ n).symm) h₁₂ (hinv_ne hbq₁),
    hs_side Finset.Subset.rfl hb0 hc0 ha0
      (fun n _ ↦ sub_ne_zero.mpr (mul_zpow_ne_one_of_ne_zpow hbq₂ n).symm)
      (hinv_ne hbq₂) (div_ne_zpow_swap h₁₂),
    hs_side (Finset.erase_subset 0 _) hc0 ha0 hb0 (fun n hn ↦ by
      have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
      simpa only [Units.val_one, one_mul] using sub_ne_zero.mpr fun h ↦ by
        rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
        · exact hqqF k (by omega) (by simpa using h.symm)
        · exact hqqF k (by omega) (by rw [zpow_neg, zpow_natCast] at h; exact inv_eq_one.mp h.symm))
      (by simpa only [ub₁, Units.val_mk0, Units.val_one, div_one] using hbq₁)
      (by simpa only [ub₂, Units.val_mk0, Units.val_one, div_one] using hbq₂)]
  simp only [ub₁, ub₂, Units.val_mk0, Units.val_one]
  rw [show (∑ n ∈ Finset.Icc (-(N : ℤ)) N, maoTermVal b₂ 1 b₁ q n *
        Ring.inverse (threePoleDenFactor (Units.mk0 b₂ hb₂) 1 (Units.mk0 b₁ hb₁) uq N n)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, maoTermVal b₂ b₁ 1 q n *
        Ring.inverse (threePoleDenFactor (Units.mk0 b₂ hb₂) 1 (Units.mk0 b₁ hb₁) uq N n) from
      Finset.sum_congr rfl fun n _ ↦ by simp only [maoTermVal_def, mul_one, one_mul],
    show (∑ n ∈ (Finset.Icc (-(N : ℤ)) N).erase 0, maoTermVal 1 b₁ b₂ q n *
        Ring.inverse (threePoleDenFactor 1 (Units.mk0 b₁ hb₁) (Units.mk0 b₂ hb₂) uq N n)) =
      ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        ((-1 : F) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - q ^ n) ^ 2 * (q / (b₁ * b₂)) ^ n) *
          Ring.inverse (threePoleDenFactor 1 (Units.mk0 b₁ hb₁) (Units.mk0 b₂ hb₂) uq N n) from
      Finset.sum_congr rfl fun n _ ↦ by congr 1; simp only [maoTermVal_def, one_mul, one_pow]; ring]
  abel

/-- Finite-`N` version of Mao's specialized three-term squared-denominator identity
`\eqref{chan1}` over `K⸨X⸩`. -/
theorem finite_mao_chan1 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {b₁ b₂ q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hbq₁ : ∀ n : ℤ, b₁ ≠ q ^ n) (hbq₂ : ∀ n : ℤ, b₂ ≠ q ^ n)
    (h₁₂ : ∀ n : ℤ, b₂ / b₁ ≠ q ^ n) {N : ℕ} (hN : 1 ≤ N) :
    let J_N := TauCeti.qPochhammer q q N; let S₁_N := xlamFin b₁ q N + xlamFin b₂ q N
    let ub₁ := Units.mk0 b₁ hb₁; let ub₂ := Units.mk0 b₂ hb₂; let uq := Units.mk0 q hq0
    ((-2 : K⸨X⸩) * maoHFin q N + S₁_N * (2 - S₁_N) - maoS2Fin b₁ b₂ q N) /
        (2 * maoPFin b₁ q N * maoPFin b₂ q N * J_N ^ 2) =
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        maoChan1Sum0Family b₁ b₂ q n * Ring.inverse (threePoleDenFactor 1 ub₁ ub₂ uq N n)) +
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        maoTermFamily b₁ b₂ 1 q n * Ring.inverse (threePoleDenFactor ub₁ ub₂ 1 uq N n)) +
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        maoTermFamily b₂ b₁ 1 q n * Ring.inverse (threePoleDenFactor ub₂ 1 ub₁ uq N n)) := by
  intro J_N S₁_N ub₁ ub₂ uq
  rw [finite_mao_chan1_aux (two_ne_zero_laurent h2) hq0 hb₁ hb₂ hbq₁ hbq₂ h₁₂
    (fun _ hk ↦ pow_ne_one_of_orderTop_pos hq hq0 hk) hN]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.mpr (by omega)
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [← Finset.add_sum_erase _ _ h0_mem, maoChan1Sum0Family_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [maoChan1Sum0Family_apply_ne_zero hq hq0 hb₁ hb₂ (Finset.mem_erase.mp hn).1]
  · exact Finset.sum_congr rfl fun n _ ↦ by
      rw [maoTermFamily_apply hq hq0 hb₁ hb₂ one_ne_zero n, maoTermVal_def]
  · exact Finset.sum_congr rfl fun n _ ↦ by
      rw [maoTermFamily_apply hq hq0 hb₂ hb₁ one_ne_zero n, maoTermVal_def]

end FiniteMaoChan1

end Papers.arxiv_2307_09853
