module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimosthenis Drivaliaris, Nikos Yannakakis,
   "A geometric characterization of range-kernel complementarity", arXiv:2301.08471,
   https://arxiv.org/abs/2301.08471v1, DOI: https://doi.org/10.1016/j.laa.2023.03.014.. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08471.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Operator Cosine, Angle, and Amplitude Calculus (`arXiv:2301.08471`)

Operator cosine/angle calculus, Krein and generalized amplitude calculus, and Remark 2(a)--(c)
product and bilateral-shift witnesses for `arXiv:2301.08471v1`
(`main.tex`).
-/

public section

namespace Papers.arxiv_2301_08471

open Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace

section PencilClass

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Nonzero scalar multiples of invertible operators are invertible. -/
theorem isUnit_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0) {T : X →L[ℂ] X} (hT : IsUnit T) :
    IsUnit (c • T) := by
  obtain ⟨u, hu⟩ := hT
  exact ⟨⟨c • T, c⁻¹ • (↑u⁻¹ : X →L[ℂ] X),
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, ← hu, u.mul_inv],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, ← hu, u.inv_mul]⟩, rfl⟩

private lemma unit_apply_inv {A : X →L[ℂ] X} (u : (X →L[ℂ] X)ˣ) (hu : (u : X →L[ℂ] X) = A)
    (x : X) : A ((↑u⁻¹ : X →L[ℂ] X) x) = x := by rw [← hu]; exact DFunLike.congr_fun u.mul_inv x

private lemma unit_inv_apply {A : X →L[ℂ] X} (u : (X →L[ℂ] X)ˣ) (hu : (u : X →L[ℂ] X) = A)
    (x : X) : (↑u⁻¹ : X →L[ℂ] X) (A x) = x := by rw [← hu]; exact DFunLike.congr_fun u.inv_mul x

/-- An invertible operator has trivial kernel. -/
theorem ker_eq_bot_of_isUnit {A : X →L[ℂ] X} (hA : IsUnit A) : A.ker = ⊥ := by
  obtain ⟨u, hu⟩ := hA
  refine LinearMap.ker_eq_bot.mpr fun x y (hxy : A x = A y) ↦ ?_
  have h1 := congrArg (↑u⁻¹ : X →L[ℂ] X) hxy
  rwa [unit_inv_apply u hu x, unit_inv_apply u hu y] at h1

/-- Every invertible operator belongs to its own pencil class. -/
theorem self_mem_pencilClass {A : X →L[ℂ] X} (hA : IsUnit A) : A ∈ pencilClass A :=
  mem_pencilClass_iff.mpr ⟨by rw [ker_eq_bot_of_isUnit hA, Submodule.map_bot], 1, zero_lt_one,
    by rw [Complex.ofReal_one, one_smul,
      ← two_smul ℂ A]; exact isUnit_smul_of_ne_zero two_ne_zero hA⟩

/-- The zero operator belongs to `pencilClass A` if and only if `A` is invertible. -/
theorem zero_mem_pencilClass_iff (A : X →L[ℂ] X) :
    (0 : X →L[ℂ] X) ∈ pencilClass A ↔ IsUnit A :=
  ⟨fun h ↦ let ⟨_, _, _, ht⟩ := mem_pencilClass_iff.mp h; by simpa using ht,
    fun hA ↦ mem_pencilClass_iff.mpr
      ⟨by rw [ker_eq_bot_of_isUnit hA, Submodule.map_bot], 1, zero_lt_one, by simpa using hA⟩⟩

/-- In a Banach space, `exp (i θ) • 1` belongs to `pencilClass A` for every `θ : ℝ`. -/
theorem exp_smul_one_mem_pencilClass [CompleteSpace X] (A : X →L[ℂ] X) (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) • (1 : X →L[ℂ] X) ∈ pencilClass A := by
  let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  refine mem_pencilClass_iff.mpr ⟨?_, ‖A‖ + 1, by positivity, ?_⟩
  · ext v; simp only [Submodule.mem_map, coe_coe, smul_apply, one_apply_eq_self]
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ A.ker.smul_mem c hx,
      fun hv ↦ ⟨c⁻¹ • v, A.ker.smul_mem c⁻¹ hv,
        by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩⟩
  · let t : ℝ := ‖A‖ + 1
    have ht : 0 < t := by positivity
    let u : ℂ := (t : ℂ) * c
    have hu_norm : ‖u‖ = t := by simp [u, Real.norm_of_nonneg ht.le, hc_norm]
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact ht.ne')
    rw [show A + (t : ℂ) • (c • (1 : X →L[ℂ] X)) = u • (1 - (-u⁻¹ • A)) by
      rw [smul_sub, smul_smul, smul_smul, mul_neg, mul_inv_cancel₀ hu0, neg_smul, one_smul,
        sub_neg_eq_add, add_comm]]
    exact isUnit_smul_of_ne_zero hu0 (isUnit_one_sub_of_norm_lt_one (by
      rw [norm_smul, norm_neg, norm_inv, hu_norm, inv_mul_eq_div]
      exact (div_lt_one ht).mpr (by linarith)))

/-- In a Banach space, the identity operator `1` belongs to `pencilClass A`. -/
theorem one_mem_pencilClass [CompleteSpace X] (A : X →L[ℂ] X) :
    (1 : X →L[ℂ] X) ∈ pencilClass A := by simpa using exp_smul_one_mem_pencilClass A 0

/-- In a Banach space, `pencilClass A` is nonempty. -/
theorem pencilClass_nonempty [CompleteSpace X] (A : X →L[ℂ] X) : (pencilClass A).Nonempty :=
  ⟨1, one_mem_pencilClass A⟩

end PencilClass

section CosineAndAngle

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Every element of `cosineRatioSet A s T` lies in `[-1, 1]`. -/
theorem cosineRatioSet_subset_Icc {A T : X →L[ℂ] X} {s : X → X → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) : cosineRatioSet A s T ⊆ Set.Icc (-1 : ℝ) 1 :=
  fun _ hr ↦ let ⟨x, _, _, h⟩ := mem_cosineRatioSet_iff.mp hr
  h ▸ hs.re_div_norm_mem_Icc (A x) (T x)

private lemma bddBelow_insert_cosineRatioSet {A T : X →L[ℂ] X} {s : X → X → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    BddBelow (insert (1 : ℝ) (cosineRatioSet A s T)) :=
  ⟨-1, by rintro r (rfl | hr); exacts [by norm_num, (cosineRatioSet_subset_Icc hs hr).1]⟩

/-- When `cosineRatioSet A s T` is nonempty, `operatorCosine A s T` is its infimum. -/
theorem operatorCosine_eq_sInf_of_nonempty {A T : X →L[ℂ] X} {s : X → X → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) (hne : (cosineRatioSet A s T).Nonempty) :
    operatorCosine A s T = sInf (cosineRatioSet A s T) := by
  have hbdd : BddBelow (cosineRatioSet A s T) :=
    ⟨-1, fun _ hr ↦ (cosineRatioSet_subset_Icc hs hr).1⟩
  rw [operatorCosine_def, csInf_insert hbdd hne]
  exact let ⟨_, hr⟩ := hne
    min_eq_right ((csInf_le hbdd hr).trans (cosineRatioSet_subset_Icc hs hr).2)

/-- When `A ≠ 0` and `T ≠ 0`, `operatorCosine A s T` equals `sInf (cosineRatioSet A s T)`. -/
theorem operatorCosine_eq_sInf_of_ne_zero {A T : X →L[ℂ] X} {s : X → X → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) (hA : A ≠ 0) (hT : T ≠ 0) :
    operatorCosine A s T = sInf (cosineRatioSet A s T) :=
  operatorCosine_eq_sInf_of_nonempty hs ((cosineRatioSet_nonempty_iff A s T).mpr ⟨hA, hT⟩)

/-- The operator cosine of `A` relative to itself is `1`. -/
theorem operatorCosine_self {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    (A : X →L[ℂ] X) : operatorCosine A s A = 1 := by
  rw [operatorCosine_def]
  refine le_antisymm (csInf_le (bddBelow_insert_cosineRatioSet hs) (Set.mem_insert 1 _))
    (le_csInf (Set.insert_nonempty _ _) fun r hr ↦ ?_)
  rcases hr with rfl | hr
  · exact le_rfl
  · obtain ⟨x, hAx, _, rfl⟩ := mem_cosineRatioSet_iff.mp hr
    rw [hs.re_apply_self, ← sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hAx))]

/-- For any Lumer--Giles semi-inner product `s`, `operatorCosine A s T ∈ [-1, 1]`. -/
theorem operatorCosine_mem_Icc {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    (A T : X →L[ℂ] X) : operatorCosine A s T ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [operatorCosine_def]
  exact ⟨le_csInf (Set.insert_nonempty _ _) (by
      rintro r (rfl | hr); exacts [by norm_num, (cosineRatioSet_subset_Icc hs hr).1]),
    csInf_le (bddBelow_insert_cosineRatioSet hs) (Set.mem_insert 1 _)⟩

/-- Pointwise lower bound from `operatorCosine A s T` to every normalized ratio. -/
theorem operatorCosine_le_div_norm {A T : X →L[ℂ] X} {s : X → X → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) {x : X} (hAx : A x ≠ 0) (hTx : T x ≠ 0) :
    operatorCosine A s T ≤ RCLike.re (s (A x) (T x)) / (‖A x‖ * ‖T x‖) := by
  rw [operatorCosine_def]
  exact csInf_le (bddBelow_insert_cosineRatioSet hs)
    (Set.mem_insert_of_mem _ (mem_cosineRatioSet_iff.mpr ⟨x, hAx, hTx, rfl⟩))

/-- Lower-bound characterization of `operatorCosine A s T` for `c ≤ 1`. -/
theorem le_operatorCosine_iff {A T : X →L[ℂ] X} {s : X → X → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) {c : ℝ} (hc : c ≤ 1) :
    c ≤ operatorCosine A s T ↔
      ∀ x : X, A x ≠ 0 → T x ≠ 0 → c ≤ RCLike.re (s (A x) (T x)) / (‖A x‖ * ‖T x‖) := by
  refine ⟨fun h x hAx hTx ↦ h.trans (operatorCosine_le_div_norm hs hAx hTx), fun h ↦ ?_⟩
  rw [operatorCosine_def]
  refine le_csInf (Set.insert_nonempty _ _) fun r hr ↦ ?_
  rcases hr with rfl | hr
  · exact hc
  · obtain ⟨x, hAx, hTx, rfl⟩ := mem_cosineRatioSet_iff.mp hr; exact h x hAx hTx

/-- The operator angle of `A` relative to itself is `0`. -/
theorem operatorAngle_self {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    (A : X →L[ℂ] X) : operatorAngle A s A = 0 := by
  rw [operatorAngle_def, operatorCosine_self hs, Real.arccos_one]

/-- Strict angle separation `operatorAngle A s T < π` via uniform angular separation. -/
theorem operatorAngle_lt_pi_iff {A T : X →L[ℂ] X} {s : X → X → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    operatorAngle A s T < Real.pi ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, A x ≠ 0 → T x ≠ 0 →
        -1 + δ ≤ RCLike.re (s (A x) (T x)) / (‖A x‖ * ‖T x‖) := by
  rw [operatorAngle_lt_pi_iff_neg_one_lt]
  refine ⟨fun hlt ↦ ⟨operatorCosine A s T + 1, by linarith, fun x hAx hTx ↦
      by linarith [operatorCosine_le_div_norm hs hAx hTx]⟩, fun ⟨δ, hδ, hre⟩ ↦ ?_⟩
  have hle : -1 + min δ 2 ≤ operatorCosine A s T :=
    (le_operatorCosine_iff hs (by linarith [min_le_right δ 2])).mpr fun x hAx hTx ↦
      by linarith [min_le_left δ 2, hre x hAx hTx]
  linarith [lt_min hδ zero_lt_two]

/-- Characterization `operatorAngle A s T = π ↔ operatorCosine A s T = -1`. -/
theorem operatorAngle_eq_pi_iff {A T : X →L[ℂ] X} {s : X → X → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    operatorAngle A s T = Real.pi ↔ operatorCosine A s T = -1 := by
  rw [operatorAngle_def, Real.arccos_eq_pi]
  exact ⟨fun hle ↦ le_antisymm hle (operatorCosine_mem_Icc hs A T).1, fun heq ↦ heq.le⟩

/-- Nonnegativity of `RCLike.re (s (A x) (T x))` implies `operatorAngle A s T ≤ π / 2`. -/
theorem operatorAngle_le_pi_div_two_of_re_nonneg {A T : X →L[ℂ] X} {s : X → X → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    (hre : ∀ x : X, A x ≠ 0 → T x ≠ 0 → 0 ≤ RCLike.re (s (A x) (T x))) :
    operatorAngle A s T ≤ Real.pi / 2 := by
  rw [operatorAngle_def, Real.arccos_le_pi_div_two]
  exact (le_operatorCosine_iff hs zero_le_one).mpr fun x hAx hTx ↦
    div_nonneg (hre x hAx hTx) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end CosineAndAngle

section KreinAndGeneralizedAmplitude

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma zero_mem_Icc_two_pi : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
  ⟨le_rfl, by positivity⟩

/-- Every Krein amplitude lies in `[0, π]`. -/
theorem kreinAmplitude_mem_Icc (A : X →L[ℂ] X) (s : X → X → ℂ) :
    kreinAmplitude A s ∈ Set.Icc (0 : ℝ) Real.pi := by
  rw [kreinAmplitude_def]
  have h0 : ∀ θ : ℝ, kreinRayAngle A s θ ∈ Set.Icc (0 : ℝ) Real.pi := fun θ ↦ by
    rw [kreinRayAngle_def]; exact operatorAngle_mem_Icc A s _
  have hbdd : BddBelow ((fun θ : ℝ ↦ kreinRayAngle A s θ) '' Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact (h0 θ).1⟩
  exact ⟨le_csInf ⟨_, ⟨0, zero_mem_Icc_two_pi, rfl⟩⟩ (by rintro _ ⟨θ, _, rfl⟩; exact (h0 θ).1),
    (csInf_le hbdd ⟨0, zero_mem_Icc_two_pi, rfl⟩).trans (h0 0).2⟩

/-- Upper bound `kreinAmplitude A s ≤ kreinRayAngle A s θ` for every `θ ∈ [0, 2π]`. -/
theorem kreinAmplitude_le_kreinRayAngle (A : X →L[ℂ] X) (s : X → X → ℂ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    kreinAmplitude A s ≤ kreinRayAngle A s θ := by
  rw [kreinAmplitude_def]
  exact csInf_le ⟨0, by
    rintro _ ⟨φ, _, rfl⟩; dsimp only; rw [kreinRayAngle_def]
    exact (operatorAngle_mem_Icc A s _).1⟩ ⟨θ, hθ, rfl⟩

/-- Upper bound `kreinAmplitude A s ≤ operatorAngle A s 1`. -/
theorem kreinAmplitude_le_operatorAngle_one (A : X →L[ℂ] X) (s : X → X → ℂ) :
    kreinAmplitude A s ≤ operatorAngle A s 1 := by
  simpa using kreinAmplitude_le_kreinRayAngle A s zero_mem_Icc_two_pi

private lemma norm_exp_ofReal_mul_I_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤ |θ₁ - θ₂| := by
  let α : ℝ := (θ₁ - θ₂) / 2; let β : ℝ := (θ₁ + θ₂) / 2
  have hdiff : Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I) =
      Complex.exp ((β : ℂ) * Complex.I) * ((2 * Real.sin α : ℂ) * Complex.I) := by
    rw [show (θ₁ : ℂ) * Complex.I = (β : ℂ) * Complex.I + (α : ℂ) * Complex.I by
        push_cast [α, β]; ring,
      show (θ₂ : ℂ) * Complex.I = (β : ℂ) * Complex.I + (-(α : ℝ) : ℂ) * Complex.I by
        push_cast [α, β]; ring,
      Complex.exp_add, Complex.exp_add, ← mul_sub]
    congr 1; rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I β, one_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two).trans_eq <| by
    rw [show α = (θ₁ - θ₂) / 2 from rfl, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- For any Lumer--Giles semi-inner product `s`, `θ ↦ kreinRayAngle A s θ` is continuous on `ℝ`. -/
theorem continuous_kreinRayAngle (A : X →L[ℂ] X) {s : X → X → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) : Continuous (kreinRayAngle A s) := by
  let f : ℝ → ℝ :=
    fun θ ↦ operatorCosine A s (Complex.exp ((θ : ℂ) * Complex.I) • (1 : X →L[ℂ] X))
  have hle : ∀ θ₁ θ₂ : ℝ, f θ₁ - |θ₁ - θ₂| ≤ f θ₂ := by
    intro θ₁ θ₂
    let c₁ := Complex.exp ((θ₁ : ℂ) * Complex.I); let c₂ := Complex.exp ((θ₂ : ℂ) * Complex.I)
    have hc1 : ‖c₁‖ = 1 := Complex.norm_exp_ofReal_mul_I θ₁
    have hc2 : ‖c₂‖ = 1 := Complex.norm_exp_ofReal_mul_I θ₂
    refine (le_operatorCosine_iff hs (by
      linarith [(operatorCosine_mem_Icc hs A (c₁ • 1)).2, abs_nonneg (θ₁ - θ₂)])).mpr
      fun x hAx hc2x ↦ ?_
    have hx : x ≠ 0 := fun hx0 ↦ hc2x (by simp [hx0])
    have hden : 0 < ‖A x‖ * ‖x‖ := mul_pos (norm_pos_iff.mpr hAx) (norm_pos_iff.mpr hx)
    have hc1x : (c₁ • (1 : X →L[ℂ] X)) x ≠ 0 := by
      simp only [smul_apply, one_apply_eq_self]; exact smul_ne_zero (Complex.exp_ne_zero _) hx
    have hcos1 := operatorCosine_le_div_norm hs hAx hc1x
    change f θ₁ ≤ RCLike.re (s (A x) ((c₁ • (1 : X →L[ℂ] X)) x)) /
      (‖A x‖ * ‖(c₁ • (1 : X →L[ℂ] X)) x‖) at hcos1
    simp only [smul_apply, one_apply_eq_self, norm_smul, hc1, one_mul] at hcos1
    have hdiff : RCLike.re (s (A x) (c₁ • x)) - RCLike.re (s (A x) (c₂ • x)) ≤
        |θ₁ - θ₂| * (‖A x‖ * ‖x‖) := by
      rw [show RCLike.re (s (A x) (c₁ • x)) - RCLike.re (s (A x) (c₂ • x)) =
          RCLike.re (star (c₁ - c₂) * s (A x) x) by
        rw [hs.smul_right, hs.smul_right, star_sub, sub_mul, map_sub]]
      exact (RCLike.re_le_norm _).trans <| (by rw [norm_mul, norm_star] :
        ‖star (c₁ - c₂) * s (A x) x‖ = ‖c₁ - c₂‖ * ‖s (A x) x‖).trans_le <|
        mul_le_mul (norm_exp_ofReal_mul_I_sub_le θ₁ θ₂) (hs.norm_le (A x) x)
          (norm_nonneg _) (abs_nonneg _)
    have hratio : RCLike.re (s (A x) (c₁ • x)) / (‖A x‖ * ‖x‖) - |θ₁ - θ₂| ≤
        RCLike.re (s (A x) (c₂ • x)) / (‖A x‖ * ‖x‖) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hden, add_mul, div_mul_cancel₀ _ hden.ne']; linarith
    change f θ₁ - |θ₁ - θ₂| ≤ RCLike.re (s (A x) ((c₂ • (1 : X →L[ℂ] X)) x)) /
      (‖A x‖ * ‖(c₂ • (1 : X →L[ℂ] X)) x‖)
    simp only [smul_apply, one_apply_eq_self, norm_smul, hc2, one_mul]
    exact (sub_le_sub_right hcos1 _).trans hratio
  have hcont : Continuous f := Metric.continuous_iff.mpr fun θ ε hε ↦ ⟨ε, hε, fun θ' h ↦ by
    rw [Real.dist_eq] at h ⊢
    have h1 := hle θ θ'; have h2 := hle θ' θ; rw [abs_sub_comm θ θ'] at h1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  rw [show kreinRayAngle A s = Real.arccos ∘ f from
    funext fun θ ↦ by rw [Function.comp_apply, kreinRayAngle_def, operatorAngle_def]]
  exact Real.continuous_arccos.comp hcont

/-- The Krein amplitude is attained at some angle `θ ∈ [0, 2π]`. -/
theorem exists_mem_Icc_kreinRayAngle_eq_kreinAmplitude (A : X →L[ℂ] X) {s : X → X → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), kreinRayAngle A s θ = kreinAmplitude A s := by
  obtain ⟨θ, hθ_mem, hθ_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, zero_mem_Icc_two_pi⟩ (continuous_kreinRayAngle A hs).continuousOn
  refine ⟨θ, hθ_mem, le_antisymm ?_ (kreinAmplitude_le_kreinRayAngle A s hθ_mem)⟩
  rw [kreinAmplitude_def]
  exact le_csInf ⟨_, ⟨0, zero_mem_Icc_two_pi, rfl⟩⟩ (by rintro _ ⟨φ, hφ, rfl⟩; exact hθ_min hφ)

/-- In a Banach space, `generalizedAmplitude A s` is the infimum over `pencilClass A`. -/
theorem generalizedAmplitude_eq_sInf [CompleteSpace X] (A : X →L[ℂ] X) (s : X → X → ℂ) :
    generalizedAmplitude A s =
      sInf ((fun T : X →L[ℂ] X ↦ operatorAngle A s T) '' pencilClass A) := by
  have hbdd : BddBelow ((fun T : X →L[ℂ] X ↦ operatorAngle A s T) '' pencilClass A) :=
    ⟨0, by rintro _ ⟨T, _, rfl⟩; exact (operatorAngle_mem_Icc A s T).1⟩
  rw [generalizedAmplitude_def, csInf_insert hbdd ⟨_, ⟨1, one_mem_pencilClass A, rfl⟩⟩]
  exact min_eq_right ((csInf_le hbdd ⟨1, one_mem_pencilClass A, rfl⟩).trans
    (operatorAngle_mem_Icc A s 1).2)

/-- In a Banach space, the zero operator has generalized amplitude `0`. -/
theorem generalizedAmplitude_zero [CompleteSpace X] (s : X → X → ℂ) :
    generalizedAmplitude (0 : X →L[ℂ] X) s = 0 :=
  le_antisymm ((generalizedAmplitude_le_operatorAngle s (one_mem_pencilClass 0)).trans_eq
    (operatorAngle_zero_left s 1)) (generalizedAmplitude_mem_Icc (0 : X →L[ℂ] X) s).1

/-- In any Banach space, `generalizedAmplitude A s ≤ kreinAmplitude A s`. -/
theorem generalizedAmplitude_le_kreinAmplitude [CompleteSpace X] (A : X →L[ℂ] X)
    (s : X → X → ℂ) : generalizedAmplitude A s ≤ kreinAmplitude A s := by
  rw [kreinAmplitude_def]
  refine le_csInf ⟨_, ⟨0, zero_mem_Icc_two_pi, rfl⟩⟩ ?_
  rintro _ ⟨θ, _, rfl⟩; dsimp only; rw [kreinRayAngle_def]
  exact generalizedAmplitude_le_operatorAngle s (exp_smul_one_mem_pencilClass A θ)

/-- Any invertible `A` satisfies `A ∈ pencilClass A`, `operatorAngle A s A = 0`, and
`generalizedAmplitude A s = 0`. -/
theorem generalizedAmplitude_eq_zero_of_isUnit {A : X →L[ℂ] X} {s : X → X → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) (hA : IsUnit A) :
    A ∈ pencilClass A ∧ operatorAngle A s A = 0 ∧ generalizedAmplitude A s = 0 :=
  let hmem := self_mem_pencilClass hA; let hang := operatorAngle_self hs A
  ⟨hmem, hang, le_antisymm ((generalizedAmplitude_le_operatorAngle s hmem).trans_eq hang)
    (generalizedAmplitude_mem_Icc A s).1⟩

end KreinAndGeneralizedAmplitude

section RemarkTwoTwoAndProd

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma operatorAngle_le_pi_div_two_of_sub {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {s : H → H → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {B T : H →L[ℂ] H} (hsub : ∀ p : H, ‖T p - B p‖ ≤ ‖T p‖) :
    operatorAngle B s T ≤ Real.pi / 2 := by
  refine operatorAngle_le_pi_div_two_of_re_nonneg hs fun p _ _ ↦ ?_
  rw [show B p = T p - (T p - B p) from (sub_sub_cancel (T p) (B p)).symm,
    hs.sub_left, map_sub, hs.re_apply_self]
  have hcs : RCLike.re (s (T p - B p) (T p)) ≤ ‖T p‖ ^ 2 :=
    (hs.re_le_norm_mul_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hsub p) (norm_nonneg _)).trans_eq (sq _).symm)
  linarith

private lemma isUnit_prodMap_of_isUnit {A B : X →L[ℂ] X} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (A.prodMap B) := by
  obtain ⟨u, hu⟩ := hA; obtain ⟨v, hv⟩ := hB
  exact ⟨⟨A.prodMap B, (↑u⁻¹ : X →L[ℂ] X).prodMap (↑v⁻¹ : X →L[ℂ] X),
    ext fun p ↦ Prod.ext (by simp [unit_apply_inv u hu]) (by simp [unit_apply_inv v hv]),
    ext fun p ↦ Prod.ext (by simp [unit_inv_apply u hu]) (by simp [unit_inv_apply v hv])⟩, rfl⟩

/-- For an invertible operator `A`, `A.prodMap 1` belongs to `pencilClass (A.prodMap 0)`. -/
theorem prodMap_one_mem_pencilClass_prodMap_zero {A : X →L[ℂ] X} (hA : IsUnit A) :
    A.prodMap (1 : X →L[ℂ] X) ∈ pencilClass (A.prodMap (0 : X →L[ℂ] X)) := by
  have hkerA : A.ker = ⊥ := ker_eq_bot_of_isUnit hA
  have hker : ∀ p : X × X, p ∈ (A.prodMap (0 : X →L[ℂ] X)).ker ↔ p.1 = 0 := fun p ↦ by
    rw [LinearMap.mem_ker, coe_coe]
    exact ⟨fun h ↦ hkerA.le (LinearMap.mem_ker.mpr (by simpa using congrArg Prod.fst h)),
      fun h ↦ Prod.ext (by simp [h]) (by simp)⟩
  refine mem_pencilClass_iff.mpr ⟨?_, 1, zero_lt_one, ?_⟩
  · ext p; simp only [Submodule.mem_map, coe_coe, hker]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ by simpa [hq] using (congrArg Prod.fst hqp).symm,
      fun hp ↦ ⟨(0, p.2), rfl, Prod.ext (by simp [hp]) rfl⟩⟩
  · rw [show A.prodMap (0 : X →L[ℂ] X) + ((1 : ℝ) : ℂ) • A.prodMap (1 : X →L[ℂ] X) =
        ((2 : ℂ) • A).prodMap (1 : X →L[ℂ] X) from
      ext fun p ↦ Prod.ext (by simp [two_smul]) (by simp)]
    exact isUnit_prodMap_of_isUnit (isUnit_smul_of_ne_zero two_ne_zero hA) isUnit_one

/-- On a nontrivial space `X`, `A.prodMap 0` is never invertible. -/
theorem not_isUnit_prodMap_zero [Nontrivial X] (A : X →L[ℂ] X) :
    ¬ IsUnit (A.prodMap (0 : X →L[ℂ] X)) := fun hunit ↦
  let ⟨x, hx⟩ := exists_ne (0 : X)
  hx (congrArg Prod.snd <| (Submodule.mem_bot _).mp <|
    ker_eq_bot_of_isUnit hunit ▸ (by simp : (0, x) ∈ (A.prodMap (0 : X →L[ℂ] X)).ker))

/-- On `X × X`, if `A` is invertible, then `generalizedAmplitude (A.prodMap 0) s ≤ π / 2`. -/
theorem generalizedAmplitude_prodMap_zero_le_pi_div_two {A : X →L[ℂ] X}
    {s : (X × X) → (X × X) → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s) (hA : IsUnit A) :
    generalizedAmplitude (A.prodMap (0 : X →L[ℂ] X)) s ≤ Real.pi / 2 :=
  (generalizedAmplitude_le_operatorAngle s (prodMap_one_mem_pencilClass_prodMap_zero hA)).trans
    (operatorAngle_le_pi_div_two_of_sub hs fun p ↦ by simp [Prod.norm_def])

private lemma isUnit_prodMapL2_of_isUnit {A B : X →L[ℂ] X} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (prodMapL2 A B) := by
  obtain ⟨u, hu⟩ := hA; obtain ⟨v, hv⟩ := hB
  exact ⟨⟨prodMapL2 A B, prodMapL2 (↑u⁻¹ : X →L[ℂ] X) (↑v⁻¹ : X →L[ℂ] X),
    ext fun p ↦ (WithLp.ext_iff 2).mpr
      (Prod.ext (by simp [unit_apply_inv u hu]) (by simp [unit_apply_inv v hv])),
    ext fun p ↦ (WithLp.ext_iff 2).mpr
      (Prod.ext (by simp [unit_inv_apply u hu]) (by simp [unit_inv_apply v hv]))⟩, rfl⟩

/-- For an invertible operator `A`, `prodMapL2 A 1` belongs to `pencilClass (prodMapL2 A 0)`. -/
theorem prodMapL2_one_mem_pencilClass_prodMapL2_zero {A : X →L[ℂ] X} (hA : IsUnit A) :
    prodMapL2 A (1 : X →L[ℂ] X) ∈ pencilClass (prodMapL2 A (0 : X →L[ℂ] X)) := by
  have hkerA : A.ker = ⊥ := ker_eq_bot_of_isUnit hA
  have hker : ∀ p : WithLp 2 (X × X),
      p ∈ (prodMapL2 A (0 : X →L[ℂ] X)).ker ↔ p.fst = 0 := fun p ↦ by
    rw [LinearMap.mem_ker, coe_coe, prodMapL2_apply, zero_apply]
    exact ⟨fun h ↦ hkerA.le (LinearMap.mem_ker.mpr (by simpa using congrArg WithLp.fst h)),
      fun h ↦ by simp [h]⟩
  refine mem_pencilClass_iff.mpr ⟨?_, 1, zero_lt_one, ?_⟩
  · ext p; simp only [Submodule.mem_map, coe_coe, prodMapL2_apply, one_apply_eq_self, hker]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ by rw [← hqp, WithLp.toLp_fst, hq, map_zero],
      fun hp ↦ ⟨WithLp.toLp 2 (0, p.snd), rfl,
        (WithLp.ext_iff 2).mpr (Prod.ext (by simp [hp]) rfl)⟩⟩
  · rw [show prodMapL2 A (0 : X →L[ℂ] X) + ((1 : ℝ) : ℂ) • prodMapL2 A (1 : X →L[ℂ] X) =
        prodMapL2 ((2 : ℂ) • A) (1 : X →L[ℂ] X) from
      ext fun p ↦ (WithLp.ext_iff 2).mpr (Prod.ext (by simp [two_smul]) (by simp))]
    exact isUnit_prodMapL2_of_isUnit (isUnit_smul_of_ne_zero two_ne_zero hA) isUnit_one

/-- On a nontrivial space `X`, `prodMapL2 A 0` is never invertible. -/
theorem not_isUnit_prodMapL2_zero [Nontrivial X] (A : X →L[ℂ] X) :
    ¬ IsUnit (prodMapL2 A (0 : X →L[ℂ] X)) := by
  intro hunit; obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have h0 : WithLp.toLp 2 ((0 : X), x) ∈ (prodMapL2 A (0 : X →L[ℂ] X)).ker := by simp
  rw [ker_eq_bot_of_isUnit hunit, Submodule.mem_bot] at h0
  exact hx (congrArg WithLp.snd h0)

/-- On `WithLp 2 (X × X)`, if `A` is invertible, `generalizedAmplitude (prodMapL2 A 0) s ≤ π / 2`.
-/
theorem generalizedAmplitude_prodMapL2_zero_le_pi_div_two {A : X →L[ℂ] X}
    {s : WithLp 2 (X × X) → WithLp 2 (X × X) → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    (hA : IsUnit A) :
    generalizedAmplitude (prodMapL2 A (0 : X →L[ℂ] X)) s ≤ Real.pi / 2 := by
  refine (generalizedAmplitude_le_operatorAngle s
    (prodMapL2_one_mem_pencilClass_prodMapL2_zero hA)).trans
    (operatorAngle_le_pi_div_two_of_sub hs fun p ↦ ?_)
  rw [show prodMapL2 A (1 : X →L[ℂ] X) p - prodMapL2 A (0 : X →L[ℂ] X) p =
      WithLp.toLp 2 ((0 : X), p.snd) from (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp))]
  simpa using WithLp.norm_snd_le (x := prodMapL2 A (1 : X →L[ℂ] X) p)

private lemma range_prodMapL2_zero_eq_ker_sndL {A : X →L[ℂ] X} (hA : IsUnit A) :
    (prodMapL2 A (0 : X →L[ℂ] X)).range = (WithLp.sndL 2 ℂ X X).ker := by
  obtain ⟨u, hu⟩ := hA; ext p
  simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe, WithLp.sndL_apply]
  refine ⟨fun ⟨q, hq⟩ ↦ by rw [← hq]; simp,
    fun hp ↦ ⟨WithLp.toLp 2 ((↑u⁻¹ : X →L[ℂ] X) p.fst, 0),
      (WithLp.ext_iff 2).mpr (Prod.ext (by simp [unit_apply_inv u hu]) (by simp [hp]))⟩⟩

private lemma ker_prodMapL2_zero_eq_ker_fstL {A : X →L[ℂ] X} (hA : IsUnit A) :
    (prodMapL2 A (0 : X →L[ℂ] X)).ker = (WithLp.fstL 2 ℂ X X).ker :=
  SetLike.ext fun p ↦ by
    rw [LinearMap.mem_ker, coe_coe, prodMapL2_apply, zero_apply, LinearMap.mem_ker, coe_coe,
      WithLp.fstL_apply]
    exact ⟨fun h ↦ (ker_eq_bot_of_isUnit hA).le
      (LinearMap.mem_ker.mpr (by simpa using congrArg WithLp.fst h)), fun h ↦ by simp [h]⟩

/-- For an invertible operator `A`, `prodMapL2 A 0` has closed range in `WithLp 2 (X × X)`. -/
theorem isClosed_range_prodMapL2_zero {A : X →L[ℂ] X} (hA : IsUnit A) :
    IsClosed ((prodMapL2 A (0 : X →L[ℂ] X)).range : Set (WithLp 2 (X × X))) :=
  range_prodMapL2_zero_eq_ker_sndL hA ▸ (WithLp.sndL 2 ℂ X X).isClosed_ker

/-- For an invertible `A`, `(prodMapL2 A 0).range` and `(prodMapL2 A 0).ker` are complemented. -/
theorem isTopCompl_range_ker_prodMapL2_zero {A : X →L[ℂ] X} (hA : IsUnit A) :
    (prodMapL2 A (0 : X →L[ℂ] X)).range.IsTopCompl (prodMapL2 A (0 : X →L[ℂ] X)).ker :=
  let P : WithLp 2 (X × X) →L[ℂ] WithLp 2 (X × X) := prodMapL2 1 0
  have hP : IsIdempotentElem P := ext fun p ↦ (WithLp.ext_iff 2).mpr
    (Prod.ext (by simp [P, mul_apply_eq_comp]) (by simp [P, mul_apply_eq_comp]))
  range_prodMapL2_zero_eq_ker_sndL hA ▸ ker_prodMapL2_zero_eq_ker_fstL hA ▸
    range_prodMapL2_zero_eq_ker_sndL (isUnit_one (M := X →L[ℂ] X)) ▸
    ker_prodMapL2_zero_eq_ker_fstL (isUnit_one (M := X →L[ℂ] X)) ▸
    ContinuousLinearMap.IsIdempotentElem.isTopCompl hP

end RemarkTwoTwoAndProd

section BilateralShiftWitness

private lemma bilateralShift_single (k : ℤ) (a : ℂ) :
    bilateralShift (lp.single 2 k a) = lp.single 2 (k + 1) a := by
  ext j
  rw [ContinuousLinearMap.bilateralShift_apply, lp.coeFn_single, lp.coeFn_single,
    Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  exacts [rfl, False.elim (h2 (sub_eq_iff_eq_add.mp h1)),
    False.elim (h1 (sub_eq_iff_eq_add.mpr h2)), rfl]

private lemma inner_eq_of_isSemiInnerProduct {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x y : H) {s : H → H → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) : s x y = ⟪y, x⟫_ℂ := by
  let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  let : IsScalarTower ℝ ℂ H := IsScalarTower.restrictScalars ℝ ℂ H
  let : NormedSpace.IsSmoothNorm H := NormedSpace.isSmoothNorm_of_innerProductSpace ℂ
  rw [hs.eq_smoothSemiInnerProduct, NormedSpace.smoothSemiInnerProduct_eq_inner]

private lemma star_mul_self_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 :=
  (by rw [RCLike.inner_apply, RCLike.star_def, mul_comm] : star z * z = ⟪z, z⟫_ℂ).trans
    ((inner_self_eq_norm_sq_to_K z).trans (by simp [hz]))

private noncomputable def wavepacket (θ : ℝ) (N : ℕ) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ∑ k ∈ Finset.Ico (0 : ℤ) (N : ℤ),
    lp.single 2 k ((-star (Complex.exp ((θ : ℂ) * Complex.I))) ^ k.toNat)

private lemma wavepacket_ratio_le_bilateralShift (θ : ℝ) (n : ℕ) :
    let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let x := wavepacket θ (n + 1)
    bilateralShift x ≠ 0 ∧ c • x ≠ 0 ∧
      RCLike.re ⟪c • x, bilateralShift x⟫_ℂ /
        (‖bilateralShift x‖ * ‖c • x‖) = -1 + 1 / ((n : ℝ) + 1) := by
  intro c x; set N := n + 1; let ω := -star c
  have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hω_norm : ‖ω‖ = 1 := by simp [ω, hc_norm]
  have hnorm_x_sq : ‖x‖ ^ 2 = (N : ℝ) := by
    have hpow := lp.norm_sum_single (E := fun _ : ℤ ↦ ℂ) (p := 2) (by norm_num)
      (fun k : ℤ ↦ ω ^ k.toNat) (Finset.Ico (0 : ℤ) (N : ℤ))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, hω_norm, one_pow,
      Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul, mul_one] at hpow
    exact hpow
  have hx_ne : x ≠ 0 := fun hx0 ↦ by simp [hx0, N] at hnorm_x_sq; linarith
  have hnorm_Ux : ‖bilateralShift x‖ = ‖x‖ := by
    rw [ContinuousLinearMap.bilateralShift_def]
    exact ContinuousLinearMap.bilateralShiftEquiv.norm_map x
  have hUx_ne : bilateralShift x ≠ 0 := fun h0 ↦
    hx_ne (norm_eq_zero.mp (by rw [← hnorm_Ux, h0, norm_zero]))
  have hUx_eq : bilateralShift x =
      ∑ k ∈ Finset.Ico (0 : ℤ) (N : ℤ), lp.single 2 (k + 1) (ω ^ k.toNat) := by
    simp only [x, wavepacket, ω, map_sum, bilateralShift_single]; rfl
  have hsin : ∀ m n : ℤ, ∀ a b : ℂ,
      ⟪(lp.single 2 m a : lp (fun _ : ℤ ↦ ℂ) 2),
        (lp.single 2 n b : lp (fun _ : ℤ ↦ ℂ) 2)⟫_ℂ = if m = n then star a * b else 0 := by
    intro m n a b; rw [lp.inner_single_left]; split_ifs with h
    · subst h; simp [RCLike.inner_apply, RCLike.star_def, mul_comm]
    · simp [lp.single_apply, Ne.symm h]
  have hinner_val : ⟪c • x, bilateralShift x⟫_ℂ = -((n : ℝ) : ℂ) := by
    rw [inner_smul_left, hUx_eq]
    simp only [x, wavepacket, ω, sum_inner, inner_sum, hsin]
    have hstep : ∀ k ∈ Finset.Ico (0 : ℤ) (N : ℤ),
        (∑ m ∈ Finset.Ico (0 : ℤ) (N : ℤ),
          if m = k + 1 then star (ω ^ m.toNat) * ω ^ k.toNat else (0 : ℂ)) =
        if k + 1 < N then -c else 0 := fun k hk ↦ by
      have hk0 : 0 ≤ k := (Finset.mem_Ico.mp hk).1
      rw [Finset.sum_ite_eq']
      split_ifs with h1 h2 h2
      · have hm : (k + 1).toNat = k.toNat + 1 := by omega
        have hp : ‖ω ^ k.toNat‖ = 1 := by simp [hω_norm]
        rw [hm, pow_succ, star_mul, mul_assoc,
          star_mul_self_eq_one_of_norm_eq_one hp, mul_one]; simp [ω]
      · exact False.elim (h2 (Finset.mem_Ico.mp h1).2)
      · exact False.elim (h1 (Finset.mem_Ico.mpr ⟨by omega, h2⟩))
      · rfl
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, ← show Finset.Ico (0 : ℤ) (n : ℤ) =
        (Finset.Ico (0 : ℤ) (N : ℤ)).filter (fun k : ℤ ↦ k + 1 < N) by
      ext k; simp only [Finset.mem_Ico, Finset.mem_filter]; omega]
    simp only [Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul,
      ← mul_assoc]
    have hcc : (starRingEnd ℂ) c * (-c) = -1 := by
      have h1 : (starRingEnd ℂ) c * c = 1 := star_mul_self_eq_one_of_norm_eq_one hc_norm
      linear_combination -h1
    rw [mul_comm ((starRingEnd ℂ) c), mul_assoc, hcc, mul_neg_one]; simp
  refine ⟨hUx_ne, smul_ne_zero (Complex.exp_ne_zero _) hx_ne, ?_⟩
  rw [show ‖bilateralShift x‖ * ‖c • x‖ = (N : ℝ) by
      rw [hnorm_Ux, norm_smul, hc_norm, one_mul, ← sq, hnorm_x_sq],
    hinner_val, show RCLike.re (-((n : ℝ) : ℂ)) = -(n : ℝ) by simp]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [N, Nat.cast_add, Nat.cast_one]; field_simp [hn1]; ring

private lemma ratio_toLp_fst_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) :
    RCLike.re ⟪WithLp.toLp 2 (v, (0 : H)), WithLp.toLp 2 (u, (0 : H))⟫_ℂ /
      (‖WithLp.toLp 2 (u, (0 : H))‖ * ‖WithLp.toLp 2 (v, (0 : H))‖) =
      RCLike.re ⟪v, u⟫_ℂ / (‖u‖ * ‖v‖) := by simp [WithLp.prod_inner_apply]

private lemma kreinRayAngle_eq_pi_of_seq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {Op : H →L[ℂ] H} {s : H → H → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s) (θ : ℝ)
    (hseq : ∀ n : ℕ, ∃ p : H, Op p ≠ 0 ∧
      (Complex.exp ((θ : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) p ≠ 0 ∧
      RCLike.re (s (Op p) ((Complex.exp ((θ : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) p)) /
        (‖Op p‖ * ‖(Complex.exp ((θ : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) p‖) ≤
        -1 + 1 / ((n : ℝ) + 1)) : kreinRayAngle Op s θ = Real.pi := by
  rw [kreinRayAngle_def, operatorAngle_eq_pi_iff hs]
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add h0)
    fun n ↦ let ⟨p, hOp, hTp, hle⟩ := hseq n; (operatorCosine_le_div_norm hs hOp hTp).trans hle)
    (operatorCosine_mem_Icc hs _ _).1

/-- For every compatible `s` on `lp (fun _ : ℤ ↦ ℂ) 2`, `kreinRayAngle` of shift is `π`. -/
theorem kreinRayAngle_bilateralShift_eq_pi
    {s : lp (fun _ : ℤ ↦ ℂ) 2 → lp (fun _ : ℤ ↦ ℂ) 2 → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) (θ : ℝ) :
    kreinRayAngle bilateralShift s θ = Real.pi := by
  refine kreinRayAngle_eq_pi_of_seq hs θ fun n ↦ ?_
  obtain ⟨hUx, hcx, hratio⟩ := wavepacket_ratio_le_bilateralShift θ n
  refine ⟨wavepacket θ (n + 1), hUx, by simpa using hcx, ?_⟩
  rw [inner_eq_of_isSemiInnerProduct _ _ hs]; simpa using hratio.le

/-- For every compatible `s` on `lp (fun _ : ℤ ↦ ℂ) 2`, `kreinAmplitude` of shift is `π`. -/
theorem kreinAmplitude_bilateralShift_eq_pi
    {s : lp (fun _ : ℤ ↦ ℂ) 2 → lp (fun _ : ℤ ↦ ℂ) 2 → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    kreinAmplitude bilateralShift s = Real.pi :=
  let ⟨θ, _, hθ⟩ := exists_mem_Icc_kreinRayAngle_eq_kreinAmplitude bilateralShift hs
  hθ ▸ kreinRayAngle_bilateralShift_eq_pi hs θ

/-- For every compatible `s` on `lp (fun _ : ℤ ↦ ℂ) 2`, `generalizedAmplitude` of shift is `0`. -/
theorem generalizedAmplitude_bilateralShift_eq_zero
    {s : lp (fun _ : ℤ ↦ ℂ) 2 → lp (fun _ : ℤ ↦ ℂ) 2 → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    generalizedAmplitude bilateralShift s = 0 :=
  (generalizedAmplitude_eq_zero_of_isUnit hs (Unitary.isUnit_coe
    (U := ⟨bilateralShift, ContinuousLinearMap.bilateralShift_mem_unitary⟩))).2.2

/-- Witness on `WithLp 2 (ℓ²(ℤ) × ℓ²(ℤ))` showing `generalizedAmplitude B s ≤ π / 2 < π =
kreinAmplitude B s` for `B := prodMapL2 bilateralShift 0`. -/
theorem bilateralShift_prodMapL2_zero_witness
    {s : WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2) →
      WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2) → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    let B := prodMapL2 bilateralShift
      (0 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
    ¬ FiniteDimensional ℂ (WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2)) ∧
      ¬ IsUnit B ∧
      IsClosed (B.range : Set (WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2))) ∧
      B.range.IsTopCompl B.ker ∧
      generalizedAmplitude B s ≤ Real.pi / 2 ∧
      kreinAmplitude B s = Real.pi ∧
      generalizedAmplitude B s < kreinAmplitude B s := by
  intro B; let H := lp (fun _ : ℤ ↦ ℂ) 2; let P := WithLp 2 (H × H)
  have hnotfd : ¬ FiniteDimensional ℂ P := fun hfd ↦ by
    let N := Module.finrank ℂ P
    let f : Fin (N + 1) → P := fun i ↦ WithLp.toLp 2 (lp.single 2 (i : ℤ) (1 : ℂ), (0 : H))
    have hli : LinearIndependent ℂ f := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h0 : ((∑ j : Fin (N + 1), g j • f j).fst : H) (i : ℤ) = 0 := by rw [hg]; rfl
      rw [show (∑ j : Fin (N + 1), g j • f j).fst =
          ∑ j : Fin (N + 1), g j • (lp.single 2 (j : ℤ) (1 : ℂ) : H) by
        rw [← WithLp.fstL_apply (p := 2) (𝕜 := ℂ), map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [f], lp.coeFn_sum, Finset.sum_apply] at h0
      simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at h0
      simp_rw [show ∀ c : Fin (N + 1), ((i : ℤ) = (c : ℤ)) ↔ (i = c) from
        fun c ↦ by simp [Fin.ext_iff]] at h0
      simpa using h0
    have hcard := hli.fintype_card_le_finrank; simp only [Fintype.card_fin] at hcard; omega
  have hnontriv : Nontrivial H := ⟨⟨lp.single 2 (0 : ℤ) (1 : ℂ), 0, fun h0 ↦ by
    simpa using congrArg (fun x : H ↦ x 0) h0⟩⟩
  have hU : IsUnit bilateralShift :=
    Unitary.isUnit_coe (U := ⟨bilateralShift, ContinuousLinearMap.bilateralShift_mem_unitary⟩)
  have hgen : generalizedAmplitude B s ≤ Real.pi / 2 :=
    generalizedAmplitude_prodMapL2_zero_le_pi_div_two hs hU
  have hkrein_ray : ∀ θ : ℝ, kreinRayAngle B s θ = Real.pi := fun θ ↦
    kreinRayAngle_eq_pi_of_seq hs θ fun n ↦ by
      obtain ⟨hUx, hcx, hratio⟩ := wavepacket_ratio_le_bilateralShift θ n
      let c := Complex.exp ((θ : ℂ) * Complex.I); let x := wavepacket θ (n + 1)
      let p : P := WithLp.toLp 2 (x, 0)
      have hBp : B p = WithLp.toLp 2 (bilateralShift x, 0) := by simp [B, p]
      have hTp : (c • (1 : P →L[ℂ] P)) p = WithLp.toLp 2 (c • x, 0) := by
        rw [smul_apply, one_apply_eq_self, ← WithLp.toLp_smul]; simp
      refine ⟨p,
        fun h0 ↦ hUx (by have := congrArg WithLp.fst h0; rwa [hBp, WithLp.toLp_fst] at this),
        fun h0 ↦ hcx (by have := congrArg WithLp.fst h0; rwa [hTp, WithLp.toLp_fst] at this),
        by rw [inner_eq_of_isSemiInnerProduct _ _ hs, hBp, hTp, ratio_toLp_fst_zero, hratio]⟩
  obtain ⟨θ, _, hθ⟩ := exists_mem_Icc_kreinRayAngle_eq_kreinAmplitude B hs
  have hkrein : kreinAmplitude B s = Real.pi := hθ ▸ hkrein_ray θ
  exact ⟨hnotfd, @not_isUnit_prodMapL2_zero _ _ _ hnontriv _,
    isClosed_range_prodMapL2_zero hU, isTopCompl_range_ker_prodMapL2_zero hU,
    hgen, hkrein, by rw [hkrein]; exact hgen.trans_lt (half_lt_self Real.pi_pos)⟩

end BilateralShiftWitness

end Papers.arxiv_2301_08471
