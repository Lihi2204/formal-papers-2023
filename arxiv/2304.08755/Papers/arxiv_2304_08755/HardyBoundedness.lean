module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zhanpeng Gu, Dunyan Yan, Zhongci
   Hang, "Sharp bounds for a class of integral operators in weighted-type spaces on Heisenberg
   group", arXiv:2304.08755, https://arxiv.org/abs/2304.08755. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08755.RadialBallIntegral

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Boundedness Characterization and Gamma Formula for the $m$-Linear Hardy Operator

Formalization of Section 3 Corollary 1 and Cases 1–3
(`\label{case1}`–`\label{case3}`) of `main.tex`
(lines 268–273, 302–357), proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Integrability characterization & Gamma evaluation**: `integrableOn_hardySharpConst_iff`,
   `hardySharpConst_eq_gamma`, `hardySharpConst_one`, and `hardySharpConst_two`.
2. **Boundedness characterization (Corollary 1)**:
   `heisenbergMultilinearHardyOp_bounded_iff` and
   `heisenbergMultilinearHardyOp_bounded_iff_integrable`.
3. **Unit ball volume discrepancy (`n = 1`)**:
   `unitKoranyiBallVol_real_one_ne_paperUnitBallVolFormula_one`.
-/

namespace Papers.arxiv_2304_08755

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

public section

section BoundednessHelpers

private theorem finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private theorem continuous_koranyiNorm {n : ℕ} :
    Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) := by
  have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist η 1 := by
    ext η
    rw [HeisenbergGroupN.dist_one_right]
  rw [heq]
  exact continuous_id.dist continuous_const

private instance instSigmaFiniteVolumeHeisenberg (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) where
  out' := ⟨⟨fun k : ℕ ↦ Metric.closedBall (1 : HeisenbergGroupN n) (k : ℝ),
    fun _ ↦ Set.mem_univ _,
    fun k ↦ by
      rw [HeisenbergGroupN.volume_closedBall_eq (1 : HeisenbergGroupN n) (Nat.cast_nonneg k)]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        (HeisenbergGroupN.unitKoranyiBallVol_lt_top n).ne ENNReal.ofReal_ne_top),
    Metric.iUnion_closedBall_nat (1 : HeisenbergGroupN n)⟩⟩

private noncomputable def truncExtremalFun (n : ℕ) (α ε : ℝ)
    (η : HeisenbergGroupN n) : ℝ := by
  classical
  exact if ε < HeisenbergGroupN.koranyiNorm η then HeisenbergGroupN.koranyiNorm η ^ (-α) else 0

private theorem memHeisenbergWeightedInfty_truncExtremalFun (n : ℕ) (α : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    MemHeisenbergWeightedInfty n α (truncExtremalFun n α ε) := by
  classical
  have hmeas : Measurable (truncExtremalFun n α ε) := by
    change Measurable fun η : HeisenbergGroupN n ↦
      if ε < HeisenbergGroupN.koranyiNorm η then HeisenbergGroupN.koranyiNorm η ^ (-α) else 0
    exact Measurable.ite
      ((isOpen_lt continuous_const continuous_koranyiNorm).measurableSet)
      (continuous_koranyiNorm.measurable.pow_const (-α))
      measurable_const
  rw [memHeisenbergWeightedInfty_iff]
  refine ⟨hmeas.aemeasurable.aestronglyMeasurable, ?_⟩
  have hess : essSup (fun η : HeisenbergGroupN n ↦
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ α *
        |truncExtremalFun n α ε η|)) volume ≤ 1 := by
    refine essSup_le_of_ae_le 1 (Eventually.of_forall fun η ↦ ?_)
    dsimp only [truncExtremalFun]
    split_ifs with hlt
    · have hpos : 0 < HeisenbergGroupN.koranyiNorm η := hε.trans_lt hlt
      rw [abs_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos,
        add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    · simp
  exact hess.trans_lt ENNReal.one_lt_top

private theorem heisenbergWeightedNorm_truncExtremalFun_le (n : ℕ) (α : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    heisenbergWeightedNorm n α (truncExtremalFun n α ε) ≤ 1 := by
  classical
  refine heisenbergWeightedNorm_le_of_ae zero_le_one (Eventually.of_forall fun η ↦ ?_)
  dsimp only [truncExtremalFun]
  split_ifs with hlt
  · have hpos : 0 < HeisenbergGroupN.koranyiNorm η := hε.trans_lt hlt
    rw [abs_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos,
      add_neg_cancel, Real.rpow_zero]
  · simp

private theorem volume_koranyiShell_pos {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ≥0∞) < volume {x : HeisenbergGroupN n |
      1 < HeisenbergGroupN.koranyiNorm x ∧ HeisenbergGroupN.koranyiNorm x < 2} := by
  have hpre : {x : HeisenbergGroupN n |
      1 < HeisenbergGroupN.koranyiNorm x ∧ HeisenbergGroupN.koranyiNorm x < 2} =
      (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) ⁻¹' Set.Ioo 1 2 := rfl
  rw [hpre, ← Measure.map_apply continuous_koranyiNorm.measurable measurableSet_Ioo,
    map_koranyiNorm_volume hn, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.Ioo_inter_Ioi, max_eq_left zero_le_one]
  have hlow : ENNReal.ofReal (sphereMeasureFormula n * 1 ^ (2 * n + 1)) *
      volume (Set.Ioo (1 : ℝ) 2) ≤
      ∫⁻ r in Set.Ioo (1 : ℝ) 2,
        ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1)) := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ zero_le_one hr.1.le _) (sphereMeasureFormula_pos hn).le)
  have hpos1 : (0 : ℝ≥0∞) < ENNReal.ofReal (sphereMeasureFormula n * 1 ^ (2 * n + 1)) :=
    ENNReal.ofReal_pos.mpr (mul_pos (sphereMeasureFormula_pos hn) (by positivity))
  have hpos2 : (0 : ℝ≥0∞) < volume (Set.Ioo (1 : ℝ) 2) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  exact lt_of_lt_of_le (ENNReal.mul_pos hpos1.ne' hpos2.ne') hlow

end BoundednessHelpers

/-- Integrability characterization (`\label{main_23}`, lines 260, 269):
for `1 ≤ n`, `1 ≤ m`, and `α : Fin m → ℝ`, the product kernel
`y ↦ ∏_{i=1}^m |y_i|_h^{-α_i}` is integrable on the unit product Korányi ball
`{|(y_1, ..., y_m)|_h < 1}` if and only if `α_i < Q` (`Q = 2n + 2`) for every `i`. -/
theorem integrableOn_hardySharpConst_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (α : Fin m → ℝ) :
    IntegrableOn (fun y : Fin m → HeisenbergGroupN n ↦
      ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))
      {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < 1} volume ↔
      ∀ i : Fin m, α i < homDim n := by
  have hmeas : Measurable (fun y : Fin m → HeisenbergGroupN n ↦
      ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (continuous_koranyiNorm.comp (continuous_apply i)).measurable.pow_const (-α i)
  have hnn : 0 ≤ᵐ[volume.restrict {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < 1}]
      fun y : Fin m → HeisenbergGroupN n ↦
        ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i) :=
    Eventually.of_forall fun y ↦ Finset.prod_nonneg fun i _ ↦
      Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg (y i)) _
  constructor
  · intro hint
    have hlt : (∫⁻ y : Fin m → HeisenbergGroupN n in {y | prodKoranyiNorm y < 1},
        ENNReal.ofReal (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))) < ⊤ := by
      rw [← hasFiniteIntegral_iff_ofReal hnn]
      exact hint.hasFiniteIntegral
    rw [lintegral_hardyIntegrand_eq_radialBallLintegral hn α] at hlt
    have hω_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (sphereMeasureFormula n ^ m) :=
      ENNReal.ofReal_pos.mpr (pow_pos (sphereMeasureFormula_pos hn) m)
    have hrad_lt : radialBallLintegral m (fun i ↦ homDim n - α i) 1 < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hω_pos.ne'] at hlt
      exact lt_irrefl ⊤ hlt
    have hpos := radialBallLintegral_lt_top_imp_pos hm (fun i ↦ homDim n - α i) hrad_lt
    intro i
    linarith [hpos i]
  · intro hα_lt
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_hardyIntegrand_eq_radialBallLintegral hn α,
      radialBallLintegral_eq hm (fun i ↦ homDim n - α i) (fun i ↦ sub_pos.mpr (hα_lt i))]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Exact Gamma-function formula for `𝒜_m^h` (`arXiv:2304.08755v1`, Section 3, lines 271, 350)**:
For `1 ≤ n`, `1 ≤ m`, and `α_i < Q` (`Q = 2n + 2`, `i = 1, ..., m`),
`𝒜_m^h = (2 Q^m) / (2^m (m Q - ∑_i α_i)) · (∏_i Γ(Q/2 - α_i/2)) / Γ(m Q / 2 - (∑_i α_i) / 2)`. -/
theorem hardySharpConst_eq_gamma {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα_lt : ∀ i : Fin m, α i < homDim n) :
    hardySharpConst n m α =
      (2 * homDim n ^ m) / (2 ^ m * ((m : ℝ) * homDim n - ∑ i : Fin m, α i)) *
        (∏ i : Fin m, Real.Gamma (homDim n / 2 - α i / 2)) /
          Real.Gamma ((m : ℝ) * homDim n / 2 - (∑ i : Fin m, α i) / 2) := by
  let β : Fin m → ℝ := fun i ↦ homDim n - α i
  have hβ_pos : ∀ i : Fin m, 0 < β i := fun i ↦ sub_pos.mpr (hα_lt i)
  have hnn : 0 ≤ᵐ[volume.restrict {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < 1}]
      fun y : Fin m → HeisenbergGroupN n ↦
        ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i) :=
    Eventually.of_forall fun y ↦ Finset.prod_nonneg fun i _ ↦
      Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg (y i)) _
  let g : (Fin m → HeisenbergGroupN n) → ℝ :=
    fun y ↦ ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)
  have hg_meas : Measurable g :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (continuous_koranyiNorm.comp (continuous_apply (i : Fin m))).measurable.pow_const (-α i)
  rw [hardySharpConst_def, integral_eq_lintegral_of_nonneg_ae hnn hg_meas.aestronglyMeasurable,
    lintegral_hardyIntegrand_eq_radialBallLintegral hn α,
    radialBallLintegral_eq hm (fun i ↦ homDim n - α i) hβ_pos,
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (sphereMeasureFormula_pos hn).le m),
    ENNReal.toReal_ofReal (by
      have hprod_pos : 0 < ∏ i : Fin m, Real.Gamma (β i / 2) :=
        Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (by have := hβ_pos i; positivity)
      have hsum_pos : 0 < ∑ i : Fin m, β i := by
        have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
          have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
          exact Finset.univ_nonempty
        exact Finset.sum_pos (fun i _ ↦ hβ_pos i) hne
      have hG_pos : 0 < Real.Gamma ((∑ i : Fin m, β i) / 2 + 1) :=
        Real.Gamma_pos_of_pos (by positivity)
      positivity)]
  have hsum_β : ∑ i : Fin m, β i = (m : ℝ) * homDim n - ∑ i : Fin m, α i := by
    simp only [β, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hS_pos : 0 < (m : ℝ) * homDim n - ∑ i : Fin m, α i := by
    rw [← hsum_β]
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
      have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      exact Finset.univ_nonempty
    exact Finset.sum_pos (fun i _ ↦ hβ_pos i) hne
  have hGamma_shift : Real.Gamma ((∑ i : Fin m, β i) / 2 + 1) =
      (((m : ℝ) * homDim n - ∑ i : Fin m, α i) / 2) *
        Real.Gamma ((m : ℝ) * homDim n / 2 - (∑ i : Fin m, α i) / 2) := by
    rw [hsum_β]
    have h := Real.Gamma_add_one
      (by positivity : ((m : ℝ) * homDim n - ∑ i : Fin m, α i) / 2 ≠ 0)
    have heq2 : ((m : ℝ) * homDim n - ∑ i : Fin m, α i) / 2 =
        (m : ℝ) * homDim n / 2 - (∑ i : Fin m, α i) / 2 := by ring
    rw [← heq2]
    exact h
  have hprod_Γ : (∏ i : Fin m, Real.Gamma (β i / 2)) =
      ∏ i : Fin m, Real.Gamma (homDim n / 2 - α i / 2) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    dsimp only [β]
    ring
  rw [hGamma_shift, hprod_Γ, sphereMeasureFormula_def, mul_pow]
  have hvol_ne : unitBallVolFormula n ^ m ≠ 0 :=
    pow_ne_zero m (unitBallVolFormula_pos hn).ne'
  have hG_ne : Real.Gamma ((m : ℝ) * homDim n / 2 - (∑ i : Fin m, α i) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos
      (by linarith : 0 < (m : ℝ) * homDim n / 2 - (∑ i : Fin m, α i) / 2)).ne'
  field_simp [hvol_ne, hS_pos.ne', hG_ne]

/-- **Case 1 (`m = 1`, line 321)**:
For `1 ≤ n` and `α_0 < Q` (`Q = 2n + 2`), `𝒜_1^h = Q / (Q - α_0)`. -/
theorem hardySharpConst_one {n : ℕ} (hn : 1 ≤ n) (α : Fin 1 → ℝ)
    (hα : α 0 < homDim n) :
    hardySharpConst n 1 α = homDim n / (homDim n - α 0) := by
  rw [hardySharpConst_eq_gamma hn le_rfl (fun i ↦ by fin_cases i; exact hα)]
  simp only [Nat.cast_one, one_mul, pow_one, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Finset.prod_singleton]
  have hG_ne : Real.Gamma (homDim n / 2 - α 0 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith : 0 < homDim n / 2 - α 0 / 2)).ne'
  have hsub_ne : homDim n - α 0 ≠ 0 := (sub_pos.mpr hα).ne'
  field_simp [hG_ne, hsub_ne]

/-- **Case 2 (`m = 2`, line 338)**:
For `1 ≤ n` and `α_0, α_1 < Q` (`Q = 2n + 2`),
`𝒜_2^h = Q^2 / (2 (2 Q - (α_0 + α_1))) · Γ(Q/2 - α_0/2) Γ(Q/2 - α_1/2) / Γ(Q - (α_0 + α_1)/2)`. -/
theorem hardySharpConst_two {n : ℕ} (hn : 1 ≤ n) (α : Fin 2 → ℝ)
    (hα : ∀ i : Fin 2, α i < homDim n) :
    hardySharpConst n 2 α =
      homDim n ^ 2 / (2 * (2 * homDim n - (α 0 + α 1))) *
        (Real.Gamma (homDim n / 2 - α 0 / 2) * Real.Gamma (homDim n / 2 - α 1 / 2)) /
          Real.Gamma (homDim n - (α 0 + α 1) / 2) := by
  rw [hardySharpConst_eq_gamma hn (by decide : 1 ≤ 2) hα, Fin.prod_univ_two, Fin.sum_univ_two]
  have heq_arg : (2 : ℝ) * homDim n / 2 - (α 0 + α 1) / 2 = homDim n - (α 0 + α 1) / 2 := by
    ring
  have hG_ne : Real.Gamma (homDim n - (α 0 + α 1) / 2) ≠ 0 := by
    have h0 := hα 0
    have h1 := hα 1
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsub_ne : 2 * homDim n - (α 0 + α 1) ≠ 0 := by
    have h0 := hα 0
    have h1 := hα 1
    linarith
  push_cast
  rw [heq_arg]
  norm_num
  field_simp [hG_ne, hsub_ne]
  ring

/-- **Corollary 1 (`arXiv:2304.08755v1`, Section 3, lines 268–273)**:
For `1 ≤ n`, `1 ≤ m`, and `0 < α_i` (`i = 1, ..., m`), the $m$-linear Hardy operator `𝔇_m^h` is
bounded from `∏_{i=1}^m H^\infty_{\alpha_i}(\mathbb{H}^n)` to `H^\infty_\alpha(\mathbb{H}^n)`
(`α = ∑_{i=1}^m α_i`) if and only if `α_i < Q` (`Q = 2n + 2`) for every `i`. Moreover, whenever
`∀ i, α_i < Q`, its sharp operator norm equals
`𝒜_m^h = (2 Q^m) / (2^m (m Q - ∑_i α_i)) · (∏_i Γ(Q/2 - α_i/2)) / Γ(m Q / 2 - (∑_i α_i) / 2)`. -/
theorem heisenbergMultilinearHardyOp_bounded_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) :
    ((∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Fin m → HeisenbergGroupN n → ℝ,
        (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i)) →
          MemHeisenbergWeightedInfty n (∑ i : Fin m, α i)
            (heisenbergMultilinearHardyOp m f) ∧
          heisenbergWeightedNorm n (∑ i : Fin m, α i)
            (heisenbergMultilinearHardyOp m f) ≤
            C * ∏ i : Fin m, heisenbergWeightedNorm n (α i) (f i)) ↔
      ∀ i : Fin m, α i < homDim n) ∧
    ((∀ i : Fin m, α i < homDim n) →
      sSup { r : ℝ | ∃ f : Fin m → HeisenbergGroupN n → ℝ,
        (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i) ∧
          heisenbergWeightedNorm n (α i) (f i) = 1) ∧
        r = heisenbergWeightedNorm n (∑ i : Fin m, α i)
          (heisenbergMultilinearHardyOp m f) } =
        (2 * homDim n ^ m) / (2 ^ m * ((m : ℝ) * homDim n - ∑ i : Fin m, α i)) *
          (∏ i : Fin m, Real.Gamma (homDim n / 2 - α i / 2)) /
            Real.Gamma ((m : ℝ) * homDim n / 2 - (∑ i : Fin m, α i) / 2)) := by
  refine ⟨?_, fun hα_lt ↦ ?_⟩
  · constructor
    · rintro ⟨C, hC_nonneg, hC⟩
      rw [← integrableOn_hardySharpConst_iff hn hm α]
      let S_1 : Set (Fin m → HeisenbergGroupN n) := {y | prodKoranyiNorm y < 1}
      have hS_1 : MeasurableSet S_1 := measurableSet_prodKoranyiNorm_lt 1
      let Shell : Set (HeisenbergGroupN n) :=
        {x | 1 < HeisenbergGroupN.koranyiNorm x ∧ HeisenbergGroupN.koranyiNorm x < 2}
      have hShell_meas : MeasurableSet Shell :=
        (isOpen_lt continuous_const continuous_koranyiNorm).measurableSet.inter
          (isOpen_lt continuous_koranyiNorm continuous_const).measurableSet
      let M : ℝ := C * (unitBallVolFormula n ^ m * (2 : ℝ) ^ (m * homDim n))
      have hM_nonneg : 0 ≤ M := by
        have := unitBallVolFormula_pos hn
        positivity
      have htrunc_bound : ∀ k : ℕ,
          (∫⁻ y : Fin m → HeisenbergGroupN n in S_1,
            ENNReal.ofReal
              (∏ i : Fin m, truncExtremalFun n (α i) (1 / (k + 2 : ℝ)) (y i))) ≤
            ENNReal.ofReal M := by
        intro k
        let ε : ℝ := 1 / (k + 2 : ℝ)
        have hε_pos : 0 < ε := by positivity
        let f_k : Fin m → HeisenbergGroupN n → ℝ := fun i ↦ truncExtremalFun n (α i) ε
        have hf_k_mem : ∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f_k i) :=
          fun i ↦ memHeisenbergWeightedInfty_truncExtremalFun n (α i) hε_pos.le
        have hbound_k := (hC f_k hf_k_mem).2
        have hnorm_prod_le :
            (∏ i : Fin m, heisenbergWeightedNorm n (α i) (f_k i)) ≤ 1 := by
          calc (∏ i : Fin m, heisenbergWeightedNorm n (α i) (f_k i))
              ≤ ∏ _i : Fin m, (1 : ℝ) :=
                finset_prod_le_prod_nonneg Finset.univ
                  (fun i _ ↦ heisenbergWeightedNorm_nonneg n (α i) (f_k i))
                  (fun i _ ↦ heisenbergWeightedNorm_truncExtremalFun_le n (α i) hε_pos.le)
            _ = 1 := Finset.prod_const_one
        have hop_norm_le :
            heisenbergWeightedNorm n (∑ i : Fin m, α i)
              (heisenbergMultilinearHardyOp m f_k) ≤ C :=
          hbound_k.trans (by nlinarith)
        have hae := ae_mul_abs_le_heisenbergWeightedNorm (hC f_k hf_k_mem).1
        have hae_shell : ∀ᵐ x : HeisenbergGroupN n ∂(volume.restrict Shell),
            HeisenbergGroupN.koranyiNorm x ^ (∑ i : Fin m, α i) *
              |heisenbergMultilinearHardyOp m f_k x| ≤ C := by
          refine ae_restrict_of_ae ?_
          filter_upwards [hae] with x hx
          exact hx.trans hop_norm_le
        have hne_zero : (volume.restrict Shell) ≠ 0 := by
          rw [Ne, Measure.restrict_eq_zero]
          exact (volume_koranyiShell_pos hn).ne'
        have : (ae (volume.restrict Shell)).NeBot := ae_neBot.mpr hne_zero
        obtain ⟨x₀, hx₀_ae, hx₀_mem⟩ :=
          (hae_shell.and (ae_restrict_mem hShell_meas)).exists
        have hx₀_ne : x₀ ≠ 1 := by
          intro h1
          have hlt1 : 1 < HeisenbergGroupN.koranyiNorm (1 : HeisenbergGroupN n) := h1 ▸ hx₀_mem.1
          rw [HeisenbergGroupN.koranyiNorm_one] at hlt1
          linarith
        have hx₀_gt1 : 1 < HeisenbergGroupN.koranyiNorm x₀ := hx₀_mem.1
        have hx₀_lt2 : HeisenbergGroupN.koranyiNorm x₀ < 2 := hx₀_mem.2
        let S_x₀ : Set (Fin m → HeisenbergGroupN n) :=
          {y | prodKoranyiNorm y < HeisenbergGroupN.koranyiNorm x₀}
        have hS_x₀ : MeasurableSet S_x₀ := measurableSet_prodKoranyiNorm_lt _
        have hS1_sub : S_1 ⊆ S_x₀ := fun y (hy : prodKoranyiNorm y < 1) ↦ hy.trans hx₀_gt1
        have hfin_vol : volume S_x₀ < ⊤ := by
          let Box : Set (Fin m → HeisenbergGroupN n) :=
            Set.univ.pi fun _ : Fin m ↦ Metric.closedBall (1 : HeisenbergGroupN n) 2
          have hsub_box : S_x₀ ⊆ Box := by
            intro y hy
            simp only [Box, Set.mem_pi, Set.mem_univ, forall_true_left, Metric.mem_closedBall,
              HeisenbergGroupN.dist_one_right]
            intro i
            have hsq_le : HeisenbergGroupN.koranyiNorm (y i) ^ 2 ≤
                ∑ j : Fin m, HeisenbergGroupN.koranyiNorm (y j) ^ 2 :=
              Finset.single_le_sum
                (f := fun j ↦ HeisenbergGroupN.koranyiNorm (y j) ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
            have hlt_sq : ∑ j : Fin m, HeisenbergGroupN.koranyiNorm (y j) ^ 2 < 2 ^ 2 := by
              have hlt1 := (prodKoranyiNorm_lt_iff y (by positivity)).mp hy
              nlinarith [HeisenbergGroupN.koranyiNorm_nonneg x₀]
            nlinarith [HeisenbergGroupN.koranyiNorm_nonneg (y i)]
          refine (measure_mono hsub_box).trans_lt ?_
          rw [show (volume : Measure (Fin m → HeisenbergGroupN n)) =
            Measure.pi (fun _ ↦ volume) from rfl, Measure.pi_pi]
          exact ENNReal.prod_lt_top fun _ _ ↦ by
            rw [HeisenbergGroupN.volume_closedBall_eq (1 : HeisenbergGroupN n) zero_le_two]
            exact ENNReal.mul_lt_top (HeisenbergGroupN.unitKoranyiBallVol_lt_top n)
              ENNReal.ofReal_lt_top
        have hfk_nonneg : ∀ y : Fin m → HeisenbergGroupN n, 0 ≤ ∏ i : Fin m, f_k i (y i) := by
          intro y
          refine Finset.prod_nonneg fun i _ ↦ ?_
          dsimp only [f_k, truncExtremalFun]
          split_ifs
          · exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
          · exact le_rfl
        have hfk_meas : Measurable (fun y : Fin m → HeisenbergGroupN n ↦
            ∏ i : Fin m, f_k i (y i)) := by
          classical
          refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
          change Measurable fun y : Fin m → HeisenbergGroupN n ↦
            if ε < HeisenbergGroupN.koranyiNorm (y i) then
              HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)
            else 0
          exact Measurable.ite
            ((isOpen_lt continuous_const
              (continuous_koranyiNorm.comp (continuous_apply i))).measurableSet)
            ((continuous_koranyiNorm.comp (continuous_apply i)).measurable.pow_const (-α i))
            measurable_const
        have hfk_bdd : ∀ y : Fin m → HeisenbergGroupN n,
            ‖∏ i : Fin m, f_k i (y i)‖ ≤ ∏ i : Fin m, ε ^ (-α i) := by
          intro y
          rw [Real.norm_eq_abs, abs_of_nonneg (hfk_nonneg y)]
          refine finset_prod_le_prod_nonneg Finset.univ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
          · dsimp only [f_k, truncExtremalFun]
            split_ifs
            · exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
            · exact le_rfl
          · dsimp only [f_k, truncExtremalFun]
            split_ifs with hlt
            · exact Real.rpow_le_rpow_of_nonpos hε_pos hlt.le (by linarith [hα_pos i])
            · exact Real.rpow_nonneg hε_pos.le _
        have hfk_int_Sx0 : IntegrableOn (fun y : Fin m → HeisenbergGroupN n ↦
            ∏ i : Fin m, f_k i (y i)) S_x₀ volume := by
          have : Fact (volume S_x₀ < ⊤) := ⟨hfin_vol⟩
          exact Integrable.of_bound hfk_meas.aestronglyMeasurable
            (∏ i : Fin m, ε ^ (-α i)) (Eventually.of_forall hfk_bdd)
        have hfk_int_S1 : IntegrableOn (fun y : Fin m → HeisenbergGroupN n ↦
            ∏ i : Fin m, f_k i (y i)) S_1 volume :=
          hfk_int_Sx0.mono_set hS1_sub
        have hint_mono : (∫ y in S_1, ∏ i : Fin m, f_k i (y i)) ≤
            ∫ y in S_x₀, ∏ i : Fin m, f_k i (y i) :=
          setIntegral_mono_set hfk_int_Sx0 (Eventually.of_forall hfk_nonneg)
            hS1_sub.eventuallySubset
        have hop_x0_nonneg : 0 ≤ heisenbergMultilinearHardyOp m f_k x₀ := by
          rw [heisenbergMultilinearHardyOp_of_ne_one m f_k hx₀_ne]
          have := unitBallVolFormula_pos hn
          exact mul_nonneg (by positivity)
            (setIntegral_nonneg hS_x₀ fun y _ ↦ hfk_nonneg y)
        rw [abs_of_nonneg hop_x0_nonneg,
          heisenbergMultilinearHardyOp_of_ne_one m f_k hx₀_ne] at hx₀_ae
        have hweight_ge : 1 ≤ HeisenbergGroupN.koranyiNorm x₀ ^ (∑ i : Fin m, α i) := by
          have hsum_nonneg : 0 ≤ ∑ i : Fin m, α i :=
            Finset.sum_nonneg fun i _ ↦ (hα_pos i).le
          exact Real.one_le_rpow hx₀_gt1.le hsum_nonneg
        have hdenom_le : unitBallVolFormula n ^ m *
            HeisenbergGroupN.koranyiNorm x₀ ^ (m * homDim n) ≤
            unitBallVolFormula n ^ m * (2 : ℝ) ^ (m * homDim n) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (unitBallVolFormula_pos hn).le m)
          exact Real.rpow_le_rpow (HeisenbergGroupN.koranyiNorm_nonneg x₀) hx₀_lt2.le
            (mul_nonneg (Nat.cast_nonneg m) (homDim_pos n).le)
        have hdenom_pos : 0 < unitBallVolFormula n ^ m *
            HeisenbergGroupN.koranyiNorm x₀ ^ (m * homDim n) := by
          have := unitBallVolFormula_pos hn
          positivity
        have hint_S1_le : (∫ y in S_1, ∏ i : Fin m, f_k i (y i)) ≤ M := by
          have h1 : (1 / (unitBallVolFormula n ^ m *
              HeisenbergGroupN.koranyiNorm x₀ ^ (m * homDim n))) *
              (∫ y in S_1, ∏ i : Fin m, f_k i (y i)) ≤ C := by
            calc (1 / (unitBallVolFormula n ^ m *
                  HeisenbergGroupN.koranyiNorm x₀ ^ (m * homDim n))) *
                  (∫ y in S_1, ∏ i : Fin m, f_k i (y i))
                ≤ (1 / (unitBallVolFormula n ^ m *
                    HeisenbergGroupN.koranyiNorm x₀ ^ (m * homDim n))) *
                    (∫ y in S_x₀, ∏ i : Fin m, f_k i (y i)) :=
                  mul_le_mul_of_nonneg_left hint_mono (by positivity)
              _ = 1 * ((1 / (unitBallVolFormula n ^ m *
                    HeisenbergGroupN.koranyiNorm x₀ ^ (m * homDim n))) *
                    (∫ y in S_x₀, ∏ i : Fin m, f_k i (y i))) :=
                  (one_mul _).symm
              _ ≤ HeisenbergGroupN.koranyiNorm x₀ ^ (∑ i : Fin m, α i) *
                    ((1 / (unitBallVolFormula n ^ m *
                      HeisenbergGroupN.koranyiNorm x₀ ^ (m * homDim n))) *
                      (∫ y in S_x₀, ∏ i : Fin m, f_k i (y i))) :=
                  mul_le_mul_of_nonneg_right hweight_ge
                    (mul_nonneg (by positivity)
                      (setIntegral_nonneg hS_x₀ fun y _ ↦ hfk_nonneg y))
              _ ≤ C := hx₀_ae
          have h2 : (∫ y in S_1, ∏ i : Fin m, f_k i (y i)) ≤
              C * (unitBallVolFormula n ^ m *
                HeisenbergGroupN.koranyiNorm x₀ ^ (m * homDim n)) := by
            rwa [one_div, inv_mul_le_iff₀ hdenom_pos, mul_comm] at h1
          exact h2.trans (mul_le_mul_of_nonneg_left hdenom_le hC_nonneg)
        rw [← ofReal_integral_eq_lintegral_ofReal hfk_int_S1 (Eventually.of_forall hfk_nonneg)]
        exact ENNReal.ofReal_le_ofReal hint_S1_le
      have hmono_sup : ∀ᵐ y : Fin m → HeisenbergGroupN n ∂(volume.restrict S_1),
          (⨆ k : ℕ, ENNReal.ofReal
            (∏ i : Fin m, truncExtremalFun n (α i) (1 / (k + 2 : ℝ)) (y i))) =
            ENNReal.ofReal (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) := by
        have hae_ne1 : ∀ᵐ y : Fin m → HeisenbergGroupN n ∂volume, ∀ i : Fin m, y i ≠ 1 := by
          rw [ae_all_iff]
          intro i
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ HeisenbergGroupN n) i
          have he : MeasurePreserving e volume volume :=
            volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ HeisenbergGroupN n) i
          have hpre : {y : Fin (m' + 1) → HeisenbergGroupN n | ¬y i ≠ 1} =
              e ⁻¹' ({1} ×ˢ Set.univ) := by
            ext y
            simp [e, MeasurableEquiv.piFinSuccAbove_apply]
          rw [ae_iff, hpre, ← e.map_apply, he.map_eq, Measure.volume_eq_prod,
            Measure.prod_prod, measure_singleton, zero_mul]
        filter_upwards [ae_restrict_of_ae hae_ne1] with y hy
        refine le_antisymm ?_ ?_
        · refine iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_
          refine finset_prod_le_prod_nonneg Finset.univ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
          · dsimp only [truncExtremalFun]
            split_ifs
            · exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
            · exact le_rfl
          · dsimp only [truncExtremalFun]
            split_ifs
            · exact le_rfl
            · exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
        · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
          have hmin_pos : 0 < Finset.univ.inf' hne
              (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i)) := by
            rw [Finset.lt_inf'_iff]
            intro i _
            exact lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg (y i))
              (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp (hy i)))
          obtain ⟨k, hk⟩ := exists_nat_gt
            ((Finset.univ.inf' hne
              (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i)))⁻¹)
          have hk_lt : ∀ i : Fin m,
              (1 / (k + 2 : ℝ)) < HeisenbergGroupN.koranyiNorm (y i) := by
            intro i
            have hle_i : Finset.univ.inf' hne
                (fun j : Fin m ↦ HeisenbergGroupN.koranyiNorm (y j)) ≤
                HeisenbergGroupN.koranyiNorm (y i) :=
              Finset.inf'_le _ (Finset.mem_univ i)
            have hk_pos : (0 : ℝ) < k + 2 := by positivity
            have hinv : (1 / (k + 2 : ℝ)) <
                Finset.univ.inf' hne
                  (fun j : Fin m ↦ HeisenbergGroupN.koranyiNorm (y j)) := by
              rw [one_div, inv_lt_comm₀ hk_pos hmin_pos]
              linarith
            exact hinv.trans_le hle_i
          have heq_k : (∏ i : Fin m,
              truncExtremalFun n (α i) (1 / (k + 2 : ℝ)) (y i)) =
              ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            dsimp only [truncExtremalFun]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (hk_lt i) h
          calc ENNReal.ofReal (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))
              = ENNReal.ofReal (∏ i : Fin m,
                  truncExtremalFun n (α i) (1 / (k + 2 : ℝ)) (y i)) := by rw [heq_k]
            _ ≤ ⨆ k' : ℕ, ENNReal.ofReal
                  (∏ i : Fin m, truncExtremalFun n (α i) (1 / (k' + 2 : ℝ)) (y i)) :=
                le_iSup (fun k' : ℕ ↦ ENNReal.ofReal
                  (∏ i : Fin m, truncExtremalFun n (α i) (1 / (k' + 2 : ℝ)) (y i))) k
      have hmeas_seq : ∀ k : ℕ, Measurable (fun y : Fin m → HeisenbergGroupN n ↦
          ENNReal.ofReal
            (∏ i : Fin m, truncExtremalFun n (α i) (1 / (k + 2 : ℝ)) (y i))) := by
        intro k
        refine Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ fun i _ ↦ ?_)
        classical
        change Measurable fun y : Fin m → HeisenbergGroupN n ↦
          if (1 / (k + 2 : ℝ)) < HeisenbergGroupN.koranyiNorm (y i) then
            HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)
          else 0
        exact Measurable.ite
          ((isOpen_lt continuous_const
            (continuous_koranyiNorm.comp (continuous_apply i))).measurableSet)
          ((continuous_koranyiNorm.comp (continuous_apply i)).measurable.pow_const (-α i))
          measurable_const
      have hmono_seq : Monotone (fun k : ℕ ↦ fun y : Fin m → HeisenbergGroupN n ↦
          ENNReal.ofReal
            (∏ i : Fin m, truncExtremalFun n (α i) (1 / (k + 2 : ℝ)) (y i))) := by
        intro k₁ k₂ hk12 y
        refine ENNReal.ofReal_le_ofReal ?_
        refine finset_prod_le_prod_nonneg Finset.univ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · dsimp only [truncExtremalFun]
          split_ifs
          · exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
          · exact le_rfl
        · dsimp only [truncExtremalFun]
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exfalso
            have hle : (1 / (k₂ + 2 : ℝ)) ≤ (1 / (k₁ + 2 : ℝ)) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hk12 2)
            exact h2 (hle.trans_lt h1)
          · exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
          · exact le_rfl
      have hfin_int : (∫⁻ y : Fin m → HeisenbergGroupN n in S_1,
          ENNReal.ofReal (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))) < ⊤ := by
        rw [← lintegral_congr_ae hmono_sup,
          lintegral_iSup (fun k ↦ hmeas_seq k) hmono_seq]
        exact (iSup_le htrunc_bound).trans_lt ENNReal.ofReal_lt_top
      have hmeas_prod : Measurable (fun y : Fin m → HeisenbergGroupN n ↦
          ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          (continuous_koranyiNorm.comp (continuous_apply i)).measurable.pow_const (-α i)
      refine ⟨hmeas_prod.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y ↦
        Finset.prod_nonneg fun i _ ↦
          Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg (y i)) _)]
      exact hfin_int
    · intro hα_lt
      have hint := (integrableOn_hardySharpConst_iff hn hm α).mpr hα_lt
      exact ⟨hardySharpConst n m α, hardySharpConst_nonneg hn m α,
        fun f hf ↦ heisenbergMultilinearHardyOp_norm_le hn hint hf⟩
  · have hint := (integrableOn_hardySharpConst_iff hn hm α).mpr hα_lt
    rw [(heisenbergMultilinearHardyOp_sharp_bound hn hm hα_pos hint).2.2,
      hardySharpConst_eq_gamma hn hm hα_lt]

/-- **Corollary 1 (integrability formulation, `arXiv:2304.08755v1`, Section 3,
lines 268–273)**: `𝔇_m^h` is bounded from `∏_{i=1}^m H^\infty_{\alpha_i}(\mathbb{H}^n)` to
`H^\infty_\alpha(\mathbb{H}^n)` if and only if `\mathcal{A}^h_m < ∞`, in which case its sharp
operator norm equals the closed-form Gamma ratio. -/
theorem heisenbergMultilinearHardyOp_bounded_iff_integrable {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) :
    ((∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Fin m → HeisenbergGroupN n → ℝ,
        (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i)) →
          MemHeisenbergWeightedInfty n (∑ i : Fin m, α i)
            (heisenbergMultilinearHardyOp m f) ∧
          heisenbergWeightedNorm n (∑ i : Fin m, α i)
            (heisenbergMultilinearHardyOp m f) ≤
            C * ∏ i : Fin m, heisenbergWeightedNorm n (α i) (f i)) ↔
      IntegrableOn (fun y : Fin m → HeisenbergGroupN n ↦
        ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))
        {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < 1} volume) ∧
    (IntegrableOn (fun y : Fin m → HeisenbergGroupN n ↦
        ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))
        {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < 1} volume →
      sSup { r : ℝ | ∃ f : Fin m → HeisenbergGroupN n → ℝ,
        (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i) ∧
          heisenbergWeightedNorm n (α i) (f i) = 1) ∧
        r = heisenbergWeightedNorm n (∑ i : Fin m, α i)
          (heisenbergMultilinearHardyOp m f) } =
        (2 * homDim n ^ m) / (2 ^ m * ((m : ℝ) * homDim n - ∑ i : Fin m, α i)) *
          (∏ i : Fin m, Real.Gamma (homDim n / 2 - α i / 2)) /
            Real.Gamma ((m : ℝ) * homDim n / 2 - (∑ i : Fin m, α i) / 2)) := by
  have hbdd := heisenbergMultilinearHardyOp_bounded_iff hn hm hα_pos
  have hint := integrableOn_hardySharpConst_iff hn hm α
  exact ⟨hbdd.1.trans hint.symm, fun h ↦ hbdd.2 (hint.mp h)⟩

/-- Explicit disproof of the unit ball volume formula printed at `main.tex:111` in dimension
`n = 1`: the true unit Korányi ball volume `π^2 / 2` differs from `paperUnitBallVolFormula 1 = π^2`.
-/
theorem unitKoranyiBallVol_real_one_ne_paperUnitBallVolFormula_one :
    (volume : Measure (HeisenbergGroupN 1)).real
        (Metric.closedBall (1 : HeisenbergGroupN 1) 1) ≠
      paperUnitBallVolFormula 1 := by
  rw [unitKoranyiBallVol_real_one, paperUnitBallVolFormula_one]
  have hpi : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  linarith

end

end Papers.arxiv_2304_08755
