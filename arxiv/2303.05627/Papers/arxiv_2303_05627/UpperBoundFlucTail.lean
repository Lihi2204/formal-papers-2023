module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.GineGuillouTail
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_05627.UpperBoundGrid

import PaperLib.Probability.EmpiricalProcess.EmpiricalL2Covering
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Local Empirical-Process Variance, Covering, and Giné–Guillou Tail Bound

This module isolates the fixed-block, fixed-cell empirical-process tail estimate used in Lemma 1
of Seck and Mamane (2023): support-box second-moment bounds (`integral_fluc_sq_le`), Lipschitz-cube
empirical $L^2$ covering bounds (`coveringNumber_fluc_le`), and the Giné–Guillou maximal
exponential tail inequality on rational neighborhoods (`fluc_local_box_tail_le`).

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_05627

/-! ### 1. Variance and Empirical $L^2$ Covering Bounds on Localized Boxes -/

private lemma integral_sub_mean_sq_le {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {g : α → ℝ} (hg_meas : Measurable g) {M : ℝ}
    (hg_bd : ∀ s, |g s| ≤ M) :
    ∫ s, (g s - ∫ s', g s' ∂P) ^ 2 ∂P ≤ ∫ s, g s ^ 2 ∂P := by
  let μg : ℝ := ∫ s', g s' ∂P
  have hg_int : Integrable g P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M
      (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hg_bd s)
  have hg_sq_int : Integrable (fun s ↦ g s ^ 2) P :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd s) 2)
  have hsub_int : Integrable (fun s ↦ 2 * μg * g s - μg ^ 2) P :=
    (hg_int.const_mul (2 * μg)).sub (integrable_const _)
  have heq : ∫ s, (g s - μg) ^ 2 ∂P = (∫ s, g s ^ 2 ∂P) - μg ^ 2 := by
    calc ∫ s, (g s - μg) ^ 2 ∂P
        = ∫ s, g s ^ 2 - (2 * μg * g s - μg ^ 2) ∂P := by congr 1; ext s; ring
      _ = (∫ s, g s ^ 2 ∂P) - ∫ s, (2 * μg * g s - μg ^ 2) ∂P :=
          integral_sub hg_sq_int hsub_int
      _ = (∫ s, g s ^ 2 ∂P) - ((∫ s, 2 * μg * g s ∂P) - ∫ _s, μg ^ 2 ∂P) := by
          rw [integral_sub (hg_int.const_mul _) (integrable_const _)]
      _ = (∫ s, g s ^ 2 ∂P) - μg ^ 2 := by
          rw [integral_const_mul, integral_const]; simp [μg]; ring
  rw [heq]; linarith [sq_nonneg μg]

private lemma sum_filter_lt_eq_range {n k : ℕ} (hk : k ≤ n) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), g i.1 = ∑ i ∈ Finset.range k, g i :=
  Finset.sum_bij (fun i _ ↦ i.1) (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma integral_fluc_sq_le {d B : ℕ} [NeZero d] {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c)
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {M_K L_K : ℝ} (habs : ∀ x w : Fin d → ℝ, |tensorKernelZ d φ x w| ≤ M_K ^ d)
    (hLK_nn : 0 ≤ L_K)
    (hLK : ∀ x w₁ w₂ : Fin d → ℝ,
      |tensorKernelZ d φ x w₁ - tensorKernelZ d φ x w₂| ≤ L_K * ‖w₁ - w₂‖)
    (j₀ : ℕ) (w w₀ : Fin d → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hw : ∀ coord : Fin d, |w coord - w₀ coord| ≤ δ) :
    ∫ s, ((tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') w -
        ∫ s', tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') w ∂C.measure) -
      (tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') w₀ -
        ∫ s', tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') w₀ ∂C.measure)) ^ 2 ∂C.measure ≤
      copulaSupNorm d c * ((2 * ((B : ℝ) + 1)) ^ d * L_K ^ 2) * δ ^ 2 *
        ((2 : ℝ) ^ (d * j₀))⁻¹ := by
  let ψ (v s : Fin d → ℝ) : ℝ := tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') v
  let Δ : (Fin d → ℝ) → ℝ := fun s ↦ ψ w s - ψ w₀ s
  have hψ_meas (v : Fin d → ℝ) : Measurable (ψ v) :=
    (measurable_tensorKernelZ_fst h1 v).comp
      (measurable_pi_iff.mpr fun m' ↦ measurable_const.mul (measurable_pi_apply m'))
  have hψ_int (v : Fin d → ℝ) : Integrable (ψ v) C.measure :=
    Integrable.of_bound (hψ_meas v).aestronglyMeasurable (M_K ^ d)
      (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs, ψ] using habs _ v)
  have hnorm_w : ‖w - w₀‖ ≤ δ :=
    (pi_norm_le_iff_of_nonneg hδ0).mpr fun coord ↦ by
      simpa [Real.norm_eq_abs, Pi.sub_apply] using hw coord
  have hΔ_bd (s : Fin d → ℝ) : |Δ s| ≤ L_K * δ :=
    (hLK _ w w₀).trans (mul_le_mul_of_nonneg_left hnorm_w hLK_nn)
  have hΔ_meas : Measurable Δ := (hψ_meas w).sub (hψ_meas w₀)
  have hmean_rewrite : ∀ s,
      ((ψ w s - ∫ s', ψ w s' ∂C.measure) - (ψ w₀ s - ∫ s', ψ w₀ s' ∂C.measure)) =
        Δ s - ∫ s', Δ s' ∂C.measure := fun s ↦ by
    dsimp only [Δ]; rw [integral_sub (hψ_int w) (hψ_int w₀)]; ring
  have hvar1 :
      ∫ s, ((ψ w s - ∫ s', ψ w s' ∂C.measure) -
          (ψ w₀ s - ∫ s', ψ w₀ s' ∂C.measure)) ^ 2 ∂C.measure ≤
        ∫ s, (Δ s) ^ 2 ∂C.measure := by
    simp_rw [hmean_rewrite]
    exact integral_sub_mean_sq_le hΔ_meas hΔ_bd
  let h2r : ℝ := ((2 : ℝ) ^ j₀)⁻¹
  have hh2_pos : 0 < h2r := by positivity
  let S_box : Set (Fin d → ℝ) := Set.pi Set.univ fun m' ↦
    Set.Icc (h2r * (w₀ m' - ((B : ℝ) + 1))) (h2r * (w₀ m' + ((B : ℝ) + 1)))
  have hS_meas : MeasurableSet S_box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hS_lt : volume S_box < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hzero_sq : ∀ s ∉ S_box, (Δ s) ^ 2 = 0 := by
    intro s hs
    simp only [S_box, Set.mem_univ_pi, Set.mem_Icc, not_forall, not_and] at hs
    obtain ⟨m', hm'⟩ := hs
    have hgt_w₀ : (B : ℝ) + 1 < |(2 : ℝ) ^ j₀ * s m' - w₀ m'| := by
      have h12 : (2 : ℝ) ^ j₀ * h2r = 1 := mul_inv_cancel₀ (by positivity)
      rcases lt_or_ge (s m') (h2r * (w₀ m' - ((B : ℝ) + 1))) with hlt | hle
      · have hmul : (2 : ℝ) ^ j₀ * s m' < (2 : ℝ) ^ j₀ * (h2r * (w₀ m' - ((B : ℝ) + 1))) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
        have hlt2 : (2 : ℝ) ^ j₀ * s m' < w₀ m' - ((B : ℝ) + 1) := by
          calc (2 : ℝ) ^ j₀ * s m' < ((2 : ℝ) ^ j₀ * h2r) * (w₀ m' - ((B : ℝ) + 1)) := by
                linarith
            _ = w₀ m' - ((B : ℝ) + 1) := by rw [h12, one_mul]
        rw [abs_of_neg (by linarith)]; linarith
      · have hgt : h2r * (w₀ m' + ((B : ℝ) + 1)) < s m' := lt_of_not_ge (hm' hle)
        have hmul : (2 : ℝ) ^ j₀ * (h2r * (w₀ m' + ((B : ℝ) + 1))) < (2 : ℝ) ^ j₀ * s m' :=
          mul_lt_mul_of_pos_left hgt (by positivity)
        have hgt2 : w₀ m' + ((B : ℝ) + 1) < (2 : ℝ) ^ j₀ * s m' := by
          calc w₀ m' + ((B : ℝ) + 1) = ((2 : ℝ) ^ j₀ * h2r) * (w₀ m' + ((B : ℝ) + 1)) := by
                rw [h12, one_mul]
            _ < (2 : ℝ) ^ j₀ * s m' := by linarith
        rw [abs_of_pos (by linarith)]; linarith
    have hgt_w : (B : ℝ) < |(2 : ℝ) ^ j₀ * s m' - w m'| := by
      have htri : |(2 : ℝ) ^ j₀ * s m' - w₀ m'| ≤
          |(2 : ℝ) ^ j₀ * s m' - w m'| + |w m' - w₀ m'| := by
        simpa [sub_add_sub_cancel] using
          abs_add_le ((2 : ℝ) ^ j₀ * s m' - w m') (w m' - w₀ m')
      linarith [hw m']
    have hk_w := waveletKernelZ_eq_zero_of_abs_sub_gt h1.support hgt_w
    have hk_w₀ := waveletKernelZ_eq_zero_of_abs_sub_gt h1.support
      (show (B : ℝ) < |(2 : ℝ) ^ j₀ * s m' - w₀ m'| by linarith)
    dsimp only [Δ, ψ]
    rw [tensorKernelZ_apply, tensorKernelZ_apply, Finset.prod_eq_zero (Finset.mem_univ m') hk_w,
      Finset.prod_eq_zero (Finset.mem_univ m') hk_w₀]
    norm_num
  have hΔ_sq_on : IntegrableOn (fun s ↦ (Δ s) ^ 2) S_box :=
    (integrableOn_const (C := (L_K * δ) ^ 2) (hs := hS_lt.ne)).mono'
      (hΔ_meas.pow_const 2).aestronglyMeasurable.restrict
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd s) 2)
  have hΔ_sq_int : Integrable (fun s ↦ (Δ s) ^ 2) volume := by
    rw [← show S_box.indicator (fun s ↦ (Δ s) ^ 2) = fun s ↦ (Δ s) ^ 2 from by
      ext s; by_cases hs : s ∈ S_box <;> simp [hs, hzero_sq]]
    exact (integrable_indicator_iff hS_meas).mpr hΔ_sq_on
  have hΔ_sq_int_C : Integrable (fun s ↦ (Δ s) ^ 2) C.measure :=
    Integrable.of_bound (hΔ_meas.pow_const 2).aestronglyMeasurable ((L_K * δ) ^ 2)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd s) 2)
  have hS_vol : (volume S_box).toReal = (2 * ((B : ℝ) + 1)) ^ d * ((2 : ℝ) ^ (d * j₀))⁻¹ := by
    have hvol_coord (m' : Fin d) :
        (volume (Set.Icc (h2r * (w₀ m' - ((B : ℝ) + 1)))
          (h2r * (w₀ m' + ((B : ℝ) + 1))))).toReal = 2 * ((B : ℝ) + 1) * h2r := by
      have hdiff : h2r * (w₀ m' + ((B : ℝ) + 1)) - h2r * (w₀ m' - ((B : ℝ) + 1)) =
          2 * ((B : ℝ) + 1) * h2r := by ring
      rw [Real.volume_Icc, hdiff, ENNReal.toReal_ofReal (by positivity)]
    dsimp only [S_box]
    rw [volume_pi_pi, ENNReal.toReal_prod, Finset.prod_congr rfl fun m' _ ↦ hvol_coord m',
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    congr 1; dsimp only [h2r]; rw [inv_pow, ← pow_mul, mul_comm j₀ d]
  have hvol_int : Integrable (fun s ↦ copulaSupNorm d c * (Δ s) ^ 2) :=
    hΔ_sq_int.const_mul (copulaSupNorm d c)
  refine hvar1.trans ?_
  calc ∫ s, (Δ s) ^ 2 ∂C.measure
      = ∫ s in unitOpenCube d, (Δ s) ^ 2 * c s := hc_dens.integral_eq _
    _ ≤ ∫ s in unitOpenCube d, copulaSupNorm d c * (Δ s) ^ 2 := by
        refine setIntegral_mono_on (hc_dens.integrable_mul hΔ_sq_int_C) hvol_int.integrableOn
          (measurableSet_unitOpenCube d) fun s hs ↦ ?_
        have hcs : c s ≤ copulaSupNorm d c :=
          (abs_of_nonneg (hc_dens.nonneg s)).symm.trans_le (le_copulaSupNorm hc_bdd hs)
        simpa only [mul_comm (copulaSupNorm d c)] using
          mul_le_mul_of_nonneg_left hcs (sq_nonneg (Δ s))
    _ ≤ ∫ s, copulaSupNorm d c * (Δ s) ^ 2 :=
        setIntegral_le_integral hvol_int (Eventually.of_forall fun s ↦
          mul_nonneg (copulaSupNorm_nonneg d c) (sq_nonneg (Δ s)))
    _ = copulaSupNorm d c * ∫ s, (Δ s) ^ 2 := integral_const_mul _ _
    _ = copulaSupNorm d c * ∫ s in S_box, (Δ s) ^ 2 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_sq]
    _ ≤ copulaSupNorm d c * ∫ _s in S_box, (L_K * δ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hΔ_sq_on
          (integrableOn_const (C := (L_K * δ) ^ 2) (hs := hS_lt.ne)) hS_meas fun s _ ↦ ?_)
          (copulaSupNorm_nonneg d c)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd s) 2
    _ = copulaSupNorm d c * ((2 * ((B : ℝ) + 1)) ^ d * L_K ^ 2) * δ ^ 2 *
          ((2 : ℝ) ^ (d * j₀))⁻¹ := by
        simp only [setIntegral_const, smul_eq_mul, Measure.real, hS_vol]; ring

private lemma coveringNumber_fluc_le {d n : ℕ} {Φ_m : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {L_K U₀ δ_m : ℝ} (hLK_nn : 0 ≤ L_K) (hU₀_pos : 0 < U₀) (hδm_nn : 0 ≤ δ_m)
    (hδm_le1 : δ_m ≤ 1)
    (hLip : ∀ u v s : Fin d → ℝ, |Φ_m u s - Φ_m v s| ≤ (2 * L_K) * ‖u - v‖)
    {K : Set (Fin d → ℝ)} {w₀ : Fin d → ℝ}
    (hKW : K ⊆ {w | ∀ coord : Fin d, |w coord - w₀ coord| ≤ δ_m})
    (x : Fin n → Fin d → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hεU : ε ≤ U₀) :
    ((Metric.coveringNumber (Real.toNNReal ε)
        (ProbabilityTheory.toEmpiricalL2 x ''
          Set.range (fun w : ↥K ↦ fun s ↦ Φ_m w.1 s - Φ_m w₀ s))).toNat : ℝ) ≤
      (1 + 8 * L_K / U₀) ^ d * (U₀ / ε) ^ (d : ℝ) := by
  let f_fluc : ↥K → (Fin d → ℝ) → ℝ := fun w s ↦ Φ_m w.1 s - Φ_m w₀ s
  have hrange : Set.range f_fluc = (fun g ↦ g - Φ_m w₀) '' (Φ_m '' K) := by
    ext g; simp only [Set.mem_range, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨Φ_m w, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
  rw [show (fun w : ↥K ↦ fun s ↦ Φ_m w.1 s - Φ_m w₀ s) = f_fluc from rfl, hrange,
    ProbabilityTheory.coveringNumber_empiricalL2_sub_const_eq x (Real.toNNReal ε)
      (Φ_m '' K) (Φ_m w₀)]
  have hK_cube : K ⊆ Set.pi Set.univ fun coord ↦
      Set.Icc (w₀ coord - δ_m) ((w₀ coord - δ_m) + (2 * δ_m)) := fun w hw coord _ ↦ by
    have ha := abs_sub_le_iff.mp (hKW hw coord)
    exact ⟨by linarith, by linarith⟩
  have hcov_cube := ProbabilityTheory.coveringNumber_empiricalL2_lipschitz_cube_le x
    (show 0 ≤ 2 * L_K by positivity) hLip (show 0 ≤ 2 * δ_m by positivity) hK_cube hε0
  have h1_le : 1 ≤ U₀ / ε := (one_le_div hε0).mpr hεU
  have hbase : 1 + 2 * (2 * δ_m) * (2 * L_K) / ε ≤ (1 + 8 * L_K / U₀) * (U₀ / ε) := by
    have h8 : 2 * (2 * δ_m) * (2 * L_K) ≤ 8 * L_K := by nlinarith
    have hdiv : 2 * (2 * δ_m) * (2 * L_K) / ε ≤ 8 * L_K / ε :=
      div_le_div_of_nonneg_right h8 hε0.le
    calc 1 + 2 * (2 * δ_m) * (2 * L_K) / ε
        ≤ U₀ / ε + 8 * L_K / ε := add_le_add h1_le hdiv
      _ = (1 + 8 * L_K / U₀) * (U₀ / ε) := by field_simp
  refine hcov_cube.trans ?_
  rw [Real.rpow_natCast, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase d

/-! ### 2. Fixed-Block Giné–Guillou Local Box Tail Estimate -/

/-- Fixed-cell Giné–Guillou maximal tail bound and log-scale upper bound on a rational box `K`
centered at `w₀`. -/
theorem fluc_local_box_tail_le
    {d B : ℕ} [NeZero d] {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c)
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure)
    {M_K L_K D₀ A₀ δ_m : ℝ} (hMK_ge1 : 1 ≤ M_K)
    (habs : ∀ x w : Fin d → ℝ, |tensorKernelZ d φ x w| ≤ M_K ^ d)
    (hLK_nn : 0 ≤ L_K)
    (hLK : ∀ x w₁ w₂ : Fin d → ℝ,
      |tensorKernelZ d φ x w₁ - tensorKernelZ d φ x w₂| ≤ L_K * ‖w₁ - w₂‖)
    (hD₀_ge : (2 * ((B : ℝ) + 1)) ^ d * L_K ^ 2 ≤ D₀) (hD₀_ge1 : 1 ≤ D₀)
    (hA₀_ge2 : 2 ≤ A₀)
    (hA₀_thr : ProbabilityTheory.gineGuillouThresholdConst
      ((1 + 8 * L_K / (4 * M_K ^ d)) ^ d) (d : ℝ) ≤ A₀)
    (hA₀_dec : 8 ≤ ProbabilityTheory.gineGuillouDecayConst
      ((1 + 8 * L_K / (4 * M_K ^ d)) ^ d) (d : ℝ) 1 * A₀ ^ 2)
    (hδm_pos : 0 < δ_m) (hδm_le1 : δ_m ≤ 1)
    (n_k j₀ : ℕ) (w₀ : Fin d → ℝ) (hnk_pos : 0 < n_k)
    (h2pow_16 : (16 : ℝ) ≤ (2 : ℝ) ^ (d * j₀))
    (h2pow_log : (4 * M_K ^ d) ^ 2 / (copulaSupNorm d c * D₀ * δ_m ^ 2) ≤ (2 : ℝ) ^ (d * j₀))
    (h2pow_dec : ((copulaSupNorm d c * D₀) / (4 * M_K ^ d) ^ 2) ^ 2 ≤ (2 : ℝ) ^ (d * j₀))
    (hrat_j₀ : (j₀ : ℝ) * (2 : ℝ) ^ (d * j₀) / (n_k : ℝ) ≤
      (copulaSupNorm d c * D₀ * δ_m ^ 2) /
        (A₀ ^ 2 * (4 * M_K ^ d) ^ 2 * (d : ℝ) * Real.log 2)) :
    let U₀ : ℝ := 4 * M_K ^ d
    let σsq : ℝ := copulaSupNorm d c * D₀ * δ_m ^ 2 * ((2 : ℝ) ^ (d * j₀))⁻¹
    let σ : ℝ := Real.sqrt σsq
    let thr : ℝ := A₀ * Real.sqrt ((n_k : ℝ) * σsq * Real.log (U₀ / σ))
    let K : Set (Fin d → ℝ) :=
      {w | (∀ coord : Fin d, |w coord - w₀ coord| ≤ δ_m) ∧
        ∀ coord : Fin d, ∃ q : ℚ, (q : ℝ) = w coord}
    let Φ_mean (w s : Fin d → ℝ) : ℝ :=
      tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') w -
        ∫ s', tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') w ∂C.measure
    Real.log (U₀ / σ) ≤ (d : ℝ) * (j₀ : ℝ) * Real.log 2 ∧
      μ.real {ω | ∃ n ≤ n_k, thr < ⨆ w : ↥K, |∑ i ∈ Finset.range n,
        (Φ_mean w.1 (fun m' ↦ F m' (X i ω m')) -
          Φ_mean w₀ (fun m' ↦ F m' (X i ω m')))|} ≤
        2 * (2 : ℝ) ^ (-2 * (d : ℝ) * (j₀ : ℝ)) := by
  intro U₀ σsq σ thr K Φ_mean
  have hU₀_ge4 : 4 ≤ U₀ := by
    have h1pow : 1 ≤ M_K ^ d := one_le_pow₀ hMK_ge1
    dsimp only [U₀]; linarith
  have hU₀_pos : 0 < U₀ := by linarith
  let C_cov : ℝ := (1 + 8 * L_K / U₀) ^ d
  have hC_cov_ge1 : 1 ≤ C_cov := by
    have h8 : 0 ≤ 8 * L_K / U₀ := by positivity
    exact one_le_pow₀ (by linarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hc_ge1 : 1 ≤ copulaSupNorm d c := one_le_copulaSupNorm hc_dens hc_bdd
  have hc_pos : 0 < copulaSupNorm d c := by linarith
  have hD₀_pos : 0 < D₀ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnk_r : (0 : ℝ) < (n_k : ℝ) := Nat.cast_pos.mpr hnk_pos
  have hσsq_pos : 0 < σsq := by dsimp only [σsq]; positivity
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσsq_pos
  have hσ_sq : σ ^ 2 = σsq := Real.sq_sqrt hσsq_pos.le
  have hdec_pos : 0 < ProbabilityTheory.gineGuillouDecayConst C_cov (d : ℝ) 1 :=
    ProbabilityTheory.gineGuillouDecayConst_pos C_cov (d : ℝ) 1
  have hσ_quart : (σ / U₀) ^ 4 ≤ ((2 : ℝ) ^ (d * j₀))⁻¹ := by
    have hsq2 : (σ / U₀) ^ 4 =
        ((copulaSupNorm d c * D₀ * δ_m ^ 2) / U₀ ^ 2) ^ 2 * ((2 : ℝ) ^ (d * j₀))⁻¹ ^ 2 := by
      rw [div_pow, show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ_sq]; dsimp only [σsq]; ring
    have hnum : ((copulaSupNorm d c * D₀ * δ_m ^ 2) / U₀ ^ 2) ^ 2 ≤
        ((copulaSupNorm d c * D₀) / U₀ ^ 2) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ (by positivity)) 2
      have hδsq : δ_m ^ 2 ≤ 1 := by nlinarith [hδm_le1, hδm_pos]
      calc copulaSupNorm d c * D₀ * δ_m ^ 2 ≤ copulaSupNorm d c * D₀ * 1 :=
          mul_le_mul_of_nonneg_left hδsq (by positivity)
        _ = copulaSupNorm d c * D₀ := mul_one _
    rw [hsq2]
    calc ((copulaSupNorm d c * D₀ * δ_m ^ 2) / U₀ ^ 2) ^ 2 * ((2 : ℝ) ^ (d * j₀))⁻¹ ^ 2
        ≤ (2 : ℝ) ^ (d * j₀) * ((2 : ℝ) ^ (d * j₀))⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right (hnum.trans h2pow_dec) (by positivity)
      _ = ((2 : ℝ) ^ (d * j₀))⁻¹ := by
          have h2ne : (2 : ℝ) ^ (d * j₀) ≠ 0 := by positivity
          field_simp
  have hσU_half : σ ≤ U₀ / 2 := by
    have hq : (σ / U₀) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 :=
      hσ_quart.trans ((inv_le_inv₀ (by positivity) (by norm_num)).mpr h2pow_16 |>.trans_eq
        (by norm_num))
    have hle : σ / U₀ ≤ 1 / 2 := by
      by_contra! hlt
      exact absurd (pow_lt_pow_left₀ hlt (by norm_num) (by norm_num) :
        (1 / 2 : ℝ) ^ 4 < (σ / U₀) ^ 4) (not_lt.mpr hq)
    exact (div_le_iff₀ hU₀_pos).mp hle |>.trans_eq (by ring)
  have hlog_le : Real.log (U₀ / σ) ≤ (d : ℝ) * (j₀ : ℝ) * Real.log 2 := by
    have hsq_le : (U₀ / σ) ^ 2 ≤ ((2 : ℝ) ^ (d * j₀)) ^ 2 := by
      rw [div_pow, hσ_sq]; dsimp only [σsq]
      have hrewrite :
          U₀ ^ 2 / (copulaSupNorm d c * D₀ * δ_m ^ 2 * ((2 : ℝ) ^ (d * j₀))⁻¹) =
            (U₀ ^ 2 / (copulaSupNorm d c * D₀ * δ_m ^ 2)) * (2 : ℝ) ^ (d * j₀) := by
        have h2ne : (2 : ℝ) ^ (d * j₀) ≠ 0 := by positivity
        field_simp
      rw [hrewrite, show ((2 : ℝ) ^ (d * j₀)) ^ 2 = (2 : ℝ) ^ (d * j₀) * (2 : ℝ) ^ (d * j₀)
        by ring]
      exact mul_le_mul_of_nonneg_right h2pow_log (by positivity)
    have hle2 : U₀ / σ ≤ (2 : ℝ) ^ (d * j₀) := by
      nlinarith [div_nonneg hU₀_pos.le hσ_pos.le, show (0 : ℝ) ≤ (2 : ℝ) ^ (d * j₀) by positivity]
    have hlog := Real.log_le_log (div_pos hU₀_pos hσ_pos) hle2
    rw [Real.log_pow, Nat.cast_mul] at hlog; linarith
  refine ⟨hlog_le, ?_⟩
  let δ_gg : ℝ := (copulaSupNorm d c * D₀ * δ_m ^ 2) / (A₀ ^ 2 * U₀ ^ 2 * (d : ℝ) * Real.log 2)
  have hA_cond : A₀ ^ 2 * U₀ ^ 2 * Real.log (U₀ / σ) ≤ (n_k : ℝ) * σ ^ 2 := by
    rw [hσ_sq]
    have h1' : A₀ ^ 2 * U₀ ^ 2 * Real.log (U₀ / σ) ≤
        A₀ ^ 2 * U₀ ^ 2 * ((d : ℝ) * (j₀ : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hdiv' : (j₀ : ℝ) * (2 : ℝ) ^ (d * j₀) ≤ δ_gg * (n_k : ℝ) :=
      (div_le_iff₀ hnk_r).mp hrat_j₀
    have hmul' : A₀ ^ 2 * U₀ ^ 2 * (d : ℝ) * Real.log 2 * ((j₀ : ℝ) * (2 : ℝ) ^ (d * j₀)) ≤
        (copulaSupNorm d c * D₀ * δ_m ^ 2) * (n_k : ℝ) := by
      calc A₀ ^ 2 * U₀ ^ 2 * (d : ℝ) * Real.log 2 * ((j₀ : ℝ) * (2 : ℝ) ^ (d * j₀))
          ≤ A₀ ^ 2 * U₀ ^ 2 * (d : ℝ) * Real.log 2 * (δ_gg * (n_k : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv' (by positivity)
        _ = (copulaSupNorm d c * D₀ * δ_m ^ 2) * (n_k : ℝ) := by
            dsimp only [δ_gg]; field_simp
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (d * j₀) := by positivity
    have hmul2 : A₀ ^ 2 * U₀ ^ 2 * ((d : ℝ) * (j₀ : ℝ) * Real.log 2) ≤ (n_k : ℝ) * σsq := by
      rw [show A₀ ^ 2 * U₀ ^ 2 * ((d : ℝ) * (j₀ : ℝ) * Real.log 2) =
          (A₀ ^ 2 * U₀ ^ 2 * (d : ℝ) * Real.log 2 * ((j₀ : ℝ) * (2 : ℝ) ^ (d * j₀))) *
            ((2 : ℝ) ^ (d * j₀))⁻¹ by
          have h2ne : (2 : ℝ) ^ (d * j₀) ≠ 0 := h2p_pos.ne'
          field_simp]
      calc (A₀ ^ 2 * U₀ ^ 2 * (d : ℝ) * Real.log 2 * ((j₀ : ℝ) * (2 : ℝ) ^ (d * j₀))) *
            ((2 : ℝ) ^ (d * j₀))⁻¹
          ≤ ((copulaSupNorm d c * D₀ * δ_m ^ 2) * (n_k : ℝ)) * ((2 : ℝ) ^ (d * j₀))⁻¹ :=
            mul_le_mul_of_nonneg_right hmul' (by positivity)
        _ = (n_k : ℝ) * σsq := by dsimp only [σsq]; ring
    exact h1'.trans hmul2
  have hlog_nn : 0 ≤ Real.log (U₀ / σ) :=
    Real.log_nonneg ((one_le_div hσ_pos).mpr (by linarith [hσU_half]))
  have hn_cond : U₀ ^ 2 * Real.log (U₀ / σ) ≤ (n_k : ℝ) * σ ^ 2 := by
    have hA1 : 1 ≤ A₀ ^ 2 := by nlinarith [hA₀_ge2]
    calc U₀ ^ 2 * Real.log (U₀ / σ) = 1 * (U₀ ^ 2 * Real.log (U₀ / σ)) := by ring
      _ ≤ A₀ ^ 2 * (U₀ ^ 2 * Real.log (U₀ / σ)) := mul_le_mul_of_nonneg_right hA1 (by positivity)
      _ = A₀ ^ 2 * U₀ ^ 2 * Real.log (U₀ / σ) := by ring
      _ ≤ (n_k : ℝ) * σ ^ 2 := hA_cond
  have ht_lo : ProbabilityTheory.gineGuillouThresholdConst C_cov (d : ℝ) *
      Real.sqrt ((n_k : ℝ) * σ ^ 2 * Real.log (U₀ / σ)) ≤ thr := by
    dsimp only [thr]; rw [hσ_sq]
    exact mul_le_mul_of_nonneg_right hA₀_thr (Real.sqrt_nonneg _)
  have ht_hi : thr ≤ 1 * ((n_k : ℝ) * σ ^ 2) / U₀ := by
    have hsq : thr ^ 2 ≤ (1 * ((n_k : ℝ) * σ ^ 2) / U₀) ^ 2 := by
      dsimp only [thr]
      rw [mul_pow, ← hσ_sq,
        Real.sq_sqrt (mul_nonneg (mul_nonneg hnk_r.le (pow_nonneg hσ_pos.le 2)) hlog_nn),
        div_pow, one_mul, le_div_iff₀ (sq_pos_of_pos hU₀_pos)]
      calc A₀ ^ 2 * ((n_k : ℝ) * σ ^ 2 * Real.log (U₀ / σ)) * U₀ ^ 2
          = (A₀ ^ 2 * U₀ ^ 2 * Real.log (U₀ / σ)) * ((n_k : ℝ) * σ ^ 2) := by ring
        _ ≤ ((n_k : ℝ) * σ ^ 2) * ((n_k : ℝ) * σ ^ 2) :=
            mul_le_mul_of_nonneg_right hA_cond (by positivity)
        _ = ((n_k : ℝ) * σ ^ 2) ^ 2 := by ring
    exact (Real.sqrt_sq (by dsimp only [thr]; positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  let toRat : ↥K → (Fin d → ℚ) := fun w coord ↦ Classical.choose (w.2.2 coord)
  have htoRat_inj : Function.Injective toRat := fun w₁ w₂ h ↦ Subtype.ext (funext fun coord ↦ by
    have h1q := Classical.choose_spec (w₁.2.2 coord)
    have h2q := Classical.choose_spec (w₂.2.2 coord)
    have hq : Classical.choose (w₁.2.2 coord) = Classical.choose (w₂.2.2 coord) :=
      congr_fun h coord
    rw [← h1q, ← h2q, hq])
  let _ : Countable ↥K := htoRat_inj.countable
  have hnonempty : Nonempty ↥K := by
    choose q hq using fun coord : Fin d ↦
      exists_rat_btwn (show w₀ coord - δ_m < w₀ coord + δ_m by linarith [hδm_pos])
    exact ⟨⟨fun coord ↦ (q coord : ℝ), ⟨fun coord ↦ abs_le.mpr
      ⟨by linarith [(hq coord).1], by linarith [(hq coord).2]⟩, fun coord ↦ ⟨q coord, rfl⟩⟩⟩⟩
  have hU_meas (i : ℕ) : Measurable (fun ω m' ↦ F m' (X i ω m')) :=
    measurable_pi_iff.mpr fun m' ↦ (hF_meas m').comp ((measurable_pi_apply m').comp (hX_meas i))
  have hU_indep : ProbabilityTheory.iIndepFun (fun i ω m' ↦ F m' (X i ω m')) μ :=
    hX_indep.comp (fun _ x m' ↦ F m' (x m')) fun _ ↦
      measurable_pi_iff.mpr fun m' ↦ (hF_meas m').comp (measurable_pi_apply m')
  let U_fin : Fin n_k → Ω → (Fin d → ℝ) := fun i ω m' ↦ F m' (X i.1 ω m')
  let f_fluc : ↥K → (Fin d → ℝ) → ℝ := fun w s ↦ Φ_mean w.1 s - Φ_mean w₀ s
  have hψ_meas (v : Fin d → ℝ) :
      Measurable (fun s : Fin d → ℝ ↦ tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') v) :=
    (measurable_tensorKernelZ_fst h1 v).comp
      (measurable_pi_iff.mpr fun m' ↦ measurable_const.mul (measurable_pi_apply m'))
  have hψ_int (v : Fin d → ℝ) :
      Integrable (fun s : Fin d → ℝ ↦ tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') v)
        C.measure :=
    Integrable.of_bound (hψ_meas v).aestronglyMeasurable (M_K ^ d)
      (Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using habs _ v)
  have hΦ_int (v : Fin d → ℝ) : Integrable (Φ_mean v) C.measure :=
    (hψ_int v).sub (integrable_const _)
  have hΦ_abs (v s : Fin d → ℝ) : |Φ_mean v s| ≤ 2 * M_K ^ d := by
    have hint_le : |∫ s', tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v ∂C.measure| ≤
        M_K ^ d := by
      calc |∫ s', tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v ∂C.measure|
          ≤ ∫ s', |tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v| ∂C.measure :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _s', M_K ^ d ∂C.measure :=
            integral_mono (hψ_int v).abs (integrable_const _)
              fun s' ↦ habs (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v
        _ = M_K ^ d := by simp
    dsimp only [Φ_mean]
    linarith [abs_sub (tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') v)
      (∫ s', tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v ∂C.measure),
      habs (fun m' ↦ (2 : ℝ) ^ j₀ * s m') v]
  have hΦ_lip (u v s : Fin d → ℝ) : |Φ_mean u s - Φ_mean v s| ≤ (2 * L_K) * ‖u - v‖ := by
    have heq : Φ_mean u s - Φ_mean v s =
        (tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') u -
          tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') v) -
        ∫ s', (tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') u -
          tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v) ∂C.measure := by
      dsimp only [Φ_mean]; rw [integral_sub (hψ_int u) (hψ_int v)]; ring
    have hint_le : |∫ s', (tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') u -
        tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v) ∂C.measure| ≤ L_K * ‖u - v‖ := by
      calc |∫ s', (tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') u -
              tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v) ∂C.measure|
          ≤ ∫ s', |tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') u -
              tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v| ∂C.measure :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _s', L_K * ‖u - v‖ ∂C.measure :=
            integral_mono ((hψ_int u).sub (hψ_int v)).abs (integrable_const _) fun s' ↦ hLK _ u v
        _ = L_K * ‖u - v‖ := by simp
    rw [heq]
    calc |(tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') u -
            tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') v) -
          ∫ s', (tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') u -
            tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v) ∂C.measure|
        ≤ |tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') u -
            tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s m') v| +
          |∫ s', (tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') u -
            tensorKernelZ d φ (fun m' ↦ (2 : ℝ) ^ j₀ * s' m') v) ∂C.measure| := abs_sub _ _
      _ ≤ L_K * ‖u - v‖ + L_K * ‖u - v‖ := add_le_add (hLK _ u v) hint_le
      _ = (2 * L_K) * ‖u - v‖ := by ring
  have hf_meas (w : ↥K) : Measurable (f_fluc w) :=
    ((hψ_meas w.1).sub measurable_const).sub ((hψ_meas w₀).sub measurable_const)
  have hf_bound (w : ↥K) (s : Fin d → ℝ) : |f_fluc w s| ≤ U₀ := by
    dsimp only [f_fluc, U₀]
    linarith [abs_sub (Φ_mean w.1 s) (Φ_mean w₀ s), hΦ_abs w.1 s, hΦ_abs w₀ s]
  have hf_mean (w : ↥K) : ∫ s, f_fluc w s ∂C.measure = 0 := by
    have hzero (v : Fin d → ℝ) : ∫ s, Φ_mean v s ∂C.measure = 0 := by
      dsimp only [Φ_mean]; rw [integral_sub (hψ_int v) (integrable_const _)]; simp
    dsimp only [f_fluc]
    rw [integral_sub (hΦ_int w.1) (hΦ_int w₀), hzero w.1, hzero w₀, sub_zero]
  have hf_var (w : ↥K) : ∫ s, (f_fluc w s) ^ 2 ∂C.measure ≤ σ ^ 2 := by
    rw [hσ_sq]
    have hw1 : ∀ coord : Fin d, |w.1 coord - w₀ coord| ≤ δ_m := by
      have hw := w.2; dsimp only [K] at hw; exact hw.1
    have hfl := integral_fluc_sq_le h1 hc_dens hc_bdd habs hLK_nn hLK j₀ w.1 w₀
      hδm_pos.le hδm_le1 hw1
    refine hfl.trans ?_
    dsimp only [σsq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD₀_ge hc_pos.le) (sq_nonneg δ_m))
      (by positivity)
  have hcov (x : Fin n_k → Fin d → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hεU : ε ≤ U₀) :
      ((Metric.coveringNumber (Real.toNNReal ε)
          (ProbabilityTheory.toEmpiricalL2 x '' Set.range f_fluc)).toNat : ℝ) ≤
        C_cov * (U₀ / ε) ^ (d : ℝ) :=
    coveringNumber_fluc_le hLK_nn hU₀_pos hδm_pos.le hδm_le1 hΦ_lip
      (fun _ hw ↦ by dsimp only [K] at hw; exact hw.1) x hε0 hεU
  have hgg := ProbabilityTheory.measureReal_exists_le_iSup_abs_sum_gt_le_of_polynomial_covering
    (fun i ↦ hU_meas i.1) (hU_indep.precomp Fin.val_injective) (fun i ↦ hU_law i.1)
    hf_meas hU₀_pos hσ_pos hσU_half hC_cov_ge1 hd_ge1 hf_bound hf_mean hf_var
    (fun x _ hε0 hεU ↦ hcov x hε0 hεU) hn_cond ht_lo ht_hi
  have hsub : {ω | ∃ n ≤ n_k, thr < ⨆ w : ↥K, |∑ i ∈ Finset.range n,
      (Φ_mean w.1 (fun m' ↦ F m' (X i ω m')) - Φ_mean w₀ (fun m' ↦ F m' (X i ω m')))|} ⊆
      {ω | ∃ n ≤ n_k, thr ≤ ⨆ w : ↥K,
        |∑ i ∈ Finset.univ.filter (fun i : Fin n_k ↦ i.1 < n), f_fluc w (U_fin i ω)|} := by
    rintro ω ⟨n, hn, hlt⟩
    refine ⟨n, hn, le_of_lt (lt_of_lt_of_eq hlt ?_)⟩
    congr 1; ext w; congr 1
    exact (sum_filter_lt_eq_range hn (fun i ↦ f_fluc w (fun m' ↦ F m' (X i ω m')))).symm
  have hexp_ge : 2 * (d : ℝ) * (j₀ : ℝ) * Real.log 2 ≤
      ProbabilityTheory.gineGuillouDecayConst C_cov (d : ℝ) 1 * thr ^ 2 /
        ((n_k : ℝ) * σ ^ 2) := by
    have hlog_lo : (d : ℝ) * (j₀ : ℝ) * Real.log 2 / 4 ≤ Real.log (U₀ / σ) := by
      have hpow_le : (2 : ℝ) ^ (d * j₀) ≤ (U₀ / σ) ^ 4 := by
        have hinv_le : ((σ / U₀) ^ 4)⁻¹ ≥ (((2 : ℝ) ^ (d * j₀))⁻¹)⁻¹ :=
          inv_anti₀ (by positivity) hσ_quart
        simpa [div_pow, inv_inv] using hinv_le
      have hlog := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow, Real.log_pow, Nat.cast_mul] at hlog
      linarith
    have hthr_eq : thr ^ 2 / ((n_k : ℝ) * σ ^ 2) = A₀ ^ 2 * Real.log (U₀ / σ) := by
      dsimp only [thr]
      rw [mul_pow, ← hσ_sq,
        Real.sq_sqrt (mul_nonneg (mul_nonneg hnk_r.le (pow_nonneg hσ_pos.le 2)) hlog_nn)]
      have hσ_ne : σ ^ 2 ≠ 0 := (pow_pos hσ_pos 2).ne'
      field_simp [hnk_r.ne', hσ_ne]
    calc 2 * (d : ℝ) * (j₀ : ℝ) * Real.log 2
        = 8 * ((d : ℝ) * (j₀ : ℝ) * Real.log 2 / 4) := by ring
      _ ≤ (ProbabilityTheory.gineGuillouDecayConst C_cov (d : ℝ) 1 * A₀ ^ 2) *
            Real.log (U₀ / σ) := mul_le_mul hA₀_dec hlog_lo (by positivity) (by positivity)
      _ = ProbabilityTheory.gineGuillouDecayConst C_cov (d : ℝ) 1 *
            (thr ^ 2 / ((n_k : ℝ) * σ ^ 2)) := by rw [hthr_eq]; ring
      _ = ProbabilityTheory.gineGuillouDecayConst C_cov (d : ℝ) 1 * thr ^ 2 /
            ((n_k : ℝ) * σ ^ 2) := by ring
  refine (measureReal_mono hsub).trans (hgg.trans ?_)
  rw [show (2 : ℝ) ^ (-2 * (d : ℝ) * (j₀ : ℝ)) =
      Real.exp (-(2 * (d : ℝ) * (j₀ : ℝ) * Real.log 2)) by
    rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp_ge)) zero_le_two

end Papers.arxiv_2303_05627
